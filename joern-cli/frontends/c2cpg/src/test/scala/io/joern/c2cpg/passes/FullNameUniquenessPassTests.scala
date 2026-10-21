package io.joern.c2cpg.passes

import io.joern.c2cpg.testfixtures.C2CpgSuite
import io.shiftleft.semanticcpg.language.*
import io.shiftleft.semanticcpg.language.types.structure.NamespaceTraversal

class FullNameUniquenessPassTests extends C2CpgSuite {

  "the FullNameUniquenessPass" should {
    "create truly unique method fullnames for multiple C functions" in {
      val cpg = code(
        """
          |#include "h1.h"
          |void main() {
          |  foo(1, 2, 3);
          |}
          """.stripMargin,
        "main.c"
      ).moreCode(
        """
          |void foo(int a, int b, int c) {}
          |""".stripMargin,
        "h1.h"
      ).moreCode(
        """
          |void foo(float a, float b, float c) {}
          |""".stripMargin,
        "h2.h"
      )
      cpg.method.fullName.size shouldBe cpg.method.fullName.toSet.size
      cpg.method.nameNot(NamespaceTraversal.globalNamespaceName).fullName.sorted.l shouldBe List(
        "foo",
        "foo<duplicate>0",
        "main"
      )
    }

    "create truly unique method fullnames and bindings for templated C++ functions" in {
      val cpg = code(
        """
          |class Foo {
          |  public:
          |    template<typename Bar, Kind k>
          |    bool foo(Bar x) { return true; }
          |
          |    template<typename Bar>
          |    bool foo(Bar x) { return false; }
          |}
          |""".stripMargin,
        "main.cpp"
      )
      cpg.method.fullName.size shouldBe cpg.method.fullName.toSet.size
      // the two templates differ in their template heads, so they have different full names
      cpg.method.nameNot(NamespaceTraversal.globalNamespaceName).fullName.sorted.l shouldBe List(
        "Foo.foo:bool(@T0)<template<typename,Kind>>",
        "Foo.foo:bool(@T0)<template<typename>>"
      )
      cpg.binding.l.map(b => (b.methodFullName, b.name, b.signature)) shouldBe List(
        ("Foo.foo:bool(@T0)<template<typename,Kind>>", "foo", "bool(@T0)<template<typename,Kind>>"),
        ("Foo.foo:bool(@T0)<template<typename>>", "foo", "bool(@T0)<template<typename>>")
      )
    }

    "respect method fullnames for const C++ functions" in {
      val cpg = code(
        """
          |class Foo {
          |  public:
          |    int foo(int a) { return 0; }
          |    int foo(int a) const { return 0; }
          |}
          |
          |void main() {
          |  Foo f1 = new Foo();
          |  const Foo f2 = new Foo();
          |  f1.foo(1);
          |  f2.foo(2);
          |}
          |""".stripMargin,
        "main.cpp"
      )
      cpg.method.fullName.size shouldBe cpg.method.fullName.toSet.size
      cpg.method.nameExact("foo").fullName.sorted.l shouldBe List("Foo.foo:int(int)", "Foo.foo:int(int)<const>")
      val List(call1, call2) = cpg.call.name("foo").sortBy(_.lineNumber).l
      call1.methodFullName shouldBe "Foo.foo:int(int)"
      call2.methodFullName shouldBe "Foo.foo:int(int)<const>"
    }

    "fix calls to static function in the same file correctly" in {
      val cpg = code(
        """
          |void f(void);
          |static void sf() { }
          |void a() {
          |  f();
          |  sf();
          |}
          |""".stripMargin,
        "a.c"
      ).moreCode(
        """
          |void a(void);
          |void f() {}
          |static void sf() {}
          |void m() {
          |  f();
          |  sf();
          |}
          |void main() {
          |  m();
          |  a();
          |}
          |""".stripMargin,
        "main.c"
      )
      cpg.method.fullName.size shouldBe cpg.method.fullName.toSet.size
      cpg.method.nameNot("<global>").map(m => (m.fullName, m.filename)).sorted.l shouldBe List(
        ("a", "a.c"),
        ("f", "main.c"),
        ("m", "main.c"),
        ("main", "main.c"),
        ("sf", "a.c"),
        ("sf<duplicate>0", "main.c")
      )
      cpg.call
        .map(c =>
          s"${c.name} in ${c.file.map(_.name).head} -> CALL -> ${c.methodFullName} in ${c.staticCallOut.filename.head}"
        )
        .sorted
        .l shouldBe List(
        "a in main.c -> CALL -> a in a.c",
        "f in a.c -> CALL -> f in main.c",
        "f in main.c -> CALL -> f in main.c",
        "m in main.c -> CALL -> m in main.c",
        "sf in a.c -> CALL -> sf in a.c",
        "sf in main.c -> CALL -> sf<duplicate>0 in main.c" // fixed call here, keeping its name
      )
    }

    "prefer the method with a body when two methods share a fullName" in {
      val cpg = code(
        """
          |void sink(char c);
          |#ifdef USE_SAFE
          |void handle(char* s, int n) { char b[4]; if (n < 4) { sink(b[n]); } }
          |#else
          |void handle(char* s, int n) { char b[4]; sink(b[n]); }
          |#endif
          |void caller(char* s) { handle(s, 99); }
          |""".stripMargin,
        "main.c"
      )
      cpg.method.fullName.size shouldBe cpg.method.fullName.toSet.size
      val List(defined) = cpg.method.fullNameExact("handle").l
      defined.lineNumber shouldBe Some(6)
      defined.block.astChildren.size shouldBe 3
      val List(inactive) = cpg.method.fullNameExact("handle<duplicate>0").l
      inactive.lineNumber shouldBe Some(4)
      inactive.block.astChildren.size shouldBe 0
      val List(resolved) = cpg.call.nameExact("handle").staticCallOut.l
      resolved.lineNumber shouldBe Some(6)
    }

    "keep the alias of a typedef that shares its struct's name on its own file's struct" in {
      val cpg = code("typedef struct S { int a; int b; } S;", "a.c")
        .moreCode("typedef struct S { int x; } S;", "b.c")
      cpg.typeDecl
        .nameExact("S")
        .map(typeDecl =>
          (
            typeDecl.filename,
            typeDecl.fullName,
            typeDecl.aliasTypeFullName,
            typeDecl.member.name.l.sorted.mkString(",")
          )
        )
        .sorted
        .l shouldBe List(
        ("a.c", "S", None, "a,b"),
        ("a.c", "S<duplicate>0", Some("S"), "a,b"),
        ("b.c", "S<duplicate>1", None, "x"),
        ("b.c", "S<duplicate>2", Some("S<duplicate>1"), "x")
      )
    }

    "keep a struct and its typedef aliased to each other when both names are made unique" in {
      val cpg = code("typedef struct _reg { int index; int high; int low; } reg;", "a.c")
        .moreCode("typedef struct _reg { int index; int rd; int wr; } reg;", "b.c")
      cpg.typeDecl
        .nameExact("_reg", "reg")
        .map(typeDecl => (typeDecl.filename, typeDecl.name, typeDecl.fullName, typeDecl.aliasTypeFullName))
        .sorted
        .l shouldBe List(
        ("a.c", "_reg", "_reg", Some("reg")),
        ("a.c", "reg", "reg", Some("_reg")),
        ("b.c", "_reg", "_reg<duplicate>0", Some("reg<duplicate>0")),
        ("b.c", "reg", "reg<duplicate>0", Some("_reg<duplicate>0"))
      )
      cpg.typeDecl
        .nameExact("reg")
        .map(typeDecl => (typeDecl.filename, typeDecl.aliasedType.referencedTypeDecl.filename.l.mkString(",")))
        .sorted
        .l shouldBe List(("a.c", "a.c"), ("b.c", "b.c"))
      cpg.typeDecl
        .nameExact("_reg")
        .map(typeDecl => (typeDecl.filename, typeDecl.member.name.l.sorted.mkString(",")))
        .sorted
        .l shouldBe List(("a.c", "high,index,low"), ("b.c", "index,rd,wr"))
    }

    "keep a struct on its own members when its typedef's name is made unique" in {
      val cpg = code("typedef int reg;", "a.c")
        .moreCode("typedef struct _reg { int index; int rd; int wr; } reg;", "b.c")
      inside(cpg.typeDecl.nameExact("_reg").l) { case List(structDecl) =>
        structDecl.fullName shouldBe "_reg"
        structDecl.aliasTypeFullName shouldBe Some("reg<duplicate>0")
        structDecl.member.name.l.sorted shouldBe List("index", "rd", "wr")
      }
    }
  }

}
