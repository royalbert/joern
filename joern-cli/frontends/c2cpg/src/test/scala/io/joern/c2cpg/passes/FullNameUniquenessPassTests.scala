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

    "keep a typedef's alias on the union that its file only declares" in {
      val cpg = code("#include \"chip1/ulp.h\"\nint f(insn_t r) { return r.macro; }\n", "main.c")
        .moreCode("union insn;\ntypedef union insn insn_t;\n", "common.h")
        .moreCode("#include \"../common.h\"\nunion insn { int macro; int a; };\n", "chip1/ulp.h")
        .moreCode("#include \"../common.h\"\nunion insn { int macro; int b; };\n", "chip2/ulp.h")
      cpg.typeDecl
        .nameExact("insn")
        .map(typeDecl =>
          (
            typeDecl.filename.replace(java.io.File.separatorChar, '/'),
            typeDecl.fullName,
            typeDecl.member.name.l.sorted.mkString(",")
          )
        )
        .sorted
        .l shouldBe List(
        ("chip1/ulp.h", "insn", "a,macro"),
        ("chip2/ulp.h", "insn<duplicate>0", "b,macro"),
        ("common.h", "insn<duplicate>1", "")
      )
      // common.h's own translation unit only declares the union, and each chip's header completes it differently
      cpg.typeDecl.nameExact("insn_t").aliasTypeFullName.l shouldBe List("insn<duplicate>1")
    }

    "keep a typedef's alias on the struct that its file includes" in {
      val cpg = code(
        "#include \"b/declared.h\"\n#include \"b/undeclared.h\"\nint f(cfg_t c, cfg2_t d) { return c.y + d.z; }\n",
        "main.c"
      ).moreCode("struct cfg { int x; };\nenum mode { OFF };\n", "a/board.h")
        .moreCode("struct cfg { int y; int z; };\nenum mode { LOW, HIGH };\n", "b/cfg.h")
        .moreCode("#include \"cfg.h\"\nstruct cfg;\ntypedef struct cfg cfg_t;\n", "b/declared.h")
        .moreCode("#include \"cfg.h\"\ntypedef struct cfg cfg2_t;\ntypedef enum mode mode_t;\n", "b/undeclared.h")
        .moreCode("#include \"declared.h\"\ntypedef cfg_t cfg3_t;\n", "b/retyped.h")
      cpg.typeDecl
        .nameExact("cfg")
        .map(typeDecl => (typeDecl.filename.replace(java.io.File.separatorChar, '/'), typeDecl.fullName))
        .sorted
        .l shouldBe List(("a/board.h", "cfg"), ("b/cfg.h", "cfg<duplicate>0"), ("b/declared.h", "cfg<duplicate>1"))
      cpg.typeDecl
        .nameExact("cfg_t", "cfg2_t", "cfg3_t")
        .map(typeDecl => (typeDecl.name, typeDecl.aliasTypeFullName, typeDecl.member.name.l.sorted.mkString(",")))
        .sorted
        .l shouldBe List(
        ("cfg2_t", Some("cfg<duplicate>0"), "y,z"),
        ("cfg3_t", Some("cfg<duplicate>0"), "y,z"),
        ("cfg_t", Some("cfg<duplicate>0"), "y,z")
      )
      inside(cpg.typeDecl.nameExact("mode_t").l) { case List(typedefDecl) =>
        typedefDecl.aliasTypeFullName shouldBe Some("mode<duplicate>0")
        typedefDecl.member.name.l.sorted shouldBe List("HIGH", "LOW")
      }
    }

    "keep a typedef's alias on the declaration of its struct that the typedef's file sees" in {
      val cpg = code("struct S { int x; };\nvoid fa(struct S p) {}\n", "a.c")
        .moreCode("#include \"h.h\"\nstruct S { int *q; };\nvoid fb(T p) {}\n", "b.c")
        .moreCode("struct S;\ntypedef struct S T;\n", "h.h")
        .moreCode("struct U { int x; };\n", "c.c")
        .moreCode("typedef struct U U;\nstruct U { int *q; };\n", "d.c")
        .moreCode("typedef struct U U;\n", "u.h")
      cpg.typeDecl.nameExact("S").map(typeDecl => (typeDecl.filename, typeDecl.fullName)).sorted.l shouldBe List(
        ("a.c", "S"),
        ("b.c", "S<duplicate>0"),
        ("h.h", "S<duplicate>1")
      )
      cpg.typeDecl.nameExact("T").aliasTypeFullName.l shouldBe List("S<duplicate>1")
      // the typedef in u.h names the struct its own line declares, not c.c's or d.c's definition
      cpg.typeDecl
        .nameExact("U")
        .filter(_.aliasTypeFullName.nonEmpty)
        .map { typedefDecl =>
          val aliased = cpg.typeDecl.fullNameExact(typedefDecl.aliasTypeFullName.toList*).l
          (typedefDecl.filename, aliased.map(_.filename).mkString(","), aliased.flatMap(_.member.name).mkString(","))
        }
        .sorted
        .l shouldBe List(("d.c", "d.c", "q"), ("u.h", "u.h", ""))
    }

    "keep the alias of a typedef of an array or a pointer on its own file's struct" in {
      val cpg = code(
        "struct S { int x; };\ntypedef struct S SA[2];\ntypedef struct S *SP;\ntypedef SA SAA[3];\n",
        "a.c"
      )
        .moreCode("struct S { int *q; };\ntypedef struct S SA[2];\ntypedef struct S *SP;\ntypedef SA SAA[3];\n", "b.c")
      cpg.typeDecl
        .nameExact("SA", "SP", "SAA")
        .map(typeDecl => (typeDecl.filename, typeDecl.name, typeDecl.aliasTypeFullName))
        .sorted
        .l shouldBe List(
        ("a.c", "SA", Some("S[2]")),
        ("a.c", "SAA", Some("SA[3]")),
        ("a.c", "SP", Some("S*")),
        ("b.c", "SA", Some("S<duplicate>0[2]")),
        ("b.c", "SAA", Some("SA<duplicate>0[3]")),
        ("b.c", "SP", Some("S<duplicate>0*"))
      )
    }

    "keep the alias of a using alias of an alias on its own file's alias" in {
      val cpg = code("struct S { int x; };\nusing A = S;\nusing B = A;\n", "a.cpp")
        .moreCode("struct S { int *q; };\nusing A = S;\nusing B = A;\n", "b.cpp")
      cpg.typeDecl
        .nameExact("B")
        .map(typeDecl => (typeDecl.filename, typeDecl.aliasTypeFullName))
        .sorted
        .l shouldBe List(("a.cpp", Some("A")), ("b.cpp", Some("A<duplicate>0")))
    }

    "keep a typedef's alias on its own file's struct when both are declared on one line" in {
      val cpg = code("typedef struct q q; struct q { int x; };\n", "a.c")
        .moreCode("typedef struct q q; struct q { int *p; };\n", "b.c")
      cpg.typeDecl
        .nameExact("q")
        .filter(_.aliasTypeFullName.nonEmpty)
        .map(typedefDecl =>
          (
            typedefDecl.filename,
            cpg.typeDecl.fullNameExact(typedefDecl.aliasTypeFullName.toList*).member.name.mkString(",")
          )
        )
        .sorted
        .l shouldBe List(("a.c", "x"), ("b.c", "p"))
    }

    "keep a typedef's alias on the definition that follows a declaration of its struct" in {
      val cpg = code(
        "struct S;\ntypedef struct S S_t;\nstruct S { int a; int b; };\nint f(S_t v) { return v.a + v.b; }\n",
        "s.c"
      )
      cpg.typeDecl.nameExact("S").map(typeDecl => (typeDecl.lineNumber, typeDecl.fullName)).sorted.l shouldBe List(
        (Some(1), "S"),
        (Some(3), "S<duplicate>0")
      )
      inside(cpg.typeDecl.nameExact("S_t").l) { case List(typedefDecl) =>
        typedefDecl.aliasTypeFullName shouldBe Some("S<duplicate>0")
        typedefDecl.member.name.l.sorted shouldBe List("a", "b")
      }
      cpg.fieldAccess.referencedMember.name.l.sorted shouldBe List("a", "b")
    }

    "type each use of a typedef name with the typedef its own file sees" in {
      val cpg = code(
        """
          |typedef int Value;
          |Value first(Value v) { Value w = v; return w; }
          |""".stripMargin,
        "a.c"
      ).moreCode(
        """
          |typedef int *Value;
          |struct Holder { Value held; Value *many; };
          |Value second(Value v) { Value w = v; return w; }
          |""".stripMargin,
        "b.c"
      )
      cpg.typeDecl.nameExact("Value").map(typeDecl => (typeDecl.filename, typeDecl.fullName)).sorted.l shouldBe List(
        ("a.c", "Value"),
        ("b.c", "Value<duplicate>0")
      )
      cpg.method.nameExact("first").parameter.typeFullName.l shouldBe List("Value")
      cpg.method.nameExact("first").local.typeFullName.l shouldBe List("Value")
      // a return is typed with the type its own file's typedef names, as the method's signature spells it
      cpg.method.nameExact("first").methodReturn.typeFullName.l shouldBe List("int")
      cpg.method.nameExact("second").parameter.typeFullName.l shouldBe List("Value<duplicate>0")
      cpg.method.nameExact("second").local.typeFullName.l shouldBe List("Value<duplicate>0")
      cpg.method.nameExact("second").methodReturn.typeFullName.l shouldBe List("int*")
      cpg.method.nameExact("second").ast.isIdentifier.typeFullName.distinct.l shouldBe List("Value<duplicate>0")
      cpg.typeDecl.nameExact("Holder").member.map(member => (member.name, member.typeFullName)).sorted.l shouldBe List(
        ("held", "Value<duplicate>0"),
        ("many", "Value<duplicate>0*")
      )
      cpg.typ.fullNameExact("Value<duplicate>0", "Value<duplicate>0*").fullName.sorted.l shouldBe List(
        "Value<duplicate>0",
        "Value<duplicate>0*"
      )
      cpg.method.nameExact("second").parameter.evalTypeOut.fullName.l shouldBe List("Value<duplicate>0")
    }

    "type a use of a typedef name with the typedef in the header its file includes" in {
      val cpg = code("typedef int Value;", "a.h")
        .moreCode("typedef int *Value;", "b.h")
        .moreCode(
          """
            |#include "b.h"
            |void useB(Value v) { }
            |""".stripMargin,
          "b.c"
        )
        .moreCode(
          """
            |#include "a.h"
            |void useA(Value v) { }
            |""".stripMargin,
          "c.c"
        )
      cpg.typeDecl.nameExact("Value").map(typeDecl => (typeDecl.filename, typeDecl.fullName)).sorted.l shouldBe List(
        ("a.h", "Value"),
        ("b.h", "Value<duplicate>0")
      )
      cpg.method.nameExact("useA").parameter.typeFullName.l shouldBe List("Value")
      cpg.method.nameExact("useB").parameter.typeFullName.l shouldBe List("Value<duplicate>0")
    }

    "type each use of a struct tag with the struct its own file defines" in {
      val cpg = code(
        """
          |struct Same { int x; };
          |void first(struct Same s) { struct Same t = s; }
          |""".stripMargin,
        "a.c"
      ).moreCode(
        """
          |struct Same { int *x; };
          |void second(struct Same s) { struct Same t = s; }
          |""".stripMargin,
        "b.c"
      )
      cpg.method.nameExact("first").parameter.typeFullName.l shouldBe List("Same")
      cpg.method.nameExact("first").local.typeFullName.l shouldBe List("Same")
      cpg.method.nameExact("second").parameter.typeFullName.l shouldBe List("Same<duplicate>0")
      cpg.method.nameExact("second").local.typeFullName.l shouldBe List("Same<duplicate>0")
      cpg.method.nameExact("second").parameter.evalTypeOut.referencedTypeDecl.member.typeFullName.l shouldBe List(
        "int*"
      )
    }

    "type a use of a typedef that shares its struct's name with its own file's struct" in {
      val cpg = code(
        """
          |typedef struct S { int a; } S;
          |void first(S s) { }
          |""".stripMargin,
        "a.c"
      ).moreCode(
        """
          |typedef struct S { int *x; } S;
          |void second(S s) { }
          |""".stripMargin,
        "b.c"
      )
      val List(firstType)  = cpg.method.nameExact("first").parameter.typeFullName.l
      val List(secondType) = cpg.method.nameExact("second").parameter.typeFullName.l
      cpg.typeDecl.fullNameExact(firstType).filename.l shouldBe List("a.c")
      cpg.typeDecl.fullNameExact(secondType).filename.l shouldBe List("b.c")
      cpg.typeDecl.fullNameExact(secondType).member.name.l shouldBe List("x")
    }

    "leave a use alone when its file sees no declaration of the name" in {
      val cpg = code("typedef int Value;", "a.c")
        .moreCode("typedef int *Value;", "b.c")
        .moreCode("void unseen(Value v) { }", "c.c")
      cpg.method.nameExact("unseen").parameter.typeFullName.l shouldBe List("Value")
    }

    "type each use of a name that is both a struct tag and an unrelated typedef with the declaration it names" in {
      val cpg = code(
        """
          |typedef long value;
          |struct value { int *p; };
          |struct holder { struct value tagged; value plain; };
          |void takeTag(struct value v) { struct value w = v; }
          |void takeTypedef(value v) { value w = v; }
          |""".stripMargin,
        "a.c"
      )
      val List(tagType)     = cpg.method.nameExact("takeTag").parameter.typeFullName.l
      val List(typedefType) = cpg.method.nameExact("takeTypedef").parameter.typeFullName.l
      cpg.typeDecl.fullNameExact(tagType).member.name.l shouldBe List("p")
      cpg.typeDecl.fullNameExact(typedefType).aliasTypeFullName.l shouldBe List("long")
      cpg.method.nameExact("takeTag").local.typeFullName.l shouldBe List(tagType)
      cpg.method.nameExact("takeTypedef").local.typeFullName.l shouldBe List(typedefType)
      cpg.method.nameExact("takeTag").ast.isIdentifier.typeFullName.distinct.l shouldBe List(tagType)
      cpg.method.nameExact("takeTypedef").ast.isIdentifier.typeFullName.distinct.l shouldBe List(typedefType)
      cpg.typeDecl.nameExact("holder").member.map(member => (member.name, member.typeFullName)).sorted.l shouldBe List(
        ("plain", typedefType),
        ("tagged", tagType)
      )
    }

    "type a use of a struct tag with the declaration in reach when its file only declares the struct" in {
      val cpg = code("struct S { int *p; };\nvoid first(struct S s) { }", "a.c")
        .moreCode("struct S;", "s.h")
        .moreCode(
          """
            |#include "s.h"
            |void second(struct S *s) { }
            |""".stripMargin,
          "b.c"
        )
      val List(firstType)  = cpg.method.nameExact("first").parameter.typeFullName.l
      val List(secondType) = cpg.method.nameExact("second").parameter.typeFullName.l
      cpg.typeDecl.fullNameExact(firstType).filename.l shouldBe List("a.c")
      cpg.typeDecl.fullNameExact(firstType).member.name.l shouldBe List("p")
      secondType should endWith("*")
      cpg.typeDecl.fullNameExact(secondType.stripSuffix("*")).filename.l shouldBe List("s.h")
      cpg.typeDecl.fullNameExact(secondType.stripSuffix("*")).member shouldBe empty
    }

    "type a use of a C++ nested class named like an unnamed member with the class its own file defines" in {
      val cpg = code(
        "struct O { struct in { int a; }; struct { int b; } in; };\nvoid fa(struct O::in x) { }\n",
        "a.cpp"
      )
        .moreCode("struct O { struct in { int *p; }; struct { int b; } in; };\nvoid fb(struct O::in x) { }\n", "b.cpp")
      val List(ta) = cpg.method.nameExact("fa").parameter.typeFullName.l
      val List(tb) = cpg.method.nameExact("fb").parameter.typeFullName.l
      cpg.typeDecl.fullNameExact(ta).member.name.l shouldBe List("a")
      cpg.typeDecl.fullNameExact(tb).member.name.l shouldBe List("p")
    }

    "type each use of a qualified C++ name with the declaration its own file sees" in {
      val cpg = code(
        """
          |namespace ns { struct S { int x; }; typedef int T; }
          |struct Outer { struct Inner { int y; }; };
          |void first(ns::S s, ns::T t, Outer::Inner i) { }
          |""".stripMargin,
        "a.cpp"
      ).moreCode(
        """
          |namespace ns { struct S { int *x; }; typedef int *T; }
          |struct Outer { struct Inner { int *y; }; };
          |void second(ns::S s, ns::T t, Outer::Inner i) { }
          |""".stripMargin,
        "b.cpp"
      )
      cpg.method.nameExact("first").parameter.typeFullName.l shouldBe List("ns.S", "ns.T", "Outer.Inner")
      cpg.method.nameExact("second").parameter.typeFullName.l shouldBe List(
        "ns.S<duplicate>0",
        "ns.T<duplicate>0",
        "Outer.Inner<duplicate>0"
      )
      cpg.typeDecl.fullNameExact("ns.S<duplicate>0").member.typeFullName.l shouldBe List("int*")
      cpg.typeDecl.fullNameExact("ns.T<duplicate>0").aliasTypeFullName.l shouldBe List("int*")
      cpg.typeDecl.fullNameExact("Outer.Inner<duplicate>0").member.typeFullName.l shouldBe List("int*")
    }

    "type the parameters of a function that is only declared with the declaration its file sees" in {
      val cpg = code("typedef int Value;\nvoid first(Value v) { }", "a.c")
        .moreCode("typedef int *Value;\nValue onlyDeclared(Value v);\nvoid caller() { onlyDeclared(0); }", "b.c")
      cpg.method.nameExact("onlyDeclared").parameter.typeFullName.l shouldBe List("Value<duplicate>0")
      cpg.method.nameExact("onlyDeclared").methodReturn.typeFullName.l shouldBe List("int*")
    }

    "type each use of a typedef declared in a function body with that typedef" in {
      val cpg = code(
        """
          |typedef int T;
          |void caller(int k) {
          |  typedef int *T;
          |  T v = &k;
          |  void inner(T t) { }
          |  inner(v);
          |}
          |void other(T t) { }
          |""".stripMargin,
        "a.c"
      )
      cpg.typeDecl.nameExact("T").map(typeDecl => (typeDecl.fullName, typeDecl.aliasTypeFullName)).sorted.l shouldBe
        List(("T", Some("int")), ("T<duplicate>0", Some("int*")))
      cpg.method.nameExact("inner").parameter.typeFullName.l shouldBe List("T<duplicate>0")
      cpg.method.nameExact("caller").local.nameExact("v").typeFullName.l shouldBe List("T<duplicate>0")
      cpg.method.nameExact("other").parameter.typeFullName.l shouldBe List("T")
    }

    "type each use of a struct declared in a function body with that struct" in {
      val cpg = code(
        """
          |struct L { int x; };
          |void caller(int k) {
          |  struct L { int *p; };
          |  void inner(struct L l) { *l.p = 1; }
          |  struct L v = { &k };
          |  inner(v);
          |}
          |void other(struct L l) { }
          |""".stripMargin,
        "a.c"
      )
      cpg.method.nameExact("inner").parameter.typeFullName.l shouldBe List("caller.L")
      cpg.typeDecl.fullNameExact("caller.L").member.name.l shouldBe List("p")
      cpg.method.nameExact("caller").local.nameExact("v").typeFullName.l shouldBe List("caller.L")
      cpg.method.nameExact("other").parameter.typeFullName.l shouldBe List("L")
    }

    "keep a typedef in a function body of a struct the body declares on that struct" in {
      val cpg = code(
        """
          |struct L { int x; };
          |void caller(int k) {
          |  struct L { int *p; };
          |  typedef struct L LT;
          |  typedef struct L LA[1];
          |  struct M { LA a; };
          |  void inner(LT l) { *l.p = 1; }
          |  LT v = { &k };
          |  inner(v);
          |}
          |""".stripMargin,
        "a.c"
      )
      cpg.typeDecl.nameExact("LT").aliasTypeFullName.l shouldBe List("caller.L")
      cpg.typeDecl.nameExact("LA").aliasTypeFullName.l shouldBe List("caller.L[1]")
      cpg.typeDecl.fullNameExact("caller.L").member.name.l shouldBe List("p")
    }

    "type the access to an enumerator of each file's unnamed enum with that file's enum" in {
      val cpg = code("enum { A1, B1 };\nint fa() { return B1; }\n", "a.c")
        .moreCode("enum { A2, B2 };\nint fb() { return B2; }\n", "b.c")
        .moreCode("enum { A3, B3 };\nint fc() { return B3; }\n", "c.c")
      val enums = cpg.typeDecl.nameExact("<enum>0").map(typeDecl => typeDecl.filename -> typeDecl.fullName).toMap
      enums.size shouldBe 3
      List("fa" -> "a.c", "fb" -> "b.c", "fc" -> "c.c").foreach { case (method, file) =>
        cpg.method.nameExact(method).ast.isTypeRef.typeFullName.l shouldBe List(enums(file))
        cpg.fieldAccess.where(_.method.nameExact(method)).referencedMember.typeDecl.filename.l shouldBe List(file)
      }
    }

    "type each use of a C++ local class with that class" in {
      val cpg = code(
        """
          |struct L { int x; };
          |void caller(int k) {
          |  struct L { int *p; };
          |  struct H { static void f(L l) { } };
          |  L v{&k};
          |  H::f(v);
          |}
          |void other(L l) { }
          |""".stripMargin,
        "a.cpp"
      )
      val List(local) = cpg.method.nameExact("f").parameter.nameExact("l").typeFullName.l
      cpg.typeDecl.fullNameExact(local).member.name.l shouldBe List("p")
      cpg.method.nameExact("caller").local.nameExact("v").typeFullName.l shouldBe List(local)
      val List(outer) = cpg.method.nameExact("other").parameter.typeFullName.l
      cpg.typeDecl.fullNameExact(outer).member.name.l shouldBe List("x")
    }

    "type each use of a C++ using alias with the alias its own file sees" in {
      val cpg = code("using V = int;\nstruct S { int x; };\nusing B = S;\nvoid fa(V p, B b) {}\n", "a.cpp")
        .moreCode("using V = int*;\nstruct S { int *q; };\nusing B = S;\nvoid fb(V p, B b) {}\n", "b.cpp")
      cpg.method.nameExact("fa").parameter.typeFullName.l shouldBe List("V", "B")
      cpg.method.nameExact("fb").parameter.typeFullName.l shouldBe List("V<duplicate>0", "B<duplicate>0")
      cpg.typeDecl.fullNameExact("V<duplicate>0").aliasTypeFullName.l shouldBe List("int*")
      cpg.typeDecl.fullNameExact("B<duplicate>0").aliasTypeFullName.l shouldBe List("S<duplicate>0")
    }
  }

}
