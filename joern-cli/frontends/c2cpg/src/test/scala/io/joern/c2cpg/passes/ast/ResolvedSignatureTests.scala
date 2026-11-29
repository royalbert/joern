package io.joern.c2cpg.passes.ast

import io.joern.c2cpg.parser.FileDefaults
import io.joern.c2cpg.testfixtures.C2CpgSuite
import io.shiftleft.semanticcpg.language.*

class ResolvedSignatureTests extends C2CpgSuite(fileSuffix = FileDefaults.CppExt) {

  implicit val resolver: NoResolve.type = NoResolve

  "A parameter of a type CDT cannot resolve, or with no name" should {
    val cpg = code("""
        |typedef unsigned long size_t;
        |void keep(Missing m) {}
        |void count(size_t);
        |void use(Missing m) { keep(m); count(1); }
        |""".stripMargin)

    "keep the declared spelling where CDT cannot resolve the type, and resolve an unnamed one" in {
      cpg.call.nameExact("keep").l.map(call => call.methodFullName -> call.callee.isExternal.l) shouldBe List(
        "keep:void(Missing)" -> List(false)
      )
      cpg.call.nameExact("count").l.map(call => call.methodFullName -> call.callee.isExternal.l) shouldBe List(
        "count:void(unsigned long)" -> List(false)
      )
    }
  }

  "A reference to a function that returns a typedef" should {
    val cCpg = code(
      """
        |typedef unsigned int uid_t;
        |uid_t get_uid(void) { return 0; }
        |void use(void) { uid_t (*fp)(void) = get_uid; }
        |""".stripMargin,
      "c.c"
    )
    val cppCpg = code("""
        |typedef unsigned int uid_t;
        |uid_t get_uid() { return 0; }
        |void use() { uid_t (*fp)() = get_uid; }
        |""".stripMargin)

    "have the type of its method's return, in C and in C++" in {
      List(cCpg, cppCpg).foreach { cpg =>
        val List(returnType) = cpg.method.nameExact("get_uid").methodReturn.typeFullName.l
        returnType shouldBe "unsigned int"
        cpg.method.nameExact("use").ast.isMethodRef.typeFullName.l shouldBe List(returnType)
      }
    }
  }
}

class ResolvedSignatureReturnTests extends C2CpgSuite(FileDefaults.CppExt) {

  implicit val resolver: NoResolve.type = NoResolve

  "A call of a function with a deduced return declared in a header and defined in another file" should {
    val cpg = code("auto mk();\nauto mk2(int a);\nauto none();\n", "h.hpp")
      .moreCode("#include \"h.hpp\"\nauto mk() { return 1; }\nlong mk2(long a) { return a; }\n", "a.cpp")
      .moreCode("#include \"h.hpp\"\nvoid use() { mk(); mk2(1); none(); }\n", "b.cpp")

    "be named as the declaration's one definition, and link to it" in {
      cpg.call.nameExact("mk").l.map(call => call.methodFullName -> call.callee.filename.l) shouldBe List(
        "mk:int()" -> List("a.cpp")
      )
    }
  }
}
