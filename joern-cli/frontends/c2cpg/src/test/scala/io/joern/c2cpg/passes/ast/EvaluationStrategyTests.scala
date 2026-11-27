package io.joern.c2cpg.passes.ast

import io.joern.c2cpg.testfixtures.C2CpgSuite
import io.shiftleft.codepropertygraph.generated.EvaluationStrategies.{BY_REFERENCE, BY_SHARING, BY_VALUE}
import io.shiftleft.semanticcpg.language.*

class EvaluationStrategyTests extends C2CpgSuite {

  "The parameters of a C function and a macro" should {
    val cpg = code("""
        |typedef int *ptr_t;
        |struct Node { struct Node *next; };
        |#define RESET(x) x = 0
        |void f(int i, int *ip, ptr_t pt, int a[4], int (*cb)(int), struct Node n, unknown_t u, ...) {
        |  RESET(i);
        |}
        |int k(r) int r; { return r; }
        |""".stripMargin)

    "be by value for every function parameter, pointers included, and by reference for a macro's" in {
      cpg.method.nameExact("f").parameter.map(p => p.name -> p.evaluationStrategy).toMap shouldBe Map(
        "i"        -> BY_VALUE,
        "ip"       -> BY_VALUE,
        "pt"       -> BY_VALUE,
        "a"        -> BY_VALUE,
        "cb"       -> BY_VALUE,
        "n"        -> BY_VALUE,
        "u"        -> BY_VALUE,
        "<param>8" -> BY_VALUE
      )
      cpg.method.nameExact("k").parameter.evaluationStrategy.l shouldBe List(BY_VALUE)
      cpg.method.nameExact("RESET").parameter.evaluationStrategy.l shouldBe List(BY_REFERENCE)
    }
  }

  "The parameters of a C++ function" should {
    val cpg = code(
      """
        |using ref_t = int&;
        |struct Value { int x; };
        |void f(int &r, const int &cr, int &&rr, ref_t tr, int *&pr, int (&ar)[4], Value v, int *p, int &last, ...) {}
        |void declared(int &, Value);
        |template <typename T> void t(T byValue, T &byRef, T &&forward) {}
        |template <typename... Args> void pack(Args &&...args) {}
        |template <typename... Args> void copies(Args... args) {}
        |struct S { void m(int &r, int v) {} };
        |auto lambda = [](int &r, int v) {};
        |""".stripMargin,
      "Test0.cpp"
    )

    "be by reference for a reference and by value otherwise, pointers included" in {
      cpg.method.nameExact("f").parameter.map(p => p.name -> p.evaluationStrategy).toMap shouldBe Map(
        "r"         -> BY_REFERENCE,
        "cr"        -> BY_REFERENCE,
        "rr"        -> BY_REFERENCE,
        "tr"        -> BY_REFERENCE,
        "pr"        -> BY_REFERENCE,
        "ar"        -> BY_REFERENCE,
        "v"         -> BY_VALUE,
        "p"         -> BY_VALUE,
        "last"      -> BY_REFERENCE,
        "<param>10" -> BY_VALUE
      )
    }

    "keep their strategy in the output parameter" in {
      cpg.method.nameExact("f").parameter.nameExact("r").asOutput.evaluationStrategy.l shouldBe List(BY_REFERENCE)
    }

    "be decided for a declaration without parameter names" in {
      cpg.method.nameExact("declared").parameter.sortBy(_.index).evaluationStrategy.l shouldBe List(
        BY_REFERENCE,
        BY_VALUE
      )
    }

    "be by reference for a reference to a template parameter, and for a pack of them" in {
      cpg.method.nameExact("t").parameter.map(p => p.name -> p.evaluationStrategy).toMap shouldBe Map(
        "byValue" -> BY_VALUE,
        "byRef"   -> BY_REFERENCE,
        "forward" -> BY_REFERENCE
      )
      cpg.method.nameExact("pack").parameter.evaluationStrategy.l shouldBe List(BY_REFERENCE, BY_REFERENCE)
      cpg.method.nameExact("copies").parameter.evaluationStrategy.l.distinct shouldBe List(BY_VALUE)
    }

    "keep this by sharing" in {
      cpg.method.nameExact("m").parameter.map(p => p.name -> p.evaluationStrategy).toMap shouldBe Map(
        "this" -> BY_SHARING,
        "r"    -> BY_REFERENCE,
        "v"    -> BY_VALUE
      )
    }

    "be decided for a lambda" in {
      cpg.method.nameExact("<lambda>0").parameter.map(p => p.name -> p.evaluationStrategy).toMap shouldBe Map(
        "r" -> BY_REFERENCE,
        "v" -> BY_VALUE
      )
    }
  }

  "The parameters of an abbreviated function template" should {
    val cpg = code(
      """
        |void refs(auto &x, auto &&y, const auto &z, auto v, auto *p, auto (&a)[4], int &(*f)());
        |void keep(auto &...xs) {}
        |void copies(auto... xs) {}
        |""".stripMargin,
      "Test0.cpp"
    )

    "be by reference for a reference to a placeholder, and by value otherwise" in {
      cpg.method.nameExact("refs").parameter.map(p => p.name -> p.evaluationStrategy).toMap shouldBe Map(
        "x" -> BY_REFERENCE,
        "y" -> BY_REFERENCE,
        "z" -> BY_REFERENCE,
        "v" -> BY_VALUE,
        "p" -> BY_VALUE,
        "a" -> BY_REFERENCE,
        "f" -> BY_VALUE
      )
    }

    "be by reference for a pack of references to a placeholder" in {
      cpg.method.nameExact("keep").parameter.evaluationStrategy.l shouldBe List(BY_REFERENCE, BY_REFERENCE)
      cpg.method.nameExact("copies").parameter.evaluationStrategy.l.distinct shouldBe List(BY_VALUE)
    }
  }
}
