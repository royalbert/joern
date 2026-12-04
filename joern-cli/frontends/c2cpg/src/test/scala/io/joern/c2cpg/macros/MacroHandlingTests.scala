package io.joern.c2cpg.macros

import io.joern.c2cpg.Config
import io.joern.c2cpg.astcreation.Defines
import io.joern.c2cpg.testfixtures.C2CpgSuite
import io.joern.c2cpg.testfixtures.DataFlowCodeToCpgSuite
import io.joern.dataflowengineoss.language.*
import io.shiftleft.codepropertygraph.generated.DispatchTypes
import io.shiftleft.codepropertygraph.generated.Operators
import io.shiftleft.codepropertygraph.generated.nodes.Block
import io.shiftleft.codepropertygraph.generated.nodes.Call
import io.shiftleft.codepropertygraph.generated.nodes.Identifier
import io.shiftleft.semanticcpg.language.*

class MacroHandlingTests extends C2CpgSuite {

  "MacroHandlingTests1" should {
    val cpg = code("""
       |#define A_MACRO(x,c) (x = 10 + c)
       |int foo() {
       |  int *y;
       |  A_MACRO(*y, 2);
       |  return 10 * y;
       |}
    """.stripMargin).withConfig(Config().withDisableFileContent(false))

    "should correctly expand macro" in {
      val List(x) = cpg.method("foo").call.nameExact(Operators.assignment).l
      x.code shouldBe "*y = 10 + 2"
      x.dispatchType shouldBe DispatchTypes.STATIC_DISPATCH

      val List(macroCall) = cpg.method("foo").call.nameExact("A_MACRO").l
      macroCall.code shouldBe "A_MACRO(*y, 2)"

      val List(macroExpansion) = macroCall.macroExpansion.isCall.l
      macroExpansion shouldBe x

      val List(arg1) = macroCall.argument.isCall.l
      arg1.name shouldBe Operators.indirection
      arg1.code shouldBe "*y"
      arg1.order shouldBe 1
      arg1.argumentIndex shouldBe 1

      val List(identifier) = arg1.argument.isIdentifier.l
      identifier.name shouldBe "y"
      identifier.order shouldBe 1
      identifier.argumentIndex shouldBe 1

      val List(arg2) = macroCall.argument.isLiteral.l
      arg2.code shouldBe "2"
      arg2.order shouldBe 2
      arg2.argumentIndex shouldBe 2
    }

    "should create a METHOD for the expanded macro" in {
      val List(m) = cpg.method.name("A_MACRO").l
      m.fullName shouldBe "Test0.c:A_MACRO:ANY(2)"
      m.filename shouldBe "Test0.c"
      m.code shouldBe "#define A_MACRO(x,c) (x = 10 + c)"
      m.lineNumber shouldBe Option(2)
      m.lineNumberEnd shouldBe Option(2)
      m.columnNumber shouldBe Option(1)
      m.columnNumberEnd shouldBe Option(33)
      m.offset shouldBe Some(1)
      m.offsetEnd shouldBe Some(34)
      m.content shouldBe Some("#define A_MACRO(x,c) (x = 10 + c)")
      val List(param1, param2) = m.parameter.l.sortBy(_.order)
      param1.name shouldBe "p1"
      param2.name shouldBe "p2"
    }

  }

  "MacroHandlingTests2" should {
    val cpg = code("""
       |#define A_MACRO(x) (x = A_SECOND_MACRO(x))
       |#define A_SECOND_MACRO(x) (x+1)
       |int foo() {
       | int y;
       | A_MACRO(y);
       | return 10 * y;
       |}
    """.stripMargin)

    "should correctly expand macro inside macro" in {
      val List(x) = cpg.method("foo").call.nameExact(Operators.assignment).l
      x.code shouldBe "y = (y + 1)"

      val List(identifier) = x.argument.isIdentifier.l
      identifier.code shouldBe "y"
      identifier.argumentIndex shouldBe 1
      val List(call2) = x.argument.isCall.l
      call2.code shouldBe "y + 1"
      call2.argumentIndex shouldBe 2

      val List(arg1) = call2.argument.isIdentifier.l
      arg1.name shouldBe "y"
      arg1.order shouldBe 1
      arg1.argumentIndex shouldBe 1

      val List(arg2) = call2.argument.isLiteral.l
      arg2.code shouldBe "1"
      arg2.order shouldBe 2
      arg2.argumentIndex shouldBe 2
    }
  }

  "MacroHandlingTests3" should {
    val cpg = code("""
       |#define A_MACRO(x) (printf(x))
       |int foo() {
       |int y;
       |A_MACRO(y);
       |return 10 * y;
       |}
    """.stripMargin)

    "should correctly expand macro inside macro" in {
      val List(x) = cpg.method("foo").call.nameExact("printf").l
      x.code shouldBe "printf(y)"

      val List(arg) = x.argument.isIdentifier.l
      arg.name shouldBe "y"
      arg.argumentIndex shouldBe 1
    }
  }

  "MacroHandlingTests4" should {
    val cpg = code("""
       |#define A_MACRO(dst, code, size)\
     do \
    { \
        if( (i_read) >= (size) ) \
        { \
            dst = (code); \
            p_peek += (size); \
            i_read -= (size); \
        } \
        else \
        { \
            dst = 0; \
            i_read = 0; \
        } \
    } while(0)
       |
       |#define A_MACRO_2() (dst++)
       |
       |int foo() {
       |char * dst, ptr;
       |A_MACRO(dst, ptr, 1);
       |dst++;
       |A_MACRO_2();
       |return 10 * y;
       |}
    """.stripMargin)

    "should correctly include calls to macros" in {
      val List(call1) = cpg.method("foo").call.nameExact("A_MACRO").l
      call1.code shouldBe "A_MACRO(dst, ptr, 1)"
      call1.name shouldBe "A_MACRO"
      call1.methodFullName shouldBe "Test0.c:A_MACRO:ANY(3)"
      call1.lineNumber shouldBe Option(22)
      call1.columnNumber shouldBe Option(1)
      call1.typeFullName shouldBe "ANY"
      call1.dispatchType shouldBe DispatchTypes.INLINED
      call1.code shouldBe "A_MACRO(dst, ptr, 1)"

      val List(arg1, arg2, arg3) = call1.argument.l.sortBy(_.order)
      arg1.code shouldBe "dst"
      arg2.code shouldBe "ptr"
      arg3.code shouldBe "1"

      val List(call2) = cpg.method("foo").call.nameExact("A_MACRO_2").l
      call2.code shouldBe "A_MACRO_2()"
      call2.name shouldBe "A_MACRO_2"
      call2.methodFullName shouldBe "Test0.c:A_MACRO_2:ANY(0)"
      call2.lineNumber shouldBe Option(24)
      call2.columnNumber shouldBe Option(1)
      call2.typeFullName shouldBe "ANY"
      call2.argument.size shouldBe 0
      call2.dispatchType shouldBe DispatchTypes.INLINED
    }
  }

  "MacroHandlingTests5" should {
    val cpg = code("""
       |#define A_MACRO (1)
       |int foo() {
       |  return A_MACRO;
       |}
    """.stripMargin)

    "should correctly include call to macro that is only a constant in a return" in {
      val List(call) = cpg.method("foo").call.l
      call.name shouldBe "A_MACRO"
      call.code shouldBe "A_MACRO"
      call.argument.size shouldBe 0
      val List(macroExpansion) = call.macroExpansion.isLiteral.l
      macroExpansion.code shouldBe "1"
    }
  }

  "MacroHandlingTests6" should {
    val cpg = code("""
       |#define A_MACRO 0x0
       |int foo() {
       |  return A_MACRO;
       |}
    """.stripMargin)

    "should correctly include call to macro that is only a constant (no brackets) in a return" in {
      val List(call) = cpg.method("foo").call.l
      call.name shouldBe "A_MACRO"
      call.code shouldBe "A_MACRO"
      call.argument.size shouldBe 0
      val List(macroExpansion) = call.macroExpansion.isLiteral.l
      macroExpansion.code shouldBe "0x0"
    }

  }

  "MacroHandlingTests7" should {
    val cpg = code("""
        |#define atomic_load_explicit(PTR, MO)					\
        |  __extension__								\
        |  ({									\
        |    __auto_type __atomic_load_ptr = (PTR);				\
        |    __typeof__ (*__atomic_load_ptr) __atomic_load_tmp;			\
        |    __atomic_load (__atomic_load_ptr, &__atomic_load_tmp, (MO));	\
        |    __atomic_load_tmp;							\
        |  })
        |
        |#define atomic_load(PTR)  atomic_load_explicit (PTR, __ATOMIC_SEQ_CST)
        |
        |int foo(int *x) {
        |  if ( atomic_load( &preparser->deactivated ) )
        |    return;
        |  foo();
        |}
    """.stripMargin)

    "should not result in malformed CFGs when expanding a nested macro with block" in {
      cpg.all.collectAll[Block].l.count(b => b._cfgOut.size > 1) shouldBe 0
    }
  }

  "MacroHandlingTests8" should {
    val cpg = code("""
       |#define FLAG_A 1
       |
       |int func(int x) {
       |  if(x & FLAG_A) {
       |    return 0;
       |  } else if (FLAG_A & x) {
       |    return 1;
       |  }
       |}""".stripMargin)

    "should expand the macro on both sides of binary operators" in {
      cpg.call.name(Operators.and).code.l shouldBe List("x & FLAG_A", "FLAG_A & x")
      val List(andCall1, andCall2) = cpg.call.name(Operators.and).l
      val List(andCall1Arg1)       = andCall1.argument.isIdentifier.l
      andCall1Arg1.name shouldBe "x"
      val List(andCall1Arg2) = andCall1.argument.isCall.l
      andCall1Arg2.name shouldBe "FLAG_A"
      val List(andCall2Arg1) = andCall2.argument.isCall.l
      andCall2Arg1.name shouldBe "FLAG_A"
      val List(andCall2Arg2) = andCall2.argument.isIdentifier.l
      andCall2Arg2.name shouldBe "x"
    }
  }

  "MacroHandlingTests9" should {
    val cpg = code(
      """
        |// _Generic is a macro from C11 currently un-parsable by the used CDT parser version
        |#define type_num(X) _Generic((X), \
        |  long double: 1, \
        |  default: 0, \
        |  float: 2 \
        | )
        |
        |int test_generic(void) {
        |  float x = 8.0;
        |  const float y = 3.375;
        |  int z = type_num(x);
        |  return z;
        |}""".stripMargin,
      "file.cpp"
    )

    "should recover from un-parsable macros" in {
      val List(localZ) = cpg.local.nameExact("z").l
      localZ.code shouldBe "int z"
      localZ.typeFullName shouldBe "int"
      localZ.lineNumber shouldBe Some(12)
      localZ.columnNumber shouldBe Some(7)
      val List(zAssignmentCall) = cpg.call.codeExact("z = type_num(x)").l
      val zIdentifier           = zAssignmentCall.argument(1).asInstanceOf[Identifier]
      zIdentifier.code shouldBe "z"
      zIdentifier.lineNumber shouldBe Some(12)
      zIdentifier.columnNumber shouldBe Some(7)
      val typeNumCall = zAssignmentCall.argument(2).asInstanceOf[Call]
      typeNumCall.code shouldBe "type_num(x)"
      typeNumCall.name shouldBe "type_num"
      typeNumCall.lineNumber shouldBe Some(12)
      typeNumCall.columnNumber shouldBe Some(11)
    }
  }

  "MacroHandlingTests10" should {

    "have ast parents" in {
      val cpg = code("""
          |#define FFSWAP(type,a,b) do{type SWAP_tmp=b; b=a; a=SWAP_tmp;}while(0)
          |struct elem_to_channel {
          |    uint64_t av_position;
          |    uint8_t syn_ele;
          |    uint8_t elem_id;
          |    uint8_t aac_position;
          |};
          |int main () {
          |  struct elem_to_channel e2c_vec[4 * 1] = { { 0 } };
          |  int i = 1;
          |  FFSWAP(struct elem_to_channel, e2c_vec[i - 1], e2c_vec[i]);
          |}
          |""".stripMargin)
      cpg.local.count(l => l._astIn.isEmpty) shouldBe 0
      cpg.local.count(l => l._astIn.size > 1) shouldBe 0
      cpg.local.count(l => l._astIn.size == 1) shouldBe 3
    }

    "only have locals with exactly one ast parent" in {
      val cpg = code(
        """
          |#define deleteReset(ptr) do { delete ptr; ptr = nullptr; } while(0)
          |void func(void) {
          |  int *foo = new int;
          |  int *bar = new int;
          |  int *baz = new int;
          |  deleteReset(foo);
          |  deleteReset(bar);
          |  deleteReset(baz);
          |}
          |""".stripMargin,
        "foo.cc"
      )
      val List(foo) = cpg.local.nameExact("foo").l
      foo._astIn.size shouldBe 1
      val List(bar) = cpg.local.nameExact("bar").l
      bar._astIn.size shouldBe 1
      val List(baz) = cpg.local.nameExact("baz").l
      baz._astIn.size shouldBe 1
    }

    "only have local for declaration and not from assignment from broken macro" in {
      val cpg = code("""
          |#define FOO() (long)va_arg(ap, int)
          |void func(void) {
          |  int foo;
          |  foo = FOO();
          |  foo = FOO();
          |}
          |""".stripMargin)
      cpg.local.nameExact("foo").size shouldBe 1
    }
  }

  "MacroHandlingTests11" should {
    "only have exactly one method stubbed" in {
      val cpg = code("""
          |#define FOO() (long)va_arg(ap, int)
          |void func(void) {
          |  int foo;
          |  foo = FOO();
          |  foo = FOO();
          |}
          |""".stripMargin)
      cpg.method.nameExact("FOO").size shouldBe 1
    }
  }

  "MacroHandlingTests12" should {
    val cpg = code("""
        |struct s { int x; };
        |const int A = 8;
        |const char B = ',';
        |volatile unsigned int C = 0;
        |const long D = 1;
        |const volatile short E = 2;
        |const struct s F = {1};
        |#define MA A
        |#define MB B
        |#define MC C
        |#define MD D
        |#define ME E
        |#define MF F
        |int use(void) { return MA + MB + MC + MD + ME + MF.x; }
        |""".stripMargin)

    "type macros naming qualified variables with their C type" in {
      cpg.call
        .nameExact("MA", "MB", "MC", "MD", "ME", "MF")
        .map(call => call.name -> call.typeFullName)
        .sorted
        .l shouldBe
        List(
          "MA" -> "int",
          "MB" -> "char",
          "MC" -> "volatile unsigned int",
          "MD" -> "long",
          "ME" -> "volatile short",
          "MF" -> "s"
        )
    }
  }

  "MacroHandlingTests13" should {
    val typesBySpelling = List(
      "long"               -> "long",
      "long int"           -> "long",
      "const long int"     -> "long",
      "volatile long"      -> "volatile long",
      "signed long"        -> "long",
      "long signed int"    -> "long",
      "signed int"         -> "int",
      "signed"             -> "int",
      "signed short"       -> "short",
      "signed long long"   -> "long long",
      "signed long *"      -> "long*",
      "short"              -> "short",
      "short int"          -> "short",
      "unsigned short"     -> "unsigned short",
      "unsigned short int" -> "unsigned short",
      "long long"          -> "long long",
      "unsigned long long" -> "unsigned long long",
      "unsigned long"      -> "unsigned long",
      "unsigned"           -> "unsigned int",
      "signed char"        -> "signed char",
      "unsigned char"      -> "unsigned char",
      "long double"        -> "long double",
      "unsigned long *"    -> "unsigned long*"
    )
    val declarations = typesBySpelling.map(_._1)
    val source       = declarations.zipWithIndex.map { case (decl, i) => s"$decl V$i = 0;" }.mkString("\n") + "\n" +
      declarations.indices.map(i => s"#define M$i V$i").mkString("\n") + "\n" +
      "int use(void) { return " + declarations.indices.map(i => s"(int)M$i").mkString(" + ") + "; }\n"

    for ((fileName, language) <- List("Test0.c" -> "C", "Test0.cpp" -> "C++")) {
      s"type macros with the same full name for every spelling of a basic type in $language" in {
        val cpg = code(source, fileName)
        typesBySpelling.zipWithIndex.foreach { case ((decl, tpe), i) =>
          withClue(s"declaration `$decl`: ") {
            cpg.call.nameExact(s"M$i").typeFullName.l shouldBe List(tpe)
            cpg.local.nameExact(s"V$i").typeFullName.distinct.l shouldBe List(tpe)
            cpg.method.nameExact(s"M$i").fullName.l shouldBe List(s"$fileName:M$i:$tpe(0)")
          }
        }
      }
    }
  }

  /** The code of each macro call, with the codes of its arguments by argument index. */
  private def macroCallArguments(cpg: io.shiftleft.codepropertygraph.generated.Cpg): List[(String, List[String])] = {
    cpg.call
      .dispatchTypeExact(DispatchTypes.INLINED)
      .sortBy(call => (call.lineNumber, call.columnNumber))
      .map(call => call.code -> call.argument.sortBy(_.argumentIndex).map(arg => s"${arg.argumentIndex}:${arg.code}").l)
      .l
  }

  "MacroHandlingTests14" should {
    val cpg = code("""
        |#define ID(x) (x)
        |#define ADD(a, b) ((a) + (b))
        |#define WR(r, v) (*(volatile int *)(r) = (v))
        |#define STR(x) #x
        |#define CAT(a, b) a##b
        |#define CHECK(x) ((x) ? 0 : fail(#x))
        |#define FIRST(a, b) (a)
        |int g;
        |int foo(int, int);
        |int fail(const char *);
        |void puts(const char *);
        |int f(int p, int q) {
        |  int pq = 0;
        |  WR(0x10, p + 1);
        |  ADD(foo(p, q), 1);
        |  ID(p ? q : 1);
        |  ID(sizeof(int));
        |  ID((p));
        |  ID(g);
        |  puts(ID("a b"));
        |  puts(STR(p + q));
        |  CAT(p, q);
        |  CHECK(p > q);
        |  FIRST(p, q + 1);
        |  return ID(p * 2) + 1;
        |}
        |""".stripMargin)

    "have a node for each argument that the expansion has as an expression, however it is written" in {
      macroCallArguments(cpg) shouldBe List(
        "WR(0x10, p + 1)"   -> List("1:0x10", "2:p + 1"),
        "ADD(foo(p, q), 1)" -> List("1:foo(p, q)", "2:1"),
        "ID(p ? q : 1)"     -> List("1:p ? q : 1"),
        "ID(sizeof(int))"   -> List("1:sizeof (int)"),
        "ID((p))"           -> List("1:p"),
        "ID(g)"             -> List(s"1:${Defines.GlobalTag} g"),
        "ID(\"a b\")"       -> List("1:\"a b\""),
        "STR(p + q)"        -> List(),
        "CAT(p, q)"         -> List(),
        "CHECK(p > q)"      -> List("1:p > q"),
        "FIRST(p, q + 1)"   -> List("1:p"),
        "ID(p * 2)"         -> List("1:p * 2")
      )
    }

    "refer from each identifier in an argument to the variable it names" in {
      val List(macroCall) = cpg.call.codeExact("WR(0x10, p + 1)").l
      val List(p)         = macroCall.argument(2).ast.isIdentifier.l
      p.refsTo.l shouldBe cpg.method.nameExact("f").parameter.nameExact("p").l
      cpg.call
        .dispatchTypeExact(DispatchTypes.INLINED)
        .argument
        .ast
        .isIdentifier
        .filter(_.refsTo.isEmpty)
        .code
        .l shouldBe List()
    }
  }

  "MacroHandlingTests15" should {
    val cpg = code("""
        |#define MAX(a, b) ((a) > (b) ? (a) : (b))
        |#define LOG(fmt, ...) printf(fmt, __VA_ARGS__)
        |#define LOG0(...) printf(__VA_ARGS__)
        |#define NONE() 0
        |#define ONE(x) 1
        |#define K 5
        |#define BASE 0x1000
        |#define ID(x) (x)
        |#define ADD(a, b) ((a) + (b))
        |#define WR(r, v) (*(volatile int *)(BASE + (r)) = (v))
        |#define SECOND(a, b) (b)
        |int printf(const char *, ...);
        |int f(int p, int q, int r) {
        |  ID(K);
        |  ID(p + K);
        |  ID(ADD(p, q));
        |  WR(K, p);
        |  SECOND(, q);
        |  MAX(MAX(p, q), r);
        |  LOG("%d %d", p, q + 1);
        |  LOG0("x");
        |  NONE();
        |  ONE();
        |  return 0;
        |}
        |""".stripMargin)

    "have a node for each argument of a variadic macro and for an argument that uses the same macro" in {
      macroCallArguments(cpg) shouldBe List(
        "ID(K)"                    -> List("1:5"),
        "ID(p + K)"                -> List("1:p + 5"),
        "ID(ADD(p, q))"            -> List("1:(p) + (q)"),
        "WR(K, p)"                 -> List("1:5", "2:p"),
        "SECOND(, q)"              -> List("2:q"),
        "MAX(MAX(p, q), r)"        -> List("1:(p) > (q) ? (p) : (q)", "2:r"),
        "LOG(\"%d %d\", p, q + 1)" -> List("1:\"%d %d\"", "2:p", "3:q + 1"),
        "LOG0(\"x\")"              -> List("1:\"x\""),
        "NONE()"                   -> List(),
        "ONE()"                    -> List()
      )
    }

    "give a macro as many parameters as it declares" in {
      cpg.method.nameExact("MAX", "LOG", "LOG0", "NONE", "ONE").fullName.sorted.l shouldBe List(
        "Test0.c:LOG0:ANY(1)",
        "Test0.c:LOG:ANY(2)",
        "Test0.c:MAX:ANY(2)",
        "Test0.c:NONE:ANY(0)",
        "Test0.c:ONE:ANY(1)"
      )
      cpg.method.nameExact("LOG").parameter.sortBy(_.index).isVariadic.l shouldBe List(false, true)
    }
  }

  "MacroHandlingTests16" should {
    val cpg = code("""
        |#define BITS(t) (sizeof(t) * 8)
        |#define AS(t, x) ((t)(x))
        |#define FIRST(h) ((h)->first)
        |#define NEXT(e) ((e)->next)
        |#define FOREACH(v, h) for ((v) = FIRST(h); (v); (v) = NEXT(v))
        |struct s { struct s *first; struct s *next; };
        |int f(int p, int q, struct s *h) {
        |  struct s *v, *w;
        |  BITS(long);
        |  BITS(struct s);
        |  AS(unsigned char, p);
        |  FOREACH(v, h)
        |    if (p) {
        |      FOREACH(w, h) q++;
        |    }
        |  FOREACH(v, h)
        |    if (p) {
        |      int k;
        |      FOREACH(w, h) break;
        |      if (!w) q++;
        |    }
        |  return 0;
        |}
        |""".stripMargin)

    "have a node for an argument that is a type and for the arguments of a macro around a macro" in {
      macroCallArguments(cpg) shouldBe List(
        "BITS(long)"           -> List("1:long"),
        "BITS(struct s)"       -> List("1:s"),
        "AS(unsigned char, p)" -> List("1:unsigned char", "2:p"),
        "FOREACH(w, h) q++"    -> List("1:w", "2:h"),
        "FOREACH(v, h)\n    if (p) {\n      int k;\n      FOREACH(w, h) break;\n      if (!w) q++;\n    }" -> List(
          "1:v",
          "2:h"
        ),
        "FOREACH(w, h) break" -> List("1:w", "2:h")
      )
    }
  }
}

class CfgMacroTests extends DataFlowCodeToCpgSuite {
  private val cpg = code("""
       |#define MP4_GET4BYTES( dst ) MP4_GETX_PRIVATE( dst, GetDWBE(p_peek), 4 )
       |#define MP4_GETX_PRIVATE(dst, code, size) \
    do \
    { \
        if( (i_read) >= (size) ) \
        { \
            dst = (code); \
            p_peek += (size); \
            i_read -= (size); \
        } \
        else \
        { \
            dst = 0; \
            i_read = 0; \
        } \
    } while(0)

    |int foo() {
    |unsigned int x;
    |MP4_GET4BYTES(x);
    |sink(x);
    |}""".stripMargin)

  "should create correct CFG for macro expansion and find data flow" in {
    val List(callToMacro) = cpg.method("foo").call.dispatchType(DispatchTypes.INLINED).l
    callToMacro.argument.code.l shouldBe List("x")
    callToMacro.cfgNext.code.toSetMutable shouldBe Set("x", s"${Defines.UnknownTag} i_read")

    val source = cpg.method("foo").call.name("MP4_GET4BYTES").argument(1).l
    val sink   = cpg.method("foo").call.name("sink").argument(1).l
    val flows  = sink.reachableByFlows(source)
    flows.map(flowToResultPairs).toSetMutable shouldBe
      Set(List(("MP4_GET4BYTES(x)", 21), ("sink(x)", 22)))
  }
}

class MacroArgumentFlowTests extends DataFlowCodeToCpgSuite {
  private val cpg = code("""
       |int source(void);
       |#define WR(r, v) (*(volatile int *)(r) = (v))
       |void f(void) {
       |  int b = source();
       |  WR(0x10, b + 1);
       |}
       |""".stripMargin)

  "should find the flow into a macro argument that is an expression" in {
    val sink   = cpg.call.nameExact("WR").argument(2).l
    val source = cpg.call.nameExact("source").l
    sink.reachableByFlows(source).map(flowToResultPairs).toSetMutable shouldBe
      Set(List(("source()", 5), ("b = source()", 5), ("b + 1", 6)))
  }
}
