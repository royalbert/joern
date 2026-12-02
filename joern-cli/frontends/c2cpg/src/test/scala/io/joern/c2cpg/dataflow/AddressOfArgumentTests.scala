package io.joern.c2cpg.dataflow

import io.joern.c2cpg.testfixtures.DataFlowCodeToCpgSuite
import io.joern.dataflowengineoss.language.*
import io.shiftleft.codepropertygraph.generated.Operators
import io.shiftleft.codepropertygraph.generated.nodes.{Call, CfgNode, Expression}
import io.shiftleft.semanticcpg.language.*

class AddressOfArgumentTests extends DataFlowCodeToCpgSuite {

  "an address passed to a call" should {
    val cpg = code("""
        |int source(void);
        |void sink(int v);
        |int cond(void);
        |struct S { int f; };
        |static void req(int *out, int n, int m) { *out = n + m; }
        |static int count(int v) { return v; }
        |void put(int *p, int v);
        |int get(int *p);
        |void take(int a, int b);
        |void *memcpy(void *d, const void *s, unsigned long n);
        |void sinkp(void *p);
        |
        |void straight(void) {
        |  int resp = source();
        |  int other = source();
        |  req(&resp, count(resp), other);
        |  sink(resp);
        |}
        |
        |void looped(void) {
        |  int resp = source();
        |  int other = source();
        |  while (cond())
        |    req(&resp, count(resp), other);
        |  sink(resp);
        |}
        |
        |void plain(int *dst) {
        |  int w = source();
        |  memcpy(dst, &w, sizeof(w));
        |  sinkp(dst);
        |}
        |
        |void nested(void) {
        |  int x = source();
        |  take(get(&x), x);
        |}
        |
        |void assigned(void) {
        |  int x = source();
        |  int *p;
        |  p = &x;
        |  sink(x);
        |}
        |
        |void member(int i) {
        |  struct S s;
        |  int a[4];
        |  int x = source();
        |  put(&s.f, s.f);
        |  put(&a[i], a[i]);
        |  put((int *)&x, x);
        |}
        |""".stripMargin)

    def addressOf(method: String): Call = cpg.method.nameExact(method).call.nameExact(Operators.addressOf).head

    def definitionsOf(argument: Expression): List[CfgNode] = argument._reachingDefIn.collectAll[CfgNode].l

    "leave the value from before the call to a later argument" in {
      val address        = addressOf("straight")
      val List(read)     = cpg.method.nameExact("straight").call.nameExact("count").argument.l
      val List(declared) =
        cpg.method.nameExact("straight").call.nameExact(Operators.assignment).argument(1).code("resp").l
      definitionsOf(read) should contain(declared)
      definitionsOf(read) should not contain address
      definitionsOf(read) should not contain address.argument(1)
    }

    "not flow through the call and back into its own arguments" in {
      val sink   = cpg.method.nameExact("straight").call.nameExact("sink").argument
      val source = cpg.method.nameExact("straight").call.nameExact("source")
      sink.reachableByFlows(source).map(flowToResultPairs).toSetMutable shouldBe Set(
        List(
          ("source()", 15),
          ("resp = source()", 15),
          ("count(resp)", 17),
          ("count(int v)", 7),
          ("return v;", 7),
          ("RET", 7),
          ("count(resp)", 17),
          ("req(int *out, int n, int m)", 6),
          ("n + m", 6),
          ("*out = n + m", 6),
          ("RET", 6),
          ("req(&resp, count(resp), other)", 17),
          ("sink(resp)", 18)
        ),
        List(
          ("source()", 16),
          ("other = source()", 16),
          ("req(&resp, count(resp), other)", 17),
          ("req(int *out, int n, int m)", 6),
          ("n + m", 6),
          ("*out = n + m", 6),
          ("RET", 6),
          ("req(&resp, count(resp), other)", 17),
          ("sink(resp)", 18)
        )
      )
    }

    "give the write to the next iteration of a loop" in {
      val List(read) = cpg.method.nameExact("looped").call.nameExact("count").argument.l
      definitionsOf(read) should contain(addressOf("looped"))
    }

    "keep the write of an address passed as a plain argument" in {
      val sink   = cpg.method.nameExact("plain").call.nameExact("sinkp").argument
      val source = cpg.method.nameExact("plain").call.nameExact("source")
      sink.reachableByFlows(source).size shouldBe 1
    }

    "give the write of a nested call to the arguments after it" in {
      val List(read)     = cpg.method.nameExact("nested").call.nameExact("take").argument(2).l
      val List(declared) = cpg.method.nameExact("nested").call.nameExact(Operators.assignment).argument(1).l
      definitionsOf(read) should contain(addressOf("nested").argument(1))
      definitionsOf(read) should not contain declared
    }

    "keep the definition of an address taken outside a call" in {
      val List(read) = cpg.method.nameExact("assigned").call.nameExact("sink").argument.l
      definitionsOf(read) should contain(addressOf("assigned").argument(1))
    }

    "leave a member, an element or a cast operand to the arguments after it" in {
      val puts = cpg.method.nameExact("member").call.nameExact("put").l
      puts.size shouldBe 3
      puts.foreach { put =>
        val List(operand) = put.argument(1).ast.isCall.nameExact(Operators.addressOf).argument.l
        definitionsOf(put.argument(2)) should not contain operand
      }
    }
  }

}
