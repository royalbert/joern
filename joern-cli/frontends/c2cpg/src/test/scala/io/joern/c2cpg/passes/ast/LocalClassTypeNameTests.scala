package io.joern.c2cpg.passes.ast

import io.joern.c2cpg.parser.FileDefaults
import io.joern.c2cpg.testfixtures.C2CpgSuite
import io.shiftleft.semanticcpg.language.*

import scala.jdk.CollectionConverters.*

class LocalClassTypeNameTests extends C2CpgSuite(fileSuffix = FileDefaults.CppExt) {

  implicit val resolver: NoResolve.type = NoResolve

  "A class local to a member function" should {
    val cpg = code(
      """#include "writer.h"
        |namespace logging
        |{
        |    void Writer::put(Sink* sink,
        |                     message_id id,
        |                     const char * fmt,
        |                     u32_t line,
        |                     u32_t kind,
        |                     va_list args)
        |    {
        |            class Buffer {
        |                char a[20];
        |                char* s;  // position
        |            public:
        |                Buffer()
        |                {
        |                    s = a;
        |                }
        |                void append(const char* str)
        |                {
        |                }
        |                char* operator*()
        |                {
        |                    *s = '\0';
        |                    return a;
        |                }
        |            };
        |            Buffer buf;
        |            buf.append("log ");
        |            Buffer* p = &buf;
        |    }
        |}
        |""".stripMargin,
      "writer.cpp"
    ).moreCode(
      """#include "stdarg.h"
        |typedef unsigned int u32_t;
        |typedef u32_t message_id;
        |namespace logging
        |{
        |    struct Sink { bool enabled; };
        |    class Writer
        |    {
        |        public:
        |            void put(Sink* sink, message_id id, const char * fmt,
        |                     u32_t line, u32_t kind, va_list args);
        |    };
        |}
        |""".stripMargin,
      "writer.h"
    ).moreCode("#define va_list \t__builtin_va_list\n", "stdarg.h")

    val local =
      "logging.Writer.put(logging.Sink*,unsigned int,const char*,unsigned int,unsigned int,char*(*)()).Buffer"

    "name its type decl and <clinit> by the function, as its members are" in {
      cpg.typeDecl.nameExact("Buffer").fullName.l shouldBe List(local)
      cpg.method.nameExact("<clinit>").fullName.l shouldBe List(s"$local.<clinit>:$local()")
      cpg.typeDecl.fullNameExact(local).method.fullName.sorted.l shouldBe List(
        s"$local.*:char*()",
        s"$local.<clinit>:$local()",
        s"$local.Buffer:void()",
        s"$local.append:void(const char*)"
      )
    }

    "type its variables, temporaries, pointers and this with that name" in {
      cpg.method
        .nameExact("put")
        .local
        .name("<tmp>0|buf|p")
        .map(l => l.name -> l.typeFullName)
        .sorted
        .l shouldBe List("<tmp>0" -> local, "buf" -> local, "p" -> s"$local*")
      cpg.method.nameExact("append").parameter.nameExact("this").typeFullName.l shouldBe List(s"$local*")
      cpg.call.nameExact("append").methodFullName.l shouldBe List(s"$local.append:void(const char*)")
    }

    "write no type or method name of it by its own name alone" in {
      val names = cpg.all.l.flatMap { node =>
        node.propertiesMap.asScala.toList.collect {
          case (key, name: String) if key.endsWith("FULL_NAME") || key == "SIGNATURE" => name
        }
      }
      names.filter(_.contains("Buffer")).filterNot(_.startsWith(local)).distinct shouldBe empty
    }
  }

  "A class local to a static member, constructed with new, by reference and in an array" should {
    val cpg = code(
      """class Work { public: virtual ~Work() {} virtual void prepare() {} };
        |class Queue { public: static void insert(Work* work) {} };
        |class Scheduler { public: static void fail(unsigned long addr); };
        |void Scheduler::fail(unsigned long addr)
        |{
        |    class FailJob : public Work
        |    {
        |      public:
        |        void prepare() { }
        |    };
        |    Queue::insert(new FailJob());
        |    FailJob job;
        |    FailJob& ref = job;
        |    FailJob all[2];
        |}
        |""".stripMargin,
      "scheduler.cpp"
    )
    val local = "Scheduler.fail(unsigned long).FailJob"

    "name the type decl, the construction and every variable by the function" in {
      cpg.typeDecl.nameExact("FailJob").fullName.l shouldBe List(local)
      cpg.typeDecl.fullNameExact(local).inheritsFromTypeFullName.l shouldBe List("Work")
      cpg.call.code("new FailJob\\(\\)").nameNot("<operator>.*").methodFullName.l shouldBe List(
        s"$local.FailJob:void()"
      )
      cpg.method.nameExact("fail").local.nameNot("<tmp>.*").map(l => l.name -> l.typeFullName).sorted.l shouldBe
        List("all" -> s"$local[2]", "job" -> local, "ref" -> s"$local&")
      cpg.method.nameExact("fail").local.name("<tmp>.*").typeFullName.distinct.l shouldBe List(local)
      cpg.typ.fullName.l.filter(_.contains("FailJob")).filterNot(_.startsWith(local)) shouldBe empty
    }
  }

  "Classes of one name local to two functions, a class nested in one, and a local class as a parameter" should {
    val cpg = code(
      """int a() { struct L { int m() { return 1; } struct M { int n() { return 2; } }; }; L l; L::M mm; return l.m() + mm.n(); }
        |int b(int x) { struct L { int m() { return 2; } }; L l; return l.m(); }
        |void c(int k) { struct L { int *p; }; struct H { static void f(L l) { } }; L v{&k}; H::f(v); }
        |""".stripMargin,
      "a.cpp"
    )

    "give each class a name of its own, and type each use with it" in {
      cpg.typeDecl.nameExact("L", "M", "H").fullName.sorted.l shouldBe List(
        "a().L",
        "a().L.M",
        "b(int).L",
        "c(int).H",
        "c(int).L"
      )
      cpg.local.nameExact("l", "mm", "v").map(l => l.name -> l.typeFullName).sorted.l shouldBe List(
        "l"  -> "a().L",
        "l"  -> "b(int).L",
        "mm" -> "a().L.M",
        "v"  -> "c(int).L"
      )
      cpg.method.nameExact("f").fullName.l shouldBe List("c(int).H.f:void(c(int).L)")
      cpg.method.nameExact("f").parameter.typeFullName.l shouldBe List("c(int).L")
      cpg.call.nameExact("f").callee.fullName.l shouldBe List("c(int).H.f:void(c(int).L)")
      cpg.method.nameExact("n").parameter.nameExact("this").typeFullName.l shouldBe List("a().L.M*")
    }
  }
}
