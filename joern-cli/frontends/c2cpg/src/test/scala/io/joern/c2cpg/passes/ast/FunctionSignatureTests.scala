package io.joern.c2cpg.passes.ast

import io.joern.c2cpg.parser.FileDefaults
import io.joern.c2cpg.testfixtures.C2CpgSuite
import io.shiftleft.semanticcpg.language.*

class FunctionSignatureTests extends C2CpgSuite(fileSuffix = FileDefaults.CppExt) {

  implicit val resolver: NoResolve.type = NoResolve

  "Overloads that differ below the top level of a parameter type" should {
    val cpg = code("""
        |struct S { int v; };
        |int f(const void* p) { return 1; }
        |int f(void* p) { return 2; }
        |int g(const S& s) { return 1; }
        |int g(S& s) { return 2; }
        |int h(const S* const* p) { return 1; }
        |int h(S* const* p) { return 2; }
        |int r(int* __restrict* p) { return 1; }
        |int r(int** p) { return 2; }
        |void use(void* a, const void* b, S& c, const S& d, int** e) { f(a); f(b); g(c); g(d); r(e); }
        |""".stripMargin)

    "be two methods, and each call links to its own" in {
      cpg.method.nameExact("f", "g", "h", "r").fullName.sorted.l shouldBe List(
        "f:int(const void*)",
        "f:int(void*)",
        "g:int(S&)",
        "g:int(const S&)",
        "h:int(S*const*)",
        "h:int(const S*const*)",
        "r:int(int**)",
        "r:int(int*restrict*)"
      )
      cpg.call.nameExact("f", "g", "r").l.map(call => call.code -> call.callee.fullName.l) shouldBe List(
        "f(a)" -> List("f:int(void*)"),
        "f(b)" -> List("f:int(const void*)"),
        "g(c)" -> List("g:int(S&)"),
        "g(d)" -> List("g:int(const S&)"),
        "r(e)" -> List("r:int(int**)")
      )
    }
  }

  "Overloads on instances of one class template" should {
    val cpg = code("""
        |template <typename T> struct Box { struct In { T v; }; T v; };
        |template <int N> struct Arr { int v[N]; };
        |void f(Box<int>* p) {}
        |void f(Box<float>* p) {}
        |void f(Box<const int>* p) {}
        |void n(Arr<3> a) {}
        |void n(Arr<4> a) {}
        |void i(Box<int>::In x) {}
        |void i(Box<long>::In x) {}
        |void use(Box<int>* a, Box<float>* b, Box<const int>* c, Arr<3> d, Arr<4> e, Box<int>::In x, Box<long>::In y) {
        |  f(a); f(b); f(c); n(d); n(e); i(x); i(y);
        |}
        |""".stripMargin)

    "keep the template arguments, so each call links to its own" in {
      cpg.method.nameExact("f", "n", "i").fullName.sorted.l shouldBe List(
        "f:void(Box<const int>*)",
        "f:void(Box<float>*)",
        "f:void(Box<int>*)",
        "i:void(Box<int>.In)",
        "i:void(Box<long>.In)",
        "n:void(Arr<3>)",
        "n:void(Arr<4>)"
      )
      cpg.call.nameExact("f", "n", "i").l.map(call => call.code -> call.callee.fullName.l) shouldBe List(
        "f(a)" -> List("f:void(Box<int>*)"),
        "f(b)" -> List("f:void(Box<float>*)"),
        "f(c)" -> List("f:void(Box<const int>*)"),
        "n(d)" -> List("n:void(Arr<3>)"),
        "n(e)" -> List("n:void(Arr<4>)"),
        "i(x)" -> List("i:void(Box<int>.In)"),
        "i(y)" -> List("i:void(Box<long>.In)")
      )
    }
  }

  "Function templates that differ in a dependent instance" should {
    val cpg = code("""
        |template <typename T> struct Box { T v; };
        |template <typename T> void g(T a, Box<T> b) {}
        |template <typename T, typename U> void g(T a, Box<U> b) {}
        |template <typename T> void g(T a, Box<T*> b) {}
        |void use(Box<int> x, Box<long> y) { g(1, x); g(1, y); }
        |""".stripMargin)

    "be three methods, and each call links to the template it instantiates" in {
      cpg.method.nameExact("g").fullName.sorted.l shouldBe List(
        "g:void(T,Box<T*>)",
        "g:void(T,Box<T>)",
        "g:void(T,Box<U>)"
      )
      cpg.call.nameExact("g").l.map(call => call.code -> call.callee.fullName.l) shouldBe List(
        "g(1, x)" -> List("g:void(T,Box<T>)"),
        "g(1, y)" -> List("g:void(T,Box<U>)")
      )
    }
  }

  "A function declared and defined with different spellings of its parameter types" should {
    val cpg = code(
      """
        |template <typename T> struct Box { T v; };
        |typedef Box<int> BI;
        |typedef unsigned long size_t;
        |int g;
        |void f(BI* p);
        |void grow(size_t n);
        |void d(decltype(g) x);
        |void c(int x[3]);
        |void v(void);
        |""".stripMargin,
      "h.hpp"
    ).moreCode(
      """
        |#include "h.hpp"
        |void f(Box<int>* p) { p->v = 1; }
        |void grow(unsigned long n) {}
        |void d(int x) {}
        |void c(int* x) {}
        |void v() {}
        |""".stripMargin,
      "a.cpp"
    ).moreCode(
      """
        |#include "h.hpp"
        |void use(BI* q, int* r) { f(q); grow(1); d(1); c(r); v(); }
        |""".stripMargin,
      "b.cpp"
    )

    "be one method, which a call in a file that sees only the declaration links to" in {
      val expected = List(
        "f:void(Box<int>*)"        -> "a.cpp",
        "grow:void(unsigned long)" -> "a.cpp",
        "d:void(int)"              -> "a.cpp",
        "c:void(int*)"             -> "a.cpp",
        "v:void()"                 -> "a.cpp"
      )
      cpg.method
        .nameExact("f", "grow", "d", "c", "v")
        .l
        .map(method => method.fullName -> method.filename) shouldBe expected
      cpg.call.nameExact("f", "grow", "d", "c", "v").callee.l.map(method => method.fullName -> method.filename) shouldBe
        expected
    }
  }

  "Calls of a member and of a function whose parameters are declared through typedefs" should {
    val cpg = code("""
        |typedef unsigned long size_t;
        |typedef unsigned int u32;
        |struct K { void m(size_t n) {} };
        |void fu(const u32* p) {}
        |void use(K k, u32* q) { k.m(1); fu(q); }
        |""".stripMargin)

    "be named with the typedefs resolved, and link to the methods" in {
      cpg.call.nameExact("m", "fu").l.map(call => call.methodFullName -> call.callee.isExternal.l) shouldBe List(
        "K.m:void(unsigned long)"      -> List(false),
        "fu:void(const unsigned int*)" -> List(false)
      )
    }
  }

  "Overloads taking typedefs of anonymous structs" should {
    val cpg = code("""
        |typedef struct { int a; } point_t;
        |typedef struct { long b; } size_info_t;
        |void take(point_t* p) {}
        |void take(size_info_t* s) {}
        |void use(point_t* p, size_info_t* s) { take(p); take(s); }
        |""".stripMargin)

    "keep the typedef names, so each call links to its own" in {
      cpg.call.nameExact("take").l.map(call => call.code -> call.callee.fullName.l) shouldBe List(
        "take(p)" -> List("take:void(point_t*)"),
        "take(s)" -> List("take:void(size_info_t*)")
      )
    }
  }

  "An override declared with the type that a typedef in the overridden member's declaration names" should {
    val cpg = code("""
        |typedef unsigned long size_t;
        |struct Base { virtual void put(size_t n) {} };
        |struct Derived : Base { void put(unsigned long n) override {} };
        |void use(Base* base) { base->put(1); }
        |""".stripMargin)

    "have the overridden member's name, so the virtual call links to both" in {
      cpg.call.nameExact("put").callee.isExternal(false).fullName.sorted.l shouldBe List(
        "Base.put:void(unsigned long)",
        "Derived.put:void(unsigned long)"
      )
    }
  }

  "A parameter whose own const a typedef holds" should {
    val cpg = code("struct S { int x; };\ntypedef S* const SP;\nvoid g(SP p);\nvoid g(S* p) {}\n", "a.cpp")
      .moreCode("struct S { int x; };\nvoid g(S* p);\nvoid use(S* s) { g(s); }\n", "b.cpp")

    "be named without that const, so a call from a file without the typedef links to the method" in {
      cpg.method.nameExact("g").isExternal(false).fullName.l shouldBe List("g:void(S*)")
      cpg.call.nameExact("g").callee.isExternal.l shouldBe List(false)
    }
  }

  "A C function with a typedef'd parameter" should {
    val cpg = code("typedef unsigned long size_t;\nvoid copy(int* dst, size_t n) {}\n", "Test0.c")

    "have the typedef resolved in its signature" in {
      cpg.method.nameExact("copy").signature.l shouldBe List("void(int*,unsigned long)")
    }
  }

  "A function declared with a size_t parameter and defined with an unsigned long one" should {
    def growMethods(sizeT: String, defines: Set[String] = Set.empty): List[String] =
      code(s"""
        |$sizeT
        |void grow(size_t n);
        |void grow(unsigned long n) {}
        |""".stripMargin)
        .withConfig(io.joern.c2cpg.Config().withDefines(defines))
        .method
        .nameExact("grow")
        .isExternal(false)
        .fullName
        .sorted
        .l

    "be one method where size_t is unsigned long, and two where it is unsigned long long" in {
      growMethods("typedef __SIZE_TYPE__ size_t;") shouldBe List("grow:void(unsigned long)")
      growMethods("typedef __SIZE_TYPE__ size_t;", Set("__SIZE_TYPE__=unsigned long long")) shouldBe
        List("grow:void(unsigned long long)", "grow:void(unsigned long)")
      growMethods("typedef unsigned long long size_t;") shouldBe
        List("grow:void(unsigned long long)", "grow:void(unsigned long)")
    }

    "follow __SIZE_TYPE__ where size_t is the type of sizeof, as libc++ declares it" in {
      val libcxx = "typedef decltype(sizeof(int)) size_t;"
      growMethods(libcxx) shouldBe List("grow:void(unsigned long)")
      growMethods(libcxx, Set("__SIZE_TYPE__=unsigned int")) shouldBe
        List("grow:void(unsigned int)", "grow:void(unsigned long)")
      growMethods(libcxx, Set("__SIZE_TYPE__=unsigned long long")) shouldBe
        List("grow:void(unsigned long long)", "grow:void(unsigned long)")
      growMethods("using size_t = decltype(alignof(int));", Set("__SIZE_TYPE__=unsigned int")) shouldBe
        List("grow:void(unsigned int)", "grow:void(unsigned long)")
    }
  }

  "C functions whose parameter type is the type of _Alignof or __alignof__ of a typedef" should {
    def signatures(defines: Set[String]): List[String] =
      code(
        """
        |typedef int T;
        |typedef typeof(_Alignof(T)) A;
        |typedef __typeof__(__alignof__(T)) B;
        |void grow(A n) {}
        |void shrink(B n) {}
        |""".stripMargin,
        "Test0.c"
      ).withConfig(io.joern.c2cpg.Config().withDefines(defines)).method.nameExact("grow", "shrink").signature.l

    "follow __SIZE_TYPE__" in {
      signatures(Set.empty) shouldBe List("void(unsigned long)", "void(unsigned long)")
      signatures(Set("__SIZE_TYPE__=unsigned int")) shouldBe List("void(unsigned int)", "void(unsigned int)")
    }
  }

  "A function declared with a ptrdiff_t parameter and defined with a long one" should {
    def gMethods(defines: Set[String]): List[String] =
      code("""
        |typedef decltype((int*)0 - (int*)0) ptrdiff_t;
        |void g(ptrdiff_t n);
        |void g(long n) {}
        |""".stripMargin)
        .withConfig(io.joern.c2cpg.Config().withDefines(defines))
        .method
        .nameExact("g")
        .isExternal(false)
        .fullName
        .sorted
        .l

    "follow __PTRDIFF_TYPE__ where ptrdiff_t is the type of a pointer difference, as libc++ declares it" in {
      gMethods(Set.empty) shouldBe List("g:void(long)")
      gMethods(Set("__PTRDIFF_TYPE__=int")) shouldBe List("g:void(int)", "g:void(long)")
    }
  }

  "A function defined in a file that cannot resolve the class template instance its parameter names" should {
    val cpg = code(
      """
        |namespace ns {
        |struct H {
        |  int send(std::vector<unsigned char>& a);
        |  int take(const std::vector<int>* const b);
        |};
        |}
        |""".stripMargin,
      "h.hpp"
    ).moreCode("namespace std { template <typename T> class vector { T* d; }; }", "v.hpp")
      .moreCode(
        """
        |#include "h.hpp"
        |int ns::H::send(std::vector<unsigned char>& a) { return 0; }
        |int ns::H::take(const std::vector<int>* const b) { return 0; }
        |""".stripMargin,
        "d.cpp"
      )
      .moreCode(
        """
        |#include "v.hpp"
        |#include "h.hpp"
        |void use(ns::H* h, std::vector<unsigned char>& a, std::vector<int>* b) { h->send(a); h->take(b); }
        |""".stripMargin,
        "u.cpp"
      )

    "be named as written, as a file that resolves it names it, and the calls link to it" in {
      cpg.method.nameExact("send", "take").fullName.sorted.l shouldBe List(
        "ns.H.send:int(std.vector<unsigned char>&)",
        "ns.H.take:int(const std.vector<int>*)"
      )
      cpg.call.nameExact("send", "take").callee.l.map(method => method.fullName -> method.filename) shouldBe List(
        "ns.H.send:int(std.vector<unsigned char>&)" -> "d.cpp",
        "ns.H.take:int(const std.vector<int>*)"     -> "d.cpp"
      )
    }
  }

  "A member defined in a file that resolves the class template instance its parameter names" should {
    val cpg = code("namespace ns { struct H { int take(std::vector<int>& b); }; }\n", "h.hpp")
      .moreCode("namespace std { template <typename T> class vector { T* d; }; }", "v.hpp")
      .moreCode(
        """
        |#include "v.hpp"
        |#include "h.hpp"
        |int ns::H::take(std::vector<int>& b) { return 0; }
        |void use(ns::H* h, std::vector<int>& b) { h->take(b); }
        |""".stripMargin,
        "u.cpp"
      )

    "be named as the declaration is, and the call links to it" in {
      cpg.method.nameExact("take").fullName.dedup.l shouldBe List("ns.H.take:int(std.vector<int>&)")
      cpg.call.nameExact("take").callee.isExternal.l shouldBe List(false)
    }
  }

  "Calls of members of a class template instance, and of constructors" should {
    val cpg = code("""
        |template <typename T> struct Data { T* p; };
        |template <int N> struct Buf { char b[N]; };
        |template <typename T> struct Box {
        |  T v;
        |  void put(const T& x) { v = x; }
        |  int take(const Data<T>& d) { return 0; }
        |  template <typename U> int take2(Box<U>& o) { return 0; }
        |};
        |template <int N> struct Copy { int from(const Buf<N>& b) { return N; } };
        |struct Tlv { int v; };
        |struct It { It(const Tlv* a, const Tlv* b) {} };
        |struct Url { Url(const char* s) {} };
        |void use(Box<int>& b, Data<int>& d, Tlv* t, char* s, Copy<4>& c, Buf<4>& f, Box<long>& l) {
        |  b.put(1); b.take(d); It i(t, t); It* j = new It(t, t); Url u(s); c.from(f); b.take2(l);
        |}
        |""".stripMargin)

    "be named as the methods they call, so they link to them" in {
      cpg.call
        .nameExact("put", "take", "It", "Url", "from", "take2")
        .l
        .map(call => call.methodFullName -> call.callee.isExternal.l) shouldBe
        List(
          "Box.put:void(const T&)"            -> List(false),
          "Box.take:int(const Data<T>&)"      -> List(false),
          "It.It:void(const Tlv*,const Tlv*)" -> List(false),
          "It.It:void(const Tlv*,const Tlv*)" -> List(false),
          "Url.Url:void(const char*)"         -> List(false),
          "Copy.from:int(const Buf<N>&)"      -> List(false),
          "Box.take2:int(Box<U>&)"            -> List(false)
        )
    }
  }

  "Parameters of function pointer, member pointer, array and function types" should {
    val cpg = code("""
        |struct S { int a; void m(int x) {} void m2(long x) {} };
        |struct T { int a; };
        |typedef int Fn(int);
        |void p(void (*f)(int)) {}
        |void p(void (*f)(long)) {}
        |void q(int S::*m) {}
        |void q(int T::*m) {}
        |void r(void (S::*m)(int)) {}
        |void r(void (S::*m)(long)) {}
        |void a(int (*x)[3]) {}
        |void a(int (*x)[4]) {}
        |void b(int (&x)[3]) {}
        |void b(int (&x)[4]) {}
        |void t(int x[][3]) {}
        |void t(int x[][4]) {}
        |void reg(Fn* f) {}
        |void fi(int x) {}
        |void fl(long x) {}
        |int h(int x) { return x; }
        |void use(int (*p3)[3], int (*p4)[4], int (&r3)[3], int (&r4)[4], int m3[2][3], int m4[2][4]) {
        |  p(fi); p(fl); q(&S::a); q(&T::a); r(&S::m); r(&S::m2); a(p3); a(p4); b(r3); b(r4); t(m3); t(m4); reg(h);
        |}
        |""".stripMargin)

    "be named by the types they have, as their calls are, so each call links to its own" in {
      cpg.method.nameExact("p", "q", "r", "a", "b", "t", "reg").fullName.sorted.l shouldBe List(
        "a:void(int(*)[3])",
        "a:void(int(*)[4])",
        "b:void(int(&)[3])",
        "b:void(int(&)[4])",
        "p:void(void(*)(int))",
        "p:void(void(*)(long))",
        "q:void(int S.*)",
        "q:void(int T.*)",
        "r:void(void(S.*)(int))",
        "r:void(void(S.*)(long))",
        "reg:void(int(*)(int))",
        "t:void(int(*)[3])",
        "t:void(int(*)[4])"
      )
      val calls = cpg.method.nameExact("use").call.nameExact("p", "q", "r", "a", "b", "t", "reg").l
      calls.size shouldBe 13
      calls.foreach { call =>
        val List(callee) = call.callee.l
        callee.isExternal shouldBe false
        callee.fullName shouldBe call.methodFullName
      }
      calls.callee.fullName.distinct.size shouldBe 13
    }
  }

  "A parameter typed with a typedef of a function pointer whose parameter is const" should {
    val cpg = code("""
        |struct S { int x; };
        |typedef void (*cb_t)(const S* s);
        |typedef void (*mcb_t)(S* s);
        |void reg(cb_t cb) {}
        |void reg(mcb_t cb) {}
        |void handler(const S* s) {}
        |void mhandler(S* s) {}
        |void use() { reg(handler); reg(mhandler); }
        |""".stripMargin)

    "keep the const as a type name writes it, and each call links to its own" in {
      cpg.method.nameExact("reg").fullName.sorted.l shouldBe List(
        "reg:void(void(*)(S*))",
        "reg:void(void(*)(const S*))"
      )
      cpg.call.nameExact("reg").l.map(call => call.code -> call.callee.fullName.l) shouldBe List(
        "reg(handler)"  -> List("reg:void(void(*)(const S*))"),
        "reg(mhandler)" -> List("reg:void(void(*)(S*))")
      )
    }
  }

  "Function templates that differ in a parameter pack" should {
    val cpg = code("""
        |template <typename... A> int t(A... a) { return 0; }
        |template <typename A> int t(A a) { return 1; }
        |int use() { return t(1) + t(1, 2); }
        |""".stripMargin)

    "be two methods, and each call links to its own" in {
      cpg.method.nameExact("t").fullName.sorted.l shouldBe List("t:int(A)", "t:int(A...)")
      cpg.call.nameExact("t").l.map(call => call.code -> call.callee.fullName.l).sortBy(_._1) shouldBe List(
        "t(1)"    -> List("t:int(A)"),
        "t(1, 2)" -> List("t:int(A...)")
      )
    }
  }

  "Conversion functions and operators that differ below the top level of a type" should {
    val cpg = code("""
        |struct S {
        |  int v;
        |  operator const char*() { return 0; }
        |  operator char*() { return 0; }
        |  S operator+(const S& o) const { return *this; }
        |  S operator+(S& o) const { return o; }
        |};
        |""".stripMargin)

    "be two methods each" in {
      cpg.method.fullName("S\\..*").fullName.sorted.l shouldBe List(
        "S.+:S(S&)<const>",
        "S.+:S(const S&)<const>",
        "S.char*:char*()",
        "S.char*:const char*()"
      )
    }
  }

  "A parameter of a class template instance named through a library-like typedef" should {
    val cpg = code("""
        |namespace std {
        |  template <typename C> struct char_traits {};
        |  template <typename T> struct allocator {};
        |  inline namespace __cxx11 {
        |    template <typename C, typename Tr = char_traits<C>, typename A = allocator<C>> struct basic_string { C* p; };
        |  }
        |  typedef basic_string<char> string;
        |}
        |void put(std::string s) {}
        |void use(std::string s) { put(s); }
        |""".stripMargin)

    "be named by the instance with all its template arguments, and the call links to it" in {
      val fullName = "put:void(std.__cxx11.basic_string<char,std.char_traits<char>,std.allocator<char>>)"
      cpg.method.nameExact("put").fullName.l shouldBe List(fullName)
      cpg.call.nameExact("put").callee.fullName.l shouldBe List(fullName)
    }
  }

  "A parameter of function type, and a call of an operator template" should {
    val cpg = code("""
        |void g2(void cb(int));
        |void g2(void (*cb)(int)) {}
        |template <typename T> struct Box { T v; };
        |template <typename T> bool operator==(const Box<T>& a, const Box<T>& b) { return a.v == b.v; }
        |bool same(Box<int> a, Box<int> b) { return a == b; }
        |""".stripMargin)

    "give the declaration and the definition one method" in {
      cpg.method.nameExact("g2").fullName.l shouldBe List("g2:void(void(*)(int))")
    }

    "link the operator call to the template" in {
      val List(operator) = cpg.method.isExternal(false).fullName("==:.*").l
      val List(call)     = cpg.call.codeExact("a == b").l
      call.methodFullName shouldBe operator.fullName
      call.callee.l shouldBe List(operator)
    }
  }

  "Instances of a template whose non-type parameter is auto, with values of different types" should {
    val cpg = code("""
        |template <auto V> struct Val { decltype(V) v; };
        |template <int N> struct Fixed { int v[N + 1]; };
        |void f(Val<0> p) {}
        |void f(Val<(int *)nullptr> p) {}
        |void f(Val<0u> p) {}
        |void h(Fixed<4> p) {}
        |""".stripMargin)

    "be different methods, each argument written with its type where the parameter is auto" in {
      cpg.method.nameExact("f", "h").fullName.sorted.l shouldBe List(
        "f:void(Val<(int)0>)",
        "f:void(Val<(int*)0>)",
        "f:void(Val<(unsigned int)0>)",
        "h:void(Fixed<4>)"
      )
    }
  }
}
