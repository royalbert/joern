package io.joern.c2cpg.passes.ast

import io.joern.c2cpg.parser.FileDefaults
import io.joern.c2cpg.Config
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

  "A function declared with a default argument for a parameter type the file cannot resolve" should {
    val cpg = code("void f(Unknown x, const Unknown& y = Unknown());\nvoid use(Unknown u) { f(u); }\n", "a.cpp")
      .moreCode("void f(Unknown x, const Unknown& y) {}\n", "b.cpp")

    "be one method, named without the default argument" in {
      cpg.method.nameExact("f").isExternal(false).fullName.l shouldBe List("f:void(Unknown,const Unknown&)")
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
        "g:void(@T0,Box<@T0*>)<template<typename>>",
        "g:void(@T0,Box<@T0>)<template<typename>>",
        "g:void(@T0,Box<@T1>)<template<typename,typename>>"
      )
      cpg.call.nameExact("g").l.map(call => call.code -> call.callee.fullName.l) shouldBe List(
        "g(1, x)" -> List("g:void(@T0,Box<@T0>)<template<typename>>"),
        "g(1, y)" -> List("g:void(@T0,Box<@T1>)<template<typename,typename>>")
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

  "Functions whose parameter type is a pointer typedef declared three times" should {
    "be in the graph with their files" in {
      val cpg = code(
        """
          |namespace N { class X; typedef X* H; }
          |namespace N { typedef X* H; }
          |namespace N { typedef X* H; }
          |void grow(N::H n) {}
          |""".stripMargin,
        "Test0.cpp"
      ).moreCode(
        """
          |class Y; typedef Y* P; P a;
          |typedef Y* P; P b;
          |typedef Y* P;
          |void grow(P n) {}
          |""".stripMargin,
        "Test1.cpp"
      )
      cpg.method.nameExact("grow").map(method => method.filename -> method.signature).sorted.l shouldBe
        List("Test0.cpp" -> "void(N.X*)", "Test1.cpp" -> "void(Y*)")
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

  "Functions whose parameter types CDT cannot resolve, with a pointer and a name that holds a qualifier's letters" should {
    "be named as written, without the parameter's own qualifiers only" in {
      val cpg = code("""
          |void take(Missing<int*, constraint_t> m) {}
          |void keep(Missing<char*, volatile_t, restrictor> m) {}
          |void own(Missing<int>* const p) {}
          |""".stripMargin)
      cpg.method.nameExact("take", "keep", "own").fullName.sorted.l shouldBe List(
        "keep:void(Missing<char*,volatile_t,restrictor>)",
        "own:void(Missing<int>*)",
        "take:void(Missing<int*,constraint_t>)"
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
          "Box.put:void(const T&)"                       -> List(false),
          "Box.take:int(const Data<T>&)"                 -> List(false),
          "It.It:void(const Tlv*,const Tlv*)"            -> List(false),
          "It.It:void(const Tlv*,const Tlv*)"            -> List(false),
          "Url.Url:void(const char*)"                    -> List(false),
          "Copy.from:int(const Buf<N>&)"                 -> List(false),
          "Box.take2:int(Box<@T0>&)<template<typename>>" -> List(false)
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
      cpg.method.nameExact("t").fullName.sorted.l shouldBe List(
        "t:int(@T0)<template<typename>>",
        "t:int(@T0...)<template<typename...>>"
      )
      cpg.call.nameExact("t").l.map(call => call.code -> call.callee.fullName.l).sortBy(_._1) shouldBe List(
        "t(1)"    -> List("t:int(@T0)<template<typename>>"),
        "t(1, 2)" -> List("t:int(@T0...)<template<typename...>>")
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
        "S.const char*:const char*()"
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

    "be named by the instance, without the arguments equal to their defaults, and the call links to it" in {
      val fullName = "put:void(std.__cxx11.basic_string<char>)"
      cpg.method.nameExact("put").fullName.l shouldBe List(fullName)
      cpg.call.nameExact("put").callee.fullName.l shouldBe List(fullName)
    }
  }

  "Member functions that differ in their volatile or ref-qualifier, and a call without an object expression" should {
    val cpg = code("""
        |struct R {
        |  int g() & { return 1; }
        |  int g() && { return 2; }
        |  int g() const & { return 3; }
        |  int v() volatile { return 4; }
        |  int v() { return 5; }
        |  int v() const volatile { return 6; }
        |};
        |struct K { int get() const { return 1; } int twice() const { return get() + get(); } };
        |void use(R& r, volatile R& vr) { r.g(); R().g(); r.v(); vr.v(); }
        |""".stripMargin)

    "be different methods, and each call links to its own, with the qualifiers of its method" in {
      cpg.method.nameExact("g", "v").fullName.sorted.l shouldBe List(
        "R.g:int()<&&>",
        "R.g:int()<&>",
        "R.g:int()<const><&>",
        "R.v:int()",
        "R.v:int()<const><volatile>",
        "R.v:int()<volatile>"
      )
      cpg.call.nameExact("g", "v").l.map(call => call.code -> call.callee.fullName.l) shouldBe List(
        "r.g()"   -> List("R.g:int()<&>"),
        "R().g()" -> List("R.g:int()<&&>"),
        "r.v()"   -> List("R.v:int()"),
        "vr.v()"  -> List("R.v:int()<volatile>")
      )
      cpg.call.nameExact("get").callee.fullName.l shouldBe List("K.get:int()<const>", "K.get:int()<const>")
    }
  }

  "An explicit specialization of a member function template whose parameter depends on the template argument" should {
    val cpg = code("""
        |struct Stamp { int seconds; };
        |template <int K> struct TypeFor;
        |template <> struct TypeFor<1> { typedef Stamp Type; };
        |struct Info { template <int K> void get(typename TypeFor<K>::Type& value) const; };
        |template <> void Info::get<1>(Stamp& value) const { value.seconds = 1; }
        |void use(Info info, Stamp stamp) { info.get<1>(stamp); }
        |""".stripMargin)

    "be named with its template argument, and the call links to it" in {
      cpg.call.nameExact("get").l.map(call => call.methodFullName -> call.callee.fullName.l) shouldBe List(
        "Info.get<1>:void(Stamp&)<const>" -> List("Info.get<1>:void(Stamp&)<const>")
      )
    }
  }

  "Explicit specializations of a member function template" should {
    val cpg = code("""
        |struct C {
        |  bool a;
        |  bool b;
        |  template <int K> bool is() const;
        |};
        |template <> inline bool C::is<0>() const { return a; }
        |template <> inline bool C::is<1>() const { return b; }
        |void use(C c) { c.is<0>(); c.is<1>(); }
        |""".stripMargin)

    "be named with their template arguments, and each call links to its own" in {
      cpg.method.nameExact("is").fullName.sorted.l shouldBe List(
        "C.is:bool()<const><template<int>>",
        "C.is<0>:bool()<const>",
        "C.is<1>:bool()<const>"
      )
      cpg.call.nameExact("is").l.map(call => call.code -> call.callee.fullName.l) shouldBe List(
        "c.is<0>()" -> List("C.is<0>:bool()<const>"),
        "c.is<1>()" -> List("C.is<1>:bool()<const>")
      )
    }
  }

  "Explicit specializations of a function template" should {
    val cpg = code("""
        |template <int K> int k();
        |template <> int k<0>() { return 0; }
        |template <> int k<1>() { return 1; }
        |template <typename T> void put(T v) {}
        |template <> void put<int>(int v) {}
        |void use() { k<0>(); k<1>(); put(1); put(1L); }
        |""".stripMargin)

    "be named with their template arguments, and a call links to the specialization it calls" in {
      cpg.method.nameExact("k", "put").fullName.sorted.l shouldBe List(
        "k:int()<template<int>>",
        "k<0>:int()",
        "k<1>:int()",
        "put:void(@T0)<template<typename>>",
        "put<int>:void(int)"
      )
      cpg.method.nameExact("use").call.l.map(call => call.code -> call.callee.fullName.l) shouldBe List(
        "k<0>()"  -> List("k<0>:int()"),
        "k<1>()"  -> List("k<1>:int()"),
        "put(1)"  -> List("put<int>:void(int)"),
        "put(1L)" -> List("put:void(@T0)<template<typename>>")
      )
    }
  }

  "Members of explicit and partial specializations of a class template" should {
    val cpg = code("""
        |template <typename T> struct A { void f() {} };
        |template <> struct A<int> { void f() {} };
        |template <typename T> struct A<T*> { void f() {} };
        |template <> void A<char>::f() {}
        |void use(A<int>& a, A<long>& b, A<int*>& c, A<char>& d) { a.f(); b.f(); c.f(); d.f(); }
        |""".stripMargin)

    "be named by the specialization, and each call links to the member it calls" in {
      cpg.method.nameExact("f").fullName.sorted.l shouldBe List(
        "A.f:void()",
        "A<T*>.f:void()",
        "A<char>.f:void()",
        "A<int>.f:void()"
      )
      cpg.call.nameExact("f").l.map(call => call.code -> call.callee.fullName.l) shouldBe List(
        "a.f()" -> List("A<int>.f:void()"),
        "b.f()" -> List("A.f:void()"),
        "c.f()" -> List("A<T*>.f:void()"),
        "d.f()" -> List("A<char>.f:void()")
      )
    }
  }

  "Functions of one name in two files' unnamed namespaces, or taking a type of one" should {
    val cpg = code(
      """
        |namespace { struct P { int a; }; int helper(unsigned long x) { return 1; } }
        |void q(P p) {}
        |int ga(unsigned long v) { q(P()); return helper(v); }
        |""".stripMargin,
      "a.cpp"
    ).moreCode(
      """
        |namespace { struct P { long b; }; int helper(unsigned long x) { return 2; } }
        |void q(P p) {}
        |int gb(unsigned long v) { q(P()); return helper(v); }
        |""".stripMargin,
      "b.cpp"
    )

    "link each file's calls to its own file's functions" in {
      // the second file's calls take its functions' full names (`<anonymous>.helper<duplicate>0`)
      cpg.call.name("helper.*", "q.*").l.map(call => call.file.name.head -> call.callee.filename.l) shouldBe List(
        "a.cpp" -> List("a.cpp"),
        "a.cpp" -> List("a.cpp"),
        "b.cpp" -> List("b.cpp"),
        "b.cpp" -> List("b.cpp")
      )
    }
  }

  "Function templates that differ only in their template head, or in a return that depends on an expression" should {
    val cpg = code("""
        |template <bool B, typename T = void> struct enable_if {};
        |template <typename T> struct enable_if<true, T> { typedef T type; };
        |template <typename T> struct is_int { static const bool value = false; };
        |template <> struct is_int<int> { static const bool value = true; };
        |template <typename T, typename enable_if<is_int<T>::value, int>::type = 0> int h(T v) { return 1; }
        |template <typename T, typename enable_if<!is_int<T>::value, int>::type = 0> int h(T v) { return 2; }
        |template <typename T> auto sz(T t) -> decltype(t.size()) { return t.size(); }
        |template <typename T> auto sz(T t) -> decltype(t.length()) { return t.length(); }
        |template <typename T, int N, template <typename> class C, typename... R> void g(C<T> c, R... r) {}
        |template <typename T> struct V { int size() { return 0; } };
        |struct W { int length() { return 0; } };
        |void use(V<int> v, W w) { h(1); h(1.0); sz(v); sz(w); g<int, 3>(v, 1, 2); }
        |""".stripMargin)

    "be different methods, and each call links to the template it instantiates" in {
      cpg.method.nameExact("h", "sz", "g").fullName.sorted.l shouldBe List(
        "g:void(C<@T0>,@T3...)<template<typename,int,template<typename>class,typename...>>",
        "h:int(@T0)<template<typename,enable_if<!is_int<@T0>.value,int>.type>>",
        "h:int(@T0)<template<typename,enable_if<is_int<@T0>.value,int>.type>>",
        "sz:decltype(@p0.length())(@T0)<template<typename>>",
        "sz:decltype(@p0.size())(@T0)<template<typename>>"
      )
      cpg.method.nameExact("use").call.l.map(call => call.code -> call.callee.fullName.l) shouldBe List(
        "h(1)"               -> List("h:int(@T0)<template<typename,enable_if<is_int<@T0>.value,int>.type>>"),
        "h(1.0)"             -> List("h:int(@T0)<template<typename,enable_if<!is_int<@T0>.value,int>.type>>"),
        "sz(v)"              -> List("sz:decltype(@p0.size())(@T0)<template<typename>>"),
        "sz(w)"              -> List("sz:decltype(@p0.length())(@T0)<template<typename>>"),
        "g<int, 3>(v, 1, 2)" -> List(
          "g:void(C<@T0>,@T3...)<template<typename,int,template<typename>class,typename...>>"
        )
      )
    }
  }

  "A call of a function template through a forwarding reference" should {
    val cpg = code("template <typename T> void tr(T&& v) {}\nvoid use() { tr(1); }\n")

    "be named as the template, with its template head, and link to it" in {
      cpg.call.nameExact("tr").l.map(call => call.methodFullName -> call.callee.isExternal.l) shouldBe List(
        "tr:void(@T0&&)<template<typename>>" -> List(false)
      )
    }
  }

  "Function templates that differ in a fold, a subscript, a new-expression, a pack size or a comma expression" should {
    val cpg = code("""
        |template <bool B, typename T = void> struct enable_if {};
        |template <typename T> struct enable_if<true, T> { typedef T type; };
        |template <typename... T, typename enable_if<((sizeof(T) + ...) == 8), int>::type = 0> int fo(T... t) { return 1; }
        |template <typename... T, typename enable_if<((sizeof(T) + ...) == 16), int>::type = 0> int fo(T... t) { return 2; }
        |template <typename... T> auto lf(T... t) -> decltype((... + t)) { return (... + t); }
        |template <typename... T> auto lf(T... t) -> decltype((t + ... + 0)) { return (t + ... + 0); }
        |template <typename T> auto ix(T t) -> decltype(t[0]) { return t[0]; }
        |template <typename T> auto ix(T t) -> decltype(t[1]) { return t[1]; }
        |template <typename T> auto mk(T t) -> decltype(new T(t)) { return new T(t); }
        |template <typename T> auto mk(T t) -> decltype(T{t}) { return T{t}; }
        |template <typename... T> auto cnt(T... t) -> typename enable_if<(sizeof...(T) > 1), int>::type { return 0; }
        |template <typename... T> auto cnt(T... t) -> typename enable_if<(sizeof...(T) > 2), int>::type { return 0; }
        |template <typename T, typename U> auto ad(T t, U u) -> decltype(t + u, t) { return t; }
        |template <typename T, typename U> auto ad(T t, U u) -> decltype(t - u, t) { return t; }
        |""".stripMargin)

    "be different methods" in {
      cpg.method.nameExact("fo", "lf", "ix", "mk", "cnt", "ad").fullName.sorted.l shouldBe List(
        "ad:decltype(((@p0+@p1),@p0))&(@T0,@T1)<template<typename,typename>>",
        "ad:decltype(((@p0-@p1),@p0))&(@T0,@T1)<template<typename,typename>>",
        "cnt:enable_if<((sizeof...(@T0)>1)),int>.type(@T0...)<template<typename...>>",
        "cnt:enable_if<((sizeof...(@T0)>2)),int>.type(@T0...)<template<typename...>>",
        "fo:int(@T0...)<template<typename...,enable_if<(((sizeof(@T0)+...)==16)),int>.type>>",
        "fo:int(@T0...)<template<typename...,enable_if<(((sizeof(@T0)+...)==8)),int>.type>>",
        "ix:decltype(@p0[0])(@T0)<template<typename>>",
        "ix:decltype(@p0[1])(@T0)<template<typename>>",
        "lf:decltype((...+@p0))(@T0...)<template<typename...>>",
        "lf:decltype((@p0+...+0))(@T0...)<template<typename...>>",
        "mk:decltype(@T0{@p0})(@T0)<template<typename>>",
        "mk:decltype(new @T0(@p0))(@T0)<template<typename>>"
      )
    }
  }

  "Function templates that differ in a type trait, where the defines give GCC's trait keywords" should {
    // CDT reads `__is_class` as a keyword only when `__GNUC__` selects a GCC version that has it.
    val cpg = code("""
        |template <bool B, typename T = void> struct enable_if {};
        |template <typename T> struct enable_if<true, T> { typedef T type; };
        |template <typename T, typename enable_if<__is_class(T), int>::type = 0> int tr(T t) { return 1; }
        |template <typename T, typename enable_if<__is_enum(T), int>::type = 0> int tr(T t) { return 2; }
        |""".stripMargin).withConfig(Config().withDefines(Set("__GNUC__=13", "__GNUC_MINOR__=2")))

    "be different methods" in {
      cpg.method.nameExact("tr").fullName.sorted.l shouldBe List(
        "tr:int(@T0)<template<typename,enable_if<__is_class(@T0),int>.type>>",
        "tr:int(@T0)<template<typename,enable_if<__is_enum(@T0),int>.type>>"
      )
    }
  }

  "A function with a deduced return declared where its definition is not seen" should {
    val cpg = code("auto mk();\nauto mk2(int a);\nauto none();\n", "h.hpp")
      .moreCode("#include \"h.hpp\"\nauto mk() { return 1; }\nlong mk2(long a) { return a; }\n", "a.cpp")
      .moreCode("#include \"h.hpp\"\nvoid use() { mk(); mk2(1); none(); }\n", "b.cpp")

    "be named as its one definition, while an overload or a missing definition keeps its own method" in {
      cpg.method.nameExact("mk", "mk2", "none").isExternal(false).fullName.sorted.l shouldBe List(
        "mk2:ANY(int)",
        "mk2:long(long)",
        "mk:int()",
        "none:ANY()"
      )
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
        |enum E { A, B };
        |template <E e> struct En { int v; };
        |template <typename T, T v> struct Ic { T w; };
        |void f(Val<0> p) {}
        |void f(Val<(int *)nullptr> p) {}
        |void f(Val<0u> p) {}
        |void f(Val<false> p) {}
        |void f(Val<B> p) {}
        |void h(Fixed<4> p) {}
        |void h(En<B> p) {}
        |void h(Ic<int, 1> p) {}
        |""".stripMargin)

    "be different methods, each argument written with its type where the parameter's type is not fixed" in {
      cpg.method.nameExact("f", "h").fullName.sorted.l shouldBe List(
        "f:void(Val<(E)1>)",
        "f:void(Val<(bool)0>)",
        "f:void(Val<(int)0>)",
        "f:void(Val<(int*)0>)",
        "f:void(Val<(unsigned int)0>)",
        "h:void(En<1>)",
        "h:void(Fixed<4>)",
        "h:void(Ic<int,(int)1>)"
      )
    }
  }

  "A function declared with a typedef of void as its parameter list" should {
    val cpg = code("typedef void VOID;\nint f(VOID);\nstruct S { int m(VOID) const; };\n", "h.hpp")
      .moreCode("#include \"h.hpp\"\nint f(void) { return 1; }\nint S::m() const { return 2; }\n", "a.cpp")
      .moreCode("#include \"h.hpp\"\nint use(const S& s) { return f() + s.m(); }\n", "b.cpp")

    "be one method, which the calls link to" in {
      cpg.method.nameExact("f", "m").isExternal(false).fullName.sorted.l shouldBe List("S.m:int()<const>", "f:int()")
      cpg.call.nameExact("f", "m").callee.filename.l shouldBe List("a.cpp", "a.cpp")
    }
  }

  "Overloads on a GCC vector type and its element type" should {
    val cpg = code("""
        |typedef long long v2di __attribute__((__vector_size__(16)));
        |typedef long long i64;
        |int f(v2di x) { return 1; }
        |int f(long long x) { return 2; }
        |int f(const v2di* x) { return 3; }
        |int use(v2di v, i64 w) { return f(v) + f(w); }
        |""".stripMargin)

    "be different methods, the vector written with its attribute" in {
      cpg.method.nameExact("f").fullName.sorted.l shouldBe List(
        "f:int(const long long __attribute__((vector_size(16)))*)",
        "f:int(long long __attribute__((vector_size(16))))",
        "f:int(long long)"
      )
      // CDT reads the vector typedef as its element type, so it resolves both calls to the first overload
      cpg.call.codeExact("f(v)").callee.lineNumber.l shouldBe List(4)
    }
  }

  "Instances of class templates with default template arguments" should {
    val cpg = code("""
        |template <class T> struct less {};
        |template <class T> struct allocator {};
        |template <class A, class B> struct pair {};
        |template <class K, class V, class C = less<K>, class Al = allocator<pair<const K, V>>> struct map {};
        |template <class T, int N = 4, bool B = true> struct Arr {};
        |void f(map<int, map<int, map<int, int>>> m) {}
        |void g(map<int, int, less<long>> m) {}
        |void h(Arr<int> a, Arr<int, 5> b, Arr<int, 4, false> c) {}
        |void use(map<int, map<int, map<int, int>>>& m, map<int, int, less<long>>& n, Arr<int>& a, Arr<int, 5>& b) { f(m); g(n); h(a, b, Arr<int, 4, false>()); }
        |""".stripMargin)

    "leave out the arguments equal to their defaults, and the calls link" in {
      cpg.method.nameExact("f", "g", "h").fullName.sorted.l shouldBe List(
        "f:void(map<int,map<int,map<int,int>>>)",
        "g:void(map<int,int,less<long>>)",
        "h:void(Arr<int>,Arr<int,5>,Arr<int,4,0>)"
      )
      cpg.call.nameExact("f", "g", "h").callee.isExternal.l shouldBe List(false, false, false)
    }
  }

  "A call of a base class's non-virtual operator() through a derived object" should {
    val cpg = code("""
        |struct B { int operator()(int v) { return v; } };
        |struct D : B {};
        |template <typename T> struct Box { int operator()(T t) { return 0; } };
        |struct E : Box<int> {};
        |int use(D& d, E& e) { return d(1) + e(2); }
        |""".stripMargin)

    "be named as, and link to, the base class's operator" in {
      cpg.call.nameExact("()").l.map(call => (call.code, call.methodFullName, call.callee.isExternal.l)) shouldBe List(
        ("d(1)", "B.():int(int)", List(false)),
        ("e(2)", "Box.():int(T)", List(false))
      )
    }
  }

  "Calls of functions of two files' unnamed namespaces, and of static functions" should {
    val cpg = code(
      "namespace { int helper(int x) { return x; } }\nstatic int st(int x) { return x; }\nint a() { return helper(1) + st(1); }\n",
      "a.cpp"
    ).moreCode(
      "namespace { int helper(int x) { return x + 1; } }\nstatic int st(int x) { return x; }\nint b() { return helper(2) + st(2); }\n",
      "b.cpp"
    )

    "keep the name of the function they call" in {
      cpg.call.nameNot("<operator>.*").l.map(call => call.code -> call.name).sorted shouldBe List(
        "helper(1)" -> "helper",
        "helper(2)" -> "helper",
        "st(1)"     -> "st",
        "st(2)"     -> "st"
      )
      cpg.call
        .nameNot("<operator>.*")
        .l
        .map(call => s"${call.file.name.head} -> ${call.callee.filename.l}")
        .sorted shouldBe List(
        "a.cpp -> List(a.cpp)",
        "a.cpp -> List(a.cpp)",
        "b.cpp -> List(b.cpp)",
        "b.cpp -> List(b.cpp)"
      )
    }
  }

  "A call of a base class's non-virtual member, a construction of a specialization, and a function reference" should {
    val cpg = code("""
        |struct B { int g() { return 1; } };
        |struct D : B { int h() { return 2; } };
        |template <typename T> struct Box { T v; int put(T t) { v = t; return 0; } };
        |struct E : Box<int> {};
        |int use(D& d, E& e) { return d.g() + d.h() + e.put(1); }
        |template <typename T> struct A { int v; A() : v(0) {} };
        |template <> struct A<int> { int w; A() : w(1) {} };
        |template <typename T> struct P { int v; P() : v(0) {} };
        |template <typename T> struct P<T*> { int q; P() : q(2) {} };
        |template <typename T> struct M { int v; M(); };
        |template <typename T> M<T>::M() : v(0) {}
        |template <> M<char>::M() : v(5) {}
        |void make() { A<int> a; P<int*> p; M<char> m; A<long> l; A<int>* n = new A<int>(); }
        |int (Box<int>::*ref)(int) = &Box<int>::put;
        |""".stripMargin)

    "link the member call to the base class's method" in {
      cpg.call
        .nameNot("<operator>.*")
        .code("d\\..*|e\\..*")
        .l
        .map(call => call.code -> call.callee.fullName.l) shouldBe List(
        "d.g()"    -> List("B.g:int()"),
        "d.h()"    -> List("D.h:int()"),
        "e.put(1)" -> List("Box.put:int(T)")
      )
    }

    "link each construction to the constructor of its specialization" in {
      cpg.call.nameExact("A", "P", "M").callee.lineNumber.l.sorted shouldBe List(7, 8, 8, 10, 13)
    }

    "name the function reference as the method it refers to" in {
      cpg.methodRef.code("put").methodFullName.l shouldBe List("Box.put:int(T)")
      cpg.methodRef.code("put").referencedMethod.isExternal.l shouldBe List(false)
    }
  }

  "A call of a base class's non-virtual member whose parameter is declared through a typedef" should {
    val cpg = code("""
        |typedef unsigned long size_t;
        |struct B { void m(size_t n) {} };
        |struct D : B {};
        |void use(D d) { d.m(1); }
        |""".stripMargin)

    "be named as, and link to, the base class's method" in {
      cpg.call.nameExact("m").l.map(call => call.methodFullName -> call.callee.isExternal.l) shouldBe List(
        "B.m:void(unsigned long)" -> List(false)
      )
    }
  }

  "A conversion function declared through a typedef, members of local classes, and a function of an unnamed namespace" should {
    val cpg = code(
      """
        |typedef unsigned long ulong_t;
        |struct S { operator ulong_t() const; };
        |S::operator unsigned long() const { return 0; }
        |int a() { struct L { int m() { return 1; } }; L l; return l.m(); }
        |int b(int x) { struct L { int m() { return 2; } }; L l; return l.m(); }
        |namespace { int helper(int x) { return x; } }
        |int c() { return helper(1); }
        |""".stripMargin,
      "a.cpp"
    ).moreCode("int helper(int x) { return x * 2; }\n", "c.cpp")
      .moreCode("int helper(int x);\nint d() { return helper(3); }\n", "d.cpp")

    "give each function one name of its own, and link the calls to it" in {
      cpg.method.isExternal(false).fullName("S\\..*|.*\\.L\\..*|.*helper.*").fullName.sorted.l shouldBe List(
        "<anonymous>.helper:int(int)",
        "S.unsigned long:unsigned long()<const>",
        "a().L.m:int()",
        "b(int).L.m:int()",
        "helper:int(int)"
      )
      cpg.call
        .nameExact("m", "helper")
        .l
        .map(call => call.code -> call.callee.filename.l.zip(call.callee.lineNumber.l)) shouldBe List(
        "l.m()"     -> List(("a.cpp", 5)),
        "l.m()"     -> List(("a.cpp", 6)),
        "helper(1)" -> List(("a.cpp", 7)),
        "helper(3)" -> List(("c.cpp", 1))
      )
    }
  }

  "A function template whose parameter is named otherwise in its declaration and its definition" should {
    val cpg = code("template <typename T> int tw(T t);\nint use() { return tw(1); }\n", "a.cpp")
      .moreCode("template <typename U> int tw(U u) { return 1; }\ntemplate int tw<int>(int);\n", "b.cpp")

    "be one method, written with its template parameters by position, which the call links to" in {
      cpg.method.nameExact("tw").fullName.l shouldBe List("tw:int(@T0)<template<typename>>")
      cpg.call.nameExact("tw").callee.filename.l shouldBe List("b.cpp")
    }
  }

  "A function template whose dependent return names its parameter otherwise in its declaration and its definition" should {
    val cpg = code(
      "struct V { int size(); };\ntemplate <typename T> auto sz(T t) -> decltype(t.size());\nint use(V v) { return sz(v); }\n",
      "a.cpp"
    ).moreCode(
      "struct V { int size(); };\ntemplate <typename U> auto sz(U u) -> decltype(u.size()) { return u.size(); }\n",
      "b.cpp"
    )

    "be one method, written with its function parameters by position, which the call links to" in {
      cpg.method.nameExact("sz").fullName.l shouldBe List("sz:decltype(@p0.size())(@T0)<template<typename>>")
      cpg.call.nameExact("sz").callee.filename.l shouldBe List("b.cpp")
    }
  }

  "Templates that differ in a dependent array bound, a dependent value argument or a function template argument" should {
    val cpg = code("""
        |template <typename T, unsigned short N> struct A {
        |  int f(const A& o) { return 1; }
        |  int f(const A<T, N + 1>& o) { return 2; }
        |};
        |template <unsigned N> int g(int (&a)[N]) { return 1; }
        |template <unsigned N> int g(int (&a)[N + 1]) { return 2; }
        |template <int I, typename P> int get(P p);
        |template <typename T> auto h(T t) -> decltype(get<0>(t)) { return 0; }
        |template <typename T> auto h(T t) -> decltype(get<1>(t)) { return 1; }
        |""".stripMargin)

    "be different methods, each written out" in {
      cpg.method.nameExact("f", "g", "h").fullName.sorted.l shouldBe List(
        "A.f:int(const A<T,(N+1)>&)",
        "A.f:int(const A<T,N>&)",
        "g:int(int(&)[(@T0+1)])<template<unsigned int>>",
        "g:int(int(&)[@T0])<template<unsigned int>>",
        "h:decltype(get<0>(@p0))(@T0)<template<typename>>",
        "h:decltype(get<1>(@p0))(@T0)<template<typename>>"
      )
    }
  }

  "Members of a class template whose parameter types differ in a conditional template argument" should {
    val cpg = code("""
        |template <int N> struct Arr { int a[N]; };
        |template <int N> struct B {
        |  int f(Arr<(N > 1 ? 1 : 2)> a) { return 0; }
        |  int f(Arr<(N > 2 ? 1 : 2)> a) { return 1; }
        |  virtual int g(Arr<(N > 1 ? 1 : 2)> a) { return 0; }
        |};
        |template <int N> struct D : B<N> {};
        |int use(D<3>* p, Arr<1> a) { return p->g(a); }
        |""".stripMargin)

    "be different methods, with the conditional written out, and a virtual call through a derived class links" in {
      cpg.method.nameExact("f").fullName.sorted.l shouldBe List(
        "B.f:int(Arr<(((N>1)?1:2))>)",
        "B.f:int(Arr<(((N>2)?1:2))>)"
      )
      cpg.call.nameExact("g").callee.isExternal.l shouldBe List(false)
    }
  }

  "A virtual call whose override is in a class derived from a class template instance" should {
    val cpg = code("""
        |template <typename T> struct Box { virtual int v(T t) { return 0; } virtual int w(T t) const; };
        |struct D : Box<int> { int v(int t) override { return 1; } int w(int t) const override; };
        |int D::w(int t) const { return 2; }
        |int use(Box<int>* p) { return p->v(1) + p->w(2); }
        |""".stripMargin)

    "reach the override" in {
      cpg.call.nameExact("v").callee.fullName.sorted.l shouldBe List("Box.v:int(T)", "D.v:int(int)")
      cpg.call.nameExact("w").callee.fullName.sorted.l should contain("D.w:int(int)<const>")
    }
  }

  "A function CDT gives no binding, and a return type CDT cannot resolve" should {
    val cpg = code(
      """
        |namespace n {
        |template <bool B, typename T = void> struct enable_if {};
        |template <typename T> struct enable_if<true, T> { typedef T type; };
        |struct S {
        |  template <typename T, typename enable_if<__is_class(T), int>::type = 0> int tr(T v) { return 1; }
        |  template <typename T, typename enable_if<__is_enum(T), int>::type = 0> int tr(T v) { return 2; }
        |};
        |}
        |struct R { Unknown sendMsg(int x); std::vector<Unknown> list(); };
        |""".stripMargin,
      "h.hpp"
    ).moreCode(
      "#include \"h.hpp\"\nUnknown R::sendMsg(int x) { return 0; }\nstd::vector<Unknown> R::list() { return {}; }\n",
      "a.cpp"
    ).moreCode("#include \"h.hpp\"\nint use(R& r) { r.sendMsg(1); r.list(); return 0; }\n", "b.cpp")

    "be named in its class with its template head as written, so that two templates keep two names" in {
      // CDT reads the second template as a redefinition of the first, as it parses no trait keyword without `__GNUC__`
      cpg.method.nameExact("tr").fullName.sorted.l shouldBe List(
        "n.S.tr:int(@T0)<template<typename,enable_if<__is_class(T),int>.type>>",
        "n.S.tr:int(T)<template<typename,enable_if<__is_enum(T),int>.type>>"
      )
    }

    "be named with an unresolved return in its declaration and its definition alike, and the calls link to the definition" in {
      cpg.method.nameExact("sendMsg", "list").isExternal(false).fullName.sorted.l shouldBe List(
        "R.list:ANY()",
        "R.sendMsg:ANY(int)"
      )
      cpg.call.nameExact("sendMsg", "list").callee.filename.l shouldBe List("a.cpp", "a.cpp")
    }
  }

  "A virtual call of a member that its class defines outside its declaration" should {
    val cpg = code(
      "struct B { virtual int f(); };\nstruct D : B { int f() override; };\nstruct E : D { int f() override; };\n",
      "h.hpp"
    ).moreCode("#include \"h.hpp\"\nint D::f() { return 1; }\nint E::f() { return 2; }\n", "a.cpp")
      .moreCode("#include \"h.hpp\"\nint use(D* d) { return d->f(); }\n", "b.cpp")

    "link to that definition and to its overrides" in {
      val callees = cpg.call.nameExact("f").callee.l.map(method => s"${method.fullName}@${method.filename}")
      callees should contain allElementsOf List("D.f:int()@a.cpp", "E.f:int()@a.cpp")
    }
  }

  "Explicit specializations of a function template whose arguments the file cannot resolve" should {
    val cpg = code("""
        |template <typename T> void field(const T* m);
        |template <> void field<Unknown>(const Unknown* m) {}
        |template <> void field<Other>(const Other* m) {}
        |""".stripMargin)

    "keep their arguments as written" in {
      cpg.method.nameExact("field").isExternal(false).fullName.sorted.l shouldBe List(
        "field:void(const @T0*)<template<typename>>",
        "field<Other>:void(const Other*)",
        "field<Unknown>:void(const Unknown*)"
      )
    }
  }

  "Function templates that differ only in a return CDT cannot write" should {
    val cpg = code("""
        |template <typename T> typename std::enable_if<std::is_same<T, int>::value, int>::type pick(T t) { return 1; }
        |template <typename T> typename std::enable_if<std::is_same<T, long>::value, int>::type pick(T t) { return 2; }
        |""".stripMargin)

    "be two methods, each return written as declared" in {
      // the second is a redefinition to CDT, which cannot tell the two returns apart
      cpg.method.nameExact("pick").fullName.sorted.l shouldBe List(
        "pick:std.enable_if<std.is_same<T,int>.value,int>.type(@T0)<template<typename>>",
        "pick:std.enable_if<std.is_same<T,long>.value,int>.type(T)<template<typename>>"
      )
    }
  }

  "Overloaded function templates whose parameter types name a class template's parameter or a class T0" should {
    val cpg = code("""
        |template <typename T0> struct S {
        |  template <typename U> int f(T0 a, U b) { return 1; }
        |  template <typename U> int f(U a, T0 b) { return 2; }
        |};
        |struct T0 {};
        |template <typename U> int g(T0 a, U b) { return 1; }
        |template <typename U> int g(U a, T0 b) { return 2; }
        |int use(S<int> &s) { return s.f(1, 2.0) + s.f(2.0, 1); }
        |""".stripMargin)

    "be two methods each, a function template's own parameter written apart from any name" in {
      cpg.method.nameExact("f", "g").isExternal(false).fullName.sorted.l shouldBe List(
        "S.f:int(@T0,T0)<template<typename>>",
        "S.f:int(T0,@T0)<template<typename>>",
        "g:int(@T0,T0)<template<typename>>",
        "g:int(T0,@T0)<template<typename>>"
      )
      cpg.call.nameExact("f").l.sortBy(_.code).map(_.callee.lineNumber.l) shouldBe List(List(3), List(4))
    }
  }

  "Overloads on instances of a template with a value pack whose values share a number" should {
    val cpg = code("""
        |template <auto... Vs> struct L {};
        |void f(L<0, 'a'> p) {}
        |void f(L<0, 97> p) {}
        |void f(L<0, true> p) {}
        |void f(L<0, 1> p) {}
        |""".stripMargin)

    "be methods of names of their own, each value written with its type" in {
      cpg.method.nameExact("f").isExternal(false).fullName.sorted.l shouldBe List(
        "f:void(L<(int)0,(bool)1>)",
        "f:void(L<(int)0,(char)97>)",
        "f:void(L<(int)0,(int)1>)",
        "f:void(L<(int)0,(int)97>)"
      )
    }
  }

  "Overloads on instances of a template with a pointer value, declared in one file and defined in another" should {
    val header =
      "namespace n { int g1, g2; }\nint g3;\ntemplate <int *P> struct Ptr {};\nint f(Ptr<&n::g1> p);\nint f(Ptr<&n::g2> p);\nint f(Ptr<&g3> p);\nint f(Ptr<nullptr> p);\nint k(Ptr<&g3> p);\n"
    val cpg = code(header, "p.hpp")
      .moreCode("#include \"p.hpp\"\nint use() { Ptr<&g3> q; return f(Ptr<&n::g1>()) + f(q) + k(q); }\n", "u.cpp")
      .moreCode(
        "#include \"p.hpp\"\nusing namespace n;\nint f(Ptr<&g1> p) { return 1; }\nint f(Ptr<&g3> p) { return 3; }\nint k(Ptr<&g3> p) { return 4; }\n",
        "d.cpp"
      )

    "be named by the entities, and each call linked to its definition" in {
      cpg.method.nameExact("f").fullName.sorted.l shouldBe List(
        "f:int(Ptr<&g3>)",
        "f:int(Ptr<&n.g1>)",
        "f:int(Ptr<&n.g2>)",
        "f:int(Ptr<nullptr>)"
      )
      cpg.call
        .nameExact("f", "k")
        .l
        .sortBy(_.code)
        .map(call => call.code -> call.callee.map(_.filename).l) shouldBe List(
        "f(Ptr<&n::g1>())" -> List("d.cpp"),
        "f(q)"             -> List("d.cpp"),
        "k(q)"             -> List("d.cpp")
      )
    }
  }

  "A function a header defines as an inline stub and its source defines again in the same namespace" should {
    // CDT binds `v` to the header's stub, the first definition in the unit, and reports the source's definition as a
    // redefinition
    val cpg = code(
      """#include "v.h"
        |namespace N {
        |void w(E e, __builtin_va_list a) { v(e, a); }
        |void v(E e, __builtin_va_list a) {
        |  struct Out { int put(int c) { return c; } };
        |  Out o;
        |  o.put(1);
        |}
        |}
        |""".stripMargin,
      "v.cpp"
    ).moreCode("namespace N {\nenum E : unsigned char {};\ninline void v(E, __builtin_va_list) {}\n}\n", "v.h")

    "name both definitions as one function, and link the call to the source's definition" in {
      val signature = "void(N.E,char*(*)())"
      cpg.method.nameExact("v").l.map(m => (m.fullName, m.filename)).sorted shouldBe List(
        (s"N.v:$signature", "v.cpp"),
        (s"N.v<duplicate>0:$signature", "v.h")
      )
      cpg.call.nameExact("v").callee.map(m => (m.filename, m.lineNumber)).l shouldBe List(("v.cpp", Some(4)))
    }

    "name the members of a class local to the source's definition by that function" in {
      cpg.method.nameExact("put").fullName.l shouldBe List("N.v(N.E,char*(*)()).Out.put:int(int)")
    }
  }

  "A namespaced function defined twice in one file" should {
    val cpg = code(
      "namespace N { inline void f(__builtin_va_list) {} }\nnamespace N { void f(__builtin_va_list a) { } }\n",
      "a.cpp"
    )

    "give the second definition the first one's name and signature" in {
      cpg.method.nameExact("f").l.sortBy(_.lineNumber).map(_.fullName) shouldBe List(
        "N.f:void(char*(*)())",
        "N.f<duplicate>0:void(char*(*)())"
      )
    }
  }
}
