package io.joern.x2cpg.frontendspecific.c2cpg

object Defines {

  // Name of the tag c2cpg gives the TYPE_DECL of a C++ class for each of its virtual bases, which all paths to that base
  // share as one subobject (`struct D : virtual B`). Its value is the base's full name as it appears in the TYPE_DECL's
  // INHERITS_FROM_TYPE_FULL_NAME.
  val VirtualBaseTag = "VIRTUAL_BASE"

  // Name of the tag c2cpg gives a C++ virtual call whose name lookup, which CDT does, finds a member function of another
  // class than the receiver's (`struct D : A {}; d->f()` finds `A::f`). Its value is the call's full name with that
  // class in place of the receiver's (`A.f:int()`).
  val CalledDeclarationTag = "CALLED_DECLARATION"

}
