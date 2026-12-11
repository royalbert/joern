package io.joern.x2cpg.frontendspecific.c2cpg

import io.joern.x2cpg.Defines.DynamicCallUnknownFullName
import io.shiftleft.codepropertygraph.generated.Cpg
import io.shiftleft.codepropertygraph.generated.DispatchTypes
import io.shiftleft.codepropertygraph.generated.EdgeTypes
import io.shiftleft.codepropertygraph.generated.Languages
import io.shiftleft.codepropertygraph.generated.PropertyNames
import io.shiftleft.codepropertygraph.generated.nodes.Call
import io.shiftleft.codepropertygraph.generated.nodes.Method
import io.shiftleft.codepropertygraph.generated.nodes.TypeDecl
import io.shiftleft.passes.CpgPass
import io.shiftleft.semanticcpg.language.*

import scala.collection.mutable

/** Sets the callees of each C++ virtual call through a class member, in place of the CALL edges that
  * `DynamicCallLinker` wrote for it. A call through a class `T` of a method `m` can run:
  *
  *   - where `T` defines `m`, that method and its overrides in `T`'s subclasses;
  *   - where `T` inherits `m`, for `T` and each class `X` that derives from it, the final overriders of the inherited
  *     `m` for each subobject of `T` in `X` ([class.virtual]/2). A virtual base, which c2cpg records with a
  *     [[Defines.VirtualBaseTag]] tag, is one subobject that all classes naming it share ([class.mi]/4), so the final
  *     overrider can be in a class that does not derive from `T`.
  *
  * Which `m` `T` inherits is the one name lookup finds, which CDT does in c2cpg and which accounts for
  * using-declarations and hiding. c2cpg records it with a [[Defines.CalledDeclarationTag]] tag on the call where it is
  * a member of another class than `T`. Its final overrider lies on a path from `T` to that class. Where the call has no
  * such tag, or the graph has no path from `T` to that class, the inherited `m` is on each path up from `T` the first
  * one found.
  *
  * A class's methods are its AST children and the internal methods it binds whose full name places them in it (a member
  * defined out of line). An override is a subclass's method of the same name and signature, or the method a subclass
  * binds under them (an override of a member of a class template instance, whose own signature differs).
  *
  * A call whose class holds no such method keeps the callees `DynamicCallLinker` gave it, and so do calls that are not
  * through a class member, such as calls through a function pointer. Methods of other calls lose the CALL edges that do
  * not lead to one of these callees, and duplicate CALL edges.
  */
class CppVirtualCallLinker(cpg: Cpg) extends CpgPass(cpg) {

  import CppVirtualCallLinker.*

  // Per method full name, the methods a call of that name can run, where the call's class defines the method
  private val validM         = mutable.Map.empty[String, mutable.LinkedHashSet[String]]
  private val subclassCache  = mutable.Map.empty[String, mutable.LinkedHashSet[String]]
  private val typeMap        = mutable.Map.empty[String, TypeDecl]
  private val methodMap      = mutable.Map.empty[String, Method]
  private val baseCache      = mutable.Map.empty[String, List[(String, Boolean)]]
  private val ancestorCache  = mutable.Map.empty[String, Set[String]]
  private val subobjectCache = mutable.Map.empty[(String, String, String), Subobjects]
  // Per method full name and the class of the declaration the call names, the methods a call of that name can run,
  // where the call's class inherits the method
  private val inheritedCache = mutable.Map.empty[(String, Option[String]), Option[List[String]]]

  override def run(dstGraph: DiffGraphBuilder): Unit = {
    if (!cpg.metaData.language.exists(language => language == Languages.NEWC || language == Languages.C)) return
    val calls = cpg.call.filter(_.dispatchType == DispatchTypes.DYNAMIC_DISPATCH).l
    if (calls.isEmpty) return
    initMaps()
    for {
      typeDecl <- cpg.typeDecl
      method   <- typeDecl._methodViaAstOut ++ boundOwnMethods(typeDecl)
    } {
      validM.put(
        method.fullName,
        allSubclasses(typeDecl.fullName).flatMap(staticLookup(_, method.name, method.signature))
      )
    }
    calls.foreach(setCallees(_, dstGraph))
  }

  private def initMaps(): Unit = {
    cpg.typeDecl.foreach { typeDecl => typeMap.put(typeDecl.fullName, typeDecl) }
    cpg.method.filterNot(_.name.startsWith("<operator>")).foreach { method => methodMap.put(method.fullName, method) }
  }

  /** Returns the methods the class binds that are its own but not its AST children: members defined out of line. An
    * inherited or external method that its vtable lists is not one, nor is a member of a nested class. A binding may
    * have no REF.
    */
  private def boundOwnMethods(typeDecl: TypeDecl): Iterator[Method] =
    typeDecl.bindsOut.flatMap(_.refOut).collectAll[Method].filter { bound =>
      !bound.isExternal && declaringTypeFullName(bound) == typeDecl.fullName && !bound._astIn.exists {
        case _: TypeDecl => true
        case _           => false
      }
    }

  /** Returns the full name of the class whose member the method is: the method's full name without its name and
    * signature.
    */
  private def declaringTypeFullName(method: Method): String =
    method.fullName.stripSuffix(s":${method.signature}").stripSuffix(s".${method.name}")

  private def setCallees(call: Call, dstGraph: DiffGraphBuilder): Unit = {
    if (call.methodFullName == "<empty>" || call.methodFullName == DynamicCallUnknownFullName) return
    callees(call).foreach { targets =>
      val methods                  = targets.flatMap(methodFullNameToNode).distinct
      val (externalMs, internalMs) = methods.partition(_.isExternal)
      val wanted                   = if (externalMs.nonEmpty && internalMs.nonEmpty) internalMs else methods
      val linked                   = mutable.Set.empty[Method]
      call.outE(EdgeTypes.CALL).foreach { edge =>
        edge.dst match {
          case method: Method if wanted.contains(method) && linked.add(method) =>
          case _                                                               => dstGraph.removeEdge(edge)
        }
      }
      wanted.filterNot(linked.contains).foreach(dstGraph.addEdge(call, _, EdgeTypes.CALL))
    }
  }

  /** Returns the full names of the methods the call can run, or nothing where the call's class holds no method of the
    * call's name and signature.
    */
  private def callees(call: Call): Option[List[String]] = {
    val declaration = call._tagViaTaggedByOut.nameExact(Defines.CalledDeclarationTag).value.headOption
    if (!call.methodFullName.contains(":")) return None
    // the signature may hold a `:` of its own (a conditional in a template argument)
    val (fullName, signature) =
      if (call.signature.nonEmpty && call.methodFullName.endsWith(s":${call.signature}")) {
        (call.methodFullName.stripSuffix(s":${call.signature}"), call.signature)
      } else {
        val index = call.methodFullName.lastIndexOf(":")
        (call.methodFullName.take(index), call.methodFullName.drop(index + 1))
      }
    val typeDeclFullName = fullName.stripSuffix(s".${call.name}")
    val declaringClass   = declaration.map(_.stripSuffix(s":$signature").stripSuffix(s".${call.name}"))
    // Every class that holds a subobject of a class that defines the method derives from it, so there a virtual base
    // adds no target.
    validM.get(call.methodFullName).map(_.toList).orElse {
      inheritedCache.getOrElseUpdate(
        (call.methodFullName, declaringClass), {
          val overriders = finalOverriders(typeDeclFullName, call.name, signature, declaringClass)
          Option.when(overriders.nonEmpty)(overriders)
        }
      )
    }
  }

  /** Recursively returns all the sub-types of the given type declaration, the type itself first. Does account for
    * circular hierarchies.
    */
  private def allSubclasses(typeDeclFullName: String): mutable.LinkedHashSet[String] =
    subclassCache.getOrElseUpdate(
      typeDeclFullName,
      typeMap.get(typeDeclFullName) match {
        case Some(typeDecl) => subclassTraversal(typeDecl, mutable.LinkedHashSet.empty).map(_.fullName)
        case None           => mutable.LinkedHashSet.empty
      }
    )

  private def subclassTraversal(
    cur: TypeDecl,
    visitedNodes: mutable.LinkedHashSet[TypeDecl]
  ): mutable.LinkedHashSet[TypeDecl] = {
    if (visitedNodes.add(cur)) {
      cpg.typ
        .fullNameExact(cur.fullName)
        .inheritsFromIn
        .collectAll[TypeDecl]
        .foreach(subclassTraversal(_, visitedNodes))
    }
    visitedNodes
  }

  /** Returns the class's method of the given name and signature: its own, or the one it binds under them. */
  private def staticLookup(typeDeclFullName: String, name: String, signature: String): Option[String] =
    typeMap.get(typeDeclFullName).flatMap { typeDecl =>
      typeDecl._methodViaAstOut
        .nameExact(name)
        .signatureExact(signature)
        .fullName
        .headOption
        .orElse(
          typeDecl.bindsOut
            .filter(binding => binding.name == name && binding.signature == signature)
            .map(_.methodFullName)
            .find(methodMap.contains)
        )
    }

  /** Returns the class's direct bases, each with whether it is virtual. */
  private def bases(typeDeclFullName: String): List[(String, Boolean)] =
    baseCache.getOrElseUpdate(
      typeDeclFullName,
      typeMap.get(typeDeclFullName).toList.flatMap { typeDecl =>
        val virtualBases = typeDecl._tagViaTaggedByOut.nameExact(Defines.VirtualBaseTag).value.toSet
        typeDecl._typeViaInheritsFromOut.l.flatMap { base =>
          base.referencedTypeDecl.fullName.map(_ -> virtualBases.contains(base.fullName))
        }
      }
    )

  /** Returns the classes the class derives from, directly or not. */
  private def ancestors(typeDeclFullName: String): Set[String] =
    ancestorCache.getOrElseUpdate(
      typeDeclFullName, {
        val found = mutable.LinkedHashSet.empty[String]
        val todo  = mutable.Stack(typeDeclFullName)
        while (todo.nonEmpty) {
          bases(todo.pop()).foreach { case (base, _) => if (found.add(base)) todo.push(base) }
        }
        found.toSet
      }
    )

  /** Returns the methods of the given name and signature that the class inherits: on each path up the hierarchy, the
    * method of the first superclass that defines one. A method that such a superclass overrides is not one. Where the
    * declaring class, the class of the method name lookup finds, is given and one of the class's superclasses, the
    * paths go only through the superclasses that are or derive from it. Each comes with the last virtual base on its
    * path, if any.
    */
  private def nearestInheritedMethods(
    typeDeclFullName: String,
    name: String,
    signature: String,
    declaringClass: Option[String]
  ): List[(String, Option[String])] = {
    val visited = mutable.Set[(String, Option[String], Option[String])]((typeDeclFullName, None, declaringClass))
    // `towards` is the declaring class until the path reaches it
    def lookup(
      fullName: String,
      virtualBase: Option[String],
      towards: Option[String]
    ): List[(String, Option[String])] = {
      val towardsDeclaring = bases(fullName).filter { case (superClass, _) =>
        towards.exists(target => target == superClass || ancestors(superClass).contains(target))
      }
      val (superClasses, superTowards) =
        if (towardsDeclaring.nonEmpty) (towardsDeclaring, towards) else (bases(fullName), None)
      superClasses.flatMap { case (superClass, isVirtual) =>
        val lastVirtualBase = if (isVirtual) Some(superClass) else virtualBase
        val stillTowards    = superTowards.filterNot(_ == superClass)
        if (!visited.add((superClass, lastVirtualBase, stillTowards))) Nil
        else {
          staticLookup(superClass, name, signature) match {
            case Some(method) => List((method, lastVirtualBase))
            case None         => lookup(superClass, lastVirtualBase, stillTowards)
          }
        }
      }
    }
    lookup(typeDeclFullName, None, declaringClass).distinct
  }

  /** Returns the methods a call through the class may run of the method of the given name and signature, which the
    * class inherits: in each class X that is the class or derives from it, the final overriders of the inherited method
    * for each subobject of the class in X.
    */
  private def finalOverriders(
    typeDeclFullName: String,
    name: String,
    signature: String,
    declaringClass: Option[String]
  ): List[String] = {
    val inherited = nearestInheritedMethods(typeDeclFullName, name, signature, declaringClass)
    if (inherited.isEmpty) return Nil
    allSubclasses(typeDeclFullName).toList.flatMap { mostDerived =>
      val layout = subobjects(mostDerived, name, signature)
      layout.ofClass.get(typeDeclFullName).toList.flatten.flatMap { case (root, definerAbove) =>
        inherited.flatMap { case (method, virtualBase) =>
          // The inherited method's subobject lies below the last virtual base on its path, or else below the root of
          // the call's class's subobject. With no final overrider above that root, it is the topmost definer on the way
          // down to the inherited method.
          val overridersAbove = layout.overridersAbove(virtualBase.getOrElse(root))
          if (overridersAbove.nonEmpty) overridersAbove
          else if (virtualBase.isDefined) List(method)
          else List(definerAbove.getOrElse(method))
        }
      }
    }.distinct
  }

  /** Summarizes the subobjects of the class for the method of the given name and signature. A non-virtual base is a
    * subobject of each subobject that names it, and a virtual base is one subobject that all of them share. So each
    * subobject lies below one root, the class itself or one of its virtual bases, through non-virtual bases only. Two
    * subobjects of a class with the same root and the same topmost definer of the method on the way down from that root
    * have the same final overriders, so the walk visits each such pair once.
    */
  private def subobjects(mostDerived: String, name: String, signature: String): Subobjects =
    subobjectCache.getOrElseUpdate(
      (mostDerived, name, signature), {
        val ofClass = mutable.LinkedHashMap.empty[String, mutable.LinkedHashSet[(String, Option[String])]]
        // per virtual base, the subobjects that name it, each by its root and topmost definer
        val namedBy = mutable.LinkedHashMap.empty[String, mutable.LinkedHashSet[(String, Option[String])]]
        val roots   = mutable.LinkedHashSet(mostDerived)
        def visit(root: String, fullName: String, definerAbove: Option[String]): Unit = {
          val definer = definerAbove.orElse(staticLookup(fullName, name, signature))
          if (ofClass.getOrElseUpdate(fullName, mutable.LinkedHashSet.empty).add((root, definer))) {
            bases(fullName).foreach {
              case (base, true) =>
                namedBy.getOrElseUpdate(base, mutable.LinkedHashSet.empty).add((root, definer))
                if (roots.add(base)) visit(base, base, None)
              case (base, false) => visit(root, base, definer)
            }
          }
        }
        visit(mostDerived, mostDerived, None)
        // A definer is a final overrider when no subobject that contains it defines the method too ([class.virtual]/2;
        // in name lookup the containing one dominates, [class.member.lookup]). Above a root, they are, for each
        // subobject that names it, the final overriders above its own root, or where there are none, its topmost
        // definer.
        val above                                       = mutable.Map.empty[String, List[String]]
        def overridersAbove(root: String): List[String] = above.get(root) match {
          case Some(overriders) => overriders
          case None             =>
            above.put(root, Nil) // a circular hierarchy ends here
            val overriders = namedBy
              .get(root)
              .toList
              .flatten
              .flatMap { case (namingRoot, definer) =>
                val further = overridersAbove(namingRoot)
                if (further.nonEmpty) further else definer.toList
              }
              .distinct
            above.put(root, overriders)
            overriders
        }
        Subobjects(ofClass, overridersAbove)
      }
    )

  private def methodFullNameToNode(fullName: String): Option[Method] =
    cpg.graph.nodesWithProperty(PropertyNames.FullName, fullName).collectFirst { case method: Method => method }

}

object CppVirtualCallLinker {

  /** A class's subobjects for one method: per class, the roots of its subobjects, each with the topmost definer of the
    * method on the way down from that root; and per root, the final overriders among the subobjects that contain it.
    */
  private case class Subobjects(
    ofClass: mutable.LinkedHashMap[String, mutable.LinkedHashSet[(String, Option[String])]],
    overridersAbove: String => List[String]
  )

}
