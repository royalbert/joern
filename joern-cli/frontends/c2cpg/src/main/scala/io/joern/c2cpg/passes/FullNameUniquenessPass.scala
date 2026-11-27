package io.joern.c2cpg.passes

import io.joern.c2cpg.astcreation.Defines
import io.shiftleft.codepropertygraph.generated.nodes.{Method, NamespaceBlock, NewType, StoredNode, TypeDecl}
import io.shiftleft.codepropertygraph.generated.{Cpg, Properties, PropertyNames}
import io.shiftleft.passes.CpgPass
import io.shiftleft.semanticcpg.language.*
import io.shiftleft.semanticcpg.language.types.structure.NamespaceTraversal
import org.slf4j.LoggerFactory

/** Ensures that method, type decl, and namespace block fullNames are unique across the CPG. In C and C ++ code, these
  * elements can appear multiple times across different translation units, e.g., with static functions in different
  * files sharing the same name, classes declared and defined across different header and implementation files, or
  * namespaces spanning different files. Sometimes we also may fail to resolve proper type names (missing includes,
  * missing macro expanding) and that, ultimately, leads to the same fullName being generated.
  *
  * The CPG specification requires unique fullNames for all kind of linking and querying operations.
  *
  * This unique fullName generation cannot be performed during the initial AST traversal because:
  *   - The AST is built on a per-file basis where we don't have knowledge of methods defined in other files
  *   - Name uniqueness must be established across the entire codebase, not just within a single file.
  *   - Using a global cache during parsing would slow down our parallel processing.
  *   - Simply prepending the filename to the fullName does not work as we can not determine that fullName for all calls
  *     (leads to linking issues later on) or referenced type. Also, the same fullName may be generated multiple times
  *     in on file due to missing type information (as mentioned above).
  *
  * Instead , this pass runs after all methods, type decls, and namespaces have been added to the CPG, identifies
  * duplicates, and appends unique suffixes to ensure each one can be uniquely identified. Calls to static methods
  * affected by this are also updated to reflect the new method fullName, and so are type decl aliases whose type decl
  * is renamed (see `aliasTargets`) and the types of a file's nodes that name a renamed type decl (see `typeUses`).
  *
  * @param aliasTargets
  *   for type decls with an alias, the places where the type decl that the alias names may be declared, in the order to
  *   try them, as the AST creation resolved the alias (`AstCreationPass.aliasTargets`)
  * @param typeUses
  *   for each file and each struct, union, enum or typedef name its nodes are typed with, where the declaration of that
  *   name which the file sees is, as the AST creation resolved it through the file's includes
  *   (`AstCreationPass.typeUses`)
  */
class FullNameUniquenessPass private[c2cpg] (
  cpg: Cpg,
  aliasTargets: Map[FullNameUniquenessPass.TypeDeclPlace, List[FullNameUniquenessPass.AliasTarget]],
  typeUses: Map[FullNameUniquenessPass.TypeUse, FullNameUniquenessPass.TypePlace]
) extends CpgPass(cpg) {

  def this(cpg: Cpg) = this(cpg, Map.empty, Map.empty)

  import FullNameUniquenessPass.*

  private type AffectedNodeType = Method | TypeDecl | NamespaceBlock
  private val logger = LoggerFactory.getLogger(classOf[FullNameUniquenessPass])

  override def run(dstGraph: DiffGraphBuilder): Unit = {
    handleMethods(dstGraph)
    handleTypeDecls(dstGraph)
  }

  private def handleMethods(dstGraph: DiffGraphBuilder): Unit = {
    val methodFullNameMap = generateStableFullNameMapping(cpg.method.nameNot(NamespaceTraversal.globalNamespaceName))
    methodFullNameMap.foreach { case (fullName, methods) =>
      logDuplicates(methods, fullName)
      val sortedMethods      = sortMethodsPreferringDefinitions(methods)
      lazy val callsAffected =
        cpg.call.methodFullNameExact(fullName).filterNot(_.file.exists(_.name == sortedMethods.head.filename)).l
      lazy val bindingsAffected = cpg.binding.methodFullNameExact(fullName).l
      sortedMethods.tail.zipWithIndex.foreach { case (method, index) =>
        val suffix      = s"${Defines.DuplicateSuffix}$index"
        val signature   = method.signature
        val isCFunction = !fullName.endsWith(s":$signature")
        val newFullName = if (isCFunction) {
          s"$fullName$suffix"
        } else {
          val fullNameWithoutSignature = fullName.stripSuffix(s":$signature")
          s"$fullNameWithoutSignature$suffix:$signature"
        }
        dstGraph.setNodeProperty(method, PropertyNames.FullName, newFullName)
        // fixup bindings
        bindingsAffected.filter(_.refOut.contains(method)).foreach { binding =>
          dstGraph.setNodeProperty(binding, PropertyNames.Name, s"${binding.name}$suffix")
          dstGraph.setNodeProperty(binding, PropertyNames.MethodFullName, newFullName)
        }
        // fixup calls to static methods in the same compilation unit via the naive namespace-by-filename approach.
        // A C++ function defined in the call's own file is the one it calls too: one in an unnamed namespace, or
        // taking a type of one, is that file's own and has no STATIC modifier, and any other is the only definition
        // its program has. (A declaration gets a METHOD only where no definition has its full name, so methods that
        // share one are definitions.)
        if (method.isStatic.nonEmpty || !isCFunction) {
          val callCandidates = callsAffected.filter(_.file.exists(_.name == method.filename))
          // the call's name stays the method's, which keeps its name
          callCandidates.foreach { call =>
            dstGraph.setNodeProperty(call, PropertyNames.MethodFullName, newFullName)
          }
        }
      }
    }
  }

  private def generateStableFullNameMapping[T <: AffectedNodeType](nodes: Iterator[T]): Seq[(String, List[T])] = {
    nodes
      .groupBy(_.fullName)
      .filter(_._2.size > 1)
      // sort for stable output
      .sortBy(_._1)
  }

  /** Orders methods sharing a fullName so that one with a body comes first and keeps the canonical fullName.
    *
    * Both arms of an `#ifdef`/`#else` reach the CPG under the same fullName because we parse inactive code, and only
    * the active arm has a body. Ordering by location alone hands the canonical fullName to whichever arm comes first in
    * the file, which leaves calls resolved to a method with no body.
    */
  private def sortMethodsPreferringDefinitions(methods: List[Method]): List[Method] = {
    val (definitions, declarations) = sortNodesByLocation(methods).partition(_.block.astChildren.nonEmpty)
    definitions ++ declarations
  }

  private def sortNodesByLocation[T <: AffectedNodeType](nodes: List[T]): List[T] = {
    nodes.sortBy { node =>
      val fileName = node.filename
      val lineNr   = node.lineNumber.getOrElse(-1)
      val columnNr = node.columnNumber.getOrElse(-1)
      (fileName, lineNr, columnNr)
    }
  }

  private def logDuplicates[T <: AffectedNodeType](nodes: List[T], fullName: String): Unit = {
    if (logger.isDebugEnabled) {
      val fromFiles = nodes.map(_.filename).mkString("[", ", ", "]")
      val nodeLabel = nodes.headOption.map(_.label).getOrElse("")
      logger.debug(s"Found ${nodes.size} duplicate $nodeLabel fullNames for '$fullName' in: $fromFiles")
    }
  }

  /** Renames duplicate type decl fullNames, and keeps each alias on the type decl that it names.
    *
    * With `typedef struct _reg {...} reg;` in two files, the second file's struct and typedef become `_reg<duplicate>0`
    * and `reg<duplicate>0`, while their aliases would still name `_reg` and `reg`, which are the first file's type
    * decls. An alias is therefore resolved to the type decl of its name (without the pointer, array or function parts
    * that follow it) at the first of the places where the AST creation found the aliased type declared (`aliasTargets`)
    * that holds one: the struct or typedef of the same declaration, the typedef or alias that the alias names, or the
    * definition that the alias's file sees, in that file or in a file it includes, or else the declaration of the type
    * that the file sees (`struct S;`). If that type decl is renamed, the alias follows its new fullName, keeping those
    * parts (`S<duplicate>0[2]` for `S[2]`). Each new fullName an alias names gets a TYPE node, so that the alias can be
    * linked.
    */
  private def handleTypeDecls(dstGraph: DiffGraphBuilder): Unit = {
    val typeDecls      = cpg.typeDecl.nameNot(NamespaceTraversal.globalNamespaceName).l
    val renamed        = handleDuplicateFullNames(typeDecls.iterator, PropertyNames.FullName, dstGraph)
    val byPlace        = typeDecls.groupBy(typeDecl => (typeDecl.filename, typeDecl.lineNumber, typeDecl.fullName))
    val renamedAliases = typeDecls.flatMap { typeDecl =>
      val place = TypeDeclPlace(typeDecl.filename, typeDecl.lineNumber, typeDecl.columnNumber, typeDecl.fullName)
      for {
        alias <- typeDecl.aliasTypeFullName
        name = baseTypeName(alias)
        targets <- aliasTargets.get(place)
        aliased <- targets.iterator.flatMap(typeDeclAt(byPlace, _, name, typeDecl)).nextOption()
        newName <- renamed.get(aliased)
      } yield (typeDecl, newName + alias.drop(name.length), aliased.name + alias.drop(name.length))
    }
    renamedAliases.foreach { case (typeDecl, newAlias, _) =>
      dstGraph.setNodeProperty(typeDecl, PropertyNames.AliasTypeFullName, newAlias)
    }
    val retypedUses   = renamedTypeUses(renamed, byPlace, dstGraph)
    val existingTypes = cpg.typ.l.map(typ => typ.fullName -> typ.name).toMap
    val newTypes      = renamedAliases.map { case (_, newAlias, name) => (newAlias, name) } ++
      retypedUses.map { case (_, typeFullName, newTypeFullName) =>
        (newTypeFullName, existingTypes.getOrElse(typeFullName, newTypeFullName))
      }
    newTypes
      .distinctBy { case (fullName, _) => fullName }
      .filterNot { case (fullName, _) => existingTypes.contains(fullName) }
      .sortBy { case (fullName, _) => fullName }
      .foreach { case (fullName, name) =>
        dstGraph.addNode(NewType().name(name).fullName(fullName).typeDeclFullName(fullName))
      }
  }

  /** Types each node whose type names a renamed type decl with that type decl's new fullName, where the declaration of
    * the name that the node's file sees (`typeUses`) is the renamed one.
    *
    * With `typedef int Value;` in a.c and `typedef int *Value;` in b.c, b.c's typedef becomes `Value<duplicate>0`,
    * while b.c's parameters, locals, members and expressions of that type would still be typed `Value`, which is a.c's
    * typedef. Each such node, and each type derived from the name such as `Value*`, is retyped with the new fullName. A
    * node whose file sees no declaration of the name, or one the AST creation could not place, keeps its type.
    *
    * @return
    *   each retyped node with its old and its new type
    */
  private def renamedTypeUses(
    renamed: Map[TypeDecl, String],
    byPlace: Map[(String, Option[Int], String), List[TypeDecl]],
    dstGraph: DiffGraphBuilder
  ): List[(StoredNode, String, String)] = {
    val renamedNames = renamed.keys.map(_.fullName).toSet
    if (renamedNames.isEmpty || typeUses.isEmpty) return Nil
    val retyped = cpg.all.flatMap { node =>
      for {
        typeFullName <- node.propertyOption(Properties.TypeFullName)
        name = baseTypeName(typeFullName)
        if renamedNames.contains(name)
        file     <- node.file.name.headOption
        place    <- typeUses.get(TypeUse(file, name))
        typeDecl <- declarationAt(byPlace.getOrElse((place.filename, Option(place.line), name), Nil), place)
        newName  <- renamed.get(typeDecl)
      } yield (node, typeFullName, newName + typeFullName.drop(name.length))
    }.l
    retyped.foreach { case (node, _, newTypeFullName) =>
      dstGraph.setNodeProperty(node, PropertyNames.TypeFullName, newTypeFullName)
    }
    retyped
  }

  /** Of the type decls of one name at one place, the one a use of the name means. A struct and its typedef of the same
    * name share their line (`typedef struct S {...} S;`); the typedef is the one whose alias is its own fullName.
    */
  private def declarationAt(typeDecls: List[TypeDecl], place: TypePlace): Option[TypeDecl] = typeDecls match {
    case List(typeDecl) => Option(typeDecl)
    case _              =>
      onlyOne(typeDecls.filter(typeDecl => typeDecl.aliasTypeFullName.contains(typeDecl.fullName) != place.isComposite))
  }

  /** The type decl named `name` at an alias target other than `typeDecl` itself. Several type decls of one name can
    * share a line, as `struct n` and its definition in `typedef struct n n; struct n {...};`; the column tells them
    * apart.
    */
  private def typeDeclAt(
    byPlace: Map[(String, Option[Int], String), List[TypeDecl]],
    target: AliasTarget,
    name: String,
    typeDecl: TypeDecl
  ): Option[TypeDecl] = {
    val atLine = byPlace.getOrElse((target.filename, Option(target.line), name), Nil).filterNot(_ == typeDecl)
    onlyOne(atLine).orElse(onlyOne(atLine.filter(_.columnNumber == target.column)))
  }

  private def onlyOne(typeDecls: List[TypeDecl]): Option[TypeDecl] = typeDecls match {
    case List(typeDecl) => Option(typeDecl)
    case _              => None
  }

  /** Renames duplicate fullNames and returns the new fullName of each renamed node. */
  private def handleDuplicateFullNames[T <: AffectedNodeType](
    nodes: Iterator[T],
    fullNameProperty: String,
    dstGraph: DiffGraphBuilder
  ): Map[T, String] = {
    val fullNameMap = generateStableFullNameMapping(nodes)
    fullNameMap.flatMap { case (fullName, nodesList) =>
      logDuplicates(nodesList, fullName)
      val sortedNodes = sortNodesByLocation(nodesList)
      sortedNodes.tail.zipWithIndex.map { case (node, index) =>
        val suffix      = s"${Defines.DuplicateSuffix}$index"
        val newFullName = s"${node.fullName}$suffix"
        dstGraph.setNodeProperty(node, fullNameProperty, newFullName)
        node -> newFullName
      }
    }.toMap
  }

}

object FullNameUniquenessPass {

  /** A type decl with an alias, by the file, line, column and fullName it is created with. */
  private[c2cpg] final case class TypeDeclPlace(
    filename: String,
    line: Option[Int],
    column: Option[Int],
    fullName: String
  )

  /** The file, line and column of a declaration that a type decl's alias may name, as CDT resolves the aliased type. */
  private[c2cpg] final case class AliasTarget(filename: String, line: Int, column: Option[Int])

  /** The name a type is spelled from, without the pointer, reference, array or function parts that follow it: `Value`
    * for `Value*` or `Value[4]`.
    */
  private[c2cpg] def baseTypeName(typeFullName: String): String =
    typeFullName.takeWhile(char => !"*&[(".contains(char)).trim

  /** A struct, union, enum or typedef name that the nodes of a file are typed with. */
  private[c2cpg] final case class TypeUse(filename: String, typeName: String)

  /** The file and line of the declaration of a type name that a file sees, and whether it is a struct, union or enum
    * (`isComposite`) rather than a typedef.
    */
  private[c2cpg] final case class TypePlace(filename: String, line: Int, isComposite: Boolean)


}
