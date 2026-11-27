package io.joern.c2cpg.passes

import io.joern.c2cpg.astcreation.Defines
import io.shiftleft.codepropertygraph.generated.nodes.{
  Identifier,
  Local,
  Member,
  Method,
  MethodParameterIn,
  MethodReturn,
  NamespaceBlock,
  NewType,
  StoredNode,
  TypeDecl,
  TypeRef
}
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
  * @param typeUsesAt
  *   for a name that is both a struct, union or enum tag and an unrelated typedef, which of the two each declaration of
  *   a file that is typed with the name means (`AstCreationPass.typeUsesAt`)
  */
class FullNameUniquenessPass private[c2cpg] (
  cpg: Cpg,
  aliasTargets: Map[FullNameUniquenessPass.TypeDeclPlace, List[FullNameUniquenessPass.AliasTarget]],
  typeUses: Map[FullNameUniquenessPass.TypeUse, FullNameUniquenessPass.TypePlace],
  typeUsesAt: Map[FullNameUniquenessPass.TypeUseAt, FullNameUniquenessPass.TypePlace]
) extends CpgPass(cpg) {

  def this(cpg: Cpg) = this(cpg, Map.empty, Map.empty, Map.empty)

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
    * parts (`S<duplicate>0[2]` for `S[2]`); so does the alias of a C struct, union or enum declared in a function body,
    * which is named after the function (`f.Local`). Each new fullName an alias names gets a TYPE node, so that the
    * alias can be linked.
    */
  private def handleTypeDecls(dstGraph: DiffGraphBuilder): Unit = {
    val typeDecls           = cpg.typeDecl.nameNot(NamespaceTraversal.globalNamespaceName).l
    val renamed             = handleDuplicateFullNames(typeDecls.iterator, PropertyNames.FullName, dstGraph)
    val byPlace             = typeDecls.groupBy(typeDecl => (typeDecl.filename, typeDecl.lineNumber, typeDecl.fullName))
    lazy val byPlaceAndName =
      typeDecls.groupBy(typeDecl => (typeDecl.filename, typeDecl.lineNumber, typeDecl.name))
    val renamedAliases = typeDecls.flatMap { typeDecl =>
      val place = TypeDeclPlace(typeDecl.filename, typeDecl.lineNumber, typeDecl.columnNumber, typeDecl.fullName)
      for {
        alias <- typeDecl.aliasTypeFullName
        name = baseTypeName(alias)
        targets            <- aliasTargets.get(place)
        (aliased, newName) <- targets.iterator
          .flatMap(typeDeclAt(byPlace, _, name, typeDecl))
          .nextOption()
          .map(aliased => (aliased, renamed.get(aliased)))
          // A C struct, union or enum declared in a function body is named after the function (`f.Local`), while CDT
          // spells the type the alias names `Local`: the alias is found at its target by that name.
          .orElse(
            targets.iterator
              .flatMap(typeDeclAt(byPlaceAndName, _, name, typeDecl))
              .nextOption()
              .map(aliased => (aliased, renamed.get(aliased).orElse(Option(aliased.fullName).filter(_ != name))))
          )
          .flatMap { case (aliased, newName) => newName.map((aliased, _)) }
      } yield (typeDecl, newName + alias.drop(name.length), aliased.name + alias.drop(name.length))
    }
    renamedAliases.foreach { case (typeDecl, newAlias, _) =>
      dstGraph.setNodeProperty(typeDecl, PropertyNames.AliasTypeFullName, newAlias)
    }
    val retypedUses   = renamedTypeUses(renamed, typeDecls, byPlace, dstGraph)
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
    * A name that is both a tag and an unrelated typedef, or that a function body declares a type of, has no one place
    * per file. Its parameters, locals, members and function returns are placed by their own declaration (`typeUsesAt`),
    * and an identifier by the local or parameter it refers to; its other uses keep their type, or, for a name declared
    * in a function body, take the declaration outside the body that the file sees. A use placed so is typed with the
    * fullName of its declaration also where that is not the name the use is spelled with: a C struct declared in a
    * function body is named after the function (`f.Local`), while CDT spells its type `Local`. The type ref of an
    * unnamed enum, the base of an access to one of its enumerators, is typed with the unnamed enum of its file.
    *
    * @return
    *   each retyped node with its old and its new type
    */
  private def renamedTypeUses(
    renamed: Map[TypeDecl, String],
    typeDecls: List[TypeDecl],
    byPlace: Map[(String, Option[Int], String), List[TypeDecl]],
    dstGraph: DiffGraphBuilder
  ): List[(StoredNode, String, String)] = {
    val renamedNames = renamed.keys.map(_.fullName).toSet
    val noUses       = typeUses.isEmpty && typeUsesAt.isEmpty && !renamedNames.exists(isUnnamedEnumName)
    if ((renamedNames.isEmpty && typeUsesAt.isEmpty) || noUses) return Nil
    val placedPerDeclaration      = typeUsesAt.keys.map(use => (use.filename, use.typeName)).toSet
    val namesPlacedPerDeclaration = placedPerDeclaration.map { case (_, name) => name }
    lazy val byPlaceAndName       =
      typeDecls.groupBy(typeDecl => (typeDecl.filename, typeDecl.lineNumber, typeDecl.name))
    def placedByFile(node: StoredNode, file: String, name: String) = for {
      place    <- typeUses.get(TypeUse(file, name))
      typeDecl <- declarationAt(byPlace.getOrElse((place.filename, Option(place.line), name), Nil), place)
      newName  <- renamed.get(typeDecl)
    } yield newName
    lazy val byFileAndFullName = typeDecls.groupBy(typeDecl => (typeDecl.filename, typeDecl.fullName))
    def newNameOf(node: StoredNode, file: String, name: String) =
      if (isUnnamedEnum(node, name)) {
        onlyOne(byFileAndFullName.getOrElse((file, name), Nil)).flatMap(renamed.get)
      } else if (placedPerDeclaration.contains((file, name))) {
        placeByDeclaration(node, file, name)
          .map { place =>
            declarationAt(byPlaceAndName.getOrElse((place.filename, Option(place.line), name), Nil), place)
              .map(typeDecl => renamed.getOrElse(typeDecl, typeDecl.fullName))
          }
          .getOrElse(placedByFile(node, file, name))
      } else {
        placedByFile(node, file, name)
      }
    val retyped = cpg.all.flatMap { node =>
      for {
        typeFullName <- node.propertyOption(Properties.TypeFullName)
        name = baseTypeName(typeFullName)
        if renamedNames.contains(name) || namesPlacedPerDeclaration.contains(name)
        file    <- fileOf(node)
        newName <- newNameOf(node, file, name)
        if newName != name
      } yield (node, typeFullName, newName + typeFullName.drop(name.length))
    }.l
    retyped.foreach { case (node, _, newTypeFullName) =>
      dstGraph.setNodeProperty(node, PropertyNames.TypeFullName, newTypeFullName)
    }
    retyped
  }

  /** Whether `node` is the type ref of an unnamed enum (`<enum>0`), which c2cpg makes the base of an access to one of
    * its enumerators. Such an enum is declared in the file of the access, where nothing else names it, and a file's
    * unnamed enum is renamed like any other type decl when another file has one of the same name.
    */
  private def isUnnamedEnum(node: StoredNode, name: String): Boolean =
    node.isInstanceOf[TypeRef] && isUnnamedEnumName(name)

  private def isUnnamedEnumName(name: String): Boolean = name.drop(name.lastIndexOf('.') + 1).startsWith("<enum>")

  /** The file of a node. The parameters and return of a method that FunctionDeclNodePass creates for a function that is
    * only declared have no AST path to a file; their method's filename is the file that declares it.
    */
  private def fileOf(node: StoredNode): Option[String] = node.file.name.headOption.orElse(node match {
    case _: (MethodParameterIn | MethodReturn) => node._astIn.collectFirst { case method: Method => method.filename }
    case _                                     => None
  })

  private def placeByDeclaration(node: StoredNode, file: String, name: String): Option[TypePlace] = {
    def at(line: Option[Int], column: Option[Int], variableName: String) =
      typeUsesAt.get(TypeUseAt(file, line, column, variableName, name))
    node match {
      case parameter: MethodParameterIn => at(parameter.lineNumber, parameter.columnNumber, parameter.name)
      case local: Local                 => at(local.lineNumber, local.columnNumber, local.name)
      case member: Member               => at(member.lineNumber, member.columnNumber, member.name)
      case methodReturn: MethodReturn   => at(methodReturn.lineNumber, methodReturn.columnNumber, "")
      case identifier: Identifier       =>
        identifier._refOut
          .collectFirst { case declaration: (MethodParameterIn | Local) => declaration }
          .flatMap(placeByDeclaration(_, file, name))
      case _ => None
    }
  }

  /** Of the type decls of one name at one place, the one a use of the name means: the one at the place's column if it
    * has one, as for a nested class and an unnamed struct named alike on one line. A struct and its typedef of the same
    * name share their line (`typedef struct S {...} S;`); the typedef is the one whose alias is its own fullName.
    */
  private def declarationAt(typeDecls: List[TypeDecl], place: TypePlace): Option[TypeDecl] = typeDecls match {
    case List(typeDecl) => Option(typeDecl)
    case _              =>
      place.column.flatMap(column => onlyOne(typeDecls.filter(_.columnNumber.contains(column)))).orElse {
        onlyOne(
          typeDecls.filter(typeDecl => typeDecl.aliasTypeFullName.contains(typeDecl.fullName) != place.isComposite)
        )
      }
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

  /** A struct, union, enum or typedef name that the nodes of a file are typed with. */
  private[c2cpg] final case class TypeUse(filename: String, typeName: String)

  /** A declaration typed with a name that is both a struct, union or enum tag and an unrelated typedef, by the file,
    * line and column its node is created at and the name of the variable, parameter or member it declares (empty for a
    * function's return).
    */
  private[c2cpg] final case class TypeUseAt(
    filename: String,
    line: Option[Int],
    column: Option[Int],
    variableName: String,
    typeName: String
  )

  /** The file and line of the declaration of a type name that a file sees, and whether it is a struct, union or enum
    * (`isComposite`) rather than a typedef. The column, where known, tells declarations on one line apart.
    */
  private[c2cpg] final case class TypePlace(
    filename: String,
    line: Int,
    isComposite: Boolean,
    column: Option[Int] = None
  )

  /** The name a type is spelled from, without the pointer, reference, array or function parts that follow it: `Value`
    * for `Value*` or `Value[4]`.
    */
  private[c2cpg] def baseTypeName(typeFullName: String): String =
    typeFullName.takeWhile(char => !"*&[(".contains(char)).trim

}
