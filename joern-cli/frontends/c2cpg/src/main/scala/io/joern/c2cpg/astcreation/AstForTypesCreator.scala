package io.joern.c2cpg.astcreation

import io.joern.c2cpg.passes.FullNameUniquenessPass
import io.joern.x2cpg.{Ast, Defines as X2CpgDefines}
import io.joern.x2cpg.datastructures.Stack.*
import io.joern.x2cpg.datastructures.VariableScopeManager
import io.shiftleft.codepropertygraph.generated.nodes.*
import io.shiftleft.codepropertygraph.generated.{DispatchTypes, EdgeTypes, ModifierTypes, Operators}
import org.apache.commons.lang3.StringUtils
import org.eclipse.cdt.core.dom.ast.*
import org.eclipse.cdt.core.dom.ast.cpp.*
import org.eclipse.cdt.internal.core.dom.parser.c.ICInternalBinding
import org.eclipse.cdt.internal.core.dom.parser.cpp.{
  CPPASTAliasDeclaration,
  CPPASTQualifiedName,
  CPPASTSimpleDeclaration,
  CPPClosureType,
  ICPPInternalBinding
}
import org.eclipse.cdt.internal.core.model.ASTStringUtil

import scala.annotation.tailrec
import scala.collection.mutable
import scala.util.Try

trait AstForTypesCreator { this: AstCreator =>

  import FullNameProvider.*

  /** An enumerator's CPG member node together with the name and full name of the enclosing enum type declaration. */
  protected final case class EnumMemberInfo(member: NewMember, typeName: String, typeFullName: String)

  /** Maps CDT enumerator bindings to their CPG counterpart. References to an enumerator are lowered as field accesses
    * on the enum type; the binding identity (rather than the name) decides which member is referenced, which also
    * resolves shadowing between enums.
    */
  protected val enumMembers: mutable.Map[IBinding, EnumMemberInfo] = mutable.HashMap.empty

  protected def astForDecltypeSpecifier(decl: ICPPASTDecltypeSpecifier): Ast = {
    val op       = Defines.OperatorTypeOf
    val cpgUnary =
      callNode(decl, code(decl), op, op, DispatchTypes.STATIC_DISPATCH, None, Some(Defines.Any))
    val operand = nullSafeAst(decl.getDecltypeExpression)
    callAst(cpgUnary, List(operand))
  }

  protected def astForNamespaceAlias(namespaceAlias: ICPPASTNamespaceAlias): Ast = {
    // Namespace alias does not create any new AST nodes, so we return an empty AST here.
    // Ideally, we would create a namespace block node with an alias property, but that's not in the CPG schema.
    // Anyway, namespace aliases do not affect the AST structure. When used, CDT resolves them to the original namespace.
    Ast()
  }

  private def typeForIASTDeclarator(
    declaration: IASTSimpleDeclaration,
    declarator: IASTDeclarator,
    index: Int
  ): String = {
    declarator match {
      case arrayDecl: IASTArrayDeclarator => registerType(typeFor(arrayDecl))
      case _                              =>
        safeGetBinding(declarator.getName) match {
          case Some(variable: ICPPVariable) if safeCdtCall(variable.getType).exists(_.isInstanceOf[CPPClosureType]) =>
            registerType(Defines.Function)
          case _ =>
            registerType(typeForDeclSpecifier(declaration.getDeclSpecifier, index = index))
        }
    }
  }

  /** [class.static.data]/1: a data member declared `static` is not part of a subobject of its class, so one instance is
    * shared by every object of that class instead of one existing per object. The storage class is read from the
    * declaration specifier, which every declarator of the same declaration shares.
    */
  private def staticModifierForMember(declaration: IASTSimpleDeclaration, declarator: IASTDeclarator): List[Ast] = {
    Option
      .when(hasStorageClass(declaration.getDeclSpecifier, IASTDeclSpecifier.sc_static, false))(
        Ast(modifierNode(declarator, ModifierTypes.STATIC))
      )
      .toList
  }

  protected def astForDeclarator(declaration: IASTSimpleDeclaration, declarator: IASTDeclarator, index: Int): Ast = {
    val name = shortName(declarator)
    declaration match {
      case d if isTypeDef(d) && shortName(d.getDeclSpecifier).nonEmpty =>
        val filename    = fileName(declaration)
        val typeDefName = if (name.isEmpty) { safeGetBinding(declarator.getName).map(_.getName).getOrElse("") }
        else { name }
        val tpe                = registerType(typeFor(declarator))
        val (name_, fullName_) = scopeLocalUniqueName(cleanType(typeDefName), fullName(declarator), "")
        val typeDecl = typeDeclNode(declarator, name_, registerType(fullName_), filename, code(d), alias = Option(tpe))
        registerAliasTarget(typeDecl, aliasTargetsOf(d.getDeclSpecifier))
        Ast(typeDecl)
      case decl if parentIsClassDef(decl) =>
        val tpe       = typeForIASTDeclarator(declaration, declarator, index)
        val accessAst = accessModifierTypeFor(declarator.getName).map(modifierNode(declarator, _)).map(Ast(_)).toList
        val staticAst = staticModifierForMember(declaration, declarator)
        Ast(memberNode(declarator, name, code(declarator), tpe)).withChildren(accessAst ++ staticAst)
      case decl if isAssignmentFromBrokenMacro(decl, declarator) && scope.lookupVariable(name).nonEmpty =>
        Ast()
      case _ if declarator.getName.isInstanceOf[ICPPASTQualifiedName] =>
        // Out-of-class static member definition (e.g. `int Foo::bar[N]`).
        // The member already exists in the class; creating a local here
        // would pollute the enclosing scope and cause cross-method REF edges.
        Ast()
      case _ =>
        val tpe  = typeForIASTDeclarator(declaration, declarator, index)
        val code = codeForDeclarator(declaration, declarator)
        val node = localNode(declarator, name, code, tpe)
        scope.addVariable(name, node, tpe, VariableScopeManager.ScopeType.BlockScope)
        storageClassOfLocal(declaration).foreach { storageClass =>
          val tag = NewTag().name(X2CpgDefines.StorageClassTag).value(storageClass)
          diffGraph.addNode(tag)
          diffGraph.addEdge(node, tag, EdgeTypes.TAGGED_BY)
        }
        Ast(node)
    }
  }

  /** The storage class of a variable that is declared inside a function and whose storage outlives a call of the
    * function: `static`, `extern` or `thread_local`, as CDT reports it after macro expansion. A local variable, whose
    * storage is automatic, has none, and neither does a variable declared outside any function.
    */
  private def storageClassOfLocal(declaration: IASTSimpleDeclaration): Option[String] = {
    val declSpecifier = declaration.getDeclSpecifier
    if (!isInsideFunction(declaration)) { None }
    else {
      declSpecifier.getStorageClass match {
        case IASTDeclSpecifier.sc_static => Some("static")
        case IASTDeclSpecifier.sc_extern => Some("extern")
        case _                           =>
          declSpecifier match {
            case cppDeclSpecifier: ICPPASTDeclSpecifier if cppDeclSpecifier.isThreadLocal => Some("thread_local")
            case _                                                                        => None
          }
      }
    }
  }

  private def isInsideFunction(node: IASTNode): Boolean = {
    Iterator.iterate(node.getParent)(_.getParent).takeWhile(_ != null).exists(_.isInstanceOf[IASTFunctionDefinition])
  }

  private def astForIASTInitializer(
    init: IASTNode,
    declarator: IASTDeclarator,
    leftAst: Ast,
    args: List[Ast],
    name: String,
    tpe: String,
    signature: String,
    fullNameWithSig: String,
    constructorCallName: String,
    initCode: String
  ): Ast = {
    val constructorCallCode = s"$tpe.$constructorCallName($initCode)"
    val rightAst = constructorInvocationBlockAst(init, tpe, fullNameWithSig, signature, constructorCallCode, args)

    val assignmentCallNode =
      callNode(
        declarator,
        s"$name = $constructorCallCode",
        Operators.assignment,
        Operators.assignment,
        DispatchTypes.STATIC_DISPATCH,
        None,
        Some(registerType(Defines.Void))
      )
    callAst(assignmentCallNode, List(leftAst, rightAst))
  }

  private def astForFundamentalKeyWordInit(
    init: ICPPASTConstructorInitializer,
    declarator: IASTDeclarator,
    leftAst: Ast,
    name: String,
    tpe: String
  ): Ast = {
    val assignmentCallNode =
      callNode(
        declarator,
        s"$name = $tpe${code(init)}",
        Operators.assignment,
        Operators.assignment,
        DispatchTypes.STATIC_DISPATCH,
        None,
        Some(registerType(Defines.Void))
      )
    val args = List(leftAst, astForNode(init))
    callAst(assignmentCallNode, args)
  }

  /** The target of the assignment synthesised for a declarator with an initializer.
    *
    * For an out-of-class definition of a static data member (`int Foo::bar = 1;`) the declarator name is a qualified
    * name. It does not declare a new variable, so it must not be lowered through `astForIdentifier` (which `astForNode`
    * would pick for any `IASTName`): that flattens `Foo::bar` to an unqualified `bar` and registers it as a variable
    * reference in the enclosing namespace scope. We lower it as a field access instead, exactly as a *use* of
    * `Foo::bar` is lowered.
    */
  private def astForDeclaratorName(declarator: IASTDeclarator): Ast = declarator.getName match {
    case qualifiedName: CPPASTQualifiedName => astForQualifiedName(qualifiedName)
    case name                               => astForNode(name)
  }

  protected def astForInitializer(declarator: IASTDeclarator, init: IASTInitializer): Ast = {
    val name = ASTStringUtil.getSimpleName(declarator.getName)
    val tpe  = registerType(
      scope.lookupVariable(name).map(variable => typeNameWithoutDeclarator(variable._2)).getOrElse(typeFor(declarator))
    )
    val constructorCallName = tpe.split("\\.").lastOption.getOrElse(tpe)
    val initCode            = code(init).stripPrefix("{").stripSuffix("}").stripPrefix("(").stripSuffix(")")
    val constructor         = calledConstructorName(declarator)
    val signature           = constructor.map(_._2).getOrElse(s"${Defines.Void}(${initializerSignature(init)})")
    val fullNameWithSig     = constructor.map(_._1).getOrElse(s"$tpe.$constructorCallName:$signature")
    val leftAst             = astForDeclaratorName(declarator)

    init match {
      case i: IASTEqualsInitializer =>
        astForIASTEqualsInitializer(declarator, leftAst, astForNode(i.getInitializerClause))
      case i: ICPPASTConstructorInitializer if isFundamentalTypeKeywords(tpe) =>
        astForFundamentalKeyWordInit(i, declarator, leftAst, name, tpe)
      case i: ICPPASTConstructorInitializer =>
        astForIASTInitializer(
          i,
          declarator,
          leftAst,
          astsForConstructorInitializer(init),
          name,
          tpe,
          signature,
          fullNameWithSig,
          constructorCallName,
          initCode
        )
      case i: IASTInitializerList if isFundamentalTypeKeywords(tpe) =>
        astForIASTEqualsInitializer(declarator, leftAst, astForNode(i))
      case i: IASTInitializerList =>
        astForIASTInitializer(
          i,
          declarator,
          leftAst,
          astsForInitializerClauses(i.getClauses),
          name,
          tpe,
          signature,
          fullNameWithSig,
          constructorCallName,
          initCode
        )
      case _ => astForNode(init)
    }
  }

  protected def astForConstructorCall(declarator: ICPPASTDeclarator): Ast = {
    val leftAst = astForNode(declarator.getName)

    val name = ASTStringUtil.getSimpleName(declarator.getName)
    val tpe  = registerType(
      scope.lookupVariable(name).map(variable => typeNameWithoutDeclarator(variable._2)).getOrElse(Defines.Any)
    )
    val constructorCallName = tpe.split("\\.").lastOption.getOrElse(tpe)
    val constructor         = calledConstructorName(declarator)
    val signature           = constructor.map(_._2).getOrElse(s"${Defines.Void}()")
    val fullNameWithSig     = constructor.map(_._1).getOrElse(s"$tpe.$constructorCallName:$signature")
    val constructorCallCode = s"$tpe.$constructorCallName()"
    val rightAst            =
      constructorInvocationBlockAst(declarator, tpe, fullNameWithSig, signature, constructorCallCode, List.empty)

    val assignmentCallNode = callNode(
      declarator,
      s"${code(declarator)} = $constructorCallCode",
      Operators.assignment,
      Operators.assignment,
      DispatchTypes.STATIC_DISPATCH,
      None,
      Some(registerType(Defines.Void))
    )
    callAst(assignmentCallNode, List(leftAst, rightAst))
  }

  private def astForIASTEqualsInitializer(declarator: IASTDeclarator, leftAst: Ast, rightAst: Ast) = {
    // Strip leading pointer/reference markers (* or &) from the declarator code since they are part of
    // the type specifier (stored in IASTSimpleDeclaration.getDeclSpecifier), not the variable name.
    // E.g. for `const char* c = read()`, CDT gives declarator code `* c = read()` but the assignment
    // expression should be `c = read()`.
    val assignmentCode     = code(declarator).replaceFirst("^[*&]+\\s*", "")
    val assignmentCallNode = callNode(
      declarator,
      assignmentCode,
      Operators.assignment,
      Operators.assignment,
      DispatchTypes.STATIC_DISPATCH,
      None,
      Some(registerType(Defines.Void))
    )
    callAst(assignmentCallNode, List(leftAst, rightAst))
  }

  private def initializerSignature(init: IASTInitializer): String = {
    val argTypes = init match {
      case c: ICPPASTConstructorInitializer =>
        c.getArguments.collect { case e: IASTExpression => e }.map(expr => cleanType(safeGetExpressionType(expr)))
      case list: IASTInitializerList =>
        list.getClauses.collect { case e: IASTExpression => e }.map(expr => cleanType(safeGetExpressionType(expr)))
      case _ => Array.empty[String]
    }
    StringUtils.normalizeSpace(argTypes.mkString(","))
  }

  protected def astForAliasDeclaration(aliasDeclaration: ICPPASTAliasDeclaration): Ast = {
    val (name, fullName_) = scopeLocalUniqueName(aliasDeclaration.getAlias.toString, fullName(aliasDeclaration), "")
    val mappedName        = registerType(typeFor(aliasDeclaration.getMappingTypeId))
    val typeDeclNode_     =
      typeDeclNode(
        aliasDeclaration,
        name,
        registerType(fullName_),
        fileName(aliasDeclaration),
        code(aliasDeclaration),
        alias = Option(mappedName)
      )
    registerAliasTarget(typeDeclNode_, aliasTargetsOf(aliasDeclaration.getMappingTypeId.getDeclSpecifier))
    Ast(typeDeclNode_)
  }

  /** Records where the type decl that the alias of `typeDecl` may name is declared, in the order to try, so that the
    * alias can follow that type decl when FullNameUniquenessPass makes its fullName unique.
    */
  private def registerAliasTarget(typeDecl: NewTypeDecl, aliased: List[IASTNode]): Unit = {
    val targets = aliased.flatMap { target =>
      line(target).map(FullNameUniquenessPass.AliasTarget(fileName(target), _, column(target)))
    }
    if (targets.nonEmpty) {
      accumulator.registerAliasTarget(
        FullNameUniquenessPass
          .TypeDeclPlace(typeDecl.filename, typeDecl.lineNumber, typeDecl.columnNumber, typeDecl.fullName),
        targets
      )
    }
  }

  /** A type name whose uses in a file do not all mean one declaration, so that each use is placed by the type of the
    * declaration it comes from: a struct, union or enum tag that is also the name of a typedef of another type, as
    * `struct value` and `typedef long value;` in C, where tags and typedef names do not clash; or a name that a
    * function body of the file declares a type of, which hides the declaration of the name outside it.
    *
    * @param places
    *   each struct, union, enum or typedef the name can mean, with the place of its declaration
    */
  private final case class NamePlacedPerDeclaration(
    name: String,
    places: List[(IBinding, FullNameUniquenessPass.TypePlace)]
  ) {

    /** The place of the declaration that a use of the type `tpe` means, if `tpe` is one of the name's types. */
    def placeFor(tpe: IType): Option[FullNameUniquenessPass.TypePlace] =
      places.collectFirst { case (binding, place) if binding == tpe => place }
  }

  /** Records, for each struct, union, enum or typedef name this file's nodes are typed with, where the declaration of
    * that name which the file sees is: CDT looks the name up in the translation unit, so through the files it includes,
    * and a qualified C++ name through its namespaces and classes. FullNameUniquenessPass types the file's nodes with
    * that declaration's new fullName when it renames it. A template or a name not declared in reach is not recorded. A
    * name that is both a tag and an unrelated typedef, or that a function body declares a type of, is recorded per
    * declaration that uses it (`TypeUseAt`), since its type name does not tell which a node means.
    */
  protected def registerTypeUses(): Unit = {
    val file            = fileName(cdtAst)
    val declaredInBlock = typesDeclaredInFunctionBodies(file)
    val perDeclaration  = typeNamesUsed.iterator
      .map(FullNameUniquenessPass.baseTypeName)
      .filter(name => name.nonEmpty && !name.exists("<>: ".contains(_)) && !isUnnamedMemberTypeName(name))
      .distinct
      .flatMap { name =>
        val bindings  = bindingsOfTypeNamed(name)
        val tags      = bindings.collect { case tpe: (ICompositeType | IEnumeration) => tpe }
        val typedefs  = bindings.collect { case typedef: ITypedef => typedef }
        val unrelated = typedefs.filterNot(typedef => tags.exists(tag => aliasesType(typedef, tag)))
        val inBlocks  = declaredInBlock.getOrElse(name, Nil).flatMap(binding => placeOfType(binding).map((binding, _)))
        val outside   = if (tags.isEmpty || unrelated.isEmpty) {
          val place = placeOfTypeNamed(tags, typedefs)
          place.foreach(place => accumulator.registerTypeUse(FullNameUniquenessPass.TypeUse(file, name), place))
          place.toList.flatMap(place => (tags ++ typedefs).map((_, place)))
        } else {
          (placeOfTag(tags, Nil), placeOfTypedef(unrelated)) match {
            case (Some(tagPlace), Some(typedefPlace)) => tags.map((_, tagPlace)) ++ unrelated.map((_, typedefPlace))
            case _                                    => Nil
          }
        }
        val placedPerDeclaration = inBlocks.nonEmpty || (tags.nonEmpty && unrelated.nonEmpty && outside.nonEmpty)
        Option.when(placedPerDeclaration)(NamePlacedPerDeclaration(name, outside ++ inBlocks))
      }
      .toList
    if (perDeclaration.nonEmpty) registerTypeUsesByDeclaration(file, perDeclaration)
  }

  /** The structs, unions, enums and typedefs that the function bodies of this file declare, by name. A use of the name
    * in such a body means that declaration, which hides any outside it, so the name is placed per declaration; C++
    * local classes and C block-scope typedefs and tags are told apart by FullNameUniquenessPass as `S<duplicate>N`.
    */
  private def typesDeclaredInFunctionBodies(file: String): Map[String, List[IBinding]] = {
    val declared                  = mutable.LinkedHashMap.empty[String, List[IBinding]]
    def add(name: IASTName): Unit = if (isInFunctionBody(name)) {
      safeGetBinding(name).collect { case binding: (ICompositeType | IEnumeration | ITypedef) => binding }.foreach {
        binding =>
          val key = replaceQualifiedNameSeparator(binding.getName)
          if (!declared.getOrElse(key, Nil).contains(binding)) declared(key) = declared.getOrElse(key, Nil) :+ binding
      }
    }
    val visitor = new ASTVisitor() {
      shouldVisitDeclSpecifiers = true
      shouldVisitDeclarators = true
      override def visit(specifier: IASTDeclSpecifier): Int = {
        specifier match {
          case composite: IASTCompositeTypeSpecifier if shortName(composite).nonEmpty     => add(composite.getName)
          case enumeration: IASTEnumerationSpecifier if shortName(enumeration).nonEmpty   => add(enumeration.getName)
          case elaborated: IASTElaboratedTypeSpecifier if declaresOnlyTheType(elaborated) => add(elaborated.getName)
          case _                                                                          =>
        }
        ASTVisitor.PROCESS_CONTINUE
      }
      override def visit(declarator: IASTDeclarator): Int = {
        declarator.getParent match {
          case declaration: IASTSimpleDeclaration if isTypeDef(declaration) => add(declarator.getName)
          case _                                                            =>
        }
        ASTVisitor.PROCESS_CONTINUE
      }
    }
    // Only this file's own declarations hold its function bodies; the files it includes are not walked.
    cdtAst.getDeclarations(true).iterator.filterNot(isIncludedNode).foreach(_.accept(visitor))
    declared.toMap
  }

  /** Whether `node` is inside the body of a function definition, not in its parameters or return type. */
  private def isInFunctionBody(node: IASTNode): Boolean = {
    Iterator.iterate(node)(_.getParent).takeWhile(_ != null).sliding(2).exists {
      case Seq(child, definition: IASTFunctionDefinition) => definition.getBody == child
      case _                                              => false
    }
  }

  /** Whether `name` is only c2cpg's name for unnamed member types (`O.m0`), which CDT finds no type by. In C++ a nested
    * class can have the declarator's name (`struct O { struct in {...}; struct {...} in; };`), and is looked up.
    */
  private def isUnnamedMemberTypeName(name: String): Boolean =
    unnamedMemberTypeNames.contains(name) && !namedTypeFullNames.contains(name)

  /** Whether an elaborated specifier declares its type and nothing else, as `struct S;`. */
  private def declaresOnlyTheType(elaborated: IASTElaboratedTypeSpecifier): Boolean = elaborated.getParent match {
    case declaration: IASTSimpleDeclaration => declaration.getDeclarators.isEmpty
    case _                                  => false
  }

  /** The place of the declaration of one struct, union, enum or typedef. */
  private def placeOfType(binding: IBinding): Option[FullNameUniquenessPass.TypePlace] = binding match {
    case typedef: ITypedef => placeOfTypedef(List(typedef))
    case tag               => placeOfTag(List(tag), Nil)
  }

  /** The bindings that the type name `name` can mean, looked up in the translation unit's scope, and for a qualified
    * C++ name (`ns.S`, `Outer.Inner`) in the scopes of the namespaces and classes it names.
    */
  private def bindingsOfTypeNamed(name: String): List[IBinding] = {
    def find(scope: IScope, part: String)          = safeCdtCall(scope.find(part, cdtAst)).map(_.toList).getOrElse(Nil)
    def scopeOf(binding: IBinding): Option[IScope] = binding match {
      case namespace: ICPPNamespace  => safeCdtCall(namespace.getNamespaceScope)
      case composite: ICompositeType => safeCdtCall(composite.getCompositeScope)
      case _                         => None
    }
    val parts  = name.split('.').toList
    val scopes = parts.init.foldLeft(Option(cdtAst.getScope).toList) { (scopes, part) =>
      scopes.flatMap(find(_, part)).flatMap(scopeOf)
    }
    scopes.flatMap(find(_, parts.last))
  }

  /** Whether a typedef names the struct, union or enum `tag`, through typedefs and qualifiers. */
  private def aliasesType(typedef: ITypedef, tag: IBinding): Boolean = {
    @tailrec
    def aliased(tpe: IType): IType = tpe match {
      case typedef: ITypedef         => aliased(typedef.getType)
      case qualified: IQualifierType => aliased(qualified.getType)
      case other                     => other
    }
    safeCdtCall(aliased(typedef.getType)).exists {
      case tpe: IBinding => tpe == tag
      case _             => false
    }
  }

  /** Where the declaration of a type name that the translation unit sees is: the struct, union or enum of that name,
    * when every typedef of the name aliases it, or else the one typedef of that name.
    */
  private def placeOfTypeNamed(
    tags: List[IBinding],
    typedefs: List[ITypedef]
  ): Option[FullNameUniquenessPass.TypePlace] =
    if (tags.isEmpty) placeOfTypedef(typedefs) else placeOfTag(tags, typedefs)

  /** The definition of the struct, union or enum, or, when the translation unit holds none, its first declaration
    * (`struct S;`): that is the type the file sees, an incomplete one. With neither, as for `typedef struct S S;`
    * alone, the typedef of the name.
    */
  private def placeOfTag(tags: List[IBinding], typedefs: List[ITypedef]): Option[FullNameUniquenessPass.TypePlace] =
    tags.collect { case tpe: IType => tpe }.flatMap(definitionOfType).distinct match {
      case List(definition) => placeOf(definition, isComposite = true)
      case Nil              =>
        tags.flatMap(declarationOnlyOf).headOption match {
          case Some(declaration) => placeOf(declaration, isComposite = true)
          case None              => placeOfTypedef(typedefs)
        }
      case _ => None
    }

  private def placeOfTypedef(typedefs: List[ITypedef]): Option[FullNameUniquenessPass.TypePlace] =
    typedefs.flatMap(typedefDeclaration).distinct match {
      case List(declarator) => placeOf(declarator, isComposite = false)
      case _                => None
    }

  private def placeOf(node: IASTNode, isComposite: Boolean): Option[FullNameUniquenessPass.TypePlace] =
    line(node).map(FullNameUniquenessPass.TypePlace(fileName(node), _, isComposite, column(node)))

  /** Records, for each declaration of this file whose type is spelled with one of `names`, which of the tag and the
    * typedef it means: CDT's type of the variable, parameter, member or function, without its pointer, array, reference
    * and qualifier layers, is the one or the other. The place is keyed as the declaration's node is created: a
    * parameter at its parameter declaration, a function's return at its definition, others at their declarator.
    */
  private def registerTypeUsesByDeclaration(file: String, names: List[NamePlacedPerDeclaration]): Unit = {
    @tailrec
    def base(tpe: IType): IType = tpe match {
      case pointer: IPointerType        => base(pointer.getType)
      case array: IArrayType            => base(array.getType)
      case reference: ICPPReferenceType => base(reference.getType)
      case qualified: IQualifierType    => base(qualified.getType)
      case other                        => other
    }
    def register(declarator: IASTDeclarator): Unit = {
      val declared = (declarator.getParent, safeGetBinding(declarator.getName)) match {
        case (definition: IASTFunctionDefinition, Some(function: IFunction)) =>
          safeCdtCall(function.getType.getReturnType).map((definition, "", _))
        case (parameter: IASTParameterDeclaration, Some(variable: IVariable)) =>
          safeCdtCall(variable.getType).map((parameter, shortName(declarator), _))
        case (_, Some(variable: IVariable)) =>
          safeCdtCall(variable.getType).map((declarator, shortName(declarator), _))
        case _ => None
      }
      for {
        (node, variableName, tpe) <- declared
        baseType                  <- safeCdtCall(base(tpe))
        (name, place) <- names.iterator.flatMap(name => name.placeFor(baseType).map((name.name, _))).nextOption()
      } {
        accumulator.registerTypeUseAt(
          FullNameUniquenessPass.TypeUseAt(file, line(node), column(node), variableName, name),
          place
        )
      }
    }
    val visitor = new ASTVisitor() {
      shouldVisitDeclarators = true
      override def visit(declarator: IASTDeclarator): Int = {
        if (fileName(declarator) == file) register(declarator)
        ASTVisitor.PROCESS_CONTINUE
      }
    }
    cdtAst.accept(visitor)
  }

  /** The declarations that an alias of the type a type specifier names may name, as CDT resolves it: the struct, union,
    * class or enum the specifier defines; for a typedef or alias name, its declaration (an alias may be spelled with
    * that name) and then the type under it; for any other type, its definition, which may be in a file the translation
    * unit includes, or, if the translation unit holds none, the declaration of the type the file sees instead: the
    * first one that declares nothing else (`struct S;`), or else the specifier itself (`typedef struct S T;` declares
    * `struct S` in C). The alias of a type the file sees only declared must not name another file's definition.
    */
  private def aliasTargetsOf(spec: IASTDeclSpecifier): List[IASTNode] = spec match {
    case composite: IASTCompositeTypeSpecifier   => List(composite)
    case enumeration: IASTEnumerationSpecifier   => List(enumeration)
    case elaborated: IASTElaboratedTypeSpecifier =>
      safeGetBinding(elaborated.getName).collect { case tpe: IType => tpe }.flatMap(declarationOfType) match {
        case Some(declaration) => List(declaration)
        case None              => List(elaborated)
      }
    case named: IASTNamedTypeSpecifier =>
      safeGetBinding(named).toList.flatMap {
        case typedef: ITypedef => typedefDeclaration(typedef).toList ++ declarationOfType(typedef)
        case tpe: IType        => declarationOfType(tpe).toList
        case _                 => Nil
      }
    case _ => Nil
  }

  /** The definition of a type, or, if the translation unit holds none, the first declaration of its struct, union or
    * enum that declares nothing else (`struct S;`).
    */
  private def declarationOfType(tpe: IType): Option[IASTNode] =
    definitionOfType(tpe).orElse(tagOf(tpe).flatMap(declarationOnlyOf))

  /** The struct, union or enum a type names, through typedefs and qualifiers. */
  private def tagOf(tpe: IType): Option[IBinding] = tpe match {
    case typedef: ITypedef                    => safeCdtCall(typedef.getType).flatMap(tagOf)
    case qualified: IQualifierType            => safeCdtCall(qualified.getType).flatMap(tagOf)
    case tag: (ICompositeType | IEnumeration) => Option(tag)
    case _                                    => None
  }

  /** The first declaration of a struct, union or enum that declares nothing else (`struct S;`), which is where
    * `astsForElaboratedType` creates its type decl.
    */
  private def declarationOnlyOf(tag: IBinding): Option[IASTNode] =
    safeCdtCall(cdtAst.getDeclarationsInAST(tag)).map(_.toList).getOrElse(Nil).map(_.getParent).collectFirst {
      case spec: IASTElaboratedTypeSpecifier
          if spec.getParent.isInstanceOf[IASTSimpleDeclaration] &&
            spec.getParent.asInstanceOf[IASTSimpleDeclaration].getDeclarators.isEmpty =>
        spec
    }

  /** The declarator of a typedef, or the alias declaration of a C++ alias (`using V = int*;`), in this translation unit
    * or a file it includes: where its type decl is created.
    */
  private def typedefDeclaration(typedef: ITypedef): Option[IASTNode] = {
    val declarations = safeCdtCall(cdtAst.getDeclarationsInAST(typedef)).map(_.toList).getOrElse(Nil).map(_.getParent)
    declarations.distinct match {
      case List(declarator: IASTDeclarator)                => Option(declarator)
      case List(aliasDeclaration: ICPPASTAliasDeclaration) => Option(aliasDeclaration)
      case _                                               => None
    }
  }

  /** The definition of a struct, union, class or enum type, through typedefs and qualifiers. A C struct, union or enum
    * that CDT first met in a declaration such as `struct S;` finds its definition only when asked for its scope or its
    * enumerators, so these are asked for first.
    */
  private def definitionOfType(tpe: IType): Option[IASTNode] = tpe match {
    case typedef: ITypedef             => safeCdtCall(typedef.getType).flatMap(definitionOfType)
    case qualified: IQualifierType     => safeCdtCall(qualified.getType).flatMap(definitionOfType)
    case compositeType: ICompositeType =>
      safeCdtCall(compositeType.getCompositeScope)
        .flatMap(scope => safeCdtCall(scope.getScopeName))
        .collect { case name: IASTName => name }
        .flatMap(specifierOf)
    case enumeration: IEnumeration =>
      val definition = safeCdtCall(enumeration.getEnumerators).flatMap { _ =>
        enumeration match {
          case cEnumeration: ICInternalBinding     => safeCdtCall(cEnumeration.getDefinition)
          case cppEnumeration: ICPPInternalBinding => safeCdtCall(cppEnumeration.getDefinition)
          case _                                   => None
        }
      }
      definition.flatMap(specifierOf)
    case _ => None
  }

  /** The specifier that the name of a struct, union, class or enum definition belongs to. */
  @tailrec
  private def specifierOf(node: IASTNode): Option[IASTNode] = node match {
    case null           => None
    case name: IASTName => specifierOf(name.getParent)
    case other          => Option(other)
  }

  /** The declarator of the typedef that declares a struct, union or enum, as `T` in `typedef struct S {...} T;`. */
  private def typedefDeclarator(typeSpecifier: IASTDeclSpecifier, decls: List[IASTDeclarator]): Option[IASTNode] = {
    typeSpecifier.getParent match {
      case declaration: IASTSimpleDeclaration if isTypeDef(declaration) => decls.headOption
      case _                                                            => None
    }
  }

  protected def astForASMDeclaration(asm: IASTASMDeclaration): Ast = Ast(unknownNode(asm, code(asm)))

  protected def isCPPClassLike(decl: IASTSimpleDeclaration): Boolean = {
    decl.getDeclSpecifier match {
      case t: ICPPASTNamedTypeSpecifier =>
        safeGetBinding(t.getName).exists {
          case binding: ICompositeType =>
            true
          case binding: IProblemBinding =>
            binding.getASTNode.isInstanceOf[IASTCompositeTypeSpecifier]
            binding.getASTNode.isInstanceOf[ICPPASTTemplateId]
          case other =>
            false
        }
      case _ => false
    }
  }

  protected def astsForDeclaration(decl: IASTDeclaration, underTypeDecl: Boolean = false): Seq[Ast] = {
    if (isUnsupportedCoroutineKeyword(decl)) {
      return Seq(astForUnsupportedCoroutineNode(decl))
    }

    val declAsts = decl match {
      case sb: ICPPASTStructuredBindingDeclaration => astsForStructuredBindingDeclaration(sb)
      case declStmt: CPPASTSimpleDeclaration if isUnsupportedCoroutineKeyword(declStmt) =>
        Seq(astForUnsupportedCoroutineNode(declStmt))
      case declaration: IASTSimpleDeclaration =>
        val declarators = declaration.getDeclarators
        declaration.getDeclSpecifier match {
          case spec: IASTCompositeTypeSpecifier =>
            astsForCompositeType(spec, declarators.toList)
          case spec: IASTEnumerationSpecifier =>
            astsForEnum(spec, declarators.toList)
          case spec: IASTElaboratedTypeSpecifier =>
            astsForElaboratedType(spec, declarators.toList)
          case spec: IASTNamedTypeSpecifier if declarators.isEmpty =>
            val filename  = fileName(spec)
            val name      = shortName(spec)
            val fullName_ = fullName(spec)
            Seq(Ast(typeDeclNode(spec, name, registerType(fullName_), filename, code(spec), alias = Option(name))))
          case _ if declarators.nonEmpty =>
            declarators.toIndexedSeq.zipWithIndex.map {
              case (d: IASTFunctionDeclarator, _) =>
                astForFunctionDeclarator(d)
              case (d: IASTSimpleDeclaration, _) if d.getInitializer != null =>
                Ast() // we do the AST for this down below with initAsts
              case (d, i) =>
                astForDeclarator(declaration, d, i)
            }
          case _ if code(declaration) == ";" =>
            Seq.empty // dangling decls from unresolved macros; we ignore them
          case _ if declarators.isEmpty && declaration.getParent.isInstanceOf[IASTTranslationUnit] =>
            Seq.empty // dangling decls from unresolved macros; we ignore them
          case _ if declarators.isEmpty => Seq(astForNode(declaration))
        }
      case alias: CPPASTAliasDeclaration                         => Seq(astForAliasDeclaration(alias))
      case functionDefinition: IASTFunctionDefinition            => Seq(astForFunctionDefinition(functionDefinition))
      case namespaceAlias: ICPPASTNamespaceAlias                 => Seq(astForNamespaceAlias(namespaceAlias))
      case namespaceDefinition: ICPPASTNamespaceDefinition       => Seq(astForNamespaceDefinition(namespaceDefinition))
      case a: ICPPASTStaticAssertDeclaration if !underTypeDecl   => Seq(astForStaticAssert(a))
      case a: ICPPASTStaticAssertDeclaration                     => Seq.empty
      case asm: IASTASMDeclaration                               => Seq(astForASMDeclaration(asm))
      case t: ICPPASTTemplateDeclaration                         => astsForDeclaration(t.getDeclaration)
      case l: ICPPASTLinkageSpecification                        => astsForLinkageSpecification(l)
      case _: ICPPASTUsingDeclaration | _: ICPPASTUsingDirective => Seq.empty // handled by CDT itself
      case _: ICPPASTVisibilityLabel                             => Seq.empty
      case _: ICPPASTExplicitTemplateInstantiation               => Seq.empty
      case _                                                     => Seq(astForNode(decl))
    }

    val initAsts = if (underTypeDecl) Seq.empty else astsForDeclarationInit(decl)
    declAsts ++ initAsts
  }

  private def declHasInit(decl: IASTNode): Boolean = {
    decl match {
      case a: ICPPASTStaticAssertDeclaration                                         => true
      case declaration: IASTSimpleDeclaration if declaration.getDeclarators.nonEmpty =>
        declaration.getDeclarators.exists {
          // Out-of-class static member definitions (qualified names like `Foo::bar[N]`) without an
          // initializer carry no value. Processing them would create identifier nodes at namespace
          // scope via astForConstructorCall, polluting the shared scope chain and causing
          // cross-method REF edges (NONLOCAL_REF validation errors). With an initializer they fall
          // through to the cases below; see astsForDeclarationInit.
          case d: IASTDeclarator if d.getName.isInstanceOf[ICPPASTQualifiedName] && d.getInitializer == null =>
            false
          case d: ICPPASTDeclarator if d.getInitializer == null && isCPPClassLike(declaration) => true
          case d: IASTDeclarator if d.getInitializer != null                                   => true
          case arrayDecl: IASTArrayDeclarator                                                  => true
          case _                                                                               => false
        }
      case _ => false
    }
  }

  private def astsForDeclarationInit(decl: IASTDeclaration): Seq[Ast] = {
    if (isUnsupportedCoroutineKeyword(decl)) {
      return Seq(astForUnsupportedCoroutineNode(decl))
    }

    decl match {
      case a: ICPPASTStaticAssertDeclaration                                         => Seq(astForStaticAssert(a))
      case declaration: IASTSimpleDeclaration if declaration.getDeclarators.nonEmpty =>
        declaration.getDeclarators.toList.map {
          // Skip out-of-class static member definitions without an initializer; see comment in declHasInit.
          case d: IASTDeclarator if d.getName.isInstanceOf[ICPPASTQualifiedName] && d.getInitializer == null =>
            Ast()
          case d: ICPPASTDeclarator if d.getInitializer == null && isCPPClassLike(declaration) =>
            astForConstructorCall(d)
          case d: IASTDeclarator if d.getInitializer != null =>
            astForInitializer(d, d.getInitializer)
          case arrayDecl: IASTArrayDeclarator =>
            astForIASTArrayDeclarator(arrayDecl)
          case _ => Ast()
        }
      case _ => Nil
    }
  }

  private def astForIASTArrayDeclarator(arrayDecl: IASTArrayDeclarator): Ast = {
    val op           = Operators.arrayInitializer
    val initCallNode =
      callNode(arrayDecl, code(arrayDecl), op, op, DispatchTypes.STATIC_DISPATCH, None, Some(Defines.Any))
    val initArgs = arrayDecl.getArrayModifiers.toList.filter(m => m.getConstantExpression != null).map(astForNode)
    callAst(initCallNode, initArgs)
  }

  private def parentIsClassDef(node: IASTNode): Boolean = Option(node.getParent) match {
    case Some(_: IASTCompositeTypeSpecifier) => true
    case _                                   => false
  }

  private def isTypeDef(decl: IASTSimpleDeclaration): Boolean = {
    hasStorageClass(
      decl.getDeclSpecifier,
      IASTDeclSpecifier.sc_typedef,
      Try(decl.getRawSignature.startsWith("typedef")).getOrElse(false)
    )
  }

  private def astForNamespaceDefinition(namespaceDefinition: ICPPASTNamespaceDefinition): Ast = {
    val TypeFullNameInfo(name, fullName) = typeFullNameInfo(namespaceDefinition)
    val codeString                       = code(namespaceDefinition)
    val filename                         = fileName(namespaceDefinition)
    val namespaceBlockNode_              =
      namespaceBlockNode(namespaceDefinition, name, s"$filename:$fullName", filename).code(codeString)
    val blockNode_ = blockNode(namespaceDefinition)
    methodAstParentStack.push(blockNode_)
    scope.pushNewMethodScope(fullName, name, namespaceBlockNode_, None)
    scope.pushNewBlockScope(blockNode_)
    val childrenAsts = namespaceDefinition.getDeclarations.flatMap(d => astsForDeclaration(d)).toIndexedSeq
    methodAstParentStack.pop()
    scope.popScope()
    scope.popScope()
    Ast(namespaceBlockNode_).withChild(Ast(blockNode_).withChildren(childrenAsts))
  }

  private def isAssignmentFromBrokenMacro(declaration: IASTSimpleDeclaration, declarator: IASTDeclarator): Boolean = {
    declaration.getParent.isInstanceOf[IASTTranslationUnit] &&
    declarator.getInitializer.isInstanceOf[IASTEqualsInitializer]
  }

  private def codeForDeclarator(declaration: IASTSimpleDeclaration, declarator: IASTDeclarator): String = {
    val specCode    = declaration.getDeclSpecifier.getRawSignature
    val declCodeRaw = declarator.getRawSignature
    val declCode    = declarator.getInitializer match {
      case null => declCodeRaw
      case _    => declCodeRaw.replace(declarator.getInitializer.getRawSignature, "")
    }
    val normalizedCode = StringUtils.normalizeSpace(s"$specCode $declCode")
    normalizedCode.strip()
  }

  private def astsForLinkageSpecification(linkage: ICPPASTLinkageSpecification): Seq[Ast] = {
    linkage.getDeclarations.toIndexedSeq.flatMap(declaration => astsForDeclaration(declaration))
  }

  private def filterNameAlias(nameAlias: Option[String], fullName: String): Option[String] = {
    nameAlias.toList.filter(n => n != fullName).distinct.headOption
  }

  private def astsForCompositeType(typeSpecifier: IASTCompositeTypeSpecifier, decls: List[IASTDeclarator]): Seq[Ast] = {
    val filename                         = fileName(typeSpecifier)
    val TypeFullNameInfo(name, fullName) = typeFullNameInfo(typeSpecifier)
    val codeString                       = code(typeSpecifier)

    val declAsts = decls.zipWithIndex.map { case (d, i) =>
      astForDeclarator(typeSpecifier.getParent.asInstanceOf[IASTSimpleDeclaration], d, i)
    }

    val nameAlias = decls.headOption.map(d => registerType(shortName(d))).filter(_.nonEmpty)
    val alias     = filterNameAlias(nameAlias, fullName)

    val typeDecl = typeSpecifier match {
      case c: ICPPASTCompositeTypeSpecifier =>
        val baseSpecifiers = c.getBaseSpecifiers.toSeq
        val baseClassList  = baseSpecifiers.map(base => registerType(cleanType(base.getNameSpecifier.toString)))
        val node = typeDeclNode(c, name, fullName, filename, codeString, inherits = baseClassList, alias = alias)
        // all paths to a virtual base share one subobject of it ([class.mi]/4), so the linker must tell them apart
        baseSpecifiers.zip(baseClassList).collect { case (base, baseClass) if base.isVirtual => baseClass }.foreach {
          baseClass => virtualBases.addOne(node -> baseClass)
        }
        node
      case other =>
        typeDeclNode(other, name, fullName, filename, codeString, alias = alias)
    }
    if (alias.nonEmpty) registerAliasTarget(typeDecl, typedefDeclarator(typeSpecifier, decls).toList)

    // [class.pre]: `final` forbids deriving from the class, so no further override of its members can exist.
    val finalModifier = typeSpecifier match {
      case c: ICPPASTCompositeTypeSpecifier if c.isFinal => Seq(Ast(modifierNode(c, ModifierTypes.FINAL)))
      case _                                             => Seq.empty
    }

    val typeRefNodeMaybe = typeRefIdStack.headOption match {
      case None => Some(typeRefNode(typeSpecifier, codeString, fullName))
      case _    => None
    }

    methodAstParentStack.push(typeDecl)
    typeRefNodeMaybe.foreach(typeRefIdStack.push)
    scope.pushNewMethodScope(typeDecl.fullName, typeDecl.name, typeDecl, None)

    val memberDecls                = typeSpecifier.getDeclarations(true).toList
    val memberAsts                 = memberDecls.flatMap(d => astsForDeclaration(d, true))
    val memberNodesWithInitializer = memberDecls.filter(d => declHasInit(d))

    methodAstParentStack.pop()
    typeRefNodeMaybe.foreach(_ => typeRefIdStack.pop())
    scope.popScope()

    val asts = if (memberNodesWithInitializer.isEmpty) {
      Ast(typeDecl).withChildren(finalModifier ++ memberAsts) +: declAsts
    } else {
      val initAst = createStaticConstructor(typeSpecifier, memberNodesWithInitializer, typeDecl)
      Ast(typeDecl).withChildren(finalModifier ++ memberAsts).withChild(initAst) +: declAsts
    }
    asts.foreach { ast =>
      Ast.storeInDiffGraph(ast, diffGraph)
      ast.root.foreach(r => diffGraph.addEdge(methodAstParentStack.head, r, EdgeTypes.AST))
    }
    typeRefNodeMaybe.map(Ast(_)).toSeq
  }

  private def astsForElaboratedType(
    typeSpecifier: IASTElaboratedTypeSpecifier,
    decls: List[IASTDeclarator]
  ): Seq[Ast] = {
    val TypeFullNameInfo(name, fullName) = typeFullNameInfo(typeSpecifier)
    val nameAlias                        = decls.headOption.map(d => registerType(shortName(d))).filter(_.nonEmpty)

    val alias    = filterNameAlias(nameAlias, fullName)
    val declAsts = decls.zipWithIndex.map { case (d, i) =>
      astForDeclarator(typeSpecifier.getParent.asInstanceOf[IASTSimpleDeclaration], d, i)
    }

    if (alias.isEmpty) {
      val filename = fileName(typeSpecifier)
      val typeDecl = typeDeclNode(typeSpecifier, name, fullName, filename, code(typeSpecifier))
      Ast(typeDecl) +: declAsts
    } else {
      declAsts
    }
  }

  private def memberAstForEnumerator(
    enumerator: IASTEnumerationSpecifier.IASTEnumerator,
    enumTypeName: String,
    enumTypeFullName: String
  ): Ast = {
    val tpe = enumerator.getParent match {
      case enumeration: ICPPASTEnumerationSpecifier if enumeration.getBaseType != null =>
        enumeration.getBaseType.toString
      case _ => typeFor(enumerator)
    }
    val member =
      memberNode(enumerator, ASTStringUtil.getSimpleName(enumerator.getName), code(enumerator), registerType(tpe))
    safeGetBinding(enumerator.getName).foreach(binding =>
      enumMembers.update(binding, EnumMemberInfo(member, enumTypeName, enumTypeFullName))
    )
    Ast(member).withChild(Ast(NewModifier().modifierType(ModifierTypes.FINAL)))
  }

  protected def astForEnumeratorWithInit(enumerator: IASTEnumerationSpecifier.IASTEnumerator): Ast = {
    if (enumerator.getValue != null) {
      val operatorName = Operators.assignment
      val callNode_    = callNode(
        enumerator,
        code(enumerator),
        operatorName,
        operatorName,
        DispatchTypes.STATIC_DISPATCH,
        None,
        Some(registerType(Defines.Void))
      )
      val left  = astForNode(enumerator.getName)
      val right = astForNode(enumerator.getValue)
      callAst(callNode_, List(left, right))
    } else {
      Ast()
    }
  }

  private def createStaticConstructor(node: IASTNode, inits: List[IASTNode], typeDeclNode: NewTypeDecl): Ast = {
    val constructorName = io.joern.x2cpg.Defines.StaticInitMethodName
    val fullName        = s"${typeDeclNode.fullName}.$constructorName:${typeDeclNode.fullName}()"
    val methodNode_     = methodNode(node, constructorName, constructorName, fullName, None, filename)
    val modifiers       =
      Seq(NewModifier().modifierType(ModifierTypes.CONSTRUCTOR), NewModifier().modifierType(ModifierTypes.STATIC))

    val blockNode = NewBlock()
    methodAstParentStack.push(methodNode_)
    scope.pushNewMethodScope(fullName, constructorName, blockNode, typeRefIdStack.headOption, true)

    val initAsts = inits.flatMap {
      case d: IASTDeclaration if declHasInit(d) => astsForDeclarationInit(d)
      case node                                 => Seq(astForNode(node))
    }

    scope.popScope()
    methodAstParentStack.pop()

    val bodyAst           = blockAst(blockNode, initAsts)
    val methodReturnNode_ = methodReturnNode(node, typeDeclNode.fullName)
    val mAst              = methodAst(methodNode_, Nil, bodyAst, methodReturnNode_, modifiers)

    val functionBindingAst = createFunctionBinding(methodNode_)
    Ast.storeInDiffGraph(functionBindingAst, diffGraph)
    mAst
  }

  private def astsForEnum(typeSpecifier: IASTEnumerationSpecifier, decls: List[IASTDeclarator]): Seq[Ast] = {
    val filename                         = fileName(typeSpecifier)
    val codeString                       = code(typeSpecifier)
    val TypeFullNameInfo(name, fullName) = typeFullNameInfo(typeSpecifier)

    val declAsts = decls.zipWithIndex.map { case (d, i) =>
      astForDeclarator(typeSpecifier.getParent.asInstanceOf[IASTSimpleDeclaration], d, i)
    }

    val nameAlias = decls.headOption.map(d => registerType(shortName(d))).filter(_.nonEmpty)
    val alias     = filterNameAlias(nameAlias, fullName)
    val (deAliasedName, deAliasedFullName, newAlias) = if (name.contains("<enum>") && alias.isDefined) {
      (alias.get, fullName.substring(0, fullName.indexOf("<enum>")) + alias.get, None)
    } else { (name, fullName, alias) }

    val enumTypeFullName = registerType(deAliasedFullName)
    val typeDecl         =
      typeDeclNode(typeSpecifier, deAliasedName, enumTypeFullName, filename, codeString, alias = newAlias)
    if (newAlias.nonEmpty) registerAliasTarget(typeDecl, typedefDeclarator(typeSpecifier, decls).toList)
    val typeRefNodeMaybe = typeRefIdStack.headOption match {
      case None => Some(typeRefNode(typeSpecifier, codeString, fullName))
      case _    => None
    }

    methodAstParentStack.push(typeDecl)
    typeRefNodeMaybe.foreach(typeRefIdStack.push)
    scope.pushNewMethodScope(typeDecl.fullName, typeDecl.name, typeDecl, None)

    val enumerators                = typeSpecifier.getEnumerators.toList
    val memberNodesWithInitializer = enumerators.filter(_.getValue != null)
    val memberAsts                 = enumerators.map(memberAstForEnumerator(_, deAliasedName, enumTypeFullName))

    typeRefNodeMaybe.foreach(_ => typeRefIdStack.pop())
    methodAstParentStack.pop()
    scope.popScope()

    val asts = if (memberNodesWithInitializer.isEmpty) {
      Ast(typeDecl).withChildren(memberAsts) +: declAsts
    } else {
      val init = createStaticConstructor(typeSpecifier, memberNodesWithInitializer, typeDecl)
      Ast(typeDecl).withChildren(memberAsts).withChild(init) +: declAsts
    }
    asts.foreach { ast =>
      Ast.storeInDiffGraph(ast, diffGraph)
      ast.root.foreach(r => diffGraph.addEdge(methodAstParentStack.head, r, EdgeTypes.AST))
    }
    typeRefNodeMaybe.map(Ast(_)).toSeq
  }

}
