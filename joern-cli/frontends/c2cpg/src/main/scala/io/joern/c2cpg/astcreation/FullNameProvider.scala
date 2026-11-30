package io.joern.c2cpg.astcreation

import io.joern.x2cpg.Defines as X2CpgDefines
import io.joern.x2cpg.passes.frontend.MetaDataPass
import org.apache.commons.lang3.StringUtils
import org.eclipse.cdt.core.dom.ast.*
import org.eclipse.cdt.core.dom.ast.c.ICArrayType
import org.eclipse.cdt.core.dom.ast.cpp.*
import org.eclipse.cdt.internal.core.dom.parser.ASTQueries
import org.eclipse.cdt.internal.core.dom.parser.c.{CASTFunctionDeclarator, CVariable}
import org.eclipse.cdt.internal.core.dom.parser.cpp.*
import org.eclipse.cdt.internal.core.dom.parser.cpp.semantics.{CPPVisitor, EvalBinding, SemanticUtil}
import org.eclipse.cdt.internal.core.model.ASTStringUtil

import scala.annotation.tailrec
import scala.collection.mutable
import scala.util.Try

object FullNameProvider {

  type MethodLike = IASTFunctionDeclarator | IASTFunctionDefinition | ICPPASTLambdaExpression

  private val TagsToKeepInFullName = Set(
    "<anonymous>",
    "<const>",
    "<duplicate>",
    "<enum>",
    "<extension>",
    "<global>",
    "<iterator>",
    "<lambda>",
    "<param>",
    "<tmp>",
    "<type>",
    VolatileSuffix,
    LValueReferenceSuffix,
    RValueReferenceSuffix
  )

  /** Removes template type parameters from qualified names while preserving special tags.
    *
    * This method strips the angle brackets and their contents from type names, which is useful for simplifying complex
    * templated type names. It preserves certain special tags that are enclosed in angle brackets (like &lt;lambda&gt;,
    * &lt;const&gt;, etc.) to maintain semantic meaning.
    *
    * Examples:
    * {{{
    *  stripTemplateTags("std::vector<int>") == "std::vector"
    *  stripTemplateTags("Foo.Bar<T>.<lambda>1") == "Foo.Bar.<lambda>1" // preserves the special <lambda> tag
    *  stripTemplateTags("std::map<std::string, std::vector<int>>") == "std::map" // removes nested template parameters
    * }}}
    *
    * @param input
    *   The input string that may contain template tags
    * @return
    *   The string with template tags removed but special tags preserved
    */
  def stripTemplateTags(input: String): String = {
    if (input.isEmpty || !input.contains("<") || !input.contains(">")) {
      return input
    }

    val firstOpenIndex = input.indexOf("<")
    // Find matching closing bracket, accounting for nesting
    var nesting    = 1
    var closeIndex = firstOpenIndex + 1
    while (closeIndex < input.length && nesting > 0) {
      if (input(closeIndex) == '<') nesting += 1
      else if (input(closeIndex) == '>') nesting -= 1
      closeIndex += 1
    }
    closeIndex -= 1 // Adjust to point at the closing bracket

    val prefix = input.substring(0, firstOpenIndex)
    val tag    = input.substring(firstOpenIndex, closeIndex + 1)
    val suffix = input.substring(closeIndex + 1)

    // Keep special tags, remove others
    if (TagsToKeepInFullName.contains(tag)) {
      s"$prefix$tag${stripTemplateTags(suffix)}"
    } else {
      s"$prefix${stripTemplateTags(suffix)}"
    }
  }

  /** Removes the `operator` keyword from the name of a C++ overloaded operator or conversion function.
    *
    * Declarations are named without the keyword, so call sites have to use the same spelling for `CALL.methodFullName`
    * to be able to equal `METHOD.fullName`.
    *
    * Examples:
    * {{{
    *  replaceOperator("operator ()") == "()"
    *  replaceOperator("operator []") == "[]"
    *  replaceOperator("operator Kind") == "Kind"
    * }}}
    *
    * @param input
    *   The input string that may contain the `operator` keyword
    * @return
    *   The string with the `operator` keyword removed
    */
  def replaceOperator(input: String): String = {
    input
      .replace("operator class ", "")
      .replace("operator enum ", "")
      .replace("operator struct ", "")
      .replace("operator ", "")
  }

  /** The suffix a const-qualified method-like carries in its signature. [dcl.fct] makes the cv-qualifier-seq part of a
    * function's type, alongside the return type and the parameter-type-list.
    *
    * Constness arrives in two shapes a caller cannot convert between: a resolved function type, which a call site or a
    * member reference has in hand, and a declarator, which is what a signature is built from and all that exists when
    * the name does not bind. The two do not always agree -- a lambda's `operator()` is const per [expr.prim.lambda]
    * while its declarator writes no `const` -- so both readings are kept behind one entry point rather than unified.
    */
  def constSuffix(func: IType | IASTNode): String = {
    val isConst = func match {
      case tpe: IType     => isConstType(tpe)
      case node: IASTNode => isConstDeclarator(node)
    }
    if (isConst) { Defines.ConstSuffix }
    else { "" }
  }

  @tailrec
  private def isConstType(tpe: IType): Boolean = {
    tpe match {
      case t: ICPPFunctionType  => t.isConst
      case t: IPointerType      => t.isConst
      case t: IQualifierType    => t.isConst
      case t: ICArrayType       => t.isConst
      case t: ICPPReferenceType => isConstType(t.getType)
      case _                    => false
    }
  }

  @tailrec
  private def isConstDeclarator(node: IASTNode): Boolean = {
    node match {
      case lambdaExpression: ICPPASTLambdaExpression => isConstDeclarator(lambdaExpression.getDeclarator)
      case definition: ICPPASTFunctionDefinition     => isConstDeclarator(definition.getDeclarator)
      case declarator: ICPPASTFunctionDeclarator     => declarator.isConst
      case _                                         => false
    }
  }

  private val VolatileSuffix        = "<volatile>"
  private val LValueReferenceSuffix = "<&>"
  private val RValueReferenceSuffix = "<&&>"

  /** The suffix a method-like's cv- and ref-qualifiers give its signature: [dcl.fct] makes them part of a function's
    * type, so `g() &` and `g() &&`, or `v() volatile` and `v()`, are different functions. `const` reads `<const>`
    * ([[constSuffix]]), `volatile` `<volatile>`, `&` and `&&` `<&>` and `<&&>`.
    */
  private[c2cpg] def qualifierSuffix(func: IType | IASTNode): String = {
    val (isVolatile, reference) = func match {
      case tpe: ICPPFunctionType =>
        (tpe.isVolatile, Option.when(tpe.hasRefQualifier)(tpe.isRValueReference))
      case definition: ICPPASTFunctionDefinition => declaratorQualifiers(definition.getDeclarator)
      case declarator: IASTDeclarator            => declaratorQualifiers(declarator)
      case _                                     => (false, None)
    }
    val referenceSuffix = reference match {
      case Some(true)  => RValueReferenceSuffix
      case Some(false) => LValueReferenceSuffix
      case None        => ""
    }
    s"${constSuffix(func)}${if (isVolatile) VolatileSuffix else ""}$referenceSuffix"
  }

  private def declaratorQualifiers(declarator: IASTDeclarator): (Boolean, Option[Boolean]) = declarator match {
    case function: ICPPASTFunctionDeclarator =>
      val reference = Option(function.getRefQualifier).map(_ == ICPPASTFunctionDeclarator.RefQualifier.RVALUE)
      (function.isVolatile, reference)
    case _ => (false, None)
  }

  final case class MethodFullNameInfo(name: String, fullName: String, signature: String, returnType: String)

  final case class TypeFullNameInfo(name: String, fullName: String)
}

trait FullNameProvider { this: AstCreator =>

  import FullNameProvider.*

  protected def replaceQualifiedNameSeparator(name: String): String = {
    if (name.isEmpty || name == Defines.Any || name == Defines.Void) return name
    StringUtils.normalizeSpace(name).replace(Defines.QualifiedNameSeparator, ".").stripPrefix(".")
  }

  protected def applyQualifiedNameSeparator(normalizedName: String): String =
    normalizedName.replace(Defines.QualifiedNameSeparator, ".").stripPrefix(".")

  protected def methodFullNameInfo(methodLike: MethodLike): MethodFullNameInfo = {
    val name_             = shortName(methodLike)
    val fullName_         = fullName(methodLike)
    val returnType_       = returnType(methodLike)
    val signature_        = signature(returnType_, methodLike)
    val sanitizedFullName = sanitizeMethodLikeFullName(name_, fullName_, signature_, methodLike)
    MethodFullNameInfo(name_, sanitizedFullName, signature_, returnType_)
  }

  protected def shortName(node: IASTNode): String = {
    val name = node match {
      case n: IASTName                        => shortNameForIASTName(n)
      case d: IASTDeclarator                  => shortNameForIASTDeclarator(d)
      case f: IASTFunctionDefinition          => shortNameForIASTFunctionDefinition(f)
      case d: CPPASTIdExpression              => shortNameForCPPASTIdExpression(d)
      case u: IASTUnaryExpression             => shortName(u.getOperand)
      case c: IASTFunctionCallExpression      => shortName(c.getFunctionNameExpression)
      case d: IASTIdExpression                => shortName(d.getName)
      case m: IASTPreprocessorMacroDefinition => shortName(m.getName)
      case n: ICPPASTNamespaceDefinition      => shortName(n.getName)
      case e: IASTEnumerationSpecifier        => shortName(e.getName)
      case c: IASTCompositeTypeSpecifier      => shortName(c.getName)
      case e: IASTElaboratedTypeSpecifier     => shortName(e.getName)
      case s: IASTNamedTypeSpecifier          => shortName(s.getName)
      case l: IASTLabelStatement              => shortName(l.getName)
      case s: IASTSimpleDeclSpecifier         => s.getRawSignature
      case _: ICPPASTLambdaExpression         => nextClosureName()
      case other                              => notHandledYet(other); nextClosureName()
    }
    stripTemplateTags(replaceOperator(StringUtils.normalizeSpace(name)))
  }

  protected def fullName(node: IASTNode): String = {
    fullNameFromBinding(node) match {
      case Some(fullName) =>
        StringUtils.normalizeSpace(fullName)
      case None =>
        val qualifiedName = node match {
          case _: IASTTranslationUnit                            => ""
          case aliasDecl: ICPPASTAliasDeclaration                => fullNameForICPPASTAliasDeclaration(aliasDecl)
          case namespace: ICPPASTNamespaceDefinition             => fullNameForICPPASTNamespaceDefinition(namespace)
          case compType: IASTCompositeTypeSpecifier              => fullNameForIASTCompositeTypeSpecifier(compType)
          case enumSpecifier: IASTEnumerationSpecifier           => fullNameForIASTEnumerationSpecifier(enumSpecifier)
          case namedType: IASTNamedTypeSpecifier                 => fullNameForIASTNamedTypeSpecifier(namedType)
          case f: IASTFunctionDeclarator                         => fullNameForIASTFunctionDeclarator(f)
          case f: IASTFunctionDefinition                         => fullNameForIASTFunctionDefinition(f)
          case e: IASTElaboratedTypeSpecifier                    => fullNameForIASTElaboratedTypeSpecifier(e)
          case _: ICPPASTLambdaExpression                        => fullNameForICPPASTLambdaExpression()
          case qfn: ICPPASTQualifiedName                         => fullNameForICPPASTQualifiedName(qfn)
          case id: IASTIdExpression                              => fullNameForIASTIdExpression(id)
          case decl: IASTDeclarator                              => fullNameForIASTDeclarator(decl)
          case u: IASTUnaryExpression                            => code(u.getOperand)
          case other if other != null && other.getParent != null => fullName(other.getParent)
          case other if other != null                            => notHandledYet(other); ""
          case null                                              => ""
        }
        stripTemplateTags(replaceQualifiedNameSeparator(qualifiedName).stripPrefix("."))
    }
  }

  protected def signature(returnType: String, methodLike: MethodLike): String = {
    val qualifiers = qualifierSuffix(methodLike)
    val returnPart = signatureReturnType(methodLike).getOrElse(returnType)
    val head       = functionBinding(methodLike).map(templateHeadSuffix).getOrElse(declaredTemplateHead(methodLike))
    StringUtils.normalizeSpace(s"$returnPart${parameterListSignature(methodLike)}$qualifiers$head")
  }

  /** The binding of the function a method-like declares or defines; `None` for a lambda. */
  private def functionBinding(methodLike: IASTNode): Option[IFunction] = {
    val declarator = methodLike match {
      case definition: IASTFunctionDefinition => Option(definition.getDeclarator)
      case declarator: IASTFunctionDeclarator => Option(declarator)
      case _                                  => None
    }
    declarator
      .flatMap(found => Option(ASTQueries.findInnermostDeclarator(found)))
      .flatMap(innermost => safeGetBinding(innermost.getName))
      .collect { case function: IFunction => function }
  }

  /** The return type a function's signature writes, as a call's signature writes it; `None` for a constructor, whose
    * signature returns `void`, for a template's deduced return type, and where CDT cannot name the type.
    */
  private def signatureReturnType(methodLike: MethodLike): Option[String] = {
    functionBinding(methodLike)
      .map(returnTypeOfBinding(methodLike, _))
      .getOrElse(redefinitionReturnType(methodLike))
  }

  /** The type of a function definition that CDT reports as an invalid redefinition, as its own declarator gives it. CDT
    * binds a function to its first definition in a unit and gives each further definition of it a problem binding
    * (`CPPVisitor.createBinding`), as where a header defines an inline stub of a function that a source file defines
    * again. Such a definition is named from its own declarator, its scope and its types, as the first one is from its
    * binding, so that it gets the same name where it is the same function. It is not named as the first definition is,
    * because CDT also reports as redefinitions functions that differ only in what its comparison leaves out (a vector
    * type, a template head's constraint). `None` for any other function.
    */
  private def redefinitionType(methodLike: IASTNode): Option[ICPPFunctionType] = {
    val declarator = methodLike match {
      case definition: IASTFunctionDefinition => Option(definition.getDeclarator)
      case declarator: IASTFunctionDeclarator => Option(declarator)
      case _                                  => None
    }
    declarator
      .filter(found => Option(ASTQueries.findInnermostDeclarator(found)).exists(inner => isRedefinition(inner.getName)))
      .flatMap(found => safeCdtCall(CPPVisitor.createType(found)))
      .collect { case tpe: ICPPFunctionType => tpe }
  }

  private def isRedefinition(name: IASTName): Boolean = safeGetBinding(name).exists {
    case problem: IProblemBinding => problem.getID == IProblemBinding.SEMANTIC_INVALID_REDEFINITION
    case _                        => false
  }

  /** The return type of a redefinition's signature, as its declarator gives it; `None` for a constructor, destructor or
    * conversion function, which declares none, and where CDT cannot name the type.
    */
  private def redefinitionReturnType(methodLike: MethodLike): Option[String] = {
    val specifier = methodLike match {
      case definition: IASTFunctionDefinition => Option(definition.getDeclSpecifier)
      case declarator: IASTFunctionDeclarator =>
        declarator.getParent match {
          case definition: IASTFunctionDefinition => Option(definition.getDeclSpecifier)
          case simple: IASTSimpleDeclaration      => Option(simple.getDeclSpecifier)
          case _                                  => None
        }
      case _ => None
    }
    val declaresNone = specifier.forall {
      case simple: IASTSimpleDeclSpecifier => simple.getType == IASTSimpleDeclSpecifier.t_unspecified
      case _                               => false
    }
    if (declaresNone) None
    else redefinitionType(methodLike).flatMap(tpe => safeCdtCall(tpe.getReturnType)).flatMap(signatureTypeName)
  }

  private def returnTypeOfBinding(methodLike: MethodLike, binding: IFunction): Option[String] = {
    Option(binding).filterNot(_.isInstanceOf[ICPPConstructor]).flatMap {
      case template: ICPPFunctionTemplate if hasDeducedReturnType(template) => None
      case _: ICPPMethod if isDestructor(methodLike)                        => None
      case function                                                         =>
        // a return CDT cannot resolve is `ANY` in every unit, as a call's signature writes it. A function template's
        // return is part of its signature ([defns.signature.templ]), so one CDT cannot write is written as declared
        safeCdtCall(function.getType.getReturnType).flatMap { returnType =>
          signatureTypeName(returnType).orElse(function match {
            case template: ICPPFunctionTemplate => declaredReturnTypeOf(template)
            case _                              => Option.when(isUnresolvedType(returnType))(Defines.Any)
          })
        }
    }
  }

  private def isDestructor(methodLike: IASTNode): Boolean =
    methodDeclarator(methodLike).exists(declarator => shortName(declarator).startsWith("~"))

  private def methodDeclarator(methodLike: IASTNode): Option[IASTFunctionDeclarator] = methodLike match {
    case definition: IASTFunctionDefinition => Option(definition.getDeclarator)
    case declarator: IASTFunctionDeclarator => Option(declarator)
    case _                                  => None
  }

  /** The return of a function template as its first declaration writes it, as its signature writes a return CDT cannot
    * write.
    */
  protected def declaredReturnTypeOf(function: IFunction): Option[String] = function match {
    case internal: ICPPInternalBinding =>
      val nodes = Option(internal.getDefinition).toSeq ++ Option(internal.getDeclarations).toSeq.flatten
      nodes.iterator
        .flatMap(node =>
          Iterator.iterate(node)(_.getParent).takeWhile(_ != null).take(4).collectFirst {
            case declarator: ICPPASTFunctionDeclarator => declarator
          }
        )
        .nextOption()
        .flatMap(declaredReturnType)
    case _ => None
  }

  private def declaredReturnType(declarator: IASTFunctionDeclarator): Option[String] = {
    val specifier = Option(ASTQueries.findOutermostDeclarator(declarator).getParent).collect {
      case declaration: IASTSimpleDeclaration => declaration.getDeclSpecifier
      case definition: IASTFunctionDefinition => definition.getDeclSpecifier
    }
    for {
      spec <- specifier.filterNot {
        case simple: IASTSimpleDeclSpecifier =>
          simple.getType == IASTSimpleDeclSpecifier.t_auto || simple.getType == IASTSimpleDeclSpecifier.t_decltype_auto
        case _ => false
      }
      text <- safeCdtCall(ASTStringUtil.getReturnTypeString(spec, declarator))
      name <- declaredSignatureTypeName(text)
    } yield name
  }

  /** The template head of a function template CDT gives no binding, as written (`<template<typename,enable_if<(N<9)>
    * .type*>>`), so that templates that differ only there keep different names; empty for any other declaration.
    */
  private def declaredTemplateHead(methodLike: IASTNode): String = {
    val declaration = methodDeclarator(methodLike).flatMap(declarator =>
      Option(ASTQueries.findOutermostDeclarator(declarator).getParent)
    )
    declaration.map(_.getParent) match {
      case Some(template: ICPPASTTemplateDeclaration) =>
        val parts = template.getTemplateParameters.toSeq.map(declaredTemplateParameter)
        // `template <>` declares an explicit specialization, which has no template head
        if (parts.nonEmpty && parts.forall(_.isDefined)) s"<template<${parts.flatten.mkString(",")}>>" else ""
      case _ => ""
    }
  }

  private def declaredTemplateParameter(parameter: ICPPASTTemplateParameter): Option[String] = {
    val pack = if (parameter.isParameterPack) "..." else ""
    parameter match {
      case _: ICPPASTSimpleTypeTemplateParameter         => Some(s"typename$pack")
      case nested: ICPPASTTemplatedTypeTemplateParameter =>
        val inner = nested.getTemplateParameters.toSeq.map(declaredTemplateParameter)
        Option.when(inner.forall(_.isDefined))(s"template<${inner.flatten.mkString(",")}>class$pack")
      case value: ICPPASTParameterDeclaration =>
        safeCdtCall(ASTStringUtil.getSignatureString(value.getDeclSpecifier, value.getDeclarator))
          .flatMap(declaredSignatureTypeName)
      case _ => None
    }
  }

  /** The qualified name of a C++ function CDT gives a ProblemBinding (an invalid redefinition, an unknown
    * specialization), from its declaration: the class or namespace it is declared in, as resolved where it resolves,
    * its written qualifier, which names an explicit specialization with its arguments
    * (`Matcher<std::string>::Matcher`), and a conversion function's written target type.
    */
  private def problemFunctionQualifiedName(declarator: IASTFunctionDeclarator): String = {
    val name     = declaredName(declarator)
    val lastName = name match {
      case qualified: ICPPASTQualifiedName => qualified.getLastName
      case other                           => other
    }
    val qualifier = name match {
      case qualified: ICPPASTQualifiedName => qualified.getQualifier.toSeq
      case _                               => Seq.empty
    }
    val enclosing = Iterator.iterate(declarator.getParent)(_.getParent).takeWhile(_ != null).collectFirst {
      case composite: ICPPASTCompositeTypeSpecifier => composite.getName
      case namespace: ICPPASTNamespaceDefinition    => namespace.getName
    }
    def bindingName(binding: IBinding): Option[String] = binding match {
      case classType: ICPPClassType =>
        specializationName(classType).orElse(Some(qualifiedNameSegments(classType).mkString(".")))
      case named: ICPPBinding => Some(qualifiedNameSegments(named).mkString("."))
      case _                  => None
    }
    // a member explicitly specialized for one instance (`template <> void A<char>::f()`) is named by that instance
    val explicitOwner = Option.when(declaresExplicitSpecialization(declarator))(()).flatMap { _ =>
      qualifier.lastOption.flatMap(last => safeCdtCall(last.resolveBinding())).collect {
        case classType: ICPPClassType =>
          classType
      }
    }
    val owner = explicitOwner
      .flatMap(signatureTypeName)
      .orElse(qualifier.lastOption.flatMap(last => safeCdtCall(last.resolveBinding()).flatMap(bindingName)))
      .orElse {
        // a qualifier that does not resolve, written out, from the enclosing scope
        val outer = enclosing.flatMap(scopeName => safeCdtCall(scopeName.resolveBinding())).flatMap(bindingName)
        val text  = qualifier.map(part => stripTemplateTags(replaceQualifiedNameSeparator(part.toString)))
        Option((outer.toSeq ++ text).filter(_.nonEmpty).mkString(".")).filter(_.nonEmpty)
      }
      .getOrElse("")
      .stripSuffix(".")
    val own = lastName match {
      case conversion: ICPPASTConversionName =>
        declaredSignatureTypeName(conversion.getTypeId.getRawSignature).getOrElse(Defines.Any)
      // an explicit specialization keeps its arguments as written
      case id: ICPPASTTemplateId if declaresExplicitSpecialization(declarator) =>
        stripTemplateTags(replaceOperator(StringUtils.normalizeSpace(ASTStringUtil.getSimpleName(id)))) +
          writtenArguments(id).getOrElse("")
      case other => stripTemplateTags(replaceOperator(StringUtils.normalizeSpace(ASTStringUtil.getSimpleName(other))))
    }
    if (owner.isEmpty) own else s"$owner.$own"
  }

  /** The parameter types a function's signature writes, from the function's type as CDT resolves it in this file (as a
    * call's signature writes them), one per declared parameter; empty where they cannot be matched to the declared
    * parameters.
    */
  private def signatureParameterTypes(func: IASTNode, count: Int): Seq[Option[String]] = {
    functionBinding(func)
      .flatMap(function => safeCdtCall(function.getType.getParameterTypes.toSeq))
      .orElse(redefinitionType(func).flatMap(tpe => safeCdtCall(tpe.getParameterTypes.toSeq)))
      .filter(_.size == count)
      .map(_.map(signatureTypeName))
      .getOrElse(Seq.empty)
  }

  /** The parameter types of a function as written, as a signature writes them where CDT cannot resolve them, one per
    * declared parameter; empty where they cannot be matched to the declared parameters.
    */
  protected def declaredParameterTypes(func: IASTNode, count: Int): Seq[Option[String]] = {
    val declarator = func match {
      case definition: IASTFunctionDefinition => Option(definition.getDeclarator)
      case declarator: IASTFunctionDeclarator => Option(declarator)
      case _                                  => None
    }
    val declarations = parameters(func)
    declarator
      .collect { case function: IASTFunctionDeclarator => function }
      .flatMap(function => safeCdtCall(ASTStringUtil.getParameterSignatureArray(function).toSeq))
      .filter(_.size == count)
      .map(_.zipWithIndex.map { case (text, index) =>
        declaredSignatureTypeName(declarations.lift(index).fold(text)(withAddressArguments(_, text)))
      })
      .getOrElse(Seq.empty)
  }

  /** The qualified name a C++ function's full name starts with. Template arguments are left out, as the members and
    * instances of a template share its METHOD, except where they make another function: an explicit specialization
    * (`C.is<0>`), a member of an explicit or partial specialization of a class template (`A<int>.f`, `A<T*>.f`), and a
    * member explicitly specialized for one instance (`template <> void A<char>::f()` is `A<char>.f`).
    * `explicitSpecialization` tells that `function` is declared as an explicit specialization, which CDT does not
    * always record on the binding. A function of an unnamed namespace is named in it (`<anonymous>.helper`), and a
    * member of a local class by the function the class is local to (`a().L.m`, as compilers write `a()::L::m`): each is
    * another function than one of the same name elsewhere. A conversion function is named by the type it converts to,
    * as a signature writes it, so that `operator ulong_t()` and `operator unsigned long()` are one name.
    */
  protected def functionQualifiedName(function: ICPPFunction, explicitSpecialization: Boolean = false): String = {
    val local = localScopePrefix(function)
    // a local class's member: its classes and its own name
    val segments = local.fold(qualifiedNameSegments(function)) { case (_, classes) =>
      qualifiedNameSegments(function).takeRight(classes + 1)
    }
    val conversion = Option.when(safeCdtCall(SemanticUtil.isConversionOperator(function)).contains(true))(())
    val path       = stripTemplateTags(
      replaceQualifiedNameSeparator(replaceOperator(conversion.fold(segments)(_ => segments.init).mkString(".")))
    )
    val qualified             = (local.map(_._1).toSeq ++ Seq(path).filter(_.nonEmpty)).mkString(".")
    val (ownerPart, namePart) = conversion match {
      case Some(_) => (qualified, conversionName(function))
      case None    =>
        val separator = qualified.lastIndexOf('.')
        (if (separator < 0) "" else qualified.substring(0, separator), qualified.substring(separator + 1))
    }
    val arguments = function match {
      case instance: ICPPTemplateInstance if explicitSpecialization || instance.isExplicitSpecialization =>
        signatureTemplateArguments(instance).orElse(writtenTemplateId(instance).flatMap(writtenArguments))
      case _ => None
    }
    val owner = specializedOwnerName(function, explicitSpecialization).getOrElse(ownerPart)
    s"${if (owner.isEmpty) "" else s"$owner."}$namePart${arguments.getOrElse("")}"
  }

  private val AnonymousNamespace = "<anonymous>"

  /** CDT's qualified name of a function, with `<anonymous>` for each unnamed namespace it is in, which CDT leaves out.
    * The owners are followed only as far as the qualified name goes: to the class of a local class's member.
    */
  private def qualifiedNameSegments(function: ICPPBinding): Seq[String] = {
    val named  = function.getQualifiedName.toSeq.filter(_.nonEmpty)
    val owners = Iterator
      .iterate(safeCdtCall(function.getOwner))(_.flatMap(owner => safeCdtCall(owner.getOwner)))
      .take(32)
      .takeWhile(_.exists(owner => owner.isInstanceOf[ICPPNamespace] || owner.isInstanceOf[ICPPClassType]))
      .flatten
      .toSeq
    // the number of named segments below each unnamed namespace
    val unnamed = owners.zipWithIndex.collect {
      case (namespace: ICPPNamespace, index) if Option(namespace.getName).forall(_.isEmpty) =>
        1 + owners.take(index).count(owner => Option(owner.getName).exists(_.nonEmpty))
    }
    if (unnamed.isEmpty || unnamed.exists(_ > named.size)) named
    else
      unnamed.sorted.foldLeft(named) { (segments, below) =>
        segments.patch(segments.size - below - (segments.size - named.size), Seq(AnonymousNamespace), 0)
      }
  }

  /** The type a conversion function converts to, as a signature writes it. */
  private def conversionName(function: ICPPFunction): String =
    safeCdtCall(function.getType.getReturnType)
      .flatMap(signatureTypeName)
      .getOrElse(cleanType(safeCdtCall(safeGetType(function.getType.getReturnType)).getOrElse(Defines.Any)))

  /** The function a member of a local class is local to, with its parameter types, as compilers write it (`a()` in
    * `a()::L::m`), and the number of the member's classes inside that function. CDT's qualified name of such a member
    * starts at the class. Under a definition CDT reports as a redefinition, whose binding is a problem, it starts at
    * that definition's own qualified name, which the prefix replaces, and the prefix is the definition's as its
    * declarator gives it. `None` for any other function.
    */
  private def localScopePrefix(function: ICPPFunction): Option[(String, Int)] =
    safeCdtCall(function.getOwner).collect { case owner: ICPPClassType => owner }.flatMap(localScope(_, 1))

  /** The function a class is local to, as `localScopePrefix` writes it, and the number of classes from `classType` up
    * to that function, counting `classType` as `depth`; `None` for a class not inside a function.
    */
  private def localScope(classType: ICPPClassType, depth: Int): Option[(String, Int)] = {
    def prefix(name: String, parameters: Seq[IType], varargs: Boolean): String = {
      val written =
        parameters.map(parameter => signatureTypeName(parameter).getOrElse(cleanType(safeGetType(parameter))))
      val dots = if (!varargs) "" else if (written.isEmpty) "..." else ",..."
      s"$name(${written.mkString(",")}$dots)"
    }
    def enclosing(binding: IBinding, depth: Int): Option[(String, Int)] =
      safeCdtCall(binding.getOwner) match {
        case Some(outer: ICPPFunction) =>
          val parameters = safeCdtCall(outer.getType.getParameterTypes.toSeq).getOrElse(Seq.empty)
          Some(
            (
              prefix(functionQualifiedName(outer), parameters, safeCdtCall(outer.getType.takesVarArgs).contains(true)),
              depth
            )
          )
        case Some(problem: IProblemBinding) if problem.getID == IProblemBinding.SEMANTIC_INVALID_REDEFINITION =>
          Option(problem.getASTNode)
            .flatMap(node =>
              Iterator.iterate(node)(_.getParent).takeWhile(_ != null).collectFirst {
                case declarator: IASTFunctionDeclarator => declarator
              }
            )
            .flatMap { declarator =>
              redefinitionType(declarator).map { tpe =>
                val parameters = safeCdtCall(tpe.getParameterTypes.toSeq).getOrElse(Seq.empty)
                (
                  prefix(
                    problemFunctionQualifiedName(declarator),
                    parameters,
                    safeCdtCall(tpe.takesVarArgs).contains(true)
                  ),
                  depth
                )
              }
            }
        case Some(owner: ICPPClassType) if depth < 16 => enclosing(owner, depth + 1)
        case _                                        => None
      }
    enclosing(classType, depth)
  }

  private val localClassNameCache = mutable.HashMap.empty[ICPPClassType, Option[String]]

  /** The full name of a C++ local class: the function it is local to, with its parameter types, then the classes from
    * the outermost one in that function down to it (`a().L`, `a().L.M`), as its members' full names start (`a().L.m`).
    * CDT's qualified name of a local class starts at the class, so that two local classes of one name in two functions
    * shared one name. Every use of the class is written with this name: its type decl and `<clinit>`, its variables,
    * temporaries, pointers, `this`, qualified uses (`L::M`) and the signatures it is a parameter of. Each name is
    * recorded so that `cleanType` leaves it as it is. `None` for a class that is not local to a function.
    */
  protected def localClassName(classType: ICPPClassType): Option[String] = classType match {
    // a template template parameter, a closure, an unnamed class and a type that depends on a template parameter
    // are not classes the function declares
    case _: (ICPPTemplateParameter | CPPClosureType | ICPPUnknownBinding) => None
    case _ if Option(classType.getName).forall(_.isEmpty)                 => None
    case _ if localClassNamesInProgress.contains(classType)               => None
    case _                                                                =>
      localClassNameCache.get(classType) match {
        case Some(known) => known
        case None        =>
          localClassNamesInProgress.add(classType)
          val name =
            try {
              localScope(classType, 1).map { case (prefix, classes) =>
                s"$prefix.${qualifiedNameSegments(classType).takeRight(classes).mkString(".")}"
              }
            } finally { localClassNamesInProgress.remove(classType) }
          name.foreach(registerLocalClassName)
          localClassNameCache.put(classType, name)
          name
      }
  }

  // a local class of a function whose parameters name it (an instance of a function template) is named by CDT's name
  // there, so that its name does not hold itself
  private val localClassNamesInProgress = mutable.HashSet.empty[ICPPClassType]

  /** CDT's qualified name of a type's binding, with a local class named by `localClassName`. */
  protected def typeQualifiedName(binding: ICPPBinding): String = binding match {
    case classType: ICPPClassType => localClassName(classType).getOrElse(binding.getQualifiedName.mkString("."))
    case _                        => binding.getQualifiedName.mkString(".")
  }

  /** The name of the class a member function is named by, where its members are other functions than the template's: a
    * class that is, or is made from, an explicit or a partial specialization of a class template, and the instance a
    * member is explicitly specialized for. `None` where the member is named as its template's.
    */
  protected def specializedOwnerName(
    function: ICPPFunction,
    explicitSpecialization: Boolean = false
  ): Option[String] = {
    safeCdtCall(function.getOwner).collect { case owner: ICPPClassType => owner }.flatMap { owner =>
      function match {
        case _: ICPPTemplateInstance                         => specializationName(owner)
        case _: ICPPSpecialization if explicitSpecialization => signatureTypeName(owner)
        case _                                               => specializationName(owner)
      }
    }
  }

  /** The name of `classType` as its members' full names write it, where it involves an explicit or a partial
    * specialization; `None` where its members are named as a template's.
    */
  private def specializationName(classType: ICPPClassType, depth: Int = 0): Option[String] = {
    if (depth > 16) None
    else
      classType match {
        case instance: ICPPTemplateInstance if instance.isExplicitSpecialization =>
          signatureTypeName(instance).orElse(writtenClassName(instance))
        case partial: ICPPClassTemplatePartialSpecialization => signatureTypeName(partial)
        case instance: ICPPTemplateInstance                  =>
          safeCdtCall(instance.getSpecializedBinding)
            .collect { case partial: ICPPClassTemplatePartialSpecialization =>
              partial
            }
            .flatMap(signatureTypeName)
        // an explicit specialization CDT does not record as one, as its arguments do not resolve (`M<Unknown>`)
        case written if writtenTemplateId(written).isDefined => writtenClassName(written)
        case nested                                          =>
          safeCdtCall(nested.getOwner).collect { case owner: ICPPClassType => owner }.flatMap { owner =>
            specializationName(owner, depth + 1).map(ownerName => s"$ownerName.${nested.getName}")
          }
      }
  }

  /** The template-id an explicit specialization is declared with (`field<std::string>`, `Matcher<std::string>`). */
  private def writtenTemplateId(binding: IBinding): Option[ICPPASTTemplateId] = binding match {
    case internal: ICPPInternalBinding =>
      val nodes = Option(internal.getDefinition).toSeq ++ Option(internal.getDeclarations).toSeq.flatten
      nodes.iterator
        .flatMap {
          case id: ICPPASTTemplateId                                            => Some(id)
          case name: IASTName if name.getParent.isInstanceOf[ICPPASTTemplateId] =>
            Some(name.getParent.asInstanceOf[ICPPASTTemplateId])
          case _ => None
        }
        .nextOption()
    case _ => None
  }

  /** A template-id's arguments as written, where CDT cannot render them (a type the file cannot resolve), so that the
    * specializations of one template keep different names.
    */
  private def writtenArguments(id: ICPPASTTemplateId): Option[String] = {
    val parts = id.getTemplateArguments.toSeq.map(argument => declaredSignatureTypeName(argument.getRawSignature))
    Option.when(parts.forall(_.isDefined))(parts.flatten.mkString("<", ",", ">"))
  }

  /** An explicitly specialized class's name with its arguments as written. */
  private def writtenClassName(classType: ICPPClassType): Option[String] =
    writtenTemplateId(classType).flatMap(writtenArguments).map { arguments =>
      (qualifiedNameSegments(classType).init :+ s"${classType.getName}$arguments").mkString(".")
    }

  /** Whether a function declarator declares an explicit specialization (`template <> ...`). */
  protected def declaresExplicitSpecialization(declarator: IASTDeclarator): Boolean = {
    // a function definition is a declaration too
    Option(ASTQueries.findOutermostDeclarator(declarator)).map(_.getParent) match {
      case Some(declaration: IASTDeclaration) => declaration.getParent.isInstanceOf[ICPPASTTemplateSpecialization]
      case _                                  => false
    }
  }

  private def shortNameForIASTName(node: IASTName): String = {
    node match {
      case c: ICPPASTConversionName =>
        val name = replaceOperator(ASTStringUtil.getSimpleName(c))
        if (name.contains(Defines.QualifiedNameSeparator)) {
          name.split(Defines.QualifiedNameSeparator).last
        } else {
          name
        }
      case otherName => ASTStringUtil.getSimpleName(otherName)
    }
  }

  private def fullNameForIASTDeclarator(decl: IASTDeclarator): String = {
    Try(ASTStringUtil.getQualifiedName(decl.getName)).getOrElse(nextClosureName())
  }

  private def fullNameForIASTIdExpression(id: IASTIdExpression): String = {
    Try(ASTStringUtil.getQualifiedName(id.getName)).getOrElse(nextClosureName())
  }

  private def fullNameForICPPASTQualifiedName(qfn: ICPPASTQualifiedName): String = {
    Try(ASTStringUtil.getQualifiedName(qfn)).getOrElse(nextClosureName())
  }

  private def fullNameForICPPASTAliasDeclaration(alias: ICPPASTAliasDeclaration): String = {
    ASTStringUtil.getQualifiedName(alias.getAlias)
  }

  private def fullNameForICPPASTLambdaExpression(): String = {
    val globalFullName = MetaDataPass.getGlobalNamespaceBlockFullName(Some(filename))
    val fullName       = scope.computeScopePath match {
      case ""    => ""
      case other => s".$other"
    }
    s"$globalFullName$fullName"
  }

  private def isCPPFunction(methodLike: MethodLike): Boolean = {
    methodLike.isInstanceOf[CPPASTFunctionDeclarator] || methodLike.isInstanceOf[CPPASTFunctionDefinition]
  }

  private def sanitizeMethodLikeFullName(
    name: String,
    fullName: String,
    signature: String,
    methodLike: MethodLike
  ): String = {
    fullName.stripSuffix(".") match {
      case f if methodLike.isInstanceOf[ICPPASTLambdaExpression] && (f.contains("[") || f.contains("{")) =>
        s"${X2CpgDefines.UnresolvedNamespace}.$name:$signature"
      case f if methodLike.isInstanceOf[ICPPASTLambdaExpression] && f.isEmpty =>
        s"$name:$signature"
      case f if methodLike.isInstanceOf[ICPPASTLambdaExpression] =>
        s"$f.$name:$signature"
      case f if isCPPFunction(methodLike) && (f.isEmpty || f == s"${X2CpgDefines.UnresolvedNamespace}.") =>
        s"${X2CpgDefines.UnresolvedNamespace}.$name:$signature"
      case f if isCPPFunction(methodLike) && f.contains("?") =>
        s"${StringUtils.normalizeSpace(f).takeWhile(_ != ':')}:$signature"
      case f if f.isEmpty || f == s"${X2CpgDefines.UnresolvedNamespace}." =>
        s"${X2CpgDefines.UnresolvedNamespace}.$name"
      case other if other.nonEmpty => other
      case _                       => s"${X2CpgDefines.UnresolvedNamespace}.$name"
    }
  }

  /** Whether a parameter is the `void` of `f(void)`, also written through a typedef of `void` (`f(VOID)`). */
  private def isVoidParameter(parameter: IASTParameterDeclaration): Boolean = {
    val declarator = parameter.getDeclarator
    val plain      = declarator.getPointerOperators.isEmpty && declarator.getNestedDeclarator == null &&
      !declarator.isInstanceOf[IASTArrayDeclarator] && !declarator.isInstanceOf[IASTFunctionDeclarator]
    plain && (parameter.getDeclSpecifier match {
      case simple: IASTSimpleDeclSpecifier => simple.getType == IASTSimpleDeclSpecifier.t_void
      case named: IASTNamedTypeSpecifier   =>
        safeGetBinding(named.getName).exists {
          case typedef: ITypedef =>
            safeCdtCall(SemanticUtil.getNestedType(typedef, SemanticUtil.TDEF | SemanticUtil.CVTYPE)).exists {
              case basic: IBasicType => basic.getKind == IBasicType.Kind.eVoid
              case _                 => false
            }
          case _ => false
        }
      case _ => false
    })
  }

  private def parameterListSignature(func: IASTNode): String = {
    val parameter = parameters(func) match {
      // `f(void)` declares no parameter in C++, as `f()` does
      case Seq(only: IASTParameterDeclaration)
          if func.isInstanceOf[ICPPASTFunctionDeclarator | ICPPASTFunctionDefinition] && isVoidParameter(only) =>
        Seq.empty
      case other => other
    }
    val own      = ownParameterTypes(func, parameter.size)
    val resolved = signatureParameterTypes(func, parameter.size)
    val declared = declaredParameterTypes(func, parameter.size)
    val elements = parameter.zipWithIndex.map {
      case (p: IASTParameterDeclaration, index) =>
        own
          .lift(index)
          .flatten
          .orElse(resolved.lift(index).flatten)
          .orElse(declared.lift(index).flatten)
          .getOrElse(typeForDeclSpecifier(p.getDeclSpecifier))
      case (other, _) => typeForDeclSpecifier(other)
    }
    val variadicString = variadicStringForFunction(func, parameter)
    s"(${elements.mkString(",")}$variadicString)"
  }

  /** `operatorTypedefParameterTypes` of a function declaration or definition. */
  private def ownParameterTypes(func: IASTNode, count: Int): Seq[Option[String]] = {
    val declarator = func match {
      case definition: IASTFunctionDefinition => Option(definition.getDeclarator)
      case declarator: IASTFunctionDeclarator => Option(declarator)
      case _                                  => None
    }
    val bound = functionBinding(func).flatMap(function => safeCdtCall(function.getType))
    declarator.map(operatorTypedefParameterTypes(_, bound, count)).getOrElse(Seq.empty)
  }

  private def shortNameForIASTDeclarator(declarator: IASTDeclarator): String = {
    safeGetBinding(declarator.getName).map(_.getName).getOrElse {
      if (
        (declarator.getName == null || ASTStringUtil.getSimpleName(declarator.getName).isEmpty)
        && declarator.getNestedDeclarator != null
      ) { shortName(declarator.getNestedDeclarator) }
      else { ASTStringUtil.getSimpleName(declarator.getName) }
    }
  }

  private def shortNameForIASTFunctionDefinition(definition: IASTFunctionDefinition): String = {
    if (
      ASTStringUtil.getSimpleName(definition.getDeclarator.getName).isEmpty
      && definition.getDeclarator.getNestedDeclarator != null
    ) {
      shortName(definition.getDeclarator.getNestedDeclarator)
    } else {
      shortName(definition.getDeclarator.getName)
    }
  }

  private def shortNameForCPPASTIdExpression(d: CPPASTIdExpression): String = {
    safeGetEvaluation(d) match {
      case Some(evalBinding: EvalBinding) =>
        evalBinding.getBinding match {
          case f: CPPFunction if f.getDeclarations != null =>
            f.getDeclarations.headOption.map(shortName).getOrElse(f.getName)
          case f: CPPFunction if f.getDefinition != null =>
            shortName(f.getDefinition)
          case other =>
            other.getName
        }
      case _ => shortName(d.getName)
    }
  }

  protected def bindsToConstructor(funcDef: IASTFunctionDefinition): Boolean = {
    safeGetBinding(funcDef.getDeclarator.getName) match {
      case Some(_: ICPPConstructor) => true
      case _                        => bindsToConstructor(funcDef.getDeclarator.getName)
    }

  }

  protected def bindsToConstructor(funcDecl: IASTFunctionDeclarator): Boolean = {
    safeGetBinding(funcDecl.getName) match {
      case Some(_: ICPPConstructor) => true
      case _                        => bindsToConstructor(funcDecl.getName)
    }
  }

  protected def bindsToConstructor(name: IASTName): Boolean = {
    val fullName_ = ASTStringUtil.getQualifiedName(name)
    val name_     = ASTStringUtil.getSimpleName(name)
    scope.computeScopePath.endsWith(s".$name_")
    || (scope.computeScopePath.nonEmpty && scope.computeScopePath == name_)
    || fullName_.startsWith(s"$name_::$name_")
  }

  private def fullNameFromBinding(node: IASTNode): Option[String] = {
    node match {
      case id: CPPASTIdExpression =>
        safeGetEvaluation(id) match {
          case Some(evalBinding: EvalBinding) =>
            evalBinding.getBinding match {
              case f: CPPFunction if f.getDeclarations != null =>
                Option(f.getDeclarations.headOption.map(decl => fullName(decl)).getOrElse(f.getName))
              case f: CPPFunction if f.getDefinition != null =>
                Option(fullName(f.getDefinition))
              case other =>
                Option(other.getName)
            }
          case _ => None
        }
      case declarator: CPPASTFunctionDeclarator =>
        safeGetBinding(declarator.getName) match {
          case Some(function: ICPPFunction) if declarator.getName.isInstanceOf[ICPPASTConversionName] =>
            val returnType = cleanType(safeCdtCall(safeGetType(function.getType.getReturnType)).getOrElse(Defines.Any))
            val fn         = if (function.isExternC) {
              cleanType(typeFor(declarator.getName.asInstanceOf[ICPPASTConversionName].getTypeId))
            } else {
              val name = functionQualifiedName(function, declaresExplicitSpecialization(declarator))
              s"$name:${signature(returnType, declarator)}"
            }
            Option(fn)
          case Some(constructor: ICPPConstructor) =>
            val fn = if (constructor.isExternC) {
              replaceOperator(constructor.getName)
            } else {
              val sig = signature(Defines.Void, declarator)
              s"${functionQualifiedName(constructor, declaresExplicitSpecialization(declarator))}:$sig"
            }
            Option(fn)
          case Some(function: ICPPFunction) =>
            // For plain extern "C" free functions, use just the unqualified name (C linkage,
            // no mangling). However, class methods inside extern "C" blocks (ICPPMethod) must
            // retain their qualified name and signature. Otherwise overloaded operators like
            // operator[](int) and operator[](const char*) collapse to the same fullName "[]".
            val fn = if (function.isExternC && !function.isInstanceOf[ICPPMethod]) {
              replaceOperator(function.getName)
            } else {
              val returnTpe = declarator.getParent match {
                case definition: ICPPASTFunctionDefinition if !bindsToConstructor(definition) => returnType(definition)
                case _ => safeCdtCall(safeGetType(function.getType.getReturnType)).getOrElse(Defines.Any)
              }
              val sig = signature(cleanType(returnTpe), declarator)
              s"${functionQualifiedName(function, declaresExplicitSpecialization(declarator))}:$sig"
            }
            Option(fn)
          case Some(x @ (_: ICPPField | _: CPPVariable)) =>
            val fullNameNoSig = replaceQualifiedNameSeparator(x.getQualifiedName.mkString("."))
            val fn            = if (x.isExternC) { x.getName }
            else {
              s"${stripTemplateTags(fullNameNoSig)}:${cleanType(safeCdtCall(safeGetType(x.getType)).getOrElse(Defines.Any))}"
            }
            Option(fn)
          case Some(_: IProblemBinding) =>
            val fullNameNoSig = problemFunctionQualifiedName(declarator)
            // a constructor or destructor is declared without a return type
            val specifier = declarator.getParent match {
              case definition: IASTFunctionDefinition => Option(definition.getDeclSpecifier)
              case simple: IASTSimpleDeclaration      => Option(simple.getDeclSpecifier)
              case _                                  => None
            }
            val isStructor = bindsToConstructor(declarator.getName) ||
              (!declaredName(declarator).getLastName.isInstanceOf[ICPPASTConversionName] && specifier.exists {
                case simple: IASTSimpleDeclSpecifier => simple.getType == IASTSimpleDeclSpecifier.t_unspecified
                case _                               => false
              })
            // a return type whose name does not resolve is `ANY`, as where the function's binding resolves
            val unresolvedReturn = specifier.exists {
              case named: IASTNamedTypeSpecifier =>
                safeGetBinding(named.getName).forall(_.isInstanceOf[IProblemBinding])
              case _ => false
            }
            val returnTpe =
              if (isStructor) Defines.Void
              // a template's return is part of its signature
              else if (unresolvedReturn && declaredTemplateHead(declarator).isEmpty) Defines.Any
              else if (unresolvedReturn) declaredReturnType(declarator).getOrElse(Defines.Any)
              else {
                declarator.getParent match {
                  case definition: ICPPASTFunctionDefinition => returnType(definition)
                  case _                                     => returnType(declarator)
                }
              }
            val signature_ = signature(returnTpe, declarator)
            if (fullNameNoSig.isEmpty) { Option(s"${X2CpgDefines.UnresolvedNamespace}:$signature_") }
            else { Option(s"$fullNameNoSig:$signature_") }
          case _ => None
        }
      case declarator: CASTFunctionDeclarator =>
        safeGetBinding(declarator.getName) match {
          case Some(cVariable: CVariable)     => Option(cVariable.getName)
          case Some(cppVariable: CPPVariable) => Option(cppVariable.getName)
          case _                              => Option(declaredName(declarator).toString)
        }
      case definition: ICPPASTFunctionDefinition =>
        Some(fullName(definition.getDeclarator))
      case typeSpecifier: CPPASTNamedTypeSpecifier if typeSpecifier.isFriend =>
        safeGetBinding(typeSpecifier.getName) match {
          case Some(b: ICPPBinding) if b.getName.nonEmpty => Option(s"${scope.computeScopePath}.${b.getName}")
          case _                                          => None
        }
      case typeSpecifier: IASTNamedTypeSpecifier =>
        safeGetBinding(typeSpecifier.getName) match {
          case Some(b: ICPPBinding) if b.getName.nonEmpty => Option(typeQualifiedName(b))
          case _                                          => None
        }
      case namespace: ICPPASTNamespaceDefinition =>
        safeGetBinding(namespace.getName) match {
          case Some(b: ICPPBinding) if b.getName.nonEmpty => Option(typeQualifiedName(b))
          case _                                          => None
        }
      case compType: IASTCompositeTypeSpecifier =>
        safeGetBinding(compType.getName) match {
          case Some(b: ICPPBinding) if b.getName.nonEmpty => Option(typeQualifiedName(b))
          case _                                          => None
        }
      case enumSpecifier: IASTEnumerationSpecifier =>
        safeGetBinding(enumSpecifier.getName) match {
          case Some(b: ICPPBinding) if b.getName.nonEmpty => Option(typeQualifiedName(b))
          case _                                          => None
        }
      case e: IASTElaboratedTypeSpecifier =>
        safeGetBinding(e.getName) match {
          case Some(b: ICPPBinding) if b.getName.nonEmpty => Option(typeQualifiedName(b))
          case _                                          => None
        }
      case e: IASTDeclarator =>
        safeGetBinding(e.getName) match {
          case Some(b: ICPPBinding) if b.getName.nonEmpty => Option(typeQualifiedName(b))
          case _                                          => None
        }
      case e: ICPPASTAliasDeclaration =>
        safeGetBinding(e.getAlias) match {
          case Some(b: ICPPBinding) if b.getName.nonEmpty => Option(typeQualifiedName(b))
          case _                                          => None
        }
      case _ => None
    }
  }

  private def fullNameForICPPASTNamespaceDefinition(namespace: ICPPASTNamespaceDefinition): String = {
    val name = shortName(namespace)
    s"${scope.computeScopePath}.$name"
  }

  private def fullNameForIASTCompositeTypeSpecifier(compositeTypeSpecifier: IASTCompositeTypeSpecifier): String = {
    val name = shortName(compositeTypeSpecifier)
    if (name.nonEmpty) {
      s"${scope.computeScopePath}.$name"
    } else {
      val name = compositeTypeSpecifier.getParent match {
        case decl: IASTSimpleDeclaration =>
          decl.getDeclarators.headOption
            .map(shortName)
            .getOrElse(scopeLocalUniqueName("type"))
        case _ => scopeLocalUniqueName("type")
      }
      s"${scope.computeScopePath}.$name"
    }
  }

  private def fullNameForIASTEnumerationSpecifier(enumerationSpecifier: IASTEnumerationSpecifier): String = {
    val name = shortName(enumerationSpecifier)
    s"${scope.computeScopePath}.$name"
  }

  private def fullNameForIASTElaboratedTypeSpecifier(elaboratedTypeSpecifier: IASTElaboratedTypeSpecifier): String = {
    val name = shortName(elaboratedTypeSpecifier)
    s"${scope.computeScopePath}.$name"
  }

  private def fullNameForIASTFunctionDeclarator(functionDeclarator: IASTFunctionDeclarator): String = {
    Try(ASTStringUtil.getQualifiedName(declaredName(functionDeclarator))).getOrElse(nextClosureName())
  }

  private def fullNameForIASTFunctionDefinition(functionDefinition: IASTFunctionDefinition): String = {
    Try(ASTStringUtil.getQualifiedName(declaredName(functionDefinition.getDeclarator))).getOrElse(nextClosureName())
  }

  /** The name a declarator declares, which is the name of its innermost declarator.
    *
    * A function declarator's own name is empty when the function's name is in parentheses, as in `void (f)(int)`
    * (written so that a function-like macro `f` does not expand), or when the function returns a function pointer, as
    * in `void (*f(int))(char)`. The name is then the one of the declarator nested in it.
    */
  private def declaredName(declarator: IASTDeclarator): IASTName = {
    ASTQueries.findInnermostDeclarator(declarator).getName
  }

  private def fullNameForIASTNamedTypeSpecifier(typeSpecifier: IASTNamedTypeSpecifier): String = {
    typeSpecifier match {
      case typeSpecifier: CPPASTNamedTypeSpecifier if typeSpecifier.isFriend =>
        s"${scope.computeScopePath}.${typeSpecifier.getName}"
      case _ =>
        Try(ASTStringUtil.getQualifiedName(typeSpecifier.getName)).getOrElse(shortName(typeSpecifier))
    }

  }

}
