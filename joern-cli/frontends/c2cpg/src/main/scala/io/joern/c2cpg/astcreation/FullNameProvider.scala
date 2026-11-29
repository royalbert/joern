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
import org.eclipse.cdt.internal.core.dom.parser.cpp.semantics.{EvalBinding, SemanticUtil}
import org.eclipse.cdt.internal.core.model.ASTStringUtil

import scala.annotation.tailrec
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
    val head       = functionBinding(methodLike).map(templateHeadSuffix).getOrElse("")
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
    functionBinding(methodLike).filterNot(_.isInstanceOf[ICPPConstructor]).flatMap {
      case template: ICPPFunctionTemplate if hasDeducedReturnType(template) => None
      case function => safeCdtCall(function.getType.getReturnType).flatMap(signatureTypeName)
    }
  }

  /** The parameter types a function's signature writes, from the function's type as CDT resolves it in this file (as a
    * call's signature writes them), one per declared parameter; empty where they cannot be matched to the declared
    * parameters.
    */
  private def signatureParameterTypes(func: IASTNode, count: Int): Seq[Option[String]] = {
    functionBinding(func)
      .flatMap(function => safeCdtCall(function.getType.getParameterTypes.toSeq))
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
    * always record on the binding.
    */
  protected def functionQualifiedName(function: ICPPFunction, explicitSpecialization: Boolean = false): String = {
    val templateName = stripTemplateTags(
      replaceQualifiedNameSeparator(replaceOperator(function.getQualifiedName.mkString(".")))
    )
    val arguments = function match {
      case instance: ICPPTemplateInstance if explicitSpecialization || instance.isExplicitSpecialization =>
        signatureTemplateArguments(instance)
      case _ => None
    }
    specializedOwnerName(function, explicitSpecialization) match {
      case None if arguments.isEmpty => templateName
      case owner                     =>
        val separator = templateName.lastIndexOf('.')
        val ownerName = owner.getOrElse(if (separator < 0) "" else templateName.substring(0, separator))
        val name      = templateName.substring(separator + 1)
        s"${if (ownerName.isEmpty) "" else s"$ownerName."}$name${arguments.getOrElse("")}"
    }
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
        case instance: ICPPTemplateInstance if instance.isExplicitSpecialization => signatureTypeName(instance)
        case partial: ICPPClassTemplatePartialSpecialization                     => signatureTypeName(partial)
        case instance: ICPPTemplateInstance                                      =>
          safeCdtCall(instance.getSpecializedBinding)
            .collect { case partial: ICPPClassTemplatePartialSpecialization =>
              partial
            }
            .flatMap(signatureTypeName)
        case nested =>
          safeCdtCall(nested.getOwner).collect { case owner: ICPPClassType => owner }.flatMap { owner =>
            specializationName(owner, depth + 1).map(ownerName => s"$ownerName.${nested.getName}")
          }
      }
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
            val tpe        = cleanType(typeFor(declarator.getName.asInstanceOf[ICPPASTConversionName].getTypeId))
            val returnType = cleanType(safeCdtCall(safeGetType(function.getType.getReturnType)).getOrElse(Defines.Any))
            val fullNameNoSig = specializedOwnerName(function, declaresExplicitSpecialization(declarator)).getOrElse(
              stripTemplateTags(
                replaceQualifiedNameSeparator(
                  function.getQualifiedName.takeWhile(!_.startsWith("operator ")).mkString(".")
                )
              )
            )
            val fn = if (function.isExternC) { tpe }
            else { s"$fullNameNoSig.$tpe:${signature(returnType, declarator)}" }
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
          case Some(_: IProblemBinding) if bindsToConstructor(declarator.getName) =>
            val fullNameNoSig = replaceQualifiedNameSeparator(
              replaceOperator(ASTStringUtil.getQualifiedName(declarator.getName))
            )
            val sig = signature(Defines.Void, declarator)
            val fn  = s"${stripTemplateTags(fullNameNoSig)}:$sig"
            Option(fn)
          case Some(_: IProblemBinding) =>
            val fullNameNoSig = replaceOperator(ASTStringUtil.getQualifiedName(declarator.getName))
            val fixedFullName = replaceQualifiedNameSeparator(fullNameNoSig)
            val returnTpe     = declarator.getParent match {
              case definition: ICPPASTFunctionDefinition if !bindsToConstructor(definition) => returnType(definition)
              case _                                                                        => returnType(declarator)
            }
            val signature_ = signature(returnTpe, declarator)
            if (fixedFullName.isEmpty) { Option(s"${X2CpgDefines.UnresolvedNamespace}:$signature_") }
            else { Option(s"${stripTemplateTags(fixedFullName)}:$signature_") }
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
          case Some(b: ICPPBinding) if b.getName.nonEmpty => Option(b.getQualifiedName.mkString("."))
          case _                                          => None
        }
      case namespace: ICPPASTNamespaceDefinition =>
        safeGetBinding(namespace.getName) match {
          case Some(b: ICPPBinding) if b.getName.nonEmpty => Option(b.getQualifiedName.mkString("."))
          case _                                          => None
        }
      case compType: IASTCompositeTypeSpecifier =>
        safeGetBinding(compType.getName) match {
          case Some(b: ICPPBinding) if b.getName.nonEmpty => Option(b.getQualifiedName.mkString("."))
          case _                                          => None
        }
      case enumSpecifier: IASTEnumerationSpecifier =>
        safeGetBinding(enumSpecifier.getName) match {
          case Some(b: ICPPBinding) if b.getName.nonEmpty => Option(b.getQualifiedName.mkString("."))
          case _                                          => None
        }
      case e: IASTElaboratedTypeSpecifier =>
        safeGetBinding(e.getName) match {
          case Some(b: ICPPBinding) if b.getName.nonEmpty => Option(b.getQualifiedName.mkString("."))
          case _                                          => None
        }
      case e: IASTDeclarator =>
        safeGetBinding(e.getName) match {
          case Some(b: ICPPBinding) if b.getName.nonEmpty => Option(b.getQualifiedName.mkString("."))
          case _                                          => None
        }
      case e: ICPPASTAliasDeclaration =>
        safeGetBinding(e.getAlias) match {
          case Some(b: ICPPBinding) if b.getName.nonEmpty => Option(b.getQualifiedName.mkString("."))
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
