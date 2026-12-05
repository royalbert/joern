package io.joern.c2cpg.astcreation

import org.apache.commons.lang3.StringUtils
import org.eclipse.cdt.core.dom.ast.*
import org.eclipse.cdt.core.dom.ast.c.ICQualifierType
import org.eclipse.cdt.core.dom.ast.cpp.*
import org.eclipse.cdt.core.dom.ast.gnu.c.ICASTKnRFunctionDeclarator
import org.eclipse.cdt.internal.core.dom.parser.c.ICInternalBinding
import org.eclipse.cdt.internal.core.dom.parser.cpp.*
import org.eclipse.cdt.internal.core.dom.parser.cpp.semantics.*
import org.eclipse.cdt.internal.core.model.ASTStringUtil

import scala.annotation.nowarn
import scala.annotation.tailrec
import scala.collection.mutable
import scala.util.Try

object TypeNameProvider {

  private type TypeLike = IASTEnumerationSpecifier | ICPPASTNamespaceDefinition | IASTCompositeTypeSpecifier |
    IASTElaboratedTypeSpecifier

}

trait TypeNameProvider { this: AstCreator =>

  import FullNameProvider.*
  import TypeNameProvider.TypeLike

  // Sadly, there is no predefined List / Enum of this within Eclipse CDT:
  private val ReservedKeywordsAtTypes: List[String] =
    List(
      "auto",
      "class",
      "const",
      "constexpr",
      "enum",
      "extern",
      "inline",
      "interface",
      "restrict",
      "static",
      "struct",
      "typedef",
      "virtual"
    )

  private val ReservedKeywordsAtTypesPatterns: List[(String, String)] =
    ReservedKeywordsAtTypes.map(keyword => (s"$keyword ", s" $keyword "))

  private val ReservedKeywordsAtTypesSet: Set[String] = ReservedKeywordsAtTypes.toSet

  /** The declarator at `index` of `declaration`, if there is one.
    *
    * `ICPPASTStructuredBindingDeclaration` extends `IASTSimpleDeclaration` but carries no declarators at all; the bound
    * names live in `getNames`. Being an `IASTSimpleDeclaration` therefore does not guarantee a declarator at `index`.
    */
  private def declaratorAt(declaration: IASTSimpleDeclaration, index: Int): Option[IASTDeclarator] =
    declaration.getDeclarators.lift(index)

  /** The declarator at `index` of the declaration `node` is part of, if there is one. */
  private def parentDeclaratorAt(node: IASTNode, index: Int): Option[IASTDeclarator] =
    node.getParent match {
      case declaration: IASTSimpleDeclaration => declaratorAt(declaration, index)
      case _                                  => None
    }

  protected def typeForDeclSpecifier(spec: IASTNode, index: Int = 0): String = {
    val tpeString = spec match {
      case s: IASTSimpleDeclSpecifier if s.getParent.isInstanceOf[IASTParameterDeclaration] =>
        val parentDecl = s.getParent.asInstanceOf[IASTParameterDeclaration].getDeclarator
        pointersAsString(s, parentDecl)
      case s: IASTSimpleDeclSpecifier if s.getParent.isInstanceOf[IASTFunctionDefinition] =>
        val parentDecl = s.getParent.asInstanceOf[IASTFunctionDefinition].getDeclarator
        BasicTypeNames
          .forSimpleDeclSpecifier(s)
          .map(name => name + pointerAndArraySuffix(parentDecl))
          .getOrElse(ASTStringUtil.getReturnTypeString(s, parentDecl))
      case s: IASTSimpleDeclaration if s.getParent.isInstanceOf[ICASTKnRFunctionDeclarator] =>
        declaratorAt(s, index) match {
          case Some(decl) => pointersAsString(s.getDeclSpecifier, decl)
          case None       => Defines.Any
        }
      case s: IASTSimpleDeclSpecifier =>
        parentDeclaratorAt(s, index) match {
          case Some(parentDecl) => pointersAsString(s, parentDecl)
          case None             => ASTStringUtil.getReturnTypeString(s, null)
        }
      case s: IASTNamedTypeSpecifier if s.getParent.isInstanceOf[IASTParameterDeclaration] =>
        val parentDecl = s.getParent.asInstanceOf[IASTParameterDeclaration].getDeclarator
        pointersAsString(s, parentDecl)
      case s: IASTNamedTypeSpecifier =>
        parentDeclaratorAt(s, index) match {
          case Some(parentDecl) => pointersAsString(s, parentDecl)
          case None             => ASTStringUtil.getSimpleName(s.getName)
        }
      case s: IASTCompositeTypeSpecifier =>
        parentDeclaratorAt(s, index) match {
          case Some(parentDecl) => pointersAsString(s, parentDecl)
          case None             => ASTStringUtil.getSimpleName(s.getName)
        }
      case s: IASTEnumerationSpecifier =>
        parentDeclaratorAt(s, index) match {
          case Some(parentDecl) => pointersAsString(s, parentDecl)
          case None             => ASTStringUtil.getSimpleName(s.getName)
        }
      case s: IASTElaboratedTypeSpecifier if s.getParent.isInstanceOf[IASTParameterDeclaration] =>
        val parentDecl = s.getParent.asInstanceOf[IASTParameterDeclaration].getDeclarator
        pointersAsString(s, parentDecl)
      case s: IASTElaboratedTypeSpecifier =>
        parentDeclaratorAt(s, index) match {
          case Some(parentDecl) => pointersAsString(s, parentDecl)
          case None             => ASTStringUtil.getSignatureString(s, null)
        }
      // TODO: handle other types of IASTDeclSpecifier
      case _ => Defines.Any
    }
    if (tpeString.isEmpty) Defines.Any else cleanType(tpeString)
  }

  /** The full names `localClassName` has given local classes in this file, which `cleanType` leaves as they are. */
  private val localClassFullNames = mutable.LinkedHashSet.empty[String]

  protected def registerLocalClassName(name: String): Unit = localClassFullNames.add(name)

  /** Normalizes a type name. A local class's full name in it (`f(const char*).L`) is kept as it is: it holds a
    * parameter list as a signature writes it, which the normalization would rewrite (`f(constchar*).L`).
    */
  protected def cleanType(rawType: String): String = {
    if (rawType == Defines.Any) return rawType
    val locals = localClassFullNames.iterator.filter(rawType.contains).toList.sortBy(-_.length)
    if (locals.isEmpty) { cleanTypeText(rawType) }
    else {
      val masks  = locals.zipWithIndex.map { case (name, index) => name -> s"__c2cpgLocalClass${index}__" }
      val masked = masks.foldLeft(rawType) { case (text, (name, mask)) => text.replace(name, mask) }
      masks.foldLeft(cleanTypeText(masked)) { case (text, (name, mask)) => text.replace(mask, name) }
    }
  }

  private def cleanTypeText(rawType: String): String = {
    val normalizedTpe = BasicTypeNames.normalize(StringUtils.normalizeSpace(rawType.stripSuffix(" ()")))
    val tpe           =
      if (!ReservedKeywordsAtTypesSet.exists(normalizedTpe.contains)) normalizedTpe
      else
        ReservedKeywordsAtTypesPatterns.foldLeft(normalizedTpe) { case (cur, (prefix, infix)) =>
          if (cur.startsWith(prefix) || cur.contains(infix)) cur.replace(infix, " ").stripPrefix(prefix)
          else cur
        }
    stripTemplateTags(replaceWhitespaceAfterKeyword(tpe)) match {
      // Empty or problematic types
      case ""                                                                           => Defines.Any
      case tpe if tpe.contains("?")                                                     => Defines.Any
      case tpe if tpe.contains("#")                                                     => Defines.Any
      case tpe if tpe.contains("::{") || tpe.contains("}::")                            => Defines.Any
      case tpe if (tpe.contains("{") || tpe.contains("}")) && !isThisLambdaCapture(tpe) => Defines.Any
      case tpe if tpe.contains("org.eclipse.cdt")                                       => Defines.Any
      // A C++ type name cannot begin with a digit; a leading digit means this is CDT's
      // serialised evaluation signature, not a type.
      case tpe if tpe.headOption.exists(_.isDigit) => Defines.Any
      // Special patterns with specific handling
      case tpe if tpe.startsWith("[") && tpe.endsWith("]")       => Defines.Array
      case tpe if isThisLambdaCapture(tpe) || tpe.contains("->") => Defines.Function
      case tpe if tpe.contains("( ") => applyQualifiedNameSeparator(tpe.substring(0, tpe.indexOf("( ")))
      // Default case
      case typeStr => applyQualifiedNameSeparator(typeStr)
    }
  }

  protected def safeGetType(tpe: IType): String = {
    // In case of unresolved includes etc. this may fail throwing an unrecoverable exception
    safeCdtCall(safeGetTypeInternal(tpe)).getOrElse(Defines.Any)
  }

  protected def safeGetExpressionType(expr: IASTExpression): String = {
    // In case of unresolved includes etc. this may fail throwing an unrecoverable exception
    safeCdtCall(safeGetType(expr.getExpressionType)).getOrElse(Defines.Any)
  }

  private def safeGetTypeInternal(tpe: IType): String = withLocalClassName(tpe, safeGetTypeText(tpe))

  /** `rendered`, a type name of `tpe`, with the local class `tpe` is built on (through pointers, references, arrays and
    * qualifiers) named by its full name: CDT writes a local class by its own name only.
    */
  protected def withLocalClassName(tpe: IType, rendered: String): String = {
    @tailrec
    def base(of: IType): IType = of match {
      case pointer: IPointerType        => base(pointer.getType)
      case array: IArrayType            => base(array.getType)
      case reference: ICPPReferenceType => base(reference.getType)
      case qualified: IQualifierType    => base(qualified.getType)
      case other                        => other
    }
    safeCdtCall(base(tpe))
      .collect { case classType: ICPPClassType => classType }
      .flatMap { classType =>
        localClassName(classType).map { name =>
          val cdtName = classType.getQualifiedName.mkString(".")
          if (rendered.startsWith(name) || !rendered.startsWith(cdtName)) rendered
          else s"$name${rendered.substring(cdtName.length)}"
        }
      }
      .getOrElse(rendered)
  }

  /** A type name without its declarator part (`*`, `&`, `[2]`), and a local class's full name kept whole. */
  protected def typeNameWithoutDeclarator(tpe: String): String =
    localClassFullNames.filter(tpe.startsWith).maxByOption(_.length) match {
      case Some(local) => local + tpe.substring(local.length).takeWhile(isValidFullNameChar)
      case None        => tpe.takeWhile(isValidFullNameChar)
    }

  private def safeGetTypeText(tpe: IType): String = {
    val tpeString = tpe match {
      case _: CPPClosureType                       => Defines.Function
      case templateType: ICPPTemplateTypeParameter => templateType.getName
      case cppPackType: ICPPParameterPackType      =>
        cppPackType.getType match {
          case templateType: ICPPTemplateTypeParameter                 => templateType.getName
          case refType: ICPPReferenceType if refType.isRValueReference => safeGetType(refType.getType) + "&&"
          case refType: ICPPReferenceType                              => safeGetType(refType.getType)
          case other => Try(ASTTypeUtil.getType(other)).getOrElse(Defines.Any)
        }
      case _ =>
        // In case of unresolved includes etc. this may fail throwing an unrecoverable exception
        Try(renderedTypeName(tpe)).getOrElse(Defines.Any)
    }
    cleanType(tpeString)
  }

  /** The name of `tpe` from its kind and modifiers where possible, else the string CDT renders for it. */
  private def renderedTypeName(tpe: IType): String = {
    BasicTypeNames.renderBasic(tpe).getOrElse {
      ASTTypeUtil.getType(tpe)
    }
  }

  protected def variadicStringForFunction(
    func: IFunctionType | IASTNode,
    parameter: Seq[IASTNode] = Seq.empty
  ): String = {
    val takesVarArgs = func match {
      case tpe: IFunctionType => tpe.takesVarArgs()
      case func: IASTNode     => isVariadic(func) || parameter.lastOption.exists(paramIsVariadic)
    }
    // See: https://en.cppreference.com/w/cpp/language/variadic_arguments
    // `...` and `,...` are the same but `...` is deprecated since C++26 so we settle for the newer one
    if (takesVarArgs) { ",..." }
    else { "" }

  }

  protected def functionInstanceToSignature(function: ICPPFunctionInstance, tpe: IFunctionType): String = {
    safeCdtCall(function.getSpecializedBinding) match {
      case Some(binding: ICPPFunctionTemplate) => templateCallSignature(binding, tpe)
      case _                                   => functionTypeToSignature(tpe)
    }
  }

  /** The signature of a call of an instance of `template`, whose type at the call is `tpe`, named as the template's
    * METHOD: its parameter types and return as the template declares them (a deduced return as the call has it).
    */
  protected def templateCallSignature(template: ICPPFunctionTemplate, tpe: IFunctionType): String = {
    val returnType =
      if (hasDeducedReturnType(template)) cleanType(safeGetType(tpe.getReturnType))
      else
        safeCdtCall(template.getType.getReturnType)
          .map(tpe => signatureTypeName(tpe).orElse(declaredReturnTypeOf(template)).getOrElse(signatureType(tpe)))
          .getOrElse(Defines.Any)
    val parameterTypes =
      safeCdtCall(template.getType.getParameterTypes.toSeq).getOrElse(Seq.empty).map(signatureType)
    val variadicString = variadicStringForFunction(tpe)
    StringUtils.normalizeSpace(s"$returnType(${parameterTypes.mkString(",")}$variadicString)")
  }

  protected def functionTypeToSignature(tpe: IFunctionType): String = {
    val returnType     = signatureType(tpe.getReturnType)
    val parameterTypes = tpe.getParameterTypes.map(signatureType)
    val variadicString = variadicStringForFunction(tpe)
    StringUtils.normalizeSpace(s"$returnType(${parameterTypes.mkString(",")}$variadicString)")
  }

  /** Whether a function template declares its return type as `auto` or `decltype(auto)` without a trailing return type.
    * CDT deduces such a type from the template's body, which it may not understand, and the deduced type of an instance
    * may differ, so a signature does not name it.
    */
  protected def hasDeducedReturnType(function: ICPPFunctionTemplate): Boolean = {
    function match {
      case internal: ICPPInternalBinding =>
        val nodes = Option(internal.getDefinition).toSeq ++ Option(internal.getDeclarations).toSeq.flatten
        nodes.flatMap(enclosingFunctionDeclarator).exists { declarator =>
          val specifier = declarator.getParent match {
            case definition: IASTFunctionDefinition => Option(definition.getDeclSpecifier)
            case simple: IASTSimpleDeclaration      => Option(simple.getDeclSpecifier)
            case _                                  => None
          }
          val placeholder = specifier.exists {
            case simple: IASTSimpleDeclSpecifier =>
              simple.getType == IASTSimpleDeclSpecifier.t_auto ||
              simple.getType == IASTSimpleDeclSpecifier.t_decltype_auto
            case _ => false
          }
          val trailing = declarator match {
            case cpp: ICPPASTFunctionDeclarator => cpp.getTrailingReturnType != null
            case _                              => false
          }
          placeholder && !trailing
        }
      case _ => false
    }
  }

  private def enclosingFunctionDeclarator(node: IASTNode): Option[IASTFunctionDeclarator] = {
    Iterator.iterate(node)(_.getParent).takeWhile(_ != null).take(8).collectFirst {
      case declarator: IASTFunctionDeclarator if !declarator.getParent.isInstanceOf[IASTDeclarator] => declarator
    }
  }

  /** A constructor's signature, as its METHOD's signature writes it: `void` and its parameter types. */
  protected def constructorTypeToSignature(tpe: IFunctionType): String = {
    val parameterTypes = tpe.getParameterTypes.map(signatureType)
    StringUtils.normalizeSpace(s"${Defines.Void}(${parameterTypes.mkString(",")}${variadicStringForFunction(tpe)})")
  }

  private def signatureType(tpe: IType): String = signatureTypeName(tpe).getOrElse(cleanType(safeGetType(tpe)))

  /** Whether a type, or a part of it, is one CDT could not resolve (an unknown name). */
  protected def isUnresolvedType(tpe: IType): Boolean = {
    def unresolved(part: IType, depth: Int): Boolean = depth < 16 && (part match {
      case _: ISemanticProblem            => true
      case typedef: ITypedef              => unresolved(typedef.getType, depth + 1)
      case qualified: IQualifierType      => unresolved(qualified.getType, depth + 1)
      case pointer: IPointerType          => unresolved(pointer.getType, depth + 1)
      case reference: ICPPReferenceType   => unresolved(reference.getType, depth + 1)
      case array: IArrayType              => unresolved(array.getType, depth + 1)
      case instance: ICPPTemplateInstance =>
        safeCdtCall(instance.getTemplateArguments.toSeq)
          .getOrElse(Seq.empty)
          .exists(argument => argument.isTypeValue && unresolved(argument.getTypeValue, depth + 1))
      case _ => false
    })
    safeCdtCall(unresolved(tpe, 0)).getOrElse(false)
  }

  /** A type as a function's signature, and so a C++ function's full name, writes it, so that two functions get two
    * names and one function one: each typedef replaced by the type it names, template arguments and the qualifiers
    * below the top level kept (`f(const void*)` and `f(void*)`, `f(Box<int>*)` and `f(Box<float>*)` are different
    * functions), and the type's own cv-qualifiers left out, as they are not part of a function's type ([dcl.fct]/5:
    * `f(int* const)` and `f(int*)` are one). A typedef of an anonymous struct, union or enum keeps its name, the only
    * name its type has. `None` where CDT cannot name a part of the type.
    */
  protected def signatureTypeName(tpe: IType): Option[String] =
    safeCdtCall(renderedSignatureType(tpe, "", NoQualifiers, top = true, depth = 0)).flatten.filter(_.nonEmpty)

  /** A parameter type as written (CDT's text for it), as a signature writes it, for a type CDT cannot resolve: the
    * spelling a file that resolves it gives (`std.vector<unsigned char>&` for `std::vector<unsigned char>& a`), as far
    * as the text tells, with the parameter's own cv-qualifiers left out. `None` where the text names no type.
    */
  protected def declaredSignatureTypeName(text: String): Option[String] = {
    val words      = compactTypeText(BasicTypeNames.normalize(withoutDefaultArgument(text))).split(' ').toSeq
    val typeText   = joinedTypeParts(words.filterNot(ElaboratedKeywords.contains))
    val withoutOwn =
      if (!typeText.exists("*&([".contains(_))) {
        joinedTypeParts(typeText.split(' ').toSeq.filterNot(word => word == "const" || word == "volatile"))
      } else {
        // the qualifiers that end the text after the last pointer are the parameter's own
        val last = typeText.lastIndexOf('*')
        if (last >= 0 && !typeText.substring(last).exists("&)]".contains(_))) {
          typeText.replaceAll("(\\s*\\b(const|volatile|restrict)\\b)+$", "")
        } else typeText
      }
    Option(withoutOwn).filter(isNameText)
  }

  private val ElaboratedKeywords = Set("struct", "class", "union", "enum", "typename")

  /** A parameter's text without its default argument (`std::string_view b = ""`), which is no part of its type. */
  private def withoutDefaultArgument(text: String): String = {
    val nesting = text.scanLeft(0) { (depth, char) =>
      char match {
        case '<' | '(' | '[' | '{' => depth + 1
        case '>' | ')' | ']' | '}' => depth - 1
        case _                     => depth
      }
    }
    text.indices
      .find(index => text(index) == '=' && nesting(index) == 0 && !text.lift(index + 1).contains('='))
      .map(index => text.substring(0, index).trim)
      .getOrElse(text)
  }

  /** The template arguments of a class or function specialization as a signature writes them, e.g. `<int,3>`. */
  protected def signatureTemplateArguments(instance: ICPPTemplateInstance): Option[String] =
    safeCdtCall(templateArgumentsName(instanceArguments(instance), 0, templateParameters(instance))).flatten

  /** A function template's template parameter list as its signature writes it, after the function's qualifiers:
    * [temp.over.link] makes it part of a function template's signature, so two templates that differ only there
    * (`enable_if` in a template parameter) are different functions: `h:int(T)<template<typename,int>>`. Parameter names
    * and default arguments are not part of it. Empty for any other function.
    */
  protected def templateHeadSuffix(function: IBinding): String = function match {
    case template: ICPPFunctionTemplate =>
      safeCdtCall(templateParameterList(template.getTemplateParameters.toSeq, 0)).flatten
        .map(head => s"<template<$head>>")
        .getOrElse("")
    case _ => ""
  }

  private def templateParameterList(parameters: Seq[ICPPTemplateParameter], depth: Int): Option[String] = {
    val parts = parameters.map { parameter =>
      val pack = if (parameter.isParameterPack) "..." else ""
      val part = parameter match {
        case _: ICPPTemplateTypeParameter                         => Some("typename")
        case template: ICPPTemplateTemplateParameter if depth < 8 =>
          templateParameterList(template.getTemplateParameters.toSeq, depth + 1).map(inner => s"template<$inner>class")
        case nonType: ICPPTemplateNonTypeParameter =>
          // its own cv-qualifiers are not part of it ([temp.param]/5)
          safeCdtCall(renderedSignatureType(nonType.getType, "", NoQualifiers, top = true, depth = 0)).flatten
            .orElse(declaredTemplateParameterType(nonType))
        case _ => None
      }
      part.map(_ + pack)
    }
    Option.when(parts.forall(_.isDefined))(parts.flatten.mkString(","))
  }

  /** A non-type template parameter's type as written, where CDT's type for it has a part that cannot be named. */
  private def declaredTemplateParameterType(parameter: ICPPTemplateNonTypeParameter): Option[String] = {
    parameter match {
      case internal: ICPPInternalBinding =>
        val nodes = Option(internal.getDefinition).toSeq ++ Option(internal.getDeclarations).toSeq.flatten
        nodes.iterator
          .flatMap { node =>
            Iterator.iterate(node)(_.getParent).takeWhile(_ != null).take(4).collectFirst {
              case declaration: ICPPASTParameterDeclaration => declaration
            }
          }
          .nextOption()
          .flatMap { declaration =>
            safeCdtCall(ASTStringUtil.getSignatureString(declaration.getDeclSpecifier, declaration.getDeclarator))
              .flatMap(declaredSignatureTypeName)
          }
      case _ => None
    }
  }

  private val UnaryOperators: Map[Int, String] = Map(
    IASTUnaryExpression.op_plus                -> "+",
    IASTUnaryExpression.op_minus               -> "-",
    IASTUnaryExpression.op_star                -> "*",
    IASTUnaryExpression.op_amper               -> "&",
    IASTUnaryExpression.op_tilde               -> "~",
    IASTUnaryExpression.op_not                 -> "!",
    IASTUnaryExpression.op_sizeof              -> "sizeof ",
    IASTUnaryExpression.op_noexcept            -> "noexcept",
    IASTUnaryExpression.op_sizeofParameterPack -> "sizeof...",
    IASTUnaryExpression.op_prefixIncr          -> "++",
    IASTUnaryExpression.op_prefixDecr          -> "--",
    IASTUnaryExpression.op_throw               -> "throw ",
    IASTUnaryExpression.op_typeid              -> "typeid",
    IASTUnaryExpression.op_alignOf             -> "alignof"
  )

  private val BinaryOperators: Map[Int, String] = Map(
    IASTBinaryExpression.op_multiply           -> "*",
    IASTBinaryExpression.op_divide             -> "/",
    IASTBinaryExpression.op_modulo             -> "%",
    IASTBinaryExpression.op_plus               -> "+",
    IASTBinaryExpression.op_minus              -> "-",
    IASTBinaryExpression.op_shiftLeft          -> "<<",
    IASTBinaryExpression.op_shiftRight         -> ">>",
    IASTBinaryExpression.op_lessThan           -> "<",
    IASTBinaryExpression.op_greaterThan        -> ">",
    IASTBinaryExpression.op_lessEqual          -> "<=",
    IASTBinaryExpression.op_greaterEqual       -> ">=",
    IASTBinaryExpression.op_binaryAnd          -> "&",
    IASTBinaryExpression.op_binaryXor          -> "^",
    IASTBinaryExpression.op_binaryOr           -> "|",
    IASTBinaryExpression.op_logicalAnd         -> "&&",
    IASTBinaryExpression.op_logicalOr          -> "||",
    IASTBinaryExpression.op_equals             -> "==",
    IASTBinaryExpression.op_notequals          -> "!=",
    IASTBinaryExpression.op_pmdot              -> ".*",
    IASTBinaryExpression.op_pmarrow            -> "->*",
    IASTBinaryExpression.op_assign             -> "=",
    IASTBinaryExpression.op_threewaycomparison -> "<=>"
  )

  private val TypeIdOperators: Map[Int, String] = Map(
    IASTTypeIdExpression.op_sizeof                            -> "sizeof",
    IASTTypeIdExpression.op_typeid                            -> "typeid",
    IASTTypeIdExpression.op_alignof                           -> "alignof",
    IASTTypeIdExpression.op_sizeofParameterPack               -> "sizeof...",
    IASTTypeIdExpression.op_has_nothrow_assign                -> "__has_nothrow_assign",
    IASTTypeIdExpression.op_has_nothrow_copy                  -> "__has_nothrow_copy",
    IASTTypeIdExpression.op_has_nothrow_constructor           -> "__has_nothrow_constructor",
    IASTTypeIdExpression.op_has_trivial_assign                -> "__has_trivial_assign",
    IASTTypeIdExpression.op_has_trivial_copy                  -> "__has_trivial_copy",
    IASTTypeIdExpression.op_has_trivial_constructor           -> "__has_trivial_constructor",
    IASTTypeIdExpression.op_has_trivial_destructor            -> "__has_trivial_destructor",
    IASTTypeIdExpression.op_has_virtual_destructor            -> "__has_virtual_destructor",
    IASTTypeIdExpression.op_is_abstract                       -> "__is_abstract",
    IASTTypeIdExpression.op_is_class                          -> "__is_class",
    IASTTypeIdExpression.op_is_empty                          -> "__is_empty",
    IASTTypeIdExpression.op_is_enum                           -> "__is_enum",
    IASTTypeIdExpression.op_is_pod                            -> "__is_pod",
    IASTTypeIdExpression.op_is_polymorphic                    -> "__is_polymorphic",
    IASTTypeIdExpression.op_is_union                          -> "__is_union",
    IASTTypeIdExpression.op_is_literal_type                   -> "__is_literal_type",
    IASTTypeIdExpression.op_is_standard_layout                -> "__is_standard_layout",
    IASTTypeIdExpression.op_is_trivial                        -> "__is_trivial",
    IASTTypeIdExpression.op_is_final                          -> "__is_final",
    IASTTypeIdExpression.op_is_trivially_copyable             -> "__is_trivially_copyable",
    IASTTypeIdExpression.op_has_unique_object_representations -> "__has_unique_object_representations",
    IASTTypeIdExpression.op_is_aggregate                      -> "__is_aggregate",
    IASTTypeIdExpression.op_is_function                       -> "__is_function"
  )

  /** An expression a type or template argument depends on (`is_int<T>::value`, `t.size()`), from CDT's evaluation of
    * it, written as C++ writes it with `.` for `::`; `None` for a form not written here.
    */
  private def renderedEvaluation(evaluation: ICPPEvaluation, depth: Int): Option[String] = {
    def inner(next: ICPPEvaluation): Option[String]                = renderedEvaluation(next, depth + 1)
    def all(evaluations: Seq[ICPPEvaluation]): Option[Seq[String]] = {
      val parts = evaluations.map(inner)
      Option.when(parts.forall(_.isDefined))(parts.flatten)
    }
    if (depth > 16 || evaluation == null) None
    else
      evaluation match {
        // a value that depends on a template parameter is a fixed evaluation of a dependent value (`N` in `A<T, N>`)
        case fixed: EvalFixed =>
          safeCdtCall(fixed.getValue.numberValue)
            .map(_.toString)
            .orElse(safeCdtCall(fixed.getValue.getEvaluation).filterNot(_ eq fixed).flatMap(inner))
        case binding: EvalBinding =>
          binding.getBinding match {
            case parameter: ICPPTemplateParameter => templateParameterName(parameter)
            // a function parameter, in a type that depends on it (`decltype(t.size())`), by its position, `@p0`, as
            // two declarations that name it otherwise declare one function ([temp.over.link]); the `@` as in `@T0`
            case parameter: CPPParameter =>
              Some(binding.getFunctionParameterPosition)
                .filter(_ >= 0)
                .orElse(safeCdtCall(parameter.getParameterPosition).filter(_ >= 0))
                .map(position => s"@p$position")
            case named: ICPPBinding =>
              safeCdtCall(named.getQualifiedName.filter(_.nonEmpty).mkString(".")).filter(_.nonEmpty)
            case named => Option(named.getName).filter(_.nonEmpty)
          }
        case id: EvalID =>
          val owner = Option(id.getFieldOwner).map(inner).getOrElse {
            Option(id.getNameOwner) match {
              case Some(tpe: IType)         => renderedSignatureType(tpe, "", NoQualifiers, top = false, depth + 1)
              case Some(named: ICPPBinding) =>
                safeCdtCall(named.getQualifiedName.filter(_.nonEmpty).mkString(".")).orElse(Some(""))
              case _ => Some("")
            }
          }
          val arguments =
            Option(id.getTemplateArgs).map(args => templateArgumentsName(args, depth + 1)).getOrElse(Some(""))
          for { ownerName <- owner; args <- arguments } yield {
            val name = String.valueOf(id.getName)
            s"${if (ownerName.isEmpty) "" else s"$ownerName."}$name$args"
          }
        case member: EvalMemberAccess =>
          for {
            owner <- inner(member.getOwnerEval)
            name  <- Option(member.getMember).map(_.getName)
          } yield s"$owner.$name"
        case unary: EvalUnary =>
          unary.getOperator match {
            case IASTUnaryExpression.op_bracketedPrimary => inner(unary.getArgument).map(operand => s"($operand)")
            case IASTUnaryExpression.op_postFixIncr      => inner(unary.getArgument).map(operand => s"$operand++")
            case IASTUnaryExpression.op_postFixDecr      => inner(unary.getArgument).map(operand => s"$operand--")
            case operator                                =>
              UnaryOperators.get(operator).flatMap(op => inner(unary.getArgument).map(operand => s"$op$operand"))
          }
        case binary: EvalBinary if binary.getOperator == EvalBinary.op_arrayAccess =>
          for {
            array <- inner(binary.getArg1)
            index <- inner(binary.getArg2)
          } yield s"$array[$index]"
        case binary: EvalBinary =>
          for {
            op    <- BinaryOperators.get(binary.getOperator)
            left  <- inner(binary.getArg1)
            right <- inner(binary.getArg2)
          } yield s"($left$op$right)"
        case conditional: EvalConditional =>
          for {
            condition <- inner(conditional.getCondition)
            positive  <- inner(conditional.getPositive)
            negative  <- inner(conditional.getNegative)
          } yield s"($condition?$positive:$negative)"
        case call: EvalFunctionCall =>
          all(call.getArguments.toSeq).collect { case function +: arguments =>
            s"$function(${arguments.mkString(",")})"
          }
        // `T(t)`, `T{t}` and `new T(t)`; a cast that is not functional (`static_cast<long>(t)`) is one too, and CDT keeps
        // no mark of it
        case typeId: EvalTypeId =>
          for {
            tpe       <- renderedSignatureType(typeId.getInputType, "", NoQualifiers, top = false, depth + 1)
            arguments <- all(Option(typeId.getArguments).toSeq.flatten)
          } yield {
            val list =
              if (typeId.usesBracedInitList) arguments.mkString("{", ",", "}") else arguments.mkString("(", ",", ")")
            if (typeId.representsNewExpression) s"new $tpe$list" else s"$tpe$list"
          }
        case unaryType: EvalUnaryTypeID =>
          for {
            op  <- TypeIdOperators.get(unaryType.getOperator)
            tpe <- renderedSignatureType(unaryType.getArgument, "", NoQualifiers, top = false, depth + 1)
          } yield s"$op($tpe)"
        case binaryType: EvalBinaryTypeId =>
          for {
            first  <- renderedSignatureType(binaryType.getType1, "", NoQualifiers, top = false, depth + 1)
            second <- renderedSignatureType(binaryType.getType2, "", NoQualifiers, top = false, depth + 1)
          } yield s"${binaryType.getOperator}($first,$second)"
        case naryType: EvalNaryTypeId =>
          val operands =
            naryType.getOperands.toSeq.map(renderedSignatureType(_, "", NoQualifiers, top = false, depth + 1))
          Option.when(operands.forall(_.isDefined))(s"${naryType.getOperator}(${operands.flatten.mkString(",")})")
        // `(sizeof(T) + ...)`, `(... + t)`, `(t + ... + 0)`
        case fold: EvalFoldExpression =>
          for {
            op       <- BinaryOperators.get(fold.getOperator).orElse(Option.when(fold.getIsComma)(","))
            patterns <- all(fold.getExpansionPatterns.toSeq.map(unpackedExpansion))
            pattern  <- patterns.headOption
            init     <- Option(fold.getInitExpression).map(inner(_).map(Some(_))).getOrElse(Some(None))
          } yield (fold.getIsLeftFold, init) match {
            case (true, None)        => s"(...$op$pattern)"
            case (true, Some(first)) => s"($first$op...$op$pattern)"
            case (false, None)       => s"($pattern$op...)"
            case (false, Some(last)) => s"($pattern$op...$op$last)"
          }
        case pack: EvalPackExpansion      => inner(pack.getExpansionPattern).map(pattern => s"$pattern...")
        case comma: EvalComma             => all(comma.getArguments.toSeq).map(parts => parts.mkString("(", ",", ")"))
        case list: EvalInitList           => all(list.getClauses.toSeq).map(parts => parts.mkString("{", ",", "}"))
        case constructor: EvalConstructor =>
          for {
            tpe <- Option(constructor.getConstructor)
              .flatMap(binding => safeCdtCall(binding.getClassOwner))
              .flatMap(owner => renderedSignatureType(owner, "", NoQualifiers, top = false, depth + 1))
            arguments <- all(constructor.getArguments.toSeq)
          } yield s"$tpe(${arguments.mkString(",")})"
        // a name that denotes an overload set (`f` in `f(t)`)
        // with its explicit template arguments (`get<0>` in `decltype(get<0>(t))`)
        case functions: EvalFunctionSet =>
          val name = safeCdtCall(functions.getFunctionSet.getBindings.toSeq.headOption).flatten.collect {
            case function: ICPPBinding =>
              function.getQualifiedName.filter(_.nonEmpty).mkString(".")
          }
          val arguments = safeCdtCall(functions.getFunctionSet.getTemplateArguments) match {
            case Some(args) => templateArgumentsName(args, depth + 1)
            case None       => Some("")
          }
          for { function <- name; args <- arguments } yield s"$function$args"
        case _ => None
      }
  }

  /** A fold's pattern: CDT keeps it as a pack expansion, which the fold already spells with its `...`. */
  private def unpackedExpansion(evaluation: ICPPEvaluation): ICPPEvaluation = evaluation match {
    case pack: EvalPackExpansion => pack.getExpansionPattern
    case other                   => other
  }

  private final case class Qualifiers(const: Boolean, volatile: Boolean, restrict: Boolean) {
    def and(other: Qualifiers): Qualifiers =
      Qualifiers(const || other.const, volatile || other.volatile, restrict || other.restrict)
    def words: Seq[String] =
      Seq(Option.when(const)("const"), Option.when(volatile)("volatile"), Option.when(restrict)("restrict")).flatten
  }

  private val NoQualifiers = Qualifiers(const = false, volatile = false, restrict = false)

  /** Renders `tpe` around `declarator`, the abstract declarator built so far from the outside in, as C writes it:
    * `int(*)[3]` is a pointer to an array, `void(*)(int)` a pointer to a function. `qualifiers` are the cv-qualifiers
    * met above `tpe` that apply to it (from a typedef or a qualified type), `top` whether `tpe` is still the type
    * itself, whose own qualifiers are left out.
    */
  private def renderedSignatureType(
    tpe: IType,
    declarator: String,
    qualifiers: Qualifiers,
    top: Boolean,
    depth: Int
  ): Option[String] = {
    def below(inner: IType, innerDeclarator: String, innerQualifiers: Qualifiers = NoQualifiers): Option[String] =
      renderedSignatureType(inner, innerDeclarator, innerQualifiers, top = false, depth + 1)
    def around(inner: IType, operator: String): String =
      if (isFunctionOrArray(inner)) s"($operator)" else operator
    def leaf(name: String): String             = joinedTypeParts(qualifiers.words :+ name :+ declarator)
    def own(qualified: Qualifiers): Qualifiers = if (top) NoQualifiers else qualifiers.and(qualified)
    if (depth > 32) None
    else
      tpe match {
        case _: ISemanticProblem                              => None
        case typedef: ITypedef if namesAnonymousType(typedef) => typeBindingName(typedef, depth).map(leaf)
        case OperatorTypedef(specifier, typeName)             =>
          val added =
            if (top) NoQualifiers else Qualifiers(specifier.isConst, specifier.isVolatile, specifier.isRestrict)
          Some(joinedTypeParts(qualifiers.and(added).words :+ typeName :+ declarator))
        case typedef: ITypedef =>
          vectorSize(typedef) match {
            // CDT gives a vector typedef its element type; the vector is another type
            case Some(size) =>
              renderedSignatureType(typedef.getType, "", qualifiers, top, depth + 1).map { element =>
                joinedTypeParts(Seq(element, s"__attribute__((vector_size($size)))", declarator))
              }
            case None => renderedSignatureType(typedef.getType, declarator, qualifiers, top, depth + 1)
          }
        case qualified: IQualifierType =>
          val restrict = qualified match {
            case cQualifier: ICQualifierType => cQualifier.isRestrict
            case _                           => false
          }
          val added = if (top) NoQualifiers else Qualifiers(qualified.isConst, qualified.isVolatile, restrict)
          renderedSignatureType(qualified.getType, declarator, qualifiers.and(added), top, depth + 1)
        case pointer: ICPPPointerToMemberType =>
          below(pointer.getMemberOfClass, "").flatMap { owner =>
            val own_ = own(Qualifiers(pointer.isConst, pointer.isVolatile, pointer.isRestrict))
            below(pointer.getType, around(pointer.getType, joinedTypeParts(s"$owner.*" +: own_.words :+ declarator)))
          }
        case pointer: IPointerType =>
          val own_ = own(Qualifiers(pointer.isConst, pointer.isVolatile, pointer.isRestrict))
          below(pointer.getType, around(pointer.getType, joinedTypeParts("*" +: own_.words :+ declarator)))
        case reference: ICPPReferenceType =>
          val operator = if (reference.isRValueReference) "&&" else "&"
          below(reference.getType, around(reference.getType, s"$operator$declarator"))
        case array: IArrayType =>
          // qualifiers of an array type are those of its elements
          arraySize(array, depth).flatMap(size => below(array.getType, s"$declarator[$size]", qualifiers))
        case function: IFunctionType =>
          val parameters = function.getParameterTypes.toSeq.map { parameter =>
            renderedSignatureType(parameter, "", NoQualifiers, top = true, depth + 1)
          }
          Option
            .when(parameters.forall(_.isDefined)) {
              val varargs = if (!function.takesVarArgs) "" else if (parameters.isEmpty) "..." else ",..."
              s"$declarator(${parameters.flatten.mkString(",")}$varargs)${functionTypeQualifiers(function)}"
            }
            .flatMap(below(function.getReturnType, _))
        case pack: ICPPParameterPackType =>
          renderedSignatureType(pack.getType, declarator, qualifiers, top, depth + 1).map(_ + "...")
        case basic: IBasicType =>
          BasicTypeNames
            .forBasicType(basic)
            .orElse(safeCdtCall(ASTTypeUtil.getType(basic, false)).map(compactTypeText).filter(isNameText))
            .map(leaf)
        case parameter: ICPPTemplateParameter => templateParameterName(parameter).map(leaf)
        // `decltype(t.size())`, a type that depends on an expression
        case dependent: TypeOfDependentExpression =>
          renderedEvaluation(dependent.getEvaluation, depth + 1).map(expression => leaf(s"decltype($expression)"))
        case binding: IBinding => typeBindingName(binding, depth).map(leaf)
        case _                 => None
      }
  }

  private val VectorAttributes = Set("vector_size", "__vector_size__")

  /** The size a GCC vector typedef gives its type (`typedef long long v2di __attribute__((vector_size(16)))`), as the
    * declaration writes it.
    */
  private def vectorSize(typedef: ITypedef): Option[String] = {
    val nodes = typedef match {
      case internal: ICPPInternalBinding =>
        Option(internal.getDefinition).toSeq ++ Option(internal.getDeclarations).toSeq.flatten
      case internal: ICInternalBinding =>
        Option(internal.getDefinition).toSeq ++ Option(internal.getDeclarations).toSeq.flatten
      case _ => Seq.empty
    }
    nodes.iterator
      .flatMap { node =>
        val declarator = Iterator.iterate(node)(_.getParent).takeWhile(_ != null).take(4).collectFirst {
          case declarator: IASTDeclarator => declarator
        }
        val specifier = declarator.map(_.getParent).collect { case declaration: IASTSimpleDeclaration =>
          declaration.getDeclSpecifier
        }
        (declarator.toSeq ++ specifier.toSeq).iterator
          .collect { case owner: IASTAttributeOwner => owner }
          .flatMap(owner => safeCdtCall(owner.getAttributeSpecifiers.toSeq).getOrElse(Seq.empty))
          .collect { case list: IASTAttributeList => list }
          .flatMap(_.getAttributes)
          .find(attribute => VectorAttributes.contains(String.valueOf(attribute.getName)))
          .flatMap(attribute => Option(attribute.getArgumentClause))
          .map(argument => compactTypeText(tokenText(argument)))
          .filter(_.nonEmpty)
      }
      .nextOption()
  }

  private def tokenText(token: IASTToken): String = token match {
    case list: IASTTokenList => list.getTokens.map(tokenText).mkString(" ")
    case single              => String.valueOf(single.getTokenCharImage)
  }

  @scala.annotation.tailrec
  private def isFunctionOrArray(tpe: IType): Boolean = tpe match {
    case typedef: ITypedef if !namesAnonymousType(typedef) => isFunctionOrArray(typedef.getType)
    case qualified: IQualifierType                         => isFunctionOrArray(qualified.getType)
    case _: IFunctionType | _: IArrayType                  => true
    case _                                                 => false
  }

  private def functionTypeQualifiers(function: IFunctionType): String = function match {
    case cpp: ICPPFunctionType =>
      val noexcept = Option(cpp.getNoexceptSpecifier).exists { specifier =>
        // `noexcept(false)` is no specification
        safeCdtCall(specifier.getValue.numberValue).forall(_.longValue != 0)
      }
      val reference = if (!cpp.hasRefQualifier) None else Some(if (cpp.isRValueReference) "&&" else "&")
      joinedTypeParts(
        Seq(
          Option.when(cpp.isConst)("const"),
          Option.when(cpp.isVolatile)("volatile"),
          reference
        ).flatten :+ (if (noexcept) "noexcept" else "")
      )
    case _ => ""
  }

  /** An array's bound: its number, or the expression a dependent bound is (`T (&)[N]`). */
  private def arraySize(array: IArrayType, depth: Int): Option[String] = {
    Option(array.getSize) match {
      case None       => Some("")
      case Some(size) =>
        safeCdtCall(size.numberValue)
          .map(_.toString)
          .orElse(safeCdtCall(size.getEvaluation).flatMap(renderedEvaluation(_, depth + 1)))
    }
  }

  /** The name of a class, enum or typedef binding as a signature writes it: qualified by its namespaces and classes,
    * and, for a specialization of a class template, with its template arguments. `None` for an anonymous type.
    */
  private def typeBindingName(binding: IBinding, depth: Int): Option[String] = {
    val ownName = binding match {
      case instance: ICPPTemplateInstance =>
        templateArgumentsName(instanceArguments(instance), depth, templateParameters(instance)).map(
          instance.getName + _
        )
      case partial: ICPPClassTemplatePartialSpecialization =>
        templateArgumentsName(
          partial.getTemplateArguments,
          depth,
          safeCdtCall(partial.getPrimaryClassTemplate.getTemplateParameters).getOrElse(Array.empty)
        ).map(partial.getName + _)
      case named => Option(named.getName)
    }
    ownName.filter(_.nonEmpty).flatMap { name =>
      safeCdtCall(binding.getOwner) match {
        case Some(owner: IType) =>
          renderedSignatureType(owner, "", NoQualifiers, top = false, depth + 1).map(ownerName => s"$ownerName.$name")
        case _ =>
          binding match {
            // a local class, by the function it is local to
            case local: ICPPClassType if localClassName(local).isDefined => localClassName(local)
            case _                                                       =>
              val namespaces = binding match {
                case cpp: ICPPBinding => safeCdtCall(cpp.getQualifiedName.toSeq.init).getOrElse(Seq.empty)
                case _                => Seq.empty
              }
              Some((namespaces.filter(_.nonEmpty) :+ name).mkString("."))
          }
      }
    }
  }

  private def templateParameters(instance: ICPPTemplateInstance): Array[ICPPTemplateParameter] =
    safeCdtCall(instance.getSpecializedBinding)
      .collect { case template: ICPPTemplateDefinition => template.getTemplateParameters }
      .getOrElse(Array.empty)

  /** An instance's template arguments as a declaration writes them: the trailing arguments equal to their parameters'
    * defaults are left out, as GCC and Clang write them (`std.map<int,int>`, `std.__cxx11.basic_string<char>`). CDT
    * fills in every default, so a name that writes them grows with each level of nesting (`map<int, int>` writes `int`
    * four times, and the count more than doubles with each level of nesting). The instance stays the same: a default
    * depends only on the arguments before it.
    */
  private def instanceArguments(instance: ICPPTemplateInstance): Array[ICPPTemplateArgument] = {
    val arguments                      = instance.getTemplateArguments
    val parameters                     = templateParameters(instance)
    lazy val context                   = safeCdtCall(new InstantiationContext(instance.getTemplateParameterMap))
    def isDefault(index: Int): Boolean = parameters.lift(index).exists { parameter =>
      !parameter.isParameterPack && safeCdtCall(parameter.getDefaultValue).exists { default =>
        context.exists { instantiation =>
          safeCdtCall(CPPTemplates.instantiateArguments(Array(default), instantiation, false))
            .flatMap(_.headOption)
            .exists(_.isSameValue(arguments(index)))
        }
      }
    }
    val kept = Iterator.iterate(arguments.length)(_ - 1).takeWhile(_ > 0).find(count => !isDefault(count - 1))
    arguments.take(kept.getOrElse(0))
  }

  /** A template parameter as a signature writes it. A function template's own parameters are written by their position,
    * `@T0`, `@T1`: [temp.over.link] makes two declarations of a function template one function where they differ only
    * in their parameters' names (`template <typename T> int tw(T)` and `template <typename U> int tw(U)` in two files),
    * so a name that writes them would give it one name per declaration. The `@`, which no C or C++ name can hold, keeps
    * them apart from a class template's parameter or a type that is named `T0`. A class template's parameters keep
    * their names, which its definition gives all of its members.
    */
  private def templateParameterName(parameter: ICPPTemplateParameter): Option[String] =
    safeCdtCall(parameter.getOwner) match {
      case Some(_: ICPPFunctionTemplate) => Some(s"@T${parameter.getParameterPosition}")
      case _                             => Option(parameter.getName).filter(_.nonEmpty)
    }

  /** A non-type template argument whose value is a number, as a name of the instance writes it: the number where the
    * parameter's type is fixed (`Fixed<1>`, `Ptr<nullptr>` for a null pointer), else the number with its type, `(T)N`
    * (`Val<(int)0>`, `Val<(bool)0>`, `Val<(E)0>` with an enumeration by its full name, `Val<(int*)0>`), as values of
    * different types are different arguments of a parameter declared `auto` or of a dependent type. `None` for a value
    * that is not a number.
    */
  protected def templateValueArgument(
    argument: ICPPTemplateArgument,
    parameter: Option[ICPPTemplateParameter]
  ): Option[String] =
    safeCdtCall(argument.getNonTypeValue.numberValue).flatMap { value =>
      if (hasFixedValueType(parameter)) {
        // a null pointer is `nullptr`, as `0` is no argument of a parameter of pointer type
        val pointer =
          safeCdtCall(SemanticUtil.getNestedType(argument.getTypeOfNonTypeValue, SemanticUtil.TDEF)).exists {
            case _: IPointerType => true
            case _               => false
          }
        Some(if (pointer && value.longValue == 0) "nullptr" else value.toString)
      } else {
        safeCdtCall(SemanticUtil.getNestedType(argument.getTypeOfNonTypeValue, SemanticUtil.TDEF | SemanticUtil.CVTYPE))
          .flatMap(tpe => safeCdtCall(renderedSignatureType(tpe, "", NoQualifiers, top = true, depth = 0)).flatten)
          .map(tpe => s"($tpe)$value")
      }
    }

  /** Whether a non-type template parameter's type is fixed: not `auto` (which CDT gives the type of its dependent
    * expression) and not dependent on another template parameter. A parameter that is not known counts as fixed.
    */
  protected def hasFixedValueType(parameter: Option[ICPPTemplateParameter]): Boolean =
    parameter.forall {
      case nonType: ICPPTemplateNonTypeParameter =>
        safeCdtCall(nonType.getType).exists {
          case _: CPPPlaceholderType | _: TypeOfDependentExpression => false
          case tpe => !safeCdtCall(CPPTemplates.isDependentType(tpe)).getOrElse(true)
        }
      case _ => true
    }

  /** `templateValueArgument` of the argument at `index` of an instance of a template of `parameters`. The values after
    * the last parameter are values of a pack (`template <auto... Vs>`), which share its parameter.
    */
  protected def templateValueArgument(
    argument: ICPPTemplateArgument,
    parameters: Array[ICPPTemplateParameter],
    index: Int
  ): Option[String] =
    templateValueArgument(argument, parameters.lift(index).orElse(parameters.lastOption.filter(_.isParameterPack)))

  private def templateArgumentsName(
    arguments: Array[ICPPTemplateArgument],
    depth: Int,
    parameters: Array[ICPPTemplateParameter] = Array.empty
  ): Option[String] = {
    val parts = arguments.toSeq.zipWithIndex.map { case (argument, index) =>
      if (argument.isTypeValue) {
        renderedSignatureType(argument.getTypeValue, "", NoQualifiers, top = false, depth + 1)
      } else {
        templateValueArgument(argument, parameters, index)
          // a value that depends on a template parameter (`Data<N>`, `enable_if<!is_int<T>::value>`), written from
          // its evaluation, which may hold a conditional's `?` and `:`
          .orElse(safeCdtCall(argument.getNonTypeEvaluation).flatMap(renderedEvaluation(_, depth + 1)))
          // CDT's text of a value that depends on a template parameter is its evaluation serialized, not a name
          .orElse(
            Option
              .when(!safeCdtCall(argument.getNonTypeEvaluation.isValueDependent).getOrElse(true))(())
              .flatMap(_ => safeCdtCall(ASTTypeUtil.getArgumentString(argument, false)).map(compactTypeText))
              // CDT keeps no entity for an address value (`&g1` is `int *<unknown>`): such a type is written as declared
              // (`withAddressArguments`)
              .filter(text =>
                text.nonEmpty && !text.contains("?") && !text.contains("#") && !text.contains("<unknown>")
              )
          )
      }
    }
    Option.when(parts.forall(_.isDefined))(parts.flatten.mkString("<", ",", ">"))
  }

  /** The text of a type as written in `node`, with each address of an entity among its template arguments written by
    * the entity's full name: `Ptr<&g1>` is `Ptr<&n::g1>` where `g1` is `n::g1`. CDT keeps no entity for such a value
    * (it gives `&g1` the value `int *<unknown>`) and so gives `Ptr<&g1>` and `Ptr<&g2>` one type, which only the text
    * tells apart.
    */
  protected def withAddressArguments(node: IASTNode, text: String): String = {
    def addresses(node: IASTNode, depth: Int): Seq[(String, String)] = {
      val own = node match {
        case templateId: ICPPASTTemplateId =>
          templateId.getTemplateArguments.toSeq.collect {
            case unary: IASTUnaryExpression if unary.getOperator == IASTUnaryExpression.op_amper =>
              unary.getOperand match {
                case id: IASTIdExpression =>
                  safeGetBinding(id.getName)
                    .collect { case binding: ICPPBinding => binding }
                    .flatMap(binding => safeCdtCall(ASTTypeUtil.getQualifiedName(binding)))
                    .map(qualified => (id.getName.toString, qualified))
                case _ => None
              }
          }.flatten
        case _ => Seq.empty
      }
      if (depth > 8) own else own ++ node.getChildren.toSeq.flatMap(addresses(_, depth + 1))
    }
    addresses(node, 0).foldLeft(text) { case (written, (name, qualified)) =>
      val pattern = s"&\\s*(::)?${java.util.regex.Pattern.quote(name)}(?![A-Za-z0-9_])"
      written.replaceAll(pattern, java.util.regex.Matcher.quoteReplacement(s"&$qualified"))
    }
  }

  /** Whether CDT's type holds a value it does not know, as the address of an entity among a template instance's
    * arguments (`Ptr<&g1>` is `Ptr<int *<unknown>>`).
    */
  protected def hasUnknownValue(tpe: IType): Boolean =
    safeCdtCall(ASTTypeUtil.getType(tpe, false)).exists(_.contains("<unknown>"))

  /** Joins the parts of a type name, with a space only between two words (`const S*`, `unsigned long`, `const @T0`). */
  private def joinedTypeParts(parts: Seq[String]): String = {
    def isWordChar(char: Char): Boolean = char.isLetterOrDigit || char == '_' || char == '@'
    parts.filter(_.nonEmpty).foldLeft("") { (joined, part) =>
      if (joined.nonEmpty && isWordChar(joined.last) && isWordChar(part.head)) s"$joined $part" else joined + part
    }
  }

  /** CDT's text for a type or value, with whitespace only between words and `.` as the qualifier separator. */
  private def compactTypeText(text: String): String =
    joinedTypeParts(StringUtils.normalizeSpace(text).split(' ').toSeq).replace("::", ".")

  private def isNameText(text: String): Boolean =
    text.nonEmpty && !text.exists(char => "?#{}".contains(char))

  private def isFullyResolved(tpe: IType): Boolean = {
    def resolved(part: IType, depth: Int): Boolean = depth > 0 && (part match {
      case _: ISemanticProblem          => false
      case _: ICPPTemplateTypeParameter => false
      case _: ICPPUnknownType           => false
      case typedef: ITypedef            => resolved(typedef.getType, depth - 1)
      case pointer: IPointerType        => resolved(pointer.getType, depth - 1)
      case array: IArrayType            => resolved(array.getType, depth - 1)
      case qualified: IQualifierType    => resolved(qualified.getType, depth - 1)
      case reference: ICPPReferenceType => resolved(reference.getType, depth - 1)
      case function: IFunctionType      =>
        resolved(function.getReturnType, depth - 1) && function.getParameterTypes.forall(resolved(_, depth - 1))
      case _ => true
    })
    resolved(tpe, 16) && !Try(CPPTemplates.isDependentType(tpe)).getOrElse(true)
  }

  /** A type as a type full name writes it: CDT's type, each typedef replaced by the type it names in this file, as a
    * typedef is a file's name for a type and not a type of its own. A typedef of an anonymous struct, union or enum
    * keeps its name, the only name its type has.
    */
  private def resolvedTypeName(tpe: IType): String = {
    val resolved = cleanType(safeGetType(tpe))
    if (resolved == Defines.Any && namesTypedefOfAnonymousType(tpe)) {
      cleanType(Try(ASTTypeUtil.getType(tpe, false)).getOrElse(Defines.Any))
    } else { resolved }
  }

  private def namesTypedefOfAnonymousType(tpe: IType): Boolean = {
    @scala.annotation.tailrec
    def innermostTypedef(part: IType): Option[ITypedef] = part match {
      case typedef: ITypedef            => Some(typedef)
      case pointer: IPointerType        => innermostTypedef(pointer.getType)
      case array: IArrayType            => innermostTypedef(array.getType)
      case qualified: IQualifierType    => innermostTypedef(qualified.getType)
      case reference: ICPPReferenceType => innermostTypedef(reference.getType)
      case _                            => None
    }
    innermostTypedef(tpe).exists(namesAnonymousType)
  }

  /** Whether a typedef names an anonymous struct, union or enum, whose only name it is. */
  private def namesAnonymousType(typedef: ITypedef): Boolean = {
    @scala.annotation.tailrec
    def named(part: IType, depth: Int): IType = part match {
      case inner: ITypedef if depth < 16           => named(inner.getType, depth + 1)
      case qualified: IQualifierType if depth < 16 => named(qualified.getType, depth + 1)
      case other                                   => other
    }
    safeCdtCall(named(typedef.getType, 0)).exists {
      case _: ISemanticProblem       => false
      case composite: ICompositeType => Option(composite.getName).forall(_.isEmpty)
      case enumeration: IEnumeration => Option(enumeration.getName).forall(_.isEmpty)
      case _                         => false
    }
  }

  /** A typedef or alias declared as the type of a `sizeof`, `alignof` or pointer difference expression, as libc++
    * declares `size_t` and `ptrdiff_t` (`using size_t = decltype(sizeof(int));`), with its declaration specifier and
    * the type this parse gives that expression. CDT types these expressions as a `size_t` or `ptrdiff_t` declared
    * before them, and else as `unsigned long` and `long` whatever the target; such a typedef names the type as
    * `__SIZE_TYPE__` or `__PTRDIFF_TYPE__` defines it, as GCC's and Clang's headers declare `size_t` and `ptrdiff_t`.
    */
  private object OperatorTypedef {
    def unapply(typedef: ITypedef): Option[(IASTSimpleDeclSpecifier, String)] =
      operatorSpecifier(typedef)
        .filter { case (specifier, _) => isCAlignof(specifier.getDeclTypeExpression) || !namesTypedef(typedef) }
        .flatMap { case (specifier, macroName) => predefinedTypeNames.get(macroName).map(specifier -> _) }

    // a `size_t` or `ptrdiff_t` CDT finds declared is named as declared
    private def namesTypedef(typedef: ITypedef): Boolean =
      safeCdtCall(SemanticUtil.getNestedType(typedef.getType, SemanticUtil.CVTYPE)).exists {
        case _: ITypedef => true
        case _           => false
      }

    // CDT types C's `_Alignof` and `__alignof__` as their operand, which can be a typedef of any type
    @scala.annotation.tailrec
    private def isCAlignof(expression: IASTExpression): Boolean = expression match {
      case unary: IASTUnaryExpression if unary.getOperator == IASTUnaryExpression.op_bracketedPrimary =>
        isCAlignof(unary.getOperand)
      case _: ICPPASTExpression         => false
      case unary: IASTUnaryExpression   => unary.getOperator == IASTUnaryExpression.op_alignOf
      case typeId: IASTTypeIdExpression => typeId.getOperator == IASTTypeIdExpression.op_alignof
      case _                            => false
    }
  }

  private val IntegerTypeKeywords = Set("unsigned", "signed", "short", "long", "int", "char")

  /** `__SIZE_TYPE__` and `__PTRDIFF_TYPE__` as this parse defines them: by the configuration, else as c2cpg predefines
    * them. A macro whose value is not a basic integer type is left out.
    */
  private lazy val predefinedTypeNames: Map[String, String] =
    safeCdtCall(cdtAst.getBuiltinMacroDefinitions.toSeq ++ cdtAst.getMacroDefinitions.toSeq)
      .getOrElse(Seq.empty)
      .map(definition => definition.getName.toString -> StringUtils.normalizeSpace(definition.getExpansion))
      .filter { case (name, expansion) =>
        (name == "__SIZE_TYPE__" || name == "__PTRDIFF_TYPE__") &&
        expansion.nonEmpty && expansion.split(' ').forall(IntegerTypeKeywords.contains)
      }
      .map { case (name, expansion) => name -> BasicTypeNames.canonicalName(expansion) }
      .toMap

  /** The declaration specifier of a typedef or alias that names the type of a `sizeof`, `alignof` or pointer difference
    * expression, through `decltype` or `typeof`, with no declarator of its own, and the macro that defines that type.
    */
  private def operatorSpecifier(typedef: ITypedef): Option[(IASTSimpleDeclSpecifier, String)] = {
    val names = typedef match {
      case internal: ICPPInternalBinding =>
        Option(internal.getDefinition).toSeq ++ Option(internal.getDeclarations).toSeq.flatten
      case internal: ICInternalBinding =>
        Option(internal.getDefinition).toSeq ++ Option(internal.getDeclarations).toSeq.flatten
      case _ => Seq.empty
    }
    def isPlain(declarator: IASTDeclarator): Boolean =
      declarator != null && declarator.getPointerOperators.isEmpty && declarator.getNestedDeclarator == null &&
        !declarator.isInstanceOf[IASTArrayDeclarator] && !declarator.isInstanceOf[IASTFunctionDeclarator]
    // CDT leaves empty slots in the declarations of a binding declared more than once
    names.iterator
      .filter(_ != null)
      .flatMap(name => Option(name.getParent))
      .flatMap {
        case declarator: IASTDeclarator if isPlain(declarator) =>
          declarator.getParent match {
            case declaration: IASTSimpleDeclaration => Option(declaration.getDeclSpecifier)
            case _                                  => None
          }
        case alias: ICPPASTAliasDeclaration =>
          Option(alias.getMappingTypeId).filter(typeId => isPlain(typeId.getAbstractDeclarator)).map(_.getDeclSpecifier)
        case _ => None
      }
      .collectFirst { case specifier: IASTSimpleDeclSpecifier => specifier }
      .flatMap(specifier => operatorTypeMacro(specifier.getDeclTypeExpression).map(specifier -> _))
  }

  /** The macro that defines the type of a `sizeof` or `alignof` expression, `__SIZE_TYPE__`, or of a pointer
    * difference, `__PTRDIFF_TYPE__`; `None` for any other expression.
    */
  @scala.annotation.tailrec
  private def operatorTypeMacro(expression: IASTExpression): Option[String] = expression match {
    case unary: IASTUnaryExpression if unary.getOperator == IASTUnaryExpression.op_bracketedPrimary =>
      operatorTypeMacro(unary.getOperand)
    case unary: IASTUnaryExpression =>
      Option.when(
        Set(IASTUnaryExpression.op_sizeof, IASTUnaryExpression.op_sizeofParameterPack, IASTUnaryExpression.op_alignOf)
          .contains(unary.getOperator)
      )("__SIZE_TYPE__")
    case typeId: IASTTypeIdExpression =>
      Option.when(
        Set(
          IASTTypeIdExpression.op_sizeof,
          IASTTypeIdExpression.op_sizeofParameterPack,
          IASTTypeIdExpression.op_alignof
        )
          .contains(typeId.getOperator)
      )("__SIZE_TYPE__")
    case binary: IASTBinaryExpression if binary.getOperator == IASTBinaryExpression.op_minus =>
      Option.when(isPointer(binary.getOperand1) && isPointer(binary.getOperand2))("__PTRDIFF_TYPE__")
    case _ => None
  }

  private def isPointer(expression: IASTExpression): Boolean =
    safeCdtCall(
      SemanticUtil
        .getNestedType(expression.getExpressionType, SemanticUtil.TDEF | SemanticUtil.CVTYPE | SemanticUtil.REF)
    ).exists(tpe => tpe.isInstanceOf[IPointerType] || tpe.isInstanceOf[IArrayType])

  /** Whether a type names a typedef that `OperatorTypedef` writes as this parse's type, below pointers, references,
    * arrays and qualifiers.
    */
  private def namesOperatorTypedef(tpe: IType, depth: Int = 0): Boolean = tpe match {
    case OperatorTypedef(_, _)        => true
    case _ if depth > 32              => false
    case typedef: ITypedef            => namesOperatorTypedef(typedef.getType, depth + 1)
    case qualified: IQualifierType    => namesOperatorTypedef(qualified.getType, depth + 1)
    case pointer: IPointerType        => namesOperatorTypedef(pointer.getType, depth + 1)
    case reference: ICPPReferenceType => namesOperatorTypedef(reference.getType, depth + 1)
    case array: IArrayType            => namesOperatorTypedef(array.getType, depth + 1)
    case _                            => false
  }

  /** The parameter types a C++ function declaration gives its parameters itself, where they or the types of the
    * function's binding name a typedef that `OperatorTypedef` writes as this parse's type; `None` for the other
    * parameters. CDT gives one binding to declarations whose types it holds equal, so `void grow(size_t);` and
    * `void grow(unsigned long) {}` share one where `size_t` is `decltype(sizeof(int))`, though they are two functions
    * where `__SIZE_TYPE__` is not `unsigned long`.
    */
  protected def operatorTypedefParameterTypes(
    declarator: IASTFunctionDeclarator,
    bound: Option[IFunctionType],
    count: Int
  ): Seq[Option[String]] = {
    val own = declarator match {
      case cpp: ICPPASTFunctionDeclarator =>
        safeCdtCall(CPPVisitor.createType(cpp)).collect { case function: IFunctionType =>
          function.getParameterTypes.toSeq
        }
      case _ => None
    }
    val boundTypes = bound.flatMap(function => safeCdtCall(function.getParameterTypes.toSeq)).getOrElse(Seq.empty)
    own
      .filter(_.size == count)
      .toSeq
      .flatMap(_.zipWithIndex.map { case (tpe, index) =>
        val namesOne =
          safeCdtCall(namesOperatorTypedef(tpe) || boundTypes.lift(index).exists(namesOperatorTypedef(_)))
        Option
          .when(namesOne.contains(true))(tpe)
          .flatMap(signatureTypeName)
      })
  }

  protected def typeFullNameInfo(typeLike: TypeLike): TypeFullNameInfo = {
    typeLike match {
      case _: IASTElaboratedTypeSpecifier =>
        val name_     = shortName(typeLike)
        val fullName_ = registerType(cleanType(fullName(typeLike)))
        TypeFullNameInfo(name_, fullName_)
      case e: IASTEnumerationSpecifier =>
        val name_                            = shortName(e)
        val fullName_                        = fullName(e)
        val (uniqueName, uniqueNameFullName) = scopeLocalUniqueName(name_, fullName_, "enum")
        TypeFullNameInfo(uniqueName, uniqueNameFullName)
      case n: ICPPASTNamespaceDefinition =>
        val name = shortName(n) match {
          case ""    => "<anonymous>"
          case other => other
        }
        val fullName_ = fullName(n)
        TypeFullNameInfo(name, scopeLocalUniqueNamespaceFullName(fullName_))
      case s: IASTCompositeTypeSpecifier =>
        val fullName_ = registerType(cleanType(fullName(s)))
        val name_     = shortName(s) match {
          case name if name.isEmpty && fullName_.contains(".") => fullName_.substring(fullName_.lastIndexOf("."))
          case name if name.isEmpty                            => fullName_
          case other                                           => other
        }
        if (shortName(s).nonEmpty) namedTypeFullNames.add(fullName_)
        else if (fullName_.contains(".") && s.getStorageClass != IASTDeclSpecifier.sc_typedef) {
          unnamedMemberTypeNames.add(fullName_)
        }
        TypeFullNameInfo(name_, fullName_)
    }
  }

  private val FundamentalTypeKeywords = List(
    "void",
    "bool",
    "char",
    "char8_t",
    "char16_t",
    "char32_t",
    "wchar_t",
    "int",
    "short",
    "long",
    "signed",
    "unsigned",
    "float",
    "double"
  )

  /** https://en.cppreference.com/w/cpp/language/types */
  protected def isFundamentalTypeKeywords(tpe: String): Boolean =
    FundamentalTypeKeywords.contains(tpe.replace("*", "").replace("&", ""))

  /** https://www.w3schools.com/cpp/cpp_variables_identifiers.asp */
  protected def isValidFullNameChar(char: Char): Boolean = char match {
    case c if c.isLetterOrDigit => true
    case c if c == '_'          => true
    case c if c == '.'          => true
    case _                      => false
  }

  @nowarn
  protected def typeFor(node: IASTNode): String = {
    // CDT's type resolution may run into unbounded mutual recursion for certain inputs (see
    // https://github.com/joernio/joern/issues/6261); degrade to ANY instead of losing the whole file.
    try { typeForInternal(node) }
    catch { case _: StackOverflowError => Defines.Any }
  }

  @nowarn
  private def typeForInternal(node: IASTNode): String = {
    import org.eclipse.cdt.core.dom.ast.ASTSignatureUtil.getNodeSignature
    val tpeString = node match {
      case f: CPPASTFoldExpression          => typeForCPPASTFoldExpression(f)
      case f: CPPASTFieldReference          => typeForCPPASTFieldReference(f)
      case s: CPPASTIdExpression            => typeForCPPASTIdExpression(s)
      case s: ICPPASTNamedTypeSpecifier     => typeForCPPAstNamedTypeSpecifier(s)
      case a: IASTArrayDeclarator           => typeForIASTArrayDeclarator(a)
      case c: ICPPASTConstructorInitializer => typeForICPPASTConstructorInitializer(c)
      case c: CPPASTEqualsInitializer       => typeForCPPASTEqualsInitializer(c)
      case n: IASTName                      => typeForIASTName(n)
      case id: IASTIdExpression             => typeForIASTName(id.getName)
      case d: IASTDeclarator                => typeForIASTName(d.getName)
      case f: IASTFieldReference            => safeGetType(f.getFieldOwner.getExpressionType)
      case s: IASTNamedTypeSpecifier        => ASTStringUtil.getReturnTypeString(s, null)
      case s: IASTCompositeTypeSpecifier    => ASTStringUtil.getReturnTypeString(s, null)
      case s: IASTEnumerationSpecifier      => ASTStringUtil.getReturnTypeString(s, null)
      case s: IASTElaboratedTypeSpecifier   => ASTStringUtil.getReturnTypeString(s, null)
      case l: IASTLiteralExpression         => safeGetType(l.getExpressionType)
      case e: IASTExpression                => safeGetNodeType(e)
      case d: IASTSimpleDeclaration         => typeForDeclSpecifier(d.getDeclSpecifier)
      case _                                => getNodeSignature(node)
    }
    val cleaned = cleanType(tpeString)
    nodeTypeOf(node).fold(cleaned)(withLocalClassName(_, cleaned))
  }

  /** CDT's type of a declarator's or a name's variable, or of an expression, for `withLocalClassName`. */
  private def nodeTypeOf(node: IASTNode): Option[IType] = {
    def variableType(name: IASTName): Option[IType] =
      safeGetBinding(name).collect { case variable: IVariable => variable }.flatMap(found => safeCdtCall(found.getType))
    node match {
      case declarator: IASTDeclarator => Option(declarator.getName).flatMap(variableType)
      case name: IASTName             => variableType(name)
      case expression: IASTExpression => safeCdtCall(expression.getExpressionType)
      case _                          => None
    }
  }

  private def typeForIASTName(name: IASTName): String = {
    safeGetBinding(name) match {
      case Some(v: IVariable) =>
        v.getType match {
          case f: IFunctionType =>
            safeGetType(f.getReturnType)
          case c: ICPPBinding =>
            typeQualifiedName(c)
          case other => safeGetType(other)
        }
      case _ => safeGetNodeType(name)
    }
  }

  protected def returnType(methodLike: FullNameProvider.MethodLike): String = {
    methodLike match {
      case declarator: IASTFunctionDeclarator => returnTypeForIASTFunctionDeclarator(declarator)
      case definition: IASTFunctionDefinition => returnTypeForIASTFunctionDefinition(definition)
      case lambda: ICPPASTLambdaExpression    => returnTypeForICPPASTLambdaExpression(lambda)
    }
  }

  private def returnTypeForIASTFunctionDeclarator(declarator: IASTFunctionDeclarator): String = {
    safeGetBinding(declarator.getName) match {
      case Some(_: ICPPConstructor)                                                                   => Defines.Void
      case Some(_: ICPPFunctionTemplate) if declarator.getParent.isInstanceOf[IASTFunctionDefinition] =>
        cleanType(typeForDeclSpecifier(declarator.getParent.asInstanceOf[IASTFunctionDefinition].getDeclSpecifier))
      case Some(value: ICPPMethod) if !value.getType.toString.startsWith("?") =>
        cleanType(safeGetType(value.getType.getReturnType))
      case Some(value: ICPPFunction) if !value.getType.toString.startsWith("?") =>
        cleanType(safeGetType(value.getType.getReturnType))
      case Some(function: IFunction)
          if safeCdtCall(function.getType.getReturnType).exists(isFullyResolved) &&
            resolvedTypeName(function.getType.getReturnType) != Defines.Any =>
        resolvedTypeName(function.getType.getReturnType)
      case _ if declarator.getParent.isInstanceOf[IASTSimpleDeclaration] =>
        cleanType(typeForDeclSpecifier(declarator.getParent.asInstanceOf[IASTSimpleDeclaration].getDeclSpecifier))
      case _ if declarator.getParent.isInstanceOf[IASTFunctionDefinition] =>
        cleanType(typeForDeclSpecifier(declarator.getParent.asInstanceOf[IASTFunctionDefinition].getDeclSpecifier))
      case Some(_: IProblemBinding) if bindsToConstructor(declarator.getName) => Defines.Void
      case _                                                                  => Defines.Any
    }
  }

  private def returnTypeForIASTFunctionDefinition(definition: IASTFunctionDefinition): String = {
    returnTypeForIASTFunctionDeclarator(definition.getDeclarator)
  }

  private def returnTypeForICPPASTLambdaExpression(lambda: ICPPASTLambdaExpression): String = {
    lambda.getDeclarator match {
      case declarator: IASTDeclarator if declarator.getTrailingReturnType != null =>
        typeForDeclSpecifier(declarator.getTrailingReturnType.getDeclSpecifier)
      case _ =>
        safeGetEvaluation(lambda) match {
          case Some(value) if !value.toString.endsWith(": <unknown>")    => cleanType(value.getType.toString)
          case Some(value) if value.getType.isInstanceOf[CPPClosureType] =>
            val closureType = value.getType.asInstanceOf[CPPClosureType]
            closureType.getMethods
              .find(_.toString.startsWith("operator ()"))
              .map(_.getType)
              .collect {
                case t: ICPPFunctionType if t.getReturnType.isInstanceOf[CPPClosureType] => Defines.Function
                case t: ICPPFunctionType => cleanType(safeGetType(t.getReturnType))
              }
              .getOrElse(Defines.Any)
          case _ => Defines.Any
        }
    }
  }

  /** Removes the whitespace of a type name, except where it is part of a valid C type name: `unsigned int`,
    * `long long`, `volatile long`.
    */
  private def replaceWhitespaceAfterKeyword(tpe: String): String = {
    val tokens = tpe.split(' ').filter(_.nonEmpty)
    tokens.indices
      .foldLeft(new StringBuilder) { (name, i) =>
        if (i > 0 && BasicTypeNames.keepsWhitespaceBetween(tokens(i - 1), tokens(i))) name.append(' ')
        name.append(tokens(i))
      }
      .toString
  }

  private def isThisLambdaCapture(tpe: String): Boolean = {
    tpe.startsWith("[*this]") || tpe.startsWith("[this]") || (tpe.startsWith("[") && tpe.contains("this]"))
  }

  private def pointersAsString(spec: IASTDeclSpecifier, parentDecl: IASTDeclarator): String = {
    val tpe = (spec match {
      case simple: IASTSimpleDeclSpecifier => BasicTypeNames.forSimpleDeclSpecifier(simple)
      case _                               => None
    }).getOrElse(typeFor(spec)) match {
      case Defines.Auto => typeFor(parentDecl)
      case other        => other
    }
    if (parentDecl.getPointerOperators.isEmpty) {
      s"$tpe${pointerAndArraySuffix(parentDecl)}"
    } else {
      s"$tpe${pointerAndArraySuffix(parentDecl)}".strip()
    }
  }

  private def pointerAndArraySuffix(declarator: IASTDeclarator): String = {
    val arr = declarator match {
      case p: IASTArrayDeclarator => p.getArrayModifiers.iterator.map(_.getRawSignature).mkString
      case _                      => ""
    }
    val refs = declarator.getPointerOperators
      .map {
        case r: ICPPASTReferenceOperator if r.isRValueReference => "&&"
        case _: ICPPASTReferenceOperator                        => "&"
        case _: IASTPointer                                     => "*"
      }
      .mkString("")
    s"$arr$refs"
  }

  private def safeGetNodeType(node: IASTNode): String = {
    // In case of unresolved includes etc. this may fail throwing an unrecoverable exception
    safeCdtCall(ASTTypeUtil.getNodeType(node)).getOrElse(Defines.Any)
  }

  private def typeForCPPASTFieldReference(f: CPPASTFieldReference): String = {
    safeGetEvaluation(f.getFieldOwner) match {
      case Some(evaluation: EvalBinding) => evaluation.getType.toString
      case _                             => safeGetType(f.getFieldOwner.getExpressionType)
    }
  }

  private def typeForCPPASTFoldExpression(f: CPPASTFoldExpression): String = {
    safeGetEvaluation(f) match {
      case Some(evaluation: EvalFoldExpression) =>
        Try(evaluation.getValue.getEvaluation).toOption match {
          case Some(value: EvalBinary) =>
            // EvalBinary.toString only contains ": " if a nested evaluation (e.g. EvalFixed) contributes
            // one; for folds over non-constant expressions (e.g. function calls) the separator is absent.
            val evalString = value.toString
            val sepIdx     = evalString.indexOf(": ")
            if (sepIdx > 0) evalString.substring(0, sepIdx) else Defines.Any
          case Some(value: EvalBinding) if value.getType.isInstanceOf[ICPPParameterPackType] =>
            value.getType.asInstanceOf[ICPPParameterPackType].getType.toString
          case _ => Defines.Any
        }
      case _ => Defines.Any
    }
  }

  @nowarn
  private def typeForIASTArrayDeclarator(a: IASTArrayDeclarator): String = {
    import org.eclipse.cdt.core.dom.ast.ASTSignatureUtil.getNodeSignature
    val nodeType = safeGetNodeType(a)
    if (nodeType.startsWith("? ")) {
      val tpe = getNodeSignature(a).replace("[]", "").strip()
      val arr = nodeType.replace("? ", "")
      s"$tpe$arr"
    } else if (nodeType.contains("} ") || nodeType.contains(" [")) {
      val tpe = getNodeSignature(a).replace("[]", "").strip()
      val arr = a.getArrayModifiers.map {
        case m if m.getConstantExpression != null => s"[${nodeSignature(m.getConstantExpression)}]"
        case _ if a.getInitializer != null        =>
          a.getInitializer match {
            case l: IASTInitializerList => s"[${l.getSize}]"
            case _                      => "[]"
          }
        case _ => "[]"
      }.mkString
      s"$tpe$arr"
    } else {
      nodeType
    }
  }

  private def typeForCPPASTIdExpression(s: CPPASTIdExpression): String = {
    safeGetEvaluation(s) match {
      case Some(evaluation: EvalMemberAccess) =>
        val deref = if (evaluation.isPointerDeref) "*" else ""
        evaluation.getOwnerType.toString + deref
      case Some(evalBinding: EvalBinding) =>
        evalBinding.getBinding match {
          case m: CPPMethod   => safeGetNodeType(m.getPrimaryDeclaration)
          case f: CPPFunction => safeGetNodeType(f.getDefinition)
          case v: CPPVariable => safeGetNodeType(v.getDefinition)
          case _              => safeGetNodeType(s)
        }
      case _ => safeGetNodeType(s)
    }
  }

  @nowarn
  private def typeForICPPASTConstructorInitializer(c: ICPPASTConstructorInitializer): String = {
    import org.eclipse.cdt.core.dom.ast.ASTSignatureUtil.getNodeSignature
    c.getParent match {
      case initializer: ICPPASTConstructorChainInitializer => fullName(initializer.getMemberInitializerId)
      case _                                               => getNodeSignature(c)
    }
  }

  @nowarn
  private def typeForCPPASTEqualsInitializer(c: CPPASTEqualsInitializer): String = {
    import org.eclipse.cdt.core.dom.ast.ASTSignatureUtil.getNodeSignature
    c.getInitializerClause match {
      case initializer: ICPPASTFunctionCallExpression
          if initializer.getFunctionNameExpression.isInstanceOf[CPPASTIdExpression] =>
        val name = initializer.getFunctionNameExpression.asInstanceOf[CPPASTIdExpression]
        typeForCPPASTIdExpression(name)
      case _ =>
        getNodeSignature(c)
    }
  }

  private def typeForCPPAstNamedTypeSpecifier(s: ICPPASTNamedTypeSpecifier): String = {
    safeGetBinding(s) match {
      // An alias template instance is an ICPPSpecialization, but unlike the other specializations
      // its toString is the debug rendering `Alias -> aliasedType` rather than a type name.
      case Some(alias: ICPPAliasTemplateInstance) => safeGetType(alias.getType)
      case Some(spec: ICPPSpecialization)         => spec.toString
      case Some(n: ICPPBinding)                   => typeQualifiedName(n)
      case Some(other: IBinding)                  => other.toString
      case _ if s.getName != null                 => ASTStringUtil.getQualifiedName(s.getName)
      case _                                      => s.getRawSignature
    }
  }

}
