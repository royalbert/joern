package io.joern.c2cpg.passes

import io.joern.c2cpg.Config
import io.joern.x2cpg.passes.frontend.MetaDataPass
import io.joern.x2cpg.{Ast, Defines, ValidationMode}
import io.shiftleft.codepropertygraph.generated.*
import io.shiftleft.codepropertygraph.generated.nodes.*
import io.shiftleft.passes.CpgPass
import io.shiftleft.semanticcpg.language.*
import io.shiftleft.semanticcpg.language.types.structure.NamespaceTraversal
import org.apache.commons.lang3.StringUtils

object FunctionDeclNodePass {

  final case class MethodInfo(
    name: String,
    code: String,
    fileName: String,
    returnType: String,
    astParentType: String,
    astParentFullName: String,
    lineNumber: Option[Int],
    columnNumber: Option[Int],
    lineNumberEnd: Option[Int],
    columnNumberEnd: Option[Int],
    signature: String,
    offset: Option[(Int, Int)],
    parameter: Seq[ParameterInfo],
    modifier: Seq[String],
    isExternal: Boolean
  )

  final class ParameterInfo(
    val name: String,
    var code: String,
    val index: Int,
    var isVariadic: Boolean,
    val evaluationStrategy: String,
    val lineNumber: Option[Int],
    val columnNumber: Option[Int],
    val typeFullName: String
  )

}

class FunctionDeclNodePass private[c2cpg] (
  cpg: Cpg,
  methodDeclarations: Map[String, FunctionDeclNodePass.MethodInfo],
  config: Config,
  overrideSignatures: Seq[(String, String)]
) extends CpgPass(cpg) {

  def this(cpg: Cpg, methodDeclarations: Map[String, FunctionDeclNodePass.MethodInfo], config: Config) =
    this(cpg, methodDeclarations, config, Seq.empty)

  import FunctionDeclNodePass.*

  private implicit val schemaValidation: ValidationMode = config.schemaValidation

  override def run(dstGraph: DiffGraphBuilder): Unit = {
    stubMethods(dstGraph)
    createMissingCppBindings(dstGraph)
    createOverrideBindings(dstGraph)
    createMissingCppMethodAstEdges(dstGraph)
  }

  /** The full name of the type a C++ method's full name puts it in: `T` for `T.name:signature`, and for an explicit
    * specialization of a member function template, `T.name<arguments>:signature`.
    */
  private def ownerFullName(method: Method): Option[String] = {
    val signatureSuffix = s":${method.signature}"
    val nameSuffix      = s".${method.name}"
    Option
      .when(method.signature.nonEmpty && method.fullName.endsWith(signatureSuffix)) {
        method.fullName.stripSuffix(signatureSuffix)
      }
      .flatMap { qualifiedName =>
        Seq(qualifiedName, withoutTrailingTemplateArguments(qualifiedName)).find(_.endsWith(nameSuffix))
      }
      .map(_.stripSuffix(nameSuffix))
  }

  private def withoutTrailingTemplateArguments(name: String): String = {
    if (!name.endsWith(">")) name
    else {
      val opening = name.indices.reverse
        .scanLeft((0, -1)) { case ((nesting, _), index) =>
          name(index) match {
            case '>' => (nesting + 1, index)
            case '<' => (nesting - 1, index)
            case _   => (nesting, index)
          }
        }
        .collectFirst { case (0, index) if index >= 0 => index }
      opening.map(name.substring(0, _)).getOrElse(name)
    }
  }

  private def parentTypeDeclForMethod(method: Method): Option[TypeDecl] = {
    ownerFullName(method).flatMap(typeDeclFullName => cpg.typeDecl.fullNameExact(typeDeclFullName).headOption)
  }

  private def isCppMethod(method: Method): Boolean = {
    !method.name.startsWith(io.joern.x2cpg.Defines.ClosurePrefix) && ownerFullName(method).isDefined
  }

  private def createMissingCppMethodAstEdges(dstGraph: DiffGraphBuilder): Unit = {
    for {
      method <- cpg.method.internal.not(_.astIn)
      if method.filename.nonEmpty &&
        method.filename != PropertyDefaults.Filename &&
        cpg.typeDecl.fullNameExact(method.astParentFullName).isEmpty
    } {
      val fileGlobalMethodName = MetaDataPass.getGlobalNamespaceBlockFullName(Some(method.filename))
      dstGraph.setNodeProperty(method, PropertyNames.AstParentFullName, fileGlobalMethodName)
      dstGraph.setNodeProperty(method, PropertyNames.AstParentType, Method.Label)
    }
  }

  private def createMissingCppBindings(dstGraph: DiffGraphBuilder): Unit = {
    for {
      method <- cpg.method
        .nameNot(NamespaceTraversal.globalNamespaceName)
        .where(_.parameter.index(0))
        .not(_.isPrivate)
        .filter(isCppMethod)
      parentTypeDecl <- parentTypeDeclForMethod(method)
      if !parentTypeDecl.bindsOut.refOut.contains(method)
    } {
      // create new binding at proper typeDecl
      val functionBinding = NewBinding().name(method.name).methodFullName(method.fullName).signature(method.signature)
      dstGraph.addNode(functionBinding)
      dstGraph.addEdge(parentTypeDecl, functionBinding, EdgeTypes.BINDS)
      dstGraph.addEdge(functionBinding, method, EdgeTypes.REF)
    }
  }

  /** A binding, in an override's class, under the signature of the member of a class template instance it overrides
    * (`v` and `int(T)` for `D.v:int(int)` in `struct D : Box<int>`), through which a virtual call named by that member
    * finds the override.
    */
  private def createOverrideBindings(dstGraph: DiffGraphBuilder): Unit = {
    for {
      (fullName, signature) <- overrideSignatures
      method                <- cpg.method.fullNameExact(fullName).isExternal(false).headOption
      parentTypeDecl        <- parentTypeDeclForMethod(method)
      if !parentTypeDecl.bindsOut.exists(binding => binding.name == method.name && binding.signature == signature)
    } {
      val functionBinding = NewBinding().name(method.name).methodFullName(method.fullName).signature(signature)
      dstGraph.addNode(functionBinding)
      dstGraph.addEdge(parentTypeDecl, functionBinding, EdgeTypes.BINDS)
      dstGraph.addEdge(functionBinding, method, EdgeTypes.REF)
    }
  }

  /** The internal C++ methods by the part of their full name before the signature. */
  private lazy val methodsByQualifiedName: Map[String, List[Method]] =
    cpg.method.isExternal(false).l.filter(isCppMethodName).groupBy(qualifiedPart)

  private def isCppMethodName(method: Method): Boolean =
    method.signature.nonEmpty && method.fullName.endsWith(s":${method.signature}")

  private def qualifiedPart(method: Method): String = method.fullName.stripSuffix(s":${method.signature}")

  /** The one definition a declaration of a non-template C++ function is, where the declaration's return type is deduced
    * and its unit cannot see it (`auto mk();` reads `mk:ANY()`): a non-template function is identified by its qualified
    * name and parameter types ([defns.signature]), so a definition with that name and those parameters (`mk:int()`) is
    * this function. `None` where no definition, or more than one, matches.
    */
  private def definitionOfDeducedReturn(fullName: String, methodNodeInfo: MethodInfo): Option[Method] = {
    val signature        = methodNodeInfo.signature
    val deducedPrefix    = s"${Defines.Any}("
    val isTemplate       = signature.contains("<template<")
    val isCppDeclaration = signature.nonEmpty && fullName.endsWith(s":$signature")
    if (!signature.startsWith(deducedPrefix) || isTemplate || !isCppDeclaration) None
    else {
      val parameters = signature.stripPrefix(Defines.Any)
      val candidates = methodsByQualifiedName.getOrElse(fullName.stripSuffix(s":$signature"), Nil).filter { method =>
        method.signature.endsWith(parameters) && method.signature.length > parameters.length &&
        !method.signature.startsWith(deducedPrefix)
      }
      candidates match {
        case List(definition) => Some(definition)
        case _                => None
      }
    }
  }

  private def stubMethods(dstGraph: DiffGraphBuilder): Unit = {
    methodDeclarations.foreach {
      case (fullName, methodNodeInfo) if definitionOfDeducedReturn(fullName, methodNodeInfo).isDefined =>
        // the declaration is that definition: its calls are named as the definition's METHOD
        val definition = definitionOfDeducedReturn(fullName, methodNodeInfo).get
        cpg.call.methodFullNameExact(fullName).foreach { call =>
          dstGraph.setNodeProperty(call, PropertyNames.MethodFullName, definition.fullName)
          dstGraph.setNodeProperty(call, PropertyNames.Signature, definition.signature)
        }
      case (fullName, methodNodeInfo) =>
        val methodNode_    = methodNode(fullName, methodNodeInfo)
        val parameterNodes = methodNodeInfo.parameter.map(parameter => Ast(parameterInNode(parameter)))
        val stubAst        =
          methodStubAst(
            methodNode_,
            parameterNodes,
            methodReturnNode(methodNodeInfo.returnType, methodNodeInfo.lineNumber, methodNodeInfo.columnNumber),
            methodNodeInfo.modifier.map(modifier => Ast(NewModifier().modifierType(modifier)))
          )
        val typeDeclAst = createFunctionTypeAndTypeDecl(
          methodNodeInfo,
          methodNode_,
          methodNodeInfo.name,
          fullName,
          methodNodeInfo.signature,
          dstGraph
        )
        Ast.storeInDiffGraph(stubAst, dstGraph)
        Ast.storeInDiffGraph(typeDeclAst, dstGraph)
    }
  }

  private def methodNode(fullName: String, methodNodeInfo: MethodInfo): NewMethod = {
    val node_ =
      NewMethod()
        .name(StringUtils.normalizeSpace(methodNodeInfo.name))
        .code(methodNodeInfo.code)
        .fullName(StringUtils.normalizeSpace(fullName))
        .filename(methodNodeInfo.fileName)
        .astParentType(methodNodeInfo.astParentType)
        .astParentFullName(methodNodeInfo.astParentFullName)
        .isExternal(methodNodeInfo.isExternal)
        .lineNumber(methodNodeInfo.lineNumber)
        .columnNumber(methodNodeInfo.columnNumber)
        .lineNumberEnd(methodNodeInfo.lineNumberEnd)
        .columnNumberEnd(methodNodeInfo.columnNumberEnd)
        .signature(StringUtils.normalizeSpace(methodNodeInfo.signature))
    methodNodeInfo.offset.foreach { case (offset, offsetEnd) =>
      node_.offset(offset).offsetEnd(offsetEnd)
    }
    node_
  }

  private def parameterInNode(parameterNodeInfo: ParameterInfo): NewMethodParameterIn = {
    NewMethodParameterIn()
      .name(parameterNodeInfo.name)
      .code(parameterNodeInfo.code)
      .index(parameterNodeInfo.index)
      .order(parameterNodeInfo.index)
      .isVariadic(parameterNodeInfo.isVariadic)
      .evaluationStrategy(parameterNodeInfo.evaluationStrategy)
      .lineNumber(parameterNodeInfo.lineNumber)
      .columnNumber(parameterNodeInfo.columnNumber)
      .typeFullName(parameterNodeInfo.typeFullName)
  }

  private def methodReturnNode(typeFullName: String, line: Option[Int], column: Option[Int]): NewMethodReturn =
    NewMethodReturn()
      .typeFullName(typeFullName)
      .code("RET")
      .evaluationStrategy(EvaluationStrategies.BY_VALUE)
      .lineNumber(line)
      .columnNumber(column)

  private def methodStubAst(
    method: NewMethod,
    parameters: Seq[Ast],
    methodReturn: NewMethodReturn,
    modifier: Seq[Ast]
  ): Ast =
    Ast(method)
      .withChildren(parameters)
      .withChild(Ast(NewBlock().typeFullName(Defines.Any)))
      .withChildren(modifier)
      .withChild(Ast(methodReturn))

  private def createFunctionTypeAndTypeDecl(
    methodInfo: MethodInfo,
    method: NewMethod,
    methodName: String,
    methodFullName: String,
    signature: String,
    dstGraph: DiffGraphBuilder
  ): Ast = {
    val normalizedName     = StringUtils.normalizeSpace(methodName)
    val normalizedFullName = StringUtils.normalizeSpace(methodFullName)

    if (methodInfo.astParentType == NodeTypes.TYPE_DECL) {
      val parentTypeDecl = cpg.typeDecl.fullNameExact(methodInfo.astParentFullName).headOption
      parentTypeDecl
        .map { typeDecl =>
          val functionBinding =
            NewBinding().name(normalizedName).methodFullName(normalizedFullName).signature(signature)
          dstGraph.addEdge(typeDecl, functionBinding, EdgeTypes.BINDS)
          Ast(functionBinding).withRefEdge(functionBinding, method)
        }
        .getOrElse(Ast())
    } else {
      val typeDecl = typeDeclNode(
        normalizedName,
        normalizedFullName,
        method.filename,
        normalizedName,
        methodInfo.astParentType,
        methodInfo.astParentFullName,
        methodInfo.lineNumber,
        methodInfo.columnNumber,
        methodInfo.offset,
        methodInfo.isExternal
      )
      Ast.storeInDiffGraph(Ast(typeDecl), dstGraph)
      method.astParentFullName = typeDecl.fullName
      method.astParentType = typeDecl.label
      val functionBinding = NewBinding().name(normalizedName).methodFullName(normalizedFullName).signature(signature)
      Ast(functionBinding).withBindsEdge(typeDecl, functionBinding).withRefEdge(functionBinding, method)
    }
  }

  private def typeDeclNode(
    name: String,
    fullName: String,
    filename: String,
    code: String,
    astParentType: String,
    astParentFullName: String,
    line: Option[Int],
    column: Option[Int],
    offset: Option[(Int, Int)],
    isExternal: Boolean
  ): NewTypeDecl = {
    val node_ = NewTypeDecl()
      .name(name)
      .fullName(fullName)
      .code(code)
      .isExternal(isExternal)
      .filename(filename)
      .astParentType(astParentType)
      .astParentFullName(astParentFullName)
      .lineNumber(line)
      .columnNumber(column)
    offset.foreach { case (offset, offsetEnd) =>
      node_.offset(offset).offsetEnd(offsetEnd)
    }
    node_
  }

}
