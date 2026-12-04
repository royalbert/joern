package io.joern.c2cpg.astcreation

import io.joern.c2cpg.passes.FunctionDeclNodePass
import io.joern.x2cpg.Ast
import io.joern.x2cpg.AstEdge
import io.shiftleft.codepropertygraph.generated.nodes.*
import io.shiftleft.codepropertygraph.generated.{DispatchTypes, EvaluationStrategies}
import io.shiftleft.semanticcpg.language.types.structure.NamespaceTraversal
import org.eclipse.cdt.core.dom.ast.{
  IASTBinaryExpression,
  IASTExpression,
  IASTImageLocation,
  IASTMacroExpansionLocation,
  IASTNode,
  IASTPreprocessorMacroDefinition,
  IASTTypeId
}
import org.eclipse.cdt.internal.core.dom.parser.ASTNode
import org.eclipse.cdt.internal.core.model.ASTStringUtil
import org.eclipse.cdt.internal.core.parser.scanner.ILocationResolver

import scala.annotation.nowarn
import scala.annotation.tailrec
import scala.collection.mutable

trait MacroHandler { this: AstCreator =>

  private val nodeOffsetMacroPairs: mutable.Stack[(Int, IASTPreprocessorMacroDefinition)] = {
    mutable.Stack.from(
      cdtAst.getNodeLocations.toList
        .collect { case exp: IASTMacroExpansionLocation =>
          (exp.asFileLocation().getNodeOffset, exp.getExpansion.getMacroDefinition)
        }
        .sortBy(_._1)
    )
  }

  /** The root of the AST created for each expression and type id of the file that a macro expansion produced, so that a
    * macro call can find the nodes of its arguments.
    */
  private val macroExpressionAsts: java.util.IdentityHashMap[IASTNode, NewNode] = new java.util.IdentityHashMap()

  /** Records `root` as the node created for the type id `typeId`, if a macro expansion produced it, so that a macro
    * call whose argument is a type, as in `sizeof(type)`, finds it.
    */
  private[astcreation] def registerMacroTypeId(typeId: IASTTypeId, root: NewNode): Unit = {
    if (isExpandedFromMacro(typeId)) macroExpressionAsts.put(typeId, root)
  }

  /** For the given node, determine if it is expanded from a macro, and if so, create a Call node to represent the macro
    * invocation and attach `ast` as its child.
    */
  def asChildOfMacroCall(node: IASTNode, ast: Ast): Ast = {
    // If a macro in a header file contained a method definition already seen in some
    // source file we skipped that during the previous AST creation and returned an empty AST.
    if (ast.root.isEmpty && isExpandedFromMacro(node)) return ast
    // We do nothing for locals only.
    if (ast.nodes.size == 1 && ast.root.exists(_.isInstanceOf[NewLocal])) return ast
    (node, ast.root) match {
      case (expression: IASTExpression, Some(root)) if isExpandedFromMacro(expression) =>
        macroExpressionAsts.put(expression, root)
      case _ =>
    }
    // Otherwise, we create the synthetic call AST.
    val matchingMacro = extractMatchingMacro(node)
    val macroCallAst  = matchingMacro.map { case (mac, location, args) =>
      createMacroCallAst(ast, node, mac, location, args)
    }
    macroCallAst match {
      case Some(callAst) =>
        // We need to wrap the AST as it may contain CPG nodes not being allowed
        // to be connected via AST edges under a CALL. E.g., LOCALs but only if it is not already a BLOCK.
        val childAst = ast.root match {
          case Some(_: NewBlock) => ast
          case _                 => blockAst(blockNode(node), List(ast))
        }
        setArgumentIndices(List(childAst), callAst.argEdges.size + 1)
        callAst.withChild(childAst)
      case None => ast
    }
  }

  /** For the given node, determine if it is expanded from a macro, and if so, find the first matching (offset, macro)
    * pair in nodeOffsetMacroPairs, removing non-matching elements from the start of nodeOffsetMacroPairs. Returns
    * (Some(macroDefinition, arguments)) if a macro definition matches and None otherwise.
    */
  private def extractMatchingMacro(
    node: IASTNode
  ): Option[(IASTPreprocessorMacroDefinition, IASTMacroExpansionLocation, MacroCallArguments)] = {
    // CDT can hand us nodes without a file location (e.g., operands detached during its ambiguity resolution).
    // Such a node cannot be matched against the macro expansion offsets.
    val nodeFileLocation = Option(node.getFileLocation) match {
      case Some(loc) => loc
      case None      => return None
    }
    val expansionLocations = expandedFromMacro(node).filterNot(isExpandedFrom(node.getParent, _))
    val nodeOffset         = nodeFileLocation.getNodeOffset
    var matchingMacro = Option.empty[(IASTPreprocessorMacroDefinition, IASTMacroExpansionLocation, MacroCallArguments)]

    expansionLocations.foreach { macroLocation =>
      while (matchingMacro.isEmpty && nodeOffsetMacroPairs.headOption.exists(_._1 <= nodeOffset)) {
        val (_, macroDefinition) = nodeOffsetMacroPairs.pop()
        val macroExpansionName   = ASTStringUtil.getSimpleName(macroLocation.getExpansion.getMacroDefinition.getName)
        val macroDefinitionName  = ASTStringUtil.getSimpleName(macroDefinition.getName)
        if (macroExpansionName == macroDefinitionName) {
          val arguments = new MacroArgumentExtractor(cdtAst, nodeFileLocation).getArguments
          matchingMacro = Option((macroDefinition, macroLocation, arguments))
        }
      }
    }

    matchingMacro
  }

  /** Determine whether `node` is expanded from the macro expansion at `loc`.
    */
  private def isExpandedFrom(node: IASTNode, loc: IASTMacroExpansionLocation): Boolean = {
    expandedFromMacro(node).exists(_.getExpansion.getMacroDefinition == loc.getExpansion.getMacroDefinition)
  }

  /** Create an AST that represents a macro expansion as a call. The AST is rooted in a CALL node and contains subtrees
    * for arguments. These are also connected to the AST via ARGUMENT edges. We include line number information in the
    * CALL node that is picked up by the MethodStubCreator.
    */
  private def createMacroCallAst(
    ast: Ast,
    node: IASTNode,
    macroDef: IASTPreprocessorMacroDefinition,
    macroLocation: IASTMacroExpansionLocation,
    arguments: MacroCallArguments
  ): Ast = {
    val macroDefName     = shortName(macroDef)
    val code             = node.getRawSignature.stripSuffix(";")
    val typeFullName     = registerType(typeFor(node))
    val argAsts          = argumentTrees(node, macroLocation, arguments.arguments, ast).map(_.getOrElse(Ast()))
    val signature        = s"$typeFullName(${arguments.parameterCount})"
    val fileName_        = fileName(macroDef)
    val macroDefFullName = s"$fileName_:$macroDefName:$signature"

    val callNode_ =
      callNode(node, code, macroDefName, macroDefFullName, DispatchTypes.INLINED, Some(signature), Some(typeFullName))

    // we stub the corresponding method manually because we want different line/column information
    // (call information from the actual AST node but the method gets the IASTPreprocessorMacroDefinition information)
    createMacroMethodStub(
      macroDefName,
      macroDefFullName,
      signature,
      typeFullName,
      fileName_,
      arguments.parameterCount,
      arguments.isVariadic,
      macroDef
    )

    callAst(callNode_, argAsts)
  }

  private def createMacroMethodStub(
    name: String,
    fullName: String,
    signature: String,
    typeFullName: String,
    fileName: String,
    parameterCount: Int,
    isVariadic: Boolean,
    macroDef: IASTPreprocessorMacroDefinition
  ): Unit = {
    val parentNode: NewTypeDecl = methodAstParentStack.collectFirst {
      // just like actual macros we put the method stub for it top-level
      case t: NewTypeDecl if t.name == NamespaceTraversal.globalNamespaceName => t
    }.get
    val astParentFullName = parentNode.fullName
    val astParentType     = parentNode.label
    val code_             = code(macroDef)

    val lineNumber      = line(macroDef)
    val columnNumber    = column(macroDef)
    val lineNumberEnd   = lineEnd(macroDef)
    val columnNumberEnd = columnEnd(macroDef)
    val offset_         = offset(macroDef)

    val parameter = (1 to parameterCount).map { index =>
      val nameAndCode = s"p$index"
      new FunctionDeclNodePass.ParameterInfo(
        name = nameAndCode,
        code = nameAndCode,
        index = index,
        isVariadic = isVariadic && index == parameterCount,
        evaluationStrategy = EvaluationStrategies.BY_VALUE,
        lineNumber = lineNumber,
        columnNumber = columnNumber,
        typeFullName = Defines.Any
      )
    }

    val methodInfo = FunctionDeclNodePass.MethodInfo(
      name = name,
      code = code_,
      fileName = filename,
      returnType = typeFullName,
      astParentType = astParentType,
      astParentFullName = astParentFullName,
      lineNumber = lineNumber,
      columnNumber = columnNumber,
      lineNumberEnd = lineNumberEnd,
      columnNumberEnd = columnNumberEnd,
      signature = signature,
      offset = offset_,
      parameter = parameter,
      modifier = Nil,
      isExternal = true
    )
    registerMethodDeclaration(fullName, methodInfo)
  }

  /** For each argument of the macro call, a copy of the subtree that the argument became in the expansion `ast`, if
    * there is one: the outermost expression or type id of the expansion that has exactly the argument's tokens. CDT's
    * image location of such an expression is the argument's text in the file. Where the argument uses a macro, the
    * tokens of that macro's expansion have no place in the file, so the expression is instead one with as many tokens
    * as the expanded argument, all from the argument or from macros, and the same code as the expanded argument. An
    * argument that the expansion only uses with `#` or `##`, or not at all, has no such expression. Each identifier in
    * a copy refers to what the identifier it copies refers to.
    */
  private def argumentTrees(
    node: IASTNode,
    macroLocation: IASTMacroExpansionLocation,
    arguments: List[Option[MacroArgumentSpan]],
    ast: Ast
  ): List[Option[Ast]] = {
    val argumentsByTokenCount = arguments.zipWithIndex
      .collect { case (Some(span), index) => index -> span }
      .groupBy { case (_, span) => span.tokenCount }
    val argumentCount   = arguments.count(_.isDefined)
    val argumentRoots   = mutable.Map.empty[Int, NewNode]
    lazy val nodesOfAst = {
      val nodes = java.util.Collections.newSetFromMap[NewNode](new java.util.IdentityHashMap())
      ast.nodes.foreach(nodes.add)
      nodes
    }
    val expansion                             = macroLocation.getExpansion
    def inExpansion(child: IASTNode): Boolean = Option(child.getNodeLocations).exists(_.exists {
      case location: IASTMacroExpansionLocation => location.getExpansion == expansion
      case _                                    => false
    })
    val toVisit = mutable.Stack[IASTNode](node)
    while (toVisit.nonEmpty && argumentRoots.size < argumentCount) {
      val current  = toVisit.pop()
      val argument = current match {
        case expression: ASTNode if expression.isInstanceOf[IASTExpression] || expression.isInstanceOf[IASTTypeId] =>
          val candidates = argumentsByTokenCount.getOrElse(expression.getLength, Nil).filterNot { case (index, _) =>
            argumentRoots.contains(index)
          }
          lazy val root = Option(macroExpressionAsts.get(expression)).filter(nodesOfAst.contains)
          candidates.collectFirst {
            case (index, span) if root.isDefined && isArgumentExpression(expression, root.get, span) =>
              index -> root.get
          }
        case _ => None
      }
      argument match {
        case Some((index, root)) => argumentRoots(index) = root
        case None                => toVisit.pushAll(current.getChildren.reverseIterator.filter(inExpansion))
      }
    }
    lazy val astChildren = ast.edges.groupBy(_.src)
    arguments.indices.toList.map { index =>
      argumentRoots.get(index).map { root =>
        val copy = ast.subTreeCopy(root.asInstanceOf[AstNodeNew], index + 1)
        referLikeOriginals(astChildren, root, copy)
        copy
      }
    }
  }

  private def isArgumentExpression(expression: ASTNode, root: NewNode, span: MacroArgumentSpan) = {
    span.expandedText match {
      case None =>
        Option(expression.getImageLocation).exists { image =>
          image.getLocationKind == IASTImageLocation.ARGUMENT_TO_MACRO_EXPANSION &&
          image.getFileName == span.fileName && image.getNodeOffset == span.offset && image.getNodeLength == span.length
        }
      case Some(expandedText) =>
        comparableCode(expandedText) == comparableCode(untaggedCode(root)) && hasOnlyTokensOf(expression, span)
    }
  }

  /** Whether each token of `expression` that comes from the file lies in the argument `span`. */
  private def hasOnlyTokensOf(expression: ASTNode, span: MacroArgumentSpan): Boolean = {
    val resolver = cdtAst.getAdapter(classOf[ILocationResolver])
    (0 until expression.getLength).forall { index =>
      Option(resolver.getImageLocation(expression.getOffset + index, 1)).forall { image =>
        image.getLocationKind != IASTImageLocation.ARGUMENT_TO_MACRO_EXPANSION || (
          image.getFileName == span.fileName && image.getNodeOffset >= span.offset &&
            image.getNodeOffset + image.getNodeLength <= span.offset + span.length
        )
      }
    }
  }

  /** The code of `node`, for an identifier without the tag in front of the name of a global or an unresolved variable,
    * as in `<global> g`. An argument's text has no such tag.
    */
  private def untaggedCode(node: NewNode): String = node match {
    case identifier: NewIdentifier =>
      identifier.code.stripPrefix(s"${Defines.GlobalTag} ").stripPrefix(s"${Defines.UnknownTag} ")
    case expression: ExpressionNew => expression.code
    case _                         => ""
  }

  /** The expanded argument is its tokens separated by spaces (`foo ( p , q )`); a node's code is CDT's signature of the
    * expanded expression, which spaces some tokens and not others (`foo(p, q)`). c2cpg creates no node for brackets, so
    * the node for `(p)` is `p`. Both are compared without whitespace and without brackets that enclose the whole text.
    */
  private def comparableCode(code: String): String = withoutEnclosingBrackets(code.filterNot(_.isWhitespace))

  @tailrec
  private def withoutEnclosingBrackets(code: String): String = {
    if (code.startsWith("(") && closingBracketIndex(code) == code.length - 1) {
      withoutEnclosingBrackets(code.substring(1, code.length - 1))
    } else {
      code
    }
  }

  /** The index of the bracket that closes the one `code` starts with, or -1. */
  private def closingBracketIndex(code: String): Int = {
    var depth = 0
    code.indices
      .find { index =>
        code(index) match {
          case '(' => depth += 1
          case ')' => depth -= 1
          case _   =>
        }
        depth == 0
      }
      .getOrElse(-1)
  }

  /** Registers each identifier in `copy`, the copy of the subtree rooted in `root`, as a reference that resolves like
    * the identifier it copies. `Ast.subTreeCopy` lists the nodes of the copy in the pre-order of the original subtree.
    */
  private def referLikeOriginals(children: Map[NewNode, collection.Seq[AstEdge]], root: NewNode, copy: Ast): Unit = {
    val original = mutable.ListBuffer.empty[NewNode]
    val toVisit  = mutable.Stack[NewNode](root)
    while (toVisit.nonEmpty) {
      val current = toVisit.pop()
      original.append(current)
      toVisit.pushAll(children.getOrElse(current, Nil).map(_.dst).reverseIterator)
    }
    original.iterator.zip(copy.nodes.iterator).foreach {
      case (originalIdentifier: NewIdentifier, copiedIdentifier: NewIdentifier) =>
        scope.addVariableReferenceLike(originalIdentifier, copiedIdentifier)
      case _ =>
    }
  }

  private def isExpandedFromMacro(node: IASTNode): Boolean = expandedFromMacro(node).nonEmpty

  private def expandedFromMacro(node: IASTNode): Option[IASTMacroExpansionLocation] = {
    val rawLocations = node.getNodeLocations
    if (rawLocations == null || rawLocations.isEmpty) return None
    val locations       = rawLocations.toList
    val locationsSorted = node match {
      // For binary expressions the expansion locations may occur in any order.
      // We manually sort them here to ignore this.
      // TODO: This may also happen with other expressions that allow for multiple sub elements.
      case _: IASTBinaryExpression => locations.sortBy(_.isInstanceOf[IASTMacroExpansionLocation])
      case _                       => locations
    }
    locationsSorted match {
      case (head: IASTMacroExpansionLocation) :: _ => Option(head)
      case _                                       => None
    }
  }

  /** The CDT utility method is unfortunately in a class that is marked as deprecated, however, this is because the CDT
    * team would like to discourage its use but at the same time does not plan to remove this code.
    */
  @nowarn
  def nodeSignature(node: IASTNode): String = {
    import org.eclipse.cdt.core.dom.ast.ASTSignatureUtil.getNodeSignature
    if (isExpandedFromMacro(node)) {
      val sig = getNodeSignature(node)
      if (sig.isEmpty) {
        node.getRawSignature
      } else {
        sig
      }
    } else {
      node.getRawSignature
    }
  }

}
