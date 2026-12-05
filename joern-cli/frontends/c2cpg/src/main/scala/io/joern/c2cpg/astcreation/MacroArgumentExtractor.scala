package io.joern.c2cpg.astcreation

import org.eclipse.cdt.core.dom.ast.*
import org.eclipse.cdt.core.parser.IToken
import org.eclipse.cdt.core.parser.util.CharArrayMap
import org.eclipse.cdt.internal.core.parser.scanner.*
import org.eclipse.cdt.internal.core.parser.scanner.Lexer.LexerOptions

import scala.annotation.nowarn
import scala.collection.mutable

/** One argument as written in a macro call.
  *
  * @param fileName
  *   the file of the macro call.
  * @param offset
  *   the offset of the argument's first token in the file.
  * @param length
  *   the length of the argument's text in the file, from its first token to its last.
  * @param tokenCount
  *   the number of tokens of the argument once the macros it uses are expanded.
  * @param expandedText
  *   the argument's tokens, separated by spaces, once the macros it uses are expanded; only for an argument that uses a
  *   macro.
  */
private[c2cpg] case class MacroArgumentSpan(
  fileName: String,
  offset: Int,
  length: Int,
  tokenCount: Int,
  expandedText: Option[String]
)

/** The arguments of a macro call.
  *
  * @param parameterCount
  *   the number of parameters of the macro; a variadic macro's `...` counts as one.
  * @param isVariadic
  *   whether the macro's last parameter is `...` (or a named variadic parameter).
  * @param arguments
  *   each argument as written in the call, in order, with `None` for an empty one. The arguments that a variadic
  *   macro's `...` takes are listed one by one.
  */
private[c2cpg] case class MacroCallArguments(
  parameterCount: Int,
  isVariadic: Boolean,
  arguments: List[Option[MacroArgumentSpan]]
)

/** Utility class that obtains the arguments of the macro at `loc` of the translation unit `tu` (we used CDT's naming
  * convention here.) The way this works is by performing macro expansion using CDT's `MacroExpander`, which accepts a
  * `MacroExpansionTracker`, which is informed of the tokens of the macro call and of its arguments as they are
  * determined.
  *
  * By supplying a custom tracker that inherits from `MacroExpansionTracker`, we record the tokens of the macro call
  * itself and its arguments with the macros they use expanded. The tokens give each argument's place in the file. We
  * wrap this rather complicated way of accessing the macro arguments in the single public method `getArguments` of the
  * `MacroArgumentExtractor`.
  */
class MacroArgumentExtractor(tu: IASTTranslationUnit, loc: IASTFileLocation) {

  private[c2cpg] def getArguments: MacroCallArguments = {
    val resolver  = tu.getAdapter(classOf[ILocationResolver])
    val expansion = resolver.getMacroExpansions(loc).headOption
    expansion match {
      case Some(exp) =>
        val dictionary: CharArrayMap[PreprocessorMacro] = createDictionary(exp)
        val lexerOptions                                = tu.getAdapter(classOf[LexerOptions])
        val expander       = new MacroExpander(ILexerLog.NULL, dictionary, null, lexerOptions)
        val tracker        = new C2CpgMacroExpansionTracker(Integer.MAX_VALUE)
        val source: String = resolver.getUnpreprocessedSignature(loc).mkString("")
        val refLoc         = exp.getFileLocation
        val input          = source.slice(0, refLoc.getNodeLength)
        val enclosing      = tu.getNodeSelector(null).findEnclosingNode(-1, 2)
        val isPPCondition  = enclosing.isInstanceOf[IASTPreprocessorIfStatement] || enclosing
          .isInstanceOf[IASTPreprocessorElifStatement]
        expander.expand(input, tracker, tu.getFilePath, refLoc.getStartingLineNumber, isPPCondition)
        val isVariadic = exp.getMacroReference.getBinding match {
          case calledMacro: PreprocessorMacro => calledMacro.hasVarArgs != FunctionStyleMacro.NO_VAARGS
          case _                              => false
        }
        val parameterCount = tracker.expandedArguments.size
        val expanded       = expandedWrittenArguments(tracker.expandedArguments.toList, isVariadic)
        val written        = writtenArguments(tracker.callTokens.toList, parameterCount)
        val arguments      = written.zipWithIndex.map { case (argument, index) =>
          argument.map { case (span, tokens) =>
            Option.when(expanded.size == written.size)(expanded(index)) match {
              case Some(expandedTokens)
                  if expandedTokens.nonEmpty && expandedTokens.map(_.getImage) != tokens.map(_.getImage) =>
                span.copy(
                  tokenCount = expandedTokens.size,
                  expandedText = Some(expandedTokens.map(_.getImage).mkString(" "))
                )
              case _ => span
            }
          }
        }
        MacroCallArguments(parameterCount, isVariadic, arguments)
      case None => MacroCallArguments(0, isVariadic = false, Nil)
    }
  }

  /** Splits the tokens of the macro call `NAME ( ... )` at the commas between its brackets that no other bracket
    * encloses. A call without tokens between its brackets has one empty argument, or none if the macro has no
    * parameters.
    */
  private def writtenArguments(
    callTokens: List[IToken],
    parameterCount: Int
  ): List[Option[(MacroArgumentSpan, List[IToken])]] = {
    val insideBrackets = callTokens.dropWhile(_.getType != IToken.tLPAREN).drop(1).dropRight(1)
    if (insideBrackets.isEmpty) {
      if (parameterCount == 0) Nil else List(None)
    } else {
      splitAtCommas(insideBrackets).map { tokens =>
        Option.when(tokens.nonEmpty) {
          val start = tokens.head.getOffset
          val span  = MacroArgumentSpan(
            loc.getFileName,
            loc.getNodeOffset + start,
            tokens.last.getEndOffset - start,
            tokens.size,
            None
          )
          (span, tokens)
        }
      }
    }
  }

  /** The tokens of each written argument once its macros are expanded. The arguments that a variadic macro's `...`
    * takes are expanded together, so they are split at their commas; when it takes none, there is nothing to split.
    */
  private def expandedWrittenArguments(
    expandedArguments: List[List[IToken]],
    isVariadic: Boolean
  ): List[List[IToken]] = {
    if (isVariadic && expandedArguments.nonEmpty) {
      val variadicArguments = expandedArguments.last
      expandedArguments.init ++ (if (variadicArguments.isEmpty) Nil else splitAtCommas(variadicArguments))
    } else {
      expandedArguments
    }
  }

  /** Splits `tokens` at the commas that no bracket encloses. */
  private def splitAtCommas(tokens: List[IToken]): List[List[IToken]] = {
    val parts   = mutable.ListBuffer(mutable.ListBuffer.empty[IToken])
    var nesting = 0
    tokens.foreach { token =>
      token.getType match {
        case IToken.tCOMMA if nesting == 0 => parts.append(mutable.ListBuffer.empty)
        case tokenType                     =>
          if (tokenType == IToken.tLPAREN) nesting += 1
          if (tokenType == IToken.tRPAREN) nesting -= 1
          parts.last.append(token)
      }
    }
    parts.toList.map(_.toList)
  }

  /** The macro and the macros nested in its expansion, so that a macro used in an argument is expanded as it is in the
    * AST.
    */
  private def createDictionary(expansion: IASTPreprocessorMacroExpansion): CharArrayMap[PreprocessorMacro] = {
    val refs: Array[IASTName] = expansion.getMacroReference +: expansion.getNestedMacroReferences
    val map                   = new CharArrayMap[PreprocessorMacro](refs.length)
    refs.foreach(name => addMacroDefinition(map, name))
    map
  }

  private def addMacroDefinition(map: CharArrayMap[PreprocessorMacro], name: IASTName): Unit = {
    val binding = name.getBinding
    binding match {
      case preprocessorMacro: PreprocessorMacro =>
        map.put(name.getSimpleID, preprocessorMacro);
      case _ =>
    }
  }
}

/** Records the tokens of the first macro expanded, the macro call itself, and its arguments with their macros expanded.
  * The expander also expands the macros the arguments use, which start while the macro call is open, and the macros its
  * replacement uses, which start after it has ended; nothing of these is recorded.
  */
class C2CpgMacroExpansionTracker(stepToTrack: Int) extends MacroExpansionTracker(stepToTrack) {
  private[c2cpg] val callTokens: mutable.Buffer[IToken]              = mutable.Buffer()
  private[c2cpg] val expandedArguments: mutable.Buffer[List[IToken]] = mutable.Buffer()

  private var openFunctionStyleMacros = 0
  private var macroCallDone           = false

  private def recordsMacroCall: Boolean = !macroCallDone && openFunctionStyleMacros == 1

  override def startFunctionStyleMacro(identifier: Token): Unit = {
    openFunctionStyleMacros += 1
    super.startFunctionStyleMacro(identifier)
  }

  override def endFunctionStyleMacro(): Unit = {
    super.endFunctionStyleMacro()
    openFunctionStyleMacros -= 1
    if (openFunctionStyleMacros == 0) macroCallDone = true
  }

  override def addFunctionStyleMacroExpansionToken(token: Token): Unit = {
    if (recordsMacroCall && isRealToken(token)) callTokens.append(token)
    super.addFunctionStyleMacroExpansionToken(token)
  }

  @nowarn
  override def setExpandedMacroArgument(tokenList: TokenList): Unit = {
    if (recordsMacroCall) expandedArguments.append(tokens(tokenList))
    super.setExpandedMacroArgument(tokenList)
  }

  private def tokens(tokenList: TokenList): List[IToken] = {
    val result      = mutable.ListBuffer.empty[IToken]
    var tok: IToken = if (tokenList == null) null else tokenList.first()
    while (tok != null) {
      if (isRealToken(tok)) result.append(tok)
      tok = tok.getNext
    }
    result.toList
  }

  private def isRealToken(token: IToken): Boolean = token.getType match {
    case CPreprocessor.tSPACE | CPreprocessor.tNOSPACE | CPreprocessor.tSCOPE_MARKER => false
    case _                                                                           => true
  }

}
