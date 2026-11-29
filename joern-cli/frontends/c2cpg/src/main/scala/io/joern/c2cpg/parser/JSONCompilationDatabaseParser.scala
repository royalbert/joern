package io.joern.c2cpg.parser

import io.joern.x2cpg.SourceFiles
import io.joern.x2cpg.report.{Category, ProblemSink}
import io.shiftleft.utils.IOUtils
import org.slf4j.LoggerFactory
import ujson.Value

import java.nio.file.Paths
import scala.collection.mutable
import scala.util.Try
import scala.util.control.NonFatal

object JSONCompilationDatabaseParser {

  private val logger = LoggerFactory.getLogger(getClass)

  def parse(compileCommandsJson: String, problems: ProblemSink = ProblemSink.LogOnly): Option[CompilationDatabase] = {
    try {
      val jsonContent       = IOUtils.readEntireFile(Paths.get(compileCommandsJson))
      val json              = ujson.read(jsonContent)
      val allCommandObjects = mutable.LinkedHashSet.from(json.arr)
      Some(CompilationDatabase(allCommandObjects.map { obj =>
        CommandObject(obj("directory").str, safeArguments(obj), safeCommand(obj), obj("file").str)
      }))
    } catch {
      case NonFatal(e) =>
        problems.warn(
          Category.FileParse,
          "Could not parse the compilation database",
          Some(compileCommandsJson),
          Some(e),
          logger
        )
        None
    }
  }

  /** The arguments in order. A set would merge repeated tokens, and a flag such as `-I` may be repeated, each time
    * followed by its own directory.
    */
  private def safeArguments(obj: Value): Seq[String] = {
    if (hasKey(obj, "arguments")) obj("arguments").arrOpt.map(_.map(_.str).toSeq).getOrElse(Seq.empty)
    else Seq.empty
  }

  private def safeCommand(obj: Value): mutable.LinkedHashSet[String] = {
    if (hasKey(obj, "command")) mutable.LinkedHashSet.empty.addOne(obj("command").str)
    else mutable.LinkedHashSet.empty
  }

  private def hasKey(node: Value, key: String): Boolean = {
    Try(node(key)).isSuccess
  }

  case class CompilationDatabase(commands: mutable.LinkedHashSet[CommandObject])

  /** Splits a command line the way a POSIX shell does: words are separated by unquoted whitespace, single quotes keep
    * everything literally, double quotes keep everything but a backslash before `"`, `\\`, `$` or a backquote, and an
    * unquoted backslash keeps the next character. The `command` field of a compilation database is a shell-escaped
    * string.
    */
  def splitCommand(command: String): Seq[String] = {
    val words   = mutable.ArrayBuffer.empty[String]
    val current = new StringBuilder
    var inWord  = false
    var pos     = 0
    while (pos < command.length) {
      command(pos) match {
        case char if char.isWhitespace =>
          if (inWord) { words += current.result(); current.clear(); inWord = false }
        case '\'' =>
          inWord = true
          val end  = command.indexOf('\'', pos + 1)
          val stop = if (end < 0) command.length else end
          current.append(command.substring(pos + 1, stop))
          pos = stop
        case '"' =>
          inWord = true
          pos += 1
          while (pos < command.length && command(pos) != '"') {
            if (command(pos) == '\\' && pos + 1 < command.length && "\"\\$`".contains(command(pos + 1))) {
              pos += 1
            }
            current.append(command(pos))
            pos += 1
          }
        case '\\' if pos + 1 < command.length =>
          inWord = true
          pos += 1
          current.append(command(pos))
        case char =>
          inWord = true
          current.append(char)
      }
      pos += 1
    }
    if (inWord) words += current.result()
    words.toSeq
  }

  case class CommandObject(
    directory: String,
    arguments: Seq[String],
    command: mutable.LinkedHashSet[String],
    file: String
  ) {

    /** @return
      *   the file path (guaranteed to be absolute)
      */
    def compiledFile(): String = SourceFiles.toAbsolutePath(file, directory)

    /** The compiler's arguments: `arguments` when present, otherwise `command` split as a shell would split it. */
    def tokens(): Seq[String] = if (arguments.nonEmpty) arguments else command.toSeq.flatMap(splitCommand)

    /** The directories of `-I` (`-I dir` and `-Idir`), in order, as absolute paths. */
    def includes(): mutable.LinkedHashSet[String] = directoriesOf("-I")

    /** The directories of `-isystem`, searched after the `-I` directories, in order, as absolute paths. */
    def systemIncludes(): mutable.LinkedHashSet[String] = directoriesOf("-isystem")

    /** The directories of `-iquote`, searched for `#include "..."` only, in order, as absolute paths. */
    def quoteIncludes(): mutable.LinkedHashSet[String] = directoriesOf("-iquote")

    /** A relative directory is relative to the entry's `directory`, the working directory of the compilation. */
    private def directoriesOf(flag: String): mutable.LinkedHashSet[String] = {
      val dirs = mutable.LinkedHashSet.empty[String]
      valuesOf(flag).foreach { dir =>
        val path = Paths.get(dir)
        dirs += (if (path.isAbsolute) path else Paths.get(directory).toAbsolutePath.resolve(path)).normalize().toString
      }
      dirs
    }

    /** The values of `flag`, written either as two tokens (`-I dir`) or as one (`-Idir`). */
    private def valuesOf(flag: String): Seq[String] = {
      val values = mutable.ArrayBuffer.empty[String]
      val it     = tokens().iterator
      while (it.hasNext) {
        val token = it.next()
        if (token == flag) { if (it.hasNext) values += it.next() }
        else if (token.startsWith(flag)) values += token.stripPrefix(flag)
      }
      values.filter(_.nonEmpty).toSeq
    }

    /** The defines of `-DNAME`, `-DNAME=VALUE` and `-D NAME[=VALUE]`, in order. */
    def defines(): mutable.LinkedHashSet[(String, String)] =
      mutable.LinkedHashSet.from(valuesOf("-D").map(nameValuePairFromDefine))

    private def nameValuePairFromDefine(define: String): (String, String) = {
      if (define.contains("=")) {
        // Only the first `=` separates name from value: a value may itself contain `=`, or be empty.
        val split = define.split("=", 2)
        (split.head, split(1))
      } else {
        // Like `-DNAME` for GCC and Clang, which is equivalent to `-DNAME=1`.
        (define, "1")
      }
    }
  }

}
