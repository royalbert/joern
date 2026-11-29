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

  /** Splits a command line by the rules of the Windows C runtime, which `cl` and `clang-cl` are given their arguments
    * by and which LLVM's `cl::TokenizeWindowsCommandLine` implements: words are separated by unquoted whitespace, a
    * double quote starts or ends a quoted part (and `""` inside one is a literal quote), and backslashes are literal
    * except before a double quote, where each pair is one backslash and an odd one left over makes the quote literal.
    * So `-IC:\src\include` keeps its backslashes.
    */
  def splitWindowsCommand(command: String): Seq[String] = {
    val words   = mutable.ArrayBuffer.empty[String]
    val current = new StringBuilder
    var inWord  = false
    var quoted  = false
    var pos     = 0
    while (pos < command.length) {
      command(pos) match {
        case char if char.isWhitespace && !quoted =>
          if (inWord) { words += current.result(); current.clear(); inWord = false }
          pos += 1
        case '\\' =>
          inWord = true
          var end = pos
          while (end < command.length && command(end) == '\\') end += 1
          val count = end - pos
          if (end < command.length && command(end) == '"') {
            current.append("\\" * (count / 2))
            if (count % 2 == 1) { current.append('"'); pos = end + 1 }
            else pos = end
          } else {
            current.append("\\" * count)
            pos = end
          }
        case '"' =>
          inWord = true
          if (quoted && pos + 1 < command.length && command(pos + 1) == '"') {
            current.append('"')
            pos += 2
          } else {
            quoted = !quoted
            pos += 1
          }
        case char =>
          inWord = true
          current.append(char)
          pos += 1
      }
    }
    if (inWord) words += current.result()
    words.toSeq
  }

  /** Whether a compilation database entry was written on Windows: its `directory` is a drive-letter or UNC path.
    *
    * Clang's JSON compilation database splits `command` with the Windows rules when clang itself runs on Windows
    * (`unescapeCommandLine`, `#ifdef _WIN32`), so one database reads differently on two hosts. The entry's own
    * `directory` says where it was written, so this reads the same database the same way on every host.
    */
  def isWindowsEntry(directory: String): Boolean =
    directory.startsWith("\\\\") || (directory.length >= 3 && directory(0).isLetter && directory(1) == ':' &&
      (directory(2) == '\\' || directory(2) == '/'))

  /** Whether `path` starts at a root on some host: `/`, `\\`, a drive letter or a UNC prefix. */
  def isRooted(path: String): Boolean =
    path.startsWith("/") || path.startsWith("\\") || (path.length >= 2 && path(0).isLetter && path(1) == ':')

  /** `path` with `.` and `..` components removed, written with `\\` when `windows` and with `/` otherwise. A `..` above
    * the root is dropped, as at the root of a file system.
    */
  def normalizePath(path: String, windows: Boolean): String = {
    val sep          = if (windows) "\\" else "/"
    val spelled      = if (windows) path.replace('/', '\\') else path
    val (root, rest) =
      if (windows && spelled.startsWith("\\\\")) {
        val parts = spelled.drop(2).split("\\\\", -1)
        (s"\\\\${parts.take(2).mkString("\\")}\\", parts.drop(2).mkString("\\"))
      } else if (spelled.length >= 2 && spelled(0).isLetter && spelled(1) == ':') {
        val rooted = spelled.length > 2 && (spelled(2) == '\\' || spelled(2) == '/')
        (spelled.take(2) + (if (rooted) sep else ""), spelled.drop(if (rooted) 3 else 2))
      } else if (spelled.startsWith(sep)) (sep, spelled.dropWhile(_ == sep.head))
      else ("", spelled)
    val kept = mutable.ArrayBuffer.empty[String]
    rest.split(java.util.regex.Pattern.quote(sep)).filter(part => part.nonEmpty && part != ".").foreach {
      case ".." if kept.nonEmpty && kept.last != ".." => kept.remove(kept.size - 1)
      case ".." if root.nonEmpty                      =>
      case part                                       => kept += part
    }
    root + kept.mkString(sep)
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

    /** The compiler's arguments: `arguments` when present, as clang prefers it, otherwise `command`, split by the
      * Windows rules for an entry written on Windows and as a POSIX shell splits it otherwise.
      */
    def tokens(): Seq[String] =
      if (arguments.nonEmpty) arguments
      else if (isWindowsEntry(directory)) command.toSeq.flatMap(splitWindowsCommand)
      else command.toSeq.flatMap(splitCommand)

    /** The directories of `-I` (`-I dir` and `-Idir`), in order, as absolute paths. */
    def includes(): mutable.LinkedHashSet[String] = directoriesOf("-I")

    /** The directories of `-isystem`, searched after the `-I` directories, in order, as absolute paths. */
    def systemIncludes(): mutable.LinkedHashSet[String] = directoriesOf("-isystem")

    /** The directories of `-iquote`, searched for `#include "..."` only, in order, as absolute paths. */
    def quoteIncludes(): mutable.LinkedHashSet[String] = directoriesOf("-iquote")

    /** A relative directory is relative to the entry's `directory`, the working directory of the compilation. */
    private def directoriesOf(flag: String): mutable.LinkedHashSet[String] =
      mutable.LinkedHashSet.from(valuesOf(flag).map(resolveDirectory))

    /** The directory `dir` names, as the entry spells paths.
      *
      * A database names paths of the host that wrote it, so they are joined and normalized as strings in that spelling
      * (`\\` for an entry written on Windows, `/` otherwise) rather than by the analyzing host's `Path`: the same entry
      * then gives the same directory on every host. Only a `directory` that is itself relative depends on the analyzing
      * host, since it names a place relative to that host's working directory.
      */
    private def resolveDirectory(dir: String): String = {
      val windows = isWindowsEntry(directory)
      if (isRooted(dir)) normalizePath(dir, windows)
      else if (isRooted(directory)) normalizePath(s"$directory${if (windows) "\\" else "/"}$dir", windows)
      else Paths.get(directory).toAbsolutePath.resolve(dir).normalize().toString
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
