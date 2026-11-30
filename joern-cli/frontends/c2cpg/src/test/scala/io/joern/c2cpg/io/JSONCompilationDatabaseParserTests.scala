package io.joern.c2cpg.io

import io.joern.c2cpg.parser.JSONCompilationDatabaseParser
import io.joern.c2cpg.C2Cpg
import io.joern.c2cpg.Config
import io.shiftleft.semanticcpg.language.*
import io.shiftleft.semanticcpg.language.types.structure.FileTraversal
import org.scalatest.matchers.should.Matchers
import org.scalatest.wordspec.AnyWordSpec
import io.shiftleft.semanticcpg.utils.FileUtil.*
import io.shiftleft.semanticcpg.utils.FileUtil

import java.nio.file.{Files, Paths, Path}

class JSONCompilationDatabaseParserTests extends AnyWordSpec with Matchers {

  private def newProjectUnderTest[T](f: Path => T): T = {
    FileUtil.usingTemporaryDirectory("c2cpgJSONCompilationDatabaseParserTests") { dir =>
      val mainText =
        """
          |int main(int argc, char *argv[]) {
          |  print("Hello World!");
          |}
          |#ifdef SOMEDEFA
          |void foo() {}
          |#endif
          |#ifdef SOMEDEFC
          |void bar() {}
          |#endif
          |""".stripMargin

      val fileA = dir / "fileA.c"
      fileA.createWithParentsIfNotExists(createParents = true)
      Files.writeString(fileA, mainText)

      val fileB = dir / "fileB.c"
      fileB.createWithParentsIfNotExists(createParents = true)
      Files.writeString(fileB, mainText)

      val fileC = dir / "fileC.c"
      fileC.createWithParentsIfNotExists(createParents = true)
      Files.writeString(fileC, mainText)

      val compilerCommands = dir / "compile_commands.json"
      compilerCommands.createWithParentsIfNotExists(createParents = true)
      val content =
        s"""
           |[
           |  { "directory": "${dir.toString}",
           |    "arguments": ["/usr/bin/clang++", "-Irelative", "-DSOMEDEFA=With spaces, quotes and \\-es.", "-c", "-o", "fileA.o", "fileA.cc"],
           |    "file": "fileA.c" },
           |  { "directory": ".",
           |    "arguments": ["/usr/bin/clang++", "-Irelative", "-DSOMEDEFB=With spaces, quotes and \\-es.", "-c", "-o", "fileB.o", "fileB.cc"],
           |    "file": "${fileB.toString}" }
           |]""".stripMargin.replace("\\", "\\\\") // escape for tests under Windows

      Files.writeString(compilerCommands, content)
      f(dir)
    }
  }

  private def newBrokenProjectUnderTest[T](f: Path => T): T = {
    FileUtil.usingTemporaryDirectory("c2cpgJSONCompilationDatabaseParserTests") { dir =>
      val mainText =
        """
          |int main(int argc, char *argv[]) {
          |  print("Hello World!");
          |}
          |""".stripMargin

      val fileA = dir / "fileA.c"
      fileA.createWithParentsIfNotExists(createParents = true)
      Files.writeString(fileA, mainText)

      val compilerCommands = dir / "compile_commands.json"
      compilerCommands.createWithParentsIfNotExists(createParents = true)
      val content =
        s"""
           |[
           |  { "directory": "${dir.toString}",
           |    "arguments": ["/usr/bin/clang++", "-Irelative", "-DSOMEDEFA=With spaces, quotes and \\-es.", "-c", "-o", "fileA.o", "fileA.cc"],
           |    "file": "fileA.c" },
           |  { "directory": "/does/not/exist",
           |    "arguments": ["/usr/bin/clang++", "-c", "-o", "fileB.o", "name.cpp"],
           |    "file": "name.cpp" }
           |]""".stripMargin.replace("\\", "\\\\") // escape for tests under Windows
      Files.writeString(compilerCommands, content)

      f(dir)
    }
  }

  "Parsing a simple compile_commands.json" should {
    "generate a proper list of CommandObjects" in {
      val content =
        """
          |[
          |  { "directory": "/home/user/llvm/build",
          |    "arguments": ["/usr/bin/clang++", "-I/usr/include", "-I./include", "-DSOMEDEFA=With spaces, quotes and \\-es.", "-c", "-o", "file.o", "file.cc"],
          |    "file": "file.cc" },
          |  { "directory": "/home/user/llvm/build",
          |    "command": "/usr/bin/clang++ -I/home/user/project/includes -DSOMEDEFB=\"With spaces, quotes and \\-es.\" -DSOMEDEFC -c -o file.o file.cc",
          |    "file": "file2.cc" }
          |]""".stripMargin

      FileUtil.usingTemporaryFile("compile_commands.json") { commandJsonFile =>
        Files.writeString(commandJsonFile, content)

        val commandObjects = JSONCompilationDatabaseParser.parse(commandJsonFile.toString).get.commands
        commandObjects.map(_.compiledFile()) shouldBe Set(
          Paths.get("/home/user/llvm/build/file.cc").toString,
          Paths.get("/home/user/llvm/build/file2.cc").toString
        )
        commandObjects.flatMap(_.defines()) shouldBe Set(
          ("SOMEDEFA", "With spaces, quotes and \\-es."),
          ("SOMEDEFB", "With spaces, quotes and \\-es."),
          ("SOMEDEFC", "1")
        )
        commandObjects.flatMap(_.includes()) shouldBe Set(
          "/usr/include",
          "/home/user/llvm/build/include",
          "/home/user/project/includes"
        )
      }
    }
  }

  "Parsing defines whose value contains '=' or is empty" should {
    "split each define at its first '=' only" in {
      val content =
        """
          |[
          |  { "directory": "/home/user/build",
          |    "arguments": ["/usr/bin/cc", "-DPROMPT=\"=> \"", "-DPAIR=a=b", "-DEMPTY=", "-c", "file.c"],
          |    "file": "file.c" }
          |]""".stripMargin

      FileUtil.usingTemporaryFile("compile_commands.json") { commandJsonFile =>
        Files.writeString(commandJsonFile, content)

        val commandObjects = JSONCompilationDatabaseParser.parse(commandJsonFile.toString).get.commands
        commandObjects.flatMap(_.defines()) shouldBe Set(("PROMPT", "\"=> \""), ("PAIR", "a=b"), ("EMPTY", ""))
      }
    }
  }

  "Reading include directories" should {
    "take `-I dir` as well as `-Idir`, and resolve a relative directory against the entry's directory" in {
      val content =
        """
          |[
          |  { "directory": "/home/user/build",
          |    "arguments": ["/usr/bin/cc", "-I", "inc", "-Ijoined", "-I", "/abs/inc", "-I", "../up", "-c", "file.c"],
          |    "file": "file.c" }
          |]""".stripMargin

      FileUtil.usingTemporaryFile("compile_commands.json") { commandJsonFile =>
        Files.writeString(commandJsonFile, content)

        val commandObjects = JSONCompilationDatabaseParser.parse(commandJsonFile.toString).get.commands
        commandObjects.toList.flatMap(_.includes()) shouldBe List(
          "/home/user/build/inc",
          "/home/user/build/joined",
          "/abs/inc",
          "/home/user/up"
        )
      }
    }
  }

  "Reading the include directories of an entry written on Windows" should {
    "resolve them in its own spelling, the same on every host" in {
      val content =
        """
          |[
          |  { "directory": "C:\\src\\build",
          |    "arguments": ["cl", "-Iinclude", "-I..\\shared", "-IC:/sdk/inc", "-I", "\\\\server\\share\\inc", "-c", "a.c"],
          |    "file": "a.c" }
          |]""".stripMargin

      FileUtil.usingTemporaryFile("compile_commands.json") { commandJsonFile =>
        Files.writeString(commandJsonFile, content)

        val command = JSONCompilationDatabaseParser.parse(commandJsonFile.toString).get.commands.head
        command.includes().toList shouldBe List(
          "C:\\src\\build\\include",
          "C:\\src\\shared",
          "C:\\sdk\\inc",
          "\\\\server\\share\\inc"
        )
      }
    }
  }

  "Reading defines from a command" should {
    "keep an unquoted value, a one-letter name and `-D NAME` written as two words" in {
      val content =
        """
          |[
          |  { "directory": "/home/user/build",
          |    "command": "/usr/bin/cc -DSZ=16 -DX=2 -D NAME='a b' -DFLAG -c t.c",
          |    "file": "t.c" }
          |]""".stripMargin

      FileUtil.usingTemporaryFile("compile_commands.json") { commandJsonFile =>
        Files.writeString(commandJsonFile, content)

        val commandObjects = JSONCompilationDatabaseParser.parse(commandJsonFile.toString).get.commands
        commandObjects.toList
          .flatMap(_.defines()) shouldBe List(("SZ", "16"), ("X", "2"), ("NAME", "a b"), ("FLAG", "1"))
      }
    }
  }

  "Reading a command written on Windows" should {
    "split it by the Windows rules, which keep its backslashes" in {
      val content =
        """
          |[
          |  { "directory": "C:\\src",
          |    "command": "C:\\tools\\clang.exe -IC:\\src\\include -DCFG=C:\\cfg\\a.h -D\"NAME=a b\" \"-IC:\\Program Files\\sdk\" -DQ=\\\"x\\\" -c a.c",
          |    "file": "a.c" }
          |]""".stripMargin

      FileUtil.usingTemporaryFile("compile_commands.json") { commandJsonFile =>
        Files.writeString(commandJsonFile, content)

        val command = JSONCompilationDatabaseParser.parse(commandJsonFile.toString).get.commands.head
        command.tokens() shouldBe List(
          "C:\\tools\\clang.exe",
          "-IC:\\src\\include",
          "-DCFG=C:\\cfg\\a.h",
          "-DNAME=a b",
          "-IC:\\Program Files\\sdk",
          "-DQ=\"x\"",
          "-c",
          "a.c"
        )
        command.defines().toList shouldBe List(("CFG", "C:\\cfg\\a.h"), ("NAME", "a b"), ("Q", "\"x\""))
      }
    }
  }

  "A define from the command of a compilation database" should {
    "keep the statements and the array extent that use it" in {
      FileUtil.usingTemporaryDirectory("c2cpgJSONCompilationDatabaseParserTests") { dir =>
        val code =
          """
            |int foo(int);
            |int f(void) {
            |  int b = 1;
            |  foo(b + SZ);
            |  char buf[SZ];
            |  return buf[0];
            |}
            |""".stripMargin
        Files.writeString(dir / "t.c", code)
        val db = dir / "compile_commands.json"
        Files.writeString(
          db,
          s"""[ { "directory": "${dir.toString}", "command": "gcc -DSZ=16 -DFLAG=1 -c t.c -o t.o", "file": "t.c" } ]"""
            .replace("\\", "\\\\")
        )
        val config = Config().withInputPath(dir.toString).withCompilationDatabase(db.toString)
        val cpg    = new C2Cpg().createCpg(config).get
        cpg.call.nameExact("foo").argument.code.l shouldBe List("b + SZ")
        cpg.local.nameExact("buf").typeFullName.l shouldBe List("char[16]")
      }
    }
  }

  "Include directories from a compilation database" should {
    "be searched as their flags say, `-iquote` for quoted includes only" in {
      FileUtil.usingTemporaryDirectory("c2cpgJSONCompilationDatabaseParserTests") { dir =>
        // The headers lie outside the input path, so only the include directories can find them.
        val headers = Map(
          "inc/a.h"         -> "#define VA 1\n",
          "sys/b.h"         -> "#define VB 2\n",
          "quote/q.h"       -> "#define VQ 3\n",
          "quote/q_angle.h" -> "#define VQA 4\n"
        )
        headers.foreach { case (rel, text) =>
          val path = dir / rel
          path.createWithParentsIfNotExists(createParents = true)
          Files.writeString(path, text)
        }
        val src = dir / "src" / "main.c"
        src.createWithParentsIfNotExists(createParents = true)
        Files.writeString(
          src,
          """#include <a.h>
            |#include <b.h>
            |#include "q.h"
            |#include <q_angle.h>
            |int main(void) { return VA + VB + VQ + VQA; }
            |""".stripMargin
        )
        val db = dir / "compile_commands.json"
        Files.writeString(
          db,
          s"""[ { "directory": "${dir.toString}",
             |    "arguments": ["cc", "-I", "inc", "-isystem", "sys", "-iquote", "quote", "-c", "src/main.c"],
             |    "file": "src/main.c" } ]""".stripMargin.replace("\\", "\\\\")
        )
        val config = Config().withInputPath((dir / "src").toString).withCompilationDatabase(db.toString)
        val cpg    = new C2Cpg().createCpg(config).get
        // A macro the preprocessor expanded is a call; one it never saw stays an identifier.
        cpg.call.name("V.*").name.sorted.l shouldBe List("VA", "VB", "VQ")
        cpg.identifier.nameExact("VQA").size shouldBe 1
      }
    }
  }

  "Using a simple compile_commands.json" should {
    "respect the files listed" in {
      newProjectUnderTest { projectUnderTest =>
        val input  = projectUnderTest.toAbsolutePath.toString
        val config = Config()
          .withInputPath(input)
          .withCompilationDatabase((Paths.get(input) / "compile_commands.json").toString)
        val c2cpg = new C2Cpg()
        val cpg   = c2cpg.createCpg(config).get
        cpg.file.nameNot(FileTraversal.UNKNOWN, "<includes>").name.sorted.l should contain theSameElementsAs List(
          "fileA.c",
          "fileB.c"
          // fileC.c is ignored because it is not listed in the compile_commands.json
        )
        cpg.method.nameNot("<global>").name.sorted.l shouldBe List("foo", "main", "main")
      }
    }

    "handle broken file paths" in {
      newBrokenProjectUnderTest { projectUnderTest =>
        val input  = projectUnderTest.toAbsolutePath.toString
        val config = Config()
          .withInputPath(input)
          .withCompilationDatabase((Paths.get(input) / "compile_commands.json").toString)
        val c2cpg = new C2Cpg()
        val cpg   = c2cpg.createCpg(config).get
        cpg.file.nameNot(FileTraversal.UNKNOWN, "<includes>").name.l shouldBe List("fileA.c")
        cpg.method.nameNot("<global>").name.l shouldBe List("main")
      }
    }
  }

  "A quoted include with a compilation database's `-iquote`, `-I` and `-isystem` directories" should {
    "be searched in the includer's directory, then `-iquote`, `-I`, `-isystem`, and only then looked up by name" in {
      FileUtil.usingTemporaryDirectory("c2cpgJSONCompilationDatabaseParserTests") { dir =>
        // h<n>.h is held by every place from the n-th of the search on; only the by-name lookup finds h5.h
        val places = List("src" -> "SRC", "quote" -> "QUOTE", "inc" -> "INC", "sys" -> "SYS")
        (1 to 4).foreach { header =>
          places.drop(header - 1).foreach { case (place, tag) =>
            val path = dir / place / s"h$header.h"
            path.createWithParentsIfNotExists(createParents = true)
            Files.writeString(path, s"#define H${header}_$tag 1\n")
          }
        }
        val byName = dir / "src" / "other" / "h5.h"
        byName.createWithParentsIfNotExists(createParents = true)
        Files.writeString(byName, "#define H5_BY_NAME 1\n")
        // an angle include skips the includer's directory and `-iquote`
        Seq("src", "quote", "inc").foreach { place =>
          Files.writeString(dir / place / "h6.h", s"#define H6_${place.toUpperCase} 1\n")
        }
        val src = dir / "src" / "main.c"
        Files.writeString(
          src,
          """#include "h1.h"
            |#include "h2.h"
            |#include "h3.h"
            |#include "h4.h"
            |#include "h5.h"
            |#include <h6.h>
            |int main(void) {
            |  return H1_SRC + H2_QUOTE + H3_INC + H4_SYS + H5_BY_NAME + H6_INC + H1_QUOTE + H2_INC + H6_SRC;
            |}
            |""".stripMargin
        )
        val db = dir / "compile_commands.json"
        Files.writeString(
          db,
          s"""[ { "directory": "${dir.toString}",
             |    "arguments": ["cc", "-iquote", "quote", "-I", "inc", "-isystem", "sys", "-c", "src/main.c"],
             |    "file": "src/main.c" } ]""".stripMargin.replace("\\", "\\\\")
        )
        val config = Config().withInputPath((dir / "src").toString).withCompilationDatabase(db.toString)
        val cpg    = new C2Cpg().createCpg(config).get
        // A macro the preprocessor expanded is a call; one it never saw stays an identifier.
        cpg.call.name("H[0-9]_.*").name.sorted.l shouldBe List(
          "H1_SRC",
          "H2_QUOTE",
          "H3_INC",
          "H4_SYS",
          "H5_BY_NAME",
          "H6_INC"
        )
        cpg.identifier.name("H[0-9]_.*").name.sorted.l shouldBe List("H1_QUOTE", "H2_INC", "H6_SRC")
      }
    }
  }
}
