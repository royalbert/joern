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
          ("SOMEDEFB", "\"With spaces, quotes and \\-es.\""),
          ("SOMEDEFC", "1")
        )
        commandObjects.flatMap(_.includes()) shouldBe Set("/usr/include", "./include", "/home/user/project/includes")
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

  "A compilation database entry whose C++ suffix is spelled in another case" should {
    "be parsed as C++, as `x.Cpp`" in {
      FileUtil.usingTemporaryDirectory("c2cpgJSONCompilationDatabaseParserTests") { dir =>
        Files.writeString(dir / "x.Cpp", "class A {\n  void b();\n};\nvoid A::b() {}\n")
        val db = dir / "compile_commands.json"
        Files.writeString(
          db,
          s"""[ { "directory": "${dir.toString}", "arguments": ["cl", "/c", "x.Cpp"], "file": "x.Cpp" } ]"""
            .replace("\\", "\\\\")
        )
        val config = Config().withInputPath(dir.toString).withCompilationDatabase(db.toString)
        val cpg    = new C2Cpg().createCpg(config).get
        cpg.method.nameExact("b").fullName.l shouldBe List("A.b:void()")
      }
    }
  }

  "A compilation database listing a `.H` and a `.h` header" should {
    "parse each once" in {
      FileUtil.usingTemporaryDirectory("c2cpgJSONCompilationDatabaseParserTests") { dir =>
        Files.writeString(dir / "x.H", "class X {\n  int x() { return 1; }\n};\n")
        Files.writeString(dir / "y.h", "int y(void) { return 2; }\n")
        val db      = dir / "compile_commands.json"
        val entries = Seq("x.H", "y.h").map { name =>
          s"""{ "directory": "${dir.toString}", "arguments": ["cc", "-c", "$name"], "file": "$name" }"""
        }
        Files.writeString(db, entries.mkString("[ ", ",\n", " ]").replace("\\", "\\\\"))
        val config = Config().withInputPath(dir.toString).withCompilationDatabase(db.toString)
        val cpg    = new C2Cpg().createCpg(config).get
        cpg.method.name("x|y").fullName.sorted.l shouldBe List("X.x:int()", "y")
      }
    }
  }
}
