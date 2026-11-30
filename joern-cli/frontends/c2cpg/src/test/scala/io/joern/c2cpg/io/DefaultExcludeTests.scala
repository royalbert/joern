package io.joern.c2cpg.io

import io.joern.c2cpg.parser.{CdtParser, HeaderFileFinder}
import io.joern.c2cpg.passes.AstCreationPass
import io.joern.c2cpg.{C2Cpg, Config, Main}
import io.joern.x2cpg.X2Cpg
import io.shiftleft.semanticcpg.language.*
import io.shiftleft.semanticcpg.utils.FileUtil
import io.shiftleft.semanticcpg.utils.FileUtil.*
import org.scalatest.matchers.should.Matchers
import org.scalatest.wordspec.AnyWordSpec

import java.nio.file.{Files, Path}

class DefaultExcludeTests extends AnyWordSpec with Matchers {

  private def config(dir: Path, arguments: String*): Config = {
    val args = Array(dir.toString, "--output", (dir / "cpg.bin").toString) ++ arguments
    X2Cpg.parseCommandLine(args, Main.cmdLineParser, Main.frontend.defaultConfig) match {
      case Some(parsed: Config) => parsed
      case _                    => fail(s"arguments not parsed: ${arguments.mkString(" ")}")
    }
  }

  private def write(dir: Path, files: (String, String)*): Unit = files.foreach { case (rel, text) =>
    val path = dir / rel
    path.createWithParentsIfNotExists(createParents = true)
    Files.writeString(path, text)
  }

  private val folders = List(".hidden/a.c", "test/b.c", "CMakeFiles/c.c")

  // x2cpg never walks into a dot folder, with or without the option
  private val withoutDefaults = List("CMakeFiles/c.c", "src/d.c", "test/b.c")

  "The default excludes" should {
    "skip test folders and CMakeFiles in a directory walk, and not with --no-default-exclude" in {
      FileUtil.usingTemporaryDirectory("defaultExclude") { dir =>
        write(dir, (folders :+ "src/d.c").map(rel => rel -> "int f(void) { return 0; }\n")*)
        def parsed(arguments: String*): List[String] =
          new C2Cpg()
            .createCpg(config(dir, arguments*))
            .get
            .file
            .name
            .l
            .filter(_.endsWith(".c"))
            .map(_.replace('\\', '/'))
            .sorted
        parsed() shouldBe List("src/d.c")
        parsed("--no-default-exclude") shouldBe withoutDefaults
      }
    }

    "skip such files that a compilation database names, and not with --no-default-exclude" in {
      FileUtil.usingTemporaryDirectory("defaultExclude") { dir =>
        write(dir, (folders :+ "src/d.c").map(rel => rel -> "int f(void) { return 0; }\n")*)
        val entries = (folders :+ "src/d.c").map { rel =>
          s"""{ "directory": "${dir.toString}", "arguments": ["cc", "-c", "$rel"], "file": "$rel" }"""
        }
        val db = dir / "compile_commands.json"
        Files.writeString(db, entries.mkString("[ ", ",\n", " ]").replace("\\", "\\\\"))
        def parsed(arguments: String*): List[String] =
          new C2Cpg()
            .createCpg(config(dir, ("--compilation-database" +: db.toString +: arguments)*))
            .get
            .file
            .name
            .l
            .filter(_.endsWith(".c"))
            .map(_.replace('\\', '/'))
            .sorted
        parsed() shouldBe List("src/d.c")
        parsed("--no-default-exclude") shouldBe withoutDefaults
      }
    }

    "keep a header in a test folder from the lookup by name, and not with --no-default-exclude" in {
      FileUtil.usingTemporaryDirectory("defaultExclude") { dir =>
        write(dir, "tests/inc/a/h.h" -> "#define FROM_TEST_FOLDER 1\n")
        val source                                   = dir / "src" / "x.c"
        val code                                     = "#include \"a/h.h\"\n"
        write(dir, "src/x.c"         -> code)
        def macros(arguments: String*): List[String] = {
          val parsedConfig = config(dir, arguments*)
          val parser       = new CdtParser(parsedConfig, new HeaderFileFinder(parsedConfig), None)
          val List(unit)   = parser.parse(code, source, AstCreationPass.Accumulator()).toList
          unit.getMacroDefinitions.toList.map(_.getName.toString)
        }
        macros() shouldBe Nil
        macros("--no-default-exclude") shouldBe List("FROM_TEST_FOLDER")
      }
    }
  }
}
