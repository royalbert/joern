package io.joern.c2cpg.parser

import io.joern.c2cpg.{Config, Main}
import io.joern.c2cpg.passes.AstCreationPass
import io.joern.x2cpg.X2Cpg
import io.shiftleft.semanticcpg.utils.FileUtil
import io.shiftleft.semanticcpg.utils.FileUtil.*
import org.scalatest.matchers.should.Matchers
import org.scalatest.wordspec.AnyWordSpec

import java.nio.file.{Files, Path}

class IncludeCaseTests extends AnyWordSpec with Matchers {

  // a header defining `define`, at `path` below `root`
  private def header(root: Path, path: String, define: String): Unit = {
    val file = root / path
    Files.createDirectories(file.getParent)
    Files.writeString(file, s"#define $define 1\n")
  }

  // the unit src/a.c, parsed with the include paths in the order given; each include as (resolved, path), and the
  // macros its headers define
  private def parse(root: Path, code: String, includePaths: Seq[Path]) = {
    val input  = root / "src"
    val source = input / "a.c"
    Files.createDirectories(input)
    Files.writeString(source, code)
    val args = Array(input.toString, "--output", (root / "cpg.bin").toString) ++
      includePaths.flatMap(path => Seq("--include", path.toString))
    val config = X2Cpg.parseCommandLine(args, Main.cmdLineParser, Main.frontend.defaultConfig) match {
      case Some(parsed: Config) => parsed
      case _                    => fail("arguments not parsed")
    }
    val parser     = new CdtParser(config, new HeaderFileFinder(config), None)
    val List(unit) = parser.parse(code, source, AstCreationPass.Accumulator()).toList
    val includes   = unit.getIncludeDirectives.toList.map(include => (include.isResolved, include.getPath))
    (includes, unit.getMacroDefinitions.toList.map(_.getName.toString))
  }

  "An include spelled in another case than the header" should {
    "not resolve beside the including file" in {
      FileUtil.usingTemporaryDirectory("includeCase") { root =>
        header(root, "src/a/x.h", "LOWER")
        parse(root, "#include \"a/x.H\"\n", Nil) shouldBe (List((false, "")), Nil)
      }
    }

    "not resolve on the include path" in {
      FileUtil.usingTemporaryDirectory("includeCase") { root =>
        header(root, "inc/X.h", "UPPER")
        parse(root, "#include \"x.h\"\n", Seq(root / "inc")) shouldBe (List((false, "")), Nil)
      }
    }

    "not resolve through an include path spelled in another case" in {
      FileUtil.usingTemporaryDirectory("includeCase") { root =>
        header(root, "inc/X.h", "UPPER")
        parse(root, "#include \"X.h\"\n", Seq(root / "INC")) shouldBe (List((false, "")), Nil)
      }
    }
  }

  "An include spelled as the header" should {
    "resolve beside the including file and on the include path" in {
      FileUtil.usingTemporaryDirectory("includeCase") { root =>
        header(root, "src/a/x.h", "LOWER")
        header(root, "inc/X.h", "UPPER")
        parse(root, "#include \"a/x.h\"\n#include \"X.h\"\n", Seq(root / "inc")) shouldBe (
          List((true, (root / "src" / "a" / "x.h").toString), (true, (root / "inc" / "X.h").toString)),
          List("LOWER", "UPPER")
        )
      }
    }
  }
}
