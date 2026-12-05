package io.joern.c2cpg.parser

import io.joern.c2cpg.{Config, Main}
import io.joern.c2cpg.passes.AstCreationPass
import io.joern.x2cpg.X2Cpg
import io.shiftleft.semanticcpg.utils.FileUtil
import io.shiftleft.semanticcpg.utils.FileUtil.*
import org.scalatest.matchers.should.Matchers
import org.scalatest.wordspec.AnyWordSpec

import java.nio.file.{Files, Path}

class DirectoryIncludeTests extends AnyWordSpec with Matchers {

  // a framework laid out as Qt 5 installs it: qt5/QtWidgets/QtWidgets and qt5/QtCore/QtCore, outside the input path
  private def framework(root: Path): Path = {
    val qt5 = root / "qt5"
    Seq("QtWidgets" -> "QT_WIDGETS", "QtCore" -> "QT_CORE").foreach { case (module, define) =>
      Files.createDirectories(qt5 / module)
      Files.writeString(qt5 / module / module, s"#define $define 1\n")
    }
    qt5
  }

  private def parse(input: Path, include: String, includePaths: Seq[Path]) = {
    val source = input / "a.cpp"
    val code   = s"#include <$include>\nint a;\n"
    Files.writeString(source, code)
    // the include paths in the order given, as on the command line
    val args = Array(input.toString, "--output", (input / "cpg.bin").toString) ++
      includePaths.flatMap(path => Seq("--include", path.toString))
    val config = X2Cpg.parseCommandLine(args, Main.cmdLineParser, Main.frontend.defaultConfig) match {
      case Some(parsed: Config) => parsed
      case _                    => fail("arguments not parsed")
    }
    val parser = new CdtParser(config, new HeaderFileFinder(config), None)
    parser.parse(code, source, AstCreationPass.Accumulator()).toList
  }

  "An include that names a directory of an earlier include path" should {
    "skip the directory and read the header from a later include path" in {
      FileUtil.usingTemporaryDirectory("directoryInclude") { root =>
        val qt5   = framework(root)
        val input = root / "src"
        Files.createDirectories(input)
        val List(unit) = parse(input, "QtWidgets", Seq(qt5, qt5 / "QtWidgets"))
        unit.getIncludeDirectives.toList.map(_.getPath) shouldBe List((qt5 / "QtWidgets" / "QtWidgets").toString)
        unit.getMacroDefinitions.toList.map(_.getName.toString) shouldBe List("QT_WIDGETS")
      }
    }

    "skip it among several module directories" in {
      FileUtil.usingTemporaryDirectory("directoryInclude") { root =>
        val qt5   = framework(root)
        val input = root / "src"
        Files.createDirectories(input)
        val List(unit) = parse(input, "QtCore", Seq(qt5, qt5 / "QtCore", qt5 / "QtWidgets"))
        unit.getIncludeDirectives.toList.map(_.getPath) shouldBe List((qt5 / "QtCore" / "QtCore").toString)
        unit.getMacroDefinitions.toList.map(_.getName.toString) shouldBe List("QT_CORE")
      }
    }
  }
}
