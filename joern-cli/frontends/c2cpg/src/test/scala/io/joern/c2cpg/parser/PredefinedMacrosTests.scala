package io.joern.c2cpg.parser

import io.joern.c2cpg.{Config, Main}
import io.joern.c2cpg.passes.AstCreationPass
import io.joern.x2cpg.X2Cpg
import io.shiftleft.semanticcpg.utils.FileUtil
import io.shiftleft.semanticcpg.utils.FileUtil.*
import org.scalatest.matchers.should.Matchers
import org.scalatest.wordspec.AnyWordSpec

import java.nio.file.Files

class PredefinedMacrosTests extends AnyWordSpec with Matchers {

  "The predefined macros" should {
    "describe one hosted LP64 target, the one their type macros name, as a C library's headers test it" in {
      val code =
        """#ifdef __LP64__
          |typedef signed long int int64_lib;
          |#else
          |typedef signed long long int int64_lib;
          |#endif
          |#if __SIZEOF_LONG__ == 8 && __SIZEOF_POINTER__ == 8 && __CHAR_BIT__ == 8 && __LONG_MAX__ == __INT64_MAX__
          |int long_is_int64;
          |#endif
          |#if __SIZE_MAX__ == __UINT64_MAX__ && __SIZEOF_SIZE_T__ == __SIZEOF_LONG__ && __INT_WIDTH__ == 32
          |int size_t_is_unsigned_long;
          |#endif
          |#if __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
          |int little_endian;
          |#endif
          |#if __STDC_HOSTED__ == 1
          |int hosted;
          |#endif
          |""".stripMargin
      FileUtil.usingTemporaryDirectory("predefinedMacros") { dir =>
        Seq("x.c", "x.cpp").foreach { name =>
          val source = dir / name
          Files.writeString(source, code)
          val config     = Config().withInputPath(dir.toString)
          val parser     = new CdtParser(config, new HeaderFileFinder(config), None)
          val List(unit) = parser.parse(code, source, AstCreationPass.Accumulator()).toList
          unit.getDeclarations.toList.map(_.getRawSignature) shouldBe List(
            "typedef signed long int int64_lib;",
            "int long_is_int64;",
            "int size_t_is_unsigned_long;",
            "int little_endian;",
            "int hosted;"
          )
        }
      }
    }
  }

  private val dataModelCode =
    """#ifdef __LP64__
      |int lp64;
      |#endif
      |#if __SIZEOF_LONG__ == 8 && __SIZEOF_POINTER__ == 8 && __LONG_MAX__ == __INT64_MAX__
      |int long_and_pointer_64;
      |#endif
      |#if __SIZEOF_LONG__ == 4 && __SIZEOF_POINTER__ == 4 && __SIZE_MAX__ == __UINT32_MAX__
      |int long_and_pointer_32;
      |#endif
      |#if __SIZEOF_LONG__ == 4 && __SIZEOF_POINTER__ == 8 && __SIZE_MAX__ == __UINT64_MAX__
      |int long_32_pointer_64;
      |#endif
      |typedef __SIZE_TYPE__ size_type;
      |""".stripMargin

  private def declarations(arguments: String*): List[String] =
    FileUtil.usingTemporaryDirectory("predefinedMacros") { dir =>
      val source = dir / "x.c"
      Files.writeString(source, dataModelCode)
      val args   = Array(dir.toString, "--output", (dir / "cpg.bin").toString) ++ arguments
      val config = X2Cpg.parseCommandLine(args, Main.cmdLineParser, Main.frontend.defaultConfig) match {
        case Some(parsed: Config) => parsed
        case _                    => fail(s"arguments not parsed: ${arguments.mkString(" ")}")
      }
      val parser     = new CdtParser(config, new HeaderFileFinder(config), None)
      val List(unit) = parser.parse(dataModelCode, source, AstCreationPass.Accumulator()).toList
      unit.getDeclarations.toList.map(_.getRawSignature)
    }

  "The data model option" should {
    "predefine LP64 by default" in {
      declarations() shouldBe List("int lp64;", "int long_and_pointer_64;", "typedef __SIZE_TYPE__ size_type;")
    }

    "predefine a 32-bit target for ilp32, without __LP64__" in {
      declarations("--data-model", "ilp32") shouldBe List(
        "int long_and_pointer_32;",
        "typedef __SIZE_TYPE__ size_type;"
      )
    }

    "predefine 64-bit Windows' model for llp64, without __LP64__" in {
      declarations("--data-model", "llp64") shouldBe List("int long_32_pointer_64;", "typedef __SIZE_TYPE__ size_type;")
    }
  }

  "An undefined name" should {
    "not be predefined, nor defined by a define" in {
      declarations("--undefine", "__LP64__", "--define", "__SIZEOF_LONG__=8", "--undefine", "__SIZEOF_LONG__") shouldBe
        List("typedef __SIZE_TYPE__ size_type;")
    }
  }

  "A header found by its name alone" should {
    "be read with the data model's predefined macros" in {
      FileUtil.usingTemporaryDirectory("predefinedMacros") { dir =>
        val header = dir / "lib" / "cfg" / "model.h"
        header.createWithParentsIfNotExists(createParents = true)
        Files.writeString(header, "#if __SIZEOF_POINTER__ == 4\nint pointer_32;\n#else\nint pointer_64;\n#endif\n")
        val source = dir / "src" / "x.c"
        source.createWithParentsIfNotExists(createParents = true)
        val code = "#include \"cfg/model.h\"\n"
        Files.writeString(source, code)
        val args   = Array(dir.toString, "--output", (dir / "cpg.bin").toString, "--data-model", "ilp32")
        val config = X2Cpg.parseCommandLine(args, Main.cmdLineParser, Main.frontend.defaultConfig) match {
          case Some(parsed: Config) => parsed
          case _                    => fail("arguments not parsed")
        }
        val parser     = new CdtParser(config, new HeaderFileFinder(config), None)
        val List(unit) = parser.parse(code, source, AstCreationPass.Accumulator()).toList
        unit.getIncludeDirectives.toList.map(_.getPath) shouldBe List(header.toString)
        unit.getDeclarations.toList.map(_.getRawSignature) shouldBe List("int pointer_32;")
      }
    }
  }
}
