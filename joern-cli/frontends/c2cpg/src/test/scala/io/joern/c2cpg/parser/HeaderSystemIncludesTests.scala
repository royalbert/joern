package io.joern.c2cpg.parser

import io.joern.c2cpg.Config
import io.joern.c2cpg.passes.AstCreationPass
import io.joern.c2cpg.utils.IncludeAutoDiscovery
import io.shiftleft.semanticcpg.utils.FileUtil
import io.shiftleft.semanticcpg.utils.FileUtil.*
import org.eclipse.cdt.core.dom.ast.gnu.cpp.GPPLanguage
import org.scalatest.matchers.should.Matchers
import org.scalatest.wordspec.AnyWordSpec

import java.nio.file.Files

class HeaderSystemIncludesTests extends AnyWordSpec with Matchers {

  "A `.h` header parsed as C++" should {
    "read the C++ library's headers from the C++ system include paths" in {
      FileUtil.usingTemporaryDirectory("headerSystemIncludes") { dir =>
        val config = Config().withInputPath(dir.toString).withIncludePathsAutoDiscovery(true)
        val cpp    = IncludeAutoDiscovery.discoverIncludePathsCPP(config)
        val c      = IncludeAutoDiscovery.discoverIncludePathsC(config)
        assume(
          cpp.exists(path => Files.isRegularFile(path / "cstdint")) && !c.exists(path =>
            Files.isRegularFile(path / "cstdint")
          )
        )
        val header = dir / "widths.h"
        Files.writeString(header, "#pragma once\n#include <cstdint>\nstd::uint32_t width();\n")
        val parser     = new CdtParser(config, new HeaderFileFinder(config), None)
        val List(unit) = parser.parse(header, GPPLanguage.getDefault, AstCreationPass.Accumulator()).toList
        unit.getIncludeDirectives.toList.filter(_.getName.toString == "cstdint").map(_.isResolved) shouldBe List(true)
      }
    }
  }

  "A `.h` header parsed as C++ that includes a C library header the C++ library wraps" should {
    "reach the C library's header through the wrapper's `#include_next`, not a same-named header of the code base" in {
      FileUtil.usingTemporaryDirectory("headerSystemIncludes") { dir =>
        val config = Config().withInputPath(dir.toString).withIncludePathsAutoDiscovery(true)
        val cpp    = IncludeAutoDiscovery.discoverIncludePathsCPP(config).toList
        // a C++ library whose `stdlib.h` wraps the C library's with an `#include_next`, ahead of that one
        val wrapper = cpp
          .map(_ / "stdlib.h")
          .find(path =>
            Files.isRegularFile(path) && "#\\s*include_next\\s*<stdlib\\.h>".r
              .findFirstIn(Files.readString(path))
              .isDefined
          )
        assume(wrapper.isDefined)
        val decoy = dir / "compat" / "stdlib.h"
        decoy.createWithParentsIfNotExists(createParents = true)
        Files.writeString(decoy, "#define CODE_BASE_STDLIB 1\n")
        val header = dir / "alloc.h"
        Files.writeString(header, "#pragma once\n#include <stdlib.h>\nvoid *take(size_t size);\n")
        val parser     = new CdtParser(config, new HeaderFileFinder(config), None)
        val List(unit) = parser.parse(header, GPPLanguage.getDefault, AstCreationPass.Accumulator()).toList
        val stdlib     = unit.getIncludeDirectives.toList.filter { directive =>
          directive.isActive && directive.getName.toString == "stdlib.h"
        }
        // the C++ library's wrapper is read, by the C++ system include paths
        stdlib.map(directive => java.nio.file.Paths.get(directive.getPath).normalize()) should contain(
          wrapper.get.normalize()
        )
        stdlib.map(_.isResolved).distinct shouldBe List(true)
        stdlib.map(_.getPath).filter(_.startsWith(dir.toString)) shouldBe Nil
        unit.getMacroDefinitions.toList.map(_.getName.toString) should not contain "CODE_BASE_STDLIB"
      }
    }
  }
}
