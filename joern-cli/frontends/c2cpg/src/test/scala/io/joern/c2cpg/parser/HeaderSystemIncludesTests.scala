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
}
