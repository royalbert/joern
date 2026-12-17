package io.joern.c2cpg.passes

import io.joern.c2cpg.Config
import io.joern.c2cpg.parser.FileDefaults
import io.joern.x2cpg.X2Cpg.newEmptyCpg
import io.joern.x2cpg.report.ScanReport
import io.shiftleft.codepropertygraph.generated.{DiffGraphBuilder, GraphSchema}
import io.shiftleft.semanticcpg.utils.FileUtil
import org.eclipse.cdt.core.dom.ast.gnu.cpp.GPPLanguage
import org.eclipse.cdt.internal.core.dom.parser.cpp.CPPASTName
import org.eclipse.cdt.internal.core.dom.parser.cpp.semantics.CPPSemantics
import org.scalatest.matchers.should.Matchers
import org.scalatest.wordspec.AnyWordSpec

import java.nio.file.Files
import scala.util.Using

class AstCreationPassLookupPointTests extends AnyWordSpec with Matchers {

  "AstCreationPass.runOnPart" should {
    "empty CDT's lookup-point stack after a file whose processing leaves an entry on it" in {
      val dir = Files.createTempDirectory("c2cpgLookupPoints")
      try {
        val failed = Files.writeString(dir.resolve("failed.cpp"), "int dropped() { return 1; }")
        val ok     = Files.writeString(dir.resolve("ok.cpp"), "int kept() { return 2; }")
        val report = new ScanReport()
        Using.resource(newEmptyCpg()) { cpg =>
          val config  = Config().withInputPath(dir.toString)
          val pass    = new AstCreationPass(cpg, Nil, FileDefaults.SourceFileExtensions, config, report = report)
          val builder = new DiffGraphBuilder(GraphSchema) {
            private var failNext                               = true
            override def absorb(right: DiffGraphBuilder): Unit = {
              if (failNext) {
                failNext = false
                CPPSemantics.pushLookupPoint(new CPPASTName("dropped".toCharArray))
                throw new StackOverflowError("test")
              }
              super.absorb(right)
            }
          }
          val accumulator = pass.createAccumulator()
          pass.runOnPart(builder, (failed, GPPLanguage.getDefault), accumulator)
          CPPSemantics.getCurrentLookupPoint shouldBe null
          pass.runOnPart(builder, (ok, GPPLanguage.getDefault), accumulator)
        }
        report.fileEntries.map(entry => (entry.path, entry.cpgGenerated)) shouldBe List(
          ("failed.cpp", false),
          ("ok.cpp", true)
        )
      } finally {
        while (CPPSemantics.getCurrentLookupPoint != null) CPPSemantics.popLookupPoint()
        FileUtil.delete(dir, swallowIoExceptions = true)
      }
    }
  }
}
