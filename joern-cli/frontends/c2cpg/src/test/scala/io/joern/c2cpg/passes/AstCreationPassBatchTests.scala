package io.joern.c2cpg.passes

import flatgraph.misc.DebugDump.debugDump
import io.joern.c2cpg.Config
import io.joern.c2cpg.parser.CdtParser.HeaderFileParserLanguage
import io.joern.c2cpg.parser.FileDefaults
import io.joern.x2cpg.X2Cpg.{newEmptyCpg, withNewEmptyCpg}
import io.shiftleft.codepropertygraph.generated.Cpg
import io.shiftleft.semanticcpg.language.*
import io.shiftleft.semanticcpg.utils.FileUtil
import org.eclipse.cdt.core.dom.ast.gnu.c.GCCLanguage
import org.eclipse.cdt.core.model.ILanguage
import org.scalatest.matchers.should.Matchers
import org.scalatest.wordspec.AnyWordSpec

import java.nio.file.{Files, Path}
import java.util.concurrent.ConcurrentLinkedQueue
import java.util.concurrent.atomic.AtomicInteger
import scala.jdk.CollectionConverters.*
import scala.util.Using

class AstCreationPassBatchTests extends AnyWordSpec with Matchers {

  "AstCreationPass" should {
    "apply batches in file order and preserve the graph and the merged declarations" in {
      val dir = Files.createTempDirectory("c2cpgBatch")
      try {
        val sources = List(
          "int declared(int first); int defined(int x);",
          "int call(int x) { return declared(x); }",
          "int declared(int second);",
          "int defined(int x) { return x; }",
          "long last(long arg) { return arg; }"
        )
        Files.writeString(dir.resolve("shared.h"), "typedef int shared;")
        sources.zipWithIndex.foreach { case (source, index) =>
          val extension = if (index == sources.size - 1) "cpp" else "c"
          Files.writeString(dir.resolve(s"file$index.$extension"), "#include \"shared.h\"\n" + source)
        }
        val config = Config().withInputPath(dir.toString)
        Using.resources(newEmptyCpg(), newEmptyCpg()) { (batched, reference) =>
          val visible = new ConcurrentLinkedQueue[Int]()
          val pass    = new AstCreationPass(batched, Nil, FileDefaults.SourceFileExtensions, config) {
            override protected def partsPerBatch: Int = 2
            override def runOnPart(
              builder: DiffGraphBuilder,
              part: (Path, ILanguage),
              accumulator: AstCreationPass.Accumulator
            ): Unit = {
              visible.add(batched.file.size)
              super.runOnPart(builder, part, accumulator)
            }
          }
          pass.createAndApply()
          visible.asScala.toList shouldBe List(0, 0, 2, 2, 4)

          val single = new AstCreationPass(reference, Nil, FileDefaults.SourceFileExtensions, config)
          val diff   = Cpg.newDiffGraphBuilder
          single.runWithBuilder(diff)
          flatgraph.DiffGraphApplier.applyDiff(reference.graph, diff)
          debugDump(batched.graph) shouldBe debugDump(reference.graph)
          pass.typesSeen() shouldBe single.typesSeen()
          pass.headerIncludes() shouldBe single.headerIncludes()
          pass.headerIncludes().values.toList shouldBe List(HeaderFileParserLanguage.Both)
          val declarations = pass.unhandledMethodDeclarations()
          declarations.keys.toList shouldBe List("declared")
          declarations("declared").fileName shouldBe "file0.c"
        }
      } finally {
        FileUtil.delete(dir, swallowIoExceptions = true)
      }
    }

    "complete an empty pass with the previous accumulator" in {
      Using.resource(newEmptyCpg()) { cpg =>
        val previous = AstCreationPass.Accumulator()
        previous.registerType("FromSource")
        val pass = new AstCreationPass(cpg, Nil, Set.empty, Config(), Some(previous)) {
          override def generateParts(): Array[(Path, ILanguage)] = Array.empty
        }
        pass.createAndApply()
        pass.typesSeen() shouldBe Set("FromSource")
      }
    }

    "honor sequential execution and finish once when a part fails" in {
      Using.resource(newEmptyCpg()) { cpg =>
        val events = new ConcurrentLinkedQueue[String]()
        val pass   = new AstCreationPass(cpg, Nil, Set.empty, Config()) {
          override protected def partsPerBatch: Int              = 2
          override def init(): Unit                              = events.add("init")
          override def isParallel: Boolean                       = false
          override def generateParts(): Array[(Path, ILanguage)] =
            Array.tabulate(5)(index => (Path.of(index.toString), GCCLanguage.getDefault))
          override def runOnPart(
            builder: DiffGraphBuilder,
            part: (Path, ILanguage),
            accumulator: AstCreationPass.Accumulator
          ): Unit = {
            events.add(part._1.toString)
            if (part._1.toString == "2") throw new IllegalStateException("stop")
          }
          override def finish(): Unit = events.add("finish")
        }
        intercept[IllegalStateException](pass.createAndApply())
        events.asScala.toList shouldBe List("init", "0", "1", "2", "finish")
      }
    }

    "keep the applied batches in the stored graph when a later part fails" in {
      val dir = Files.createTempDirectory("c2cpgBatchFailure")
      try {
        (0 to 2).foreach { index =>
          Files.writeString(dir.resolve(s"file$index.c"), s"int f$index(void) { return $index; }")
        }
        val output   = dir.resolve("cpg.bin")
        val finished = new AtomicInteger()
        val result   = withNewEmptyCpg(output.toString, Config().withInputPath(dir.toString)) { (cpg, config) =>
          new AstCreationPass(cpg, Nil, FileDefaults.SourceFileExtensions, config) {
            override protected def partsPerBatch: Int = 2
            override def runOnPart(
              builder: DiffGraphBuilder,
              part: (Path, ILanguage),
              accumulator: AstCreationPass.Accumulator
            ): Unit = {
              if (part._1.getFileName.toString == "file2.c") throw new IllegalStateException("stop")
              super.runOnPart(builder, part, accumulator)
            }
            override def finish(): Unit = finished.incrementAndGet()
          }.createAndApply()
        }
        result.failed.get shouldBe an[IllegalStateException]
        finished.get shouldBe 1
        Using.resource(Cpg.withStorage(output)) { stored =>
          stored.file.name.l.sorted shouldBe List("file0.c", "file1.c")
        }
      } finally {
        FileUtil.delete(dir, swallowIoExceptions = true)
      }
    }
  }
}
