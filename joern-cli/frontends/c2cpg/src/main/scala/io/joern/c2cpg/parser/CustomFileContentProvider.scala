package io.joern.c2cpg.parser

import io.joern.c2cpg.parser.CdtParser.HeaderFileParserLanguage
import io.joern.c2cpg.passes.AstCreationPass
import io.shiftleft.utils.IOUtils
import org.eclipse.cdt.core.dom.ast.IFileNomination
import org.eclipse.cdt.core.parser.ISignificantMacros
import org.eclipse.cdt.core.index.IIndexFileLocation
import org.eclipse.cdt.core.parser.FileContent
import org.eclipse.cdt.internal.core.dom.IIncludeFileResolutionHeuristics
import org.eclipse.cdt.internal.core.parser.IMacroDictionary
import org.eclipse.cdt.internal.core.parser.scanner.InternalFileContent
import org.eclipse.cdt.internal.core.parser.scanner.InternalFileContentProvider
import org.eclipse.cdt.internal.core.parser.scanner.ScannerUtility

import java.nio.file.Paths
import scala.collection.mutable

/** @param systemIncludePaths
  *   the include paths that come from the host's compiler (`--with-include-auto-discovery`), in the order CDT searches
  *   them. For an include written with a directory, a header the code base holds is read in place of a header of the
  *   same include in one of them.
  */
class CustomFileContentProvider(
  headerFileFinder: HeaderFileFinder,
  sourceFile: String,
  accumulator: AstCreationPass.Accumulator,
  systemIncludePaths: Seq[String] = Seq.empty
) extends InternalFileContentProvider {

  // the headers CDT is reading now, each with how often it is open
  private val open = mutable.HashMap.empty[String, Int]

  // the includes each header has asked the lookup by name for
  private val asked = mutable.HashSet.empty[(String, String)]

  // the places CDT has looked at for the include it is resolving, in the order it looked: where nothing was, and where
  // a header in a system include path was held back
  private val looked = mutable.ArrayBuffer.empty[(String, Boolean)]

  // the header held back last, which CDT asks for the content of next
  private var holding: Option[String] = None

  // the header the hook answered, which CDT asks for next and which is not held back
  private var answered: Option[String] = None

  // CDT asks the content provider for each place an include can be in turn: the including file's directory, then each
  // include path. A header that is in none of them is looked up by its name in the code base, once CDT has tried all
  // of them, through CDT's own hook for that. The header found is read under its own path, so the headers it includes
  // are searched from where it is, and `#pragma once` applies to it.
  //
  // For an include written with a directory (`sys/cdefs.h`), the lookup by name stands for the code base's own include
  // paths, which come before the host's system include paths. So a header in a system include path is held back while
  // the code base holds a header whose path ends with that include, and the hook answers the code base's header if the
  // lookup finds one, and the held header otherwise. An `#include_next` that starts its search inside the system
  // include paths, past the first, has passed the code base's paths, and a quoted include found in the including
  // file's own directory comes before them: both are answered with the held header. An include of a file name alone
  // (`stdlib.h`) is read from the system include path: any header of that name in the code base would match it.
  setIncludeResolutionHeuristics(new IIncludeFileResolutionHeuristics {
    override def findInclusion(include: String, currentFile: String): String = {
      val name   = headerFileFinder.fileName(include)
      val places = looked.toList.filter { case (path, _) => headerFileFinder.fileName(path) == name }
      looked.clear()
      val askedAt = places.collectFirst { case (path, false) => path }
      val held    = places.collectFirst { case (path, true) => path }
      // a header asking again while it is open again may be inside a loop that its first answer started
      val again                  = !asked.add((String.valueOf(currentFile), include))
      def byName: Option[String] =
        headerFileFinder.find(include, Option(currentFile), askedAt, if (again) open.keySet.toSet else Set.empty)
      val found = held match {
        case Some(heldPath) if passedCodeBase(include, currentFile, places.map(_._1)) => Some(heldPath)
        case Some(heldPath)                                                           => byName.orElse(Some(heldPath))
        case None                                                                     => byName
      }
      answered = found
      found.orNull
    }
  })

  /** Whether CDT's search for `include` started past the place of the code base's own include paths: in the including
    * file's directory, which a quoted include searches first, or in a system include path after the first.
    */
  private def passedCodeBase(include: String, currentFile: String, places: List[String]): Boolean = {
    def systemIndex(path: String): Int =
      systemIncludePaths.indexWhere(dir => ScannerUtility.createReconciledPath(dir, include) == path)
    val besideIncluder = Option(currentFile)
      .flatMap(file => Option(Paths.get(file).getParent))
      .map(dir => ScannerUtility.createReconciledPath(dir.toString, include))
    places.headOption.exists { first =>
      // CDT looks at the including file's directory again when it is also a system include path
      val inIncluderDirectory =
        besideIncluder.contains(first) && (systemIndex(first) < 0 || places.count(_ == first) > 1)
      inIncluderDirectory || systemIndex(first) > 0
    }
  }

  /** Whether `path` is in a system include path, for an include with a directory that the code base holds. */
  private def heldBack(path: String): Boolean =
    !answered.contains(path) && systemIncludePaths.exists { dir =>
      path.length > dir.length + 1 && path.startsWith(dir) && isSeparator(path.charAt(dir.length)) && {
        val include = path.substring(dir.length + 1)
        include.exists(isSeparator) && headerFileFinder.holds(include)
      }
    }

  private def isSeparator(char: Char): Boolean = char == '/' || char == '\\'

  // CDT asks this for each place it looks at for an active include, before it reads the file there
  override def isIncludedWithPragmaOnceSemantics(path: String): IFileNomination = {
    if (getInclusionExists(path) && heldBack(path)) {
      looked += ((path, true))
      holding = Some(path)
      null
    } else {
      answered = None
      holding = None
      val once = super.isIncludedWithPragmaOnceSemantics(path)
      if (once != null || getInclusionExists(path)) looked.clear() else looked += ((path, false))
      once
    }
  }

  // CDT reports a header it read, once it has left it, unless the header has `#pragma once` or an include guard
  override def addLoadedVersions(path: String, reduceVersions: Int, sig: ISignificantMacros): Unit = {
    super.addLoadedVersions(path, reduceVersions, sig)
    open.get(path).foreach(count => if (count > 1) open(path) = count - 1 else open.remove(path))
  }

  // a header read once only is skipped when included again, so it cannot include itself
  override def reportPragmaOnceSemantics(file: String, nomination: IFileNomination): Unit = {
    super.reportPragmaOnceSemantics(file, nomination)
    open.remove(file)
  }

  override def getContentForInclusion(path: String, macroDictionary: IMacroDictionary): InternalFileContent = {
    if (holding.contains(path)) {
      holding = None
      null
    } else {
      loadContent(path)
    }
  }

  override def getContentForInclusion(ifl: IIndexFileLocation, astPath: String): InternalFileContent = {
    loadContent(astPath)
  }

  private def loadContent(path: String): InternalFileContent = {
    Option
      .when(getInclusionExists(path))(path)
      .map { foundPath =>
        open(foundPath) = open.getOrElse(foundPath, 0) + 1
        updateHeaderFileParserLanguage(foundPath)
        val content = IOUtils.readLinesInFile(Paths.get(foundPath)).mkString("\n").toArray
        FileContent.create(path, false, content).asInstanceOf[InternalFileContent]
      }
      .orNull
  }

  private def updateHeaderFileParserLanguage(foundPath: String): Unit = {
    if (FileDefaults.hasCHeaderFileExtension(foundPath)) {
      val currentLanguage = if (FileDefaults.hasCFileExtension(sourceFile)) { HeaderFileParserLanguage.C }
      else { HeaderFileParserLanguage.Cpp }
      accumulator.updateHeaderFileParserLanguage(foundPath, currentLanguage)
    }
  }

}
