package io.joern.c2cpg.parser

import org.apache.commons.lang3.StringUtils

object FileDefaults {

  val CExt: String            = ".c"
  val CppExt: String          = ".cpp"
  val PreprocessedExt: String = ".i"

  val CHeaderFileExtension: String = ".h"

  // The suffixes gcc takes as C++ (`-x c++` and `-x c++-header` by suffix): `.cc`, `.cp`, `.cxx`, `.cpp`, `.CPP`,
  // `.c++`, `.C`; `.hh`, `.H`, `.hp`, `.hxx`, `.hpp`, `.HPP`, `.h++`, `.tcc`. A directory walk matches them exactly.
  val CppHeaderFileExtensions: Set[String] =
    Set(".hpp", ".hh", ".hp", ".hxx", ".h++", ".tcc", ".H", ".HPP")

  val HeaderFileExtensions: Set[String] =
    CppHeaderFileExtensions ++ Set(CHeaderFileExtension)

  private val CppSourceFileExtensions: Set[String] =
    Set(".cc", ".cxx", ".cpp", ".cp", ".c++", ".C", ".CPP", ".ccm", ".cxxm", ".c++m")

  val CppFileExtensions: Set[String] =
    CppSourceFileExtensions ++ CppHeaderFileExtensions

  val SourceFileExtensions: Set[String] =
    CppSourceFileExtensions ++ Set(CExt)

  // Where case alone changes the language, as for gcc, the suffix is matched exactly: `.C` is C++ and `.c` C, `.H` a
  // C++ header and `.h` a C header. Every other suffix matches ignoring case (`.Cpp`, `.CC`), as projects written on
  // Windows spell them.
  private val CaseSensitiveCppExtensions: Set[String] = Set(".C", ".H")

  /** Whether `filePath` ends with `extension`, by the same rule: exactly for `.C`, `.c`, `.H` and `.h`, ignoring case
    * for every other suffix.
    */
  def hasExtension(filePath: String, extension: String): Boolean =
    if (CaseSensitiveExtensions.contains(extension)) filePath.endsWith(extension)
    else StringUtils.endsWithIgnoreCase(filePath, extension)

  private val CaseSensitiveExtensions: Set[String] = CaseSensitiveCppExtensions ++ Set(CExt, CHeaderFileExtension)

  def hasCppFileExtension(filePath: String): Boolean =
    CaseSensitiveCppExtensions.exists(ext => filePath.endsWith(ext)) ||
      (CppFileExtensions -- CaseSensitiveCppExtensions).exists(ext => StringUtils.endsWithIgnoreCase(filePath, ext))

  def hasPreprocessedFileExtension(filePath: String): Boolean =
    StringUtils.endsWithIgnoreCase(filePath, PreprocessedExt)

  def hasCHeaderFileExtension(filePath: String): Boolean =
    filePath.endsWith(CHeaderFileExtension)

  def hasCFileExtension(filePath: String): Boolean =
    filePath.endsWith(CExt)

}
