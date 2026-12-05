import Clever.Driver

/-!
# Clever.Tools.SourceMap — the files of a program's text

`Driver.loadSource` reads a program as one text: the entry file, the other files of a
package build after marker lines (`Pkg.Resolve`), or the materialised `generate` expansions
at the end (SPEC-v3 §7.4). `sourceFiles` takes it apart again, for tools that look at tokens
or name positions per file (`clever gate`, `clever mutate`).

Owner: tooling.
-/

namespace Clever.Tools

/-- One file of a program. -/
structure SrcFile where
  /-- The path in messages. -/
  path    : String
  /-- The name in receipts and `declassify.expect`: the base name, after the package's name
  and a `/` for a file of another package. No part of it depends on where the program is. -/
  label   : String
  /-- The line of the program's text that is line 1 of the file. -/
  start   : Nat
  text    : String
  isEntry : Bool := false
  /-- Is the file in the entry's package (or the entry itself, or its generated file)? -/
  isRoot  : Bool := false
  deriving Inhabited

def baseName (p : String) : String := ((p.splitOn "/").getLast?).getD p

def SrcFile.lines (f : SrcFile) : Nat := (f.text.splitOn "\n").length

/-- Does the file hold line `l` of the program's text? -/
def SrcFile.holds (f : SrcFile) (l : Nat) : Bool := f.start ≤ l && l < f.start + f.lines

/-- The files of the program text `src` read from `file` (`Driver.loadSource`). -/
def sourceFiles (file src : String) : List SrcFile :=
  if Pkg.isCombined src then
    let (segs, _) := Pkg.segments src
    let root := (segs.headD default).pkg
    segs.map fun s =>
      let isRoot := s.isEntry || (root != "" && s.pkg == root)
      { path := if s.isEntry then file else s.path
        -- a module's files are labelled by module path (`net/util.clvr`): two modules may
        -- each have a `util.clvr`, and receipts and `declassify.expect` must tell them apart
        label := let b := (if s.mod.isEmpty then "" else s.mod ++ "/") ++ baseName s.path
          if isRoot then b else s!"{s.pkg}/{b}"
        start := s.start, text := s.text, isEntry := s.isEntry, isRoot }
  else
    let mark := s!"\n// ---- generated: {Driver.genFileOf file} ----\n"
    match src.splitOn mark with
    | own :: gen@(_ :: _) =>
      let g := Driver.genFileOf file
      [{ path := file, label := baseName file, start := 1, text := own, isEntry := true, isRoot := true },
       { path := g, label := baseName g, start := (own.splitOn "\n").length + 2,
         text := mark.intercalate gen, isRoot := true }]
    | _ => [{ path := file, label := baseName file, start := 1, text := src, isEntry := true, isRoot := true }]

/-- The file of a position of the program's text, and the position in it. -/
def locate (files : List SrcFile) (p : Clever.Pos) : Option (SrcFile × Clever.Pos) :=
  (files.find? (·.holds p.line)).map fun f => (f, ⟨p.line + 1 - f.start, p.col⟩)

end Clever.Tools
