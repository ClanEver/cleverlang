/-
Generates Clever/Backend/LeanKeywords.lean: the words of Lean's token table that are spelled
like identifiers, in an environment with the imports of an emitted Lean model. Lean's
tokenizer reads each such word as a keyword, so the Lean-model backend must quote a Clever
name spelled like one (`«while»`). The table depends on the Lean version and on the imports
(every `syntax` declaration adds its atoms), so it is derived here instead of listed by hand.

  lake env lean --run tools/gen_lean_keywords.lean            # (re)write the file
  lake env lean --run tools/gen_lean_keywords.lean --check    # exit 1 if it is out of date

Run from the repository root.
-/
import Lean

open Lean

/-- What every emitted model imports (`Clever.Backend.LeanModel`, "Shape of the emitted
file"). -/
def modelImports : Array Name := #[`Std.Tactic.BVDecide]

def outPath : System.FilePath := "Clever/Backend/LeanKeywords.lean"

/-- Spelled like an identifier: the same character classes as `LeanModel.isPlainIdent`. -/
def identLike (s : String) : Bool :=
  match s.toList with
  | c :: cs => (c.isAlpha || c == '_') && cs.all fun c => c.isAlphanum || c == '_' || c == '\''
  | [] => false

/-- `"a", "b", …` wrapped at 96 columns, indented by 3. -/
def wrapWords (ws : List String) : String := Id.run do
  let mut lines : Array String := #[]
  let mut cur := ""
  for w in ws do
    let item := s!"\"{w}\""
    if cur.isEmpty then cur := "   " ++ item
    else if cur.length + 2 + item.length + 1 > 96 then
      lines := lines.push (cur ++ ",")
      cur := "   " ++ item
    else cur := cur ++ ", " ++ item
  if !cur.isEmpty then lines := lines.push cur
  "\n".intercalate lines.toList

def render (ws : List String) : String :=
  let imports := ", ".intercalate (modelImports.toList.map fun n => s!"`{n}`")
  s!"/-!
# Clever.Backend.LeanKeywords (generated, do not edit)

Written by `lake env lean --run tools/gen_lean_keywords.lean` with Lean {Lean.versionString};
`tests/run.sh` checks that it is up to date.

The {ws.length} words of Lean's token table that are spelled like identifiers, in an
environment importing what every emitted model imports:
  {imports}
Lean's tokenizer reads each of them as a keyword, never as an identifier, so
`LeanModel.quoteIdent` writes a name spelled like one as `«name»`.
-/

namespace Clever.Backend.LeanModel

def leanTokenWords : List String :=
  [{(wrapWords ws).drop 3}]

end Clever.Backend.LeanModel
"

unsafe def main (args : List String) : IO UInt32 := do
  let check ← match args with
    | [] => pure false
    | ["--check"] => pure true
    | _ => do IO.eprintln "usage: lean --run tools/gen_lean_keywords.lean [--check]"; return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (modelImports.map fun m => { module := m }) {} (loadExts := true)
  let words := (Parser.getTokenTable env).values.toList.filter identLike
  let words := (words.toArray.qsort (· < ·)).toList.eraseDups
  let text := render words
  if check then
    let cur ← try IO.FS.readFile outPath catch _ => pure ""
    if cur != text then
      IO.eprintln s!"{outPath} is out of date (lake env lean --run tools/gen_lean_keywords.lean)"
      return 1
    IO.println s!"{outPath} up to date ({words.length} words)"
    return 0
  IO.FS.writeFile outPath text
  IO.println s!"wrote {outPath} ({words.length} words)"
  return 0
