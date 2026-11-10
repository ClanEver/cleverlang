/-!
# Clever.Cli.Measure — `clever profile` and `clever asm` (SPEC-v2 §7.1, §7.4)

    clever profile F.clv --driver D.c [--samples N] [--hz 1000] [--json]
                   [--opt-off P1,P2] [--cc-flags "..."] [-- driver args]
    clever asm F.clv --fn NAME [--cc-flags "..."] [--opt-off P1,P2]
                   [--against OBJ_OR_LIB:SYMBOL] [--full] [--json]

Both build with clang, run processes, read rusage and disassemble with llvm-objdump; that
work is in `tools/measure.py`, which these commands run with the same arguments (`$CLEVER`
names this binary, so the tool compiles with it). The checkout is `$CLEVER_HOME`, else the
directory three levels above the binary (`.lake/build/bin/clever`).
Exit codes: 0 success; 1 a build or run failed; 2 usage error.
-/

namespace Clever.Cli.Measure

def usage : List String :=
  ["clever profile F --driver D.c [--samples N] [--hz 1000] [--json] [--opt-off P1,P2] [--cc-flags \"...\"] [-- driver args]",
   "clever asm F --fn NAME [--cc-flags \"...\"] [--opt-off P1,P2] [--against OBJ_OR_LIB:SYMBOL] [--full] [--json]"]

/-- The checkout holding `tools/measure.py`. -/
def home : IO System.FilePath := do
  if let some h ← IO.getEnv "CLEVER_HOME" then
    if h != "" then return h
  let app ← IO.appPath
  let root := (app.parent.bind (·.parent) |>.bind (·.parent) |>.bind (·.parent)).getD "."
  return root

def runTool (argv : List String) : IO UInt32 := do
  let root ← home
  let script := root / "tools" / "measure.py"
  unless ← script.pathExists do
    IO.eprintln s!"clever {argv.headD ""}: {script} not found (set CLEVER_HOME to the clever checkout)"
    return 2
  let app ← IO.appPath
  try
    let child ← IO.Process.spawn {
      cmd := "python3", args := (script.toString :: argv).toArray,
      env := #[("CLEVER", some app.toString)],
      stdin := .inherit, stdout := .inherit, stderr := .inherit }
    return (← child.wait)
  catch e =>
    IO.eprintln s!"clever {argv.headD ""}: cannot run python3: {e}"
    return 2

def dispatch (argv : List String) : Option (IO UInt32) :=
  match argv with
  | "profile" :: _ :: _ => some (runTool argv)
  | "asm" :: _ :: _ => some (runTool argv)
  | _ => none

end Clever.Cli.Measure
