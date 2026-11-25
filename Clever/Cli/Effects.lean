import Clever.Driver

/-!
# Clever.Cli.Effects — the commands of the `effects` stream (SPEC-v3 §4)

    clever check --effects F    every function's inferred effect set (§4.3)
    clever c|wasm F --require-noabort   fail the build on a failed `@noabort` obligation

Owner: `effects`.
-/

namespace Clever.Cli.Effects

def usage : List String :=
  ["clever check --effects F", "clever c|wasm F --require-noabort [options]"]

def readSrc (file : String) : IO (Option String) := do
  try return some (← Driver.loadSource file)
  catch e =>
    IO.eprintln s!"clever: cannot read {file}: {e}"
    return none

/-- `clever check --effects F`. -/
def cmdEffects (file : String) : IO UInt32 := do
  let some src ← readSrc file | return 2
  match Driver.frontend src with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok core => IO.print (Core.Effects.render core); return 0

/-- `--require-noabort` (SPEC-v3 §4.3) is an option of `clever c` and `clever wasm`: their
compile functions check every `@noabort` obligation on the module they emit
(`Driver.checkNoAbortBuild`), so with the command's route, optimizer options and proof
manifest, whatever the order of the arguments. -/
def noabortUsage : String :=
  "clever: --require-noabort is an option of `clever c` and `clever wasm`"

def dispatch (argv : List String) : Option (IO UInt32) :=
  match argv with
  | ["check", "--effects", file] | ["check", file, "--effects"] => some (cmdEffects file)
  | _ => none

end Clever.Cli.Effects
