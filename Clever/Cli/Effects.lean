import Clever.Driver
import Clever.Flow.NoAbort

/-!
# Clever.Cli.Effects — the commands of the `effects` stream (SPEC-v3 §4)

    clever check --effects F    every function's inferred effect set (§4.3)
    clever c F --require-noabort ...   fail the build on a failed `@noabort` obligation

Owner: `effects`.
-/

namespace Clever.Cli.Effects

def usage : List String :=
  ["clever check --effects F", "clever c F --require-noabort [options]"]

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

/-- `clever c F --require-noabort ...` (SPEC-v3 §4.3): check every `@noabort` obligation on
the optimized C pipeline (without a proof manifest: only what the checks engine removes on
its own), then run `k` on the arguments without the flag (the ordinary `clever c`). -/
def requireNoabort (argv : List String) (k : List String → IO UInt32) : IO UInt32 := do
  let rest := argv.filter (· != "--require-noabort")
  let file? := match rest with
    | "c" :: f :: _ => some f
    | _ => none
  let some file := file? | k rest
  -- When `--freestanding` is also set, `Driver.compileCWarn` runs both `@noabort` and
  -- freestanding checks on the exact Flow module built with the user's `--tv` / `--use-proofs`.
  if rest.contains "--freestanding" then return ← k rest
  let some src ← readSrc file | return 2
  match (do Driver.buildFlow (← Driver.frontend src) .c) with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok built =>
    let core := (Driver.frontend src).toOption.getD {}
    let (lines, ok) := Flow.NoAbort.report core built.module
    unless ok do
      for l in lines do IO.eprintln s!"{file}: {l}"
      IO.eprintln s!"clever c: --require-noabort: an `@noabort` obligation failed"
      return 1
    k rest

def dispatch (argv : List String) : Option (IO UInt32) :=
  match argv with
  | ["check", "--effects", file] | ["check", file, "--effects"] => some (cmdEffects file)
  | _ => none

end Clever.Cli.Effects
