import Clever.Driver

/-!
# Clever.Cli.Safety — commands of the Safety/Parallel implementer (SPEC-v1 §2 F5)

Owner: Safety/Parallel. `Main.lean` asks `dispatch` about every command line it does not
know itself, so new commands need no change to `Main.lean`.

    clever secrets F.clv      what the secrecy checker did, and what the claim rests on

`secrets` is the §9 part of the trust report (§12): the functions that handle secret data,
every `declassify` with its position, the barriers and masked selects that were inserted,
and the list of what is checked, tested and assumed.
-/

namespace Clever.Cli.Safety

open Clever.Core

/-- `clever secrets F.clv`. Exit code 1 on a compile error. -/
def cmdSecrets (file : String) : IO UInt32 := do
  let src ← try Driver.loadSource file catch e => IO.eprintln s!"{file}: {e}"; return 2
  let res : Except String (List Secrecy.FuncReport) := do
    let ast ← Driver.parse src
    let core ← Elab.elabProgram ast
    pure (← Secrecy.checkWithReport core).2
  match res with
  | .error e => IO.eprintln (Driver.formatError file e); return 1
  | .ok reps =>
    let touched := reps.filter fun r =>
      !r.secretParams.isEmpty || r.secretResult || !r.declassify.isEmpty || r.barriers > 0
    IO.println s!"secret data in {file} (SPEC-v1 §9)"
    if touched.isEmpty then
      IO.println "  no function has a Secret<..> parameter or result, and nothing is declassified"
    for r in touched do
      let ps := if r.secretParams.isEmpty then "none" else ", ".intercalate r.secretParams
      IO.println s!"  {r.name}: secret parameters: {ps}; secret result: {r.secretResult}; barriers: {r.barriers}; masked selects: {r.ctSelects}"
    let ds := reps.flatMap fun r => r.declassify.map fun p => (r.name, p)
    IO.println s!"declassify ({ds.length}); each one is an assumption that the value may be public:"
    for (f, p) in ds do IO.println s!"  {file}:{p.line}:{p.col} in `{f}`"
    IO.println "checked     no branch, address or trap depends on a secret in the reference semantics (the checker is tested, not proven)"
    IO.println "tested      on the test programs: the arm64 and wasm code has no secret-dependent branch (tests/sec/run.sh)"
    IO.println "assumed     clang keeps the property (the ctBool barrier makes the mask opaque; it is not a proof about clang)"
    IO.println "assumed     the CPU's multiply, shift and vector instructions take data-independent time (the DIT bit is not set)"
    IO.println "not claimed speculation; cache state left by earlier code; erasing secrets from memory"
    return 0

/-- `some action` if `argv` is one of this module's commands; the action's result is the
process exit code. -/
def dispatch (argv : List String) : Option (IO UInt32) :=
  match argv with
  | ["secrets", file] => some (cmdSecrets file)
  | _ => none

/-- Usage lines appended to `clever`'s help. -/
def usage : List String := ["clever secrets F"]

end Clever.Cli.Safety
