import Clever.Proof.Prove

/-!
# Clever.Cli.Core — `clever prove` and `clever trust` (SPEC-v1 §11.4, §11.5)

    clever prove F.clv [-o F.proofs.json] [--cache DIR]
    clever prove F.clv --verify M        rerun Lean ignoring the cache; fail on any difference
    clever trust F.clv [--use-proofs M] [--target c|wasm]
-/

namespace Clever.Cli.Core

def usage : List String :=
  ["clever prove F [-o F.proofs.json] [--cache DIR] [--verify M]",
   "clever trust F [--use-proofs M] [--target c|wasm]"]

/-- The value of option `name` and the remaining arguments. -/
def takeOpt (name : String) : List String → Option String × List String
  | a :: v :: rest =>
    if a == name then (some v, rest)
    else let (r, xs) := takeOpt name (v :: rest); (r, a :: xs)
  | xs => (none, xs)

def dispatch (argv : List String) : Option (IO UInt32) :=
  match argv with
  | "prove" :: rest =>
    let (out, rest) := takeOpt "-o" rest
    let (cache, rest) := takeOpt "--cache" rest
    let (verify, rest) := takeOpt "--verify" rest
    match rest with
    | [file] => some (Proof.cmdProve file out cache verify)
    | _ => none
  | "trust" :: rest =>
    let (m, rest) := takeOpt "--use-proofs" rest
    let (t, rest) := takeOpt "--target" rest
    match rest with
    | [file] => some (Proof.cmdTrust file m t)
    | _ => none
  | _ => none

end Clever.Cli.Core
