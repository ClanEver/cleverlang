import Clever.Proof.Prove

/-!
# Clever.Tools.ProveRun — the prover, as `clever gate` and `clever mutate` call it

The one place these tools call the prover, so that a change of its interface (or of its
cache) is a change of this file.

Owner: tooling.
-/

namespace Clever.Tools

/-- The verdicts of every law, `ensures` clause and loop invariant of `core`. -/
structure ProveRun where
  lean    : String
  entries : List Proof.Entry

/-- Prove `core`, the program `elab_` makes of `src`: Lean with its audit, then Clever's
kernel, then the check of the dependencies across both (what `clever prove` does). `fresh`
ignores the Lean verdicts of `cacheDir` and asks Lean again; the kernel rechecks every
certificate either way. Throws when the prover cannot run (no Lean, a compiler bug). -/
def proveProgram (src : String) (core : Core.Program) (cacheDir : System.FilePath)
    (fresh : Bool) (elab_ : String → Except String Core.Program := (Driver.frontend ·)) :
    IO ProveRun := do
  let (lean, entries, _, parts) ← Proof.checkLawsWithParts core cacheDir fresh
  let entries ← Proof.kernelEntries src core entries cacheDir (!fresh) elab_
  return { lean, entries := Proof.kernelDeps core parts entries }

/-- Does the entry say the law is proven (by Lean, natively, by the kernel, or assuming
extern contracts)? -/
def isProvenEntry (e : Proof.Entry) : Bool := e.status.startsWith "proven"

/-- Is this an `ensures` entry: its function and the clause's index. -/
def ensuresOf (e : Proof.Entry) : Option (String × Nat) := do
  if e.kind != "ensures" then none
  let f ← e.function
  let k ← ((e.name.splitOn ".ensures.").getLast?).bind (·.toNat?)
  pure (f, k)

/-- The invariant an entry is about: its function and index. -/
def invariantOf (e : Proof.Entry) : Option (String × Nat) := do
  if e.kind != "invariant" then none
  let f ← e.function
  let k ← ((e.name.splitOn ".invariant.").getLast?).bind (·.toNat?)
  pure (f, k)

end Clever.Tools
