import Lean
import Clever.Core.RangeProofs
/-!
Axiom audit of the proofs that Elab's range analysis deletes only checks that cannot fail
(`Clever/Core/RangeProofs.lean`, invariant 7 of `Clever/Core/Core.lean`):

    lake env lean proofs/range_audit.lean         # fails at elaboration time
    lake env lean --run proofs/range_audit.lean   # the same audit from `main`, exit code 1

Prints every theorem below with its axioms, and fails if one is missing, is not a theorem, or
depends on anything but `propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`, no
`Lean.ofReduceBool` from `native_decide`/`bv_decide`). It also checks that `rangeOf` is an
ordinary (total) definition, not an opaque `partial` one, so the theorems are about the code
Elab runs.
-/
open Lean Elab Command

def required : List Name := [
  `Clever.Core.RangeProofs.evalBin_uint_ok,
  `Clever.Core.RangeProofs.evalBin_uint_lt,
  `Clever.Core.RangeProofs.binRange_sound,
  `Clever.Core.RangeProofs.canElide_sound,
  `Clever.Core.RangeProofs.signedShift_elide_sound,
  `Clever.Core.RangeProofs.rangeOf_opaque,
  `Clever.Core.RangeProofs.rangeOf_sound,
  `Clever.Core.RangeProofs.allowed_of_evU,
  `Clever.Core.RangeProofs.RangeInv.nil,
  `Clever.Core.RangeProofs.RangeInv.bind,
  `Clever.Core.RangeProofs.RangeInv.set,
  `Clever.Core.RangeProofs.setRangeOf_sound,
  `Clever.Core.RangeProofs.forRange_sound,
  `Clever.Core.RangeProofs.forRange_bind_sound,
  `Clever.Core.RangeProofs.lanesFor_bind_sound,
  `Clever.Core.RangeProofs.index_elide_sound,
  `Clever.Core.RangeProofs.sub_elide_sound,
  `Clever.Core.RangeProofs.records_elide_sound,
  `Clever.Core.RangeProofs.records_elide_needs_pos_k,
  `Clever.Core.RangeProofs.access_elide_sound,
  `Clever.Core.RangeProofs.needCheck_eq,
  `Clever.Core.RangeProofs.mkBinary_eq,
  `Clever.Core.RangeProofs.mkBinary_sound]

/-- Definitions the theorems are about; each must be an ordinary definition (`partial` ones
are opaque constants, about which nothing can be proven). -/
def requiredDefs : List Name := [`Clever.Core.Elab.rangeOf]

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The audit: one line per constant, and the list of problems (empty when it passes). -/
def audit (env : Environment) (axiomsOf : Name → IO (Array Name)) :
    IO (List String × List String) := do
  let mut lines : List String := []
  let mut bad : List String := []
  for c in required do
    let some (.thmInfo _) := env.find? c
      | bad := bad ++ [s!"MISSING theorem {c}"]; continue
    let axs ← axiomsOf c
    let extra := axs.toList.filter (!allowed.contains ·)
    if extra.isEmpty then lines := lines ++ [s!"  {c}: {axs.toList}"]
    else bad := bad ++ [s!"{c}: EXTRA AXIOMS {extra}"]
  for c in requiredDefs do
    let some (.defnInfo _) := env.find? c
      | bad := bad ++ [s!"{c} is not an ordinary definition (partial or missing)"]; continue
    let axs ← axiomsOf c
    let extra := axs.toList.filter (!allowed.contains ·)
    if extra.isEmpty then lines := lines ++ [s!"  {c} (def): {axs.toList}"]
    else bad := bad ++ [s!"{c}: EXTRA AXIOMS {extra}"]
  return (lines, bad)

def axiomsIn (env : Environment) (c : Name) : IO (Array Name) := do
  let (axs, _) ← (collectAxioms c : CoreM (Array Name)).toIO
    { fileName := "<audit>", fileMap := default } { env }
  return axs

-- elaboration-time audit: `lake env lean proofs/range_audit.lean` fails if it does
run_cmd do
  let env ← getEnv
  let (lines, bad) ← audit env (axiomsIn env)
  let summary := s!"{required.length} theorems, {requiredDefs.length} definition"
  logInfo m!"{String.intercalate "\n" lines}\n{summary}"
  unless bad.isEmpty do
    throwError m!"range audit failed:\n{String.intercalate "\n" bad}"

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Clever.Core.RangeProofs }] {} (trustLevel := 0)
  let (lines, bad) ← audit env (axiomsIn env)
  for l in lines do IO.println l
  for b in bad do IO.println s!"  {b}"
  IO.println s!"{required.length} theorems, {requiredDefs.length} definition"
  return if bad.isEmpty then 0 else 1
