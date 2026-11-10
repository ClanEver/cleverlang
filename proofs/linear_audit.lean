import Lean
import Clever.Flow.Linear.CertProofs
import Clever.Flow.Linear.Lemmas
/-!
Axiom audit of the linear fact engine's proofs (SPEC-v2 §1.6, §1.11), run by
`proofs/check.sh`:

    lake env lean --run proofs/linear_audit.lean

Prints `check_sound` and every fact-rule lemma of `Clever/Flow/Linear/Lemmas.lean` with
its axioms, and exits nonzero if one depends on anything but `propext`,
`Classical.choice`, `Quot.sound` (no `sorryAx`, no `Lean.ofReduceBool`), or is missing.
-/
open Lean

def required : List Name := [
  `Clever.Flow.Linear.check_sound,
  `Clever.Flow.Linear.Lemmas.add_exact, `Clever.Flow.Linear.Lemmas.add_exact_of_ge,
  `Clever.Flow.Linear.Lemmas.sub_exact, `Clever.Flow.Linear.Lemmas.mul_exact,
  `Clever.Flow.Linear.Lemmas.mulhi_bounds, `Clever.Flow.Linear.Lemmas.shl_exact,
  `Clever.Flow.Linear.Lemmas.shl_bounds, `Clever.Flow.Linear.Lemmas.lshr_bounds,
  `Clever.Flow.Linear.Lemmas.udiv_bounds, `Clever.Flow.Linear.Lemmas.urem_bounds,
  `Clever.Flow.Linear.Lemmas.and_bounds, `Clever.Flow.Linear.Lemmas.addCarry_eq,
  `Clever.Flow.Linear.Lemmas.subBorrow_eq, `Clever.Flow.Linear.Lemmas.or_bounds,
  `Clever.Flow.Linear.Lemmas.ult_iff, `Clever.Flow.Linear.Lemmas.ule_iff,
  `Clever.Flow.Linear.Lemmas.eq_iff, `Clever.Flow.Linear.Lemmas.ne_zero_iff]

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Clever.Flow.Linear.CertProofs },
    { module := `Clever.Flow.Linear.Lemmas }] {} (trustLevel := 0)
  let mut bad := false
  for c in required do
    let some (.thmInfo _) := env.find? c
      | IO.println s!"  MISSING theorem {c}"; bad := true; continue
    let (axs, _) ← (collectAxioms c : CoreM (Array Name)).toIO
      { fileName := "<audit>", fileMap := default } { env }
    let extra := axs.toList.filter (!allowed.contains ·)
    if extra.isEmpty then IO.println s!"  {c}: {axs.toList}"
    else
      IO.println s!"  {c}: EXTRA AXIOMS {extra}"
      bad := true
  IO.println s!"{required.length} theorems"
  return if bad then 1 else 0
