import Lean
import Clever.Flow.ValidateProofs
import Clever.Prim.BoundsProofs
/-!
Axiom audit of the translation validator's value rules (SPEC-v3 §6.12), run by
`proofs/check.sh`:

    lake env lean --run proofs/validate_audit.lean

Prints every theorem of `Clever/Flow/ValidateProofs.lean` the validator relies on with its
axioms, and exits nonzero if one depends on anything but `propext`, `Classical.choice`,
`Quot.sound` (no `sorryAx`, no `Lean.ofReduceBool`), or is missing.
-/
open Lean

def required : List Name := [
  `Clever.Flow.Validate.binNat_lt, `Clever.Flow.Validate.binRng_sound,
  `Clever.Flow.Validate.selfOp_sound, `Clever.Flow.Validate.refineRng_sound,
  `Clever.Flow.Validate.refineRng_swap, `Clever.Flow.Validate.cmpRel_sound,
  `Clever.Flow.Validate.chain_sound, `Clever.Flow.Validate.implies_sound,
  `Clever.Flow.Validate.symm_sound, `Clever.Flow.Validate.add_comm,
  `Clever.Flow.Validate.mul_comm, `Clever.Flow.Validate.and_comm,
  `Clever.Flow.Validate.or_comm, `Clever.Flow.Validate.xor_comm,
  `Clever.Flow.Validate.eq_comm', `Clever.Flow.Validate.ne_comm',
  `Clever.Flow.Validate.addConst_sound, `Clever.Flow.Validate.add_reassoc,
  `Clever.Flow.Validate.add_zero, `Clever.Flow.Validate.mul_bool,
  `Clever.Flow.Validate.meet_sound, `Clever.Flow.Validate.hull_sound,
  -- the bounds of primitive results the validator, the optimizer and the linear engine use
  `Clever.Prim.Bounds.resultMax_sound, `Clever.Prim.Bounds.ctz_le,
  `Clever.Prim.Bounds.clz_le, `Clever.Prim.Bounds.compress_count_le,
  `Clever.Prim.Bounds.laneMask_lt]

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Clever.Flow.ValidateProofs }, { module := `Clever.Prim.BoundsProofs }] {} (trustLevel := 0)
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
