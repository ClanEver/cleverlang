import Lean
import Clever.Flow.ValidateProofs
import Clever.Flow.ValidateSound
import Clever.Prim.BoundsProofs
/-!
Axiom audit of the translation validator's proofs (SPEC-v3 §6.12):

* the value rules (`Clever/Flow/ValidateProofs.lean`) and the path-fact rules;
* the soundness of the walker against `FlowSem` (`Clever/Flow/ValidateSem.lean`,
  `Clever/Flow/ValidateSound.lean`), up to the end-to-end theorem
  `checkFunc_sound_straight`.

Checked twice: when the file is elaborated (`lake env lean proofs/validate_audit.lean`
fails if a theorem is missing or depends on an axiom other than `propext`,
`Classical.choice`, `Quot.sound`), and by `main`, run by `proofs/check.sh`:

    lake env lean --run proofs/validate_audit.lean

which prints every theorem with its axioms and exits nonzero on the same conditions (no
`sorryAx`, no `Lean.ofReduceBool`).
-/
open Lean

def required : List Name := [
  -- value rules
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
  `Clever.Flow.Validate.binRng_hi_le,
  -- path facts: the order facts the walker decides comparisons from
  `Clever.Flow.Validate.cmpRel_complete, `Clever.Flow.Validate.holdsRelL_sound,
  `Clever.Flow.Validate.cmpSide_sound, `Clever.Flow.Validate.decideCmpL_sound,
  -- the semantics: fuel, outcomes without fuel, sequencing, branches
  `Clever.Flow.FlowSem.exec_mono, `Clever.Flow.FlowSem.exec_det, `Clever.Flow.FlowSem.Reach.det,
  `Clever.Flow.FlowSem.then_succ, `Clever.Flow.FlowSem.exec_append_le,
  `Clever.Flow.FlowSem.exec_append_ge, `Clever.Flow.FlowSem.exec_ite,
  `Clever.Flow.FlowSem.reach_ite, `Clever.Flow.FlowSem.reach_append,
  -- the walker's monad
  `Clever.Flow.Validate.ok_bind, `Clever.Flow.Validate.run_bind,
  -- the term graph: meaning, invariant, hash-consing
  `Clever.Flow.Validate.val_eq, `Clever.Flow.Validate.val_prefix,
  `Clever.Flow.Validate.nodeVal_prefix, `Clever.Flow.Validate.mk_spec,
  `Clever.Flow.Validate.node_spec, `Clever.Flow.Validate.immOf_spec,
  `Clever.Flow.Validate.srngOf_spec, `Clever.Flow.Validate.rangeOf_spec,
  `Clever.Flow.Validate.mkImm_spec, `Clever.Flow.Validate.PathOK.prefix,
  -- the term builder (value numbering, folding, rewrites)
  `Clever.Flow.Validate.rngOk_add, `Clever.Flow.Validate.binNode_spec,
  `Clever.Flow.Validate.binMul_spec, `Clever.Flow.Validate.binAdd_spec,
  `Clever.Flow.Validate.binTF_spec, `Clever.Flow.Validate.binT_spec,
  `Clever.Flow.Validate.unT_spec,
  -- a side of the walker against its run
  `Clever.Flow.Validate.SideRel.bind, `Clever.Flow.Validate.use_spec,
  `Clever.Flow.Validate.noteRng_spec, `Clever.Flow.Validate.bindR_spec,
  `Clever.Flow.Validate.decideCond_spec, `Clever.Flow.Validate.RO.noEscape,
  `Clever.Flow.Validate.exec1_spec, `Clever.Flow.Validate.opsDef_of_ne_err,
  `Clever.Flow.Validate.advanceF_spec, `Clever.Flow.Validate.advance_spec,
  `Clever.Flow.Validate.mapM_use_spec,
  -- both sides, the whole function
  `Clever.Flow.Validate.walk_spec, `Clever.Flow.Validate.params_spec,
  `Clever.Flow.Validate.checkFunc_sound_straight,
  -- joins: the path a run takes
  `Clever.Flow.Validate.val_setPick, `Clever.Flow.Validate.Fresh.setPick,
  `Clever.Flow.Validate.Inv.congr, `Clever.Flow.Validate.PathOK.congr,
  `Clever.Flow.Validate.SideRel.congr,
  -- what the walker keeps without a run (the arm of a branch the run does not take)
  `Clever.Flow.Validate.mk_grown, `Clever.Flow.Validate.binNode_ip,
  `Clever.Flow.Validate.binMul_ip, `Clever.Flow.Validate.binAdd_ip,
  `Clever.Flow.Validate.binTF_ip, `Clever.Flow.Validate.binT_ip, `Clever.Flow.Validate.unT_ip,
  `Clever.Flow.Validate.use_ip, `Clever.Flow.Validate.exec1_ip,
  -- branch conditions and joins
  `Clever.Flow.Validate.assumeCond_spec, `Clever.Flow.Validate.ok_forIn_pure,
  `Clever.Flow.Validate.ok_forIn_inv, `Clever.Flow.Validate.join_erase,
  `Clever.Flow.Validate.mapM_opnd_bound, `Clever.Flow.Validate.joinSide_spec,
  -- branches: a side follows the branches it decides
  `Clever.Flow.Validate.RO.showTerm, `Clever.Flow.Validate.exec1_frame,
  `Clever.Flow.Validate.reach_step, `Clever.Flow.Validate.advanceF_br,
  -- the bounds of primitive results the validator, the optimizer and the linear engine use
  `Clever.Prim.Bounds.resultMax_sound, `Clever.Prim.Bounds.ctz_le,
  `Clever.Prim.Bounds.clz_le, `Clever.Prim.Bounds.compress_count_le,
  `Clever.Prim.Bounds.laneMask_lt]

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The axioms of `c`, or `none` if `c` is not a theorem of `env`. -/
def axiomsOf (env : Environment) (c : Name) : IO (Option (List Name)) := do
  let some (.thmInfo _) := env.find? c | return none
  let (axs, _) ← (collectAxioms c : CoreM (Array Name)).toIO
    { fileName := "<audit>", fileMap := default } { env }
  return some axs.toList

/-- Check every required theorem; the report lines and whether all passed. -/
def audit (env : Environment) : IO (List String × Bool) := do
  let mut lines : List String := []
  let mut ok := true
  for c in required do
    match ← axiomsOf env c with
    | none => lines := lines ++ [s!"  MISSING theorem {c}"]; ok := false
    | some axs =>
      let extra := axs.filter (!allowed.contains ·)
      if extra.isEmpty then lines := lines ++ [s!"  {c}: {axs}"]
      else
        lines := lines ++ [s!"  {c}: EXTRA AXIOMS {extra}"]
        ok := false
  return (lines ++ [s!"{required.length} theorems"], ok)

-- at elaboration: fail if a theorem is missing or uses another axiom
open Elab Command in
run_cmd do
  let (lines, ok) ← audit (← getEnv)
  logInfo (String.intercalate "\n" lines)
  unless ok do throwError "validate_audit: a theorem is missing or uses a non-standard axiom"

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Clever.Flow.ValidateProofs },
    { module := `Clever.Flow.ValidateSound }, { module := `Clever.Prim.BoundsProofs }] {}
    (trustLevel := 0)
  let (lines, ok) ← audit env
  for l in lines do IO.println l
  return if ok then 0 else 1
