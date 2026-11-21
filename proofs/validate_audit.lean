import Lean
import Clever.Flow.ValidateProofs
import Clever.Flow.ValidateSound
import Clever.Prim.BoundsProofs
/-!
Axiom audit of the translation validator's proofs (SPEC-v3 §6.12):

* the value rules (`Clever/Flow/ValidateProofs.lean`) and the path-fact rules;
* the soundness of the walker against `FlowSem` (`Clever/Flow/ValidateSem.lean`,
  `Clever/Flow/ValidateSound.lean`), up to the end-to-end theorems `checkFunc_sound`
  (branches and joins) and `checkFunc_sound_straight`; every theorem of those two files is
  listed.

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
  -- branches: the arm the run skips keeps the invariants, the arm it takes relates both runs,
  -- the join on the path it took, and the whole function
  `Clever.Flow.Validate.advanceF_ip, `Clever.Flow.Validate.advance_ip,
  `Clever.Flow.Validate.mapM_use_ip, `Clever.Flow.Validate.eraseStep_keep,
  `Clever.Flow.Validate.foldl_eraseStep_keep, `Clever.Flow.Validate.joinSide_frame,
  `Clever.Flow.Validate.fresh_spec, `Clever.Flow.Validate.joinPaths_ip,
  `Clever.Flow.Validate.walk_ip, `Clever.Flow.Validate.TySide.congr,
  `Clever.Flow.Validate.reach_ite_split, `Clever.Flow.Validate.reach_ite_join,
  `Clever.Flow.Validate.outMatch_stops, `Clever.Flow.Validate.reach_nil,
  `Clever.Flow.Validate.reach_nil', `Clever.Flow.Validate.reach_ret,
  `Clever.Flow.Validate.reach_trap, `Clever.Flow.Validate.advance_br,
  `Clever.Flow.Validate.SideRel.of_joined, `Clever.Flow.Validate.PathOK.of_fields,
  `Clever.Flow.Validate.Agrees.prefix, `Clever.Flow.Validate.Agrees.trans,
  `Clever.Flow.Validate.Agrees.setPick, `Clever.Flow.Validate.Agrees.refl,
  `Clever.Flow.Validate.join_live, `Clever.Flow.Validate.walk_br,
  `Clever.Flow.Validate.params_ip, `Clever.Flow.Validate.checkFunc_sound,
  -- the other lemmas of the walker's proof (`ValidateSem.lean`, `ValidateSound.lean`)
  `Clever.Flow.Validate.ok_pure, `Clever.Flow.Validate.not_ok_throw,
  `Clever.Flow.Validate.ok_get, `Clever.Flow.Validate.ok_read, `Clever.Flow.Validate.ok_set,
  `Clever.Flow.Validate.ok_modify, `Clever.Flow.Validate.ok_modifyGet,
  `Clever.Flow.Validate.ok_ite, `Clever.Flow.Validate.Prefix.refl,
  `Clever.Flow.Validate.Prefix.trans, `Clever.Flow.Validate.Prefix.push,
  `Clever.Flow.Validate.Inv.lt, `Clever.Flow.Validate.Inv.val_eq,
  `Clever.Flow.Validate.getElem?_push_size, `Clever.Flow.Validate.getElem?_push_lt,
  `Clever.Flow.Validate.getElem!_some, `Clever.Flow.Validate.rngOk_of_lt,
  `Clever.Flow.Validate.cmp_le_one, `Clever.Flow.Validate.Rng.mem_exact_iff,
  `Clever.Flow.Validate.Made.refl, `Clever.Flow.Validate.Made.trans,
  `Clever.Flow.Validate.binOp_eq_of_beq, `Clever.Flow.Validate.w_eq_of_beq,
  `Clever.Flow.Validate.binNat_comm, `Clever.Flow.Validate.SideRel.prefix,
  `Clever.Flow.Validate.treeMap_getElem?_insert, `Clever.Flow.Validate.PathOK.bind,
  `Clever.Flow.Validate.not_ok_throw_bind, `Clever.Flow.Validate.unNat_lt,
  `Clever.Flow.Validate.trunc_mem, `Clever.Flow.Validate.full_mem,
  `Clever.Flow.Validate.unFold_eq, `Clever.Flow.Validate.opTy_tyVal,
  `Clever.Flow.Validate.opTy_lt, `Clever.Flow.Validate.TyEnv.set,
  `Clever.Flow.Validate.modulus_le, `Clever.Flow.Validate.RO.node, `Clever.Flow.Validate.RO.bind,
  `Clever.Flow.Validate.RO.pure, `Clever.Flow.Validate.RO.throw,
  `Clever.Flow.Validate.RO.regionOf, `Clever.Flow.Validate.RO.regionPtr,
  `Clever.Flow.Validate.RO.forIn, `Clever.Flow.Validate.stepped_bindR,
  `Clever.Flow.Validate.stepped_bind, `Clever.Flow.Validate.Made.prefix_val,
  `Clever.Flow.Validate.Made.then, `Clever.Flow.Validate.use_then,
  `Clever.Flow.Validate.step_spec, `Clever.Flow.Validate.Stepped.refl,
  `Clever.Flow.Validate.Stepped.trans, `Clever.Flow.Validate.Stepped.same,
  `Clever.Flow.Validate.isLocal_of_scalar, `Clever.Flow.Validate.scalar_not_ite,
  `Clever.Flow.Validate.scalar_not_brIf, `Clever.Flow.Validate.trapReason_eq_of_beq,
  `Clever.Flow.Validate.w_eq_of_beq', `Clever.Flow.Validate.w_beq_self,
  `Clever.Flow.Validate.PathOK.empty, `Clever.Flow.Validate.rngOfTy_mem,
  `Clever.Flow.Validate.except_throw_bind, `Clever.Flow.Validate.except_throw_ne_ok,
  `Clever.Flow.Validate.inv_empty, `Clever.Flow.Validate.SideRel.loose,
  `Clever.Flow.Validate.tyEnv_foldl, `Clever.Flow.Validate.allTy_mem,
  `Clever.Flow.Validate.Fresh.mono, `Clever.Flow.Validate.Grown.refl,
  `Clever.Flow.Validate.Grown.trans, `Clever.Flow.Validate.Grown.same,
  `Clever.Flow.Validate.mkImm_grown, `Clever.Flow.Validate.RO.srngOf,
  `Clever.Flow.Validate.RO.rangeOf, `Clever.Flow.Validate.RO.immOf,
  `Clever.Flow.Validate.binRng_cmp_hi, `Clever.Flow.Validate.TySide.prefix,
  `Clever.Flow.Validate.TySide.bind, `Clever.Flow.Validate.TySide.of_rel,
  `Clever.Flow.Validate.RO.decideCond, `Clever.Flow.Validate.noteRng_ro,
  `Clever.Flow.Validate.bindR_ro, `Clever.Flow.Validate.stepped_ip,
  `Clever.Flow.Validate.PathOK.addRel, `Clever.Flow.Validate.refineRng_noncmp,
  `Clever.Flow.Validate.treeMap_getElem?_erase, `Clever.Flow.Validate.tyVal_zero,
  `Clever.Flow.Validate.JoinedAs.prefix, `Clever.Flow.Validate.tyOf_spec,
  `Clever.Flow.Validate.eraseStep_fields, `Clever.Flow.Validate.foldl_eraseStep_fields,
  `Clever.Flow.Validate.BrL.append, `Clever.Flow.Validate.allTy_append,
  `Clever.Flow.Validate.writesOf_append, `Clever.Flow.Validate.RO.mapM,
  `Clever.Flow.Validate.note_spec, `Clever.Flow.Validate.Stepped.grow,
  `Clever.Flow.Validate.Stepped.keep, `Clever.Flow.Validate.writes_arm,
  `Clever.Flow.Validate.brI_cases, `Clever.Flow.Validate.RO.mutWrites,
  `Clever.Flow.Validate.RO.eqTerms, `Clever.Flow.Validate.RO.worldDiff,
  `Clever.Flow.Validate.SideOk.prefix, `Clever.Flow.Validate.SideRel.of_vals,
  `Clever.Flow.Validate.TySide.of_vals,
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
