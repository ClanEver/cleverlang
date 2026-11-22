import Lean
import Clever.Flow.LegalizeProofs
import Clever.Flow.LegalizeSound
/-!
Axiom audit of the legalization proofs (run by `proofs/check.sh`):

* `Clever/Flow/LegalizeProofs.lean`: the `LegalizeLimb` pair algorithms on `BitVec` (every
  theorem of the namespace `Clever.Flow.Legalize.Proofs`);
* the soundness of the limb rewrite against `CallSem` (`Clever/Flow/LegalizeSound.lean` and
  the modules it collects: `LegalizeSoundCore`, `Rot`, `Mulhi`, `Div`, `Func`): every theorem
  of these modules.

Checked twice: when the file is elaborated (`lake env lean proofs/legalize_audit.lean` fails
if a required theorem is missing, or if any audited theorem depends on an axiom other than
`propext`, `Classical.choice`, `Quot.sound`: no `sorryAx`, no `Lean.ofReduceBool` from
`bv_decide` or `native_decide`), and by `main`:

    lake env lean --run proofs/legalize_audit.lean

which prints every audited theorem with its axioms and exits nonzero on the same conditions.
-/
open Lean

/-- The theorems of `LegalizeProofs` the compiler's claims rest on (namespace
`Clever.Flow.Legalize.Proofs`). -/
def requiredLimb : List Name := [
  `pairAdd_correct, `pairSub_correct, `pairMul_correct, `mulhiShort_correct,
  `mulhiSum_correct, `pairShl_correct, `pairShr_correct, `pairCmp_correct,
  `limb_add, `limb_sub, `limb_mul, `limb_and, `limb_or, `limb_shl, `limb_lshr, `limb_mulhi,
  `limb_eq, `limb_ne, `limb_ult, `limb_ule, `bool_and, `bool_or, `bool_zext,
  `wide_add, `wide_sub, `wide_mul, `wide_shl, `wide_lshr, `wide_cmp,
  -- the w32 limb width (SPEC-v3 §11.1, the JS target)
  `pairAdd32_correct, `pairSub32_correct, `pairMul32_correct, `mulhiShort32_correct,
  `mulhiSum32_correct, `pairShl32_correct, `pairShr32_correct, `pairCmp32_correct,
  `pairBitwise32_correct, `limb32_add, `limb32_sub, `limb32_mul, `limb32_shl, `limb32_lshr,
  `limb32_mulhi, `limb32_ult, `limb32_eq]

/-- The modules of the soundness proof (every theorem of each is audited). -/
def soundModules : List Name := [
  `Clever.Flow.LegalizeSoundCore, `Clever.Flow.LegalizeSoundRot,
  `Clever.Flow.LegalizeSoundMulhi, `Clever.Flow.LegalizeSoundDiv,
  `Clever.Flow.LegalizeSoundFunc, `Clever.Flow.LegalizeSound]

/-- The theorems the claims of `LegalizeSound.lean` rest on (namespace
`Clever.Flow.LegalizeSound`). -/
def requiredSound : List Name := [
  -- the rewriting monad: every rewrite only appends code and allocates locals
  `bind_ok, `lfail_ok, `Grows.legInst, `Grows.legInsts,
  -- the representation relation: operand reads, destination writes
  `rd_spec, `rds_spec, `Rel.set, `rel_setMany, `writeBool_spec, `writeTwo_spec,
  -- runs that respect the rewrite's preconditions are CallSem runs; the simulation
  `execP_exec, `sim_succ, `sim_all,
  -- the simple instructions
  `stepOK_mov, `stepOK_not, `stepOK_zext, `stepOK_trunc, `stepOK_sext, `stepOK_select,
  `stepOK_bin, `bin_native, `bin_narrow, `bin_narrow_rot, `bin_cmp,
  -- the pair operations: the LegalizeLimb algorithms at both limb widths
  `agrees64, `agrees32, `pairOK64, `pairOK32, `lsim_mulhiLimb, `pbok_of_sim, `pbok_of_simN,
  `pbok_add, `pbok_sub, `pbok_mul, `pbok_shl, `pbok_lshr, `pbok_and, `pbok_or, `pbok_xor,
  -- the rotates (LegalizeSoundRot)
  `rot2_small, `rot2_swap, `pairRotV_val, `sim_pairRotl, `rotOK, `pbok_rotl, `pbok_rotr,
  -- mulhiU at the split width (LegalizeSoundMulhi)
  `prod_cols, `mulhi_arith, `pbok_mulhiU,
  -- udiv / urem through the division helper (LegalizeSoundDiv)
  `pbok_divmod, `pbok_udiv, `pbok_urem,
  -- the assembly (LegalizeSoundFunc)
  `pbok_all, `stepOK_all, `hardOK, `stepOK_cfg, `legInsts_sim,
  -- the configurations Legalize runs (LegalizeSound)
  `cfgOK_wasm, `cfgOK_w32, `legInsts_wasm_sim, `legInsts_wasmC_sim, `legInsts_w32wasm_sim,
  `legInsts_w32_sim]

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The axioms of `c`, or `none` if `c` is not a theorem of `env`. -/
def axiomsOf (env : Environment) (c : Name) : IO (Option (List Name)) := do
  let some (.thmInfo _) := env.find? c | return none
  let (axs, _) ← (collectAxioms c : CoreM (Array Name)).toIO
    { fileName := "<audit>", fileMap := default } { env }
  return some axs.toList

/-- The theorems declared by `mod` (no internal names, no equation lemmas) that `keep`
selects. -/
def moduleTheorems (env : Environment) (mod : Name) (keep : Name → Bool) : Option (List Name) := do
  let idx ← env.getModuleIdx? mod
  let cs := env.header.moduleData[idx.toNat]!.constNames.toList
  return cs.filter fun c =>
    keep c && !c.isInternal && !(c.getString!).startsWith "eq_" &&
      match env.find? c with
      | some (.thmInfo _) => true
      | _ => false

/-- Audit the theorems `cs` (report names relative to `ns`) and require `req` (relative to
`ns`): the report lines and whether all passed. -/
def auditList (env : Environment) (ns : Name) (cs req : List Name) :
    IO (List String × Bool) := do
  let mut lines : List String := []
  let mut ok := true
  for c in cs do
    let some axs ← axiomsOf env c | continue
    let extra := axs.filter (!allowed.contains ·)
    let short := c.replacePrefix ns .anonymous
    if extra.isEmpty then lines := lines ++ [s!"  {short}: {axs}"]
    else
      lines := lines ++ [s!"  {short}: EXTRA AXIOMS {extra}"]
      ok := false
  for r in req do
    if (← axiomsOf env (ns ++ r)).isNone then
      lines := lines ++ [s!"  MISSING theorem {ns ++ r}"]
      ok := false
  return (lines, ok)

def audit (env : Environment) : IO (List String × Bool) := do
  -- LegalizeProofs: the theorems of its namespace
  let limbNs := `Clever.Flow.Legalize.Proofs
  let some limb := moduleTheorems env `Clever.Flow.LegalizeProofs (limbNs.isPrefixOf ·)
    | return (["module Clever.Flow.LegalizeProofs not found"], false)
  let (l1, ok1) ← auditList env limbNs limb requiredLimb
  -- the soundness modules: all their theorems
  let soundNs := `Clever.Flow.LegalizeSound
  let mut sound : List Name := []
  for m in soundModules do
    let some cs := moduleTheorems env m (fun _ => true)
      | return ([s!"module {m} not found"], false)
    sound := sound ++ cs
  let (l2, ok2) ← auditList env soundNs sound requiredSound
  return (["LegalizeProofs (the LegalizeLimb algorithms on BitVec):"] ++ l1 ++
      [s!"LegalizeProofs: {limb.length} theorems",
       "LegalizeSound (the limb rewrite against CallSem):"] ++ l2 ++
      [s!"LegalizeSound: {sound.length} theorems"], ok1 && ok2)

-- at elaboration: fail if a theorem is missing or uses another axiom
open Elab Command in
run_cmd do
  let (lines, ok) ← audit (← getEnv)
  logInfo (String.intercalate "\n" lines)
  unless ok do throwError "legalize_audit: a theorem is missing or uses a non-standard axiom"

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Clever.Flow.LegalizeProofs },
    { module := `Clever.Flow.LegalizeSound }] {} (trustLevel := 0)
  let (lines, ok) ← audit env
  for l in lines do IO.println l
  return if ok then 0 else 1
