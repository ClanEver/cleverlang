import Lean
import Clever.Flow.LegalizeProofs
/-!
Axiom audit of `Clever/Flow/LegalizeProofs.lean` (run by `proofs/check.sh`):

    lake env lean --run proofs/legalize_audit.lean

Prints every theorem of the namespace `Clever.Flow.Legalize.Proofs` with its axioms and
exits nonzero if one depends on anything but `propext`, `Classical.choice`, `Quot.sound`
(so: no `sorryAx`, no `Lean.ofReduceBool` from `bv_decide` or `native_decide`), or if one of
the theorems the compiler's claims rest on is missing.
-/
open Lean

def required : List Name := [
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

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Clever.Flow.LegalizeProofs }] {} (trustLevel := 0)
  let ns := `Clever.Flow.Legalize.Proofs
  let some idx := env.getModuleIdx? `Clever.Flow.LegalizeProofs
    | IO.eprintln "module not found"; return 1
  let mut bad := false
  let mut n := 0
  for c in env.header.moduleData[idx.toNat]!.constNames do
    let some (.thmInfo _) := env.find? c | continue
    unless ns.isPrefixOf c && !c.isInternal do continue
    if (c.getString!).startsWith "eq_" then continue  -- equation lemmas of the definitions
    let (axs, _) ← (collectAxioms c : CoreM (Array Name)).toIO
      { fileName := "<audit>", fileMap := default } { env }
    let axs : List Name := axs.toList
    let extra : List Name := axs.filter (!allowed.contains ·)
    n := n + 1
    if extra.isEmpty then
      IO.println s!"  {c.replacePrefix ns .anonymous}: {axs}"
    else
      IO.println s!"  {c.replacePrefix ns .anonymous}: EXTRA AXIOMS {extra}"
      bad := true
  for r in required do
    match env.find? (ns ++ r) with
    | some (.thmInfo _) => pure ()
    | _ => IO.println s!"  MISSING theorem {r}"; bad := true
  IO.println s!"{n} theorems"
  return if bad then 1 else 0
