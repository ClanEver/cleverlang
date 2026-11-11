import Lean
import Clever.Flow.InterpFastProofs
/-!
Axiom audit of `Clever/Flow/InterpFastProofs.lean` (SPEC-v3 §6.11) (run by `proofs/check.sh`):

    lake env lean --run proofs/interpfast_audit.lean

Prints every theorem of the namespace `Clever.Flow.InterpFastProofs` with its axioms and
exits nonzero if one depends on anything but `propext`, `Classical.choice`, `Quot.sound`
(so: no `sorryAx`, no `Lean.ofReduceBool` from `bv_decide` or `native_decide`), or if one of
the theorems SPEC-v3 §6.11 lists is missing.
-/
open Lean

def required : List Name := [
  `bin64_add, `bin64_sub, `bin64_mul, `bin64_and, `bin64_or, `bin64_xor, `bin64_shl,
  `bin64_lshr, `bin64_eq, `bin64_ne, `bin64_ult, `bin64_ule, `bin64_ugt, `bin64_uge,
  `bin64_mulhiU_narrow, `notRV_spec, `trunc_spec, `add128_spec, `sub128_spec, `adcU_spec,
  `sbbU_spec, `mulhi64_spec, `bin64_mulhiU_64, `mul128_spec]

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Clever.Flow.InterpFastProofs }] {} (trustLevel := 0)
  let ns := `Clever.Flow.InterpFastProofs
  let some idx := env.getModuleIdx? `Clever.Flow.InterpFastProofs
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
