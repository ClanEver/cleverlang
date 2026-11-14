import Lean
import Gate0
/-!
Axiom audit of the Gate 0 model (run by `proofs/gate0/check.sh`):

    lake env lean --run proofs/gate0/audit.lean

Prints every theorem of the `Gate0.*` modules with its axioms and exits nonzero if one depends
on anything but `propext`, `Classical.choice`, `Quot.sound` (so: no `sorryAx`, no
`Lean.ofReduceBool`), or if one of the theorems docs/spec/GATE0.md cites is missing.
-/
open Lean

def required : List Name := [
  -- kernel: soundness and consistency, for every sound evaluator
  `check_sound, `consistent, `no_zero_eq_one, `evRef_sound, `consistent_ref,
  `infer_sound, `fnsOk, `fns_find,
  -- acceleration: agreement, equality of evaluators, consistency transferred
  `decode_denA, `decode_fnsA, `evAcc_eq_evRef, `evAcc_sound, `check_acc_eq_ref,
  `consistent_acc,
  `Bin.val_add, `Bin.val_mul, `Bin.val_ofNat, `toNat_toU64,
  `den_natAddBody, `den_natMulBody, `den_u64AddBody, `den_u64MulBody,
  `den_bytesAppendBody, `den_bytesLengthBody,
  -- the kernel at work
  `stdBook_wf, `u64_small_ref, `u64_small_acc, `u64_wrap_acc, `nat_big_acc, `u64_wrong_acc,
  `bytes_acc, `bytes_ref, `canon_checks,
  -- fragments
  `runP_logic, `law_holds_in_programs, `loop_diverges, `loop_contract, `badBook_not_wf,
  `bad_book_proves_false,
  -- state passing
  `tup_update, `elab_correct, `aliased_exec, `aliased_elab, `aliasing_breaks_elab,
  `transfer_conserves, `transfer_conserves_exec,
  -- reduction agreement (the syntactic form)
  `step_sound, `steps_sound, `natAdd_reduces, `erase_reduces]

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def modules : List Name := [`Gate0.Core, `Gate0.Std, `Gate0.Kernel, `Gate0.Accel,
  `Gate0.Examples, `Gate0.Fragments, `Gate0.StatePassing, `Gate0.Reduction]

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Gate0 }] {} (trustLevel := 0)
  let ns := `Gate0
  let mut bad := false
  let mut n := 0
  for m in modules do
    let some idx := env.getModuleIdx? m
      | IO.eprintln s!"module {m} not found"; return 1
    for c in env.header.moduleData[idx.toNat]!.constNames do
      let some (.thmInfo _) := env.find? c | continue
      unless ns.isPrefixOf c && !c.isInternal do continue
      if (c.getString!).startsWith "eq_" then continue
      let (axs, _) ← (collectAxioms c : CoreM (Array Name)).toIO
        { fileName := "<audit>", fileMap := default } { env }
      let axs : List Name := axs.toList
      let extra : List Name := axs.filter (!allowed.contains ·)
      n := n + 1
      unless extra.isEmpty do
        IO.println s!"  {c}: EXTRA AXIOMS {extra}"
        bad := true
  for r in required do
    match env.find? (ns ++ r) with
    | some (.thmInfo _) =>
      let (axs, _) ← (collectAxioms (ns ++ r) : CoreM (Array Name)).toIO
        { fileName := "<audit>", fileMap := default } { env }
      IO.println s!"  {r}: {axs.toList}"
    | _ => IO.println s!"  MISSING theorem {r}"; bad := true
  IO.println s!"{n} theorems, {required.length} required, all audited"
  return if bad then 1 else 0
