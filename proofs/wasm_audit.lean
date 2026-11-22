import Lean
import Clever.Backend.WasmSound
/-!
Axiom audit of the direct Wasm emitter's proofs (`clever wasm --direct`):

* `Clever/Backend/WasmProofs/Base.lean`: refinement of Wasm code, oracle refinement lifted to
  programs, congruence through structured control, `modCall_ref` (whole modules);
* `Clever/Backend/WasmProofs/Stackify.lean`: stackification (`stackify_fref`);
* `Clever/Backend/WasmProofs/Coalesce.lean`: local coalescing (`coalesce_fref`);
* `Clever/Backend/WasmProofs/Peephole.lean`: the peephole rewrites (`peephole_fref`);
* `Clever/Backend/WasmProofs/Arith.lean`, `Isel.lean`: instruction selection on the fragment,
  offset folding (`addrBase_run`, `load_sim`, `store_sim`, `addr_sim`), the four-multiply
  `mulhiU 64` (`mulhi_halves`, `mulhi64_run`, `mulhi_sim`), up to `sel_inst` / `sel_list`;
* `Clever/Backend/WasmSound.lean`: `selNaive_sound` and the end-to-end `emitWasm_sound`.

Every theorem of those modules is checked, and the `required` ones must exist. Checked
twice: when the file is elaborated (`lake env lean proofs/wasm_audit.lean` fails if a
required theorem is missing or any theorem depends on an axiom other than `propext`,
`Classical.choice`, `Quot.sound`), and by `main`:

    lake env lean --run proofs/wasm_audit.lean

which prints every theorem with its axioms and exits nonzero on the same conditions (no
`sorryAx`, no `Lean.ofReduceBool`).
-/
open Lean

def modules : List Name := [
  `Clever.Backend.WasmProofs.Base, `Clever.Backend.WasmProofs.Arith,
  `Clever.Backend.WasmProofs.Isel, `Clever.Backend.WasmProofs.Stackify,
  `Clever.Backend.WasmProofs.Coalesce, `Clever.Backend.WasmProofs.Peephole,
  `Clever.Backend.WasmSound]

def required : List Name := [
  `Clever.Backend.Wasm.execL_ref, `Clever.Backend.Wasm.modCall_ref,
  `Clever.Backend.Wasm.stackify_fref, `Clever.Backend.Wasm.coalesce_fref,
  `Clever.Backend.Wasm.peephole_fref, `Clever.Backend.Wasm.const0_eq_sref,
  `Clever.Backend.Wasm.exitBlock_trimBr,
  `Clever.Backend.Wasm.Arith.mulhi_halves, `Clever.Backend.Wasm.Arith.ibin_eq,
  `Clever.Backend.Wasm.Arith.irel_eq,
  `Clever.Backend.WasmDirect.Proof.addrBase_run, `Clever.Backend.WasmDirect.Proof.load_sim,
  `Clever.Backend.WasmDirect.Proof.store_sim, `Clever.Backend.WasmDirect.Proof.addr_sim,
  `Clever.Backend.WasmDirect.Proof.mulhi64_run, `Clever.Backend.WasmDirect.Proof.mulhi_sim,
  `Clever.Backend.WasmDirect.Proof.bin_sim, `Clever.Backend.WasmDirect.Proof.sel_inst,
  `Clever.Backend.WasmDirect.Proof.sel_list, `Clever.Backend.WasmDirect.Proof.fragLB_sound,
  `Clever.Backend.WasmDirect.Proof.optimizeFn_fref,
  `Clever.Backend.WasmDirect.Proof.selNaive_sound,
  `Clever.Backend.WasmDirect.Proof.emitWasm_sound]

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def axiomsOf (env : Environment) (c : Name) : IO (List Name) := do
  let (axs, _) ← (collectAxioms c : CoreM (Array Name)).toIO
    { fileName := "<audit>", fileMap := default } { env }
  return axs.toList

/-- Every theorem declared in `modules`, by name. -/
def theoremsOf (env : Environment) : List Name := Id.run do
  let idxs := modules.filterMap env.getModuleIdx?
  let mut out : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    if let .thmInfo _ := ci then
      if let some i := env.getModuleIdxFor? n then
        if idxs.contains i && !n.isInternal then out := out.push n
  return (out.qsort (·.toString < ·.toString)).toList

def audit (env : Environment) : IO (List String × Bool) := do
  let mut lines : List String := []
  let mut ok := true
  for c in required do
    unless (env.find? c).isSome do
      lines := lines ++ [s!"  MISSING theorem {c}"]; ok := false
  let thms := theoremsOf env
  for c in thms do
    let axs ← axiomsOf env c
    let extra := axs.filter (!allowed.contains ·)
    if extra.isEmpty then lines := lines ++ [s!"  {c}: {axs}"]
    else
      lines := lines ++ [s!"  {c}: EXTRA AXIOMS {extra}"]
      ok := false
  return (lines ++ [s!"{thms.length} theorems, {required.length} required"], ok)

open Elab Command in
run_cmd do
  let (lines, ok) ← audit (← getEnv)
  logInfo (String.intercalate "\n" lines)
  unless ok do throwError "wasm_audit: a theorem is missing or uses a non-standard axiom"

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Clever.Backend.WasmSound }] {} (trustLevel := 0)
  let (lines, ok) ← audit env
  for l in lines do IO.println l
  return if ok then 0 else 1
