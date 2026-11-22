import Clever.Flow.LegalizeSoundFunc

/-!
# Clever.Flow.LegalizeSound — the limb legalization is sound against `CallSem`

`Clever/Flow/Legalize.lean` rewrites Flow for the wasm and w32 targets: the narrow widths
`bv 1/8/16` live widened in `bv 32` locals, and the split width (`bv 128` on wasm, `bv 64` on
the second pass of w32) becomes a pair of limbs, computed with the `LegalizeLimb` algorithms
(proved on `BitVec` in `LegalizeProofs.lean`), the pair rotates, the 4-limb `mulhiU` and a
call of the division helper for `udiv`/`urem`. This module collects what is proved about that
rewrite against `CallSem.exec` (`FlowSem` with direct calls):

* `legInsts_sim` (`LegalizeSoundFunc.lean`): for either configuration of the rewrite
  (`CfgOK`), the code `legInsts` emits for any typed instruction list simulates it — scalar
  instructions, `assume`, `ite`/`block`/`loop`/`br`/`brIf`, `ret` (flattened results), `trap`
  and direct calls — whenever the representation map is like the one `legFunc` builds
  (`RepsOK`), the rewritten code's callees answer as the original ones do (`CallRel`), and the
  division helper computes `udiv`/`urem` at the split width (`DivOK`);
* `cfgOK_wasm`, `cfgOK_w32`: every configuration built from `wasmCfg` / `w32Cfg` satisfies
  `CfgOK`, so `legInsts_sim` covers the configurations `legalize .wasm`, `legalizeWasmC` and
  both passes of `legalize .w32` run with (`legInsts_wasm_sim`, `legInsts_wasmC_sim`,
  `legInsts_w32wasm_sim`, `legInsts_w32_sim`).

The proof: `LegalizeSoundCore` (the rewriting monad, straight-line simulations `Sim`, the
representation relation `Rel`, `sim_all` over instruction lists, a `StepOK` lemma per simple
instruction), `LegalizeSoundRot` (rotates), `LegalizeSoundMulhi` (`mulhiU` at the split
width), `LegalizeSoundDiv` (`udiv`/`urem` as a helper call), `LegalizeSoundFunc` (the
assembly). The axiom audit is `proofs/legalize_audit.lean`.

## Not proved here

* **The division helper.** `DivOK` is a hypothesis about the oracle the rewritten code runs
  with; that `Legalize.divHelper` (a restoring shift-subtract loop of `2L` iterations) meets it
  is not proved.
* **Functions and modules.** The theorems take the representation map as a hypothesis
  (`RepsOK`). That the map `legFunc`'s setup loop builds satisfies it, that parameters and
  results are flattened as `flatVals` says, and the module step (`legalizeWith`: one `legFunc`
  per function, the helper appended, the imports flattened, hence `CallRel` between the two
  modules) are not proved; `LegalizeSoundFunc.lean` starts on the setup loop (`SetupInv`).
* **The passes before the rewrite**: `expandPrims`, `desugarSigned` (its identities are
  checked by `bv_decide` in `Clever/Tests/SignedProofs.lean`, outside this audit) and
  `Scalarize`. `validate`, run afterwards, is a check and is not needed for soundness.
* **The fragment.** Memory, primitives, vectors, extern calls and `par` are not in
  `CallSem` (`execP` is `err` on them), so a run that uses them is not described. A run that
  breaks a precondition of the rewrite (`preB`: a shift at the split width by at least the
  width, a narrow `udiv` by zero) is not described either; Lower's checks rule both out.
-/

namespace Clever.Flow.LegalizeSound

open Clever.Flow Clever.Flow.Legalize Clever.Flow.CallSem

/-! ## The configurations `Legalize` runs -/

/-- Every configuration built from `wasmCfg` (limb `bv 64`, `bv 128` split, `bv 1/8/16`
widened), whatever its switches. -/
theorem cfgOK_wasm (shortMulhi keepMulhi keepVec keepFloat : Bool) (fname : String) :
    CfgOK { wasmCfg with shortMulhi, keepMulhi, keepVec, keepFloat, fname } :=
  ⟨rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Every configuration built from `w32Cfg` (limb `bv 32`, `bv 64` split), whatever its
switches. -/
theorem cfgOK_w32 (shortMulhi keepMulhi keepVec keepFloat : Bool) (fname : String) :
    CfgOK { w32Cfg with shortMulhi, keepMulhi, keepVec, keepFloat, fname } :=
  ⟨rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩

section Instances
variable {tm : Std.HashMap LocalId VTy} {reps : Std.HashMap LocalId Rep} {N K : Nat}
  {sig : Sig} {results : List VTy} {call call' : Oracle} (sm : Bool) (fname : String)

/-- `legalize .wasm` (`legalizeWith { wasmCfg with shortMulhi }`, per function). -/
theorem legInsts_wasm_sim
    (hRO : RepsOK { { wasmCfg with shortMulhi := sm } with fname } tm reps N K)
    (hcall : CallRel { { wasmCfg with shortMulhi := sm } with fname } sig call call')
    (hdiv : DivOK { { wasmCfg with shortMulhi := sm } with fname } call') :
    ∀ n, SimAt { { wasmCfg with shortMulhi := sm } with fname } tm reps K sig results call
      call' n :=
  legInsts_sim (cfgOK_wasm sm false false false fname) hRO hcall hdiv

/-- `legalizeWasmC` (`mulhiU 64` and vectors kept). -/
theorem legInsts_wasmC_sim
    (hRO : RepsOK { { wasmCfg with keepMulhi := true, keepVec := true } with fname } tm reps N K)
    (hcall : CallRel { { wasmCfg with keepMulhi := true, keepVec := true } with fname } sig
      call call')
    (hdiv : DivOK { { wasmCfg with keepMulhi := true, keepVec := true } with fname } call') :
    ∀ n, SimAt { { wasmCfg with keepMulhi := true, keepVec := true } with fname } tm reps K sig
      results call call' n :=
  legInsts_sim (cfgOK_wasm true true true false fname) hRO hcall hdiv

/-- The first pass of `legalize .w32` (the wasm rewrite, `mulhiU 64` and floats kept). -/
theorem legInsts_w32wasm_sim
    (hRO : RepsOK { { wasmCfg with shortMulhi := sm, keepMulhi := true, keepFloat := true } with
      fname } tm reps N K)
    (hcall : CallRel { { wasmCfg with shortMulhi := sm, keepMulhi := true, keepFloat := true }
      with fname } sig call call')
    (hdiv : DivOK { { wasmCfg with shortMulhi := sm, keepMulhi := true, keepFloat := true } with
      fname } call') :
    ∀ n, SimAt { { wasmCfg with shortMulhi := sm, keepMulhi := true, keepFloat := true } with
      fname } tm reps K sig results call call' n :=
  legInsts_sim (cfgOK_wasm sm true false true fname) hRO hcall hdiv

/-- The second pass of `legalize .w32` (every `bv 64` split into `bv 32` limbs). -/
theorem legInsts_w32_sim
    (hRO : RepsOK { { w32Cfg with shortMulhi := sm, keepMulhi := true, keepFloat := true } with
      fname } tm reps N K)
    (hcall : CallRel { { w32Cfg with shortMulhi := sm, keepMulhi := true, keepFloat := true }
      with fname } sig call call')
    (hdiv : DivOK { { w32Cfg with shortMulhi := sm, keepMulhi := true, keepFloat := true } with
      fname } call') :
    ∀ n, SimAt { { w32Cfg with shortMulhi := sm, keepMulhi := true, keepFloat := true } with
      fname } tm reps K sig results call call' n :=
  legInsts_sim (cfgOK_w32 sm true false true fname) hRO hcall hdiv

end Instances

end Clever.Flow.LegalizeSound
