import Clever.Flow.LegalizeSoundCore

/-!
# Clever.Flow.LegalizeSoundDiv — `udiv` / `urem` at the split width

`pairDivMod` emits one direct call of the module's division helper `divName c`
(`__clever_udivmod128` on wasm, `__clever_udivmod64` on the second `w32` pass) on the four
limbs, into four fresh limbs, and marks the module as needing the helper. The rewrite is
correct whenever the callee answers that call as the interpreter's `udiv` / `urem` at the
split width (`DivOK`: in particular `q = 2^(2L) - 1, r = X` for a zero divisor). `DivOK` is a
hypothesis about the oracle the rewritten code runs with: the helper is the restoring
shift-subtract loop of `Legalize.divHelper`, and its correctness is not proved here.
-/

namespace Clever.Flow.LegalizeSound

open Clever.Flow Clever.Flow.Legalize Clever.Flow.CallSem
open Clever.Flow.FlowSem (State Out opnd Res)
open Clever.Flow.Interp (binNat)

/-- The division helper's contract: called on the limbs of `X` and `Y` (low limb first), it
returns the limbs of `X / Y` and `X % Y` as the interpreter computes them at the split width. -/
def DivOK (c : Cfg) (call : Oracle) : Prop :=
  ∀ X Y, X < c.wide.modulus → Y < c.wide.modulus →
    call (divName c) [X % c.limb.modulus, X / c.limb.modulus, Y % c.limb.modulus,
        Y / c.limb.modulus] =
      some (.ret [binNat .udiv c.wide X Y % c.limb.modulus, binNat .udiv c.wide X Y / c.limb.modulus,
        binNat .urem c.wide X Y % c.limb.modulus, binNat .urem c.wide X Y / c.limb.modulus])

section Div
variable {c : Cfg}

/-- The code `pairDivMod` emits: the helper call into four fresh limbs. -/
def divCall (c : Cfg) (d : Nat) (a b : Pair) : Inst :=
  .call .direct [d, d + 1, d + 2, d + 3] (divName c) [a.1, a.2, b.1, b.2]

theorem pairDivMod_run (a b : Pair) (s : LSt) :
    ∃ s', pairDivMod a b c s = .ok (((.local s.next, .local (s.next + 1)),
        (.local (s.next + 2), .local (s.next + 3))), s') ∧
      Ext s s' [divCall c s.next a b] ∧ s'.next = s.next + 4 := by
  refine ⟨_, rfl, ⟨rfl, ?_, ?_, ?_, fun _ => rfl⟩, ?_⟩
  · show s.next ≤ s.next + 1 + 1 + 1 + 1; omega
  · simp [divCall]
  · simp only [Array.toList_push, List.append_assoc, List.singleton_append]; exact ⟨_, rfl⟩
  · show s.next + 1 + 1 + 1 + 1 = s.next + 4; omega

theorem pairBin_udiv (a b : Pair) (s : LSt) :
    pairBin .udiv a b c s = (do pure (← pairDivMod a b).1 : LM Pair) c s := by
  unfold pairBin; rw [run_bind, read_run]

theorem pairBin_urem (a b : Pair) (s : LSt) :
    pairBin .urem a b c s = (do pure (← pairDivMod a b).2 : LM Pair) c s := by
  unfold pairBin; rw [run_bind, read_run]

/-- `pairDivMod`, then one of its two results: the limbs of `binNat op` (`op` = `udiv` for
the first, `urem` for the second). -/
theorem pbok_divmod {call : Oracle} (hdiv : DivOK c call) (op : BinOp) (sel : Pair × Pair → Pair)
    (hsel : ∀ (d : Nat), sel ((.local d, .local (d + 1)), (.local (d + 2), .local (d + 3))) =
      if op = .udiv then (.local d, .local (d + 1)) else (.local (d + 2), .local (d + 3)))
    (hop : op = .udiv ∨ op = .urem)
    (hk : ∀ a b s, pairBin op a b c s = (do pure (sel (← pairDivMod a b)) : LM Pair) c s) :
    PairBinOK c call op := by
  intro s a b r s' X Y old hX hY _ ha1 ha2 hb1 hb2 hbel hrun
  rw [hk, run_bind] at hrun
  obtain ⟨s2, h2, hext, hnext⟩ := pairDivMod_run (c := c) a b s
  rw [h2] at hrun
  obtain ⟨rfl, rfl⟩ := pure_ok.1 hrun
  rw [hsel]
  generalize hd : s.next = d at *
  have hd0 : ∀ j, d ≤ j → OpAbove d (.local j) := fun j hj => hj
  refine ⟨_, hext, ?_, ?_, fun σ hso => ?_⟩
  · split
    · exact hd0 d (Nat.le_refl _)
    · exact hd0 (d + 2) (by omega)
  · split
    · exact hd0 (d + 1) (by omega)
    · exact hd0 (d + 3) (by omega)
  · have hcall := hdiv X Y hX hY
    have hargs : [a.1, a.2, b.1, b.2].mapM (opnd σ) = some [X % c.limb.modulus,
        X / c.limb.modulus, Y % c.limb.modulus, Y / c.limb.modulus] := by
      simp [ha1.opnd hso, ha2.opnd hso, hb1.opnd hso, hb2.opnd hso]
    refine ⟨_, ⟨2, by simp only [divCall, exec, hargs, hcall]; rfl, by simp⟩, ?_, ?_⟩
    · intro y hy
      simp only [setMany]
      rw [get_set_ne _ _ (by omega), get_set_ne _ _ (by omega), get_set_ne _ _ (by omega),
        get_set_ne _ _ (by omega)]
    · rcases hop with rfl | rfl
      · simp only [↓reduceIte, setMany]
        refine ⟨?_, ?_⟩ <;> simp [opnd, get_set]
      · simp only [reduceCtorEq, ↓reduceIte, setMany]
        refine ⟨?_, ?_⟩ <;> simp [opnd, get_set]

theorem pbok_udiv {call : Oracle} (hdiv : DivOK c call) : PairBinOK c call .udiv :=
  pbok_divmod hdiv .udiv (·.1) (fun _ => rfl) (Or.inl rfl) pairBin_udiv

theorem pbok_urem {call : Oracle} (hdiv : DivOK c call) : PairBinOK c call .urem :=
  pbok_divmod hdiv .urem (·.2) (fun _ => rfl) (Or.inr rfl) pairBin_urem

end Div

end Clever.Flow.LegalizeSound
