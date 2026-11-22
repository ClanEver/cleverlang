import Clever.Flow.LegalizeSoundCore

/-!
# Clever.Flow.LegalizeSoundMulhi — `mulhiU` at the split width

`pairBin .mulhiU` is `pairMulHi` on the `w32` target (the high pair of the 4-limb product:
the four limb products, high halves by `mulhiLimb`, summed column by column with explicit
carries) and is rejected on every other target (`mulhiU` at the split width is ill-formed
there: Lower never emits it, `checkMulhi` refuses it). `pbok_mulhiU` proves `PairBinOK` for
it, for every configuration.
-/

namespace Clever.Flow.LegalizeSound

open Clever.Flow Clever.Flow.Legalize Clever.Flow.CallSem
open Clever.Flow.FlowSem (State Out opnd Res)
open Clever.Flow.Interp (binNat)

/-! ## The arithmetic -/

theorem carry {B a b : Nat} (ha : a < B) (hb : b < B) :
    (decide ((a + b) % B < a)).toNat = (a + b) / B := by
  by_cases h : a + b < B
  · rw [Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]; simp
  · have h1 : (a + b) % B = a + b - B := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2 : (a + b) / B = 1 := by
      rw [Nat.div_eq_sub_div (by omega) (by omega), Nat.div_eq_of_lt (by omega)]
    rw [h1, h2]; simp; omega

theorem mul_le_sq {B x y : Nat} (hx : x < B) (hy : y < B) : x * y ≤ (B - 1) * (B - 1) :=
  Nat.mul_le_mul (by omega) (by omega)

/-- The two limb widths. -/
abbrev LimbB (B : Nat) : Prop := B = 4294967296 ∨ B = 18446744073709551616

/-- A limb product is its high limb (`mulhiU`) times `B` plus its low limb. -/
theorem split_prod {B q : Nat} (hB : LimbB B) (hq : q ≤ (B - 1) * (B - 1)) :
    q = q / B % B * B + q % B := by
  rcases hB with rfl | rfl <;> omega

/-- Limb 1 of `pairMulHi`: two additions with their carries; the carry out is at most 2. -/
theorem col1 {B x y z t k tb kb c : Nat} (hB : LimbB B) (hx : x < B) (hy : y < B) (hz : z < B)
    (et : t = (x + y) % B) (ek : k = (x + y) / B) (etb : tb = (t + z) % B)
    (ekb : kb = (t + z) / B) (ec : c = (k + kb) % B) :
    x + y + z = c * B + tb ∧ c ≤ 2 ∧ tb < B := by
  rcases hB with rfl | rfl <;> omega

/-- Limb 2 of `pairMulHi`: three additions (the last one of the carry in) with their carries. -/
theorem col2 {B u v w c t k tb kb tc kc : Nat} (hB : LimbB B) (hu : u < B) (hv : v < B)
    (hw : w < B)
    (et : t = (u + v) % B) (ek : k = (u + v) / B) (etb : tb = (t + w) % B)
    (ekb : kb = (t + w) / B) (etc : tc = (tb + c) % B) (ekc : kc = (tb + c) / B) :
    u + v + w + c = (k + kb + kc) * B + tc ∧ tc < B := by
  rcases hB with rfl | rfl <;> omega

/-- Limb 3 of `pairMulHi`: the carries added one at a time, with no overflow. -/
theorem col3 {B h k1 k2 k3 s0 s1 hi : Nat} (hB : LimbB B) (hs : h + (k1 + k2 + k3) < B)
    (e0 : s0 = (h + k1) % B) (e1 : s1 = (s0 + k2) % B) (e2 : hi = (s1 + k3) % B) :
    hi = h + (k1 + k2 + k3) := by
  rcases hB with rfl | rfl <;> omega

/-- The product of two pairs, column by column: its high pair is `(tc, h11 + C2)`. -/
theorem prod_cols {B A0 A1 B0 B1 l00 h00 l01 h01 l10 h10 l11 h11 c1 tb C2 tc : Nat}
    (hB : LimbB B) (h0 : A0 < B) (h1 : A1 < B) (h2 : B0 < B) (h3 : B1 < B)
    (q00 : A0 * B0 = h00 * B + l00) (q01 : A0 * B1 = h01 * B + l01)
    (q10 : A1 * B0 = h10 * B + l10) (q11 : A1 * B1 = h11 * B + l11)
    (hl00 : l00 < B) (htb : tb < B) (htc : tc < B)
    (k1 : h00 + l01 + l10 = c1 * B + tb) (k2 : l11 + h01 + h10 + c1 = C2 * B + tc) :
    tc = (A1 * B + A0) * (B1 * B + B0) / (B * B) % (B * B) % B ∧
      h11 + C2 = (A1 * B + A0) * (B1 * B + B0) / (B * B) % (B * B) / B ∧ h11 + C2 < B := by
  have hP : (A1 * B + A0) * (B1 * B + B0) ≤ (B * B - 1) * (B * B - 1) :=
    Nat.mul_le_mul (by rcases hB with rfl | rfl <;> omega) (by rcases hB with rfl | rfl <;> omega)
  have E : (A1 * B + A0) * (B1 * B + B0) = ((h11 + C2) * B + tc) * (B * B) + (tb * B + l00) := by
    rcases hB with rfl | rfl
    · rw [Clever.Flow.Legalize.Proofs.expand32']; omega
    · rw [Clever.Flow.Legalize.Proofs.expand64]; omega
  generalize (A1 * B + A0) * (B1 * B + B0) = P at *
  subst E
  rcases hB with rfl | rfl <;> omega

/-- `pairMulHi`, value by value (as the interpreter computes each emitted instruction), is
the high pair of the product of two pairs. -/
theorem mulhi_arith {L : W} (hL : L = .w32 ∨ L = .w64)
    {A0 A1 B0 B1 p00h p01l p01h p10l p10h p11l p11h t1 k1 t1b k1b c1 t2 k2 t2b k2b t2c k2c
      s0 s1 hi : Nat}
    (h0 : A0 < L.modulus) (h1 : A1 < L.modulus) (h2 : B0 < L.modulus) (h3 : B1 < L.modulus)
    (e1 : p00h = binNat .mulhiU L A0 B0) (e2 : p01l = binNat .mul L A0 B1)
    (e3 : p01h = binNat .mulhiU L A0 B1) (e4 : p10l = binNat .mul L A1 B0)
    (e5 : p10h = binNat .mulhiU L A1 B0) (e6 : p11l = binNat .mul L A1 B1)
    (e7 : p11h = binNat .mulhiU L A1 B1)
    (e8 : t1 = binNat .add L p00h p01l) (e9 : k1 = binNat .ult L t1 p00h)
    (e10 : t1b = binNat .add L t1 p10l) (e11 : k1b = binNat .ult L t1b t1)
    (e12 : c1 = binNat .add L k1 k1b)
    (e13 : t2 = binNat .add L p11l p01h) (e14 : k2 = binNat .ult L t2 p11l)
    (e15 : t2b = binNat .add L t2 p10h) (e16 : k2b = binNat .ult L t2b t2)
    (e17 : t2c = binNat .add L t2b c1) (e18 : k2c = binNat .ult L t2c t2b)
    (e19 : s0 = binNat .add L p11h k2) (e20 : s1 = binNat .add L s0 k2b)
    (e21 : hi = binNat .add L s1 k2c) :
    t2c = (A1 * L.modulus + A0) * (B1 * L.modulus + B0) / (L.modulus * L.modulus) %
        (L.modulus * L.modulus) % L.modulus ∧
      hi = (A1 * L.modulus + A0) * (B1 * L.modulus + B0) / (L.modulus * L.modulus) %
        (L.modulus * L.modulus) / L.modulus := by
  generalize hB : L.modulus = B at *
  have hB' : LimbB B := by
    rcases hL with rfl | rfl
    · exact Or.inl hB.symm
    · exact Or.inr hB.symm
  simp only [binNat, hB] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21
  have hBp : 0 < B := by rcases hB' with rfl | rfl <;> decide
  have lt : ∀ x, x % B < B := fun x => Nat.mod_lt x hBp
  -- the carries (`ult` of a sum and an addend) are the quotients of the sums
  rw [e8] at e9; rw [carry (by rw [e1]; exact lt _) (by rw [e2]; exact lt _)] at e9
  rw [e10] at e11; rw [carry (by rw [e8]; exact lt _) (by rw [e4]; exact lt _)] at e11
  rw [e13] at e14; rw [carry (by rw [e6]; exact lt _) (by rw [e3]; exact lt _)] at e14
  rw [e15] at e16; rw [carry (by rw [e13]; exact lt _) (by rw [e5]; exact lt _)] at e16
  rw [e17] at e18; rw [carry (by rw [e15]; exact lt _) (by rw [e12]; exact lt _)] at e18
  -- the four limb products, high limb and low limb
  have q00 := split_prod hB' (mul_le_sq h0 h2)
  have q01 := split_prod hB' (mul_le_sq h0 h3)
  have q10 := split_prod hB' (mul_le_sq h1 h2)
  have q11 := split_prod hB' (mul_le_sq h1 h3)
  rw [← e1] at q00; rw [← e2, ← e3] at q01; rw [← e4, ← e5] at q10; rw [← e6, ← e7] at q11
  -- column by column
  obtain ⟨j1, -, htb⟩ := col1 hB' (by rw [e1]; exact lt _) (by rw [e2]; exact lt _)
    (by rw [e4]; exact lt _) e8 e9 e10 e11 e12
  obtain ⟨j2, htc⟩ := col2 hB' (by rw [e6]; exact lt _) (by rw [e3]; exact lt _)
    (by rw [e5]; exact lt _) e13 e14 e15 e16 e17 e18
  obtain ⟨g1, g2, g3⟩ := prod_cols hB' h0 h1 h2 h3 q00 q01 q10 q11 (lt _) htb htc
    j1 j2
  rw [col3 hB' g3 e19 e20 e21]
  exact ⟨g1, g2⟩

/-! ## The emitted code -/

/-- Find a fact: the newest first, then the hypotheses and immediates. -/
local macro "gets" : tactic => `(tactic| (repeat (first
  | exact Gets.head
  | assumption
  | exact Gets.imm'
  | (apply Gets.right; assumption)
  | apply Gets.tail)))

/-- A fact listed in the current facts. -/
local macro "mem" : tactic => `(tactic| (
  repeat (first
    | exact List.mem_cons_self ..
    | assumption
    | apply List.mem_cons_of_mem)
  done))

section Mulhi
variable {c : Cfg} {nb : Nat} {o : LimbOps Id (BitVec nb) (BitVec 32)} {b n : Nat}
  {old new : Ins}

/-- `mulhiLimb` on limbs given as numbers. -/
theorem sim_mulhiN (hA : Agrees c nb o) {a a' : Operand} {u v : Nat} (hu : u < c.limb.modulus)
    (hv : v < c.limb.modulus) (h1 : Gets (new ++ old) a u) (h2 : Gets (new ++ old) a' v) :
    Sim c b n old new (mulhiLimb a a') (fun d => (d, binNat .mulhiU c.limb u v) :: new) := by
  have hm : c.limb.modulus = 2 ^ nb := by rw [w_mod, hA.width]
  have ex : (BitVec.ofNat nb u).toNat = u := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (hm ▸ hu)
  have ey : (BitVec.ofNat nb v).toNat = v := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (hm ▸ hv)
  have := lsim_mulhiLimb (b0 := b) (n0 := n) hA (x := BitVec.ofNat nb u) (y := BitVec.ofNat nb v)
    (by rw [ex]; exact h1) (by rw [ey]; exact h2)
  rwa [ex, ey] at this

/-- A `boolW` value widened to a limb keeps its value. -/
theorem sim_boolToLimb {k : Operand} {v : Nat} (h : (k, v) ∈ new) :
    Sim c b n old new (boolToLimb k) (fun d => (d, v) :: new) :=
  Sim.read_bind (sim_zextL (Or.inl (List.mem_append_left _ h)) (fun _ => Or.inl h))

theorem pairBin_mulhiU_w32 (ht : (c.target == .w32) = true) (a b : Pair) (s : LSt) :
    pairBin .mulhiU a b c s = pairMulHi a b c s := by
  unfold pairBin; rw [run_bind, read_run]; simp only [ht, ↓reduceIte]

theorem agrees_of (hc : CfgOK c) : ∃ nb, ∃ o : LimbOps Id (BitVec nb) (BitVec 32), Agrees c nb o := by
  rcases hc.shape with ⟨h, -⟩ | ⟨h, -⟩
  · exact ⟨64, _, agrees64 c h hc.boolW⟩
  · exact ⟨32, _, agrees32 c h hc.boolW⟩

/-- `mulhiU` at the split width: `pairMulHi` on `w32`, rejected elsewhere. -/
theorem pbok_mulhiU (hc : CfgOK c) {call : Oracle} : PairBinOK c call .mulhiU := by
  by_cases ht : (c.target == .w32) = true
  · obtain ⟨nb, o, hA⟩ := agrees_of hc
    refine pbok_of_simN hc (fun a b => pairMulHi a b) (pairBin_mulhiU_w32 ht) ?_
    intro old a b X Y hX hY _ ha1 ha2 hb1 hb2 n0
    obtain ⟨a0, a1⟩ := a
    obtain ⟨b0, b1⟩ := b
    have hpos := hc.limb_pos
    have hL : c.limb = .w32 ∨ c.limb = .w64 := by
      rcases hc.shape with ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inr h
      · exact Or.inl h
    have lt0 : X % c.limb.modulus < c.limb.modulus := Nat.mod_lt _ hpos
    have lt1 : X / c.limb.modulus < c.limb.modulus :=
      Nat.div_lt_of_lt_mul (by rw [← hc.wide_mod]; exact hX)
    have lt2 : Y % c.limb.modulus < c.limb.modulus := Nat.mod_lt _ hpos
    have lt3 : Y / c.limb.modulus < c.limb.modulus :=
      Nat.div_lt_of_lt_mul (by rw [← hc.wide_mod]; exact hY)
    have key := mulhi_arith hL lt0 lt1 lt2 lt3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl
    have hXY : binNat .mulhiU c.wide X Y =
        (X / c.limb.modulus * c.limb.modulus + X % c.limb.modulus) *
          (Y / c.limb.modulus * c.limb.modulus + Y % c.limb.modulus) /
          (c.limb.modulus * c.limb.modulus) % (c.limb.modulus * c.limb.modulus) := by
      rw [Nat.div_add_mod', Nat.div_add_mod']
      simp only [binNat, hc.wide_mod]
    rw [hXY, ← key.1, ← key.2]
    have lp : ∀ x y, binNat .mul c.limb x y < c.limb.modulus := fun x y => Nat.mod_lt _ hpos
    have lh : ∀ x y, binNat .mulhiU c.limb x y < c.limb.modulus := fun x y => Nat.mod_lt _ hpos
    unfold Legalize.pairMulHi
    refine Sim.read_bind ?_
    refine Sim.bind (sim_mulhiN hA lt0 lt2 (by gets) (by gets)) fun p00h => ?_
    refine Sim.bind (sim_bn (by gets) (by gets)) fun p01l => ?_
    refine Sim.bind (sim_mulhiN hA lt0 lt3 (by gets) (by gets)) fun p01h => ?_
    refine Sim.bind (sim_bn (by gets) (by gets)) fun p10l => ?_
    refine Sim.bind (sim_mulhiN hA lt1 lt2 (by gets) (by gets)) fun p10h => ?_
    refine Sim.bind (sim_bn (by gets) (by gets)) fun p11l => ?_
    refine Sim.bind (sim_mulhiN hA lt1 lt3 (by gets) (by gets)) fun p11h => ?_
    refine Sim.bind (sim_bn (by gets) (by gets)) fun t1 => ?_
    refine Sim.bind (sim_bn (by gets) (by gets)) fun k1 => ?_
    refine Sim.bind (sim_bn (by gets) (by gets)) fun t1b => ?_
    refine Sim.bind (sim_bn (by gets) (by gets)) fun k1b => ?_
    refine Sim.bind (sim_boolToLimb (by mem)) fun c1a => ?_
    refine Sim.bind (sim_boolToLimb (by mem)) fun c1b => ?_
    refine Sim.bind (sim_bn (by gets) (by gets)) fun c1 => ?_
    refine Sim.bind (sim_bn (by gets) (by gets)) fun t2 => ?_
    refine Sim.bind (sim_bn (by gets) (by gets)) fun k2 => ?_
    refine Sim.bind (sim_bn (by gets) (by gets)) fun t2b => ?_
    refine Sim.bind (sim_bn (by gets) (by gets)) fun k2b => ?_
    refine Sim.bind (sim_bn (by gets) (by gets)) fun t2c => ?_
    refine Sim.bind (sim_bn (by gets) (by gets)) fun k2c => ?_
    refine Sim.bind (sim_boolToLimb (by mem)) fun c2a => ?_
    refine Sim.bind (sim_boolToLimb (by mem)) fun c2b => ?_
    refine Sim.bind (sim_boolToLimb (by mem)) fun c2c => ?_
    refine Sim.bind (sim_bn (by gets) (by gets)) fun s0 => ?_
    refine Sim.bind (sim_bn (by gets) (by gets)) fun s1 => ?_
    refine Sim.bind (sim_bn (by gets) (by gets)) fun hi => ?_
    refine Sim.pure fun p hp => Or.inl ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> mem
  · intro s a b r s' X Y old _ _ _ _ _ _ _ _ hrun
    unfold pairBin at hrun
    rw [run_bind, read_run] at hrun
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at hrun
    exact (lfail_ok hrun).elim

end Mulhi

end Clever.Flow.LegalizeSound
