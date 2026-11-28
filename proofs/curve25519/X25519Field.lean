import X25519Tac

/-!
# Layer A: the field arithmetic of `lib/crypto/x25519.clvr` modulo p = 2^255 - 19

Every theorem is about the functions of the model `clever lean lib/crypto/x25519.clvr` emits
(namespace `X25519`), i.e. about the production code. A field element is four 64-bit limbs with
value `val4 a = a[0] + 2^64 a[1] + 2^128 a[2] + 2^192 a[3]`.
-/

namespace X25519
namespace C25519
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The field prime. -/
def P : Nat := 2^255 - 19

theorem P_val : P = 57896044618658097711785492504343953926634992332820282019728792003956564819949 := rfl

/-- The loose bound every reduced result meets (below 2^256 - 38, which `feSub` needs). -/
def Loose (a : Vector UInt64 4) : Prop := val4 a < 2^255 + 2^23

/-! ## Pure arithmetic: folding at bit 255 -/

/-- 2^255 = 19 and 2^256 = 38 (mod p): the value `feFold` computes is congruent to its input. -/
theorem fold_cong (r0 r1 r2 r3 c : Nat) :
    (r0 + 2^64 * r1 + 2^128 * r2 + 2^192 * (r3 % 2^63) + 19 * (2 * c + r3 / 2^63)) % P =
      (r0 + 2^64 * r1 + 2^128 * r2 + 2^192 * r3 + 2^256 * c) % P := by
  unfold P; omega

theorem feFold_val (r0 r1 r2 r3 c : UInt64) (hc : c.toNat < 2^58) :
    val4 (feFold r0 r1 r2 r3 c) = r0.toNat + 2^64 * r1.toNat + 2^128 * r2.toNat +
      2^192 * (r3.toNat % 2^63) + 19 * (2 * c.toNat + r3.toNat / 2^63) := by
  unfold_fe feFold
  gen_carries
  to_nat
  have := r0.toNat_lt; have := r1.toNat_lt; have := r2.toNat_lt; have := r3.toNat_lt
  carry_bounds
  omega

/-- `feFold r c` is congruent to `r + 2^256 c` and loose (for the carries `c < 2^17` that occur). -/
theorem feFold_spec (r0 r1 r2 r3 c : UInt64) (hc : c.toNat < 2^17) :
    val4 (feFold r0 r1 r2 r3 c) % P =
      (r0.toNat + 2^64 * r1.toNat + 2^128 * r2.toNat + 2^192 * r3.toNat + 2^256 * c.toNat) % P ∧
    Loose (feFold r0 r1 r2 r3 c) := by
  rw [Loose, feFold_val _ _ _ _ _ (by omega), fold_cong]
  refine ⟨rfl, ?_⟩
  have := r0.toNat_lt; have := r1.toNat_lt; have := r2.toNat_lt; have := r3.toNat_lt
  omega

/-- How the other operations use `feFold`: the carry `c` and the exact value `V` of `r + 2^256 c`. -/
theorem fold_goal {r0 r1 r2 r3 c : UInt64} {V : Nat} (hc : c.toNat < 2^17)
    (hV : r0.toNat + 2^64 * r1.toNat + 2^128 * r2.toNat + 2^192 * r3.toNat + 2^256 * c.toNat = V) :
    val4 (feFold r0 r1 r2 r3 c) % P = V % P ∧ Loose (feFold r0 r1 r2 r3 c) := by
  rw [← hV]; exact feFold_spec r0 r1 r2 r3 c hc

/-! ## Addition, subtraction, multiplication by 121666 -/

/-- **feAdd**: `feAdd a b ≡ a + b (mod p)`, loose, for all inputs. -/
theorem feAdd_spec (a b : Vector UInt64 4) :
    val4 (feAdd a b) % P = (val4 a + val4 b) % P ∧ Loose (feAdd a b) := by
  simp only [feAdd]
  apply fold_goal
  all_goals (unfold_fe0; gen_carries; to_nat; carry_bounds)
  · omega
  · omega

/-- **feSub**: for `b < 2^256 - 38` (every loose value), `feSub a b + b ≡ a (mod p)`. -/
theorem feSub_spec (a b : Vector UInt64 4) (hb : val4 b < 2^256 - 38) :
    (val4 (feSub a b) + val4 b) % P = val4 a % P := by
  unfold_fe feSub
  unfold val4 at hb
  gen_carries
  to_nat
  have E1 : (q0.1.toNat + 2^64 * q1.1.toNat + 2^128 * q2.1.toNat + 2^192 * q3.1.toNat) +
      (b[0].toNat + 2 ^ 64 * b[1].toNat + 2 ^ 128 * b[2].toNat + 2 ^ 192 * b[3].toNat) =
      (a[0].toNat + 2 ^ 64 * a[1].toNat + 2 ^ 128 * a[2].toNat + 2 ^ 192 * a[3].toNat) +
      2^256 * q3.2.toNat := by omega
  have E2 : (q4.1.toNat + 2^64 * q5.1.toNat + 2^128 * q6.1.toNat + 2^192 * q7.1.toNat) +
      38 * q3.2.toNat = (q0.1.toNat + 2^64 * q1.1.toNat + 2^128 * q2.1.toNat + 2^192 * q3.1.toNat) +
      2^256 * q7.2.toNat := by omega
  have hs : q0.1.toNat + 2^64 * q1.1.toNat + 2^128 * q2.1.toNat + 2^192 * q3.1.toNat < 2^256 := by
    have := q0.1.toNat_lt; have := q1.1.toNat_lt; have := q2.1.toNat_lt; have := q3.1.toNat_lt; omega
  have hu : q4.1.toNat + 2^64 * q5.1.toNat + 2^128 * q6.1.toNat + 2^192 * q7.1.toNat < 2^256 := by
    have := q4.1.toNat_lt; have := q5.1.toNat_lt; have := q6.1.toNat_lt; have := q7.1.toNat_lt; omega
  have hc3 := Bool.toNat_le q3.2; have hc7 := Bool.toNat_le q7.2
  generalize q0.1.toNat + 2^64 * q1.1.toNat + 2^128 * q2.1.toNat + 2^192 * q3.1.toNat = S at *
  generalize q4.1.toNat + 2^64 * q5.1.toNat + 2^128 * q6.1.toNat + 2^192 * q7.1.toNat = U at *
  generalize b[0].toNat + 2 ^ 64 * b[1].toNat + 2 ^ 128 * b[2].toNat + 2 ^ 192 * b[3].toNat = B at *
  generalize a[0].toNat + 2 ^ 64 * a[1].toNat + 2 ^ 128 * a[2].toNat + 2 ^ 192 * a[3].toNat = A at *
  clear hq0 hq1 hq2 hq3 hq4 hq5 hq6 hq7
  have : U + B = A + P * (2 * q3.2.toNat) := by
    unfold P
    generalize q3.2.toNat = c at *
    generalize q7.2.toNat = d at *
    rcases bool01' hc3 with h | h <;> rcases bool01' hc7 with h' | h' <;> subst h h' <;> omega
  rw [this, Nat.add_mul_mod_self_left]


theorem feMul121666_spec (a : Vector UInt64 4) :
    val4 (feMul121666 a) % P = (121666 * val4 a) % P ∧ Loose (feMul121666 a) := by
  simp only [feMul121666]
  apply fold_goal
  all_goals (unfold_fe0; gen_carries; to_nat)
  all_goals have := hi_lt a[3] 121666 (by decide)
  · have := Bool.toNat_le q2.2
    split_divmods
    omega
  · have := Bool.toNat_le q2.2
    split_divmods
    have : hi4 = 0 := by omega
    subst this
    clear_ineqs
    omega

/-- 2^256 = 38 + 2 p. -/
theorem mod38 (lo hi : Nat) : (lo + 2^256 * hi) % P = (lo + 38 * hi) % P := by
  have : lo + 2^256 * hi = lo + 38 * hi + P * (2 * hi) := by unfold P; omega
  rw [this, Nat.add_mul_mod_self_left]

theorem feReduce_spec (t : Vector UInt64 8) :
    val4 (feReduce t) % P = val8 t % P ∧ Loose (feReduce t) := by
  have h : val4 (feReduce t) % P = ((t[0].toNat + 2^64 * t[1].toNat + 2^128 * t[2].toNat +
      2^192 * t[3].toNat) + 38 * (t[4].toNat + 2^64 * t[5].toNat + 2^128 * t[6].toNat +
      2^192 * t[7].toNat)) % P ∧ Loose (feReduce t) := by
    simp only [feReduce]
    apply fold_goal
    all_goals (unfold_fe0; gen_carries; to_nat)
    all_goals have := hi_lt t[7] 38 (by decide)
    · clear_hq
      carry_bounds
      split_divmods
      omega
    · have := Bool.toNat_le q5.2; have := Bool.toNat_le q6.2
      split_divmods
      have : hi4 = 0 := by omega
      subst this
      have : hi5 = 0 := by omega
      subst this
      clear_ineqs
      omega
  refine ⟨?_, h.2⟩
  rw [h.1, val8]
  have := mod38 (t[0].toNat + 2^64 * t[1].toNat + 2^128 * t[2].toNat + 2^192 * t[3].toNat)
    (t[4].toNat + 2^64 * t[5].toNat + 2^128 * t[6].toNat + 2^192 * t[7].toNat)
  rw [← this]; congr 1; omega

/-! ## Canonical form and constant-time selection -/

/-- **feSelect**: the constant-time limbwise choice is `if c then x else y`. -/
theorem feSelect_spec (c : Bool) (x y : Vector UInt64 4) : feSelect c x y = if c then x else y := by
  cases c <;> simp only [feSelect, ctsel, idxU, Nat.reduceLT, dite_true, Bool.false_eq_true,
    ite_false, ite_true] <;> ext i hi <;> (match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => rfl)

/-- **feCanon**: the result is below p and congruent to the input, i.e. it is the canonical
representative `val4 a % p` (for every input). -/
theorem feCanon_spec (a : Vector UInt64 4) :
    val4 (feCanon a) < P ∧ val4 (feCanon a) = val4 a % P := by
  unfold_fe feCanon
  gen_carries
  to_nat
  have := a[0].toNat_lt; have := a[1].toNat_lt; have := a[2].toNat_lt; have := a[3].toNat_lt
  -- R: bit 255 folded (exact, the dropped carry is 0); T = R + 19 (exact)
  have hb : a[3].toNat / 2^63 ≤ 1 := by omega
  have h19 : a[3].toNat / 2^63 * 19 % 2^64 = 19 * (a[3].toNat / 2^63) := by omega
  rw [h19] at hq0
  have := Bool.toNat_le q3.2; have := Bool.toNat_le q7.2
  have := q0.1.toNat_lt; have := q1.1.toNat_lt; have := q2.1.toNat_lt; have := q3.1.toNat_lt
  have := q4.1.toNat_lt; have := q5.1.toNat_lt; have := q6.1.toNat_lt; have := q7.1.toNat_lt
  have hR : (q0.1.toNat + 2^64 * q1.1.toNat + 2^128 * q2.1.toNat + 2^192 * q3.1.toNat) +
      P * (a[3].toNat / 2^63) = a[0].toNat + 2 ^ 64 * a[1].toNat + 2 ^ 128 * a[2].toNat +
      2 ^ 192 * a[3].toNat := by
    have : q3.2.toNat = 0 := by omega
    unfold P; omega
  have hT : q4.1.toNat + 2^64 * q5.1.toNat + 2^128 * q6.1.toNat + 2^192 * q7.1.toNat =
      (q0.1.toNat + 2^64 * q1.1.toNat + 2^128 * q2.1.toNat + 2^192 * q3.1.toNat) + 19 := by
    have : q3.2.toNat = 0 := by omega
    have : q7.2.toNat = 0 := by omega
    omega
  have hq3b : q3.1.toNat ≤ 2^63 := by omega
  clear hq0 hq1 hq2 hq3 hq4 hq5 hq6 hq7
  gen_term a[0].toNat + 2 ^ 64 * a[1].toNat + 2 ^ 128 * a[2].toNat + 2 ^ 192 * a[3].toNat as A
  by_cases hge : (q7.fst >>> 63 == 1) = true
  · simp only [hge, ite_true, and_mask63]
    rw [shr63_eq1] at hge
    have hTo : q4.1.toNat + 2^64 * q5.1.toNat + 2^128 * q6.1.toNat + 2^192 * q7.1.toNat =
        (q4.1.toNat + 2^64 * q5.1.toNat + 2^128 * q6.1.toNat + 2^192 * (q7.1.toNat % 2^63)) + 2^255 := by
      omega
    rw [hTo] at hT
    have hOb : q4.1.toNat + 2^64 * q5.1.toNat + 2^128 * q6.1.toNat + 2^192 * (q7.1.toNat % 2^63) < 2^255 := by
      omega
    gen_term q4.1.toNat + 2^64 * q5.1.toNat + 2^128 * q6.1.toNat + 2^192 * (q7.1.toNat % 2^63) as O
    have hRb : q0.1.toNat + 2^64 * q1.1.toNat + 2^128 * q2.1.toNat + 2^192 * q3.1.toNat <
        2^255 + 2^192 := by omega
    gen_term q0.1.toNat + 2^64 * q1.1.toNat + 2^128 * q2.1.toNat + 2^192 * q3.1.toNat as R
    gen_term a[3].toNat / 2^63 as bit
    have hR' : R + 57896044618658097711785492504343953926634992332820282019728792003956564819949 * bit = A := hR
    have hout' : O + 57896044618658097711785492504343953926634992332820282019728792003956564819949 * (bit + 1) = A := by
      have hOL : O + 57896044618658097711785492504343953926634992332820282019728792003956564819949 = R := by clear_ineqs; clear hR hTo h19 hR'; omega
      rw [Nat.mul_succ, ← hR', ← hOL]; ac_rfl
    have hout : O + P * (bit + 1) = A := hout'
    have hlt' : O < 57896044618658097711785492504343953926634992332820282019728792003956564819949 := by clear hTo hout hR hR' hout'; omega
    have hlt : O < P := hlt'
    refine ⟨hlt, ?_⟩
    rw [← hout, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · simp only [hge, Bool.false_eq_true, ite_false]
    rw [shr63_eq1] at hge
    have hlt : q0.1.toNat + 2^64 * q1.1.toNat + 2^128 * q2.1.toNat + 2^192 * q3.1.toNat < P := by
      unfold P; omega
    refine ⟨hlt, ?_⟩
    rw [← hR, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-! ## Schoolbook multiplication: the rows and `feMul` -/

theorem row_nat (t0 t1 t2 t3 X lo0 hi0 lo1 hi1 lo2 hi2 lo3 hi3 : Nat)
    (q0 q1 q2 q4 q5 q7 q8 q9 q10 k0 k1 k2 k4 k5 k7 k8 k9 k10 : Nat)
    (hq0 : q0 + 2^64 * k0 = t0 + lo0) (hq1 : q1 + 2^64 * k1 = t1 + lo1 + k0)
    (hq2 : q2 + 2^64 * k2 = q1 + hi0) (hq4 : q4 + 2^64 * k4 = t2 + lo2 + k1)
    (hq5 : q5 + 2^64 * k5 = q4 + hi1 + k2) (hq7 : q7 + 2^64 * k7 = t3 + lo3 + k4)
    (hq8 : q8 + 2^64 * k8 = q7 + hi2 + k5) (hq9 : q9 + 2^64 * k9 = hi3 + k7)
    (hq10 : q10 + 2^64 * k10 = q9 + k8)
    (hX : X = (lo0 + 2^64 * hi0) + 2^64 * (lo1 + 2^64 * hi1) + 2^128 * (lo2 + 2^64 * hi2) +
      2^192 * (lo3 + 2^64 * hi3))
    (bk7 : k7 ≤ 1) (bt : t0 + 2^64 * t1 + 2^128 * t2 + 2^192 * t3 < 2^256)
    (bh3 : lo3 + 2^64 * hi3 ≤ (2^64 - 1) * (2^64 - 1)) (bX : X ≤ (2^256 - 1) * (2^64 - 1)) :
    q0 + 2^64 * q2 + 2^128 * q5 + 2^192 * q8 + 2^256 * q10 =
      t0 + 2^64 * t1 + 2^128 * t2 + 2^192 * t3 + X := by
  have E : q0 + 2^64 * q2 + 2^128 * q5 + 2^192 * q8 + 2^256 * q10 + 2^320 * k9 + 2^320 * k10 =
      t0 + 2^64 * t1 + 2^128 * t2 + 2^192 * t3 + X := by
    clear bk7 bt bh3 bX; omega
  have h9 : k9 = 0 := by clear hq0 hq1 hq2 hq4 hq5 hq7 hq8 hq10 hX E bt bX; omega
  have h10 : k10 = 0 := by
    gen_term q0 + 2^64 * q2 + 2^128 * q5 + 2^192 * q8 + 2^256 * q10 as S
    gen_term t0 + 2^64 * t1 + 2^128 * t2 + 2^192 * t3 as T
    clear hq0 hq1 hq2 hq4 hq5 hq7 hq8 hq9 hq10 hX; omega
  subst h9 h10; omega

theorem val4_mul_le (a : Vector UInt64 4) (b : UInt64) : val4 a * b.toNat ≤ (2^256 - 1) * (2^64 - 1) :=
  Nat.mul_le_mul (by have := val4_lt a; omega) (by have := b.toNat_lt; omega)

theorem feRow0 (t : Vector UInt64 8) (a : Vector UInt64 4) (bi : UInt64) (h4 : t[4] = 0) :
    ∃ t', feRow t a bi 0 = .ok t' ∧ val8 t' = val8 t + val4 a * bi.toNat ∧
      t'[5] = t[5] ∧ t'[6] = t[6] ∧ t'[7] = t[7] := by
  unroll feRow
  simp only [val8]
  simp (config := {decide := true}) only [Vector.getElem_set, ite_true, ite_false, h4, and_true]
  have e := val4_mul a bi.toNat
  have hX : val4 a * bi.toNat < 2^256 * 2^64 := Nat.mul_lt_mul'' (val4_lt a) bi.toNat_lt
  have := mul_le64 a[3] bi
  gen_carries
  to_nat
  split_divmods
  have hb := val4_mul_le a bi
  have bt : t[0].toNat + 2^64 * t[1].toNat + 2^128 * t[2].toNat + 2^192 * t[3].toNat < 2^256 := by
    have := t[0].toNat_lt; have := t[1].toNat_lt; have := t[2].toNat_lt; have := t[3].toNat_lt; omega
  have hXe : val4 a * bi.toNat = (lo0 + 2^64 * hi0) + 2^64 * (lo1 + 2^64 * hi1) +
      2^128 * (lo2 + 2^64 * hi2) + 2^192 * (lo3 + 2^64 * hi3) := by clear_ineqs; omega
  have := row_nat t[0].toNat t[1].toNat t[2].toNat t[3].toNat (val4 a * bi.toNat) lo0 hi0 lo1 hi1
    lo2 hi2 lo3 hi3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq0 hq1 hq2 hq4 hq5 hq7 hq8 hq9 hq10 hXe
    (Bool.toNat_le _) bt (by omega) hb
  clear_ineqs; omega

theorem feRow1 (t : Vector UInt64 8) (a : Vector UInt64 4) (bi : UInt64) (h4 : t[5] = 0) :
    ∃ t', feRow t a bi 1 = .ok t' ∧ val8 t' = val8 t + 2^64 * (val4 a * bi.toNat) ∧
      t'[0] = t[0] ∧ t'[6] = t[6] ∧ t'[7] = t[7] := by
  unroll feRow
  simp only [val8]
  simp (config := {decide := true}) only [Vector.getElem_set, ite_true, ite_false, h4, and_true]
  have e := val4_mul a bi.toNat
  have hX : val4 a * bi.toNat < 2^256 * 2^64 := Nat.mul_lt_mul'' (val4_lt a) bi.toNat_lt
  have := mul_le64 a[3] bi
  gen_carries
  to_nat
  split_divmods
  have hb := val4_mul_le a bi
  have bt : t[1].toNat + 2^64 * t[2].toNat + 2^128 * t[3].toNat + 2^192 * t[4].toNat < 2^256 := by
    have := t[1].toNat_lt; have := t[2].toNat_lt; have := t[3].toNat_lt; have := t[4].toNat_lt; omega
  have hXe : val4 a * bi.toNat = (lo0 + 2^64 * hi0) + 2^64 * (lo1 + 2^64 * hi1) +
      2^128 * (lo2 + 2^64 * hi2) + 2^192 * (lo3 + 2^64 * hi3) := by clear_ineqs; omega
  have := row_nat t[1].toNat t[2].toNat t[3].toNat t[4].toNat (val4 a * bi.toNat) lo0 hi0 lo1 hi1
    lo2 hi2 lo3 hi3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq0 hq1 hq2 hq4 hq5 hq7 hq8 hq9 hq10 hXe
    (Bool.toNat_le _) bt (by omega) hb
  clear_ineqs; omega

theorem feRow2 (t : Vector UInt64 8) (a : Vector UInt64 4) (bi : UInt64) (h4 : t[6] = 0) :
    ∃ t', feRow t a bi 2 = .ok t' ∧ val8 t' = val8 t + 2^128 * (val4 a * bi.toNat) ∧
      t'[0] = t[0] ∧ t'[1] = t[1] ∧ t'[7] = t[7] := by
  unroll feRow
  simp only [val8]
  simp (config := {decide := true}) only [Vector.getElem_set, ite_true, ite_false, h4, and_true]
  have e := val4_mul a bi.toNat
  have hX : val4 a * bi.toNat < 2^256 * 2^64 := Nat.mul_lt_mul'' (val4_lt a) bi.toNat_lt
  have := mul_le64 a[3] bi
  gen_carries
  to_nat
  split_divmods
  have hb := val4_mul_le a bi
  have bt : t[2].toNat + 2^64 * t[3].toNat + 2^128 * t[4].toNat + 2^192 * t[5].toNat < 2^256 := by
    have := t[2].toNat_lt; have := t[3].toNat_lt; have := t[4].toNat_lt; have := t[5].toNat_lt; omega
  have hXe : val4 a * bi.toNat = (lo0 + 2^64 * hi0) + 2^64 * (lo1 + 2^64 * hi1) +
      2^128 * (lo2 + 2^64 * hi2) + 2^192 * (lo3 + 2^64 * hi3) := by clear_ineqs; omega
  have := row_nat t[2].toNat t[3].toNat t[4].toNat t[5].toNat (val4 a * bi.toNat) lo0 hi0 lo1 hi1
    lo2 hi2 lo3 hi3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq0 hq1 hq2 hq4 hq5 hq7 hq8 hq9 hq10 hXe
    (Bool.toNat_le _) bt (by omega) hb
  clear_ineqs; omega

theorem feRow3 (t : Vector UInt64 8) (a : Vector UInt64 4) (bi : UInt64) (h4 : t[7] = 0) :
    ∃ t', feRow t a bi 3 = .ok t' ∧ val8 t' = val8 t + 2^192 * (val4 a * bi.toNat) ∧
      t'[0] = t[0] ∧ t'[1] = t[1] ∧ t'[2] = t[2] := by
  unroll feRow
  simp only [val8]
  simp (config := {decide := true}) only [Vector.getElem_set, ite_true, ite_false, h4, and_true]
  have e := val4_mul a bi.toNat
  have hX : val4 a * bi.toNat < 2^256 * 2^64 := Nat.mul_lt_mul'' (val4_lt a) bi.toNat_lt
  have := mul_le64 a[3] bi
  gen_carries
  to_nat
  split_divmods
  have hb := val4_mul_le a bi
  have bt : t[3].toNat + 2^64 * t[4].toNat + 2^128 * t[5].toNat + 2^192 * t[6].toNat < 2^256 := by
    have := t[3].toNat_lt; have := t[4].toNat_lt; have := t[5].toNat_lt; have := t[6].toNat_lt; omega
  have hXe : val4 a * bi.toNat = (lo0 + 2^64 * hi0) + 2^64 * (lo1 + 2^64 * hi1) +
      2^128 * (lo2 + 2^64 * hi2) + 2^192 * (lo3 + 2^64 * hi3) := by clear_ineqs; omega
  have := row_nat t[3].toNat t[4].toNat t[5].toNat t[6].toNat (val4 a * bi.toNat) lo0 hi0 lo1 hi1
    lo2 hi2 lo3 hi3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq0 hq1 hq2 hq4 hq5 hq7 hq8 hq9 hq10 hXe
    (Bool.toNat_le _) bt (by omega) hb
  clear_ineqs; omega

theorem mul_val4 (x : Nat) (b : Vector UInt64 4) : x * val4 b =
    x * b[0].toNat + 2^64 * (x * b[1].toNat) + 2^128 * (x * b[2].toNat) + 2^192 * (x * b[3].toNat) := by
  unfold val4; grind

/-- **feMul**: `feMul a b ≡ a * b (mod p)`, loose, for all inputs (it never traps). -/
theorem feMul_spec (a b : Vector UInt64 4) :
    ∃ r, feMul a b = .ok r ∧ val4 r % P = (val4 a * val4 b) % P ∧ Loose r := by
  simp (config := {decide := true}) only [feMul, forIn_r32, BitVec.uaddOverflow, BitVec.toNat_ofNat,
    Range32.forIn_eq, loopNat, UInt32.reduceToNat, Nat.reduceSub, Nat.reduceAdd,
    UInt32.reduceOfNat, idxU, Nat.reduceLT, dite_true, except_ok_bind, except_pure_ok]
  obtain ⟨t1, h1, v1, p1⟩ := feRow0 (Vector.replicate 8 0) a b[0] (by simp)
  rw [h1]; simp only [except_ok_bind]
  obtain ⟨t2, h2, v2, p2⟩ := feRow1 t1 a b[1] (by rw [p1.1]; simp)
  rw [h2]; simp only [except_ok_bind]
  obtain ⟨t3, h3, v3, p3⟩ := feRow2 t2 a b[2] (by rw [p2.2.1, p1.2.1]; simp)
  rw [h3]; simp only [except_ok_bind]
  obtain ⟨t4, h4, v4, p4⟩ := feRow3 t3 a b[3] (by rw [p3.2.2, p2.2.2, p1.2.2]; simp)
  rw [h4]; simp only [except_ok_bind]
  refine ⟨_, rfl, ?_⟩
  have hv : val8 t4 = val4 a * val4 b := by
    have h0 : val8 (Vector.replicate 8 (0 : UInt64)) = 0 := by simp [val8]
    rw [v4, v3, v2, v1, h0, mul_val4]; omega
  rw [← hv]; exact feReduce_spec t4

/-! ## Squaring -/

theorem sq_expand (a0 a1 a2 a3 : Nat) :
    (a0 + 2 ^ 64 * a1 + 2 ^ 128 * a2 + 2 ^ 192 * a3) * (a0 + 2 ^ 64 * a1 + 2 ^ 128 * a2 + 2 ^ 192 * a3) =
      a0 * a0 + 2^64 * (2 * (a0 * a1)) + 2^128 * (2 * (a0 * a2) + a1 * a1) +
      2^192 * (2 * (a0 * a3) + 2 * (a1 * a2)) + 2^256 * (2 * (a1 * a3) + a2 * a2) +
      2^320 * (2 * (a2 * a3)) + 2^384 * (a3 * a3) := by grind

/-- **feSq**: `feSq a ≡ a² (mod p)`, loose, for all inputs. -/
theorem feSq_spec (a : Vector UInt64 4) :
    val4 (feSq a) % P = (val4 a * val4 a) % P ∧ Loose (feSq a) := by
  have key : ∀ T, val8 T = val4 a * val4 a →
      val4 (feReduce T) % P = (val4 a * val4 a) % P ∧ Loose (feReduce T) :=
    fun T h => h ▸ feReduce_spec T
  simp only [feSq]
  apply key
  have hAA : val4 a * val4 a < 2^512 := by
    have := val4_lt a
    calc val4 a * val4 a < 2^256 * 2^256 := Nat.mul_lt_mul'' this this
      _ = 2^512 := by rw [← Nat.pow_add]
  unfold_fe val8
  unfold val4 at hAA
  rw [sq_expand] at *
  gen_carries
  simp only [ctsel, mw_lo, mw_hi, Bool.toNat_false, Nat.add_zero, UInt64.reduceToNat] at *
  split_dbls
  simp only [ite10, UInt64.toNat_add] at *
  rw [bsum_mod, bsum_div63] at hz6
  repeat gen_div63
  split_divmods
  refine drop_zero (k := q16.2.toNat) ?_ hAA
  have := carry0 hq0 bl0
  clear_ineqs
  omega

end C25519
end X25519
