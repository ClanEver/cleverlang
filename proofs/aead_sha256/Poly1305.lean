import PolyTac
import Bytes
import Prime1305Cert

/-!
# Layer 1: Poly1305 modulo p = 2^130 - 5 in `lib/crypto/chacha20poly1305.clvr`

About the model `clever lean` emits for the production source (namespace `ChaChaPoly`). The
accumulator is three 64-bit limbs `(h0, h1, h2)` with value `val3 h = h0 + 2^64 h1 + 2^128 h2`;
`r = r0 + 2^64 r1` is the clamped key half and `s1 = r1 + (r1 >> 2)` the pre-scaled limb.

* `polyBlock_spec`: one block, `h <- (h + m + 2^128) * r mod p`, for every accumulator with
  `h2 <= 4` and every clamped `r`; the result again has `h2 <= 4` (no 64- or 128-bit wrap).
* `polyFull_spec`, `polyPadded_spec`: the loops, as folds of the block step over the message's
  16-byte blocks (`polyPadded` zero-pads the last one: `leN` reads bytes past the end as 0).
* `writePolyTag_spec`: the final reduction and `+ s mod 2^128`, little-endian.
* `clamp_spec`: the two 64-bit masks are RFC 8439's 128-bit clamp; clamped limbs meet the
  hypotheses above.
* `prime_P`: p is prime (the Pratt certificate `Prime1305Cert`).
-/

namespace ChaChaPoly
namespace P1305
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Bytes

/-- The Poly1305 prime. -/
def P : Nat := 2^130 - 5

theorem prime_P : C25519Prime.Prime P := P1305Prime.prime_p1305

/-- The value of an accumulator. -/
def val3 (h : UInt64 × UInt64 × UInt64) : Nat := h.1.toNat + 2^64 * h.2.1.toNat + 2^128 * h.2.2.toNat

theorem mul_lt_of {a b A B : Nat} (ha : a < A) (hb : b < B) : a * b < A * B := Nat.mul_lt_mul'' ha hb

set_option maxHeartbeats 4000000 in
/-- **One Poly1305 block.** -/
theorem polyBlock_spec (h0 h1 h2 r0 r1 m0 m1 : UInt64) (hh : h2.toNat ≤ 4)
    (hr0 : r0.toNat < 2^60) (hr1 : r1.toNat < 2^60) (hr4 : r1.toNat % 4 = 0) :
    (polyBlock h0 h1 h2 r0 r1 (r1 + (r1 >>> 2)) m0 m1).2.2.toNat ≤ 4 ∧
    val3 (polyBlock h0 h1 h2 r0 r1 (r1 + (r1 >>> 2)) m0 m1) % P =
      (val3 (h0, h1, h2) + m0.toNat + 2^64 * m1.toNat + 2^128) * (r0.toNat + 2^64 * r1.toNat) % P := by
  have hs1 : (r1 + (r1 >>> 2)).toNat = 5 * (r1.toNat / 4) := by
    rw [UInt64.toNat_add, shr2]; omega
  generalize r1 + (r1 >>> 2) = s1 at *
  unfold polyBlock
  have e0 := ac_spec h0 m0 false
  generalize addCarry64 h0 m0 false = A at *
  obtain ⟨a0, c0⟩ := A
  simp only [Bool.toNat_false, Nat.add_zero] at e0 ⊢
  have e1 := ac_spec h1 m1 c0
  generalize addCarry64 h1 m1 c0 = B at *
  obtain ⟨a1, c1⟩ := B
  simp only at e1 ⊢
  have ha0 := a0.toNat_lt
  have ha1 := a1.toNat_lt
  have hc0 := Bool.toNat_le c0
  have hc1 := Bool.toNat_le c1
  have ea2 : (h2 + ctBool c1 + 1).toNat = h2.toNat + c1.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_add, ctBool_toNat]; simp; omega
  generalize h2 + ctBool c1 + 1 = a2 at *
  -- r1 = 4q, s1 = 5q
  obtain ⟨q, hq⟩ : ∃ q, r1.toNat = 4 * q := ⟨r1.toNat / 4, by omega⟩
  have hs1' : s1.toNat = 5 * q := by rw [hs1, hq]; omega
  have hqb : q < 2^58 := by omega
  have b00 : a0.toNat * r0.toNat < 2^64 * 2^60 := mul_lt_of ha0 hr0
  have b10 : a1.toNat * r0.toNat < 2^64 * 2^60 := mul_lt_of ha1 hr0
  have b0q : a0.toNat * q < 2^64 * 2^58 := mul_lt_of ha0 hqb
  have b1q : a1.toNat * q < 2^64 * 2^58 := mul_lt_of ha1 hqb
  have b20 : a2.toNat * r0.toNat < 8 * 2^60 := mul_lt_of (by omega) hr0
  have b2q : a2.toNat * q < 8 * 2^58 := mul_lt_of (by omega) hqb
  have ed0 : (U64.mulWide a0 r0 + U64.mulWide a1 s1).toNat = a0.toNat * r0.toNat + 5 * (a1.toNat * q) := by
    rw [bv128_add, mulWide_toNat, mulWide_toNat, hs1', Nat.mul_left_comm]; omega
  generalize U64.mulWide a0 r0 + U64.mulWide a1 s1 = D0 at *
  have ed1 : (U64.mulWide a0 r1 + U64.mulWide a1 r0 + BitVec.setWidth 128 (a2 * s1).toBitVec + D0 >>> 64#128).toNat =
      4 * (a0.toNat * q) + a1.toNat * r0.toNat + 5 * (a2.toNat * q) + D0.toNat / 2^64 := by
    have : (BitVec.setWidth 128 (a2 * s1).toBitVec).toNat = 5 * (a2.toNat * q) := by
      rw [u64_to128, UInt64.toNat_mul, hs1', Nat.mul_left_comm]; omega
    rw [bv128_add, bv128_add, bv128_add, mulWide_toNat, mulWide_toNat, this, bv128_shr64, hq, Nat.mul_left_comm]
    omega
  generalize U64.mulWide a0 r1 + U64.mulWide a1 r0 + BitVec.setWidth 128 (a2 * s1).toBitVec + D0 >>> 64#128 = D1 at *
  have ed2 : (a2 * r0 + UInt64.ofBitVec (BitVec.setWidth 64 (D1 >>> 64#128))).toNat = a2.toNat * r0.toNat + D1.toNat / 2^64 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, bv128_lo, bv128_shr64]; omega
  generalize a2 * r0 + UInt64.ofBitVec (BitVec.setWidth 64 (D1 >>> 64#128)) = d2 at *
  have ec : (d2 >>> 2 + (d2 &&& ~~~3)).toNat = 5 * (d2.toNat / 4) := by
    rw [UInt64.toNat_add, shr2, andNot3]; omega
  generalize d2 >>> 2 + (d2 &&& ~~~3) = c at *
  have elo0 := bv128_lo D0
  have elo1 := bv128_lo D1
  generalize UInt64.ofBitVec (BitVec.setWidth 64 D0) = l0 at *
  generalize UInt64.ofBitVec (BitVec.setWidth 64 D1) = l1 at *
  have e2 := ac_spec l0 c false
  generalize addCarry64 l0 c false = E at *
  obtain ⟨E0, f0⟩ := E
  simp only [Bool.toNat_false, Nat.add_zero] at e2 ⊢
  have e3 := ac_spec l1 0 f0
  generalize addCarry64 l1 0 f0 = F at *
  obtain ⟨E1, f1⟩ := F
  simp only [UInt64.toNat_zero] at e3 ⊢
  have hf0 := Bool.toNat_le f0
  have hf1 := Bool.toNat_le f1
  have hE0 := E0.toNat_lt
  have hE1 := E1.toNat_lt
  have eout : ((d2 &&& 3) + ctBool f1).toNat = d2.toNat % 4 + f1.toNat := by
    rw [UInt64.toNat_add, and3, ctBool_toNat]; omega
  simp only [val3, eout]
  refine ⟨by omega, ?_⟩
  -- the exact product, folded at 2^130 = 5 (mod P)
  have key : (a0.toNat + 2^64 * a1.toNat + 2^128 * a2.toNat) * (r0.toNat + 2^64 * (4 * q)) =
      (a0.toNat * r0.toNat + 5 * (a1.toNat * q) + 2^64 * (4 * (a0.toNat * q) + a1.toNat * r0.toNat + 5 * (a2.toNat * q))
        + 2^128 * (a2.toNat * r0.toNat)) + P * (a1.toNat * q + 2^64 * (a2.toNat * q)) := by
    unfold P; grind
  have hA : h0.toNat + 2 ^ 64 * h1.toNat + 2 ^ 128 * h2.toNat + m0.toNat + 2 ^ 64 * m1.toNat + 2 ^ 128 =
      a0.toNat + 2^64 * a1.toNat + 2^128 * a2.toNat := by omega
  rw [hA, hq, key, Nat.add_mul_mod_self_left]
  have hX : a0.toNat * r0.toNat + 5 * (a1.toNat * q) + 2^64 * (4 * (a0.toNat * q) + a1.toNat * r0.toNat + 5 * (a2.toNat * q))
        + 2^128 * (a2.toNat * r0.toNat) =
      (E0.toNat + 2 ^ 64 * E1.toNat + 2 ^ 128 * (d2.toNat % 4 + f1.toNat)) + P * (d2.toNat / 4) := by
    clear key hA
    unfold P
    generalize a0.toNat * r0.toNat = x00 at *
    generalize a1.toNat * q = x1q at *
    generalize a0.toNat * q = x0q at *
    generalize a1.toNat * r0.toNat = x10 at *
    generalize a2.toNat * q = x2q at *
    generalize a2.toNat * r0.toNat = x20 at *
    omega
  rw [hX, Nat.add_mul_mod_self_left]

/-! ## Loops -/

/-- Induction over a fold. -/
theorem foldNat_induct {β : Type} (I : Nat → β → Prop) (F : Nat → β → β) :
    ∀ (n i : Nat) (b : β), I i b → (∀ j b, i ≤ j → j < i + n → I j b → I (j + 1) (F j b)) →
      I (i + n) (foldNat i n b F)
  | 0, i, b, h0, _ => h0
  | n + 1, i, b, h0, hs => by
    rw [foldNat_succ, show i + (n + 1) = (i + 1) + n by omega]
    exact foldNat_induct I F n (i + 1) (F i b) (hs i b (by omega) (by omega) h0)
      (fun j b h1 h2 hb => hs j b (by omega) (by omega) hb)

theorem prod3_eta {α β γ : Type} (p : α × β × γ) : (p.1, p.2.1, p.2.2) = p := rfl

theorem foldNat_induct0 {β : Type} (I : Nat → β → Prop) (F : Nat → β → β) (n : Nat) (b : β)
    (h0 : I 0 b) (hs : ∀ j b, j < n → I j b → I (j + 1) (F j b)) : I n (foldNat 0 n b F) := by
  have := foldNat_induct (fun j s => j ≤ n → I j s) F n 0 b (fun _ => h0)
    (fun j s _ h2 ih hj => hs j s (by omega) (ih (by omega)))
  simpa using this (by omega)

theorem foldNat_last {β : Type} (i n : Nat) (b : β) (F : Nat → β → β) :
    foldNat i (n + 1) b F = F (i + n) (foldNat i n b F) := by
  rw [foldNat_add]; rfl

/-- A loop in `Except` whose body yields `F j s` for every index it runs over. -/
theorem loopNat_except_ok {ε β : Type} (F : Nat → β → β) (f : Nat → β → Except ε (ForInStep β)) :
    ∀ (n i : Nat) (b : β), (∀ j s, i ≤ j → j < i + n → f j s = .ok (.yield (F j s))) →
      loopNat i n b f = .ok (foldNat i n b F)
  | 0, i, b, _ => rfl
  | n + 1, i, b, h => by
    unfold loopNat
    rw [h i b (by omega) (by omega)]
    exact loopNat_except_ok F f n (i + 1) (F i b) (fun j s h1 h2 => h j s (by omega) (by omega))

theorem forIn_r64 {m : Type → Type} [Monad m] {β : Type} (r : Range64) (b : β) (f : UInt64 → β → m (ForInStep β)) :
    forIn r b f = r.forIn b f := rfl

theorem ofNat_toNat64 (j : Nat) (h : j < 2^64) : (UInt64.ofNat j).toNat = j := by
  rw [UInt64.toNat_ofNat']; omega

/-- The block step over numbers: accumulator `a`, block value `c` (without the pad bit). -/
def step (R : Nat) (a c : Nat) : Nat := (a + c + 2^128) * R % P

/-- Bytes 16i .. 16i+15 of `m` as a number (bytes past the end read 0, i.e. zero padding). -/
def blk (m : Array UInt8) (i : Nat) : Nat := leN m (16 * i) 16

theorem polyFull_blk (m : Array UInt8) (j : Nat) :
    (loadLe64 (toVec 16 (asub m (j * 16) 16)).toArray 0).toNat +
      2^64 * (loadLe64 (toVec 16 (asub m (j * 16) 16)).toArray 8).toNat = blk m j := by
  rw [loadLe64_toNat, loadLe64_toNat, blk, show (16 : Nat) = 8 + 8 from rfl, leN_add m]
  rw [leN_congr _ m 0 (16 * j) 8 (fun k hk => by rw [getD_toVec_asub _ _ _ _ (by omega)]; congr 1; omega),
    leN_congr _ m 8 (16 * j + 8) 8 (fun k hk => by rw [getD_toVec_asub _ _ _ _ (by omega)]; congr 1; omega)]

/-- The invariant of an accumulator: `h2 <= 4` and value `a` modulo p. -/
def Acc (h : UInt64 × UInt64 × UInt64) (a : Nat) : Prop := h.2.2.toNat ≤ 4 ∧ val3 h % P = a % P

/-- The clamp hypotheses on `(r0, r1)`. -/
def Clamped (r0 r1 : UInt64) : Prop := r0.toNat < 2^60 ∧ r1.toNat < 2^60 ∧ r1.toNat % 4 = 0

theorem polyBlock_acc (h : UInt64 × UInt64 × UInt64) (a : Nat) (r0 r1 m0 m1 : UInt64)
    (hh : Acc h a) (hr : Clamped r0 r1) :
    Acc (polyBlock h.1 h.2.1 h.2.2 r0 r1 (r1 + (r1 >>> 2)) m0 m1)
      (step (r0.toNat + 2^64 * r1.toNat) a (m0.toNat + 2^64 * m1.toNat)) := by
  obtain ⟨hh2, hv⟩ := hh
  obtain ⟨hr0, hr1, hr4⟩ := hr
  have := polyBlock_spec h.1 h.2.1 h.2.2 r0 r1 m0 m1 hh2 hr0 hr1 hr4
  refine ⟨this.1, ?_⟩
  have hc : ∀ (V A c R Q : Nat), V % Q = A % Q → (V + c) * R % Q = (A + c) * R % Q := by
    intro V A c R Q h; rw [Nat.mul_mod, Nat.add_mod, h, ← Nat.add_mod, ← Nat.mul_mod]
  rw [this.2, step, Nat.mod_mod]
  simp only [val3] at hv ⊢
  rw [show h.1.toNat + 2 ^ 64 * h.2.1.toNat + 2 ^ 128 * h.2.2.toNat + m0.toNat + 2 ^ 64 * m1.toNat + 2 ^ 128 =
    (h.1.toNat + 2 ^ 64 * h.2.1.toNat + 2 ^ 128 * h.2.2.toNat) + (m0.toNat + 2 ^ 64 * m1.toNat + 2 ^ 128) by omega,
    show a + (m0.toNat + 2 ^ 64 * m1.toNat) + 2 ^ 128 = a + (m0.toNat + 2 ^ 64 * m1.toNat + 2 ^ 128) by omega]
  exact hc _ _ _ _ _ hv

/-- The fold of the block step over blocks `0 .. n-1` of `m`, from accumulator `a`. -/
def polyFold (R : Nat) (a : Nat) (m : Array UInt8) (n : Nat) : Nat :=
  foldNat 0 n a fun i a => step R a (blk m i)

/-- **`polyFull`**: every whole 16-byte block of `m`. -/
theorem polyFull_spec (h : UInt64 × UInt64 × UInt64) (a : Nat) (r0 r1 : UInt64) (m : Array UInt8)
    (hh : Acc h a) (hr : Clamped r0 r1) (hm : m.size < 2^64) :
    Acc (polyFull h.1 h.2.1 h.2.2 r0 r1 (r1 + (r1 >>> 2)) m)
      (polyFold (r0.toNat + 2^64 * r1.toNat) a m (m.size / 16)) := by
  unfold polyFull
  simp only [Id.run, forIn_r64, Range64.forIn_eq, UInt64.toNat_zero, Nat.sub_zero,
    ofNat_toNat64 _ (show m.size / 16 < 2^64 by omega), loopNat_yield, bind_pure_comp, map_pure, prod3_eta]
  refine foldNat_induct0 (fun j s => Acc s (polyFold (r0.toNat + 2^64 * r1.toNat) a m j)) _ _ _ hh ?_
  intro j s hj ih
  rw [ofNat_toNat64 _ (by omega)]
  unfold polyFold
  rw [foldNat_last, Nat.zero_add, ← polyFull_blk]
  exact polyBlock_acc s _ r0 r1 _ _ ih hr

theorem getD_vset (b : Vector UInt8 16) (i k : Nat) (x : UInt8) :
    (vset b i x).toArray.getD k 0 = if i = k ∧ k < 16 then x else b.toArray.getD k 0 := by
  simp only [vset, Array.getD_eq_getD_getElem?]
  by_cases hi : i < 16
  · simp only [hi, dite_true, Vector.toArray_set, Array.getElem?_set]
    by_cases hk : k < 16
    · by_cases e : i = k
      · subst e; simp [hk]
      · simp [e, hk]
    · simp [hk, show ¬ i = k by omega]
  · simp only [hi, dite_false]
    split
    · omega
    · rfl

/-- **`polyPadded`**: the whole blocks of `m`, then the zero-padded rest. -/
theorem polyPadded_spec (h : UInt64 × UInt64 × UInt64) (a : Nat) (r0 r1 : UInt64) (m : Array UInt8)
    (hh : Acc h a) (hr : Clamped r0 r1) (hm : m.size < 2^64) :
    ∃ o, polyPadded h.1 h.2.1 h.2.2 r0 r1 (r1 + (r1 >>> 2)) m = .ok o ∧
      Acc o (polyFold (r0.toNat + 2^64 * r1.toNat) a m ((m.size + 15) / 16)) := by
  have hF := polyFull_spec h a r0 r1 m hh hr hm
  unfold polyPadded
  generalize polyFull h.1 h.2.1 h.2.2 r0 r1 (r1 + (r1 >>> 2)) m = F at *
  have hfull : (UInt64.ofNat m.size / 16 * 16).toNat = m.size / 16 * 16 := by
    rw [UInt64.toNat_mul, UInt64.toNat_div, ofNat_toNat64 _ hm]; simp; omega
  have hsz : (UInt64.ofNat m.size).toNat = m.size := ofNat_toNat64 _ hm
  by_cases hp : m.size % 16 = 0
  · -- no partial block
    have hnot : ¬ (UInt64.ofNat m.size > UInt64.ofNat m.size / 16 * 16) := by
      rw [GT.gt, UInt64.lt_iff_toNat_lt, hfull, hsz]; omega
    simp only [hnot, decide_false, Bool.false_eq_true, ite_false]
    refine ⟨_, rfl, ?_⟩
    rw [show (m.size + 15) / 16 = m.size / 16 by omega]
    exact hF
  · have hyes : UInt64.ofNat m.size > UInt64.ofNat m.size / 16 * 16 := by
      rw [GT.gt, UInt64.lt_iff_toNat_lt, hfull, hsz]; omega
    simp only [hyes, decide_true, ite_true, forIn_r64, Range64.forIn_eq, hfull, hsz]
    -- the copy loop: b[k] = m[full + k] for k < size - full, 0 beyond
    rw [loopNat_except_ok (fun j (s : Vector UInt8 16) => vset s (j - m.size / 16 * 16) (aidxU m j))]
    · simp only [except_ok_bind]
      have hb : ∀ k, (foldNat (m.size / 16 * 16) (m.size - m.size / 16 * 16) (Vector.replicate 16 (0 : UInt8))
          fun j s => vset s (j - m.size / 16 * 16) (aidxU m j)).toArray.getD k 0 = if k < 16 then m.getD (m.size / 16 * 16 + k) 0 else 0 := by
        have := foldNat_induct (fun j (s : Vector UInt8 16) => ∀ k, s.toArray.getD k 0 =
            if k < 16 ∧ m.size / 16 * 16 + k < j then m.getD (m.size / 16 * 16 + k) 0 else 0)
          (fun j s => vset s (j - m.size / 16 * 16) (aidxU m j)) (m.size - m.size / 16 * 16) (m.size / 16 * 16)
          (Vector.replicate 16 0)
          (by intro k; rw [ite_cond_eq_false _ _ (by simp)]; simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl)
          (by
            intro j s h1 h2 ih k
            rw [getD_vset, ih]
            simp only [aidxU, Array.getD_eq_getD_getElem?]
            by_cases e : j - m.size / 16 * 16 = k
            · subst e
              simp only [true_and, show j - m.size / 16 * 16 < 16 by omega, ite_true, and_true,
                show m.size / 16 * 16 + (j - m.size / 16 * 16) < j + 1 by omega, show m.size / 16 * 16 + (j - m.size / 16 * 16) = j by omega]
              rw [ite_cond_eq_true _ _ (by simp)]; rfl
            · simp only [e, false_and, ite_false]
              congr 1
              apply propext
              constructor <;> intro hh <;> refine ⟨hh.1, ?_⟩ <;> omega)
        intro k
        rw [this k, show m.size / 16 * 16 + (m.size - m.size / 16 * 16) = m.size by omega]
        by_cases hk : k < 16
        · by_cases hk2 : m.size / 16 * 16 + k < m.size
          · simp [hk, hk2]
          · simp only [hk, hk2, and_false, ite_false, true_and, ite_true, Array.getD_eq_getD_getElem?]
            rw [Array.getElem?_eq_none (by omega)]; rfl
        · simp [hk]
      refine ⟨_, rfl, ?_⟩
      have hl : leN (foldNat (m.size / 16 * 16) (m.size - m.size / 16 * 16) (Vector.replicate 16 (0 : UInt8))
          fun j s => vset s (j - m.size / 16 * 16) (aidxU m j)).toArray 0 8 +
          2^64 * leN (foldNat (m.size / 16 * 16) (m.size - m.size / 16 * 16) (Vector.replicate 16 (0 : UInt8))
          fun j s => vset s (j - m.size / 16 * 16) (aidxU m j)).toArray 8 8 = blk m (m.size / 16) := by
        rw [blk, show (16 : Nat) = 8 + 8 from rfl, leN_add m]
        rw [leN_congr _ m 0 (16 * (m.size / 16)) 8 (fun k hk => by rw [hb]; rw [ite_cond_eq_true _ _ (by simp; omega)]; congr 1; omega),
          leN_congr _ m 8 (16 * (m.size / 16) + 8) 8 (fun k hk => by rw [hb]; rw [ite_cond_eq_true _ _ (by simp; omega)]; congr 1; omega)]
      rw [show (m.size + 15) / 16 = m.size / 16 + 1 by omega]
      unfold polyFold
      rw [foldNat_last, Nat.zero_add, ← hl, ← loadLe64_toNat, ← loadLe64_toNat]
      exact polyBlock_acc F _ r0 r1 _ _ hF hr
    · intro j s h1 h2
      have hj : j < 2^64 := by omega
      simp only [U64.subC, UInt64.lt_iff_toNat_lt, ofNat_toNat64 _ hj, hfull, show ¬ j < m.size / 16 * 16 by omega,
        ite_false, except_ok_bind, chkIdx]
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, ofNat_toNat64 _ hj, hfull]; omega),
        ofNat_toNat64 _ hj, hfull]
      simp only [show j - m.size / 16 * 16 < 16 by omega, ite_true, except_ok_bind,
        show j < m.size by omega, except_pure_ok]

/-! ## The tag -/

/-- **`writePolyTag`**: for an accumulator with `f2 <= 4` (every accumulator `polyBlock` returns),
the 16 bytes of `(f mod p + k) mod 2^128`, little-endian. -/
theorem writePolyTag_spec (tag : Vector UInt8 16) (f0 f1 f2 k0 k1 : UInt64) (hf : f2.toNat ≤ 4) :
    writePolyTag tag f0 f1 f2 k0 k1 =
      Vector.ofFn fun j : Fin 16 =>
        ((val3 (f0, f1, f2) % P + (k0.toNat + 2^64 * k1.toNat)) % 2^128 / 256 ^ j.val).toUInt8 := by
  unfold writePolyTag
  simp only [Id.run, ctsel]
  have e0 := ac_spec f0 5 false
  generalize addCarry64 f0 5 false = G0 at *
  obtain ⟨g0, c0⟩ := G0
  simp only [Bool.toNat_false, Nat.add_zero, UInt64.reduceToNat] at e0 ⊢
  have e1 := ac_spec f1 0 c0
  generalize addCarry64 f1 0 c0 = G1 at *
  obtain ⟨g1, c1⟩ := G1
  simp only [UInt64.toNat_zero, Nat.add_zero] at e1 ⊢
  have hc0 := Bool.toNat_le c0
  have hc1 := Bool.toNat_le c1
  have eg2 : (f2 + ctBool c1).toNat = f2.toNat + c1.toNat := by
    rw [UInt64.toNat_add, ctBool_toNat]; omega
  have hbig : ((f2 + ctBool c1) >>> 2 != 0) = decide (4 ≤ f2.toNat + c1.toNat) := by
    rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, ← UInt64.toNat_inj, shr2, eg2]; simp
  rw [hbig]
  have hT : ∀ t0 t1 : UInt64, t0.toNat + 2^64 * t1.toNat = val3 (f0, f1, f2) % P % 2^128 →
      (addCarry64 t0 k0 false).1.toNat + 2^64 * (addCarry64 t1 k1 (addCarry64 t0 k0 false).2).1.toNat =
        (val3 (f0, f1, f2) % P + (k0.toNat + 2^64 * k1.toNat)) % 2^128 := by
    intro t0 t1 ht
    have a0 := ac_spec t0 k0 false
    have a1 := ac_spec t1 k1 (addCarry64 t0 k0 false).2
    have := (addCarry64 t0 k0 false).1.toNat_lt
    have := (addCarry64 t1 k1 (addCarry64 t0 k0 false).2).1.toNat_lt
    have := Bool.toNat_le (addCarry64 t1 k1 (addCarry64 t0 k0 false).2).2
    simp only [Bool.toNat_false, Nat.add_zero] at a0
    generalize val3 (f0, f1, f2) % P = X at *
    omega
  have hf0 := f0.toNat_lt
  have hf1 := f1.toNat_lt
  have hg0 := g0.toNat_lt
  have hg1 := g1.toNat_lt
  by_cases hb : 4 ≤ f2.toNat + c1.toNat
  · simp only [hb, decide_true, ite_true]
    have hlt : P ≤ val3 (f0, f1, f2) ∧ val3 (f0, f1, f2) - P < P := by simp only [val3]; unfold P; omega
    have hmod : val3 (f0, f1, f2) % P = val3 (f0, f1, f2) - P := by
      rw [Nat.mod_eq_sub_mod hlt.1, Nat.mod_eq_of_lt hlt.2]
    rw [store128, hT g0 g1 (by rw [hmod]; simp only [val3]; unfold P; omega)]; rfl
  · simp only [hb, decide_false, Bool.false_eq_true, ite_false]
    have hlt : val3 (f0, f1, f2) < P := by simp only [val3]; unfold P; omega
    rw [store128, hT f0 f1 (by rw [Nat.mod_eq_of_lt hlt]; simp only [val3]; omega)]; rfl

/-! ## Clamping -/

theorem clamp_lo (x : UInt64) : (x &&& 0x0ffffffc0fffffff).toNat < 2^60 := by
  rw [UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem clamp_hi (x : UInt64) : (x &&& 0x0ffffffc0ffffffc).toNat < 2^60 ∧
    (x &&& 0x0ffffffc0ffffffc).toNat % 4 = 0 := by
  rw [UInt64.toNat_and]
  refine ⟨Nat.lt_of_le_of_lt Nat.and_le_right (by decide), ?_⟩
  rw [← Nat.and_two_pow_sub_one_eq_mod _ 2, Nat.and_assoc]
  simp

/-- The production's clamped limbs meet `Clamped`. -/
theorem clamped (x y : UInt64) : Clamped (x &&& 0x0ffffffc0fffffff) (y &&& 0x0ffffffc0ffffffc) :=
  ⟨clamp_lo x, (clamp_hi y).1, (clamp_hi y).2⟩

end P1305
end ChaChaPoly
