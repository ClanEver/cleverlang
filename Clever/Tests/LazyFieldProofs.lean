import Std

/-! Contracts of the word-level field operations in poseidon2_lazy.clv, stated on Nat models
that mirror the source line by line (`+%` is `+` mod 2^64, `(c).toU64() *% EPSILON` is
`if c then E else 0`, `-% x` is `+ (2^64 - x)` mod 2^64, `>> 32` and `& EPSILON` are division
and remainder by 2^32):
* `addRound_correct`: addRoundConstant a b ≡ a + b (mod P) for a < 2^64, b < P;
* `reduceRaw_correct`: reduceRaw lo hi ≡ lo + 2^64·hi (mod P) for any two words;
* `mulRaw_correct`, `addRaw_correct`: ≡ a·b and a + b (mod P) for any two words;
* `exp7Raw_correct`: exp7Raw x ≡ x^7 (mod P) for any word;
* `canon_correct`: canon x = x mod P for any word.
The models are hand-written, not extracted from the compiler. The same facts are also stated
as `law`s in examples/poseidon2_lazy.clv, where they are proved against the model that
`clever lean` emits for the real source (proofs/check.sh); this file is the readable Nat
version. Compiler/backend correctness is a separate obligation (differential tests). -/
set_option maxRecDepth 2048
namespace Clever.Tests.LazyField

def B : Nat := 18446744073709551616
def P : Nat := 18446744069414584321
def E : Nat := 4294967295

def addRound (a b : Nat) : Nat :=
  let s := (a + b) % B
  (s + if s < a then E else 0) % B

private theorem sub_sum_bound (a b m word : Nat) (ha : a < word) (hb : b ≤ m) :
    a + b - m < word := by omega

theorem addRound_correct (a b : Nat) (ha : a < B) (hb : b < P) :
    addRound a b % P = (a + b) % P := by
  by_cases h : a + b < B
  · have hn : ¬a + b < a := by omega
    simp only [addRound, Nat.mod_eq_of_lt h, hn, ↓reduceIte, Nat.add_zero]
  · have hge : B ≤ a + b := by omega
    have hsmall : a + b - B < B := by unfold B P at *; omega
    have hs : (a + b) % B = a + b - B := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsmall]
    have hc : a + b - B < a := by unfold B P at *; omega
    have he : a + b - B + E = a + b - P := by unfold B E P at *; omega
    have hr : a + b - P < B := sub_sum_bound a b P B ha (Nat.le_of_lt hb)
    have hp : P ≤ a + b := Nat.le_trans (by decide : P ≤ B) hge
    simp only [addRound, hs, hc, ↓reduceIte, he, Nat.mod_eq_of_lt hr]
    exact (Nat.mod_eq_sub_mod hp).symm

def reduceRaw (lo hi : Nat) : Nat :=
  let hiHi := hi / 4294967296
  let hiLo := hi % 4294967296
  let t0 := (lo + (B - hiHi)) % B
  let t := (t0 + (B - (if lo < hiHi then E else 0))) % B
  let t1 := (hiLo * E) % B
  let t2 := (t + t1) % B
  (t2 + if t2 < t1 then E else 0) % B

private theorem step_mod (X Y k : Nat) (h : Y = X + 18446744069414584321 * k) :
    X % 18446744069414584321 = Y % 18446744069414584321 := by
  rw [h, Nat.add_mul_mod_self_left]

theorem reduceRaw_correct (lo hi : Nat) (hl : lo < B) (hh : hi < B) :
    reduceRaw lo hi % P = (lo + B * hi) % P := by
  have hr : hi % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  have hd := Nat.div_add_mod hi 4294967296
  unfold reduceRaw
  simp only []
  generalize hi / 4294967296 = q at *
  generalize hi % 4294967296 = r at *
  subst hd
  unfold B E P at *
  have hq : q < 4294967296 := by omega
  have ht1 : r * 4294967295 % 18446744073709551616 = r * 4294967295 := Nat.mod_eq_of_lt (by omega)
  rw [ht1]
  by_cases hb : lo < q
  · have ht : ((lo + (18446744073709551616 - q)) % 18446744073709551616 +
        (18446744073709551616 - 4294967295)) % 18446744073709551616
        = lo + 18446744073709551616 - q - 4294967295 := by omega
    simp only [hb, ↓reduceIte]; rw [ht]
    by_cases hc : lo + 18446744073709551616 - q - 4294967295 + r * 4294967295 < 18446744073709551616
    · rw [Nat.mod_eq_of_lt hc, ite_eq_right (show ¬_ by omega), Nat.add_zero, Nat.mod_eq_of_lt hc]
      exact step_mod _ _ (q * 4294967297 + r - 1) (by omega)
    · have h2 : (lo + 18446744073709551616 - q - 4294967295 + r * 4294967295) % 18446744073709551616
          = lo + 18446744073709551616 - q - 4294967295 + r * 4294967295 - 18446744073709551616 := by omega
      rw [h2, ite_eq_left (by omega)]
      have h3 : (lo + 18446744073709551616 - q - 4294967295 + r * 4294967295 - 18446744073709551616
          + 4294967295) % 18446744073709551616
          = lo + 18446744073709551616 - q - 4294967295 + r * 4294967295 - 18446744073709551616
          + 4294967295 := Nat.mod_eq_of_lt (by omega)
      rw [h3]
      exact step_mod _ _ (q * 4294967297 + r) (by omega)
  · have ht : ((lo + (18446744073709551616 - q)) % 18446744073709551616 +
        (18446744073709551616 - 0)) % 18446744073709551616 = lo - q := by omega
    simp only [hb, ↓reduceIte]; rw [ht]
    by_cases hc : lo - q + r * 4294967295 < 18446744073709551616
    · rw [Nat.mod_eq_of_lt hc, ite_eq_right (show ¬_ by omega), Nat.add_zero, Nat.mod_eq_of_lt hc]
      exact step_mod _ _ (q * 4294967297 + r) (by omega)
    · have h2 : (lo - q + r * 4294967295) % 18446744073709551616
          = lo - q + r * 4294967295 - 18446744073709551616 := by omega
      rw [h2, ite_eq_left (by omega)]
      have h3 : (lo - q + r * 4294967295 - 18446744073709551616 + 4294967295) % 18446744073709551616
          = lo - q + r * 4294967295 - 18446744073709551616 + 4294967295 := Nat.mod_eq_of_lt (by omega)
      rw [h3]
      exact step_mod _ _ (q * 4294967297 + r + 1) (by omega)

def mulRaw (a b : Nat) : Nat := reduceRaw (a * b % B) (a * b / B)

theorem mulRaw_correct (a b : Nat) (ha : a < B) (hb : b < B) :
    mulRaw a b % P = a * b % P := by
  have hab : a * b < B * B := Nat.mul_lt_mul'' ha hb
  have hhi : a * b / B < B := Nat.div_lt_of_lt_mul hab
  have hlo : a * b % B < B := Nat.mod_lt _ (by decide)
  unfold mulRaw
  rw [reduceRaw_correct _ _ hlo hhi, Nat.mod_add_div]

def addRaw (a b : Nat) : Nat :=
  let s := (a + b) % B
  let t := (s + (if s < a then E else 0)) % B
  (t + if t < s then E else 0) % B

theorem addRaw_correct (a b : Nat) (ha : a < B) (hb : b < B) :
    addRaw a b % P = (a + b) % P := by
  unfold addRaw B E P at *
  simp only []
  by_cases h1 : a + b < 18446744073709551616
  · have hs : (a + b) % 18446744073709551616 = a + b := Nat.mod_eq_of_lt h1
    rw [hs, ite_eq_right (show ¬_ by omega), Nat.add_zero, Nat.mod_eq_of_lt h1,
      ite_eq_right (show ¬_ by omega), Nat.add_zero, Nat.mod_eq_of_lt h1]
  · have hs : (a + b) % 18446744073709551616 = a + b - 18446744073709551616 := by omega
    rw [hs, ite_eq_left (show _ by omega)]
    by_cases h2 : a + b - 18446744073709551616 + 4294967295 < 18446744073709551616
    · rw [Nat.mod_eq_of_lt h2, ite_eq_right (show ¬_ by omega), Nat.add_zero, Nat.mod_eq_of_lt h2]
      exact step_mod _ _ 1 (by omega)
    · have ht : (a + b - 18446744073709551616 + 4294967295) % 18446744073709551616
          = a + b - 18446744073709551616 + 4294967295 - 18446744073709551616 := by omega
      rw [ht, ite_eq_left (show _ by omega)]
      have hu : a + b - 18446744073709551616 + 4294967295 - 18446744073709551616 + 4294967295
          < 18446744073709551616 := by omega
      rw [Nat.mod_eq_of_lt hu]
      exact step_mod _ _ 2 (by omega)

theorem reduceRaw_lt (lo hi : Nat) : reduceRaw lo hi < B := by
  unfold reduceRaw; exact Nat.mod_lt _ (by decide)

def exp7Raw (x : Nat) : Nat :=
  let x2 := mulRaw x x
  let x3 := mulRaw x2 x
  let x4 := mulRaw x2 x2
  mulRaw x3 x4

/-- `exp7Raw x ≡ x^7 (mod P)` for every word `x`. -/
theorem exp7Raw_correct (x : Nat) (hx : x < B) : exp7Raw x % P = x ^ 7 % P := by
  have h2 : mulRaw x x < B := reduceRaw_lt _ _
  have h3 : mulRaw (mulRaw x x) x < B := reduceRaw_lt _ _
  have h4 : mulRaw (mulRaw x x) (mulRaw x x) < B := reduceRaw_lt _ _
  have e2 := mulRaw_correct x x hx hx
  have e3 : mulRaw (mulRaw x x) x % P = x * x * x % P := by
    rw [mulRaw_correct _ _ h2 hx, ← Nat.mod_mul_mod, e2, Nat.mod_mul_mod]
  have e4 : mulRaw (mulRaw x x) (mulRaw x x) % P = (x * x) * (x * x) % P := by
    rw [mulRaw_correct _ _ h2 h2, Nat.mul_mod, e2, ← Nat.mul_mod]
  unfold exp7Raw
  simp only []
  rw [mulRaw_correct _ _ h3 h4, Nat.mul_mod, e3, e4, ← Nat.mul_mod]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]

def canon (x : Nat) : Nat := if x ≥ P then x - P else x

theorem canon_correct (x : Nat) (hx : x < B) : canon x = x % P := by
  unfold canon B P at *
  split <;> omega

end Clever.Tests.LazyField
