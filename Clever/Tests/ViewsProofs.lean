import Clever.Flow.BitEval

/-!
# Clever.Tests.ViewsProofs — the overlap check of range views (SPEC-v2 §4.2)

Kernel-checked facts behind the rule that two range views of one root may be borrowed by
one call. The ownership checker that decides *when* the check is inserted is tested, not
proven (SPEC-v2 §4.6); these lemmas cover the check itself:

* `disjoint_no_common` / `overlap_common`: the condition `n₁ = 0 ∨ n₂ = 0 ∨ a₁ + n₁ ≤ a₂ ∨
  a₂ + n₂ ≤ a₁` holds exactly when no element index lies in both ranges, so the check traps
  on every overlap and on nothing else.
* `flowOverlap_iff`: the guard Lower emits on 64-bit words (wrapping `+`, unsigned `>`)
  computes the same answer as the exact condition, given the bounds checks of the two views
  (`a + n ≤ len < 2^64`), which run before it.
* `nested_bound`: the start of a nested view `X.sub(a, n).sub(b, m)` is `a + b` and its end
  stays within the root, so the 64-bit sum is exact.
* `records_check_iff`: the bounds check of `X.records<R>(off, n)` written without the
  product (`n > (len - off) / k`) is the check `n · k > len - off` (§4.4).

`flowOverlap` above is written by hand to look like Lower's guard. The last section states
the same facts about the code Lower actually emits (`Clever/Flow/BitEval.lean`: `lowered%`
captures it while this file is checked, `runN` evaluates it on bit vectors):

* `twoViews_tie`: for a call taking `s.sub(a₁, n₁)` and `s.sub(a₂, n₂)`, the emitted code
  traps `index out of bounds` exactly when a view leaves `s`, else `overlapping borrows`
  exactly when `ovl` holds; `ovl_iff`: `ovl` is `¬ Disjoint` on the numbers, so
  `twoViews_overlap_iff`: once the bounds checks pass, the code traps on overlap exactly
  when the views share an element.
* `recView_tie`, `recView_ok_iff`: `s.records<R>(off, n)` with a two-word `R` traps
  exactly unless `off ≤ len` and `n · 2 ≤ len − off`.

Checked by `tests/run.sh` (`lake env lean Clever/Tests/ViewsProofs.lean`).
-/

namespace Clever.Tests.ViewsProofs

/-- The exact (natural-number) condition under which the overlap check passes. -/
def Disjoint (a₁ n₁ a₂ n₂ : Nat) : Prop :=
  n₁ = 0 ∨ n₂ = 0 ∨ a₁ + n₁ ≤ a₂ ∨ a₂ + n₂ ≤ a₁

/-- Index `i` lies in the range `[a, a + n)`. -/
def InRange (a n i : Nat) : Prop := a ≤ i ∧ i < a + n

/-- If the check passes, no element is reachable through both views. -/
theorem disjoint_no_common (a₁ n₁ a₂ n₂ : Nat) (h : Disjoint a₁ n₁ a₂ n₂) :
    ∀ i, ¬ (InRange a₁ n₁ i ∧ InRange a₂ n₂ i) := by
  intro i ⟨⟨h1, h2⟩, h3, h4⟩
  unfold Disjoint at h
  omega

/-- If the check fails, some element is reachable through both views: the check never
traps on views that do not overlap. -/
theorem overlap_common (a₁ n₁ a₂ n₂ : Nat) (h : ¬ Disjoint a₁ n₁ a₂ n₂) :
    ∃ i, InRange a₁ n₁ i ∧ InRange a₂ n₂ i := by
  unfold Disjoint at h
  refine ⟨max a₁ a₂, ?_, ?_⟩ <;> simp only [InRange] <;> omega

/-- The guard of `Lower.sliceOp .disjoint`: nested tests that reach `trap overlap` only
when all four disjuncts are false, on 64-bit words with wrapping addition. -/
def flowOverlap (a₁ n₁ a₂ n₂ : UInt64) : Bool :=
  n₁ != 0 && n₂ != 0 && a₁ + n₁ > a₂ && a₂ + n₂ > a₁

theorem toNat_add_of_lt (x y : UInt64) (h : x.toNat + y.toNat < 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [UInt64.toNat_add]
  exact Nat.mod_eq_of_lt h

/-- With each view inside a root of fewer than `2^64` elements (its bounds check passed),
the 64-bit guard traps exactly when the exact condition fails. -/
theorem flowOverlap_iff (a₁ n₁ a₂ n₂ : UInt64)
    (h₁ : a₁.toNat + n₁.toNat < 2 ^ 64) (h₂ : a₂.toNat + n₂.toNat < 2 ^ 64) :
    flowOverlap a₁ n₁ a₂ n₂ = true ↔ ¬ Disjoint a₁.toNat n₁.toNat a₂.toNat n₂.toNat := by
  have e₁ := toNat_add_of_lt a₁ n₁ h₁
  have e₂ := toNat_add_of_lt a₂ n₂ h₂
  have z₁ : (n₁ != 0) = true ↔ n₁.toNat ≠ 0 := by
    simp only [bne_iff_ne, ne_eq]; rw [← UInt64.toNat_inj]; simp
  have z₂ : (n₂ != 0) = true ↔ n₂.toNat ≠ 0 := by
    simp only [bne_iff_ne, ne_eq]; rw [← UInt64.toNat_inj]; simp
  have g₁ : (a₁ + n₁ > a₂) ↔ a₂.toNat < a₁.toNat + n₁.toNat := by
    rw [← e₁]; exact UInt64.lt_iff_toNat_lt
  have g₂ : (a₂ + n₂ > a₁) ↔ a₁.toNat < a₂.toNat + n₂.toNat := by
    rw [← e₂]; exact UInt64.lt_iff_toNat_lt
  simp only [flowOverlap, Bool.and_eq_true, decide_eq_true_eq, Disjoint]
  rw [z₁, z₂, g₁, g₂]
  omega

/-- The bounds checks of `X.sub(a, n)` and of `.sub(b, m)` on it (`a + n ≤ len`,
`b + m ≤ n`) put the nested view `[a + b, a + b + m)` inside the root. -/
theorem nested_bound (len a n b m : Nat) (ho : a ≤ len ∧ n ≤ len - a)
    (hi : b ≤ n ∧ m ≤ n - b) : a + b + m ≤ len := by
  omega

/-- The bounds check of `X.records<R>(off, n)` with `k = R.SIZE / elemSize > 0` elements per
record, written without the product: `n ≤ (len - off) / k ↔ n · k ≤ len - off`. -/
theorem records_check_iff (len off n k : Nat) (hk : 0 < k) :
    n ≤ (len - off) / k ↔ n * k ≤ len - off :=
  Nat.le_div_iff_mul_le hk

/-! ## Tied to the compiler -/

section Tie
open Clever.Flow Clever.Flow.BitEval

lowered% twoViews "fun g(a: &mut Slice<U64>, b: &Slice<U64>): U64 = 0u64\nexport fun f(s: &mut Slice<U64>, a1: U64, n1: U64, a2: U64, n2: U64): U64 = g(s.sub(a1, n1), s.sub(a2, n2))"

/-- The exact overlap condition on 65-bit sums. -/
def ovl (a₁ n₁ a₂ n₂ : BitVec 64) : Bool :=
  !(n₁ == 0) && !(n₂ == 0) && (a₂.setWidth 65).ult (a₁.setWidth 65 + n₁.setWidth 65) &&
    (a₁.setWidth 65).ult (a₂.setWidth 65 + n₂.setWidth 65)

theorem twoViews_tie (len a₁ n₁ a₂ n₂ : BitVec 64) :
    (runN twoViews [0, up len, up a₁, up n₁, up a₂, up n₂]).trap =
      if len.ult a₁ || (len - a₁).ult n₁ || len.ult a₂ || (len - a₂).ult n₂ then 3
      else if ovl a₁ n₁ a₂ n₂ then 7 else 0 := by
  simp [bne_iff_ne, runN, exec, step, St.opv, St.set, binV, up, b2v, code, wb, twoViews, ovl]
  bv_decide

theorem ovl_iff (a₁ n₁ a₂ n₂ : BitVec 64) :
    ovl a₁ n₁ a₂ n₂ = true ↔ ¬ Disjoint a₁.toNat n₁.toNat a₂.toNat n₂.toNat := by
  have w (x : BitVec 64) : (x.setWidth 65).toNat = x.toNat := by
    simp only [BitVec.toNat_setWidth]; have := x.isLt; omega
  have := a₁.isLt; have := n₁.isLt; have := a₂.isLt; have := n₂.isLt
  simp only [ovl, Disjoint, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
    BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, w, ← BitVec.toNat_inj]
  have z : (0 : BitVec 64).toNat = 0 := rfl
  omega

lowered% recView "data R(val x: U64, val y: U64)\nfun g(v: &Slice<R>): U64 = 0u64\nexport fun f(s: &Slice<U64>, off: U64, n: U64): U64 = g(s.records<R>(off, n))"

theorem recView_tie (len off n : BitVec 64) :
    (runN recView [0, up len, up off, up n]).trap =
      if len.ult off || ((len - off) / 2).ult n then 3 else 0 := by
  simp [runN, exec, step, St.opv, St.set, binV, up, b2v, code, wb, recView]
  bv_decide

theorem twoViews_overlap_iff (len a₁ n₁ a₂ n₂ : BitVec 64)
    (hb : (len.ult a₁ || (len - a₁).ult n₁ || len.ult a₂ || (len - a₂).ult n₂) = false) :
    (runN twoViews [0, up len, up a₁, up n₁, up a₂, up n₂]).trap = 7 ↔
      ¬ Disjoint a₁.toNat n₁.toNat a₂.toNat n₂.toNat := by
  rw [twoViews_tie, hb, ← ovl_iff]
  cases ovl a₁ n₁ a₂ n₂ <;> decide

theorem recView_ok_iff (len off n : BitVec 64) :
    (runN recView [0, up len, up off, up n]).trap = 0 ↔
      off.toNat ≤ len.toNat ∧ n.toNat * 2 ≤ len.toNat - off.toNat := by
  rw [recView_tie]
  have := len.isLt; have := off.isLt; have := n.isLt
  by_cases h : off.toNat ≤ len.toNat
  · have hs : (len - off).toNat = len.toNat - off.toNat := by
      rw [BitVec.toNat_sub]; omega
    simp only [BitVec.ult, BitVec.toNat_udiv, hs, Bool.or_eq_true, decide_eq_true_eq]
    have : (2 : BitVec 64).toNat = 2 := rfl
    rw [this]
    constructor
    · intro e; split at e
      · simp at e
      · omega
    · intro ⟨_, e⟩; split <;> first | rfl | (exfalso; omega)
  · simp only [BitVec.ult, Bool.or_eq_true, decide_eq_true_eq]
    split
    · simp; omega
    · exfalso; omega

end Tie

end Clever.Tests.ViewsProofs
