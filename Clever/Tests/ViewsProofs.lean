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

Build with `lake build Clever.Tests.ViewsProofs`.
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

end Clever.Tests.ViewsProofs
