import Edwards

/-!
# Layer C4: the constant-time scalar multiplication `edMulSecret`

`edMulSecret_valid`: for a valid curve point with tight limbs and any scalar, the 16-entry table
and every accumulator of the 64-window loop (four doublings, a constant-time table selection, an
addition) are valid curve points with tight limbs. That the result is [k]p needs the
associativity of the Edwards group law, which is not formalized here.
-/
namespace Ed25519
namespace E25519
open C25519Prime

theorem forIn_r32' {β : Type} (r : Range32) (b : β) (f : UInt32 → β → Id (ForInStep β)) :
    forIn r b f = Range32.forIn r b f := rfl
theorem forIn_r64' {β : Type} (r : Range64) (b : β) (f : UInt64 → β → Id (ForInStep β)) :
    forIn r b f = Range64.forIn r b f := rfl

/-- A valid curve point with tight limbs. -/
def ValidP (p : P3Secret) : Prop := LimP p ∧ ValidE (toEP p)

def idP : P3Secret := ⟨FE_ZERO, FE_ONE, FE_ONE, FE_ZERO⟩

theorem idP_valid : ValidP idP := by
  have h0 : fe5 FE_ZERO = 0 := by apply F.ext; decide
  have h1 : fe5 FE_ONE = 1 := by apply F.ext; decide
  refine ⟨by simp only [LimP, idP, Lim, FE_ZERO, FE_ONE]; decide, ?_, ?_, ?_⟩ <;>
    simp only [toEP, idP, h0, h1, OnCurveE]
  · intro h; have := congrArg F.val h; revert this; decide
  · grind
  · have := Lean.Grind.Field.mul_inv_cancel (show (1 : F) ≠ 0 by
      intro h; have := congrArg F.val h; revert this; decide)
    rw [Lean.Grind.Field.div_eq_mul_inv, Lean.Grind.Field.div_eq_mul_inv]; grind

theorem add_valid {p q : P3Secret} (hp : ValidP p) (hq : ValidP q) : ValidP (edAddCompleteSecret p q) :=
  let h := edAddCompleteSecret_group_law p q hp.1 hq.1 hp.2 hq.2
  ⟨h.1, h.2.1⟩

theorem edSelectP3Secret_spec (c : Bool) (p q : P3Secret) : edSelectP3Secret c p q = if c then p else q := by
  simp only [edSelectP3Secret, feSelectSecret_spec]; cases c <;> rfl

theorem foldNat_inv {β : Type} (Q : β → Prop) (F : Nat → β → β) (a : Nat) : ∀ n b,
    (∀ i b, a ≤ i → i < a + n → Q b → Q (F i b)) → Q b → Q (foldNat a n b F) := by
  intro n
  induction n generalizing a with
  | zero => intro b _ h; exact h
  | succ n ih =>
    intro b hs h
    rw [foldNat_succ]
    exact ih (a + 1) _ (fun i b h1 h2 hb => hs i b (by omega) (by omega) hb) (hs a b (by omega) (by omega) h)

/-- **Loop invariant of the constant-time scalar multiplication.** For a valid curve point `p`
with tight limbs and any scalar `k`, every table entry and every accumulator of `edMulSecret`
is a valid curve point with tight limbs; in particular so is the result. -/
theorem edMulSecret_valid (p : P3Secret) (k : Vector UInt64 4) (hp : ValidP p) :
    ValidP (edMulSecret p k) := by
  simp only [edMulSecret, Id.run, forIn_r32', forIn_r64', Range32.forIn_eq, Range64.forIn_eq]
  simp only [loopNat_yield, pure_bind, UInt32.reduceToNat, UInt64.reduceToNat, Nat.reduceSub]
  show ValidP (foldNat _ _ _ _)
  -- the table
  have htab : ∀ j, j < 16 → ValidP (idxU (foldNat 2 14 (vset (Vector.replicate 16 ⟨FE_ZERO, FE_ONE, FE_ONE, FE_ZERO⟩) 1 p)
      (fun i b => vset b (UInt32.ofNat i).toNat (edAddCompleteSecret (idxU b (UInt32.ofNat i - 1).toNat) p))) j) := by
    apply foldNat_inv (fun tab => ∀ j, j < 16 → ValidP (idxU tab j))
    · intro i b h1 h2 hb j hj
      have hi : (UInt32.ofNat i).toNat = i := by rw [UInt32.toNat_ofNat']; omega
      have hi1 : (UInt32.ofNat i - 1).toNat = i - 1 := by
        rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega), hi]; rfl
      rw [idxU_vset, hi, hi1]
      split
      · exact add_valid (hb _ (by omega)) hp
      · exact hb j hj
    · intro j hj
      rw [idxU_vset]
      split
      · exact hp
      · rw [idxU_replicate _ _ hj]; exact idP_valid
  apply foldNat_inv ValidP _ _ _ _ _ idP_valid
  · intro i b _ _ hb
    apply add_valid
    · repeat (first | exact hb | apply add_valid)
    · apply foldNat_inv ValidP
      · intro j q h1 h2 hq
        rw [edSelectP3Secret_spec]
        split
        · have : (UInt64.ofNat j).toNat = j := by rw [UInt64.toNat_ofNat']; omega
          rw [this]; exact htab j (by omega)
        · exact hq
      · exact idP_valid

end E25519
end Ed25519
