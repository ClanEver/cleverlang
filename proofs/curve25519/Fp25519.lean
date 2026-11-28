import PrimeCert

/-!
# The field F_p, p = 2^255 - 19

`F := Fin p` with core Lean's `Lean.Grind.CommRing (Fin n)`; the inverse is `x^(p-2)`, which is a
true inverse for `x ≠ 0` by Fermat's little theorem and the primality of p (`PrimeCert`). With the
`Lean.Grind.Field` instance below, `grind` decides ring and field identities in F_p.
-/

namespace C25519Prime

abbrev pp : Nat := 2 ^ 255 - 19

instance : NeZero pp := ⟨by decide⟩

/-- The field of integers modulo p = 2^255 - 19 (a `def`, so that `Fin`'s integer division does
not apply to it). -/
def F : Type := Fin pp

instance : Lean.Grind.CommRing F := inferInstanceAs (Lean.Grind.CommRing (Fin pp))
instance : Lean.Grind.IsCharP F pp := inferInstanceAs (Lean.Grind.IsCharP (Fin pp) pp)
instance : DecidableEq F := inferInstanceAs (DecidableEq (Fin pp))

/-- The canonical representative. -/
def F.val (a : F) : Nat := Fin.val (n := pp) a

/-- The residue of a natural number. -/
def F.ofNat (x : Nat) : F := Fin.ofNat pp x

theorem F.ext {a b : F} (h : a.val = b.val) : a = b := Fin.ext h
theorem F.val_lt (a : F) : a.val < pp := Fin.isLt (n := pp) a
theorem F.val_add (a b : F) : (a + b).val = (a.val + b.val) % pp := Fin.val_add (n := pp) a b
theorem F.val_mul (a b : F) : (a * b).val = a.val * b.val % pp := Fin.val_mul (n := pp) a b
theorem F.val_zero : (0 : F).val = 0 := rfl
theorem F.val_one : (1 : F).val = 1 := rfl
theorem F.val_ofNat (x : Nat) : (F.ofNat x).val = x % pp := Fin.val_ofNat pp x
theorem F.pow_zero (a : F) : a ^ 0 = 1 := Lean.Grind.Fin.pow_zero (n := pp) a
theorem F.pow_succ (a : F) (n : Nat) : a ^ (n + 1) = a ^ n * a := Lean.Grind.Fin.pow_succ (n := pp) a n

theorem F.pow_val (a : F) : ∀ n : Nat, (a ^ n).val = a.val ^ n % pp
  | 0 => by rw [F.pow_zero]; rfl
  | n + 1 => by
    rw [F.pow_succ, F.val_mul, F.pow_val a n, Nat.pow_succ, Nat.mod_mul_mod]

/-- Fermat in F: `a ≠ 0 → a^(p-1) = 1`. -/
theorem F.pow_pred (a : F) (h : a ≠ 0) : a ^ (pp - 1) = 1 := by
  apply F.ext
  rw [F.pow_val, fermat prime_p25519]
  · rfl
  · intro hd
    apply h
    apply F.ext
    have := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.mod_eq_of_lt (F.val_lt a)] at this
    exact this

instance : Inv F := ⟨fun a => a ^ (pp - 2)⟩
instance : Div F := ⟨fun a b => a * b⁻¹⟩

theorem F.inv_def (a : F) : a⁻¹ = a ^ (pp - 2) := rfl

theorem F.pow_add (a : F) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  apply F.ext; rw [F.pow_val, F.val_mul, F.pow_val, F.pow_val, Nat.pow_add, Nat.mul_mod]

theorem F.pow_mul (a : F) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  apply F.ext; rw [F.pow_val, F.pow_val, F.pow_val, Nat.pow_mul, ← Nat.pow_mod]

theorem F.zero_pow (n : Nat) (h : 0 < n) : (0 : F) ^ n = 0 := by
  apply F.ext; rw [F.pow_val, F.val_zero, Nat.zero_pow h]; rfl

theorem F.one_pow (n : Nat) : (1 : F) ^ n = 1 := by
  apply F.ext; rw [F.pow_val, F.val_one, Nat.one_pow]; rfl

theorem F.pow_one (a : F) : a ^ 1 = a := by
  rw [F.pow_succ, F.pow_zero]; apply F.ext; rw [F.val_mul, F.val_one, Nat.one_mul,
    Nat.mod_eq_of_lt (F.val_lt a)]

theorem F.mul_inv_cancel (a : F) (h : a ≠ 0) : a * a⁻¹ = 1 := by
  rw [F.inv_def]
  conv => lhs; arg 1; rw [← F.pow_one a]
  rw [← F.pow_add, show 1 + (pp - 2) = pp - 1 by decide, F.pow_pred a h]

theorem F.inv_inv (a : F) : a⁻¹⁻¹ = a := by
  by_cases h : a = 0
  · subst h; rw [F.inv_def, F.inv_def, F.zero_pow _ (by decide), F.zero_pow _ (by decide)]
  · rw [F.inv_def, F.inv_def, ← F.pow_mul,
      show (pp - 2) * (pp - 2) = (pp - 1) * (pp - 3) + 1 by decide, F.pow_add, F.pow_mul,
      F.pow_pred a h, F.one_pow, F.pow_one]
    apply F.ext; rw [F.val_mul, F.val_one, Nat.one_mul, Nat.mod_eq_of_lt (F.val_lt a)]

/-- Integer powers (negative ones through the inverse). -/
instance : HPow F Int F := ⟨fun a n => match n with
  | .ofNat k => a ^ k
  | .negSucc k => (a ^ (k + 1))⁻¹⟩

instance : Lean.Grind.Field F where
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := by intro h; have := congrArg F.val h; rw [F.val_zero, F.val_one] at this; omega
  inv_zero := F.zero_pow _ (by decide)
  mul_inv_cancel h := F.mul_inv_cancel _ h
  zpow_zero _ := rfl
  zpow_succ _ _ := rfl
  zpow_neg a n := by
    match n with
    | .ofNat 0 =>
      show (a ^ (0 : Nat) : F) = (a ^ (0 : Nat))⁻¹
      rw [F.pow_zero, F.inv_def, F.one_pow]
    | .ofNat (k + 1) => rfl
    | .negSucc k => exact (F.inv_inv _).symm

example (a b : F) (h : a ≠ 0) : a * (b / a) = b := by grind
example (x y : F) (h : x * y = 1) : y * x * x = x := by grind

end C25519Prime
