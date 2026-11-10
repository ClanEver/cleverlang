module

-- SPEC-v3 §8.1, PK2: the Lean module system as the opacity mechanism. A dependency's
-- package would be this module: `f` is opaque to importers (its body is not exported),
-- `g` is `transparent fun` (`@[expose]`), and `f_spec` is a law proven here, where the
-- body is visible. tests/packages/opacity/check.sh tries every tactic of §8.1 from an
-- importing module.

public section

def f (x : Nat) : Nat := x + 1

@[expose] def g (x : Nat) : Nat := x + 1

theorem f_spec (x : Nat) : f x = x + 1 := by simp [f]

end
