import Std

/-! Contract of addRoundConstant in poseidon2_lazy.clv. This proves the Nat model
of the word arithmetic; compiler/backend correctness is a separate obligation. -/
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

end Clever.Tests.LazyField
