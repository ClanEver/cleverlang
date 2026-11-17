import Canonical
import Lazy

namespace Poseidon2

private abbrev State := Vector UInt64 12
private abbrev Ref := Except Canonical.Trap
private abbrev Raw := Except Lazy.Trap

-- Ref and Raw run the same number of rounds with different indices. The
-- relation varies with the round because the next constants are already in Raw.
theorem loopSimulation
    (ref : Nat → State → Ref (ForInStep State))
    (raw : Nat → State → Raw (ForInStep State))
    (ready : Nat → State → State → Prop)
    (i j n : Nat) (s t : State)
    (initial : ready i s t)
    (step : ∀ k a b, i ≤ k → k < i + n → ready k a b →
      ∃ a' b', ref k a = .ok (.yield a') ∧
        raw (j + (k - i)) b = .ok (.yield b') ∧ ready (k + 1) a' b') :
    ∃ a b, Canonical.loopNat i n s ref = .ok a ∧ Lazy.loopNat j n t raw = .ok b ∧
      ready (i + n) a b := by
  induction n generalizing i j s t with
  | zero => exact ⟨s, t, rfl, rfl, initial⟩
  | succ n ih =>
    obtain ⟨a, b, ha, hb, hready⟩ := step i s t (by omega) (by omega) initial
    simp only [Nat.sub_self, Nat.add_zero] at hb
    obtain ⟨a', b', ha', hb', hready'⟩ :=
      ih (i + 1) (j + 1) a b hready (fun k x y hlo hhi hr => by
        obtain ⟨x', y', hx', hy', h⟩ := step k x y (by omega) (by omega) hr
        have hIndex : j + 1 + (k - (i + 1)) = j + (k - i) := by omega
        exact ⟨x', y', hx', by simpa only [hIndex] using hy', h⟩)
    have hend : i + (n + 1) = i + 1 + n := by omega
    exact ⟨a', b',
      by rw [Canonical.loopNat, ha, Canonical.except_ok_bind]; exact ha',
      by rw [Lazy.loopNat, hb, Lazy.except_ok_bind]; exact hb',
      by simpa only [hend] using hready'⟩

#print axioms loopSimulation
end Poseidon2
