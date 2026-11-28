import ChaChaPoly
import Lean

/-!
# Arithmetic helpers for the Poly1305 proofs

Exact `Nat` equations for the 64-bit primitives the model of `lib/crypto/chacha20poly1305.clvr`
uses in its Poly1305 code (`addCarry64`, `ctBool`, `ctSelect64`, `U64.mulWide`, 128-bit adds and
shifts), and the `gen_carry` tactic of `proofs/curve25519/X25519Tac.lean` re-targeted at this model.
-/

namespace ChaChaPoly
namespace P1305
set_option linter.unusedSimpArgs false

theorem bnat (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

theorem ac_spec (a b : UInt64) (c : Bool) :
    (addCarry64 a b c).1.toNat + 2^64 * (addCarry64 a b c).2.toNat = a.toNat + b.toNat + c.toNat := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  cases c <;> simp only [addCarry64, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, bnat, ← Bool.decide_or,
    Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ite_false, ite_true, UInt64.toNat_zero,
    UInt64.toNat_one, Nat.add_zero] <;> split <;> omega

open Lean Elab Tactic Meta in
/-- Replace an innermost `addCarry64 x y c` by a fresh pair `qN`, recording its exact carry
equation as `hqN`. -/
elab "gen_carry" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let isC (s : Expr) := s.isAppOfArity ``ChaChaPoly.addCarry64 3
  let inner (s : Expr) := isC s && s.getAppArgs.all (fun a => (a.find? isC).isNone)
  let some e := t.find? inner | throwError "gen_carry: no carry step"
  let pf ← mkAppM ``ac_spec e.getAppArgs
  let es ← Term.exprToSyntax e
  let ps ← Term.exprToSyntax pf
  let lctx ← getLCtx
  let mut n := 0
  while (lctx.findFromUserName? (Name.mkSimple s!"q{n}")).isSome do n := n + 1
  let q := mkIdent (Name.mkSimple s!"q{n}")
  let hq := mkIdent (Name.mkSimple s!"hq{n}")
  evalTactic (← `(tactic| (have $hq:ident := $ps; generalize $es = $q at *)))

macro "gen_carries" : tactic => `(tactic| repeat gen_carry)

open Lean Elab Tactic Meta in
/-- Bounds of every generalized carry step `qN`: `qN.1 < 2^64`, `qN.2 ≤ 1`. -/
elab "carry_bounds" : tactic => withMainContext do
  let lctx ← getLCtx
  let mut n := 0
  while (lctx.findFromUserName? (Name.mkSimple s!"q{n}")).isSome do
    let q := mkIdent (Name.mkSimple s!"q{n}")
    evalTactic (← `(tactic| (have := UInt64.toNat_lt ($q).1; have := Bool.toNat_le ($q).2)))
    n := n + 1

theorem ctBool_toNat (c : Bool) : (ctBool c).toNat = c.toNat := by cases c <;> rfl

theorem ctsel (c : Bool) (x y : UInt64) : ctSelect64 (ctBool c) x y = if c then x else y := by
  cases c <;> simp [ctSelect64, ctBool]
  rw [UInt64.xor_comm x y, ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]

theorem mulWide_toNat (a b : UInt64) : (U64.mulWide a b).toNat = a.toNat * b.toNat := by
  simp only [U64.mulWide, BitVec.toNat_mul, BitVec.toNat_setWidth, UInt64.toNat_toBitVec]
  have ha := a.toNat_lt; have hb := b.toNat_lt
  rw [Nat.mod_eq_of_lt (a := a.toNat) (by omega), Nat.mod_eq_of_lt (a := b.toNat) (by omega)]
  apply Nat.mod_eq_of_lt
  calc a.toNat * b.toNat < 2^64 * 2^64 := Nat.mul_lt_mul'' ha hb
    _ = 2^128 := by rfl

theorem bv128_add (x y : BitVec 128) : (x + y).toNat = (x.toNat + y.toNat) % 2^128 := BitVec.toNat_add x y

theorem bv128_shr64 (x : BitVec 128) : (x >>> (64#128)).toNat = x.toNat / 2^64 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem bv128_lo (x : BitVec 128) : (UInt64.ofBitVec (x.setWidth 64)).toNat = x.toNat % 2^64 := by
  simp [BitVec.toNat_setWidth]

theorem u64_to128 (x : UInt64) : (x.toBitVec.setWidth 128).toNat = x.toNat := by
  simp only [BitVec.toNat_setWidth, UInt64.toNat_toBitVec]
  have := x.toNat_lt; omega

theorem shr2 (x : UInt64) : (x >>> 2).toNat = x.toNat / 4 := by
  rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]

theorem and3 (x : UInt64) : (x &&& 3).toNat = x.toNat % 4 := by
  rw [UInt64.toNat_and]; simp only [UInt64.reduceToNat]
  exact Nat.and_two_pow_sub_one_eq_mod _ 2

theorem andNot3_eq (x : UInt64) : x &&& ~~~(3 : UInt64) = (x >>> 2) <<< 2 := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h2 : (2 : UInt64).toBitVec % 64 = 2#64 := rfl
  have h3 : (3 : UInt64).toBitVec = 3#64 := rfl
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_not, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_shiftRight, h2, h3, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and, BitVec.toNat_ofNat, BitVec.getLsbD_ofNat]
  rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | h
  · simp
  · simp only [Bool.not_true, show Nat.testBit 3 1 = true by decide]; simp
  · have : Nat.testBit 3 i = false := by
      apply Nat.testBit_lt_two_pow
      calc 3 < 2^2 := by decide
        _ ≤ 2^i := Nat.pow_le_pow_right (by decide) h
    simp only [this, show ¬ i < 2 by omega, show 2 + (i - 2) = i by omega, decide_false]
    simp

theorem andNot3 (x : UInt64) : (x &&& ~~~(3 : UInt64)).toNat = x.toNat - x.toNat % 4 := by
  rw [andNot3_eq, UInt64.toNat_shiftLeft, shr2]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq]
  have := x.toNat_lt; omega

end P1305
end ChaChaPoly
