import Clever.Flow.Interp
import Clever.Backend.WasmSem
import Clever.Backend.WasmProofs.Src

/-!
# Clever.Backend.WasmProofs.Arith — Flow's operations against Wasm's

For every binary operation instruction selection maps to one Wasm instruction, the
interpreter's value (`Interp.binNat`) equals the Wasm instruction's (`IOp.eval`, `ROp.eval`)
on operands of the width, under the backend preconditions of `IR.lean`; and the four
multiplies of `WasmDirect.mulhi64` compute the high half of a 64×64-bit product.
-/

namespace Clever.Backend.Wasm.Arith

open Clever.Flow

theorem pow_pos' (k : Nat) : 0 < 2 ^ k := Nat.two_pow_pos k

/-- The high 64 bits of `a * b` from 32-bit halves. -/
theorem mulhi_halves (a b : Nat) :
    a * b / 2 ^ 64 =
      a / 2 ^ 32 * (b / 2 ^ 32) + a % 2 ^ 32 * (b / 2 ^ 32) / 2 ^ 32 +
        a / 2 ^ 32 * (b % 2 ^ 32) / 2 ^ 32 +
        (a % 2 ^ 32 * (b % 2 ^ 32) / 2 ^ 32 + a % 2 ^ 32 * (b / 2 ^ 32) % 2 ^ 32 +
          a / 2 ^ 32 * (b % 2 ^ 32) % 2 ^ 32) / 2 ^ 32 := by
  generalize ha1 : a / 2 ^ 32 = a1
  generalize ha0 : a % 2 ^ 32 = a0
  generalize hb1 : b / 2 ^ 32 = b1
  generalize hb0 : b % 2 ^ 32 = b0
  have ea : a = a1 * 2 ^ 32 + a0 := by
    have := Nat.div_add_mod a (2 ^ 32); rw [ha1, ha0] at this; omega
  have eb : b = b1 * 2 ^ 32 + b0 := by
    have := Nat.div_add_mod b (2 ^ 32); rw [hb1, hb0] at this; omega
  have hab : a * b = a1 * b1 * 2 ^ 64 + (a0 * b1 + a1 * b0) * 2 ^ 32 + a0 * b0 := by
    rw [ea, eb]
    have : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    rw [this]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    omega
  generalize hp11 : a1 * b1 = p11 at hab ⊢
  generalize hp01 : a0 * b1 = p01 at hab ⊢
  generalize hp10 : a1 * b0 = p10 at hab ⊢
  generalize hp00 : a0 * b0 = p00 at hab ⊢
  rw [hab]
  omega

/-! ## Binary operations -/

theorem toNat_decide (p : Prop) [Decidable p] : (decide p).toNat = bool (decide p) := by
  by_cases h : p <;> simp [h, bool]

end Clever.Backend.Wasm.Arith

namespace Clever.Backend.Wasm.Arith

open Clever.Flow

/-- Width `w` (32 or 64) as the Wasm integer width. -/
def iwOf (w : W) : IW := if w == .w64 then .w64 else .w32

theorem iwOf_bits {w : W} (hw : w = .w32 ∨ w = .w64) : (iwOf w).bits = w.bits := by
  rcases hw with rfl | rfl <;> rfl

theorem modulus_eq (w : W) : w.modulus = 2 ^ w.bits := rfl

/-- The Wasm operation the selector uses for a Flow binary operation (not a comparison). -/
def ibin? : BinOp → Option IOp
  | .add => some .add | .sub => some .sub | .mul => some .mul
  | .udiv => some .divU | .urem => some .remU
  | .and => some .and | .or => some .or | .xor => some .xor
  | .shl => some .shl | .lshr => some .shrU | .ashr => some .shrS
  | .rotl => some .rotl | .rotr => some .rotr
  | _ => none

theorem sval_eq (w : W) (a : Nat) (ha : a < 2 ^ w.bits) : w.sval a = sval w.bits a := by
  unfold W.sval sval
  simp only [Nat.mod_eq_of_lt ha, W.modulus]

theorem ofInt_eq (w : W) (i : Int) : w.ofInt i = ofInt w.bits i := rfl

theorem ibin_eq (op : BinOp) (o : IOp) (w : W) (a b : Nat) (ho : ibin? op = some o)
    (ha : a < 2 ^ w.bits) (hb : b < 2 ^ w.bits) (hp : Src.precond op w b) :
    o.eval w.bits a b = some (Interp.binNat op w a b) := by
  have hm : (0 : Nat) < 2 ^ w.bits := Nat.two_pow_pos _
  cases op <;> simp [ibin?] at ho <;> subst ho <;>
    simp only [IOp.eval, Interp.binNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, W.modulus] <;>
    simp only [Src.precond] at hp <;>
    first
    | rfl
    | (simp [hp]; done)
    | (simp [Nat.mod_eq_of_lt hp, Nat.not_le.mpr hp]; done)
    | (rw [sval_eq w a ha, ofInt_eq, Nat.min_eq_left (Nat.le_of_lt hp), Nat.mod_eq_of_lt hp])

/-- The Wasm comparison the selector uses for a Flow comparison. -/
def irel? : BinOp → Option ROp
  | .eq => some .eq | .ne => some .ne
  | .ult => some .ltU | .ule => some .leU | .ugt => some .gtU | .uge => some .geU
  | .slt => some .ltS | .sle => some .leS | .sgt => some .gtS | .sge => some .geS
  | _ => none

theorem bool_decide (p : Prop) [Decidable p] : bool (decide p) = (decide p).toNat := by
  by_cases h : p <;> simp [h, bool]

theorem irel_eq (op : BinOp) (o : ROp) (w : W) (a b : Nat) (ho : irel? op = some o)
    (ha : a < 2 ^ w.bits) (hb : b < 2 ^ w.bits) :
    o.eval w.bits a b = Interp.binNat op w a b := by
  cases op <;> simp [irel?] at ho <;> subst ho <;>
    simp only [ROp.eval, Interp.binNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] <;>
    first
    | (simp [bool_decide]; done)
    | (rw [sval_eq w a ha, sval_eq w b hb]; simp [bool_decide]; done)
    | (by_cases h : a = b <;> simp [h, bool])

theorem ofInt_lt (k : Nat) (i : Int) : ofInt k i < 2 ^ k := by
  unfold ofInt
  have hm : (0 : Int) < ((2 ^ k : Nat) : Int) := by have := Nat.two_pow_pos k; omega
  have h0 := Int.emod_nonneg i (Int.ne_of_gt hm)
  have h1 := Int.emod_lt_of_pos i hm
  omega

theorem ibin_lt (o : IOp) (k a b r : Nat) (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (h : o.eval k a b = some r) : r < 2 ^ k := by
  have hm : 0 < 2 ^ k := Nat.two_pow_pos k
  cases o <;> simp only [IOp.eval, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h <;>
    (repeat' split at h) <;> (try simp only [reduceCtorEq, Option.some.injEq] at h) <;>
    (try subst h)
  all_goals first
    | exact Nat.mod_lt _ hm
    | exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
    | exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha
    | exact ofInt_lt _ _
    | exact Nat.and_lt_two_pow _ hb
    | exact Nat.or_lt_two_pow ha hb
    | exact Nat.xor_lt_two_pow ha hb
    | exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) ha

theorem bool_le (b : Bool) : bool b ≤ 1 := by cases b <;> simp [bool]

theorem irel_lt (o : ROp) (k a b : Nat) (hk : 0 < k) : o.eval k a b < 2 ^ k := by
  unfold ROp.eval
  exact Nat.lt_of_le_of_lt (bool_le _) (Nat.one_lt_two_pow (by omega))

end Clever.Backend.Wasm.Arith
