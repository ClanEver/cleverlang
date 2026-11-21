import Clever.Core.Elab

/-!
# Clever.Core.RangeProofs — the range analysis that deletes trap checks is sound

Elab (invariant 7, "Check elision" in `Clever/Core/Elab.lean`) keeps an interval for every
unsigned expression (`rangeOf`) and deletes a runtime check when the intervals prove it cannot
fail. This file proves those rules against the Core evaluator `Eval` of the same file; every
proof is complete and uses no axioms beyond `propext`, `Classical.choice`, `Quot.sound`
(`proofs/range_audit.lean` checks this).

## Theorems

Operators (against `Eval.evalBin` itself, for every context and state):
* `evalBin_uint_ok`: what `evalBin op (uint w x) (uint w y)` computed when it returned an
  unsigned value (the success branch of each operator; every other operator never does).
* `evalBin_uint_lt`: that value is `< 2^w` when `x, y < 2^w`.
* `binRange_sound`: for `x ∈ a`, `y ∈ b` (below `2^w`), every unsigned result of
  `evalBin op` lies in `binRange w a b op`.
* `canElide_sound`: if `canElide w op a b`, `x ∈ a`, `y ∈ b`, then `evalBin op` returns an
  unsigned value (never traps, never fails), and `evalBin op.elide` returns exactly the same
  result: replacing `op` by `op.elide` preserves the semantics.
* `signedShift_elide_sound`: the signed elision of `mkBinary` (`shlChecked`/`ashrChecked` on a
  `sint w` operand with an unsigned amount `k ≤ r.hi < w.bits`): same two facts.

Expressions (`rangeOf`, now a total structural `def`):
* `rangeOf_sound`: in the fragment relation `EvU` (below), every value `n` of an expression
  `e` has `e.ty = uint w`, `n < 2^w` and `n ∈ rangeOf vr cv e`, provided the constants `cv`
  Elab passes agree with the evaluator's (`Eval.Ctx.consts`).
* `rangeOf_opaque`: the expressions `rangeOf` does not inspect get the full interval.
* `allowed_of_evU`: the same as `rangeOf_sound`, phrased as `Allowed`.

The invariant `RangeInv vr vars` (every variable with an interval holds a value in it):
* `RangeInv.nil`, `RangeInv.bind` (bind a variable to a value in its recorded interval),
  `RangeInv.set` (write a variable that has no interval);
* `setRangeOf_sound`: `val n = init` (`setRangeOf n init`, then `setVar n v` with `v` the value
  of `init`) keeps the invariant;
* `forRange_sound`, `forRange_bind_sound`: every iteration value `lo ≤ i < hi` of a `for`
  loop whose bounds lie in `rl`, `rh` lies in `⟨min rl.lo (rh.hi - 1), rh.hi - 1⟩`, the
  interval Elab records, so each iteration keeps the invariant;
* `lanesFor_bind_sound`: the copy for lane `k` of `lanes for` binds `k` and records `⟨k, k⟩`.

The other checks:
* `index_elide_sound` (`needCheck`): `k ≤ r.hi < len` and an array value of length `len` give
  `xs[k]? = some _`, so neither the `outOfBounds` trap nor the elided-check error is reached.
* `sub_elide_sound` (`elabSub`): `o ≤ ro.hi`, `n ≤ rn.hi`, `ro.hi + rn.hi ≤ len` exclude the
  `Place.sub` check `off > len || n > len - off`.
* `records_elide_sound` (`elabRecords`): `ro.hi + rn.hi * k ≤ len` and `0 < k` exclude the
  `Place.records` check `off > len || n > (len - off) / k`; `records_elide_needs_pos_k` shows
  `0 < k` is needed (Elab guarantees it: a plain record has at least one byte and its size is
  a multiple of the element size).
* `access_elide_sound` (`loadLe`/`storeLe`, vector `load`/`store`): `ro.hi + need ≤ len`
  excludes the check `off > len || need > len - off`.

The Elab functions themselves (they are plain `def`s in the pure monad `ElabM`):
* `needCheck_eq`: `needCheck idx len` is `!((rangeOf vr cv idx).hi < len)` for the current
  intervals and constants, and leaves the state unchanged.
* `mkBinary_eq`: `mkBinary` builds `mkBinarySpec` of the current intervals and constants.
* `mkBinary_sound`: the node `mkBinary` builds carries either the unelided operator `ref`
  (`op`, or `op.toSigned` for a signed operand) or an operator that, on every pair of operand
  values the analysis allows (`Allowed`; unsigned right operand), returns the same result as
  `ref`, in every context and state, while `ref` does not trap.

## The fragment relation

`Eval.evalE` is `partial`, so its cases cannot be unfolded in proofs. `EvU vr consts e n`
restates, for the expressions `rangeOf` inspects, the case of `evalE` that computes them, using
the evaluator's own functions and formulas (`evalBin`, `w.maxVal - x`, `w.wrap n`, `getVar`,
`getConst`), and gives every other expression of type `uint w` (`Opaque`) an arbitrary value
`< 2^w`. A Bool operand (`if` condition, `boolToUInt`) is a literal's value, or either Bool
(`EvB`). Core's typing invariants are premises of the rules: an expression of type `uint w`
evaluates to a `uint w` value (the same width as its operands for `binary`, `bnot`, the taken
branch of `ite` and a `block`'s result), every literal, constant and variable value is below
`2^w` (`Value`'s invariant; Elab rejects out-of-range surface literals with "integer literal
.. does not fit", and the analysis would be unsound for an out-of-range literal, which it
would give the full interval), and a `zext` widens (`w'.bits ≤ w.bits`, as Elab's conversions
and `elabAmount` build it).

## What is not proven here (the trusted links)

* That `Eval.evalE` agrees with `EvU` on the fragment (it is `partial`; the rules transcribe
  its cases), and that Core is well typed in the sense above.
* That the evaluator's variables satisfy `RangeInv vr vars` at every read of a variable with
  an interval (`EvU.var`'s premise). The per-step facts are proven (`RangeInv.bind`,
  `RangeInv.set`, `setRangeOf_sound`, `forRange_bind_sound`, `lanesFor_bind_sound`); the
  induction over statement execution rests on Elab's discipline: it records intervals
  (`setRange`, `setRangeOf`) only for immutable bindings it has just created (`val`s, its own
  temporaries, `for`/`lanes for` variables), binder names are unique within a function (so no
  statement rebinds or assigns a name with an interval, and adding an interval for a fresh name
  does not change `rangeOf` of an expression already elaborated), and `FState.ranges` is saved
  and restored around the elaboration of other declarations.
* That the evaluator's constants are the folded constants Elab passes as `cv`.
* That an array value of type `Array<T, len>` has `len` elements, and the place/view checks
  are the ones `Place.sub`/`Place.records`/`SliceOp` document and `Lower.slicePlace` emits.
* The `for`/`lanes for` interval assignments and the view/access elisions are inlined in
  `partial` Elab code; the theorems above are about the formulas that code uses.
* That the Flow lowering and the backends implement `evalBin` (the deletion is proven sound
  against `Eval`, the reference semantics).
-/

namespace Clever.Core.RangeProofs

open Clever.Core
open Clever.Core.Elab

/-! ## The evaluator monad on concrete inputs -/

@[local simp] theorem run_pure {α} (v : α) (c : Eval.Ctx) (s : Eval.St) :
    (pure v : Eval.M α) c s = .ok (v, s) := rfl
@[local simp] theorem run_fail {α} (m : String) (c : Eval.Ctx) (s : Eval.St) :
    (Eval.fail m : Eval.M α) c s = .error (.err m) := rfl
@[local simp] theorem run_fail_bind {α β} (m : String) (f : α → Eval.M β) (c : Eval.Ctx)
    (s : Eval.St) : (Eval.fail m >>= f) c s = .error (.err m) := rfl
@[local simp] theorem run_trap {α} (m : String) (c : Eval.Ctx) (s : Eval.St) :
    (Eval.trap m : Eval.M α) c s = .error (.trap m) := rfl
@[local simp] theorem run_ite {α} (p : Prop) [Decidable p] (a b : Eval.M α) (c : Eval.Ctx)
    (s : Eval.St) : (if p then a else b) c s = if p then a c s else b c s := by
  split <;> rfl

theorem bne_self_width (w : Width) : (w != w) = false := by cases w <;> rfl

theorem modulus_pos (w : Width) : 0 < w.modulus := Nat.two_pow_pos _

theorem maxVal_eq (w : Width) : w.maxVal = w.modulus - 1 := rfl

theorem one_lt_modulus (w : Width) : 1 < w.modulus := by
  cases w <;> decide

/-- What `evalBin` computed when it returned an unsigned value on two `uint w` operands:
exactly the success branch of each operator (every other operator fails or returns a Bool). -/
theorem evalBin_uint_ok {op : BinOp} {w : Width} {x y v : Nat} {c : Eval.Ctx} {s s' : Eval.St}
    (h : Eval.evalBin op (.uint w x) (.uint w y) c s = .ok (.uint w v, s')) :
    match op with
    | .addChecked => x + y < w.modulus ∧ v = x + y
    | .subChecked => y ≤ x ∧ v = x - y
    | .mulChecked => x * y < w.modulus ∧ v = x * y
    | .addWrap => v = (x + y) % w.modulus
    | .subWrap => v = (x + w.modulus - y) % w.modulus
    | .mulWrap => v = x * y % w.modulus
    | .udivChecked | .udivNZ => y ≠ 0 ∧ v = x / y
    | .uremChecked | .uremNZ => y ≠ 0 ∧ v = x % y
    | .band => v = x &&& y
    | .bor => v = x ||| y
    | .bxor => v = x ^^^ y
    | .shlChecked | .shlInRange => y < w.bits ∧ v = (x <<< y) % w.modulus
    | .lshrChecked | .lshrInRange => y < w.bits ∧ v = x >>> y
    | _ => False := by
  cases op <;> simp [Eval.evalBin, bne_self_width] at h <;> (try split at h) <;> simp_all

/-- An unsigned result of `evalBin` on operands `< 2^w` is `< 2^w`. -/
theorem evalBin_uint_lt {op : BinOp} {w : Width} {x y v : Nat} {c : Eval.Ctx} {s s' : Eval.St}
    (hxm : x < w.modulus) (hym : y < w.modulus)
    (h : Eval.evalBin op (.uint w x) (.uint w y) c s = .ok (.uint w v, s')) :
    v < w.modulus := by
  have hm := modulus_pos w
  have hb := evalBin_uint_ok h
  cases op <;> simp only at hb
  case addChecked => omega
  case subChecked => omega
  case mulChecked => obtain ⟨h1, rfl⟩ := hb; exact h1
  case addWrap => rw [hb]; exact Nat.mod_lt _ hm
  case subWrap => rw [hb]; exact Nat.mod_lt _ hm
  case mulWrap => rw [hb]; exact Nat.mod_lt _ hm
  case udivChecked => rw [hb.2]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hxm
  case udivNZ => rw [hb.2]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hxm
  case uremChecked => rw [hb.2]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hxm
  case uremNZ => rw [hb.2]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hxm
  case band => rw [hb]; exact Nat.lt_of_le_of_lt Nat.and_le_left hxm
  case bor => rw [hb]; exact Nat.or_lt_two_pow hxm hym
  case bxor => rw [hb]; exact Nat.xor_lt_two_pow hxm hym
  case shlChecked => rw [hb.2]; exact Nat.mod_lt _ hm
  case shlInRange => rw [hb.2]; exact Nat.mod_lt _ hm
  case lshrChecked =>
    rw [hb.2, Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hxm
  case lshrInRange =>
    rw [hb.2, Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hxm

theorem two_pow_le_two_pow {i j : Nat} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j :=
  Nat.pow_le_pow_right (by decide) h

/-- **`binRange` is sound.** For operands `x ∈ a`, `y ∈ b` below `2^w`, every unsigned value
`evalBin op` returns (in any context and state) lies in `binRange w a b op`. -/
theorem binRange_sound (w : Width) (op : BinOp) (a b : Range) (x y v : Nat)
    (hx : a.lo ≤ x ∧ x ≤ a.hi) (hy : b.lo ≤ y ∧ y ≤ b.hi)
    (hxm : x < w.modulus) (hym : y < w.modulus) (c : Eval.Ctx) (s s' : Eval.St)
    (h : Eval.evalBin op (.uint w x) (.uint w y) c s = .ok (.uint w v, s')) :
    (binRange w a b op).lo ≤ v ∧ v ≤ (binRange w a b op).hi := by
  have hm := modulus_pos w
  have hmax := maxVal_eq w
  have hlt := evalBin_uint_lt hxm hym h
  have hb := evalBin_uint_ok h
  have hfull : (Range.full w).lo ≤ v ∧ v ≤ (Range.full w).hi := by
    simp only [Range.full]; omega
  cases op <;> simp only at hb <;> simp only [binRange]
  case addChecked =>
    split
    · try simp only
      omega
    · exact hfull
  case addWrap =>
    split
    · try simp only
      rw [hb, Nat.mod_eq_of_lt (by omega)]; omega
    · exact hfull
  case subChecked => split <;> (try simp only) <;> omega
  case subWrap =>
    split
    · try simp only
      have e : x + w.modulus - y = (x - y) + w.modulus := by omega
      rw [hb, e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · exact hfull
  case mulChecked =>
    split
    · try simp only
      rw [hb.2]; exact ⟨Nat.mul_le_mul hx.1 hy.1, Nat.mul_le_mul hx.2 hy.2⟩
    · exact hfull
  case mulWrap =>
    split
    · try simp only
      have h1 := Nat.mul_le_mul hx.1 hy.1
      have h2 := Nat.mul_le_mul hx.2 hy.2
      rw [hb, Nat.mod_eq_of_lt (by omega)]; exact ⟨h1, h2⟩
    · exact hfull
  case udivChecked | udivNZ =>
    obtain ⟨hy0, rfl⟩ := hb
    split
    · try simp only
      exact ⟨Nat.div_le_div hx.1 hy.2 hy0, Nat.div_le_div hx.2 hy.1 (by omega)⟩
    · try simp only
      exact ⟨Nat.zero_le _, Nat.le_trans (Nat.div_le_self _ _) hx.2⟩
  case uremChecked | uremNZ =>
    obtain ⟨hy0, rfl⟩ := hb
    have h1 := Nat.mod_le x y
    have h2 := Nat.mod_lt x (y := y) (by omega)
    try simp only
    omega
  case band =>
    rw [hb]
    have h1 := @Nat.and_le_left x y
    have h2 := @Nat.and_le_right x y
    try simp only
    omega
  case bor | bxor =>
    rw [hb]
    simp only [bitMask]
    split
    · rename_i hM
      have hM' : max a.hi b.hi = 0 := by simpa using hM
      have : x = 0 := by omega
      have : y = 0 := by omega
      subst_vars; simp
    · have hl := @Nat.lt_log2_self (max a.hi b.hi)
      have h1 : x < 2 ^ (Nat.log2 (max a.hi b.hi) + 1) := by omega
      have h2 : y < 2 ^ (Nat.log2 (max a.hi b.hi) + 1) := by omega
      first
        | have := Nat.or_lt_two_pow h1 h2; (try simp only); omega
        | have := Nat.xor_lt_two_pow h1 h2; (try simp only); omega
  case shlChecked | shlInRange =>
    obtain ⟨hyb, rfl⟩ := hb
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      try simp only
      have h1 : x <<< y ≤ a.hi <<< b.hi := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
        exact Nat.mul_le_mul hx.2 (two_pow_le_two_pow hy.2)
      have h2 : a.lo <<< b.lo ≤ x <<< y := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
        exact Nat.mul_le_mul hx.1 (two_pow_le_two_pow hy.1)
      rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨h2, h1⟩
    · exact hfull
  case lshrChecked | lshrInRange =>
    obtain ⟨hyb, rfl⟩ := hb
    simp only [Nat.shiftRight_eq_div_pow]
    have p1 := Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos y)
    have p2 := Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos b.lo)
    exact ⟨Nat.div_le_div hx.1 (two_pow_le_two_pow hy.2) p1,
      Nat.div_le_div hx.2 (two_pow_le_two_pow hy.1) p2⟩

/-- **`canElide` is sound.** When `canElide w op a b` holds and `x ∈ a`, `y ∈ b` are below
`2^w`, `evalBin op` neither traps nor fails (it returns an unsigned value, leaving the state
unchanged), and the non-trapping `op.elide` that `mkBinary` substitutes returns exactly the same
result, in every context and state. -/
theorem canElide_sound (w : Width) (op : BinOp) (a b : Range) (x y : Nat)
    (hc : canElide w op a b = true)
    (hx : a.lo ≤ x ∧ x ≤ a.hi) (hy : b.lo ≤ y ∧ y ≤ b.hi)
    (hxm : x < w.modulus) (hym : y < w.modulus) :
    ∃ v, ∀ (c : Eval.Ctx) (s : Eval.St),
      Eval.evalBin op (.uint w x) (.uint w y) c s = .ok (.uint w v, s) ∧
      Eval.evalBin op.elide (.uint w x) (.uint w y) c s = .ok (.uint w v, s) := by
  have hmax := maxVal_eq w
  have hm := modulus_pos w
  cases op <;> simp [canElide] at hc
  case addChecked =>
    have h1 : x + y < w.modulus := by omega
    exact ⟨x + y, fun c s => by
      simp [Eval.evalBin, BinOp.elide, bne_self_width, h1, Nat.mod_eq_of_lt h1]⟩
  case subChecked =>
    have h1 : y ≤ x := by omega
    have e : x + w.modulus - y = (x - y) + w.modulus := by omega
    have h2 : x - y < w.modulus := by omega
    exact ⟨x - y, fun c s => by
      simp [Eval.evalBin, BinOp.elide, bne_self_width, h1, e, Nat.mod_eq_of_lt h2]⟩
  case mulChecked =>
    have h0 := Nat.mul_le_mul hx.2 hy.2
    have h1 : x * y < w.modulus := by omega
    exact ⟨x * y, fun c s => by
      simp [Eval.evalBin, BinOp.elide, bne_self_width, h1, Nat.mod_eq_of_lt h1]⟩
  case udivChecked =>
    have h1 : y ≠ 0 := by omega
    exact ⟨x / y, fun c s => by simp [Eval.evalBin, BinOp.elide, bne_self_width, h1]⟩
  case uremChecked =>
    have h1 : y ≠ 0 := by omega
    exact ⟨x % y, fun c s => by simp [Eval.evalBin, BinOp.elide, bne_self_width, h1]⟩
  case shlChecked =>
    have h1 : y < w.bits := by omega
    exact ⟨(x <<< y) % w.modulus, fun c s => by
      simp [Eval.evalBin, BinOp.elide, bne_self_width, h1]⟩
  case lshrChecked =>
    have h1 : y < w.bits := by omega
    exact ⟨x >>> y, fun c s => by simp [Eval.evalBin, BinOp.elide, bne_self_width, h1]⟩

/-- **The signed-shift elision of `mkBinary` is sound.** For a signed operand (`op` is the
signed op `shlChecked` or `ashrChecked`) and an unsigned amount `k` in an interval `r` with
`r.hi < w.bits`, `evalBin op` neither traps nor fails and `op.elide` returns the same result. -/
theorem signedShift_elide_sound (op : BinOp) (hop : op = .shlChecked ∨ op = .ashrChecked)
    (w w' : Width) (x k : Nat) (r : Range) (hk : k ≤ r.hi) (hr : r.hi < w.bits) :
    ∃ v, ∀ (c : Eval.Ctx) (s : Eval.St),
      Eval.evalBin op (.sint w x) (.uint w' k) c s = .ok (v, s) ∧
      Eval.evalBin op.elide (.sint w x) (.uint w' k) c s = .ok (v, s) := by
  have h1 : k < w.bits := by omega
  rcases hop with rfl | rfl
  · exact ⟨.sint w ((x <<< k) % w.modulus), fun c s => by
      simp [Eval.evalBin, BinOp.elide, h1]⟩
  · exact ⟨.sint w (w.ofInt (w.sval x >>> k) % w.modulus), fun c s => by
      simp [Eval.evalBin, BinOp.elide, h1]⟩

/-! ## The fragment of `Eval.evalE` that `rangeOf` inspects -/

/-- The invariant Elab's interval list `vr` (`FState.ranges`) states about the evaluator's
variables `vars` (`Eval.St.vars`): every variable that has an interval and holds an unsigned
value holds one inside its interval. -/
def RangeInv (vr : List (String × Range)) (vars : List (String × Value)) : Prop :=
  ∀ (n : String) (r : Range) (w : Width) (v : Nat),
    vr.lookup n = some r → vars.lookup n = some (.uint w v) → r.lo ≤ v ∧ v ≤ r.hi

/-- The expressions `rangeOf` does not look into: it gives them the full interval of their
type. -/
def Opaque : Expr → Prop
  | .lit .. | .const .. | .unary _ .bnot _ | .binary .. | .ite .. | .block .. => False
  | .var _ _ .own => False
  | .cast _ .zext a | .cast _ .trunc a => a.ty.isUInt = false
  | .cast _ .boolToUInt _ => False
  | _ => True

/-- A Bool-valued expression (the condition of an `if`, the operand of `boolToUInt`)
evaluates to `b`: a literal to its value (`evalE (.boolLit _ b) = .bool b`), any other
expression to either Bool. -/
inductive EvB : Expr → Bool → Prop
  | lit (t : Ty) (b : Bool) : EvB (.boolLit t b) b
  | other (e : Expr) (b : Bool) : (∀ t b', e ≠ .boolLit t b') → EvB e b

/-- `EvU vr consts e n`: the expression `e : uint w` evaluates to `Value.uint w n`, in the
fragment `rangeOf` inspects. Each rule is the corresponding case of `Eval.evalE`, with Core's
typing invariants (an expression of type `uint w` produces a `uint w` value below `2^w`; a
`zext` widens) as premises:
* `lit`: `evalE (.lit (.uint w) n) = .uint w n` (Core invariant: `n < 2^w`).
* `const`: `getConst c`, the value of `c` in `consts` (`Eval.Ctx.consts`).
* `var`: `getVar x`, read in a variable list `vars` that satisfies `RangeInv vr vars` (the
  evaluator's variables at the moment of the read).
* `zext` keeps `n`, `trunc` is `w.wrap n`, `boolToUInt` is `0`/`1` (the `.cast` case).
* `bnot`: `w.maxVal - x` (the `.unary .bnot` case on an unsigned value).
* `binary`: `evalBin op x y` returning an unsigned value (the generic `.binary` case; `and`/`or`
  are never unsigned).
* `iteT`/`iteF`: the branch the condition selects. `block`: the value of its result
  expression (its statements only change the variables, see `var`).
* `opaqueExpr`: every expression `rangeOf` does not inspect produces some value below `2^w`. -/
inductive EvU (vr : List (String × Range)) (consts : List (String × Value)) : Expr → Nat → Prop
  | lit {w : Width} {n : Nat} : n < w.modulus → EvU vr consts (.lit (.uint w) n) n
  | const {w : Width} {c : String} {n : Nat} :
      consts.lookup c = some (.uint w n) → n < w.modulus →
      EvU vr consts (.const (.uint w) c) n
  | var {w : Width} {x : String} {n : Nat} (vars : List (String × Value)) :
      RangeInv vr vars → vars.lookup x = some (.uint w n) → n < w.modulus →
      EvU vr consts (.var (.uint w) x .own) n
  | zext {w w' : Width} {a : Expr} {n : Nat} :
      a.ty = .uint w' → w'.bits ≤ w.bits → EvU vr consts a n →
      EvU vr consts (.cast (.uint w) .zext a) n
  | trunc {w w' : Width} {a : Expr} {n : Nat} :
      a.ty = .uint w' → EvU vr consts a n →
      EvU vr consts (.cast (.uint w) .trunc a) (w.wrap n)
  | boolToUInt {w : Width} {a : Expr} {b : Bool} :
      EvB a b → EvU vr consts (.cast (.uint w) .boolToUInt a) (if b then 1 else 0)
  | bnot {w : Width} {a : Expr} {x : Nat} :
      a.ty = .uint w → EvU vr consts a x →
      EvU vr consts (.unary (.uint w) .bnot a) (w.maxVal - x)
  | binary {w : Width} {p : Pos} {op : BinOp} {a b : Expr} {x y v : Nat}
      (c : Eval.Ctx) (s s' : Eval.St) :
      a.ty = .uint w → b.ty = .uint w → EvU vr consts a x → EvU vr consts b y →
      Eval.evalBin op (.uint w x) (.uint w y) c s = .ok (.uint w v, s') →
      EvU vr consts (.binary (.uint w) p op a b) v
  | iteT {w : Width} {cnd a b : Expr} {n : Nat} :
      EvB cnd true → a.ty = .uint w → EvU vr consts a n →
      EvU vr consts (.ite (.uint w) cnd a b) n
  | iteF {w : Width} {cnd a b : Expr} {n : Nat} :
      EvB cnd false → b.ty = .uint w → EvU vr consts b n →
      EvU vr consts (.ite (.uint w) cnd a b) n
  | block {w : Width} {ss : List Stmt} {r : Expr} {n : Nat} :
      r.ty = .uint w → EvU vr consts r n → EvU vr consts (.block (.uint w) ss r) n
  | opaqueExpr {w : Width} {e : Expr} {n : Nat} :
      Opaque e → e.ty = .uint w → n < w.modulus → EvU vr consts e n

theorem norm_mem {w : Width} {r : Range} {n : Nat} (hn : n < w.modulus)
    (hr : r.lo ≤ r.hi ∧ r.hi ≤ w.maxVal → r.lo ≤ n ∧ n ≤ r.hi) :
    (if r.lo ≤ r.hi && r.hi ≤ w.maxVal then r else Range.full w).lo ≤ n ∧
      n ≤ (if r.lo ≤ r.hi && r.hi ≤ w.maxVal then r else Range.full w).hi := by
  have hmax := maxVal_eq w
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hr hc
  · simp only [Range.full]; omega

theorem ty_cast (t : Ty) (k : CastKind) (a : Expr) : (Expr.cast t k a).ty = t := rfl

/-- `rangeOf` gives an `Opaque` expression of type `uint w` the full interval. -/
theorem rangeOf_opaque {vr : List (String × Range)} {cv : List (String × Value)} {e : Expr}
    {w : Width} (hop : Opaque e) (hty : e.ty = .uint w) : rangeOf vr cv e = Range.full w := by
  cases e with
  | var t x m =>
    cases m <;> simp_all [Opaque, Expr.ty] <;> rw [rangeOf] <;> simp [Expr.ty, Ty.width?]
  | cast t k a =>
    cases k <;> simp_all [Opaque, Expr.ty] <;> rw [rangeOf] <;> simp_all [Expr.ty, Ty.width?]
  | unary t op a =>
    cases op <;> simp_all [Opaque, Expr.ty] <;> rw [rangeOf] <;> simp [Expr.ty, Ty.width?]
  | _ => simp_all [Opaque, Expr.ty] <;> rw [rangeOf] <;> simp [Expr.ty, Ty.width?]

/-- **`rangeOf` is sound.** If the unsigned expression `e` evaluates to `n` (in the fragment
relation `EvU`, whose variable reads happen in variable lists satisfying `RangeInv vr`), and
the folded constants `cv` Elab passes agree with the evaluator's constants `consts`, then `e`
has a type `uint w`, `n < 2^w`, and `n` lies in `rangeOf vr cv e`. -/
theorem rangeOf_sound {vr : List (String × Range)} {cv consts : List (String × Value)}
    (hcv : ∀ c v, consts.lookup c = some v → cv.lookup c = some v)
    {e : Expr} {n : Nat} (h : EvU vr consts e n) :
    ∃ w, e.ty = .uint w ∧ n < w.modulus ∧
      (rangeOf vr cv e).lo ≤ n ∧ n ≤ (rangeOf vr cv e).hi := by
  induction h with
  | @lit w n hn =>
    refine ⟨w, rfl, hn, ?_⟩
    rw [rangeOf]; simp only [Expr.ty, Ty.width?]
    exact norm_mem hn (fun _ => by simp [Range.exact])
  | @const w c n hc hn =>
    refine ⟨w, rfl, hn, ?_⟩
    rw [rangeOf]; simp only [Expr.ty, Ty.width?, hcv _ _ hc]
    exact norm_mem hn (fun _ => by simp [Range.exact])
  | @var w x n vars hinv hx hn =>
    refine ⟨w, rfl, hn, ?_⟩
    rw [rangeOf]; simp only [Expr.ty, Ty.width?]
    refine norm_mem hn (fun _ => ?_)
    cases hr : vr.lookup x with
    | none => have := maxVal_eq w; simp only [Option.getD, Range.full]; omega
    | some r => simpa using hinv x r w n hr hx
  | @zext w w' a n ha hle _ ih =>
    obtain ⟨w'', hty, hn, ih⟩ := ih
    rw [ha] at hty; cases hty
    have hmod : w'.modulus ≤ w.modulus := two_pow_le_two_pow hle
    refine ⟨w, rfl, by omega, ?_⟩
    rw [rangeOf]; simp only [ty_cast, Ty.width?]; simp only [ha, Ty.isUInt, ite_true]
    exact norm_mem (by omega) (fun _ => ih)
  | @trunc w w' a n ha _ ih =>
    obtain ⟨w'', hty, hn, ih⟩ := ih
    have hm := modulus_pos w
    have hmax := maxVal_eq w
    refine ⟨w, rfl, Nat.mod_lt _ hm, ?_⟩
    rw [rangeOf]; simp only [ty_cast, Ty.width?]; simp only [ha, Ty.isUInt, ite_true]
    refine norm_mem (Nat.mod_lt _ hm) (fun _ => ?_)
    split
    · rw [Width.wrap, Nat.mod_eq_of_lt (by omega)]; exact ih
    · have := Nat.mod_lt n hm; simp only [Range.full, Width.wrap]; omega
  | @boolToUInt w a b hb =>
    have h1 := one_lt_modulus w
    have hv : (if b then 1 else 0) < w.modulus := by split <;> omega
    refine ⟨w, rfl, hv, ?_⟩
    rw [rangeOf]; simp only [Expr.ty, Ty.width?]
    refine norm_mem hv (fun _ => ?_)
    cases hb with
    | lit t b => simp [Range.exact]
    | other e b hne =>
      split
      · rename_i t b' _; exact absurd rfl (hne t b')
      · cases b <;> simp
  | @bnot w a x ha _ ih =>
    obtain ⟨w', hty, hx, ih⟩ := ih
    rw [ha] at hty; cases hty
    have hmax := maxVal_eq w
    have hv : w.maxVal - x < w.modulus := by have := modulus_pos w; omega
    refine ⟨w, rfl, hv, ?_⟩
    rw [rangeOf]; simp only [Expr.ty, Ty.width?]
    refine norm_mem (r := ⟨w.maxVal - (rangeOf vr cv a).hi, w.maxVal - (rangeOf vr cv a).lo⟩)
      hv (fun _ => ?_)
    simp only; omega
  | @binary w p op a b x y v c s s' ha hb _ _ hev iha ihb =>
    obtain ⟨wa, hta, hx, iha⟩ := iha
    obtain ⟨wb, htb, hy, ihb⟩ := ihb
    rw [ha] at hta; cases hta; rw [hb] at htb; cases htb
    have hv := evalBin_uint_lt hx hy hev
    refine ⟨w, rfl, hv, ?_⟩
    rw [rangeOf]; simp only [Expr.ty, Ty.width?]
    exact norm_mem hv (fun _ => binRange_sound w op _ _ x y v iha ihb hx hy c s s' hev)
  | @iteT w cnd a b n _ ha _ ih =>
    obtain ⟨w', hty, hn, ih⟩ := ih
    rw [ha] at hty; cases hty
    refine ⟨w, rfl, hn, ?_⟩
    rw [rangeOf]; simp only [Expr.ty, Ty.width?]
    refine norm_mem hn (fun _ => ?_)
    simp only [Range.union]; omega
  | @iteF w cnd a b n _ hb _ ih =>
    obtain ⟨w', hty, hn, ih⟩ := ih
    rw [hb] at hty; cases hty
    refine ⟨w, rfl, hn, ?_⟩
    rw [rangeOf]; simp only [Expr.ty, Ty.width?]
    refine norm_mem hn (fun _ => ?_)
    simp only [Range.union]; omega
  | @block w ss r n hr _ ih =>
    obtain ⟨w', hty, hn, ih⟩ := ih
    rw [hr] at hty; cases hty
    refine ⟨w, rfl, hn, ?_⟩
    rw [rangeOf]; simp only [Expr.ty, Ty.width?]
    exact norm_mem hn (fun _ => ih)
  | @opaqueExpr w e n hop hty hn =>
    refine ⟨w, hty, hn, ?_⟩
    rw [rangeOf_opaque hop hty]
    have := maxVal_eq w
    simp only [Range.full]; omega

/-! ## Keeping the invariant across bindings -/

/-- `Eval.setVar n v` on the variable list. -/
def setVars (vars : List (String × Value)) (n : String) (v : Value) : List (String × Value) :=
  (n, v) :: vars.filter (·.1 != n)

theorem setVar_run (n : String) (v : Value) (c : Eval.Ctx) (s : Eval.St) :
    Eval.setVar n v c s = .ok ((), { s with vars := setVars s.vars n v }) := rfl

theorem lookup_filter_ne (vars : List (String × Value)) {n m : String} (h : m ≠ n) :
    (vars.filter (·.1 != n)).lookup m = vars.lookup m := by
  induction vars with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k, v⟩ := p
    by_cases hk : k = n
    · subst hk
      have hmk : (m == k) = false := by simpa using h
      simp [List.filter, List.lookup, hmk, ih]
    · have hk' : (k != n) = true := by simpa using hk
      simp only [List.filter, hk', List.lookup]
      split <;> simp_all

theorem lookup_setVars_self (vars : List (String × Value)) (n : String) (v : Value) :
    (setVars vars n v).lookup n = some v := by
  simp [setVars]

theorem lookup_setVars_ne (vars : List (String × Value)) {n m : String} (v : Value)
    (h : m ≠ n) : (setVars vars n v).lookup m = vars.lookup m := by
  have hmn : (m == n) = false := by simpa using h
  simp only [setVars, List.lookup, hmn]
  exact lookup_filter_ne vars h

theorem RangeInv.nil (vars : List (String × Value)) : RangeInv [] vars := by
  intro n r w v hr; simp [List.lookup] at hr

/-- Binding `n` to a value inside `r` while recording `r` for `n` keeps the invariant (the
`.let` and `loopFor` steps of the evaluator, `setRange`/`setRangeOf` in Elab). -/
theorem RangeInv.bind {vr : List (String × Range)} {vars : List (String × Value)} {n : String}
    {r : Range} {w : Width} {v : Nat} (h : RangeInv vr vars) (hv : r.lo ≤ v ∧ v ≤ r.hi) :
    RangeInv ((n, r) :: vr) (setVars vars n (.uint w v)) := by
  intro m r' w' v' hr hm
  by_cases hmn : m = n
  · subst hmn
    rw [lookup_setVars_self] at hm
    simp [List.lookup] at hr hm
    obtain ⟨rfl, rfl⟩ := hm
    subst hr; exact hv
  · rw [lookup_setVars_ne _ _ hmn] at hm
    have hmn' : (m == n) = false := by simpa using hmn
    simp only [List.lookup, hmn'] at hr
    exact h m r' w' v' hr hm

/-- Writing a variable that has no interval (a `var` local, an `&mut` root, a temporary
without a recorded interval) keeps the invariant. -/
theorem RangeInv.set {vr : List (String × Range)} {vars : List (String × Value)} {n : String}
    (h : RangeInv vr vars) (hn : vr.lookup n = none) (v : Value) :
    RangeInv vr (setVars vars n v) := by
  intro m r w' v' hr hm
  by_cases hmn : m = n
  · subst hmn; rw [hn] at hr; cases hr
  · rw [lookup_setVars_ne _ _ hmn] at hm
    exact h m r w' v' hr hm

/-- **`setRangeOf` is sound for a `val`.** Evaluating `val n = init` (`execS (.let ..)`: the
value of `init`, then `setVar n`) from variables satisfying the invariant, with the interval
`rangeOf vr cv init` that `setRangeOf` records for `n`, gives variables satisfying the extended
invariant. -/
theorem setRangeOf_sound {vr : List (String × Range)} {cv consts : List (String × Value)}
    (hcv : ∀ c v, consts.lookup c = some v → cv.lookup c = some v)
    {vars : List (String × Value)} (h : RangeInv vr vars) {init : Expr} {v : Nat}
    (hev : EvU vr consts init v) (n : String) (w : Width) :
    RangeInv ((n, rangeOf vr cv init) :: vr) (setVars vars n (.uint w v)) := by
  obtain ⟨_, _, _, hlo, hhi⟩ := rangeOf_sound hcv hev
  exact h.bind ⟨hlo, hhi⟩

/-! ## The other elision rules -/

/-- **`for` binder interval.** Every value `i` of the loop variable of
`for (i in lo until hi)` (`lo ≤ i < hi`, the iterations of `Eval.loopFor`), where `lo` is in
the interval `rl` and `hi` in `rh` of the bounds, lies in the interval
`⟨min rl.lo (rh.hi - 1), rh.hi - 1⟩` Elab records for `i`. -/
theorem forRange_sound (rl rh : Range) (lo hi i : Nat) (hlo : rl.lo ≤ lo ∧ lo ≤ rl.hi)
    (hhi : rh.lo ≤ hi ∧ hi ≤ rh.hi) (h1 : lo ≤ i) (h2 : i < hi) :
    (⟨min rl.lo (rh.hi - 1), rh.hi - 1⟩ : Range).lo ≤ i ∧
      i ≤ (⟨min rl.lo (rh.hi - 1), rh.hi - 1⟩ : Range).hi := by
  simp only; omega

/-- Each iteration of a `for` loop keeps the invariant: `loopFor` binds the loop variable to
`.uint w i` with `lo ≤ i < hi`, Elab records `⟨min rl.lo (rh.hi - 1), rh.hi - 1⟩` for it. -/
theorem forRange_bind_sound {vr : List (String × Range)} {vars : List (String × Value)}
    (h : RangeInv vr vars) (rl rh : Range) (lo hi i : Nat) (hlo : rl.lo ≤ lo ∧ lo ≤ rl.hi)
    (hhi : rh.lo ≤ hi ∧ hi ≤ rh.hi) (h1 : lo ≤ i) (h2 : i < hi) (n : String) (w : Width) :
    RangeInv ((n, ⟨min rl.lo (rh.hi - 1), rh.hi - 1⟩) :: vr) (setVars vars n (.uint w i)) :=
  h.bind (forRange_sound rl rh lo hi i hlo hhi h1 h2)

/-- `lanes for`: lane `k` binds the loop variable to the literal `k` and records `⟨k, k⟩`. -/
theorem lanesFor_bind_sound {vr : List (String × Range)} {vars : List (String × Value)}
    (h : RangeInv vr vars) (k : Nat) (n : String) (w : Width) :
    RangeInv ((n, ⟨k, k⟩) :: vr) (setVars vars n (.uint w k)) :=
  h.bind ⟨Nat.le_refl k, Nat.le_refl k⟩

/-- **Index check elision** (`needCheck`, `a[i]` with `a : Array<T, len>`): if the index `k`
lies in an interval with `r.hi < len` and the array value has `len` elements, `xs[k]?` is
`some`, so the `none` branch of the `.index` case of `evalE`/`resolve` (the `outOfBounds`
trap when checked, the "elided bounds check failed" error when not) is unreachable. -/
theorem index_elide_sound (r : Range) (len k : Nat) (hk : k ≤ r.hi) (h : r.hi < len)
    {α : Type} (xs : List α) (hlen : xs.length = len) : ∃ v, xs[k]? = some v := by
  have hk' : k < xs.length := by omega
  exact ⟨xs[k], List.getElem?_eq_getElem hk'⟩

/-- **`sub` view check elision** (`elabSub` on an array of length `len`): with the offset
`o` and count `n` in intervals with `ro.hi + rn.hi ≤ len`, the check of `Place.sub`
(`off > len || n > len - off`, `Lower.slicePlace`) cannot fail. -/
theorem sub_elide_sound (ro rn : Range) (len o n : Nat) (ho : o ≤ ro.hi) (hn : n ≤ rn.hi)
    (h : ro.hi + rn.hi ≤ len) : ¬(o > len ∨ n > len - o) := by
  omega

/-- **`records` view check elision** (`elabRecords`, `k = R.SIZE / elemSize` elements per
record): with `ro.hi + rn.hi * k ≤ len`, the check of `Place.records`
(`off > len || n > (len - off) / k`) cannot fail. Needs `0 < k`, which Elab guarantees (a
plain record has at least one byte and its size is a multiple of the element size); with
`k = 0` the rule would be unsound (`o = 0, n = 1, len = 0`). -/
theorem records_elide_sound (ro rn : Range) (len o n k : Nat) (hk : 0 < k) (ho : o ≤ ro.hi)
    (hn : n ≤ rn.hi) (h : ro.hi + rn.hi * k ≤ len) : ¬(o > len ∨ n > (len - o) / k) := by
  have h1 : n * k ≤ rn.hi * k := Nat.mul_le_mul_right k hn
  have h2 : n ≤ (len - o) / k := (Nat.le_div_iff_mul_le hk).2 (by omega)
  omega

/-- The `k = 0` case of `records_elide_sound` is really excluded: the interval test passes
but the run-time check fails. -/
theorem records_elide_needs_pos_k :
    ∃ (ro rn : Range) (len o n : Nat), o ≤ ro.hi ∧ n ≤ rn.hi ∧ ro.hi + rn.hi * 0 ≤ len ∧
      (o > len ∨ n > (len - o) / 0) :=
  ⟨⟨0, 0⟩, ⟨1, 1⟩, 0, 0, 1, by decide⟩

/-- **Fixed-size access check elision** (`loadLe`/`storeLe` of `w.bytes` bytes, vector
`load`/`store` of `need` elements or bytes, on an array of length `len`): with
`ro.hi + need ≤ len`, the check `off > len || need > len - off` cannot fail. -/
theorem access_elide_sound (ro : Range) (len o need : Nat) (ho : o ≤ ro.hi)
    (h : ro.hi + need ≤ len) : ¬(o > len ∨ need > len - o) := by
  omega

/-! ## The Elab functions that apply the rules -/

/-- `needCheck idx len` keeps the check exactly when `rangeOf` of the index (with the current
intervals and constants) does not prove `hi < len`. -/
theorem needCheck_eq (idx : Expr) (len : Nat) (st : St) :
    needCheck idx len st =
      .ok (!((rangeOf st.f.ranges (st.consts.map fun c => (c.name, c.value)) idx).hi < len),
        st) := rfl

@[local simp] theorem elab_get_bind {α} (f : St → ElabM α) (st : St) :
    (get >>= f) st = f st st := rfl
@[local simp] theorem elab_pure {α} (a : α) (st : St) : (pure a : ElabM α) st = .ok (a, st) := rfl
@[local simp] theorem elab_ite {α} (p : Prop) [Decidable p] (a b : ElabM α) (st : St) :
    (if p then a else b) st = if p then a st else b st := by split <;> rfl

/-- What `mkBinary` builds, as a pure function of the current intervals `vr` and constants
`cv`. -/
def mkBinarySpec (vr : List (String × Range)) (cv : List (String × Value)) (p : Pos)
    (op : BinOp) (l r : Expr) : Expr :=
  let ty := if op.isComparison then Ty.bool else l.ty
  match l.ty with
  | .uint w =>
    if op.canTrap && canElide w op (rangeOf vr cv l) (rangeOf vr cv r) then
      .binary ty p op.elide l r
    else .binary ty p op l r
  | .sint w =>
    if (op.toSigned == .shlChecked || op.toSigned == .ashrChecked) &&
        decide ((rangeOf vr cv r).hi < w.bits) then
      .binary ty p op.toSigned.elide l r
    else .binary ty p op.toSigned l r
  | _ => .binary ty p op l r

/-- `mkBinary` never fails, leaves the state unchanged and builds `mkBinarySpec` of the
current intervals and constants. -/
theorem mkBinary_eq (p : Pos) (op : BinOp) (l r : Expr) (st : St) :
    mkBinary p op l r st =
      .ok (mkBinarySpec st.f.ranges (st.consts.map fun c => (c.name, c.value)) p op l r, st) := by
  unfold mkBinary mkBinarySpec
  cases hl : l.ty <;> simp [Ty.width?, rangeE] <;> split <;> (try split) <;> simp_all

/-- A value the analysis allows for the operand `e`: for `e : uint w`, a `uint w n` with
`n < 2^w` inside `rangeOf vr cv e` (what `rangeOf_sound` proves of every value of `e`); for
`e : sint w`, any `sint w n`. -/
def Allowed (vr : List (String × Range)) (cv : List (String × Value)) (e : Expr) (v : Value) :
    Prop :=
  match e.ty with
  | .uint w => ∃ n, v = .uint w n ∧ n < w.modulus ∧
      (rangeOf vr cv e).lo ≤ n ∧ n ≤ (rangeOf vr cv e).hi
  | .sint w => ∃ n, v = .sint w n
  | _ => False

/-- Every value `EvU` gives an expression is `Allowed` (a restatement of `rangeOf_sound`). -/
theorem allowed_of_evU {vr : List (String × Range)} {cv consts : List (String × Value)}
    (hcv : ∀ c v, consts.lookup c = some v → cv.lookup c = some v)
    {e : Expr} {n : Nat} (h : EvU vr consts e n) :
    ∃ w, e.ty = .uint w ∧ Allowed vr cv e (.uint w n) := by
  obtain ⟨w, hty, hn, hlo, hhi⟩ := rangeOf_sound (cv := cv) hcv h
  exact ⟨w, hty, by simp only [Allowed, hty]; exact ⟨n, rfl, hn, hlo, hhi⟩⟩

theorem width_beq (a b : Width) : (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

/-- **`mkBinary` is sound.** Let `ref` be the operator the node would carry without check
elision (`op`, or `op.toSigned` for a signed left operand). `mkBinary` builds
`.binary ty p op' l r` (and leaves the state unchanged), where either `op' = ref`, or, for every
pair of operand values the analysis allows (with the right operand unsigned, as Elab's typing
guarantees for every operator with an elidable check: the same type as `l`, or the unsigned
shift amount), `evalBin op'` and `evalBin ref` give the same result and `ref` does not trap,
in every context and state. -/
theorem mkBinary_sound (p : Pos) (op : BinOp) (l r : Expr) (st : St) :
    let vr := st.f.ranges
    let cv := st.consts.map fun c => (c.name, c.value)
    let ref := if l.ty.isSInt then op.toSigned else op
    ∃ ty op', mkBinary p op l r st = .ok (.binary ty p op' l r, st) ∧
      (op' = ref ∨
        ∀ (w' : Width) (x y : Value), r.ty = .uint w' → Allowed vr cv l x → Allowed vr cv r y →
          ∀ (c : Eval.Ctx) (s : Eval.St),
            Eval.evalBin op' x y c s = Eval.evalBin ref x y c s ∧
            ∀ m, Eval.evalBin ref x y c s ≠ .error (.trap m)) := by
  intro vr cv ref
  rw [mkBinary_eq]
  unfold mkBinarySpec
  cases hl : l.ty with
  | uint w =>
    have href : ref = op := by simp [ref, hl, Ty.isSInt]
    simp only
    split
    · rename_i hc
      refine ⟨_, op.elide, rfl, Or.inr ?_⟩
      intro w' x y hr hx hy c s
      simp only [Bool.and_eq_true] at hc
      simp only [Allowed, hl] at hx
      simp only [Allowed, hr] at hy
      obtain ⟨n1, rfl, hn1, hlo1, hhi1⟩ := hx
      obtain ⟨n2, rfl, hn2, hlo2, hhi2⟩ := hy
      rw [href]
      by_cases hw : w' = w
      · subst hw
        obtain ⟨v, hv⟩ := canElide_sound w' op _ _ n1 n2 hc.2 ⟨hlo1, hhi1⟩ ⟨hlo2, hhi2⟩ hn1 hn2
        rw [(hv c s).1, (hv c s).2]
        exact ⟨rfl, fun m h => nomatch h⟩
      · have hne : (w != w') = true := by
          simp only [bne, width_beq, Bool.not_eq_true']
          exact decide_eq_false (fun h => hw h.symm)
        simp [Eval.evalBin, hne]
    · exact ⟨_, op, rfl, Or.inl href.symm⟩
  | sint w =>
    have href : ref = op.toSigned := by simp [ref, hl, Ty.isSInt]
    simp only
    split
    · rename_i hc
      refine ⟨_, op.toSigned.elide, rfl, Or.inr ?_⟩
      intro w' x y hr hx hy c s
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hc
      simp only [Allowed, hl] at hx
      simp only [Allowed, hr] at hy
      obtain ⟨n1, rfl⟩ := hx
      obtain ⟨n2, rfl, hn2, hlo2, hhi2⟩ := hy
      rw [href]
      have hop : op.toSigned = .shlChecked ∨ op.toSigned = .ashrChecked := by
        rcases hc.1 with h | h
        · left; revert h; cases op.toSigned <;> decide
        · right; revert h; cases op.toSigned <;> decide
      obtain ⟨v, hv⟩ := signedShift_elide_sound _ hop w w' n1 n2 _ hhi2 hc.2
      rw [(hv c s).1, (hv c s).2]
      exact ⟨rfl, fun m h => nomatch h⟩
    · exact ⟨_, op.toSigned, rfl, Or.inl href.symm⟩
  | _ =>
    all_goals exact ⟨_, op, rfl, Or.inl (by simp [ref, hl, Ty.isSInt])⟩

end Clever.Core.RangeProofs
