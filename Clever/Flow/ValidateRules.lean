import Clever.Flow.Interp
import Clever.Flow.Facts

/-!
# Clever.Flow.ValidateRules — the arithmetic the translation validator relies on

The validator of `Clever/Flow/Validate.lean` evaluates the input and the output of the
optimizer symbolically and compares the results. Everything it concludes about *values* goes
through the functions of this file, and each of them is proven sound against the
interpreter's own definition of the operations (`Interp.binNat`, `Interp.notNat`,
`Interp.sextNat`) in `Clever/Flow/ValidateProofs.lean`:

* `binRng`: an interval of `binNat op w x y` from intervals of `x` and `y`
  (`binRng_sound`), and `binNat_lt`: every result is below `2^w`;
* `refineRng`: what a comparison with a constant, known true or false, says about the other
  operand (`refineRng_sound`);
* `selfOp`: `x op x` for every `x` (`selfOp_sound`);
* `cmpRel` and `relChain`: a comparison's truth as an order relation and the transitivity
  rules used on path facts (`cmpRel_sound`, `chain_sound`);
* `addConst`: the constant re-association of `add` (`addConst_sound`).

The symbolic walker that applies them is proven sound on straight-line functions
(`Clever/Flow/ValidateSound.lean`); `Validate.lean` says what is proven and what it relies
on.

These functions are deliberately written apart from the optimizer's own interval code
(`Optimize.resultRange`, `Optimize.refine`): the validator shares no code with the passes it
checks.
-/

namespace Clever.Flow.Validate

/-- A closed interval of naturals. -/
structure Rng where
  lo : Nat
  hi : Nat
  deriving Repr, BEq, Inhabited

namespace Rng

def full (w : W) : Rng := ⟨0, w.mask⟩
def exact (n : Nat) : Rng := ⟨n, n⟩
def Mem (r : Rng) (x : Nat) : Prop := r.lo ≤ x ∧ x ≤ r.hi
/-- Both intervals hold `x`: so does their intersection. -/
def meet (a b : Rng) : Rng := ⟨max a.lo b.lo, min a.hi b.hi⟩
/-- One of the intervals holds `x`: so does their hull. -/
def hull (a b : Rng) : Rng := ⟨min a.lo b.lo, max a.hi b.hi⟩

end Rng

/-- `0`, `1` or both, from what the intervals settle. -/
def truthRng (yes no : Bool) : Rng := if yes then ⟨1, 1⟩ else if no then ⟨0, 0⟩ else ⟨0, 1⟩

/-- An interval holding `binNat op w x y` whenever `x ∈ a`, `y ∈ b` and both are below
`2^w` (`binRng_sound`). Its upper bound is never above `2^w - 1`, whatever `a` and `b`
(`binRng_hi_le`): a constant it settles is a value of the width. -/
def binRng (op : BinOp) (w : W) (a b : Rng) : Rng :=
  match op with
  | .add => if a.hi + b.hi ≤ w.mask then ⟨a.lo + b.lo, a.hi + b.hi⟩ else Rng.full w
  | .sub => if b.hi ≤ a.lo then ⟨a.lo - b.hi, min (a.hi - b.lo) w.mask⟩ else Rng.full w
  | .mul => if a.hi * b.hi ≤ w.mask then ⟨a.lo * b.lo, a.hi * b.hi⟩ else Rng.full w
  | .and => ⟨0, min (min a.hi b.hi) w.mask⟩
  | .mulhiU => ⟨0, min (a.hi * b.hi / w.modulus) w.mask⟩
  | .lshr => ⟨a.lo >>> b.hi, min (a.hi >>> b.lo) w.mask⟩
  | .shl => if b.hi < w.bits && a.hi <<< b.hi ≤ w.mask then ⟨a.lo <<< b.lo, a.hi <<< b.hi⟩
      else Rng.full w
  | .udiv => if b.lo > 0 then ⟨a.lo / b.hi, min (a.hi / b.lo) w.mask⟩ else Rng.full w
  | .urem => if b.lo > 0 then ⟨0, min (min a.hi (b.hi - 1)) w.mask⟩ else Rng.full w
  | .ult => truthRng (a.hi < b.lo) (a.lo ≥ b.hi)
  | .ule => truthRng (a.hi ≤ b.lo) (a.lo > b.hi)
  | .ugt => truthRng (a.lo > b.hi) (a.hi ≤ b.lo)
  | .uge => truthRng (a.lo ≥ b.hi) (a.hi < b.lo)
  | .eq => truthRng (a.lo == a.hi && b.lo == b.hi && a.lo == b.lo) (a.hi < b.lo || b.hi < a.lo)
  | .ne => truthRng (a.hi < b.lo || b.hi < a.lo) (a.lo == a.hi && b.lo == b.hi && a.lo == b.lo)
  | .slt | .sle | .sgt | .sge => ⟨0, 1⟩
  | _ => Rng.full w

/-- `x op x` whatever `x` is (`selfOp_sound`). -/
def selfOp : BinOp → Option Nat
  | .eq | .ule | .uge | .sle | .sge => some 1
  | .ne | .ult | .ugt | .slt | .sgt | .sub | .xor => some 0
  | _ => none

/-- The comparison with the operands swapped: `x op y ↔ y (swap op) x`. -/
def swapCmp : BinOp → Option BinOp
  | .ult => some .ugt | .ugt => some .ult | .ule => some .uge | .uge => some .ule
  | .eq => some .eq | .ne => some .ne
  | _ => none

/-- What `x op n = truth` (an unsigned comparison of `x` with the constant `n`) says about
`x`, intersected with what was known (`r`). May be empty when the path is infeasible. -/
def refineRng (op : BinOp) (n : Nat) (truth : Bool) (r : Rng) : Rng :=
  match op, truth with
  | .ult, true | .uge, false => if n == 0 then r else ⟨r.lo, min r.hi (n - 1)⟩
  | .ule, true | .ugt, false => ⟨r.lo, min r.hi n⟩
  | .ugt, true | .ule, false => ⟨max r.lo (n + 1), r.hi⟩
  | .uge, true | .ult, false => ⟨max r.lo n, r.hi⟩
  | .eq, true | .ne, false => ⟨max r.lo n, min r.hi n⟩
  | .ne, true | .eq, false => if n == 0 then ⟨max r.lo 1, r.hi⟩ else r
  | _, _ => r

/-- `x op y = truth` as an order fact `x' rel y'` (`flip = true`: the operands swapped). -/
def cmpRel (op : BinOp) (truth : Bool) : Option (Rel × Bool) :=
  match op, truth with
  | .eq, true | .ne, false => some (.eq, false)
  | .ne, true | .eq, false => some (.ne, false)
  | .ult, true | .uge, false => some (.lt, false)
  | .ule, true | .ugt, false => some (.le, false)
  | .ugt, true | .ule, false => some (.lt, true)
  | .uge, true | .ult, false => some (.le, true)
  | _, _ => none

/-- The meaning of an order fact on naturals. -/
def relSem : Rel → Nat → Nat → Prop
  | .eq, x, y => x = y
  | .ne, x, y => x ≠ y
  | .lt, x, y => x < y
  | .le, x, y => x ≤ y

/-- `x r1 m ∧ m r2 y ⇒ x (chain r1 r2) y`, for the pairs that compose (`chain_sound`). -/
def relChain : Rel → Rel → Option Rel
  | .lt, .lt | .lt, .le | .le, .lt => some .lt
  | .le, .le => some .le
  | .eq, r | r, .eq => some r
  | _, _ => none

/-- `x rel y` implies `x r y` for the weaker `r` (`weaken_sound`). -/
def relImplies : Rel → Rel → Bool
  | .lt, .le | .lt, .ne => true
  | a, b => a == b

/-- `x r y` from order facts (`look a`: the facts `a r' b` known on the path, as `(r', b)`):
a fact that implies it, the symmetric fact for `=` and `≠`, or a chain through one middle
term (`holdsRelL_sound`). -/
def holdsRelL (look : Nat → List (Rel × Nat)) (r : Rel) (x y : Nat) : Bool :=
  (look x).any (fun (r', y') => y' == y && relImplies r' r) ||
  ((r == .eq || r == .ne) &&
    (look y).any fun (r', x') => x' == x && (r' == r || (r == .ne && r' == .lt))) ||
  (look x).any fun (r1, m) => (look m).any fun (r2, y') =>
    y' == y && match relChain r1 r2 with
      | some r3 => relImplies r3 r
      | none => false

/-- The order facts show that `a op b` is `truth`. -/
def cmpSide (look : Nat → List (Rel × Nat)) (op : BinOp) (a b : Nat) (truth : Bool) : Bool :=
  match cmpRel op truth with
  | some (r, flip) => if flip then holdsRelL look r b a else holdsRelL look r a b
  | none => false

/-- `a op b` (an unsigned comparison) decided from order facts (`decideCmpL_sound`). -/
def decideCmpL (look : Nat → List (Rel × Nat)) (op : BinOp) (a b : Nat) : Option Bool :=
  if cmpSide look op a b true then some true
  else if cmpSide look op a b false then some false else none

/-- `(x + c₁) + c₂ = x + ((c₁ + c₂) mod 2^w)` (`addConst_sound`). -/
def addConst (w : W) (c₁ c₂ : Nat) : Nat := (c₁ + c₂) % w.modulus

/-- `trunc` of a constant: its low `t` bits. -/
def truncNat (t : W) (n : Nat) : Nat := n % t.modulus

end Clever.Flow.Validate
