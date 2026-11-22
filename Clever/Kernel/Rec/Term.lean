import Clever.Kernel.Term

/-!
# Clever.Kernel.Rec.Term — terms over data and recursive functions, and their meaning

The word kernel (`Clever/Kernel/Term.lean`) knows `Bool` and `w`-bit words and unfolds every
call. This layer (SPEC-v3 §9.3 K1 "in full") adds what laws about data need:

* **values** that are words, Booleans, tuples and constructor applications (`Val`);
* **datatypes**, possibly recursive, declared in a signature (`Sig.datas`);
* **functions**, possibly recursive, declared in the signature and *called*, not unfolded
  (`Tm.call`).

The meaning stays a set model: a term denotes a value, a trap, or nothing yet. Recursion is
given meaning by fuel: `den S n A t` evaluates `t` with calls nested at most `n` deep and
answers `.more` when that is not enough. A claim **holds** under an assignment when some
amount of fuel evaluates it to `true` (`Holds`); more fuel never changes an answer
(`Clever/Kernel/Rec/Sem.lean`), so this is the least fixed point of the definitions.

Terms are untyped and first order. Types (`Ty`) exist to say what a law quantifies over
(`HasTy`): a law about `x : U64` claims nothing about an `x` that is a tuple. Ill-typed
operations trap, so no rule can prove anything through them.

Everything strict is one of two constructors (`op1`, `op2`); the only lazy construct is `ite`.
`a && b` is `ite a b false`, `a || b` is `ite a true b`, `assert c a` is `ite c a trap` and
`seq a b` is `snd (pair a b)`.
-/

namespace Clever.Kernel.Rec

open Clever.Kernel (BOp COp)

/-- Values. A constructor application carries its datatype `d` and constructor number `k`;
its payload is one value (a tuple for several fields, `unit` for none). -/
inductive Val where
  | bool (b : Bool)
  | bv (w : Nat) (x : BitVec w)
  | unit
  | pair (a b : Val)
  | tag (d k : Nat) (v : Val)
  deriving DecidableEq, Repr, Inhabited

/-- The size of a value (structural induction over data is induction over it). -/
def Val.size : Val → Nat
  | .bool _ | .bv _ _ | .unit => 1
  | .pair a b => a.size + b.size + 1
  | .tag _ _ v => v.size + 1

/-- Types: what a variable ranges over. -/
inductive Ty where
  | bool
  | bv (w : Nat)
  | unit
  | pair (a b : Ty)
  | data (d : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Strict operations of one operand. Each is a partial function on values (`none` = trap). -/
inductive Op1 where
  /-- Bitwise complement of a word. -/
  | not
  /-- Boolean negation. -/
  | bnot
  /-- Zero-extend or truncate to `v` bits. -/
  | cast (v : Nat)
  /-- Bits `lo .. lo+len-1`. -/
  | extract (lo len : Nat)
  | fst
  | snd
  /-- Apply constructor `k` of datatype `d` to a payload. -/
  | tag (d k : Nat)
  /-- Is this a value of constructor `k`? -/
  | isTag (k : Nat)
  /-- The payload of a value of constructor `k`; traps on another constructor. -/
  | untag (k : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Strict operations of two operands. -/
inductive Op2 where
  | bin (op : BOp)
  | cmp (op : COp)
  /-- Structural equality of two values (of any one type). -/
  | eq
  | pair
  deriving DecidableEq, Repr, Inhabited

/-- Terms. Variables are numbered; a function's body reads its one argument as variable 0. -/
inductive Tm where
  | var (i : Nat)
  | lit (v : Val)
  /-- A trap, at the type the context expects. -/
  | trap (T : Ty)
  | op1 (o : Op1) (a : Tm)
  | op2 (o : Op2) (a b : Tm)
  /-- Lazy: only the branch taken is evaluated. -/
  | ite (c a b : Tm)
  /-- Function `f` of the signature at argument `a`. -/
  | call (f : Nat) (a : Tm)
  deriving DecidableEq, Repr, Inhabited

/-- A function: argument type, result type, body over variable 0. -/
structure Fn where
  arg : Ty
  ret : Ty
  body : Tm
  deriving Repr, Inhabited, DecidableEq

/-- A signature: datatypes (each a list of constructor payload types) and functions. -/
structure Sig where
  datas : List (List Ty) := []
  fns : List Fn := []
  deriving Repr, Inhabited

/-- The result of evaluation: a value, a trap, or "not with this much fuel". -/
inductive Res where
  | ok (v : Val)
  | trap
  | more
  deriving DecidableEq, Repr, Inhabited

def Res.bind : Res → (Val → Res) → Res
  | .ok v, f => f v
  | .trap, _ => .trap
  | .more, _ => .more

def Res.ofOption : Option Val → Res
  | some v => .ok v
  | none => .trap

/-- The branch a condition's value selects (a value that is not a Boolean traps). -/
def Res.sel (x : Val) (a b : Unit → Res) : Res :=
  match x with
  | .bool true => a ()
  | .bool false => b ()
  | _ => .trap

def Op1.eval : Op1 → Val → Option Val
  | .not, .bv w x => some (.bv w (~~~x))
  | .bnot, .bool b => some (.bool (!b))
  | .cast v, .bv _ x => some (.bv v (x.setWidth v))
  | .extract lo len, .bv _ x => some (.bv len (x.extractLsb' lo len))
  | .fst, .pair a _ => some a
  | .snd, .pair _ b => some b
  | .tag d k, v => some (.tag d k v)
  | .isTag k, .tag _ j _ => some (.bool (j == k))
  | .untag k, .tag _ j v => if j = k then some v else none
  | _, _ => none

def Op2.eval : Op2 → Val → Val → Option Val
  | .bin op, .bv w x, .bv w' y =>
    if h : w' = w then some (.bv w (op.eval x (h ▸ y))) else none
  | .cmp op, .bv w x, .bv w' y =>
    if h : w' = w then some (.bool (op.eval x (h ▸ y))) else none
  | .eq, a, b => some (.bool (a == b))
  | .pair, a, b => some (.pair a b)
  | _, _, _ => none

/-- An assignment of the variables. -/
abbrev Env := Nat → Val

/-- Evaluation of a term, given what calls answer. -/
def denWith (callee : Nat → Val → Res) (A : Env) : Tm → Res
  | .var i => .ok (A i)
  | .lit v => .ok v
  | .trap _ => .trap
  | .op1 o a => (denWith callee A a).bind fun x => .ofOption (o.eval x)
  | .op2 o a b =>
    (denWith callee A a).bind fun x => (denWith callee A b).bind fun y => .ofOption (o.eval x y)
  | .ite c a b =>
    (denWith callee A c).bind fun x =>
      Res.sel x (fun _ => denWith callee A a) (fun _ => denWith callee A b)
  | .call f a => (denWith callee A a).bind (callee f)

/-- Function `f` at argument `x`, with calls nested at most `n` deep. The body sees its
argument as every variable (a checked signature only reads variable 0). -/
def run (S : Sig) : Nat → Nat → Val → Res
  | 0, _, _ => .more
  | n + 1, f, x =>
    match S.fns[f]? with
    | some fn => denWith (run S n) (fun _ => x) fn.body
    | none => .trap

/-- The meaning of a term with fuel `n`. -/
def den (S : Sig) (n : Nat) (A : Env) (t : Tm) : Res := denWith (run S n) A t

/-- A claim holds under an assignment: some fuel evaluates it to `true`. -/
def Holds (S : Sig) (A : Env) (t : Tm) : Prop := ∃ n, den S n A t = .ok (.bool true)

/-! ## Types of values -/

/-- `v` is a value of type `T`. -/
inductive HasTy (S : Sig) : Val → Ty → Prop where
  | bool (b : Bool) : HasTy S (.bool b) .bool
  | bv (w : Nat) (x : BitVec w) : HasTy S (.bv w x) (.bv w)
  | unit : HasTy S .unit .unit
  | pair {a b : Val} {A B : Ty} : HasTy S a A → HasTy S b B → HasTy S (.pair a b) (.pair A B)
  | tag {d k : Nat} {cs : List Ty} {T : Ty} {v : Val} :
      S.datas[d]? = some cs → cs[k]? = some T → HasTy S v T → HasTy S (.tag d k v) (.data d)

/-- The assignment gives every variable of `Γ` a value of its type. -/
def Typed (S : Sig) (A : Env) (Γ : List Ty) : Prop := ∀ i T, Γ[i]? = some T → HasTy S (A i) T

/-! ## Derived term formers -/

def Tm.tt : Tm := .lit (.bool true)
def Tm.ff : Tm := .lit (.bool false)
def Tm.band (a b : Tm) : Tm := .ite a b .ff
def Tm.bor (a b : Tm) : Tm := .ite a .tt b
def Tm.bnot (a : Tm) : Tm := .op1 .bnot a
/-- `h` implies `c` (`h` is evaluated: it must not trap). -/
def Tm.imp (h c : Tm) : Tm := .ite h c .tt
/-- Trap unless `c`; otherwise `a`, of type `T`. -/
def Tm.assert (T : Ty) (c a : Tm) : Tm := .ite c a (.trap T)
def Tm.seq (a b : Tm) : Tm := .op1 .snd (.op2 .pair a b)
def Tm.eq (a b : Tm) : Tm := .op2 .eq a b
/-- "`t` evaluates": `t == t`. -/
def Tm.defined (t : Tm) : Tm := .op2 .eq t t
def Tm.bvLit (w n : Nat) : Tm := .lit (.bv w (BitVec.ofNat w n))

/-- One more than the largest variable index (0 for a closed term). -/
def Tm.varBound : Tm → Nat
  | .var i => i + 1
  | .lit _ | .trap _ => 0
  | .op1 _ a | .call _ a => a.varBound
  | .op2 _ a b => max a.varBound b.varBound
  | .ite c a b => max c.varBound (max a.varBound b.varBound)

def Tm.size : Tm → Nat
  | .var _ | .lit _ | .trap _ => 1
  | .op1 _ a | .call _ a => a.size + 1
  | .op2 _ a b => a.size + b.size + 1
  | .ite c a b => c.size + a.size + b.size + 1

/-- Replace every variable `i` by `g i`. -/
def Tm.mapVars (g : Nat → Tm) : Tm → Tm
  | .var i => g i
  | .lit v => .lit v
  | .trap T => .trap T
  | .op1 o a => .op1 o (a.mapVars g)
  | .op2 o a b => .op2 o (a.mapVars g) (b.mapVars g)
  | .ite c a b => .ite (c.mapVars g) (a.mapVars g) (b.mapVars g)
  | .call f a => .call f (a.mapVars g)

/-- Simultaneous substitution: variable `i` becomes `σ[i]` (variables beyond `σ` stay). -/
def Tm.subst (σ : List Tm) (t : Tm) : Tm := t.mapVars fun i => (σ[i]?).getD (.var i)

/-- Replace variable `y` alone by `s`. -/
def Tm.subst1 (t : Tm) (y : Nat) (s : Tm) : Tm := t.mapVars fun i => if i = y then s else .var i

end Clever.Kernel.Rec
