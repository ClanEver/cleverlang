import Clever.Flow.Base
import Clever.Core.Types

/-!
# Clever.Prim.Base — what every primitive family shares (SPEC-v1 §2 F3)

A *primitive* is a pure, total operation: it never traps and touches no memory. Each family
(`Clever/Prim/Scalar.lean`, `Vec.lean`, `Ct.lean`) defines an inductive of its primitives and
the functions listed in `Clever/Prim.lean`; that file combines the families into `Prim`.

This file holds the types those functions speak: `PVal` (values of the reference semantics),
`Typing` / `ArgInfo` (the conversation with Elab), `Sig` (Flow signature) and `XInst`, the
straight-line scalar instructions an `expand?` rewrite is made of. `XInst` exists because
`Flow.Inst` itself names `Prim` and is therefore defined after the families.
-/

namespace Clever

/-- A value of the primitive reference semantics (`eval`). -/
inductive PVal where
  /-- A bitvector, `n < 2^w.bits`. A `Bool` is `bv .w1`. -/
  | bv (w : Flow.W) (n : Nat)
  /-- A vector: every lane `< 2^lane.bits`, lane 0 first. -/
  | vec (lane : Flow.W) (lanes : Array Nat)
  deriving Repr, BEq, Inhabited

namespace Prim

open Clever.Flow (W VTy LocalId Local Operand BinOp)

/-- Core width ↦ Flow width. -/
def wOf : Core.Width → W
  | .w8 => .w8 | .w16 => .w16 | .w32 => .w32 | .w64 => .w64 | .w128 => .w128

/-- Flow type of a Core type a primitive can take or return (`Bool`, `U8`..`U128`, `Vec`). -/
def vtyOf? : Core.Ty → Option VTy
  | .bool => some (.bv .w1)
  | .uint w | .sint w => some (.bv (wOf w))
  | .vec l n => some (.vec (wOf l) n)
  | _ => none

/-- How a primitive is written in the source. -/
inductive Form where
  /-- `f(a, b)` -/
  | call
  /-- `x.f(a)`: the receiver is the first argument. -/
  | method
  /-- `Vec<T, N>.f(a)` and `Vec<T, N>(a, ..)` (name `""`). -/
  | vecStatic (lane : Core.Width) (n : Nat)
  deriving Repr, BEq, Inhabited

/-- What Elab knows about one source argument when it asks a family to type an application. -/
structure ArgInfo where
  /-- The argument's type; `none` for an expression that takes its type from context (an
  unsuffixed literal). Such an argument is elaborated against `Typing.argTys` afterwards. -/
  ty : Option Core.Ty
  /-- Its value, when it is a compile-time integer constant (a literal or a `const`). -/
  const : Option Nat := none
  deriving Repr, Inhabited

/-- A family's answer: which primitive this application is and how to type it. -/
structure Typing (P : Type) where
  prim : P
  /-- The type every source argument must have, in order (receiver first for a method). -/
  argTys : List Core.Ty
  /-- Per source argument: `true` if it must be a compile-time constant. Its value is then
  part of `prim` and it is not passed at run time. -/
  constArgs : List Bool
  /-- Result type; a `Ty.tuple` for several results, `Ty.unit` for none. -/
  ret : Core.Ty

/-- Flow signature of a primitive: `Inst.prim dsts p args` has `args : params`,
`dsts : results`. -/
structure Sig where
  params  : List VTy
  results : List VTy
  deriving Repr, BEq, Inhabited

/-- One instruction of an `expand?` rewrite: the pure scalar subset of `Flow.Inst`, with the
same meaning (see `Clever/Flow/IR.lean`). -/
inductive XInst where
  | bin (dst : LocalId) (op : BinOp) (w : W) (a b : Operand)
  | not (dst : LocalId) (w : W) (a : Operand)
  | zext (dst : LocalId) (fromW toW : W) (a : Operand)
  | trunc (dst : LocalId) (fromW toW : W) (a : Operand)
  | select (dst : LocalId) (ty : VTy) (c a b : Operand)
  | mov (dst : LocalId) (src : Operand)
  deriving Repr, BEq, Inhabited

/-- An `expand?` rewrite: fresh temps (ids from the `fresh` argument on) and the code that
computes the destinations from the arguments. -/
structure Expansion where
  locals : List Local := []
  insts  : List XInst := []
  deriving Repr, Inhabited

/-- Small builder for expansions: allocates temps from `next`. -/
structure XB where
  next   : LocalId
  locals : Array Local := #[]
  insts  : Array XInst := #[]

namespace XB

def temp (b : XB) (ty : VTy) (name : String := "px") : XB × LocalId :=
  ({ b with next := b.next + 1, locals := b.locals.push { id := b.next, name, ty } }, b.next)

def push (b : XB) (i : XInst) : XB := { b with insts := b.insts.push i }

/-- `t := a op b` in a fresh temp. -/
def bin (b : XB) (op : BinOp) (w : W) (x y : Operand) : XB × Operand :=
  let (b, t) := b.temp (if op.isComparison then .bv .w1 else .bv w)
  (b.push (.bin t op w x y), .local t)

def done (b : XB) : Expansion := { locals := b.locals.toList, insts := b.insts.toList }

end XB

end Prim
end Clever
