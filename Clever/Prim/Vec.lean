import Clever.Prim.Base

/-!
# Clever.Prim.Vec — vector primitives (SPEC-v1 §7)

Owner: Vector. **Stub**: no vector primitive exists yet. The Vector implementer replaces the
empty inductive and the functions below (the interface is the one `Clever/Prim.lean` lists);
no other file needs to change when a primitive is added.
-/

namespace Clever

open Clever.Flow (W VTy LocalId Operand)
open Clever.Prim

/-- The vector primitives (none yet). -/
inductive VecPrim where
  deriving Repr, BEq

namespace VecPrim

def names : List String := []
def name (p : VecPrim) : String := nomatch p
def typeOf (_name : String) (_form : Form) (_args : List ArgInfo) :
    Option (Except String (Typing VecPrim)) := none
def flowSig (p : VecPrim) : Sig := nomatch p
def eval (p : VecPrim) (_args : List PVal) : List PVal := nomatch p
def emitC (p : VecPrim) (_wasm : Bool) (_dsts _args : List String) :
    Except String (List String) := nomatch p
def cPrelude (_wasm : Bool) (_used : List VecPrim) : List String := []
def emitLean (p : VecPrim) (_args : List String) : String := nomatch p
def leanPrelude (_used : List VecPrim) : List String := []
def expand? (p : VecPrim) (_dsts : List LocalId) (_args : List Operand) (_fresh : LocalId) :
    Option Expansion := nomatch p

end VecPrim
end Clever
