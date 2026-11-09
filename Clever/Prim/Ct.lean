import Clever.Prim.Base

/-!
# Clever.Prim.Ct — constant-time primitives (SPEC-v1 §9.5)

Owner: Safety/Parallel. **Stub**: no constant-time primitive exists yet. The Safety implementer replaces the
empty inductive and the functions below (the interface is the one `Clever/Prim.lean` lists);
no other file needs to change when a primitive is added.
-/

namespace Clever

open Clever.Flow (W VTy LocalId Operand)
open Clever.Prim

/-- The constant-time primitives (`ctBool`, `ctSelect`) (none yet). -/
inductive CtPrim where
  deriving Repr, BEq

namespace CtPrim

def names : List String := []
def name (p : CtPrim) : String := nomatch p
def typeOf (_name : String) (_form : Form) (_args : List ArgInfo) :
    Option (Except String (Typing CtPrim)) := none
def flowSig (p : CtPrim) : Sig := nomatch p
def eval (p : CtPrim) (_args : List PVal) : List PVal := nomatch p
def emitC (p : CtPrim) (_wasm : Bool) (_dsts _args : List String) :
    Except String (List String) := nomatch p
def cPrelude (_wasm : Bool) (_used : List CtPrim) : List String := []
def emitLean (p : CtPrim) (_args : List String) : String := nomatch p
def leanPrelude (_used : List CtPrim) : List String := []
def expand? (p : CtPrim) (_dsts : List LocalId) (_args : List Operand) (_fresh : LocalId) :
    Option Expansion := nomatch p

end CtPrim
end Clever
