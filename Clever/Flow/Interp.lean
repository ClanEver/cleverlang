import Clever.Core.Core
import Clever.Flow.IR

/-!
# Clever.Flow.Interp — reference semantics of Flow

Owner: interpreter component. **This file defines what Clever programs mean**: every backend
must agree with it bit for bit (differential tests), and the Lean model must match it.

Two layers:
* the Flow machine (`Val`, `Outcome`, `callFunc`): runs any Flow module (legalized or not)
  on a flat byte memory, following exactly the semantics documented in `IR.lean`, accepting
  both the exact and the relaxed forms (*Typing rules*: result widths of comparisons and
  loads come from the dst local's type; conditions are true iff nonzero);
* the host interface (`runFunction`): calls a function with Core-level `Value` arguments,
  marshalling aggregates into memory per the Lower calling convention, and converting results
  back. This is what `clever run` and the differential test runner use.
-/

namespace Clever.Flow.Interp

/-! ## Public values -/

/-- Runtime values of the Flow machine. -/
inductive Val where
  /-- Bitvector of width `w`; invariant `n < 2^w`. -/
  | bv (w : W) (n : Nat)
  /-- A byte address in the machine's memory. -/
  | ptr (addr : Nat)
  deriving Repr, BEq, Inhabited

namespace Val

/-- Does the value have Flow type `t` (and is it in range)? -/
def hasTy : Val → VTy → Bool
  | .bv w n, .bv w' => w == w' && n < w.modulus
  | .ptr _, .ptr => true
  | _, _ => false

def toString : Val → String
  | .bv w n => s!"{n}:{w}"
  | .ptr a => s!"ptr {a}"

instance : ToString Val := ⟨Val.toString⟩

end Val

/-- Result of executing a Flow function. -/
inductive Outcome where
  | returned (vals : List Val)
  | trapped (reason : TrapReason)
  deriving Repr, BEq, Inhabited

instance : ToString Outcome := ⟨fun
  | .returned vs => s!"returned {vs}"
  | .trapped r => s!"trap: {r}"⟩

/-! ## Specification of the ops (SMT-LIB `QF_BV` on naturals)

Operands are assumed `< 2^w`. These definitions are normative; the fast machine below must
agree with them (tested). -/

/-- `op` at width `w` on `a b < 2^w`. Comparisons return 0/1. -/
def binNat (op : BinOp) (w : W) (a b : Nat) : Nat :=
  let m := w.modulus
  let k := w.bits
  match op with
  | .add => (a + b) % m
  | .sub => (a + (m - b % m)) % m
  | .mul => (a * b) % m
  | .mulhiU => (a * b) / m % m
  | .udiv => if b = 0 then m - 1 else a / b
  | .urem => if b = 0 then a else a % b
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .shl => if b ≥ k then 0 else (a <<< b) % m
  | .lshr => if b ≥ k then 0 else a >>> b
  | .rotl => let s := b % k; ((a <<< s) ||| (a >>> (k - s))) % m
  | .rotr => let s := b % k; ((a >>> s) ||| (a <<< (k - s))) % m
  | .eq => (decide (a = b)).toNat
  | .ne => (decide (a ≠ b)).toNat
  | .ult => (decide (a < b)).toNat
  | .ule => (decide (a ≤ b)).toNat
  | .ugt => (decide (a > b)).toNat
  | .uge => (decide (a ≥ b)).toNat

/-- Bitwise not at width `w` (`a < 2^w`). -/
def notNat (w : W) (a : Nat) : Nat := w.mask - a % w.modulus

/-- Run `fn` of module `m` on raw Flow arguments, with `mem` as the initial memory contents
(`mem` holds caller-allocated buffers that pointer arguments refer to; data segments and the
stack are placed above `mem.size` by the interpreter). Returns the outcome and the final
memory. `fuel` bounds the number of executed instructions; running out is an error (not a
trap). Calling an `Import` is an error (no host functions in v0). -/
def callFunc (_m : Module) (_fn : String) (_args : List Val) (_mem : ByteArray)
    (_fuel : Nat := 100000000) : Except String (Outcome × ByteArray) :=
  .error "Interp: not implemented"

/-- Result of `runFunction`, at the level of Core values. -/
structure RunResult where
  /-- `.ok v` with the return value (`Value.unit` for `Unit`), or `.error r` if it trapped. -/
  outcome : Except TrapReason Core.Value
  /-- Final contents of every `&mut` argument, as `(parameter name, value)`, in parameter
  order (empty if the call trapped). -/
  mutated : List (String × Core.Value) := []
  deriving Inhabited

/-- Stable textual rendering used by `clever run` and test expectations:
* returned: the rendered value (`Value.render`) on the first line, then one line
  `name = value` per `&mut` parameter;
* trapped: the single line `trap: <reason>` (`TrapReason.toString`). -/
def RunResult.render (r : RunResult) : String :=
  match r.outcome with
  | .error reason => s!"trap: {reason}"
  | .ok v => "\n".intercalate (v.render :: r.mutated.map fun (n, x) => s!"{n} = {x.render}")

/-- Call function `fn` with Core-level arguments.

* `core` is the program `m` was lowered from (for parameter types, borrow modes and record
  layouts); `m` may be unlegalized or legalized for any target the interpreter accepts.
* `args` must match the Core parameters in number and type (`Value.hasType`); `&`/`&mut`
  arguments are passed as their (pointee) values and copied into fresh memory.
* Errors (unknown function, ill-typed arguments, out of fuel, import called) are plain
  messages; traps are *not* errors, they are `RunResult.outcome = .error reason`. -/
def runFunction (_core : Core.Program) (_m : Module) (_fn : String) (_args : List Core.Value) :
    Except String RunResult :=
  .error "Interp: not implemented"

end Clever.Flow.Interp
