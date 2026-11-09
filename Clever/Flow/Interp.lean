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
