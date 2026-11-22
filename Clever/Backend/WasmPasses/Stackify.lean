import Std.Data.TreeMap
import Clever.Backend.WasmSem

/-!
# Clever.Backend.WasmPasses.Stackify — stackification of the direct emitter

Step 2 of `Clever/Backend/WasmDirect.lean`; proved in `Clever/Backend/WasmProofs/Stackify.lean`.
-/

namespace Clever.Backend.WasmDirect

open Clever.Backend.Wasm

/-! ## Stackification

Three passes, proved in `Clever/Backend/WasmProofs/Stackify.lean` (`stackify_fref`):

* `stkScan` (**forwarding**): `E; local.set t; Q; local.get t` becomes `Q; E; local.tee t`,
  where `E` is a pure expression (`isPureExpr`: constants, `local.get`, numeric
  instructions and loads, pushing exactly one value) and `Q` straight-line code that never
  pops below its start, does not mention `t`, writes no local `E` reads, and writes no
  memory if `E` loads (`canMove`). The result is the same configuration: `t` still gets
  its value, so no liveness argument is needed. Repeated, it builds expression trees.
* `dropDeadTees`: a `local.tee t` of a local the function never reads is deleted.
* `teeL`: `local.set x; local.get x` becomes `local.tee x`.
-/

/-- Instructions of a pure expression: no writes, no control, each pushes one value. -/
def _root_.Clever.Backend.Wasm.Instr.isExpr : Instr → Bool
  | .const .. | .get _ | .num _ | .load .. => true
  | _ => false

/-- Values an instruction of straight-line code pops and pushes. -/
def _root_.Clever.Backend.Wasm.Instr.effect : Instr → Nat × Nat
  | .const .. | .get _ | .gget _ | .memSize => (0, 1)
  | .set _ | .gset _ | .drop => (1, 0)
  | .tee _ | .load .. | .memGrow => (1, 1)
  | .num op => (op.arity, 1)
  | .store .. => (2, 0)
  | .select _ => (3, 1)
  | .memCopy | .memFill => (3, 0)
  | _ => (0, 0)

/-- Straight-line instructions: no control, no calls. -/
def _root_.Clever.Backend.Wasm.Instr.isStraight : Instr → Bool
  | .const .. | .get _ | .set _ | .tee _ | .gget _ | .gset _ | .num _ | .load .. | .store ..
  | .select _ | .drop | .memCopy | .memFill | .memSize | .memGrow => true
  | _ => false

def _root_.Clever.Backend.Wasm.Instr.writesMem : Instr → Bool
  | .store .. | .memCopy | .memFill | .memGrow => true
  | _ => false

def _root_.Clever.Backend.Wasm.Instr.isLoad : Instr → Bool
  | .load .. => true
  | _ => false

/-- Straight-line code that never pops below the height `h` it starts at. -/
def noUnder : Nat → List Instr → Bool
  | _, [] => true
  | h, i :: is => i.isStraight && i.effect.1 ≤ h && noUnder (h - i.effect.1 + i.effect.2) is

/-- A pure expression started at height `h` (relative): every instruction is an expression
instruction that pops only what was pushed since the start, and the code ends one higher. -/
def isPureExpr : Nat → List Instr → Bool
  | h, [] => h == 1
  | h, i :: is => i.isExpr && i.effect.1 ≤ h && isPureExpr (h - i.effect.1 + 1) is

/-- Split a pure expression off the end of reversed code: `need` values are still owed.
Returns the expression (in program order) and the reversed code before it. -/
def takeExpr : Nat → List Instr → List Instr → Option (List Instr × List Instr)
  | _, [], _ => none
  | need, i :: rev, acc =>
    if i.isExpr then
      if need = 1 ∧ i.effect.1 = 0 then some (i :: acc, rev)
      else if need = 0 then none
      else takeExpr (need - 1 + i.effect.1) rev (i :: acc)
    else none

/-- `rev = Qrev ++ [set t] ++ rest` with `Q` (program order) at most `k` instructions long. -/
def splitAtSet (t : Nat) : Nat → List Instr → List Instr → Option (List Instr × List Instr)
  | _, [], _ => none
  | 0, _, _ => none
  | k + 1, i :: rest, q =>
    match i with
    | .set u => if u = t then some (q, rest) else splitAtSet t k rest (i :: q)
    | _ => splitAtSet t k rest (i :: q)

/-- May `E; set t; Q; get t` become `Q; E; tee t`? -/
def canMove (t : Nat) (e q : List Instr) : Bool :=
  isPureExpr 0 e &&
  noUnder 0 q &&
  q.all (fun i => i.local? != some t) &&
  q.all (fun i => match i.writes? with
    | some w => e.all (fun j => j.reads? != some w)
    | none => true) &&
  (!(e.any Instr.isLoad) || q.all (fun i => !i.writesMem))

/-- The forwarding of one `get t` against the reversed code before it. -/
def forward (window t : Nat) (rev : List Instr) : Option (List Instr) :=
  match splitAtSet t window rev [] with
  | none => none
  | some (q, rest) =>
    match takeExpr 1 rest [] with
    | none => none
    | some (e, rest') =>
      if canMove t e q then some (.tee t :: e.reverse ++ q.reverse ++ rest') else none

/-- Forwarding over a list (and the lists nested in it). `rev` holds the code emitted so
far, reversed. -/
def stkScan (window : Nat) : List Instr → List Instr → List Instr
  | [], rev => rev.reverse
  | i :: is, rev =>
    match i with
    | .get t =>
      match forward window t rev with
      | some rev' => stkScan window is rev'
      | none => stkScan window is (.get t :: rev)
    | .block b => stkScan window is (.block (stkScan window b []) :: rev)
    | .loop b => stkScan window is (.loop (stkScan window b []) :: rev)
    | .ite t e => stkScan window is (.ite (stkScan window t []) (stkScan window e []) :: rev)
    | i => stkScan window is (i :: rev)

/-- Is local `x` read (`local.get`) anywhere in the code? -/
def readsLocal (x : Nat) : List Instr → Bool
  | [] => false
  | i :: is =>
    (match i with
      | .get y => y == x
      | .block b | .loop b => readsLocal x b
      | .ite t e => readsLocal x t || readsLocal x e
      | _ => false) || readsLocal x is

/-- Delete every `tee t` with `dead t`. -/
def dropDeadTees (dead : Nat → Bool) : List Instr → List Instr
  | [] => []
  | i :: is =>
    match i with
    | .tee t => if dead t then dropDeadTees dead is else .tee t :: dropDeadTees dead is
    | .block b => .block (dropDeadTees dead b) :: dropDeadTees dead is
    | .loop b => .loop (dropDeadTees dead b) :: dropDeadTees dead is
    | .ite t e => .ite (dropDeadTees dead t) (dropDeadTees dead e) :: dropDeadTees dead is
    | i => i :: dropDeadTees dead is

/-- `local.set x; local.get x` becomes `local.tee x`, everywhere. `acc` holds the code
emitted so far, reversed. -/
def teeAcc : List Instr → List Instr → List Instr
  | [], acc => acc.reverse
  | i :: is, acc =>
    match i with
    | .get y =>
      match acc with
      | .set x :: acc' => if x = y then teeAcc is (.tee x :: acc') else teeAcc is (.get y :: acc)
      | _ => teeAcc is (.get y :: acc)
    | .block b => teeAcc is (.block (teeAcc b []) :: acc)
    | .loop b => teeAcc is (.loop (teeAcc b []) :: acc)
    | .ite t e => teeAcc is (.ite (teeAcc t []) (teeAcc e []) :: acc)
    | i => teeAcc is (i :: acc)

def teeL (body : List Instr) : List Instr := teeAcc body []

/-- The locals read (`local.get`) anywhere in the code, added to `m`. -/
def readSet : List Instr → Std.TreeMap Nat Unit → Std.TreeMap Nat Unit
  | [], m => m
  | i :: is, m =>
    let m := match i with
      | .get x => m.insert x ()
      | .block b | .loop b => readSet b m
      | .ite t e => readSet e (readSet t m)
      | _ => m
    readSet is m

def stackify (window : Nat) (body : List Instr) : List Instr :=
  let b := stkScan window body []
  let reads := readSet b {}
  teeL (dropDeadTees (fun t => !reads.contains t) b)

end Clever.Backend.WasmDirect
