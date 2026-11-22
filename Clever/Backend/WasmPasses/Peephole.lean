import Clever.Backend.WasmSem

/-!
# Clever.Backend.WasmPasses.Peephole — peephole rewrites of the direct emitter

Step 4 of `Clever/Backend/WasmDirect.lean`, after coalescing; proved in
`Clever/Backend/WasmProofs/Peephole.lean` (`peephole_fref`). Two rewrites, each an exact
equivalence:

* `iN.const 0; iN.eq` → `iN.eqz` (the comparisons with zero that selection writes for
  `x == 0`; `iN.eq` and `iN.eqz` read their operands modulo `2^N` alike);
* a `br 0` that ends the body of a `block` or an arm of an `if` is dropped: it goes where
  falling off the end goes (Flow's `br exit` that ends an inlined body, an arm's jump to
  the join). Not in a `loop`, where `br 0` starts the next iteration.

They shrink the module; V8's optimizing tier does the same rewrites itself (measured in
docs/perf/WASM-DIRECT.md), so they are not expected to make code faster there.
-/

namespace Clever.Backend.WasmDirect

open Clever.Backend.Wasm

/-- The list without a last `br 0`. -/
def trimBr (l : List Instr) : List Instr :=
  match l.getLast? with
  | some (.br 0) => l.dropLast
  | _ => l

/-- The rewrites over a list, the output so far reversed in `acc`. -/
def peepAcc : List Instr → List Instr → List Instr
  | [], acc => acc.reverse
  | i :: is, acc =>
    match i with
    | .num (.irel w .eq) =>
      match acc with
      | .const _ 0 :: acc' => peepAcc is (.num (.eqz w) :: acc')
      | _ => peepAcc is (i :: acc)
    | .block b => peepAcc is (.block (trimBr (peepAcc b [])) :: acc)
    | .loop b => peepAcc is (.loop (peepAcc b []) :: acc)
    | .ite t e => peepAcc is (.ite (trimBr (peepAcc t [])) (trimBr (peepAcc e [])) :: acc)
    | i => peepAcc is (i :: acc)

def peephole (body : List Instr) : List Instr := peepAcc body []

end Clever.Backend.WasmDirect
