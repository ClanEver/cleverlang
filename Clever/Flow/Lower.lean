import Clever.Core.Core
import Clever.Flow.IR

/-!
# Clever.Flow.Lower — typed Core → Flow

Owner: lowering component. Target-independent: the result uses any widths (`bv 1 … bv 128`)
and has `Module.target = none`.
-/

namespace Clever.Flow.Lower

/-- Lower an elaborated, ownership-checked program to Flow.

Contract (see `Clever/Flow/IR.lean` for the IR rules):
* one Flow `Func` per Core `Func` with a body; `extern` functions become `Import`s;
  `export` functions get `export_ = some name`;
* `Bool` ↦ `bv 1`, `U<n>` ↦ `bv n`, `Unit` ↦ no value; arrays and records live in memory
  with the layout from `Core.Ty.sizeOf` / `alignOf` / `fieldOffset`, following the IR's
  calling convention (by-value aggregates as pointers to caller copies, `sret` results);
* every Core check becomes explicit Flow code: checked `+ - *` (overflow), `/ %` (divisor ≠ 0),
  `<< >>` (amount < width), and checked indexing (`index < length`) each emit the test and a
  `trap` with the matching `TrapReason`; the elided forms (`…Wrap`, `udivNZ`, `uremNZ`,
  `shlInRange`, `lshrInRange`, `checked = false`) emit no check. Lower never decides elision
  itself (Core invariant 7);
* checked `*` at U128 must not use `mulhiU w128` (ill-formed, see `IR.lean`);
* `Expr.unreachable` ↦ `trap .unreachable`;
* evaluation order exactly as in `Core.lean` (*Evaluation order*): places before the
  assigned value, each call argument (including its bounds checks) in its own position;
* `CallArg.ref (Place.const ..)` ↦ pointer into the const's data segment (`dataAddr` +
  `addr`); `CallArg.refTemp e` ↦ evaluate `e` into a fresh caller `alloca` (scalars are
  stored there too) and pass its address;
* `&&`/`||` short-circuit via `ite`; `for` loops become `block`+`loop`;
* `mulWide a b` ↦ `zext` both operands to `2w` then `mul` (or `mul` + `mulhiU` recombined);
* array/record `const`s become `DataSeg`s; scalar `const`s become immediates;
* names (functions, imports, data segments) are preserved; locals get fresh ids.

Laws are not lowered. Errors (only for unsupported constructs) are plain messages. -/
def lowerProgram (_p : Core.Program) : Except String Module :=
  .error "Lower: not implemented"

end Clever.Flow.Lower
