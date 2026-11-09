import Clever.Flow.IR

/-!
# Clever.Backend.Wasm — Flow (legalized for `.wasm`) → wasm binary

Owner: wasm backend component. A direct binary emitter (no clang), intended to be provable.
-/

namespace Clever.Backend.Wasm

/-- Encode a module legalized for `Target.wasm` as a wasm 1.0 binary (+ multi-value).

* `bv 32` ↦ `i32`, `bv 64` ↦ `i64`, `ptr` ↦ `i32` (linear memory address);
* one linear memory, exported as `"memory"`; data segments at addresses chosen by the
  emitter; a mutable global stack pointer implements `alloca` (zero-filled), saved and
  restored per call;
* exported functions exported under `export_`; imports from module `"env"`;
* `trap` ↦ `unreachable`; `block`/`loop`/`br`/`brIf` map directly (labels ↦ depths).

Errors if the module was not legalized for `.wasm`. -/
def emitWasm (m : Flow.Module) : Except String ByteArray :=
  if m.target != some .wasm then .error "Wasm backend: module not legalized for target wasm"
  else .error "Wasm backend: not implemented"

end Clever.Backend.Wasm
