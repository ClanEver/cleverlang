import Clever.Backend.Wasm

/-!
# Tests for the wasm backend (`Clever/Backend/Wasm.lean`)

Not part of the main build. Run from the repository root:
```
lake build && lake env lean Clever/Tests/Wasm.lean
```
* `#guard`s check the LEB128 encoders.
-/

open Clever.Flow Clever.Backend.Wasm

namespace WasmTest

/-! ## Encoders -/

#guard Enc.ulebList 0 == [0]
#guard Enc.ulebList 127 == [0x7F]
#guard Enc.ulebList 128 == [0x80, 0x01]
#guard Enc.ulebList 624485 == [0xE5, 0x8E, 0x26]
#guard Enc.ulebList (2 ^ 32 - 1) == [0xFF, 0xFF, 0xFF, 0xFF, 0x0F]
#guard Enc.slebList 0 == [0]
#guard Enc.slebList 63 == [0x3F]
#guard Enc.slebList 64 == [0xC0, 0x00]
#guard Enc.slebList (-1) == [0x7F]
#guard Enc.slebList (-64) == [0x40]
#guard Enc.slebList (-65) == [0xBF, 0x7F]
#guard Enc.slebList (-123456) == [0xC0, 0xBB, 0x78]
#guard Enc.slebList (-(2 ^ 63)) == [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x7F]
#guard Enc.slebList (2 ^ 63 - 1) == [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x00]
#guard Enc.toSigned 32 0xFFFFFFFF == -1
#guard Enc.toSigned 32 0x7FFFFFFF == 0x7FFFFFFF
#guard Enc.toSigned 64 (2 ^ 63) == -(2 ^ 63)

end WasmTest
