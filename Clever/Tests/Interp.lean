import Clever.Flow.Interp

/-!
# Tests for `Clever.Flow.Interp`

Not part of the main pipeline. Run from the repository root with

```
lake env lean Clever/Tests/Interp.lean
```

(each `#eval` throws on a failed expectation, so the command fails). Covers:
* the `Nat` specification `binNat`/`notNat` of the ops (SMT-LIB conventions).
-/

namespace Clever.Tests.Interp

open Clever.Flow Clever.Flow.Interp

/-! ## Harness -/

def strContains (s sub : String) : Bool := (s.splitOn sub).length > 1

def expect (name got want : String) : IO Unit := do
  unless got == want do
    throw (IO.userError s!"FAIL {name}:\n  got:  {got}\n  want: {want}")

def expectHas (name got sub : String) : IO Unit := do
  unless strContains got sub do
    throw (IO.userError s!"FAIL {name}:\n  got:  {got}\n  want substring: {sub}")

/-! ## Ops agree with the specification -/

#eval show IO Unit from do
  -- a few spot checks of the spec itself (SMT-LIB conventions)
  expect "udiv by zero" (toString (binNat .udiv .w8 7 0)) "255"
  expect "urem by zero" (toString (binNat .urem .w8 7 0)) "7"
  expect "shl too far" (toString (binNat .shl .w32 1 32)) "0"
  expect "rotl" (toString (binNat .rotl .w8 0x81 1)) "3"
  expect "rotr mod w" (toString (binNat .rotr .w8 0x81 9)) "192"
  expect "mulhi64" (toString (binNat .mulhiU .w64 (2^64-1) (2^64-1))) (toString (2^64 - 2))
  IO.println "ops: ok"

end Clever.Tests.Interp
