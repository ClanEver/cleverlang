import Clever.Core.Ownership

/-!
# Checker tests (Elab + Ownership)

Not imported by the pipeline. Run with
`lake env lean Clever/Tests/Checker.lean` (every `#guard` must hold; no output means success
apart from the `#eval` summaries).
-/

namespace Clever.Tests.Checker

open Clever

/-! ## Harness -/

def contains (s sub : String) : Bool := (s.splitOn sub).length > 1

/-! ## Ownership on hand-built Core (bypassing Elab) -/

open Core in
def handCore (body : Core.Expr) (extra : List Func := []) : Except String Unit :=
  Ownership.checkProgram { funcs := extra ++ [
    { name := "inc", params := [{ name := "x", ty := .u64, mode := .refMut }], ret := .unit,
      body := some (.unit .unit) },
    { name := "two", params := [{ name := "x", ty := .u64, mode := .refMut },
                                { name := "y", ty := .u64, mode := .ref }], ret := .unit,
      body := some (.unit .unit) },
    { name := "f", params := [{ name := "p", ty := .u64, mode := .ref }], ret := .unit,
      body := some body }] }

def errS : Except String Unit → String
  | .ok _ => "ok"
  | .error e => e

open Core in
#guard contains (errS (handCore (.block .unit [.let ⟨2, 3⟩ "v" .u64 false (.u64 1),
    .expr ⟨3, 3⟩ (.call .unit ⟨3, 3⟩ "inc" [.refMut (.var .u64 "v" .own)])] (.unit .unit))))
  "3:3: cannot pass as `&mut` to `inc` `v`: it is a `val`"
open Core in
#guard contains (errS (handCore (.block .unit [
    .assign ⟨4, 1⟩ (.var .u64 "p" .ref) (.u64 1)] (.unit .unit))))
  "4:1: cannot assign to `p`: it is a `&` (read-only) parameter"
open Core in
#guard contains (errS (handCore (.block .unit [
    .expr ⟨5, 1⟩ (.call .unit ⟨5, 1⟩ "inc" [.refMut (.const .u64 "K")])] (.unit .unit))))
  "cannot pass constant `K` as `&mut`"
open Core in
#guard contains (errS (handCore (.block .unit [.let {} "v" .u64 true (.u64 1),
    .expr ⟨6, 1⟩ (.call .unit ⟨6, 2⟩ "two" [.refMut (.var .u64 "v" .own), .ref (.var .u64 "v" .own)])]
    (.unit .unit))))
  "6:2: `v` is passed as `&mut` to `two` and also borrowed"
open Core in
#guard contains (errS (handCore (.block .unit [.let {} "v" .u64 true (.u64 1),
    .expr ⟨6, 1⟩ (.call .unit ⟨6, 2⟩ "two" [.ref (.var .u64 "v" .own), .ref (.var .u64 "v" .own)])]
    (.unit .unit))))
  "wrong borrow mode"
open Core in
#guard contains (errS (handCore (.var .u64 "p" .own))) "borrow mode mismatch for parameter `p`"
open Core in
#guard errS (handCore (.block .unit [.let {} "v" .u64 true (.var .u64 "p" .ref),
    .expr {} (.call .unit {} "two" [.refMut (.var .u64 "v" .own), .ref (.var .u64 "p" .ref)])]
    (.unit .unit))) == "ok"

#eval s!"checker tests done"

end Clever.Tests.Checker
