import Clever.Core.Core

/-!
# Clever.Core.Ownership — v0 borrow / aliasing checker on Core

Owner: ownership component. Runs after Elab, before Lower; it does not change the program.
-/

namespace Clever.Core.Ownership

/-- Check the v0 ownership rules on an elaborated program:

* in one call, a variable passed as `&mut` (any place rooted at it) must not appear in any
  other argument of the same call (neither borrowed nor read by value);
* `&mut` arguments must be places rooted at a `var` local or a `&mut` parameter
  (not a `val`, a `&` parameter, a `for` variable or a `const`);
* assignments must target places rooted at a `var` local or a `&mut` parameter;
* borrows never escape: `ref`/`refMut` parameters are only read, written, or re-borrowed in
  calls (Core has no way to store or return a pointer, so this is a sanity check).

Returns `.ok ()` or the first violation as `"line:col: message"`. -/
def checkProgram (_p : Program) : Except String Unit :=
  .error "Ownership: not implemented"

end Clever.Core.Ownership
