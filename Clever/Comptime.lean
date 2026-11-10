import Clever.Syntax.AST

/-!
# Clever.Comptime — what compile-time code may call (SPEC-v3 §7.3)

`comptime` generalises v2's `const fun` evaluation. A constant initializer (and so an array
size or a module argument, which are constants) may call any **logic** function, and the
functions those reach, including loops, recursion and heap types; `comptime fun`s exist
only for this; `comptime partial fun`s may diverge and are stopped by the budget (10^8 Flow
instructions per constant, v2 §3.2). Compile-time code has **zero capabilities**: no
`extern` (not even a `pure extern`, whose meaning the interpreter does not have), no
capability member, no program-fragment (`partial`) function other than a comptime one.

The evaluation itself is v2's (`Elab.evalAtCompileTime`): the reference interpreter runs
the unoptimized Flow of the initializer, so the value is the reference value by definition.
The Lean model and every backend receive the value as a literal (comptime functions are
removed from the program after the checks, `Driver.frontend`).

Owner: `script`.
-/

namespace Clever.Comptime

open Clever.Syntax

/-- Why compile-time code may not call `d`, or `none` if it may. -/
def notCallable (d : FunDecl) : Option String :=
  if d.isExtern then
    some s!"`{d.name}` is an `extern fun`; compile-time code has no capabilities and calls no host function (SPEC-v3 §7.3)"
  else if d.capOf.isSome then
    some s!"`{d.name}` is a capability member; compile-time code has no capabilities (SPEC-v3 §7.3)"
  else if d.isPartial && !d.isComptime then
    some s!"`{d.name}` is a `partial fun` (the program fragment); only a `comptime partial fun` may run at compile time (SPEC-v3 §7.3)"
  else none

end Clever.Comptime
