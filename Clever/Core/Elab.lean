import Clever.Syntax.AST
import Clever.Core.Types
import Clever.Core.Core

/-!
# Clever.Core.Elab — surface AST → typed Core

Owner: elaborator component. Establishes every invariant listed in `Clever/Core/Core.lean`.
-/

namespace Clever.Core.Elab

/-- Elaborate and type-check a parsed program.

Responsibilities:
* resolve names (declarations may be used before they are defined), reject duplicates;
* resolve types (`Array` lengths may name integer `const`s), reject recursive records;
* type-check expressions, infer unsuffixed literal types from context (error if ambiguous),
  range-check literals;
* resolve `Name(args)` to call / intrinsic / record construction and `e.m(args)` to casts and
  `copy`;
* reject assignment to `val` bindings, `&` parameters and `for` variables;
* check that non-`Unit` functions return on all paths;
* fold every `const` to a `Value` (error if folding traps);
* perform the desugarings and check elisions described in `Core.lean`.

Errors are `"line:col: message"`. -/
def elabProgram (_p : Syntax.Program) : Except String Program :=
  .error "Elab: not implemented"

end Clever.Core.Elab
