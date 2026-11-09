import Clever.Core.Core

/-!
# Clever.Core.ParOutline — `par for` outlining (SPEC-v1 §10.4)

Owner: Safety/Parallel. **Stub**: returns the program unchanged. `Driver.frontend` runs
`run` after `Secrecy.check` and before the ownership checker. Until this pass exists Elab
rejects `par for` ("not implemented yet: par for"); `Stmt.forChunks` already carries the
`par` flag.
-/

namespace Clever.Core.ParOutline

/-- Check §10.2 and outline every `par for` body into a function. -/
def run (p : Program) : Except String Program := pure p

end Clever.Core.ParOutline
