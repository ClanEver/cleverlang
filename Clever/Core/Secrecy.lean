import Clever.Core.Core

/-!
# Clever.Core.Secrecy — secret-data checker (SPEC-v1 §9)

Owner: Safety/Parallel. **Stub**: accepts every program unchanged. `Driver.frontend` runs
`check` after Elab; the pass infers labels from `Param.labels`, `Func.retLabels`,
`Func.bindLabels` and `FieldDef.labels`, enforces §9.2 and inserts the `ctBool` /
`ctSelect` primitives (§9.5).
-/

namespace Clever.Core.Secrecy

/-- Check the secrecy rules and return the program with the barriers inserted. -/
def check (p : Program) : Except String Program := pure p

end Clever.Core.Secrecy
