/-!
# Clever.Cli.Vector — commands of the Vector implementer (SPEC-v1 §2 F5)

Owner: Vector. **Stub.** `Main.lean` asks `dispatch` about every command line it does not
know itself, so new commands need no change to `Main.lean`.
-/

namespace Clever.Cli.Vector

/-- `some action` if `argv` is one of this module's commands; the action's result is the
process exit code. -/
def dispatch (_argv : List String) : Option (IO UInt32) := none

/-- Usage lines appended to `clever`'s help. -/
def usage : List String := []

end Clever.Cli.Vector
