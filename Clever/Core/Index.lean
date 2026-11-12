import Clever.Syntax.Token

/-!
# Clever.Core.Index — the position index of an elaboration (SPEC-v3 §7.6)

Behind a flag (`St.index`, off unless `clever lsp` asks), Elab records for each source
position where an expression starts the Core type it elaborated to, and for each name use
the position of its declaration. `clever lsp` answers `hover` and `definition` from it.
When the flag is off nothing is recorded (one `match` per expression).

Each binding of a source name (a parameter, `val`, `var` or loop variable) is also recorded,
as an entry with `what = "decl"` at the binding's position, its type and its `kind`; `clever
lsp` uses them for semantic tokens, completion, references and rename.

Owner: `script`.
-/

namespace Clever.Core.Index

/-- One fact about the source position `pos`. -/
structure Entry where
  pos    : Pos
  /-- The Core type of the expression that starts at `pos` (rendered). -/
  ty     : Option String := none
  /-- Where the name at `pos` is declared. -/
  defPos : Option Pos := none
  /-- `local`, `const` or `fun`, for a name use; `decl` for the binding of a local. -/
  what   : String := ""
  /-- The declared name, for a name use. -/
  name   : String := ""
  /-- For a local (`local` or `decl`): `param`, `param.mut` (`&mut`), `val`, `var` or `for`. -/
  kind   : String := ""
  deriving Inhabited, Repr

/-- The entries at `pos`, the last recorded first (an outer expression that starts at the
same position is recorded after its inner ones). -/
def at? (es : Array Entry) (pos : Pos) : List Entry :=
  (es.toList.filter (·.pos == pos)).reverse

end Clever.Core.Index
