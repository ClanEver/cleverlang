import Clever.Syntax.AST

/-!
# Clever.Syntax.Parse.Script — grammar of the `script` stream (SPEC-v3 §7)

`comptime fun f(..)` and `comptime partial fun f(..)` (§7.3): `comptime` is contextual and
prefixes an ordinary (or `partial`) function declaration. The parser's `parseDecl` reads
the declaration after `comptime` and hands it here.

Owner: `script`.
-/

namespace Clever.Syntax.Parse.Script

/-- Mark the declaration after `comptime`; it must be a plain or `partial` function. -/
def markComptime {m : Type → Type} [Monad m] [MonadExcept String m] (p : Pos) :
    Decl → m Decl
  | .func f =>
    if f.isExport || f.isExtern || f.isConst || f.capOf.isSome || f.hw.isSome then
      throw (p.errorAt "`comptime` applies to a `fun` or `partial fun` only, not to an `export`, `extern`, `const fun` or member")
    else pure (.func { f with isComptime := true })
  | _ => throw (p.errorAt "`comptime` must be followed by `fun` or `partial fun`")

/-- Mark the declaration after `macro` (SPEC-v3 §7.4): a plain function, which becomes a
comptime function that `generate` may run. -/
def markMacro {m : Type → Type} [Monad m] [MonadExcept String m] (p : Pos) :
    Decl → m Decl
  | .func f =>
    if f.isExport || f.isExtern || f.isConst || f.capOf.isSome || f.hw.isSome || f.isPartial then
      throw (p.errorAt "`macro` applies to a plain `fun` only")
    else pure (.func { f with isComptime := true, isMacro := true })
  | _ => throw (p.errorAt "`macro` must be followed by `fun`")

end Clever.Syntax.Parse.Script
