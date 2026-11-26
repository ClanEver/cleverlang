import Clever.Core.Core
import Clever.Core.Mono

/-!
# Clever.Core.Hints — branch hints in Core (SPEC-v3 §6.13)

`likely(b)` and `unlikely(b)` are the primitive `ScalarPrim.expect`, whose meaning is its
argument. `Lower` is the only pass that reads one: it erases the node and records the hint on
the Flow local that holds the condition (`Local.hint`). A hint in code that never becomes a
branch of a compiled program (a law, a contract clause, an invariant, a measure) says nothing,
so `eraseClaims` removes those once, after elaboration; `erase` removes every hint, for the
passes that translate Core to proof terms and have no reason to know the primitive.
-/

namespace Clever.Core.Hints

open Clever

/-- `likely(a)` / `unlikely(a)` is `a`. -/
def drop : Expr → Expr
  | .prim _ (.scalar (.expect _)) [a] => a
  | e => e

/-- `e` without branch hints. -/
def eraseExpr (e : Expr) : Expr := Mono.mapExprX id id drop e

/-- Does `e` hold a hint? -/
def hintedE (e : Expr) : Bool :=
  foldExpr (fun b x => b || (match x with | .prim _ (.scalar (.expect _)) _ => true | _ => false)) false e

/-- The clauses of `f` (never compiled as a branch the programmer laid out) without hints. -/
private def claims (f : Func) : Func :=
  { f with
    requires := f.requires.map fun r => { r with clause := eraseExpr r.clause }
    ensures := f.ensures.map fun e => { e with claim := eraseExpr e.claim }
    loopInvs := f.loopInvs.map fun i => { i with claim := eraseExpr i.claim }
    decreases := f.decreases.map eraseExpr }

private def hintedClaims (f : Func) : Bool :=
  f.requires.any (hintedE ·.clause) || f.ensures.any (hintedE ·.claim) ||
    f.loopInvs.any (hintedE ·.claim) || f.decreases.any hintedE

/-- `p` without hints in laws, contract clauses, invariants and measures. -/
def eraseClaims (p : Program) : Program :=
  let fix (f : Func) : Func := if hintedClaims f then claims f else f
  { p with
    funcs := p.funcs.map fix
    generics := p.generics.map fix
    laws := p.laws.map fun l => if hintedE l.claim then { l with claim := eraseExpr l.claim } else l }

/-- `p` without any hint. A program without hints comes back unchanged. -/
def erase (p : Program) : Program :=
  let fix (f : Func) : Func :=
    let f := if hintedClaims f then claims f else f
    if f.body.any hintedE then { f with body := f.body.map eraseExpr } else f
  { p with
    funcs := p.funcs.map fix
    generics := p.generics.map fix
    laws := p.laws.map fun l => if hintedE l.claim then { l with claim := eraseExpr l.claim } else l }

end Clever.Core.Hints
