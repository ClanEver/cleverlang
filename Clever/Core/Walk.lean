import Clever.Core.Core

/-!
# Clever.Core.Walk — one fold over Core, and what the tools read with it

`foldExpr f` visits every `Expr` node of an expression in source order, including the
expressions inside statements, places and call arguments. The law tooling (SPEC-v1 §11)
uses it for three questions about a program:

* which integer literals occur (edge values for `clever test`),
* which functions a piece of code can reach (which laws a mutant can affect, and which
  declarations a proof key depends on),
* which constants it reads.

Owner: tooling.
-/

namespace Clever.Core

mutual
/-- Fold `f` over every expression node of `e`, parents before children. -/
partial def foldExpr {σ : Type} (f : σ → Expr → σ) (s : σ) (e : Expr) : σ :=
  let s := f s e
  match e with
  | .lit .. | .boolLit .. | .unit _ | .var .. | .const .. | .unreachable _ => s
  | .unary _ _ a | .cast _ _ a | .field _ a _ _ _ | .arrayRepeat _ a _ => foldExpr f s a
  | .binary _ _ _ l r => foldExpr f (foldExpr f s l) r
  | .index _ _ a i _ => foldExpr f (foldExpr f s a) i
  | .intrinsic _ _ as | .record _ _ as | .arrayLit _ as | .prim _ _ as | .tuple _ as =>
    as.foldl (foldExpr f) s
  | .call _ _ _ args => args.foldl (foldArg f) s
  | .ite _ c t e => foldExpr f (foldExpr f (foldExpr f s c) t) e
  | .block _ ss r => foldExpr f (ss.foldl (foldStmt f) s) r
  | .ofPlace _ p => foldPlace f s p
  | .sliceOp _ _ _ ps as _ => as.foldl (foldExpr f) (ps.foldl (foldPlace f) s)
  | .construct _ _ as => as.foldl (foldExpr f) s
  | .cases _ sc arms d =>
    let s := arms.foldl (fun s a => foldExpr f s a.body) (foldExpr f s sc)
    match d with
    | some d => foldExpr f s d
    | none => s
  | .variantField _ x _ _ => foldExpr f s x
  | .unwrapFail .. => s

partial def foldArg {σ : Type} (f : σ → Expr → σ) (s : σ) : CallArg → σ
  | .val e | .refTemp e => foldExpr f s e
  | .ref p | .refMut p => foldPlace f s p

partial def foldPlace {σ : Type} (f : σ → Expr → σ) (s : σ) : Place → σ
  | .var .. | .const .. => s
  | .index _ _ b i _ => foldExpr f (foldPlace f s b) i
  | .field _ b _ _ _ => foldPlace f s b
  | .variantField _ b _ _ => foldPlace f s b
  | .sub _ _ b o n _ => foldExpr f (foldExpr f (foldPlace f s b) o) n
  | .records _ _ b o n _ => foldExpr f (foldExpr f (foldPlace f s b) o) n

partial def foldStmt {σ : Type} (f : σ → Expr → σ) (s : σ) : Stmt → σ
  | .let _ _ _ _ e | .ret _ e | .expr _ e | .letTuple _ _ e => foldExpr f s e
  | .assign _ p v => foldExpr f (foldPlace f s p) v
  | .forRange _ _ _ lo hi body => body.foldl (foldStmt f) (foldExpr f (foldExpr f s lo) hi)
  | .forChunks _ _ _ srcs body =>
    body.foldl (foldStmt f) (srcs.foldl (fun s c => foldPlace f s c.src) s)
  | .while _ c m body =>
    body.foldl (foldStmt f) (m.elim (foldExpr f s c) (foldExpr f (foldExpr f s c)))
  | .brk _ => s
end

private def addNew (xs : List String) (x : String) : List String :=
  if xs.contains x then xs else xs ++ [x]

/-- Functions called directly in `e`, in order of first occurrence. -/
def Expr.callees (e : Expr) : List String :=
  foldExpr (fun s e => match e with
    | .call _ _ c _ => addNew s c
    | _ => s) [] e

/-- Top-level constants read directly in `e` (as values or as borrowed places). -/
def Expr.constRefs (e : Expr) : List String :=
  let rec placeConst : Place → Option String
    | .const _ n => some n
    | .var .. => none
    | .index _ _ b _ _ | .field _ b _ _ _ | .sub _ _ b _ _ _ | .records _ _ b _ _ _
    | .variantField _ b _ _ => placeConst b
  foldExpr (fun s e => match e with
    | .const _ n => addNew s n
    | .ofPlace _ p => (placeConst p).elim s (addNew s)
    | .sliceOp _ _ _ ps _ _ => ps.foldl (fun s p => (placeConst p).elim s (addNew s)) s
    | .call _ _ _ args => args.foldl (fun s a => match a with
        | .ref p | .refMut p => (placeConst p).elim s (addNew s)
        | _ => s) s
    | _ => s) [] e

/-- Integer literals in `e`. -/
def Expr.literals (e : Expr) : List Nat :=
  foldExpr (fun s e => match e with
    | .lit _ n => if s.contains n then s else s ++ [n]
    | _ => s) [] e

/-- The expressions that make up a function as the model and the interpreter see it: its
`requires` clauses (checked at entry) and its body. `ensures` clauses are laws, not code. -/
def Func.codeExprs (f : Func) : List Expr :=
  f.requires.map (·.clause) ++ f.body.toList

namespace Program

/-- Functions reachable from `roots` through calls (bodies and `requires`), roots included,
in the order found. -/
partial def reach (p : Program) (roots : List String) : List String :=
  go roots []
where
  go : List String → List String → List String
    | [], seen => seen
    | n :: rest, seen =>
      if seen.contains n then go rest seen
      else
        let cs := match p.findFunc? n with
          | some f => f.codeExprs.flatMap Expr.callees
          | none => []
        go (cs ++ rest) (seen ++ [n])

/-- Functions reachable from an expression (a law's claim, an `ensures` clause). -/
def reachFrom (p : Program) (e : Expr) : List String := p.reach e.callees

/-- Constants reachable from `es` and from the functions `fs`, following initializers. -/
partial def constsOf (p : Program) (es : List Expr) (fs : List String) : List String :=
  let direct := (es ++ fs.flatMap fun n =>
    ((p.findFunc? n).map Func.codeExprs).getD []).flatMap Expr.constRefs
  go direct []
where
  go : List String → List String → List String
    | [], seen => seen
    | n :: rest, seen =>
      if seen.contains n then go rest seen
      else
        let cs := ((p.findConst? n).map (·.init.constRefs)).getD []
        go (cs ++ rest) (seen ++ [n])

/-- Integer literals of the whole program and the values of its scalar constants: the
"interesting" numbers of the file (SPEC-v1 §11.1). -/
def interestingNats (p : Program) : List Nat :=
  let es := p.funcs.flatMap (fun f => f.codeExprs ++ f.ensures.map (·.claim)) ++
    p.laws.map (·.claim)
  let lits := es.flatMap Expr.literals
  let consts := p.consts.filterMap fun c => match c.value with
    | .uint _ n | .sint _ n => some n
    | _ => none
  (consts ++ lits).eraseDups

end Program

end Clever.Core
