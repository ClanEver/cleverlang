import Clever.Core.Core
import Clever.Core.Walk

/-!
# Clever.Core.Mono — monomorphisation (SPEC-v3 §3.2)

Owner: `poly`.

Elab checks a generic function once, with its type parameters as `Ty.tvar`s, and names each
use by its instance: a call of `fun <T> f(..)` with `T = U64` is the call of `f<U64>`, and
inside a generic body a call of `g` with `T` is the call of `g<T>`. `Program.instances`
maps every such name to its generic and its type arguments.

`run` starts from the instances used by monomorphic code (functions, laws, constants) and
copies each generic body with its type arguments substituted, renaming the instance calls
inside it (`g<T>` in `f` becomes `g<U64>` in `f<U64>`) and queueing those instances in turn.
The result has only monomorphic functions in `funcs`; the generics stay in
`Program.generics` for the Lean model. Flow, C and wasm never see a type parameter.

Termination: a chain of instances of one generic whose type arguments grow strictly three
times in a row is polymorphic recursion (it would never stop); it is an error showing the
chain. More than `maxInstances` instances is an error too.
-/

namespace Clever.Core.Mono

open Clever

/-- The cap on the number of instances (SPEC-v3 §3.2). -/
def maxInstances : Nat := 10000

/-- The name of the instance of `g` at `args`: `g<U64, Array<U8, 4>>`. -/
def instName (g : String) (args : List Ty) : String :=
  s!"{g}<{", ".intercalate (args.map toString)}>"

/-! ## Rewriting types and callees in Core -/

mutual
partial def mapExpr (ft : Ty → Ty) (fc : String → String) : Expr → Expr
  | .lit t n => .lit (ft t) n
  | .boolLit t b => .boolLit (ft t) b
  | .unit t => .unit (ft t)
  | .var t n m => .var (ft t) n m
  | .const t n => .const (ft t) n
  | .unary t op a => .unary (ft t) op (mapExpr ft fc a)
  | .binary t p op a b => .binary (ft t) p op (mapExpr ft fc a) (mapExpr ft fc b)
  | .cast t k a => .cast (ft t) k (mapExpr ft fc a)
  | .intrinsic t op as => .intrinsic (ft t) op (as.map (mapExpr ft fc))
  | .call t p c as => .call (ft t) p (fc c) (as.map (mapArg ft fc))
  | .field t r rn n i => .field (ft t) (mapExpr ft fc r) rn n i
  | .index t p a i c => .index (ft t) p (mapExpr ft fc a) (mapExpr ft fc i) c
  | .record t n fs => .record (ft t) n (fs.map (mapExpr ft fc))
  | .arrayLit t es => .arrayLit (ft t) (es.map (mapExpr ft fc))
  | .arrayRepeat t e n => .arrayRepeat (ft t) (mapExpr ft fc e) n
  | .ite t c a b => .ite (ft t) (mapExpr ft fc c) (mapExpr ft fc a) (mapExpr ft fc b)
  | .block t ss r => .block (ft t) (ss.map (mapStmt ft fc)) (mapExpr ft fc r)
  | .unreachable t => .unreachable (ft t)
  | .prim t p as => .prim (ft t) p (as.map (mapExpr ft fc))
  | .tuple t es => .tuple (ft t) (es.map (mapExpr ft fc))
  | .ofPlace t pl => .ofPlace (ft t) (mapPlace ft fc pl)
  | .sliceOp t p op ps as c => .sliceOp (ft t) p op (ps.map (mapPlace ft fc)) (as.map (mapExpr ft fc)) c
  | .construct t v as => .construct (ft t) v (as.map (mapExpr ft fc))
  | .cases t sc arms d =>
    .cases (ft t) (mapExpr ft fc sc) (arms.map fun | .mk vs b => .mk vs (mapExpr ft fc b))
      (d.map (mapExpr ft fc))
  | .variantField t e v k => .variantField (ft t) (mapExpr ft fc e) v k
  | .unwrapFail t p => .unwrapFail (ft t) p

partial def mapArg (ft : Ty → Ty) (fc : String → String) : CallArg → CallArg
  | .val e => .val (mapExpr ft fc e)
  | .ref p => .ref (mapPlace ft fc p)
  | .refMut p => .refMut (mapPlace ft fc p)
  | .refTemp e => .refTemp (mapExpr ft fc e)

partial def mapPlace (ft : Ty → Ty) (fc : String → String) : Place → Place
  | .var t n m => .var (ft t) n m
  | .const t n => .const (ft t) n
  | .index t p b i c => .index (ft t) p (mapPlace ft fc b) (mapExpr ft fc i) c
  | .field t b rn n i => .field (ft t) (mapPlace ft fc b) rn n i
  | .sub t p b o n c => .sub (ft t) p (mapPlace ft fc b) (mapExpr ft fc o) (mapExpr ft fc n) c
  | .records t p b o n c => .records (ft t) p (mapPlace ft fc b) (mapExpr ft fc o) (mapExpr ft fc n) c

partial def mapStmt (ft : Ty → Ty) (fc : String → String) : Stmt → Stmt
  | .let p n t m e => .let p n (ft t) m (mapExpr ft fc e)
  | .assign p pl e => .assign p (mapPlace ft fc pl) (mapExpr ft fc e)
  | .forRange p v w lo hi b => .forRange p v w (mapExpr ft fc lo) (mapExpr ft fc hi) (b.map (mapStmt ft fc))
  | .ret p e => .ret p (mapExpr ft fc e)
  | .expr p e => .expr p (mapExpr ft fc e)
  | .letTuple p ns e => .letTuple p (ns.map fun (n, t) => (n, ft t)) (mapExpr ft fc e)
  | .forChunks p par i srcs b =>
    .forChunks p par i (srcs.map fun | .mk n src el k m => .mk n (mapPlace ft fc src) (ft el) k m)
      (b.map (mapStmt ft fc))
  | .while p c m b => .while p (mapExpr ft fc c) (m.map (mapExpr ft fc)) (b.map (mapStmt ft fc))
  | .brk p => .brk p
end

/-- Rewrite every type and callee of a function (its signature, body, contracts, measure). -/
def mapFunc (ft : Ty → Ty) (fc : String → String) (f : Func) : Func :=
  { f with
    params := f.params.map fun q => { q with ty := ft q.ty }
    ret := ft f.ret
    body := f.body.map (mapExpr ft fc)
    requires := f.requires.map fun r => { r with clause := mapExpr ft fc r.clause }
    ensures := f.ensures.map fun e => { e with claim := mapExpr ft fc e.claim }
    decreases := f.decreases.map (mapExpr ft fc) }


/-! ## Inference support: first-order matching (§3.3) -/

/-- Match the parameter type `pat` (which may mention the type parameters `vars`) against the
argument type `t`, extending `σ`: a parameter not yet fixed is fixed by its first occurrence,
later occurrences must be equal. `none` on a mismatch. No subtyping, no conversion. -/
partial def matchTy (vars : List String) (σ : List (String × Ty)) (pat t : Ty) :
    Option (List (String × Ty)) :=
  match pat, t with
  | .tvar n, _ =>
    if !vars.contains n then (if pat == t then some σ else none)
    else match σ.lookup n with
      | some u => if u == t then some σ else none
      | none => some (σ ++ [(n, t)])
  | .array e n, .array e' n' => if n == n' then matchTy vars σ e e' else none
  | .slice e, .slice e' => matchTy vars σ e e'
  | .buf e, .buf e' => matchTy vars σ e e'
  | .adt n as, .adt n' bs =>
    if n != n' || as.length != bs.length then none
    else (as.zip bs).foldlM (fun σ (a, b) => matchTy vars σ a b) σ
  | .tuple ts, .tuple us =>
    if ts.length != us.length then none
    else (ts.zip us).foldlM (fun σ (a, b) => matchTy vars σ a b) σ
  | a, b => if a == b then some σ else none

/-! ## The pass -/

/-- Calls in a function's code (body, contracts, measure). -/
def funcCalls (f : Func) : List String :=
  (f.codeExprs ++ f.decreases).flatMap Expr.callees

/-- Monomorphise `p`: `p.funcs` holds the monomorphic functions as elaborated (their calls
already name instances), `p.generics` the generic ones, `p.instances` every instance name
used. Errors are `"line:col: message"`. -/
partial def run (p : Program) : Except String Program := do
  if p.generics.isEmpty then return p
  let table := p.instances
  -- roots: instances named by monomorphic code
  let monoExprs := p.funcs.flatMap (fun f => f.codeExprs ++ f.decreases) ++
    p.laws.map (·.claim) ++ p.consts.map (·.init) ++
    p.ctFuncs.flatMap fun (_, f) => f.codeExprs
  let isInst (c : String) : Bool := (table.find? (·.1 == c)).isSome
  let roots := (monoExprs.flatMap Expr.callees).filter isInst |>.eraseDups
  -- SPEC-v3 §3.4: every impl's default methods it does not override (the Lean model's
  -- instance needs all methods)
  let defaults : List (String × String × List Ty) := p.impls.flatMap fun (tr, h) =>
    (((p.traits.lookup tr).getD []).filter (·.2)).filterMap fun (m, _) =>
      let n := instName s!"{tr}.{m}" [h]
      if p.funcs.any (·.name == n) then none else some (n, s!"{tr}.{m}", [h])
  -- worklist of (instance, generic, arguments, chain of instances that led to it)
  let mut todo : List (String × String × List Ty × List (String × String × List Ty)) :=
    roots.filterMap (fun r => (table.find? (·.1 == r)).map fun (_, g, args) => (r, g, args, [])) ++
    defaults.map fun (n, g, args) => (n, g, args, [])
  let mut done : List String := []
  let mut out : Array Func := #[]
  while !todo.isEmpty do
    let (n, g, args, chain) := todo.head!
    todo := todo.tail!
    if done.contains n then continue
    done := n :: done
    -- an impl's own method (SPEC-v3 §3.4): already a function of the program
    if p.funcs.any (·.name == n) then continue
    if done.length > maxInstances then
      throw s!"more than {maxInstances} generic instances (SPEC-v3 §3.2); the last: {n}"
    if args.any Ty.hasTvar then
      throw s!"Mono: internal error: instance `{n}` of monomorphic code mentions a type parameter"
    let some gf := p.generics.find? (·.name == g)
      | throw s!"Mono: internal error: unknown generic function `{g}`"
    -- polymorphic recursion: an ancestor instance of the same generic with smaller arguments
    let total (as : List Ty) : Nat := (as.map Ty.size).foldl (· + ·) 0
    -- (two ancestors of the same generic with strictly growing arguments: a chain that
    -- grows a type, not a call of the generic at a fixed larger type)
    let same := chain.filter (·.2.1 == g)
    let growing := same.zip (same.drop 1) |>.find? fun ((_, _, a1), (_, _, a2)) =>
      total a1 < total a2 && total a2 < total args
    if let some ((anc, _, _), _) := growing then
      let shown := " → ".intercalate (((chain.map (·.1)).dropWhile (· != anc) ++ [n]).map fun c => s!"`{c}`")
      throw (gf.pos.errorAt s!"polymorphic recursion: the instances of `{g}` grow without end ({shown}); a generic function may call itself only at its own type parameters")
    if gf.body.isNone then
      throw s!"Mono: internal error: `{n}` needs an impl's `{g}` and there is none"
    let σ := gf.tparams.zip args
    let rename (c : String) : String :=
      match table.find? (·.1 == c) with
      | some (_, h, hargs) => instName h (hargs.map (Ty.subst σ))
      | none => c
    let inst := mapFunc (Ty.subst σ) rename gf
    out := out.push { inst with name := n, tparams := [], instOf := some (g, args), recGroup := [],
                                bounds := [] }
    for c in funcCalls gf do
      if let some (_, h, hargs) := table.find? (·.1 == c) then
        let hargs' := hargs.map (Ty.subst σ)
        let cn := instName h hargs'
        if !done.contains cn then todo := todo ++ [(cn, h, hargs', chain ++ [(n, g, args)])]
  -- the instances' own names and arguments, for the Lean model
  let more := out.toList.filterMap (fun f => f.instOf.map fun (g, args) => (f.name, g, args)) ++
    p.impls.flatMap fun (tr, h) => ((p.traits.lookup tr).getD []).map fun (m, _) =>
      (instName s!"{tr}.{m}" [h], s!"{tr}.{m}", [h])
  let instances := table ++ more.filter fun (n, _) => !(table.any (·.1 == n))
  return { p with funcs := p.funcs ++ out.toList, instances }

end Clever.Core.Mono
