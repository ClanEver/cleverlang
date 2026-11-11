import Clever.Syntax.AST

/-!
# Clever.Core.Derive — `@derive(Eq, Ord)` (SPEC-v3 §3.6)

Owner: `poly`. Runs on the surface AST before `Traits.desugar`: each derived trait becomes an
ordinary `impl` written in Clever (what `clever expand --derive` would print), so the rest of
the compiler sees nothing new.

* `Eq` on a record: `this.f1 == other.f1 && ..` (`true` without fields); on an enum: the same
  variant, and its fields equal in order (a `when` on `this`, then on `other`).
* `Ord` on a record: the fields compared in declaration order, the first difference decides
  (lexicographic); on an enum: by variant, in declaration order, then by the fields.

A generic type derives a generic impl whose type parameters are bounded by the trait
(`impl<T: Eq> Eq for Box<T>`). `Ord` needs `Eq` (its supertrait) derived or written too.
Field types compare through their own `Eq`/`Ord` impls (built in for integers and `Bool`).
-/

namespace Clever.Core.Derive

open Clever (Pos)
open Clever.Syntax

def errAt {α} (p : Pos) (msg : String) : Except String α := throw (p.errorAt msg)

private def I (p : Pos) (n : String) : Expr := .ident p n
private def fld (p : Pos) (r f : String) : Expr := .field p (I p r) f
private def arg (p : Pos) (e : Expr) : Arg := .mk p none e
private def ordering (p : Pos) (v : String) : Expr := .field p (I p "Ordering") v

private def andAll (p : Pos) : List Expr → Expr
  | [] => .boolLit p true
  | e :: es => es.foldl (fun acc x => .binary p .and acc x) e

/-- `val c = this.f.compare(other.f); if (c != Ordering.Equal) { return c }` for each field,
then `Ordering.Equal`. -/
private def lexCompare (p : Pos) (thisV otherV : String) (fs : List String) (k0 : Nat) :
    List Stmt :=
  let steps := fs.zipIdx.flatMap fun (f, k) =>
    let c := s!"c${k0 + k}"
    [Stmt.valDecl p c none (.methodCall p (fld p thisV f) "compare" [arg p (fld p otherV f)]),
     .expr p (.ifE p (.binary p .ne (I p c) (ordering p "Equal"))
       (.block p [.ret p (some (I p c))]) none)]
  steps ++ [.expr p (ordering p "Equal")]

/-- The head type of the impl: `R`, or `Box<T>` with the type parameters. -/
private def headOf (p : Pos) (n : String) (tps : List (Pos × String)) : TypeExpr :=
  if tps.isEmpty then .named p n else .app p n (tps.map fun (q, t) => .named q t)

private def method (p : Pos) (name : String) (head : TypeExpr) (ret : TypeExpr) (body : FunBody) :
    FunDecl :=
  { pos := p, name,
    params := [{ pos := p, name := "this", mode := .ref, ty := .named p "This" },
               { pos := p, name := "other", mode := .ref, ty := head }],
    ret := some ret, body }

private def implOf (p : Pos) (tr : String) (n : String) (tps : List (Pos × String))
    (m : FunDecl) : Decl :=
  .impl { pos := p, trait := tr, head := headOf p n tps, methods := [m], tparams := tps,
          bounds := tps.map fun (_, t) => (t, [tr]) }

def deriveData (d : DataDecl) : Except String (List Decl) := do
  let fs := d.fields.map (·.name)
  d.derives.mapM fun (p, tr) => do
    let head := headOf p d.name d.tparams
    match tr with
    | "Eq" =>
      let body := andAll p (fs.map fun f => .binary p .eq (fld p "this" f) (fld p "other" f))
      pure (implOf p "Eq" d.name d.tparams (method p "eq" head (.named p "Bool") (.expr body)))
    | "Ord" =>
      pure (implOf p "Ord" d.name d.tparams
        (method p "compare" head (.named p "Ordering") (.block p (lexCompare p "this" "other" fs 0))))
    | "Show" | "Arbitrary" =>
      errAt p s!"not implemented yet: `@derive({tr})` (SPEC-v3 §3.6: `Show` needs `String`)"
    | "Codec" =>
      errAt p "not implemented yet: `@derive(Codec<F>)` (SPEC-v3 §3.6)"
    | _ =>
      if tr.startsWith "Codec" then errAt p "not implemented yet: `@derive(Codec<F>)` (SPEC-v3 §3.6)"
      errAt p s!"`{tr}` cannot be derived; derivable traits are Eq and Ord (SPEC-v3 §3.6)"

/-- The pattern of variant `v` in a `when`: `E.V` without fields, `is E.V` with. -/
private def pat (p : Pos) (en : String) (v : VariantDecl) : WhenPat :=
  if v.fields.isEmpty then .name p s!"{en}.{v.name}" else .isV p s!"{en}.{v.name}"

def deriveEnum (d : EnumDecl) : Except String (List Decl) := do
  let en := d.name
  d.derives.mapM fun (p, tr) => do
    let head := headOf p en d.tparams
    match tr with
    | "Eq" =>
      -- the same variant, then the fields
      let arms := d.variants.map fun v =>
        let inner : Expr :=
          if v.fields.isEmpty then .isE p (I p "other") false s!"{en}.{v.name}"
          else .whenS p (I p "other")
            [.mk p [pat p en v] (andAll p (v.fields.map fun f =>
              .binary p .eq (fld p "this" f.name) (fld p "other" f.name)))]
            (if d.variants.length > 1 then some (.boolLit p false) else none)
        WhenSArm.mk p [pat p en v] inner
      let body := Expr.whenS p (I p "this") arms none
      pure (implOf p "Eq" en d.tparams (method p "eq" head (.named p "Bool") (.expr body)))
    | "Ord" =>
      -- by variant in declaration order, then by the fields
      let rank (x : String) : Expr :=
        .whenS p (I p x) (d.variants.zipIdx.map fun (v, k) =>
          WhenSArm.mk p [pat p en v] (.intLit p k (some .u32))) none
      let arms := d.variants.map fun v =>
        let inner : Expr :=
          if v.fields.isEmpty then ordering p "Equal"
          else .whenS p (I p "other")
            [.mk p [pat p en v] (.block p (lexCompare p "this" "other" (v.fields.map (·.name)) 0))]
            (if d.variants.length > 1 then some (ordering p "Equal") else none)
        WhenSArm.mk p [pat p en v] inner
      let body : List Stmt :=
        [.valDecl p "r$a" none (rank "this"), .valDecl p "r$b" none (rank "other"),
         .expr p (.ifE p (.binary p .lt (I p "r$a") (I p "r$b"))
           (.block p [.ret p (some (ordering p "Less"))]) none),
         .expr p (.ifE p (.binary p .gt (I p "r$a") (I p "r$b"))
           (.block p [.ret p (some (ordering p "Greater"))]) none),
         .expr p (.whenS p (I p "this") arms none)]
      pure (implOf p "Ord" en d.tparams (method p "compare" head (.named p "Ordering") (.block p body)))
    | "Show" | "Arbitrary" =>
      errAt p s!"not implemented yet: `@derive({tr})` (SPEC-v3 §3.6: `Show` needs `String`)"
    | _ =>
      if tr.startsWith "Codec" then errAt p "not implemented yet: `@derive(Codec<F>)` (SPEC-v3 §3.6)"
      errAt p s!"`{tr}` cannot be derived; derivable traits are Eq and Ord (SPEC-v3 §3.6)"

/-- Add the derived impls after each deriving declaration. -/
def run (prog : Program) : Except String Program := do
  let mut out : Array Decl := #[]
  for d in prog.decls do
    out := out.push d
    match d with
    | .data dd =>
      if dd.capModel.isSome && !dd.derives.isEmpty then
        errAt dd.pos s!"a capability class cannot derive traits (it would duplicate a capability, SPEC-v3 §3.6)"
      for i in ← deriveData dd do out := out.push i
    | .enum ed => for i in ← deriveEnum ed do out := out.push i
    | _ => pure ()
  return { decls := out.toList }

end Clever.Core.Derive
