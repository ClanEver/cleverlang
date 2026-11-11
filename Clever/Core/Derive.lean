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

/-! ### `Show` (SPEC-v3 §3.6): the rendering of §0.8 F7, appended to `out`. -/

/-- Append the bytes of `text` to `out`: a literal bound to a fresh name, then `append`. -/
private def emitText (p : Pos) (k : Nat) (text : String) : List Stmt :=
  if text.isEmpty then [] else
  let n := s!"show$t{k}"
  [.valDecl p n none (.bytesLit p (text.toUTF8.toList.map (·.toNat))),
   .expr p (.methodCall p (I p "out") "append" [arg p (I p n)])]

/-- The statements appending the rendering of the value `e` (a field read) of type `t`;
`k` keeps the names of the generated locals apart. -/
private partial def showValue (p : Pos) (k : Nat) (e : Expr) (t : TypeExpr) :
    Except String (List Stmt) := do
  match t with
  | .named _ "Bytes" =>
    pure (emitText p (k * 10) "x\"" ++
      [.expr p (.call p "strFmtHex" [arg p (I p "out"), arg p e])] ++
      emitText p (k * 10 + 1) "\"")
  | .named _ "String" =>
    pure [.expr p (.call p "strFmtJson" [arg p (I p "out"), arg p (.field p e "utf8")])]
  | .array _ et _ =>
    let i := s!"show$i{k}"
    let body ← showValue p (k * 10 + 3) (.index p e (I p i)) et
    pure (emitText p (k * 10) "[" ++
      [Stmt.forRange p i (some (.named p "U64")) (.intLit p 0 (some .u64)) (.field p e "len")
        ([.expr p (.ifE p (.binary p .gt (I p i) (.intLit p 0 (some .u64)))
          (.block p (emitText p (k * 10 + 1) ", ")) none)] ++ body)] ++
      emitText p (k * 10 + 2) "]")
  | .optional _ inner =>
    let o := s!"show$o{k}"
    -- in the `then` branch of `o != null`, `o` is smart-cast to its payload (SPEC-v3 §1.2)
    let v := s!"show$v{k}"
    let some_ ← showValue p (k * 10 + 3) (I p v) inner
    let some_ := Stmt.valDecl p v none (I p o) :: some_
    pure [.valDecl p o none e,
      .expr p (.ifE p (.binary p .ne (I p o) (.null p))
        (.block p (emitText p (k * 10 + 1) "Some(" ++ some_ ++ emitText p (k * 10 + 2) ")"))
        (some (.block p (emitText p (k * 10) "None"))))]
  | .named _ _ | .app .. =>
    -- integers, `Bool`, records, enums and type parameters: their own `Show` impl
    pure [.expr p (.call p "Show.show" [arg p e, arg p (I p "out")])]
  | t => errAt t.pos "not implemented yet: `@derive(Show)` of a field of this type"

/-- `R(a, b)` from the fields `fs` read through `recv`. -/
private def showFields (p : Pos) (k0 : Nat) (pre : String) (recv : String)
    (fs : List FieldDecl) : Except String (List Stmt) := do
  if fs.isEmpty then return emitText p k0 pre
  let mut out := emitText p k0 (pre ++ "(")
  for (f, k) in fs.zipIdx do
    if k > 0 then out := out ++ emitText p (k0 + 100 * (k + 1)) ", "
    out := out ++ (← showValue p (k0 + 100 * (k + 1) + 1) (fld p recv f.name) f.ty)
  pure (out ++ emitText p (k0 + 1) ")")

private def showMethod (p : Pos) (body : List Stmt) : FunDecl :=
  { pos := p, name := "show",
    params := [{ pos := p, name := "this", mode := .ref, ty := .named p "This" },
               { pos := p, name := "out", mode := .refMut, ty := .app p "Buf" [.named p "U8"] }],
    ret := none, body := .block p (body ++ [.expr p (.unitLit p)]) }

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
    | "Show" =>
      pure (implOf p "Show" d.name d.tparams (showMethod p (← showFields p 0 d.name "this" d.fields)))
    | "Arbitrary" =>
      errAt p s!"not implemented yet: `@derive({tr})` (SPEC-v3 §3.6)"
    | "Codec" =>
      errAt p "not implemented yet: `@derive(Codec<F>)` (SPEC-v3 §3.6)"
    | _ =>
      if tr.startsWith "Codec" then errAt p "not implemented yet: `@derive(Codec<F>)` (SPEC-v3 §3.6)"
      errAt p s!"`{tr}` cannot be derived; derivable traits are Eq, Ord and Show (SPEC-v3 §3.6)"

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
    | "Show" =>
      -- `E.V` or `E.V(a, b)`, the variant's fields read under the smart cast
      let mut arms : List WhenSArm := []
      for (v, k) in d.variants.zipIdx do
        let ss ← showFields p (k * 100000) s!"{en}.{v.name}" "this" v.fields
        arms := arms ++ [WhenSArm.mk p [pat p en v] (.block p (ss ++ [.expr p (.unitLit p)]))]
      let body : List Stmt := [.expr p (.whenS p (I p "this") arms none)]
      pure (implOf p "Show" en d.tparams (showMethod p body))
    | "Arbitrary" =>
      errAt p s!"not implemented yet: `@derive({tr})` (SPEC-v3 §3.6)"
    | _ =>
      if tr.startsWith "Codec" then errAt p "not implemented yet: `@derive(Codec<F>)` (SPEC-v3 §3.6)"
      errAt p s!"`{tr}` cannot be derived; derivable traits are Eq, Ord and Show (SPEC-v3 §3.6)"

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
