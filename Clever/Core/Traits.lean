import Clever.Syntax.AST

/-!
# Clever.Core.Traits — traits and impls as functions (SPEC-v3 §3.4)

Owner: `poly`. Runs on the surface AST after `Instantiate`, before Elab.

A trait method `m` of `trait Tr` becomes the generic function `Tr.m` with the type parameter
`This: Tr` (its default body, or none: `FunDecl.traitReq`). The method `m` of
`impl Tr for H` becomes the monomorphic function named like the instance of `Tr.m` at `H`,
`Tr.m<H>`, with `This` replaced by `H` in its signature. A call of a trait method at a type
is then an ordinary generic call: Elab names the instance `Tr.m<H>` (or `Tr.m<T>` on a type
parameter), and Mono finds the impl's function under that name, or, for a default method the
impl does not override, copies the default body at `H`. Resolution is that name lookup: no
search, no backtracking.

Coherence (each checked here, at the `impl`): the trait exists; at most one impl per
(trait, head); the head is a named type (a record, an enum or a built-in scalar; never a
type parameter, so no blanket impls); the impl gives every method without a default, may
override defaults, and defines nothing else. Signatures are compared by Elab.
-/

namespace Clever.Core.Traits

open Clever (Pos)
open Clever.Syntax

/-- A trait as Elab and the Lean model see it: its methods, each with "has a default". -/
structure TraitInfo where
  pos     : Pos
  name    : String
  methods : List (String × Bool)
  /-- Its supertraits, transitively (SPEC-v3 §3.4). -/
  supers  : List String := []
  /-- Its associated constants (methods read as `T.NAME`). -/
  consts  : List String := []
  deriving Repr, Inhabited

/-- An impl: trait, head type name, position. -/
structure ImplInfo where
  pos   : Pos
  trait : String
  /-- The head's type constructor: `Rect`, `U64`, `Box`. -/
  head  : String
  /-- A generic impl `impl<T: B> Tr for Box<T>` (SPEC-v3 §3.4): its type parameters, their
  bounds and the head as written; its methods are generic functions `Tr.m<Box<T>>`. -/
  tparams : List String := []
  bounds  : List (String × List String) := []
  headTy  : TypeExpr := .named {} ""
  /-- How the head is written in the names of the impl's functions: `Rect`, `Box<T>`. -/
  headName : String := ""
  deriving Repr, Inhabited

def errAt {α} (p : Pos) (msg : String) : Except String α := throw (p.errorAt msg)

/-- The function implementing method `m` of trait `tr` for head `h`. -/
def implName (tr m h : String) : String := s!"{tr}.{m}<{h}>"

/-- A head type as `Ty.toString` writes it (`Box<T>`, `Pair<A, U32>`), for the names of a
generic impl's functions; `none` for a head this stage does not take. -/
partial def headText : TypeExpr → Option String
  | .named _ n => some n
  | .app _ n as => do
    let xs ← as.mapM headText
    pure s!"{n}<{", ".intercalate xs}>"
  | _ => none

/-! ## Unqualified calls of a trait's own methods

Inside a trait (default bodies, laws) `compare(this, other)` and `empty()` call the trait's
methods (SPEC-v3 §3.1): they become `this.compare(other)` and `This.empty()`, which Elab
resolves like any trait method call. -/

mutual
partial def qualE (ms : List (String × Bool)) (this : String) : Expr → Expr
  | .call p f as =>
    let as' := as.map (qualA ms this)
    match ms.lookup f with
    | some true =>
      match as' with
      | a :: rest => .methodCall p a.value f rest
      | [] => .call p f as'
    | some false => .methodCall p (.ident p this) f as'
    | none => .call p f as'
  | .tyCall p f ts as => .tyCall p f ts (as.map (qualA ms this))
  | .methodCall p r m as => .methodCall p (qualE ms this r) m (as.map (qualA ms this))
  | .unary p o a => .unary p o (qualE ms this a)
  | .binary p o a b => .binary p o (qualE ms this a) (qualE ms this b)
  | .field p r n => .field p (qualE ms this r) n
  | .index p a i => .index p (qualE ms this a) (qualE ms this i)
  | .ifE p c a b => .ifE p (qualE ms this c) (qualE ms this a) (b.map (qualE ms this))
  | .whenE p arms e =>
    .whenE p (arms.map fun (.mk q c b) => WhenArm.mk q (qualE ms this c) (qualE ms this b))
      (e.map (qualE ms this))
  | .block p ss => .block p (ss.map (qualS ms this))
  | .arrayLit p es => .arrayLit p (es.map (qualE ms this))
  | .arrayRepeat p e n => .arrayRepeat p (qualE ms this e) n
  | .tuple p es => .tuple p (es.map (qualE ms this))
  | .tupleField p r k => .tupleField p (qualE ms this r) k
  | .safeMember p r n as => .safeMember p (qualE ms this r) n (as.map (·.map (qualA ms this)))
  | .elvis p a b => .elvis p (qualE ms this a) (qualE ms this b)
  | .tryE p e => .tryE p (qualE ms this e)
  | .unwrap p e => .unwrap p (qualE ms this e)
  | .isE p e n q => .isE p (qualE ms this e) n q
  | .whenS p subj arms el =>
    .whenS p (qualE ms this subj) (arms.map fun (.mk q ps b) => WhenSArm.mk q ps (qualE ms this b))
      (el.map (qualE ms this))
  | .lambda p ps ss => .lambda p ps (ss.map (qualS ms this))
  | e => e

partial def qualA (ms : List (String × Bool)) (this : String) : Arg → Arg
  | .mk p n v => .mk p n (qualE ms this v)

partial def qualS (ms : List (String × Bool)) (this : String) : Stmt → Stmt
  | .valDecl p n t e => .valDecl p n t (qualE ms this e)
  | .varDecl p n t e => .varDecl p n t (qualE ms this e)
  | .assign p lv op v => .assign p lv op (qualE ms this v)
  | .forRange p v t lo hi b => .forRange p v t (qualE ms this lo) (qualE ms this hi) (b.map (qualS ms this))
  | .lanesFor p fp v t lo hi b =>
    .lanesFor p fp v t (qualE ms this lo) (qualE ms this hi) (b.map (qualS ms this))
  | .whileLoop p c m b => .whileLoop p (qualE ms this c) (m.map (qualE ms this)) (b.map (qualS ms this))
  | .ret p v => .ret p (v.map (qualE ms this))
  | .expr p e => .expr p (qualE ms this e)
  | .valTuple p ps e => .valTuple p ps (qualE ms this e)
  | s => s
end

def qualBody (ms : List (String × Bool)) (this : String) : FunBody → FunBody
  | .expr e => .expr (qualE ms this e)
  | .block p ss => .block p (ss.map (qualS ms this))
  | .none => .none

/-- The name `This` in an expression (`This.empty()`) replaced by the head's name. -/
partial def substThisE (h : String) (e : Expr) : Expr :=
  match e with
  | .methodCall p (.ident q "This") m as => .methodCall p (.ident q h) m (as.map fun (.mk ap n v) => .mk ap n (substThisE h v))
  | .methodCall p r m as => .methodCall p (substThisE h r) m (as.map fun (.mk ap n v) => .mk ap n (substThisE h v))
  | .call p f as => .call p f (as.map fun (.mk ap n v) => .mk ap n (substThisE h v))
  | .binary p o a b => .binary p o (substThisE h a) (substThisE h b)
  | .unary p o a => .unary p o (substThisE h a)
  | .ifE p c a b => .ifE p (substThisE h c) (substThisE h a) (b.map (substThisE h))
  | .field p r n => .field p (substThisE h r) n
  | .index p a i => .index p (substThisE h a) (substThisE h i)
  | e => e

/-- `This` replaced by `h` in a type. -/
partial def substThis (h : TypeExpr) : TypeExpr → TypeExpr
  | .named _ "This" => h
  | .array p e l => .array p (substThis h e) l
  | .app p n as => .app p n (as.map (substThis h))
  | .tuple p ts => .tuple p (ts.map (substThis h))
  | t => t

/-- The builtin scalar type names an impl may be for. -/
def scalarNames : List String :=
  ["Bool", "U8", "U16", "U32", "U64", "U128", "I8", "I16", "I32", "I64", "I128"]

/-- The supertraits of `t`, transitively, in order; an error on a cycle or an unknown name. -/
partial def superClosure (traits : List TraitDecl) (t : TraitDecl) (path : List String := []) :
    Except String (List String) := do
  if path.contains t.name then
    errAt t.pos s!"trait `{t.name}` is its own supertrait ({" : ".intercalate ((path.reverse ++ [t.name]))})"
  let mut out : List String := []
  for s in t.supers do
    let some sd := traits.find? (·.name == s)
      | errAt t.pos s!"unknown supertrait `{s}` of trait `{t.name}`"
    for x in (← superClosure traits sd (t.name :: path)) ++ [s] do
      unless out.contains x do out := out ++ [x]
  return out

/-- The methods a trait's body may call unqualified: its own and its supertraits', each with
"has a receiver". -/
def ownMethods (traits : List TraitDecl) (t : TraitDecl) (supers : List String) :
    List (String × Bool) :=
  (t :: supers.filterMap fun s => traits.find? (·.name == s)).flatMap fun d =>
    d.methods.map fun m => (m.name, m.params.head?.any (·.name == "this"))

/-- Does a type mention `This`? -/
partial def mentionsThis : TypeExpr → Bool
  | .named _ "This" => true
  | .array _ e _ | .optional _ e => mentionsThis e
  | .app _ _ as | .tuple _ as => as.any mentionsThis
  | .fn _ ps r _ => ps.any (mentionsThis ·.2) || mentionsThis r
  | _ => false

/-- `data C(val v: T) : Tr by v` (SPEC-v3 §3.4): the impl of `Tr` for `C` whose methods
unwrap every `This` argument to its field, call `T`'s method, and rewrap a `This` result
through the constructor `C(..)` (so whatever `C` checks is checked again). -/
def delegateImpl (traits : List TraitDecl) (d : DataDecl) (p : Pos) (tr f : String) :
    Except String Decl := do
  let some t := traits.find? (·.name == tr)
    | errAt p s!"unknown trait `{tr}` in `{tr} by {f}`"
  let [fd] := d.fields
    | errAt p s!"`{tr} by {f}`: delegation needs a record with a single field (SPEC-v3 §3.4); `{d.name}` has {d.fields.length}"
  unless fd.name == f do errAt p s!"`{d.name}` has no field `{f}`"
  unless d.tparams.isEmpty do errAt p s!"not implemented yet: delegation on the generic record `{d.name}`"
  let head : TypeExpr := .named p d.name
  let fieldTy := fd.ty
  let mut ms : List FunDecl := []
  for m in t.methods do
    let isThis (te : TypeExpr) : Bool := match te with | .named _ "This" => true | _ => false
    for q in m.params do
      if mentionsThis q.ty && !isThis q.ty then
        errAt p s!"`{tr}.{m.name}` takes a container of `This`, so `{tr}` cannot be delegated (SPEC-v3 §3.4)"
    if (m.ret.map fun r => mentionsThis r && !isThis r).getD false then
      errAt p s!"`{tr}.{m.name}` builds a container of `This`, so `{tr}` cannot be delegated (SPEC-v3 §3.4)"
    let args : List Arg := m.params.map fun q =>
      .mk p none (if isThis q.ty then .field p (.ident p q.name) f else .ident p q.name)
    let call : Expr := match args with
      | a :: rest =>
        if (m.params.head?.any (·.name == "this")) then .methodCall p a.value m.name rest
        else .methodCall p (.ident p "This$field") m.name args
      | [] => .methodCall p (.ident p "This$field") m.name []
    let call := match fieldTy with
      | .named fp n => match call with
        | .methodCall q (.ident _ "This$field") mn as => .methodCall q (.ident fp n) mn as
        | c => c
      | _ => call
    let body : Expr := if (m.ret.map isThis).getD false then .call p d.name [.mk p none call] else call
    ms := ms ++ [{ m with pos := p, params := m.params.map (fun q => { q with ty := substThis head q.ty }),
                          ret := m.ret.map (substThis head), body := .expr body, traitReq := false }]
  return .impl { pos := p, trait := tr, head, methods := ms }

/-- Desugar every `trait` and `impl` of `prog` (see the module doc). -/
def desugar (prog : Program) : Except String (Program × List TraitInfo × List ImplInfo) := do
  let traits0 : List TraitDecl := prog.decls.filterMap fun | .trait d => some d | _ => none
  -- `by` delegation: an impl like any other (SPEC-v3 §3.4)
  let prog : Program := { decls := ← prog.decls.flatMapM fun d => match d with
    | .data dd => do pure (.data dd :: (← dd.delegates.mapM fun (p, tr, f) => delegateImpl traits0 dd p tr f))
    | d => pure [d] }
  let traits : List TraitDecl := prog.decls.filterMap fun | .trait d => some d | _ => none
  let typeNames : List String := prog.decls.filterMap fun
    | .data d => some d.name | .enum d => some d.name | _ => none
  let mut supersOf : List (String × List String) := []
  for t in traits do supersOf := supersOf ++ [(t.name, ← superClosure traits t)]
  let mut infos : List TraitInfo := []
  let mut impls : List ImplInfo := []
  let mut out : Array Decl := #[]
  for d in prog.decls do
    match d with
    | .trait t =>
      let mut seen : List String := []
      let mut fs : Array Decl := #[]
      for m in t.methods do
        if seen.contains m.name then errAt m.pos s!"trait `{t.name}` declares `{m.name}` twice"
        seen := m.name :: seen
        unless m.tparams.isEmpty do
          errAt m.pos s!"not implemented yet: type parameters on trait method `{t.name}.{m.name}`"
        if m.isExport || m.isExtern || m.hw.isSome || m.isConst then
          errAt m.pos s!"trait method `{t.name}.{m.name}` cannot be `export`, `extern`, `const` or `@hw`"
        if let some q := (m.params.drop 1).find? (·.name == "this") then
          errAt q.pos s!"`this` must be the first parameter of `{t.name}.{m.name}`"
        if m.ret.isNone && !m.traitReq then
          if let .expr _ := m.body then
            errAt m.pos s!"trait method `{t.name}.{m.name}`: declare its result type"
        let gname := t.name ++ "." ++ m.name
        let sups := (supersOf.lookup t.name).getD []
        let bs : List (String × List String) := [("This", sups ++ [t.name])]
        let body := qualBody (ownMethods traits t sups) "This" m.body
        fs := fs.push (.func { m with name := gname, tparams := [(t.pos, "This")], bounds := bs, body })
      infos := infos ++ [{ pos := t.pos, name := t.name,
                           methods := t.methods.map (fun m => (m.name, !m.traitReq)),
                           supers := (supersOf.lookup t.name).getD [],
                           consts := (t.methods.filter (·.assocConst)).map (·.name) }]
      out := out ++ fs
    | .impl i =>
      let some t := traits.find? (·.name == i.trait)
        | errAt i.pos s!"unknown trait `{i.trait}` in `impl {i.trait} for ..`"
      let tps := i.tparams.map (·.2)
      -- the head: a type name, or a generic type at arguments (a generic impl, §3.4)
      let (hp, h) ← match i.head with
        | .named hp h => pure (hp, h)
        | .app hp h _ => pure (hp, h)
        | _ => errAt i.pos s!"`impl {i.trait} for ..`: the head must be a type name or a generic type `H<T, ..>`"
      let some hname := headText i.head
        | errAt hp s!"`impl {i.trait} for ..`: the arguments of the head must be type names or type parameters"
      unless typeNames.contains h || scalarNames.contains h do
        errAt hp s!"`impl {i.trait} for {h}`: `{h}` is not a type declared here or a built-in scalar (impls for type parameters, blanket impls, are not allowed, SPEC-v3 §3.4 rule 3)"
      -- rule 4: a generic impl's bounds are on the head's own parameters, which it names
      for (v, _) in i.bounds do
        unless tps.contains v do
          errAt i.pos s!"`impl {i.trait} for {hname}`: the bound on `{v}` is not on a type parameter of the impl"
      for (tp, v) in i.tparams do
        unless (hname.splitOn v).length > 1 do
          errAt tp s!"type parameter `{v}` of `impl {i.trait} for {hname}` does not occur in the head (SPEC-v3 §3.4 rule 4)"
      if let some o := impls.find? fun o => o.trait == i.trait && o.head == h then
        errAt i.pos s!"a second `impl {i.trait} for {h}` (the first is at {o.pos}); at most one impl per trait and type (SPEC-v3 §3.4 rule 1)"
      for m in i.methods do
        unless t.methods.any (·.name == m.name) do
          errAt m.pos s!"`impl {i.trait} for {h}` defines `{m.name}`, which trait `{i.trait}` does not declare"
        if (i.methods.filter (·.name == m.name)).length > 1 then
          errAt m.pos s!"`impl {i.trait} for {h}` defines `{m.name}` twice"
        unless m.tparams.isEmpty do
          errAt m.pos s!"not implemented yet: type parameters on impl method `{m.name}`"
      for tm in t.methods do
        if tm.traitReq && !(i.methods.any (·.name == tm.name)) then
          errAt i.pos s!"`impl {i.trait} for {h}` does not define `{tm.name}`, which has no default"
      for (lp, ln, _, _) in i.laws do
        unless t.laws.any (·.name == ln) do
          errAt lp s!"trait `{i.trait}` has no law `{ln}`"
      impls := impls ++ [{ pos := i.pos, trait := i.trait, head := h, tparams := tps,
                           bounds := i.bounds, headTy := i.head, headName := hname }]
      let sups := (supersOf.lookup t.name).getD []
      let own := ownMethods traits t sups
      -- a generic impl's methods are generic functions; the defaults it does not override
      -- are copied in (Mono copies them for a plain impl)
      let copied := if tps.isEmpty then [] else
        (t.methods.filter fun tm => !tm.traitReq && !i.methods.any (·.name == tm.name))
      for m in i.methods ++ copied do
        let params := m.params.map fun q => { q with ty := substThis i.head q.ty }
        let fname := implName i.trait m.name hname
        let ret := m.ret.map (substThis i.head)
        let body := if copied.any (·.name == m.name) && !i.methods.any (·.name == m.name)
          then qualBody own "This" m.body else m.body
        out := out.push (.func { m with name := fname, params, ret, body,
                                        tparams := i.tparams, bounds := i.bounds })
      -- SPEC-v3 §3.4: each law of the trait, stated for a plain impl's head (proven when the
      -- impl gives a proof; otherwise tested like any law)
      if tps.isEmpty then
        for l in t.laws do
          let proof := i.laws.find? (·.2.1 == l.name)
          let params := l.params.map fun q => { q with ty := substThis i.head q.ty }
          let claim := qualE own h l.claim
          let claim := substThisE h claim
          out := out.push (.law { l with name := implName i.trait l.name hname, params, claim,
                                         proof := proof.map (·.2.2.1),
                                         proofPos := (proof.map (·.2.2.2)).getD l.proofPos })
    | d => out := out.push d
  -- an impl of a trait needs the impls of its supertraits for the same head (§3.4)
  for i in impls do
    for s in (supersOf.lookup i.trait).getD [] do
      unless impls.any fun o => o.trait == s && o.head == i.head do
        errAt i.pos s!"`impl {i.trait} for {i.headName}` needs `impl {s} for {i.head}`: `{s}` is a supertrait of `{i.trait}`"
  -- a trait law is checked for a declared law parameter type
  for t in traits do
    for l in t.laws do
      if (traits.filter fun o => o.laws.any (·.name == l.name) && o.name == t.name).length > 1 ||
         (t.laws.filter (·.name == l.name)).length > 1 then
        errAt l.pos s!"trait `{t.name}` declares law `{l.name}` twice"
  return ({ decls := out.toList }, infos, impls)

end Clever.Core.Traits
