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
  deriving Repr, Inhabited

/-- An impl: trait, head type name, position. -/
structure ImplInfo where
  pos   : Pos
  trait : String
  head  : String
  deriving Repr, Inhabited

def errAt {α} (p : Pos) (msg : String) : Except String α := throw (p.errorAt msg)

/-- The function implementing method `m` of trait `tr` for head `h`. -/
def implName (tr m h : String) : String := s!"{tr}.{m}<{h}>"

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

/-- Desugar every `trait` and `impl` of `prog` (see the module doc). -/
def desugar (prog : Program) : Except String (Program × List TraitInfo × List ImplInfo) := do
  let traits : List TraitDecl := prog.decls.filterMap fun | .trait d => some d | _ => none
  let typeNames : List String := prog.decls.filterMap fun
    | .data d => some d.name | .enum d => some d.name | _ => none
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
        let bs : List (String × List String) := [("This", [t.name])]
        fs := fs.push (.func { m with name := gname, tparams := [(t.pos, "This")], bounds := bs })
      infos := infos ++ [{ pos := t.pos, name := t.name,
                           methods := t.methods.map fun m => (m.name, !m.traitReq) }]
      out := out ++ fs
    | .impl i =>
      let some t := traits.find? (·.name == i.trait)
        | errAt i.pos s!"unknown trait `{i.trait}` in `impl {i.trait} for ..`"
      let .named hp h := i.head
        | errAt i.pos s!"not implemented yet: `impl {i.trait}` for a type with arguments (a generic impl); the head must be a type name"
      unless typeNames.contains h || scalarNames.contains h do
        errAt hp s!"`impl {i.trait} for {h}`: `{h}` is not a type declared here or a built-in scalar (impls for type parameters, blanket impls, are not allowed, SPEC-v3 §3.4 rule 3)"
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
      impls := impls ++ [{ pos := i.pos, trait := i.trait, head := h }]
      for m in i.methods do
        let params := m.params.map fun q => { q with ty := substThis i.head q.ty }
        let fname := implName i.trait m.name h
        let ret := m.ret.map (substThis i.head)
        out := out.push (.func { m with name := fname, params, ret })
    | d => out := out.push d
  return ({ decls := out.toList }, infos, impls)

end Clever.Core.Traits
