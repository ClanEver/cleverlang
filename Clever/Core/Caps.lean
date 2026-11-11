import Clever.Syntax.AST
import Clever.Core.Core
import Clever.Core.Walk

/-!
# Clever.Core.Caps — capabilities and their models (SPEC-v3 §4.4, §4.6)

`cap class C models M { extern fun m(&this, ...) ... }` declares a capability type `C`
whose meaning is the ordinary data type `M` (its *model*), and members whose meaning is the
extension function `M.m` of the same signature (with `M` for `C`).

* **`desugar`** (Syntax, before `Elab`): the capability becomes a record type `C` with its
  model's fields (so it has its model's layout, and the model value can stand for it), and
  each member the top-level extern `C$m`. The `data` declaration keeps `capModel`, which is
  how `Elab` knows `C` is a capability: it refuses to construct one, to read its fields, to
  copy it, to put it in an array or a record, and it gives contracts the model view.
* **`run`** (Core, after `Elab`): checks that every member has its model function with the
  member's signature, checks affinity (a capability is never used by value), then
  substitutes the model (*model mode*, the default for every target, §4.6): the type `C`
  becomes `M`, every call of a member `C$m` a call of `M$m`, and the capability's record
  and members disappear. What remains is ordinary Core: every backend and the Lean model
  run it unchanged, and laws about functions over `&mut C` are laws about the model.

Owner: `effects`.
-/

namespace Clever.Core.Caps

/-! ## Syntax: `cap class` to a record and externs -/

/-- Expand every `cap class` (see the module doc). -/
def desugar (p : Syntax.Program) : Except String Syntax.Program := do
  let datas := p.decls.filterMap fun d => match d with
    | .data dd => some dd
    | _ => none
  let mut out : List Syntax.Decl := []
  for d in p.decls do
    match d with
    | .func f =>
      -- `fun main(io: Io)` (SPEC-v3 §4.5): the runtime lends the run's one `Io`, so `main`
      -- borrows its fields (`io.out.println(..)`); the parameter is `&mut Io`
      if f.name == "main" then
        let params := f.params.map fun q => match q.ty, q.mode with
          | .named _ "Io", .own => { q with mode := .refMut }
          | _, _ => q
        out := out ++ [.func { f with params }]
      else out := out ++ [d]
    | .data dd =>
      match dd.capModel with
      | none => out := out ++ [d]
      | some (mp, m) =>
        let some md := datas.find? (·.name == m)
          | throw (mp.errorAt s!"cap class {dd.name}: its model `{m}` is not a `data` type of this program")
        if md.capModel.isSome then
          throw (mp.errorAt s!"cap class {dd.name}: its model `{m}` is a capability; a model is plain data")
        let members := dd.capMembers.map fun f =>
          Syntax.Decl.func { f with name := dd.name ++ "$" ++ f.name }
        out := out ++ [.data { dd with fields := md.fields, capMembers := [] }] ++ members
    | _ => out := out ++ [d]
  pure { decls := out }

/-! ## Core: substitution of the model -/

section Subst
variable (ty : Ty → Ty) (callee : String → String) (rec : String → String)
  (args : List CallArg → List CallArg := id)

partial def substTy : Ty → Ty
  | .array e n => .array (substTy e) n
  | .slice e => .slice (substTy e)
  | .tuple ts => .tuple (ts.map substTy)
  | .adt n ts => .adt n (ts.map substTy)
  | t => ty t

mutual
partial def substE : Expr → Expr
  | .lit t v => .lit (substTy ty t) v
  | .boolLit t v => .boolLit (substTy ty t) v
  | .unit t => .unit (substTy ty t)
  | .var t n m => .var (substTy ty t) n m
  | .const t n => .const (substTy ty t) n
  | .unary t op a => .unary (substTy ty t) op (substE a)
  | .binary t p op l r => .binary (substTy ty t) p op (substE l) (substE r)
  | .cast t k a => .cast (substTy ty t) k (substE a)
  | .intrinsic t op as => .intrinsic (substTy ty t) op (as.map substE)
  | .call t p c as => .call (substTy ty t) p (callee c) ((args as).map substA)
  | .field t r rn n i => .field (substTy ty t) (substE r) (rec rn) n i
  | .index t p a i c => .index (substTy ty t) p (substE a) (substE i) c
  | .record t n fs => .record (substTy ty t) (rec n) (fs.map substE)
  | .arrayLit t es => .arrayLit (substTy ty t) (es.map substE)
  | .arrayRepeat t e n => .arrayRepeat (substTy ty t) (substE e) n
  | .ite t c a b => .ite (substTy ty t) (substE c) (substE a) (substE b)
  | .block t ss r => .block (substTy ty t) (ss.map substS) (substE r)
  | .unreachable t => .unreachable (substTy ty t)
  | .prim t p as => .prim (substTy ty t) p (as.map substE)
  | .tuple t es => .tuple (substTy ty t) (es.map substE)
  | .ofPlace t p => .ofPlace (substTy ty t) (substP p)
  | .sliceOp t p op ps as c => .sliceOp (substTy ty t) p op (ps.map substP) (as.map substE) c
  | .construct t v as => .construct (substTy ty t) v (as.map substE)
  | .cases t sc arms d =>
    .cases (substTy ty t) (substE sc) (arms.map fun a => match a with | .mk vs b => .mk vs (substE b))
      (d.map substE)
  | .variantField t e v f => .variantField (substTy ty t) (substE e) v f
  | .unwrapFail t p => .unwrapFail (substTy ty t) p

partial def substA : CallArg → CallArg
  | .val e => .val (substE e)
  | .ref p => .ref (substP p)
  | .refMut p => .refMut (substP p)
  | .refTemp e => .refTemp (substE e)

partial def substP : Place → Place
  | .var t n m => .var (substTy ty t) n m
  | .const t n => .const (substTy ty t) n
  | .index t p b i c => .index (substTy ty t) p (substP b) (substE i) c
  | .field t b rn n i => .field (substTy ty t) (substP b) (rec rn) n i
  | .sub t p b o n c => .sub (substTy ty t) p (substP b) (substE o) (substE n) c
  | .records t p b o n c => .records (substTy ty t) p (substP b) (substE o) (substE n) c

partial def substS : Stmt → Stmt
  | .let p n t m e => .let p n (substTy ty t) m (substE e)
  | .assign p pl v => .assign p (substP pl) (substE v)
  | .forRange p v w lo hi b => .forRange p v w (substE lo) (substE hi) (b.map substS)
  | .ret p e => .ret p (substE e)
  | .expr p e => .expr p (substE e)
  | .letTuple p ns e => .letTuple p (ns.map fun (n, t) => (n, substTy ty t)) (substE e)
  | .forChunks p par idx srcs b =>
    .forChunks p par idx (srcs.map fun c => ChunkBind.mk c.name (substP c.src) (substTy ty c.elem) c.n c.mode)
      (b.map substS)
  | .while p c m b => .while p (substE c) (m.map substE) (b.map substS)
  | .brk p => .brk p
end

def substFunc (f : Func) : Func :=
  { f with
    params := f.params.map fun q => { q with ty := substTy ty q.ty }
    ret := substTy ty f.ret
    body := f.body.map (substE ty callee rec args)
    requires := f.requires.map fun r => { r with clause := substE ty callee rec args r.clause }
    ensures := f.ensures.map fun e => { e with claim := substE ty callee rec args e.claim } }

end Subst

/-! ## Core: checks -/

/-- The capability a type is (or contains), if any. -/
partial def capIn (caps : List (String × String)) : Ty → Option String
  | .record n => if (caps.lookup n).isSome then some n else none
  | .array e _ | .slice e => capIn caps e
  | .tuple ts | .adt _ ts => ts.findSome? (capIn caps)
  | _ => none

/-- Affinity (§4.4): a capability is only ever borrowed. In a body, every occurrence of a
capability-typed value must be the place of a `&` / `&mut` argument (or the receiver of a
member); reading it by value would copy the one model value of a host resource. -/
def placeRoot : Place → String
  | .var _ n _ | .const _ n => n
  | .index _ _ b _ _ | .field _ b _ _ _ | .sub _ _ b _ _ _ | .records _ _ b _ _ _ => placeRoot b

mutual
partial def affineE (caps : List (String × String)) (fn : String) : Expr → Except String Unit
  | e => do
    let bad (what : String) : Except String Unit :=
      throw s!"function `{fn}`: capability `{what}` cannot be copied: pass it on as `&` or `&mut` (a capability is affine, SPEC-v3 §4.4)"
    match e with
    | .var t n _ => if (capIn caps t).isSome then bad n
    | .ofPlace t p => if (capIn caps t).isSome then bad (placeRoot p)
    | .call _ _ _ args => for a in args do
        match a with
        | .val e | .refTemp e => affineE caps fn e
        | .ref p | .refMut p => affineP caps fn p
    | .unary _ _ a | .cast _ _ a | .arrayRepeat _ a _ => affineE caps fn a
    | .binary _ _ _ l r | .index _ _ l r _ => do affineE caps fn l; affineE caps fn r
    | .field _ r _ _ _ => affineE caps fn r
    | .intrinsic _ _ as | .record _ _ as | .arrayLit _ as | .prim _ _ as | .tuple _ as =>
      for a in as do affineE caps fn a
    | .ite _ c a b => do affineE caps fn c; affineE caps fn a; affineE caps fn b
    | .block _ ss r => do
      for s in ss do affineS caps fn s
      affineE caps fn r
    | .sliceOp _ _ _ ps as _ => do
      for p in ps do affineP caps fn p
      for a in as do affineE caps fn a
    | .construct _ _ as => for a in as do affineE caps fn a
    | .cases _ sc arms d => do
      affineE caps fn sc
      for a in arms do match a with | .mk _ b => affineE caps fn b
      if let some d := d then affineE caps fn d
    | .variantField _ e _ _ => affineE caps fn e
    | _ => pure ()

partial def affineP (caps : List (String × String)) (fn : String) : Place → Except String Unit
  | .var .. | .const .. => pure ()
  | .index _ _ b i _ => do affineP caps fn b; affineE caps fn i
  | .field _ b _ _ _ => affineP caps fn b
  | .sub _ _ b o n _ | .records _ _ b o n _ => do
    affineP caps fn b; affineE caps fn o; affineE caps fn n

partial def affineS (caps : List (String × String)) (fn : String) : Stmt → Except String Unit
  | .let _ n t _ e => do
    if (capIn caps t).isSome then
      throw s!"function `{fn}`: `{n}` would hold a capability; a capability is only ever borrowed (SPEC-v3 §4.4)"
    affineE caps fn e
  | .assign _ p v => do affineP caps fn p; affineE caps fn v
  | .forRange _ _ _ lo hi b => do
    affineE caps fn lo; affineE caps fn hi
    for s in b do affineS caps fn s
  | .ret _ e | .expr _ e | .letTuple _ _ e => affineE caps fn e
  | .forChunks _ _ _ srcs b => do
    for c in srcs do affineP caps fn c.src
    for s in b do affineS caps fn s
  | .while _ c m b => do
    affineE caps fn c
    if let some m := m then affineE caps fn m
    for s in b do affineS caps fn s
  | .brk _ => pure ()
end

/-- The member function of model `m` that gives member `C$x` its meaning: `m$x`. -/
def modelFn (c m member : String) : String := m ++ "$" ++ (member.drop (c.length + 1)).toString

/-- `pure extern fun f(..) models g` (SPEC-v3 §4.7): `g` is a logic function with `f`'s
signature, and in model mode (the default for every target) every call of `f` is a call of
`g`, so `f = g` holds by construction there and is assumed of the foreign symbol. -/
def externModels (p : Program) : Except String Program := do
  let ms := p.funcs.filterMap fun f => f.models.map (f, ·)
  if ms.isEmpty then return p
  for (f, g) in ms do
    let some gf := p.findFunc? g
      | throw (f.pos.errorAt s!"pure extern fun {f.name}: its model `{g}` is not a function of this program")
    if gf.isExtern then
      throw (f.pos.errorAt s!"pure extern fun {f.name}: its model `{g}` is an extern; a model is a Clever function")
    if gf.isPartial then
      throw (f.pos.errorAt s!"pure extern fun {f.name}: its model `{g}` must be logic (not `partial`)")
    let want := f.params.map fun q => (q.mode, q.ty)
    let got := gf.params.map fun q => (q.mode, q.ty)
    if want != got || f.ret != gf.ret then
      throw (f.pos.errorAt s!"pure extern fun {f.name}: model signature mismatch: `{g}` must take {", ".intercalate (want.map fun (md, t) => md.toString ++ toString t)} and return {f.ret}")
  let callee : String → String := fun n => ((ms.find? (·.1.name == n)).map (·.2)).getD n
  pure { p with
    funcs := p.funcs.map (substFunc id callee id id)
    laws := p.laws.map fun l => { l with claim := substE id callee id id l.claim } }

/-! ## Host mode (`--caps=host`, SPEC-v3 §4.6, §4.9)

A capability is the host's: it has no value in the program. Every parameter of a capability
type disappears (an export's capability parameters take no argument on the ABI: the host is
the authority for the module it loads), so does every argument of one, and a member call is
a call of the member's host symbol (`@symbol("sym")`, default `C_m`) without the receiver.
Affinity guarantees that capabilities occur nowhere else. Contracts are about the model: an
`ensures` that mentions a capability is dropped (it was proven of the model, §4.7), a
`requires` that reads one cannot be checked against the host and is an error, and laws are
left out (a host build is code only; they are proven in model mode). -/

/-- The host symbol of member `C$m`. -/
def hostSymbol (c : String) (f : Func) : String :=
  f.hostSymbol.getD (c ++ "_" ++ (f.name.drop (c.length + 1)).toString)

/-- Does contract clause `e` of `f` read a capability? Contracts see a capability
parameter as its model (§4.6), so this asks whether `e` names such a parameter. -/
def mentionsCap (caps : List (String × String)) (f : Func) (e : Expr) : Bool :=
  let names := (f.params.filter fun q => (capIn caps q.ty).isSome).map (·.name)
  let named : Place → Bool := fun p => names.contains (placeRoot p)
  !names.isEmpty && foldExpr (fun acc x => acc || match x with
    | .var _ n _ => names.contains n
    | .ofPlace _ p => named p
    | .call _ _ _ as => as.any fun
      | .ref p | .refMut p => named p
      | _ => false
    | _ => false) false e

/-- Check the members, then erase the capabilities (see above). -/
def runHost (p : Program) (caps : List (String × String)) : Except String Program := do
  let isMember (f : Func) : Option (String × String) :=
    caps.find? fun (c, _) => f.isExtern && f.name.startsWith (c ++ "$")
  let syms := p.funcs.filterMap fun f => (isMember f).map fun (c, _) => (f.name, hostSymbol c f)
  for (n, sym) in syms do
    if p.funcs.any (·.name == sym) || (syms.filter (·.2 == sym)).length > 1 then
      let some f := p.findFunc? n | continue
      throw (f.pos.errorAt s!"host symbol `{sym}` of `{n}` is also the name of another function or member")
  let callee : String → String := fun n => (syms.lookup n).getD n
  let keep : CallArg → Bool := fun
    | .ref q | .refMut q => (capIn caps q.ty).isNone
    | .val e | .refTemp e => (capIn caps e.ty).isNone
  let args : List CallArg → List CallArg := (·.filter keep)
  let mut funcs : List Func := []
  for f in p.funcs do
    for r in f.requires do
      if mentionsCap caps f r.clause then
        throw (r.pos.errorAt s!"function `{f.name}`: a `requires` that reads a capability cannot be checked in a `--caps=host` build (the capability is the host's)")
    let f' := substFunc id callee id args { f with ensures := f.ensures.filter (!mentionsCap caps f ·.claim) }
    let ensures := f'.ensures
    let params := f'.params.filter fun q => (capIn caps q.ty).isNone
    match isMember f with
    | some _ => funcs := funcs ++ [{ f' with name := callee f.name, params, ensures, isPure := false }]
    | none => funcs := funcs ++ [{ f' with params, ensures }]
  pure { p with
    datas := p.datas.filter fun d => (caps.lookup d.name).isNone
    funcs, laws := [] }

/-! ## World capabilities (SPEC-v3 §4.4: `Io` and its fields)

On every target, model mode included, a member of a world capability runs the host: the
member is the extern named by its host symbol, with its receiver (the model value, which
the host keeps up to date) and the model type for the capability. `worldModels` records
each symbol's model function, which the Lean model calls instead (state passing). `main`
with an `Io` parameter is the program's entry, the export `clever_main`. -/

def worldSubst (p : Program) (wc : List (String × String)) : Except String Program := do
  let toModel : Ty → Ty := fun t => match t with
    | .record n => .record ((wc.lookup n).getD n)
    | t => t
  let isMember (f : Func) : Option (String × String) :=
    wc.find? fun (c, _) => f.isExtern && f.name.startsWith (c ++ "$")
  let syms := p.funcs.filterMap fun f => (isMember f).map fun (c, m) =>
    (f.name, hostSymbol c f, modelFn c m f.name)
  let entry := p.funcs.find? fun f => f.name == "main" && f.params.any (·.ty == .record "Io")
  let callee : String → String := fun n =>
    if n == "main" && entry.isSome then "clever_main"
    else ((syms.find? (·.1 == n)).map (·.2.1)).getD n
  let rec_ : String → String := fun n => (wc.lookup n).getD n
  let funcs := p.funcs.map fun f =>
    let f' := substFunc toModel callee rec_ id f
    match isMember f with
    | some _ => { f' with name := callee f.name, isPure := false }
    | none => if f.name == "main" && entry.isSome then { f' with name := "clever_main", isExport := true } else f'
  let substField (fd : FieldDef) : FieldDef := { fd with ty := substTy toModel fd.ty }
  pure { p with
    datas := (p.datas.filter fun d => (wc.lookup d.name).isNone).map fun d =>
      { d with fields := d.fields.map substField
               variants := d.variants.map fun v => { v with fields := v.fields.map substField } }
    funcs
    laws := p.laws.map fun l => { l with
      params := l.params.map fun q => { q with ty := substTy toModel q.ty }
      claim := substE toModel callee rec_ id l.claim }
    worldModels := syms.map fun (_, sym, g) => (sym, g) }

/-- Check the members' model functions and affinity, then substitute the models
(model mode). `p.caps` lists `(capability, model)`. -/
def run (p : Program) (host : Bool := false) : Except String Program := do
  for f in p.funcs do
    if f.existsProof.isSome && !f.isPure then
      throw (f.pos.errorAt s!"extern fun {f.name}: `exists by` is only allowed on a `pure extern fun` (SPEC-v3 §4.7)")
  let p ← externModels p
  if p.caps.isEmpty then return p
  let caps := p.caps
  let toModel : Ty → Ty := fun t => match t with
    | .record n => .record ((caps.lookup n).getD n)
    | t => t
  let isMember (f : Func) : Option (String × String) :=
    caps.find? fun (c, _) => f.isExtern && f.name.startsWith (c ++ "$")
  -- every member has its meaning: `M$m` with the member's signature, `M` for `C`
  for f in p.funcs do
    if let some (c, m) := isMember f then
      let g := modelFn c m f.name
      let member := (f.name.drop (c.length + 1)).toString
      let some gf := p.findFunc? g
        | throw (f.pos.errorAt s!"cap class {c}: member `{member}` has no model function: declare `fun {m}.{member}(..)` with the member's signature (`{m}` for `{c}`)")
      let want := f.params.map fun q => (q.mode, substTy toModel q.ty)
      let got := gf.params.map fun q => (q.mode, q.ty)
      if want != got || substTy toModel f.ret != gf.ret then
        throw (gf.pos.errorAt s!"cap class {c}: model signature mismatch: `{m}.{member}` must take {", ".intercalate (want.map fun (md, t) => md.toString ++ toString t)} and return {substTy toModel f.ret}, as member `{member}` does (with `{m}` for `{c}`)")
      if gf.isPartial then
        throw (gf.pos.errorAt s!"cap class {c}: the model function `{m}.{member}` must be logic (not `partial`)")
  -- affinity, in every body (contracts are specifications and see the model, §4.6)
  for f in p.funcs do
    if let some b := f.body then affineE caps f.name b
  -- SPEC-v3 §4.5 rule 1: only `main` receives `Io`
  if !p.worldCaps.isEmpty then
    for f in p.funcs do
      if f.name != "main" && f.params.any (·.ty == .record "Io") then
        throw (f.pos.errorAt s!"`{f.name}` takes an `Io`: only `main(io: Io)` receives it (SPEC-v3 §4.5); pass the capability it needs, such as `io.out` as `&mut Out`")
  let world := caps.filter fun (c, _) => p.worldCaps.contains c
  let caps := caps.filter fun (c, _) => !p.worldCaps.contains c
  if host then return ← worldSubst (← runHost p caps) world
  -- model mode: `C` is `M`, members are their model functions
  let toModel : Ty → Ty := fun t => match t with
    | .record n => .record ((caps.lookup n).getD n)
    | t => t
  let isMember (f : Func) : Option (String × String) :=
    caps.find? fun (c, _) => f.isExtern && f.name.startsWith (c ++ "$")
  let callee : String → String := fun n =>
    match caps.find? fun (c, _) => n.startsWith (c ++ "$") with
    | some (c, m) => modelFn c m n
    | none => n
  let rec_ : String → String := fun n => (caps.lookup n).getD n
  let funcs := p.funcs.filter (isMember · |>.isNone)
  worldSubst { p with
    datas := p.datas.filter fun d => (caps.lookup d.name).isNone
    funcs := funcs.map (substFunc toModel callee rec_ id)
    laws := p.laws.map fun l => { l with
      params := l.params.map fun q => { q with ty := substTy toModel q.ty }
      claim := substE toModel callee rec_ id l.claim } } world

end Clever.Core.Caps
