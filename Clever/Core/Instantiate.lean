import Clever.Syntax.AST

/-!
# Clever.Core.Instantiate — modules and instances (SPEC-v2 §3.2)

Owner: `generics`. Runs on the surface AST, before elaboration (`Elab.elabProgram` calls
`run` first). For each `instance X = Name(e1, ..., ek)` every declaration `d` of module
`Name` is copied as the top-level declaration `X.d`, and each parameter `P` becomes the
constant `const X.P: T = ei`. Inside a copy, a name that is not bound locally and names a
member of the module (a declaration or a parameter) is rewritten to `X.name`; other names
are left for Elab, so they resolve to top-level declarations. Locals shadow members, members
shadow top-level declarations (§3.1).

Everywhere (top level and inside modules) `Y.d` with `Y` an instance becomes the name
`Y.d`: `Y.f(args)` (parsed as a method call) becomes a call of `Y.f`, `Y.C` (a field read)
the constant `Y.C`, and the types `Y.R` and lengths `Y.N` (parsed as dotted names) are
checked. An unknown member is an error; a module may not use an instance of itself.

A module that is never instantiated is still walked (so its references to instances are
resolved and checked), but not type-checked: only the copies reach Elab.

The result contains no `module` or `instance` declaration. Copies keep the module's source
positions; Elab adds `in instance X` to an error inside one.
-/

namespace Clever.Core.Instantiate

open Clever (Pos)
open Clever.Syntax

/-- What the renaming of one declaration needs. -/
structure Env where
  /-- Every instance: (name, module name, member names of the module). -/
  insts   : List (String × String × List String) := []
  /-- The module being copied (`none` at top level). -/
  module  : Option String := none
  /-- Its members (declarations and parameters), renamed to `pfx ++ name`. -/
  members : List String := []
  pfx     : String := ""
  /-- Names bound locally at this point (parameters, `val`, `var`, loop variables). -/
  locals  : List String := []

abbrev M := Except String

def errAt {α} (p : Pos) (msg : String) : M α := throw (p.errorAt msg)

def Env.bind (env : Env) (ns : List String) : Env := { env with locals := ns ++ env.locals }

/-- An unqualified name, as seen from inside the module being copied. -/
def Env.qualify (env : Env) (n : String) : String :=
  if env.locals.contains n then n
  else if env.members.contains n then env.pfx ++ n
  else n

/-- `y.d` when `y` names an instance (and is not shadowed by a local): the member's name, or
an error if the module has no member `d` or is the module being copied. -/
def Env.member? (env : Env) (p : Pos) (y d : String) : M (Option String) := do
  if env.locals.contains y || env.members.contains y then return none
  let some (_, mod, ms) := env.insts.find? (·.1 == y) | return none
  if env.module == some mod then
    errAt p s!"module `{mod}` uses its own instance `{y}`; a module cannot use itself (cycle)"
  unless ms.contains d do errAt p s!"instance `{y}` (of module `{mod}`) has no member `{d}`"
  return some s!"{y}.{d}"

/-- A dotted name `Y.d` written in a type or an array length. -/
def Env.dotted (env : Env) (p : Pos) (n : String) : M String := do
  match n.splitOn "." with
  | [y, d] =>
    match ← env.member? p y d with
    | some q => pure q
    | none => errAt p s!"`{y}` is not an instance (in `{n}`)"
  | _ => pure (env.qualify n)

def renameLen (env : Env) : ArrayLen → M ArrayLen
  | .lit n => pure (.lit n)
  | .name p n => return .name p (← env.dotted p n)

partial def renameTy (env : Env) : TypeExpr → M TypeExpr
  | .named p n => return .named p (← env.dotted p n)
  | .array p e l => return .array p (← renameTy env e) (← renameLen env l)
  | .app p n as => return .app p n (← as.mapM (renameTy env))
  | .intArg p v => pure (.intArg p v)
  | .tuple p ts => return .tuple p (← ts.mapM (renameTy env))
  | .optional p t => return .optional p (← renameTy env t)
  | .fn p ps r o =>
    return .fn p (← ps.mapM fun (m, t) => do pure (m, ← renameTy env t)) (← renameTy env r) o

/-- A qualified variant name `E.V` in a pattern: the enum name is qualified (SPEC-v3 §1). -/
def renameQual (env : Env) (q : String) : String :=
  match q.splitOn "." with
  | [e, v] => s!"{env.qualify e}.{v}"
  | _ => q

mutual
partial def renameE (env : Env) : Expr → M Expr
  | .ident p n => pure (.ident p (env.qualify n))
  | .unary p op a => return .unary p op (← renameE env a)
  | .binary p op a b => return .binary p op (← renameE env a) (← renameE env b)
  | .call p f as => return .call p (env.qualify f) (← as.mapM (renameA env))
  | .tyCall p f ts as =>
    return .tyCall p (env.qualify f) (← ts.mapM (renameTy env)) (← as.mapM (renameA env))
  | .methodCall p r m as => do
    let as' ← as.mapM (renameA env)
    if let .ident _ y := r then
      if let some q ← env.member? p y m then return .call p q as'
    return .methodCall p (← renameE env r) m as'
  | .field p r n => do
    if let .ident _ y := r then
      if let some q ← env.member? p y n then return .ident p q
    return .field p (← renameE env r) n
  | .index p a i => return .index p (← renameE env a) (← renameE env i)
  | .ifE p c a b => return .ifE p (← renameE env c) (← renameE env a) (← b.mapM (renameE env))
  | .whenE p arms e => do
    let arms' ← arms.mapM fun (.mk q c b) => return WhenArm.mk q (← renameE env c) (← renameE env b)
    return .whenE p arms' (← e.mapM (renameE env))
  | .block p ss => return .block p (← renameSs env ss)
  | .arrayLit p es => return .arrayLit p (← es.mapM (renameE env))
  | .arrayRepeat p e n => return .arrayRepeat p (← renameE env e) (← renameLen env n)
  | .tuple p es => return .tuple p (← es.mapM (renameE env))
  | .tupleField p r k => return .tupleField p (← renameE env r) k
  | .vecCons p l n m as =>
    return .vecCons p (← renameTy env l) (← renameTy env n) m (← as.mapM (renameA env))
  | .safeMember p r n as =>
    return .safeMember p (← renameE env r) n (← as.mapM (·.mapM (renameA env)))
  | .elvis p a b => return .elvis p (← renameE env a) (← renameE env b)
  | .tryE p e => return .tryE p (← renameE env e)
  | .unwrap p e => return .unwrap p (← renameE env e)
  | .isE p e neg q => return .isE p (← renameE env e) neg (renameQual env q)
  | .whenS p subj arms el => do
    let pat : WhenPat → M WhenPat
      | .name q n => pure (.name q (renameQual env n))
      | .isV q n => pure (.isV q (renameQual env n))
      | .lit e => return .lit (← renameE env e)
    let arms' ← arms.mapM fun (.mk q ps b) => do
      return WhenSArm.mk q (← ps.mapM pat) (← renameE env b)
    return .whenS p (← renameE env subj) arms' (← el.mapM (renameE env))
  | .bufCons p t m as => return .bufCons p (← renameTy env t) m (← as.mapM (renameA env))
  | .strLit p ts es => return .strLit p ts (← es.mapM (renameE env))
  | .parReduce p g gr idx srcs body => do
    let srcs' ← srcs.mapM fun (.mk q n s z ex el) => do
      return ChunkSrc.mk q n (← renameE env s) (← renameE env z) ex el
    let inner := env.bind (idx :: srcs.map (·.name))
    return .parReduce p g (← gr.mapM (renameE env)) idx srcs' (← renameE inner body)
  | .lambda p ps body => do
    let inner := env.bind ((ps.map (·.map (·.2))).getD ["it"])
    return .lambda p ps (← renameSs inner body)
  | e => pure e

partial def renameA (env : Env) : Arg → M Arg
  | .mk p n v => return .mk p n (← renameE env v)

partial def renameLV (env : Env) : LValue → M LValue
  | .var p n => pure (.var p (env.qualify n))
  | .index p b i => return .index p (← renameLV env b) (← renameE env i)
  | .field p b n => return .field p (← renameLV env b) n

/-- A statement list: each binder is in scope for the statements after it. -/
partial def renameSs (env : Env) : List Stmt → M (List Stmt)
  | [] => pure []
  | s :: rest => do
    let (s', bound) ← renameS env s
    return s' :: (← renameSs (env.bind bound) rest)

/-- A statement and the names it binds for the rest of its block. -/
partial def renameS (env : Env) : Stmt → M (Stmt × List String)
  | .valDecl p n t e => return (.valDecl p n (← t.mapM (renameTy env)) (← renameE env e), [n])
  | .varDecl p n t e => return (.varDecl p n (← t.mapM (renameTy env)) (← renameE env e), [n])
  | .assign p lv op v => return (.assign p (← renameLV env lv) op (← renameE env v), [])
  | .forRange p v t lo hi body =>
    return (.forRange p v (← t.mapM (renameTy env)) (← renameE env lo) (← renameE env hi)
      (← renameSs (env.bind [v]) body), [])
  | .lanesFor p fp v t lo hi body =>
    return (.lanesFor p fp v (← t.mapM (renameTy env)) (← renameE env lo) (← renameE env hi)
      (← renameSs (env.bind [v]) body), [])
  | .whileLoop p c m body =>
    return (.whileLoop p (← renameE env c) (← m.mapM (renameE env)) (← renameSs env body), [])
  | .forIn p vs src body =>
    return (.forIn p vs (← renameE env src) (← renameSs (env.bind vs) body), [])
  | .brk p => pure (.brk p, [])
  | .ret p v => return (.ret p (← v.mapM (renameE env)), [])
  | .expr p e => return (.expr p (← renameE env e), [])
  | .valTuple p pats e => return (.valTuple p pats (← renameE env e), pats.filterMap id)
  | .forChunks p par idx srcs body => do
    let srcs' ← srcs.mapM fun (.mk q n s z ex el) => do
      return ChunkSrc.mk q n (← renameE env s) (← renameE env z) ex el
    let inner := env.bind (idx :: srcs.map (·.name))
    return (.forChunks p par idx srcs' (← renameSs inner body), [])
end

def renameParam (env : Env) (q : Param) : M Param := do
  return { q with ty := (← renameTy env q.ty) }

def renameBody (env : Env) : FunBody → M FunBody
  | .expr e => return .expr (← renameE env e)
  | .block p ss => return .block p (← renameSs env ss)
  | .none => pure .none

/-- One declaration renamed in `env`; its own name becomes `env.pfx ++ name`. -/
def renameDecl (env : Env) : Decl → M Decl
  | .limits p h s => pure (.limits p h s)
  | .budget p c => pure (.budget p c)
  | .consensus p => pure (.consensus p)
  | .loopHints hs => pure (.loopHints hs)
  | .const d => do
    let ty ← renameTy env d.ty
    let value ← renameE env d.value
    return .const { d with name := env.pfx ++ d.name, ty, value }
  | .data d => do
    let fields ← d.fields.mapM fun f => do
      let ty ← renameTy env f.ty
      return { f with ty }
    return .data { d with name := env.pfx ++ d.name, fields }
  | .enum d => do
    let variants ← d.variants.mapM fun v => do
      let fields ← v.fields.mapM fun f => do return { f with ty := ← renameTy env f.ty }
      return { v with fields }
    return .enum { d with name := env.pfx ++ d.name, variants }
  | .func d => do
    let inner := env.bind (d.params.map (·.name))
    -- `result` and `old` are bound in `ensures` (v1 §6.1)
    let ens := inner.bind ["result", "old"]
    let params ← d.params.mapM (renameParam env)
    let ret ← d.ret.mapM (renameTy env)
    let body ← renameBody inner d.body
    let requires ← d.requires.mapM fun (p, e) => do return (p, ← renameE inner e)
    let ensures ← d.ensures.mapM fun e => do
      let claim ← renameE ens e.claim
      return { e with claim }
    return .func { d with name := env.pfx ++ d.name, params, ret, body, requires, ensures }
  | .law d => do
    let inner := env.bind (d.params.map (·.name))
    let params ← d.params.mapM (renameParam env)
    let claim ← renameE inner d.claim
    return .law { d with name := env.pfx ++ d.name, params, claim }
  | d => pure d

def intTypes : List String :=
  ["Bool", "U8", "U16", "U32", "U64", "U128", "I8", "I16", "I32", "I64", "I128"]

/-- A module parameter's type: `Bool`, an integer type, or an `Array` of one with a literal
size (§3.1). -/
def paramTyOk : TypeExpr → Bool
  | .named _ n => intTypes.contains n
  | .array _ (.named _ n) (.lit _) => intTypes.contains n
  | _ => false

def isCapitalized (n : String) : Bool :=
  -- a declaration of another package is `pkg::Name` (SPEC-v3 §8.1): the source name counts
  match ((n.splitOn "::").getLastD n).toList with
  | c :: _ => c.isUpper
  | [] => false

/-- Replace every `module` and `instance` of `prog` by the instances' copies (see the module
doc). A program without either is returned unchanged. -/
def run (prog : Program) : Except String Program := do
  let isGeneric : Decl → Bool
    | .module .. | .inst _ => true
    | _ => false
  unless prog.decls.any isGeneric do return prog
  let modules := prog.decls.filterMap fun d => match d with
    | .module p n ps ds => some (n, p, ps, ds)
    | _ => none
  let topNames := prog.decls.filterMap fun d => match d with
    | .module .. | .inst _ => none
    | d => some d.name
  -- the instances, checked
  let mut insts : List (String × String × List String) := []
  for d in prog.decls do
    let .inst i := d | continue
    unless isCapitalized i.name do
      errAt i.pos s!"instance name `{i.name}` must be capitalized (write `{i.name.capitalize}`)"
    if topNames.contains i.name || insts.any (·.1 == i.name) then
      errAt i.pos s!"duplicate declaration `{i.name}`"
    let some (_, _, ps, ds) := modules.find? (·.1 == i.module)
      | errAt i.modulePos s!"unknown module `{i.module}`"
    if ps.length != i.args.length then
      errAt i.modulePos s!"module `{i.module}` takes {ps.length} arguments, got {i.args.length}"
    insts := insts ++ [(i.name, i.module, ps.map (·.name) ++ ds.map (·.name))]
  -- the modules: parameters, duplicate members, and every body walked once
  let mut seenMods : List String := []
  for (n, p, ps, ds) in modules do
    if seenMods.contains n || topNames.contains n then errAt p s!"duplicate declaration `{n}`"
    seenMods := seenMods ++ [n]
    for q in ps do
      if q.mode != .own then
        errAt q.pos s!"module parameter `{q.name}` is passed by value (no `&` or `&mut`)"
      unless paramTyOk q.ty do
        errAt q.ty.pos s!"module parameter `{q.name}` must have type `Bool`, an integer type, or an `Array` of one with a literal size"
    let mut seen : List String := ps.map (·.name)
    for d in ds do
      if seen.contains d.name then errAt d.pos s!"duplicate declaration `{d.name}` in module `{n}`"
      seen := seen ++ [d.name]
    let env : Env := { insts, module := some n, members := seen, pfx := s!"{n}." }
    for d in ds do discard <| renameDecl env d
  -- the program: top-level declarations renamed in place, each instance expanded in place
  let top : Env := { insts }
  let mut out : Array Decl := #[]
  for d in prog.decls do
    match d with
    | .module .. => pure ()
    | .inst i =>
      let some (_, _, ps, ds) := modules.find? (·.1 == i.module) | pure ()
      let env : Env := { insts, module := some i.module,
                         members := ps.map (·.name) ++ ds.map (·.name), pfx := s!"{i.name}." }
      for (q, a) in ps.zip i.args do
        let ty ← renameTy top q.ty
        let value ← renameE top a
        out := out.push (.const { pos := a.pos, name := s!"{i.name}.{q.name}", ty, value })
      for md in ds do out := out.push (← renameDecl env md)
    | d => out := out.push (← renameDecl top d)
  return ⟨out.toList⟩

end Clever.Core.Instantiate
