import Clever.Core.Core

/-!
# Clever.Backend.LeanModel — typed Core → Lean 4 model

Owner: Lean-model component. The emitted file builds with core Lean 4.34 only (no Mathlib).

## Shape of the emitted file

```
namespace <moduleName>
  -- prelude: Render (`clever run`-style value printing)
  -- records    (structure, topologically ordered)
  -- consts     (def, from the folded `Const.value`)
end <moduleName>
```

## Modelling decisions (chosen to keep proofs easy)

* **Scalars.** `Bool ↦ Bool`, `Unit ↦ Unit`, `U8…U64 ↦ UInt8…UInt64`, `U128 ↦ BitVec 128`
  (all `bv_decide`-able); `UIntN` literals are written `(n : UIntN)`, `U128` literals
  `(n#128)`.
* **Arrays** are `Vector α n` (size in the type).
* **Records** are `structure`s with the same field order (`deriving Repr, BEq, DecidableEq,
  Inhabited`).

Not modelled yet (reported as errors): functions and laws.
-/

namespace Clever.Backend.LeanModel

open Clever.Core

/-! ## Identifiers -/

def leanKeywords : List String :=
  ["abbrev", "at", "attribute", "axiom", "break", "by", "calc", "catch", "class", "continue",
   "decreasing_by", "def", "deriving", "do", "elab", "else", "end", "example", "exists",
   "export", "extends", "finally", "for", "forall", "from", "fun", "have", "if", "import",
   "in", "include", "inductive", "infix", "infixl", "infixr", "initialize", "instance",
   "lemma", "let", "local", "macro", "macro_rules", "match", "meta", "module", "mut", "mutual",
   "namespace", "nofun", "nomatch", "noncomputable", "notation", "omit", "opaque", "open",
   "partial", "postfix", "prefix", "private", "protected", "public", "rec", "return",
   "scoped", "section", "set_option", "show", "sorry", "structure", "suffices", "syntax",
   "termination_by", "then", "theorem", "this", "try", "unless", "universe", "unsafe",
   "variable", "where", "with", "Type", "Prop", "Sort", "admit", "obtain"]

/-- Names the emitted code refers to unqualified (prelude helpers and Lean globals); user
names equal to one of them are renamed so they cannot shadow it. -/
def reservedNames : List String :=
  ["Trap", "Render", "render", "idxU", "idxC", "chkIdx", "vset", "loopNat", "unprovedLaws",
   "U8", "U16", "U32", "U64", "U128", "Range8", "Range16", "Range32", "Range64", "Range128",
   "pure", "default", "decide", "Id", "Except", "Vector", "BitVec", "UInt8", "UInt16",
   "UInt32", "UInt64", "Bool", "Unit", "Nat", "String", "true", "false", "toString", "IO",
   "List", "ForInStep", "Std", "Inhabited", "Monad", "ForIn", "ite", "dite", "id", "not",
   "and", "or", "xor", "bne", "max", "min", "throw", "Repr", "BEq", "DecidableEq"]

/-- Field names that clash with auto-generated structure declarations. -/
def reservedFields : List String :=
  ["mk", "rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "brecOn", "below",
   "ctorIdx", "toCtorIdx", "binductionOn", "ibelow", "inj", "injEq", "sizeOf"]

def isIdentStart (c : Char) : Bool := c.isAlpha || c == '_'
def isIdentRest (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\''

/-- Is `s` a plain Lean identifier (no quoting needed)? -/
def isPlainIdent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isIdentStart c && cs.all isIdentRest && !leanKeywords.contains s && s != "_"

/-- `s` as a Lean identifier, quoted with `«»` when needed. -/
def quoteIdent (s : String) : String :=
  if isPlainIdent s then s
  else "«" ++ String.ofList (s.toList.filter (fun c => c != '«' && c != '»')) ++ "»"

/-- Pick a fresh name based on `base`, not in `used`. -/
partial def freshName (used : List String) (base : String) : String :=
  if used.contains base then freshName used (base ++ "_") else base

/-! ## Environment -/

structure Env where
  prog   : Program
  /-- Clever global name (const, record, function, law) ↦ Lean name. -/
  gnames : List (String × String)
  /-- (record, field) ↦ Lean field name. -/
  fnames : List ((String × String) × String)
  deriving Inhabited

def Env.gname (env : Env) (n : String) : String :=
  match env.gnames.lookup n with
  | some l => l
  | none => quoteIdent n

def Env.fname (env : Env) (r f : String) : String :=
  match env.fnames.lookup (r, f) with
  | some l => l
  | none => quoteIdent f

/-- The record name as a Lean name (for `R.mk`, `R.f`). -/
def Env.rname (env : Env) (r : String) : String := env.gname r

/-- `R.f` accessor. -/
def Env.accessor (env : Env) (r f : String) : String := s!"{env.rname r}.{env.fname r f}"

/-! ## Types and literals -/

partial def tyStr (env : Env) : Ty → String
  | .bool => "Bool"
  | .uint .w128 => "(BitVec 128)"
  | .uint w => s!"UInt{w.bits}"
  | .unit => "Unit"
  | .array e n => s!"(Vector {tyStr env e} {n})"
  | .record r => env.rname r

def litStr : Width → Nat → String
  | .w128, n => s!"({n}#128)"
  | w, n => s!"({n} : UInt{w.bits})"

/-- A Lean term denoting a Core value. -/
partial def valueTerm (env : Env) : Value → String
  | .bool b => if b then "true" else "false"
  | .uint w n => litStr w n
  | .unit => "()"
  | .array e xs =>
    s!"(#v[{", ".intercalate (xs.map (valueTerm env))}] : Vector {tyStr env e} {xs.length})"
  | .record r fs =>
    if fs.isEmpty then env.rname r ++ ".mk"
    else s!"({env.rname r}.mk {" ".intercalate (fs.map (valueTerm env))})"

/-! ## Declarations -/

/-- Topological order of `names` given dependencies (`deps n` may mention unknown names,
which are ignored). Errors on a cycle. -/
partial def topoSort (names : List String) (deps : String → List String) (what : String) :
    Except String (List String) := do
  let rec visit (n : String) (path : List String) (done : List String) :
      Except String (List String) := do
    if done.contains n then return done
    if path.contains n then
      let cyc := (path.reverse.dropWhile (· != n)) ++ [n]
      throw s!"LeanModel: recursive {what} `{n}` is not supported (cycle: {" → ".intercalate cyc})"
    let mut d := done
    for m in deps n do
      if names.contains m then d ← visit m (n :: path) d
    return d ++ [n]
  let mut done : List String := []
  for n in names do
    done ← visit n [] done
  return done

partial def tyRecords : Ty → List String
  | .record r => [r]
  | .array e _ => tyRecords e
  | _ => []

/-- Lean names for all globals and record fields. -/
def buildNames (p : Program) (moduleName : String) :
    List (String × String) × List ((String × String) × String) := Id.run do
  let globals := p.consts.map (·.name) ++ p.datas.map (·.name) ++ p.funcs.map (·.name) ++
    p.laws.map (·.name)
  let mut used : List String := reservedNames ++ [moduleName]
  let mut gn : List (String × String) := []
  for g in globals do
    let base := if used.contains g then "u_" ++ g else g
    let l := freshName used base
    used := l :: used
    gn := gn ++ [(g, quoteIdent l)]
  let mut fn : List ((String × String) × String) := []
  for d in p.datas do
    let mut fused : List String := reservedFields
    for f in d.fields do
      let l := freshName fused (if fused.contains f.name then "f_" ++ f.name else f.name)
      fused := l :: fused
      fn := fn ++ [((d.name, f.name), quoteIdent l)]
  return (gn, fn)

/-! ## Prelude -/

def preludeCommon : String := "/-- `clever run`-style rendering of values. -/
class Render (α : Type) where
  render : α → String

instance : Render Bool := ⟨fun b => if b then \"true\" else \"false\"⟩
instance : Render Unit := ⟨fun _ => \"()\"⟩
instance : Render UInt8 := ⟨fun x => toString x.toNat⟩
instance : Render UInt16 := ⟨fun x => toString x.toNat⟩
instance : Render UInt32 := ⟨fun x => toString x.toNat⟩
instance : Render UInt64 := ⟨fun x => toString x.toNat⟩
instance : Render (BitVec n) := ⟨fun x => toString x.toNat⟩
instance {α : Type} {n : Nat} [Render α] : Render (Vector α n) :=
  ⟨fun v => \"[\" ++ \", \".intercalate (v.toList.map Render.render) ++ \"]\"⟩
"

def prelude : String := preludeCommon

/-! ## Entry points -/

/-- Build the environment (Lean names for globals and record fields). -/
def buildEnv (p : Program) (moduleName : String) : Except String Env := do
  let (gnames, fnames) := buildNames p moduleName
  return { prog := p, gnames, fnames }

def emitRecord (env : Env) (d : DataDef) : String :=
  let rn := env.rname d.name
  let fields := d.fields.map fun f => s!"  {env.fname d.name f.name} : {tyStr env f.ty}\n"
  let renders := d.fields.map fun f => s!"Render.render ({env.accessor d.name f.name} r)"
  let renderBody := if d.fields.isEmpty then s!"\"{d.name}()\""
    else s!"\"{d.name}(\" ++ \", \".intercalate [{", ".intercalate renders}] ++ \")\""
  s!"/-- Clever: `data {d.name}(…)` -/\nstructure {rn} where\n" ++ String.join fields ++
    "  deriving Repr, BEq, DecidableEq, Inhabited\n\n" ++
    s!"instance : Render {rn} where\n  render r := {renderBody}\n"

/-- Emit a Lean 4 source file (namespace `moduleName`) modelling the program; see the module
documentation for the encoding. -/
def emitLeanModel (p : Core.Program) (moduleName : String) : Except String String := do
  let modName := quoteIdent moduleName
  let env ← buildEnv p moduleName
  let recOrder ← topoSort (p.datas.map (·.name))
    (fun r => ((p.findData? r).map (·.fields.flatMap (tyRecords ·.ty))).getD []) "record"
  let records := recOrder.filterMap p.findData? |>.map (emitRecord env)
  let consts := p.consts.map fun c =>
    s!"/-- Clever: `const {c.name}: {c.ty}` -/\ndef {env.gname c.name} : {tyStr env c.ty} :=\n  {valueTerm env c.value}\n"
  unless p.funcs.isEmpty do throw "LeanModel: functions are not supported yet"
  unless p.laws.isEmpty do throw "LeanModel: laws are not supported yet"
  let header := s!"/-
  Lean model of a Clever program, generated by `clever lean` (Clever.Backend.LeanModel).
  Do not edit. Its meaning matches the reference interpreter (Clever/Flow/Interp.lean).
  Functions: {p.funcs.length}, laws: {p.laws.length}
-/

set_option linter.unusedVariables false
set_option autoImplicit true

namespace {modName}

"
  let sec (title : String) (xs : List String) : String :=
    if xs.isEmpty then "" else s!"/-! ## {title} -/\n\n" ++ "\n".intercalate xs ++ "\n"
  return header ++ "/-! ## Prelude -/\n\n" ++ prelude ++ "\n" ++
    sec "Records" records ++ sec "Constants" consts ++
    s!"end {modName}\n"

end Clever.Backend.LeanModel
