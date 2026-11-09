import Clever.Syntax.AST
import Clever.Core.Types
import Clever.Core.Core

/-!
# Clever.Core.Elab — surface AST → typed Core

Owner: elaborator component. Establishes every invariant listed in `Clever/Core/Core.lean`.

## Overview
* `elabProgram` resolves declarations on demand (declarations may be used before they are
  defined): records (`getData`) and functions (`elabFunc`).
* Expressions are elaborated against an optional expected type (`elabExpr e exp`). Unsuffixed
  integer literals take their type from the expected type, or from the other operand of a
  binary operator; otherwise they are an error ("cannot infer the type of integer literal").
* An expected type of `Unit` means "value discarded" for blocks: they may end in an
  expression of any type (statement position).
* Unique binder names: the first binder named `x` in a function keeps `x`; later ones become
  `x'N`. (`'` cannot appear in surface identifiers.)
-/

namespace Clever.Core.Elab

open Clever (Pos)

/-! ## Small Core utilities -/

/-- Strip Elab's renaming suffix (`x'2` ↦ `x`) for messages. -/
def displayName (n : String) : String :=
  (n.splitOn "'").headD n

/-! ## Elaboration state -/

inductive LocalKind where
  | val | var | forVar | param (m : BorrowMode)
  deriving Repr, BEq, Inhabited

structure Local where
  uname : String
  ty    : Ty
  kind  : LocalKind
  deriving Repr, Inhabited

def Local.mode (l : Local) : BorrowMode :=
  match l.kind with
  | .param m => m
  | _ => .own

/-- Per-declaration state (saved/restored around on-demand elaboration of other decls). -/
structure FState where
  scopes  : List (List (String × Local)) := [[]]
  used    : List String := []
  counter : Nat := 0
  deriving Inhabited

structure St where
  decls     : List Syntax.Decl
  datas     : List DataDef := []
  dataBusy  : List String := []
  funcs     : List Func := []
  f         : FState := {}
  deriving Inhabited

abbrev ElabM := StateT St (Except String)

instance {α} : Inhabited (ElabM α) := ⟨throw "internal error"⟩

def throwAt {α} (p : Pos) (msg : String) : ElabM α := throw (p.errorAt msg)

def findDecl? (n : String) : ElabM (Option Syntax.Decl) := do
  return (← get).decls.find? (·.name == n)

def lookupLocal? (n : String) : ElabM (Option Local) := do
  return (← get).f.scopes.findSome? (·.lookup n)

def modifyF (g : FState → FState) : ElabM Unit :=
  modify fun s => { s with f := g s.f }

partial def freshFrom (base : String) : ElabM String := do
  let f := (← get).f
  let c := f.counter + 1
  let n := s!"{base}'{c}"
  modifyF fun f => { f with counter := c }
  if f.used.contains n then freshFrom base
  else
    modifyF fun f => { f with used := n :: f.used }
    pure n

/-- A unique binder name for source name `base`. -/
def freshName (base : String) : ElabM String := do
  if (← get).f.used.contains base then freshFrom base
  else
    modifyF fun f => { f with used := base :: f.used }
    pure base

def pushScope : ElabM Unit := modifyF fun f => { f with scopes := [] :: f.scopes }
def popScope : ElabM Unit := modifyF fun f => { f with scopes := f.scopes.tail }

def bindLocal (p : Pos) (n : String) (ty : Ty) (kind : LocalKind) : ElabM Local := do
  let scopes := (← get).f.scopes
  let cur := scopes.headD []
  if (cur.lookup n).isSome then throwAt p s!"`{n}` is already declared in this scope"
  let u ← freshName n
  let l : Local := { uname := u, ty, kind }
  modifyF fun f => { f with scopes := ((n, l) :: cur) :: f.scopes.tail }
  pure l

def withFState {α} (fs : FState) (act : ElabM α) : ElabM α := do
  let saved := (← get).f
  modifyF fun _ => fs
  let r ← act
  modifyF fun _ => saved
  pure r

def expectTy (p : Pos) (exp : Option Ty) (t : Ty) : ElabM Unit :=
  match exp with
  | some e => if e == t then pure () else throwAt p s!"type mismatch: expected {e}, found {t}"
  | none => pure ()

/-- Build a binary node (comparisons have type `Bool`, every other op its operands' type). -/
def mkBinary (p : Pos) (op : BinOp) (l r : Expr) : ElabM Expr := do
  let ty := if op.isComparison then Ty.bool else l.ty
  pure (.binary ty p op l r)

/-- Does the expression's type come only from context (unsuffixed literal arithmetic)? -/
partial def needsContext : Syntax.Expr → Bool
  | .intLit _ _ none => true
  | .unary _ .neg a | .unary _ .bnot a => needsContext a
  | .binary _ op l r =>
    match op with
    | .shl | .shr => needsContext l
    | .eq | .ne | .lt | .le | .gt | .ge | .and | .or => false
    | _ => needsContext l && needsContext r
  | .block _ ss => match ss.getLast? with
    | some (.expr _ e) => needsContext e
    | _ => false
  | _ => false

def suffixWidth : Syntax.IntSuffix → Width
  | .u8 => .w8 | .u16 => .w16 | .u32 => .w32 | .u64 => .w64 | .u128 => .w128

def arithOp : Syntax.BinOp → BinOp
  | .add => .addChecked | .sub => .subChecked | .mul => .mulChecked
  | .addWrap => .addWrap | .subWrap => .subWrap | .mulWrap => .mulWrap
  | .div => .udivChecked | .rem => .uremChecked
  | .band => .band | .bor => .bor | .bxor => .bxor
  | .shl => .shlChecked | .shr => .lshrChecked
  | .eq => .eq | .ne => .ne | .lt => .ult | .le => .ule | .gt => .ugt | .ge => .uge
  | .and => .and | .or => .or

/-! ## Elaboration -/

mutual

partial def resolveTy : Syntax.TypeExpr → ElabM Ty
  | .named p n => do
    match Ty.builtin? n with
    | some t => pure t
    | none =>
      match ← findDecl? n with
      | some (.data _) => pure (.record n)
      | some _ => throwAt p s!"`{n}` is not a type"
      | none =>
        if n == "Array" then throwAt p "`Array` needs an element type and a length: `Array<T, N>`"
        else throwAt p s!"unknown type `{n}`"
  | .array _ el len => do
    let t ← resolveTy el
    let n ← resolveLen len
    pure (.array t n)

partial def resolveLen : Syntax.ArrayLen → ElabM Nat
  | .lit n => pure n
  | .name p n => throwAt p s!"array length `{n}`: named lengths are not implemented yet"

partial def getData (p : Pos) (n : String) : ElabM DataDef := do
  let s ← get
  if let some d := s.datas.find? (·.name == n) then return d
  if s.dataBusy.contains n then throwAt p s!"record `{n}` is defined in terms of itself"
  let some (.data d) ← findDecl? n | throwAt p s!"unknown record `{n}`"
  modify fun s => { s with dataBusy := n :: s.dataBusy }
  let mut fields : List FieldDef := []
  for f in d.fields do
    if fields.any (·.name == f.name) then throwAt f.pos s!"duplicate field `{f.name}` in `{n}`"
    if f.mutable then
      throwAt f.pos s!"field `{f.name}`: `var` fields are not supported in v0 (fields are `val`)"
    let t ← resolveTy f.ty
    fields := fields ++ [{ name := f.name, ty := t }]
  let dd : DataDef := { name := n, fields }
  modify fun s => { s with datas := s.datas ++ [dd], dataBusy := s.dataBusy.erase n }
  return dd

partial def resolveParams (ps : List Syntax.Param) : ElabM (List Param) := do
  let mut out : List Param := []
  for q in ps do
    if out.any (·.name == q.name) then throwAt q.pos s!"duplicate parameter `{q.name}`"
    let t ← resolveTy q.ty
    let mode : BorrowMode := match q.mode with
      | .own => .own | .ref => .ref | .refMut => .refMut
    out := out ++ [{ pos := q.pos, name := q.name, ty := t, mode }]
  pure out

partial def elabFunc (d : Syntax.FunDecl) : ElabM Unit := do
  if (← get).funcs.any (·.name == d.name) then return
  let params ← resolveParams d.params
  let retAnn ← match d.ret with
    | some t => some <$> resolveTy t
    | none => match d.body with
      | .expr _ => pure none
      | _ => pure (some .unit)
  if d.isExtern || d.isExport then
    throwAt d.pos s!"function `{d.name}`: `extern`/`export` functions are not implemented yet"
  let (body, ret) ← withFState {} do
    for q in params do
      let _ ← bindLocal q.pos q.name q.ty (.param q.mode)
    match d.body with
    | .none => throwAt d.pos s!"function `{d.name}` needs a body"
    | .expr e =>
      let b ← elabExpr e retAnn
      pure (some b, retAnn.getD b.ty)
    | .block p ss =>
      let r := retAnn.getD .unit
      let b ← elabBlock p ss (some r)
      pure (some b, r)
  let fn : Func := { pos := d.pos, name := d.name, params, ret, body }
  modify fun s => { s with funcs := s.funcs ++ [fn] }

-- ### Expressions

partial def elabExpr (e : Syntax.Expr) (exp : Option Ty) : ElabM Expr := do
  match e with
  | .intLit p v suf => elabIntLit p v suf exp
  | .boolLit p b => do expectTy p exp .bool; pure (.boolLit .bool b)
  | .unitLit p => do expectTy p exp .unit; pure (.unit .unit)
  | .ident p n => elabIdent p n exp
  | .unary p op a => elabUnary p op a exp
  | .binary p op l r => elabBinary p op l r exp
  | .call p f _ => throwAt p s!"call of `{f}`: calls are not implemented yet"
  | .methodCall p _ m _ => throwAt p s!"method `{m}`: methods are not implemented yet"
  | .field p _ n => throwAt p s!"field `{n}`: record field access is not implemented yet"
  | .index p .. => throwAt p "array indexing is not implemented yet"
  | .ifE p .. => throwAt p "`if` is not implemented yet"
  | .whenE p .. => throwAt p "`when` is not implemented yet"
  | .block p ss => elabBlock p ss exp
  | .arrayLit p _ | .arrayRepeat p .. => throwAt p "array literals are not implemented yet"

partial def elabIntLit (p : Pos) (v : Nat) (suf : Option Syntax.IntSuffix) (exp : Option Ty) :
    ElabM Expr := do
  let w ← match suf with
    | some s =>
      let w := suffixWidth s
      expectTy p exp (.uint w)
      pure w
    | none => match exp with
      | some (.uint w) => pure w
      | some t => throwAt p s!"type mismatch: expected {t}, found an integer literal"
      | none => throwAt p s!"cannot infer the type of integer literal `{v}`; add a suffix (e.g. `{v}u64`) or a type annotation"
  if !w.fits v then throwAt p s!"integer literal {v} does not fit in {w} (max {w.maxVal})"
  pure (.lit (.uint w) v)

partial def elabIdent (p : Pos) (n : String) (exp : Option Ty) : ElabM Expr := do
  match ← lookupLocal? n with
  | some l =>
    expectTy p exp l.ty
    pure (.var l.ty l.uname l.mode)
  | none =>
    match ← findDecl? n with
    | some (.const _) => throwAt p s!"constant `{n}`: constants are not implemented yet"
    | some (.func _) => throwAt p s!"function `{n}` cannot be used as a value; call it: `{n}(...)`"
    | some (.data _) => throwAt p s!"record type `{n}` cannot be used as a value; construct it: `{n}(...)`"
    | some (.law _) => throwAt p s!"law `{n}` cannot be used as a value"
    | none => throwAt p s!"unknown name `{n}`"

partial def elabUnary (p : Pos) (op : Syntax.UnOp) (a : Syntax.Expr) (exp : Option Ty) :
    ElabM Expr := do
  match op with
  | .neg =>
    let a' ← elabExpr a exp
    let some w := a'.ty.width? | throwAt p s!"unary `-` needs an unsigned integer, found {a'.ty}"
    mkBinary p .subChecked (.lit (.uint w) 0) a'
  | .bnot =>
    let a' ← elabExpr a exp
    unless a'.ty.isUInt do throwAt p s!"`~` needs an unsigned integer, found {a'.ty} (use `!` for Bool)"
    pure (.unary a'.ty .bnot a')
  | .not =>
    expectTy p exp .bool
    let a' ← elabExpr a (some .bool)
    pure (.unary .bool .not a')

/-- Elaborate two operands that must have the same type. -/
partial def elabPair (l r : Syntax.Expr) (exp : Option Ty) : ElabM (Expr × Expr) := do
  match exp with
  | some t =>
    let l' ← elabExpr l (some t)
    let r' ← elabExpr r (some t)
    pure (l', r')
  | none =>
    if needsContext l && !needsContext r then
      let r' ← elabExpr r none
      let l' ← elabExpr l (some r'.ty)
      pure (l', r')
    else
      let l' ← elabExpr l none
      let r' ← elabExpr r (some l'.ty)
      pure (l', r')

/-- A shift / rotate amount for a value of type `t`: same type, narrower ones zero-extended. -/
partial def elabAmount (r : Syntax.Expr) (t : Ty) : ElabM Expr := do
  if needsContext r then return ← elabExpr r (some t)
  let a ← elabExpr r none
  match a.ty, t with
  | .uint wa, .uint w =>
    if wa == w then pure a
    else if wa.lt w then pure (.cast t .zext a)
    else throwAt r.pos s!"shift amount of type {a.ty} is wider than the shifted value's type {t}; narrow it with `.truncU{w.bits}()`"
  | ta, _ => throwAt r.pos s!"shift amount must be an unsigned integer, found {ta}"

partial def elabBinary (p : Pos) (op : Syntax.BinOp) (l r : Syntax.Expr) (exp : Option Ty) :
    ElabM Expr := do
  match op with
  | .and | .or =>
    expectTy p exp .bool
    let l' ← elabExpr l (some .bool)
    let r' ← elabExpr r (some .bool)
    mkBinary p (arithOp op) l' r'
  | .eq | .ne | .lt | .le | .gt | .ge =>
    expectTy p exp .bool
    let (l', r') ← elabPair l r none
    let ordering := !(op == .eq || op == .ne)
    match l'.ty with
    | .uint _ => pure ()
    | .bool =>
      if ordering then throwAt p s!"`{op.toString}` needs unsigned integers, found Bool"
    | t => throwAt p s!"cannot compare values of type {t} with `{op.toString}`"
    mkBinary p (arithOp op) l' r'
  | .shl | .shr =>
    let v ← elabExpr l exp
    unless v.ty.isUInt do throwAt p s!"`{op.toString}` needs an unsigned integer, found {v.ty}"
    let amt ← elabAmount r v.ty
    mkBinary p (arithOp op) v amt
  | _ =>
    let (l', r') ← elabPair l r exp
    let bitwise := op == .band || op == .bor || op == .bxor
    match l'.ty with
    | .uint _ => pure ()
    | .bool =>
      if !bitwise then throwAt p s!"`{op.toString}` needs unsigned integers, found Bool"
    | t => throwAt p s!"`{op.toString}` needs unsigned integers, found {t}"
    mkBinary p (arithOp op) l' r'

/-- An expression in statement position: blocks discard their values. -/
partial def elabStmtExpr (e : Syntax.Expr) : ElabM Expr :=
  match e with
  | .block .. => elabExpr e (some .unit)
  | _ => elabExpr e none

partial def elabBlock (p : Pos) (ss : List Syntax.Stmt) (exp : Option Ty) : ElabM Expr := do
  pushScope
  let discard := exp == some .unit
  let (init, tail) : List Syntax.Stmt × Option Syntax.Expr :=
    if discard then (ss, none) else
    match ss.getLast? with
    | some (.expr _ e) => (ss.dropLast, some e)
    | _ => (ss, none)
  let stmts ← elabStmtList init
  let r ← match tail with
    | some e =>
      let e' ← elabExpr e exp
      pure (.block e'.ty stmts e')
    | none =>
      match exp with
      | none => pure (.block .unit stmts (.unit .unit))
      | some t =>
        if t == .unit then pure (.block .unit stmts (.unit .unit))
        else throwAt p s!"this block must produce a value of type {t} (missing final expression)"
  popScope
  pure r

-- ### Statements

partial def elabStmtList (ss : List Syntax.Stmt) : ElabM (List Stmt) := do
  let mut out : List Stmt := []
  for s in ss do
    out := out ++ (← elabStmt s)
  pure out

partial def elabLet (p : Pos) (n : String) (tyE : Option Syntax.TypeExpr) (init : Syntax.Expr)
    (mutable : Bool) : ElabM (List Stmt) := do
  let t? ← tyE.mapM resolveTy
  let init' ← elabExpr init t?
  let l ← bindLocal p n init'.ty (if mutable then .var else .val)
  pure [.let p l.uname init'.ty mutable init']

partial def elabStmt (s : Syntax.Stmt) : ElabM (List Stmt) := do
  match s with
  | .valDecl p n ty init => elabLet p n ty init false
  | .varDecl p n ty init => elabLet p n ty init true
  | .assign p .. => throwAt p "assignment is not implemented yet"
  | .forRange p .. => throwAt p "`for` loops are not implemented yet"
  | .ret p _ => throwAt p "`return` is not implemented yet"
  | .expr p e => pure [.expr p (← elabStmtExpr e)]

end

/-! ## Whole-program checks -/

partial def tyRecords : Ty → List String
  | .record n => [n]
  | .array e _ => tyRecords e
  | _ => []

/-- Reject records that contain themselves (directly or through other records / arrays). -/
partial def visitRecord (datas : List DataDef) (posOf : String → Pos) (path : List String)
    (n : String) : ElabM Unit := do
  if path.contains n then
    let cyc := (path.reverse.dropWhile (· != n)) ++ [n]
    throwAt (posOf n) s!"record `{n}` contains itself ({" → ".intercalate cyc}); records must have finite size"
  let some d := datas.find? (·.name == n) | pure ()
  for f in d.fields do
    for r in tyRecords f.ty do visitRecord datas posOf (n :: path) r

def checkRecordCycles (datas : List DataDef) (posOf : String → Pos) : ElabM Unit := do
  for d in datas do visitRecord datas posOf [] d.name

def reservedNames : List String := ["Bool", "U8", "U16", "U32", "U64", "U128", "Unit", "Array"]

/-- Elaborate and type-check a parsed program.

Responsibilities:
* resolve names (declarations may be used before they are defined), reject duplicates;
* resolve types (`Array` lengths may name integer `const`s), reject recursive records;
* type-check expressions, infer unsuffixed literal types from context (error if ambiguous),
  range-check literals;
* resolve `Name(args)` to call / intrinsic / record construction and `e.m(args)` to casts and
  `copy`;
* reject assignment to `val` bindings, `&` parameters and `for` variables;
* check that non-`Unit` functions return on all paths;
* fold every `const` to a `Value` (error if folding traps);
* perform the desugarings and check elisions described in `Core.lean`.

Errors are `"line:col: message"`. -/
def elabProgram (prog : Syntax.Program) : Except String Program := do
  let act : ElabM Program := do
    let mut seen : List (String × Pos) := []
    for d in prog.decls do
      if let some q := seen.lookup d.name then
        throwAt d.pos s!"duplicate declaration `{d.name}` (first declared at {q})"
      if reservedNames.contains d.name then
        throwAt d.pos s!"`{d.name}` is a built-in type name and cannot be redeclared"
      seen := seen ++ [(d.name, d.pos)]
    for d in prog.decls do
      if let .data dd := d then let _ ← getData dd.pos dd.name
    let posTable := seen
    checkRecordCycles (← get).datas fun n => (posTable.lookup n).getD {}
    for d in prog.decls do
      if let .const c := d then throwAt c.pos s!"constant `{c.name}`: constants are not implemented yet"
    for d in prog.decls do
      if let .func f := d then elabFunc f
    for d in prog.decls do
      if let .law l := d then throwAt l.pos s!"law `{l.name}`: laws are not implemented yet"
    let s ← get
    pure {
      datas := prog.decls.flatMap fun d => match d with
        | .data dd => (s.datas.find? (·.name == dd.name)).toList | _ => []
      funcs := prog.decls.flatMap fun d => match d with
        | .func f => (s.funcs.find? (·.name == f.name)).toList | _ => [] }
  act.run' { decls := prog.decls }

end Clever.Core.Elab
