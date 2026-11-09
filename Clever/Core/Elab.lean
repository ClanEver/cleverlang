import Clever.Syntax.AST
import Clever.Core.Types
import Clever.Core.Core

/-!
# Clever.Core.Elab — surface AST → typed Core

Owner: elaborator component. Establishes every invariant listed in `Clever/Core/Core.lean`.

## Overview
* `elabProgram` resolves declarations on demand (declarations may be used before they are
  defined): records (`getData`).
-/

namespace Clever.Core.Elab

open Clever (Pos)

/-! ## Elaboration state -/

structure St where
  decls     : List Syntax.Decl
  datas     : List DataDef := []
  dataBusy  : List String := []
  deriving Inhabited

abbrev ElabM := StateT St (Except String)

instance {α} : Inhabited (ElabM α) := ⟨throw "internal error"⟩

def throwAt {α} (p : Pos) (msg : String) : ElabM α := throw (p.errorAt msg)

def findDecl? (n : String) : ElabM (Option Syntax.Decl) := do
  return (← get).decls.find? (·.name == n)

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
      if let .func f := d then throwAt f.pos s!"function `{f.name}`: functions are not implemented yet"
    for d in prog.decls do
      if let .law l := d then throwAt l.pos s!"law `{l.name}`: laws are not implemented yet"
    let s ← get
    pure {
      datas := prog.decls.flatMap fun d => match d with
        | .data dd => (s.datas.find? (·.name == dd.name)).toList | _ => [] }
  act.run' { decls := prog.decls }

end Clever.Core.Elab
