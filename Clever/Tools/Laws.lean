import Clever.Tools.Test

/-!
# Clever.Tools.Laws — law-quality tools: `clever laws` (SPEC-v3 §7.7)

    clever laws F --explain              each law in plain language
    clever laws F --vacuity [-n N] [--seed S]
                                         is each law's guard ever false? ever true?
    clever laws F --cex [-n N] [--seed S]
                                         counterexample search, printed as Clever values

**--explain** renders a law from its surface AST with fixed templates, no language model:
the parameters ("for all a, b of type U64"), a disjunction `G1 || .. || Gk || C` as "if
not G1 and .. and not Gk, then C" with each negated comparison turned around, `&&` as
"and", comparisons as "equals", "is less than", .., `x.toU128()` as "x as a 128-bit
number", `%` as "mod". The output is a regression golden (tests/laws), not an oracle.

**--vacuity**: a law of the form `G1 || .. || Gk || C` (and so `!H || C`) checks `C` only
on inputs where every `Gi` is false: the guard `G1 || .. || Gk` is the negated
precondition. The guard is evaluated in the reference interpreter on the edge grid and on
`n` random inputs (the generators of `clever test`, SPEC-v1 §11.1). A law whose guard is
true on every input is reported **vacuous on the tested inputs** (its conclusion was never
reached), one whose guard is never true has a guard that excludes nothing. Laws without
a guard are listed as such. This is testing, not proof: "never false" means on the inputs
tried.

**--cex**: `clever test`'s search (edge grid, random inputs, shrinking) over every law and
`ensures` clause, printing a counterexample as Clever values. The `bv_decide` half of
§7.7 (scalar-only laws over the Lean model) is not built: see SPEC-v3 §7.9.

Owner: `script`.
-/

namespace Clever.Tools.Laws

open Clever.Syntax
open Clever.Core (Value Program Func)

/-! ## --explain -/

def lenText : ArrayLen → String
  | .lit n => toString n
  | .name _ n => n

partial def tyText : TypeExpr → String
  | .named _ n => n
  | .array _ e len => s!"Array<{tyText e}, {lenText len}>"
  | .app _ n args => s!"{n}<{", ".intercalate (args.map tyText)}>"
  | .intArg _ v => toString v
  | .tuple _ es => "(" ++ ", ".intercalate (es.map tyText) ++ ")"
  | .optional _ i => tyText i ++ "?"
  | .fn _ ps r once =>
    (if once then "once " else "") ++ "(" ++ ", ".intercalate (ps.map fun (m, t) =>
      (match m with | .own => "" | .ref => "&" | .refMut => "&mut ") ++ tyText t) ++
      ") -> " ++ tyText r

def unText : UnOp → String
  | .neg => "-" | .not => "!" | .bnot => "~"

/-- Bit width named by a conversion method (`toU128` → 128). -/
def convBits? (m : String) : Option Nat :=
  if m.startsWith "toU" || m.startsWith "toI" then (String.ofList (m.toList.drop 3)).toNat?
  else none

mutual
/-- An expression as a formula: Clever's operators, except `%` (`mod`) and conversions. -/
partial def term (e : Expr) (ctx : Nat := 0) : String :=
  match e with
  | .intLit _ v suf =>
    let big := v ≥ 65536
    (if big then s!"0x{String.ofList (Nat.toDigits 16 v)}" else toString v) ++
      (match suf with | some _ => "" | none => "")
  | .boolLit _ b => toString b
  | .unitLit _ => "()"
  | .ident _ n => n
  | .unary _ op a => unText op ++ term a 100
  | .binary _ op l r =>
    let p := op.prec
    let opT := if op == .rem then "mod" else op.toString
    let s := s!"{term l p} {opT} {term r (p + 1)}"
    if p < ctx then s!"({s})" else s
  | .call _ f args => s!"{f}({", ".intercalate (args.map argText)})"
  | .tyCall _ f _ args => s!"{f}({", ".intercalate (args.map argText)})"
  | .methodCall _ recv m args =>
    match convBits? m, args with
    | some b, [] => s!"{term recv 100} as a {b}-bit number"
    | _, _ => s!"{term recv 100}.{m}({", ".intercalate (args.map argText)})"
  | .field _ recv n => s!"{term recv 100}.{n}"
  | .index _ a i => s!"{term a 100}[{term i}]"
  | .tuple _ es => "(" ++ ", ".intercalate (es.map (term ·)) ++ ")"
  | .tupleField _ r k => s!"{term r 100}.{k}"
  | .arrayLit _ es => "[" ++ ", ".intercalate (es.map (term ·)) ++ "]"
  | .null _ => "null"
  | _ => "(an expression)"

partial def argText (a : Arg) : String :=
  match a with
  | .mk _ (some n) v => s!"{n} = {term v}"
  | .mk _ none v => term v
end

/-- `e` without its widening conversions (`x.toU128()` → `x`), and the widest width
removed: a comparison of such terms reads "(as 128-bit numbers)" once. -/
partial def stripConv (e : Expr) : Expr × Nat :=
  match e with
  | .methodCall p recv m [] =>
    match convBits? m with
    | some b => let (r, b') := stripConv recv; (r, max b b')
    | none => let (r, b) := stripConv recv; (.methodCall p r m [], b)
  | .methodCall p recv m args => let (r, b) := stripConv recv; (.methodCall p r m args, b)
  | .binary p op l r =>
    let (l', a) := stripConv l
    let (r', b) := stripConv r
    (.binary p op l' r', max a b)
  | .unary p op a => let (a', b) := stripConv a; (.unary p op a', b)
  | e => (e, 0)

/-- A comparison in words, or its negation. -/
def cmpWords (op : BinOp) (neg : Bool) : Option String :=
  match op, neg with
  | .eq, false | .ne, true => some "equals"
  | .ne, false | .eq, true => some "differs from"
  | .lt, false | .ge, true => some "is less than"
  | .le, false | .gt, true => some "is at most"
  | .gt, false | .le, true => some "is greater than"
  | .ge, false | .lt, true => some "is at least"
  | _, _ => none

/-- The operands of a chain of one associative operator. -/
partial def chain (op : BinOp) : Expr → List Expr
  | .binary _ o l r => if o == op then chain op l ++ chain op r else [.binary {} o l r]
  | e => [e]

mutual
/-- `e` as a statement; with `neg`, its negation. -/
partial def claim (e : Expr) (neg : Bool := false) : String :=
  match e with
  | .binary _ op l r =>
    match cmpWords op neg with
    | some w =>
      let (l', a) := stripConv l
      let (r', b) := stripConv r
      if max a b > 0 then s!"{term l' 4} {w} {term r' 4} (as {max a b}-bit numbers)"
      else s!"{term l 4} {w} {term r 4}"
    | none =>
      if op == .and then
        if neg then s!"not ({conj e})" else conj e
      else if op == .or then
        if neg then " and ".intercalate ((chain .or e).map (claim · true))
        else implication e
      else (if neg then "not " else "") ++ term e
  | .unary _ .not a => claim a (!neg)
  | .boolLit _ b => toString (b != neg)
  | _ => if neg then s!"{term e} is false" else s!"{term e} is true"

partial def conj (e : Expr) : String :=
  " and ".intercalate ((chain .and e).map (claim ·))

/-- `G1 || .. || Gk || C`: "if not G1 and .., then C". -/
partial def implication (e : Expr) : String :=
  let ds := chain .or e
  match ds.getLast?, ds.dropLast with
  | some c, gs@(_ :: _) =>
    s!"if {" and ".intercalate (gs.map (claim · true))}, then {claim c}"
  | _, _ => " or ".intercalate (ds.map (claim ·))
end

/-- The parameters: "for all a, b of type U64 and x of type Bool". -/
def binders (ps : List Param) : String :=
  let groups := ps.foldl (fun (acc : List (String × List String)) q =>
    let t := (match q.mode with | .own => "" | .ref => "&" | .refMut => "&mut ") ++ tyText q.ty
    match acc.getLast? with
    | some (t', ns) => if t' == t then acc.dropLast ++ [(t, ns ++ [q.name])] else acc ++ [(t, [q.name])]
    | none => [(t, [q.name])]) []
  " and ".intercalate (groups.map fun (t, ns) => s!"{", ".intercalate ns} of type {t}")

def explainLaw (l : LawDecl) : String :=
  let body := claim l.claim
  if l.params.isEmpty then s!"law {l.name}: {body}"
  else s!"law {l.name}: for all {binders l.params}: {body}"

/-- `--explain`: one line per law of the file (not the imported ones' order: source order). -/
def explain (ast : Syntax.Program) (mainLines : Nat) : List String :=
  ast.decls.filterMap fun d => match d with
    | .law l => if l.pos.line ≤ mainLines then some (explainLaw l) else none
    | _ => none

/-! ## --vacuity -/

open Clever.Core in
/-- The disjuncts of a Core `||` chain. -/
partial def orChain : Core.Expr → List Core.Expr
  | .binary _ _ .or l r => orChain l ++ orChain r
  | e => [e]

def guardName (l : String) : String := "law$" ++ l ++ "$guard"

structure Vac where
  name : String
  guard : Bool
  inputs : Nat := 0
  gTrue : Nat := 0
  gFalse : Nat := 0
  traps : Nat := 0
  untested : Option String := none

/-- Evaluate each law's guard on the inputs of `clever test`. -/
def vacuity (p : Core.Program) (n seed : Nat) : Except String (List Vac) := do
  let guards : List (Core.Law × Core.Expr) := p.laws.filterMap fun l =>
    match orChain l.claim with
    | ds@(_ :: _ :: _) =>
      let gs := ds.dropLast
      some (l, gs.tail.foldl (fun acc g => .binary .bool {} .or acc g) gs.head!)
    | _ => none
  let funcs : List Func := guards.map fun (l, g) =>
    { pos := l.pos, name := guardName l.name, params := l.params, ret := .bool, body := some g }
  let core := { p with funcs := p.funcs ++ funcs }
  let module ← Driver.toFlow core .interp
  let gen := GenEnv.ofProgram p
  return p.laws.map fun l =>
    if !(guards.any (·.1.name == l.name)) then { name := l.name, guard := false } else
    if let some q := l.params.find? (fun q => !gen.canGen q.ty) then
      { name := l.name, guard := true, untested := some s!"no generator for `{q.name}: {q.ty}`" }
    else Id.run do
      let inputs := if l.params.isEmpty then [[]] else gen.inputs (l.params.map (·.ty)) n seed
      let mut v : Vac := { name := l.name, guard := true }
      for args in inputs do
        v := { v with inputs := v.inputs + 1 }
        match Flow.Interp.runFunctionWith { fuel := 50000000 } core module (guardName l.name) args with
        | .ok { outcome := .ok (.bool true), .. } => v := { v with gTrue := v.gTrue + 1 }
        | .ok { outcome := .ok _, .. } => v := { v with gFalse := v.gFalse + 1 }
        | _ => v := { v with traps := v.traps + 1 }
      return v

def Vac.line (v : Vac) : String :=
  if !v.guard then s!"law {v.name}: no guard (not of the form `G || C`)"
  else match v.untested with
  | some why => s!"law {v.name}: untested: {why}"
  | none =>
    let stats := s!"guard true on {v.gTrue}, false on {v.gFalse}" ++
      (if v.traps > 0 then s!", trapped on {v.traps}" else "") ++ s!" of {v.inputs} inputs"
    if v.gFalse == 0 then s!"VACUOUS law {v.name}: the guard is never false ({stats}); the conclusion was never checked"
    else if v.gTrue == 0 then s!"law {v.name}: the guard is never true ({stats}); it excludes nothing"
    else s!"ok law {v.name}: {stats}"

end Clever.Tools.Laws

namespace Clever.Tools.Laws

/-- Value of `--flag N` in `args`. -/
def natOpt (args : List String) (flag : String) (dflt : Nat) : Nat :=
  match args.dropWhile (· != flag) with
  | _ :: v :: _ => v.toNat?.getD dflt
  | _ => dflt

/-- `clever laws F (--explain | --vacuity | --cex) [-n N] [--seed S]`. Exit 0, or 4 when
`--vacuity` finds a vacuous law or `--cex` a counterexample. -/
def cmdLaws (file : String) (args : List String) : IO UInt32 := do
  let n := natOpt args "-n" 1000
  let seed := natOpt args "--seed" 1
  let src ← try Driver.loadSource file catch e =>
    IO.eprintln s!"clever: cannot read {file}: {e}"; return 2
  let mainLines := ((← IO.FS.readFile file).splitOn "\n").length
  if args.contains "--explain" then
    match Driver.parse src with
    | .error e => IO.eprintln (Driver.formatError file e); return 1
    | .ok ast =>
      for l in explain ast mainLines do IO.println l
      return 0
  let core ← match Driver.frontend src with
    | .ok c => pure c
    | .error e => IO.eprintln (Driver.formatError file e); return 1
  if args.contains "--vacuity" then
    match vacuity core n seed with
    | .error e => IO.eprintln s!"{file}: {e}"; return 2
    | .ok vs =>
      for v in vs do IO.println v.line
      return (if vs.any (fun v => v.guard && v.untested.isNone && v.gFalse == 0) then 4 else 0)
  if args.contains "--cex" then
    let h ← match Harness.build core with
      | .ok h => pure h
      | .error e => IO.eprintln s!"{file}: {e}"; return 2
    let results := h.testAll n seed
    for r in results do
      for l in r.lines file n seed do IO.println l
    IO.println "bv_decide search over the Lean model: not built (SPEC-v3 §7.9)"
    return (if results.any (·.status == "fail") then 4 else 0)
  IO.eprintln "usage: clever laws F (--explain | --vacuity | --cex) [-n N] [--seed S]"
  return 2

end Clever.Tools.Laws
