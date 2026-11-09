import Clever.Core.Core

/-!
# Clever.Backend.LeanModel — typed Core → Lean 4 model

Owner: Lean-model component. The emitted file builds with core Lean 4.34 only (no Mathlib;
it imports `Std.Tactic.BVDecide`, which ships with Lean, so laws can use `bv_decide`).

## Shape of the emitted file

```
import Std.Tactic.BVDecide
namespace <moduleName>
  -- prelude: Trap, Render, checked-op helpers per width, index helpers, loop ranges
  -- records    (structure, topologically ordered)
  -- consts     (def, from the folded `Const.value`)
  -- functions  (def / opaque for externs, topologically ordered by calls)
  -- laws       (theorem, then `<law>.check`)
  -- helpers    (`<fn>.run : params → String`, `unprovedLaws`)
end <moduleName>
```

## Modelling decisions (chosen to keep proofs easy)

* **Scalars.** `Bool ↦ Bool`, `Unit ↦ Unit`, `U8…U64 ↦ UInt8…UInt64`, `U128 ↦ BitVec 128`.
  Wrapping ops are Lean's `+ - * &&& ||| ^^^ ~~~`, comparisons `decide (a < b)`, `==`, `!=`.
  All of them are `bv_decide`-able; `UIntN` literals are written `(n : UIntN)`, `U128` literals
  `(n#128)`.
* **Traps.** A function is *trapping* if its body contains a trapping op (`BinOp.canTrap`), a
  checked index, or a call to a trapping function (externs are always trapping). Trapping
  functions return `Except Trap α`; the others are total Lean functions returning `α` directly
  (so laws over them are plain `Bool` equations). `Trap` mirrors `Flow.TrapReason`, with the
  same `toString`. Checked ops are the `@[simp]` helpers `U<w>.addC subC mulC divC remC shlC
  shrC` (overflow via `BitVec.uaddOverflow` / `umulOverflow`, which `bv_decide` understands).
  Elided ops (`addWrap`, `udivNZ`, `shlInRange`, …) are the plain Lean operators (Elab proved
  the precondition, so they agree with the checked forms).
* **Evaluation order.** Expressions are compiled to A-normal form inside a `do` block: every
  effect (checked op, trapping call, bounds check) is its own `let _tN ← …` line, emitted in
  Core's evaluation order, so the first trap is the interpreter's. Operand terms whose value a
  later effect could change are frozen into `let _tN := …` first.
* **Arrays** are `Vector α n` (size in the type). Reads `idxU v i` (unchecked, `default` out
  of range — never happens, Elab proved it) / `idxC v i` (checked, `Trap.outOfBounds`), writes
  `vset v i x` (after a `chkIdx` for checked places). `#v[…]` literals, `Vector.replicate`.
* **Records** are `structure`s with the same field order (`deriving Repr, BEq, DecidableEq,
  Inhabited`); construction is `R.mk …`, field read `R.f r`, field update `{ r with f := v }`.
* **Statements** use Lean `do` notation: `var` ↦ `let mut`, assignment ↦ `x := …`
  (`a[i] = e` ↦ `a := vset a i e`), `return` ↦ `return`, `if` ↦ `if … then … else`,
  `for (i in lo until hi)` ↦ `for i in Range64.mk lo hi do` where `Range<w>` has a
  `ForIn` instance implemented by **structural recursion** on the iteration count
  (`loopNat`, fuel = `hi - lo`), so `decide`/`rfl`/`simp` can unfold loops on concrete bounds.
* **`&mut` parameters** are state passing: the function returns `(result, m₁, …, mₖ)` (the
  result is dropped when it is `Unit`; a single component is not wrapped in a tuple). At a
  call site the place passed is read, and the returned value is written back to it.
  `&` parameters take the pointee value.
* **`Expr.unreachable ty`** is `(default : ty)` (dead code).
* **Laws** become `theorem name : ∀ (params), claim = true` when the claim cannot trap, and
  `theorem name : ∀ (params), (show Except Trap Bool from do …) = Except.ok true` otherwise —
  exactly "the claim evaluates to `true`" (`Core.Law`'s `∀ params, claim = true`; the binders
  are after the colon so proofs may start with `intro`). The proof is `by` + the captured proof text
  (re-indented); laws without a proof get `by sorry` and are listed in the header comment and
  in `unprovedLaws`. `name.check params : Bool` evaluates the claim (`false` on a trap) for
  `#guard`.
* **Evaluation helpers.** `f.run params : String` renders exactly like `clever run`
  (`Interp.RunResult.render`): the value, then `name = value` per `&mut` parameter, or
  `trap: <reason>`. `emitEvalCall` / `emitGuardCall` build `#eval` / `#guard` commands for a
  call with Core `Value` arguments.
* **Externs** are `opaque` (uninterpreted in proofs; `#eval` reports `trap: unreachable`).

Unsupported (reported as errors): recursive functions (they would need a termination proof).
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
   "and", "or", "xor", "bne", "max", "min", "throw", "Repr", "BEq", "DecidableEq",
   -- suffixes of generated helpers (`f.run`, `law.check`, `Range64.mk`/`.forIn`): inside
   -- `def f.run` the name `run` resolves to `f.run` itself, so a user `run` must be renamed
   "run", "check", "mk", "forIn"]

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

/-! ## Summaries of Core code (calls, traps, assigned roots, binders) -/

structure Summary where
  calls    : List String := []
  /-- Contains a trapping op or a checked index (ignoring callees). -/
  traps    : Bool := false
  /-- Roots of assignments and `&mut` borrows. -/
  assigned : List String := []
  /-- Names bound by `let` / `for`. -/
  binders  : List String := []
  deriving Inhabited

mutual
partial def sumExpr (s : Summary) : Expr → Summary
  | .lit .. | .boolLit .. | .unit _ | .var .. | .const .. | .unreachable _ => s
  | .unary _ _ a => sumExpr s a
  | .binary _ _ op l r =>
    let s := sumExpr (sumExpr s l) r
    if op.canTrap then { s with traps := true } else s
  | .cast _ _ a => sumExpr s a
  | .intrinsic _ _ args => args.foldl sumExpr s
  | .call _ _ callee args =>
    let s := args.foldl sumArg s
    { s with calls := if s.calls.contains callee then s.calls else s.calls ++ [callee] }
  | .field _ r _ _ _ => sumExpr s r
  | .index _ _ a i checked =>
    let s := sumExpr (sumExpr s a) i
    if checked then { s with traps := true } else s
  | .record _ _ fs => fs.foldl sumExpr s
  | .arrayLit _ es => es.foldl sumExpr s
  | .arrayRepeat _ e _ => sumExpr s e
  | .ite _ c t e => sumExpr (sumExpr (sumExpr s c) t) e
  | .block _ ss r => sumExpr (ss.foldl sumStmt s) r

partial def sumArg (s : Summary) : CallArg → Summary
  | .val e | .refTemp e => sumExpr s e
  | .ref p => sumPlace s p
  | .refMut p => let s := sumPlace s p; { s with assigned := s.assigned ++ [p.root] }

partial def sumPlace (s : Summary) : Place → Summary
  | .var .. | .const .. => s
  | .index _ _ b i checked =>
    let s := sumExpr (sumPlace s b) i
    if checked then { s with traps := true } else s
  | .field _ b _ _ _ => sumPlace s b

partial def sumStmt (s : Summary) : Stmt → Summary
  | .let _ n _ _ init => let s := sumExpr s init; { s with binders := s.binders ++ [n] }
  | .assign _ p v =>
    let s := sumExpr (sumPlace s p) v
    { s with assigned := s.assigned ++ [p.root] }
  | .forRange _ v _ lo hi body =>
    let s := sumExpr (sumExpr s lo) hi
    body.foldl sumStmt { s with binders := s.binders ++ [v] }
  | .ret _ v => sumExpr s v
  | .expr _ e => sumExpr s e
end

/-! ## Do-notation fragments -/

/-- A `do` element of the emitted code. -/
inductive DoS where
  /-- One line. `isLet`: a `let` (cannot end a sequence). `isRet`: a `return`. -/
  | line (text : String) (isLet : Bool := false) (isRet : Bool := false)
  | ite (cond : String) (thenB elseB : List DoS)
  | loop (var : String) (range : String) (body : List DoS)
  deriving Inhabited

/-- Does control never fall off the end of this sequence? -/
partial def diverges (b : List DoS) : Bool :=
  match b.getLast? with
  | some (.line _ _ true) => true
  | some (.ite _ t e) => diverges t && diverges e
  | _ => false

/-- Drop the dead code after an element that never falls through (a `return`, or an `if`
whose branches both diverge), in every nested sequence. Such code arises inside one
expression whose operand diverges, e.g. `x + (if (c) { return 1 } else { return 2 })`: the
`addC` after the operand is never reached. Lean rejects nothing there, but reports
"This `do` element and its control-flow region are dead code", and a model must check
without diagnostics. -/
partial def cutDead : List DoS → List DoS
  | [] => []
  | d :: rest =>
    let d := match d with
      | .ite c t e => .ite c (cutDead t) (cutDead e)
      | .loop v r b => .loop v r (cutDead b)
      | l => l
    if diverges [d] then [d] else d :: cutDead rest

/-- Make `b` a valid non-final `do` sequence (non-empty, not ending in a `let`). -/
def fixSeq (b : List DoS) : List DoS :=
  match b.getLast? with
  | none => [.line "pure ()"]
  | some (.line _ true _) => b ++ [.line "pure ()"]
  | _ => b

mutual
partial def renderDoS (ind : String) : DoS → List String
  | .line t _ _ => [ind ++ t]
  | .ite c t e =>
    [ind ++ s!"if {c} then"] ++ renderSeq (ind ++ "  ") (fixSeq t) ++
      (if e.isEmpty then [] else [ind ++ "else"] ++ renderSeq (ind ++ "  ") (fixSeq e))
  | .loop v r body => [ind ++ s!"for {v} in {r} do"] ++ renderSeq (ind ++ "  ") (fixSeq body)

partial def renderSeq (ind : String) (b : List DoS) : List String :=
  b.foldl (fun acc d => acc ++ renderDoS ind d) []
end

/-! ## Environment -/

/-- What the emitter knows about a function. -/
structure FnSig where
  name     : String
  lname    : String
  params   : List Param
  ret      : Ty
  mayTrap  : Bool
  isExtern : Bool
  deriving Inhabited

structure Env where
  prog   : Program
  /-- Clever global name (const, record, function, law) ↦ Lean name. -/
  gnames : List (String × String)
  /-- (record, field) ↦ Lean field name. -/
  fnames : List ((String × String) × String)
  sigs   : List FnSig
  deriving Inhabited

def Env.gname (env : Env) (n : String) : String :=
  match env.gnames.lookup n with
  | some l => l
  | none => quoteIdent n

def Env.fname (env : Env) (r f : String) : String :=
  match env.fnames.lookup (r, f) with
  | some l => l
  | none => quoteIdent f

def Env.sig? (env : Env) (n : String) : Option FnSig := env.sigs.find? (·.name == n)

/-- The record name as a Lean name (for `R.mk`, `R.f`). -/
def Env.rname (env : Env) (r : String) : String := env.gname r

/-- `R.f` accessor. -/
def Env.accessor (env : Env) (r f : String) : String := s!"{env.rname r}.{env.fname r f}"

/-! ## Types and literals -/

def wNs (w : Width) : String := s!"U{w.bits}"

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

/-- Components of a function result: the return type unless `Unit`, then every `&mut`
parameter. -/
def resultTys (ret : Ty) (params : List Param) : List Ty :=
  (if ret.isUnit then [] else [ret]) ++ (params.filter (·.mode == .refMut)).map (·.ty)

def tupleTy (env : Env) : List Ty → String
  | [] => "Unit"
  | [t] => tyStr env t
  | ts => "(" ++ " × ".intercalate (ts.map (tyStr env)) ++ ")"

def tupleTerm : List String → String
  | [] => "()"
  | [t] => t
  | ts => "(" ++ ", ".intercalate ts ++ ")"

/-- Projection of component `k` of an `n`-tuple term `t` (right-nested pairs). -/
def proj (t : String) (k n : Nat) : String :=
  if n ≤ 1 then t
  else
    let seconds := String.join (List.replicate k ".2")
    if k + 1 == n then t ++ seconds else t ++ seconds ++ ".1"

/-! ## Expression compilation (A-normal form in `do` notation) -/

abbrev CM := StateT Nat (Except String)

def fresh : CM String := do
  let n ← get
  set (n + 1)
  pure s!"_t{n}"

/-- A compiled expression: `lines` to run first, then the pure Lean `term`. `stable`: the
term's value cannot be changed by later lines (it mentions no mutable variable). -/
structure CE where
  lines  : List DoS := []
  term   : String
  stable : Bool := true
  deriving Inhabited

/-- Per-function context. -/
structure FCtx where
  env       : Env
  locals    : List (String × String)
  assigned  : List String
  mutParams : List Param
  retTy     : Ty

def FCtx.local (fc : FCtx) (n : String) : String :=
  match fc.locals.lookup n with
  | some l => l
  | none => quoteIdent n

/-- Bind a term to a fresh temp. -/
def freeze (c : CE) : CM (List DoS × CE) := do
  if c.stable then return ([], c)
  let t ← fresh
  return ([.line s!"let {t} := {c.term}" true], { term := t })

/-- Sequence already-compiled operands, left to right: before the lines of operand `k`,
freeze every earlier operand whose term those lines could change. -/
def seqCEs (cs : List CE) : CM (List DoS × List CE) := do
  let mut lines : List DoS := []
  let mut done : Array CE := #[]
  for c in cs do
    if !c.lines.isEmpty then
      let mut done' : Array CE := #[]
      for d in done do
        let (fl, d') ← freeze d
        lines := lines ++ fl
        done' := done'.push d'
      done := done'
      lines := lines ++ c.lines
    done := done.push { c with lines := [] }
  return (lines, done.toList)

/-- An effectful step `let t ← action`. -/
def effect (lines : List DoS) (action : String) : CM CE := do
  let t ← fresh
  return { lines := lines ++ [.line s!"let {t} ← {action}" true], term := t }

def widthOf (t : Ty) : CM Width :=
  match t with
  | .uint w => pure w
  | _ => throw s!"LeanModel: expected an integer type, got {t}"

/-- One step of a place path, from the root outwards. -/
inductive Step where
  /-- Index (a `Nat`-valued term) into an array of length `len`. -/
  | idx (nat : String) (len : Nat)
  /-- Field `f` of record `r`. -/
  | fld (r f : String)
  deriving Inhabited

def getPath (env : Env) (root : String) (path : List Step) : String :=
  path.foldl (fun acc s => match s with
    | .idx i _ => s!"(idxU {acc} {i})"
    | .fld r f => s!"({env.accessor r f} {acc})") root

partial def setPath (env : Env) (cur : String) (path : List Step) (v : String) : String :=
  match path with
  | [] => v
  | .idx i _ :: rest => s!"(vset {cur} {i} {setPath env s!"(idxU {cur} {i})" rest v})"
  | .fld r f :: rest =>
    "{ " ++ cur ++ " with " ++ env.fname r f ++ " := " ++
      setPath env s!"({env.accessor r f} {cur})" rest v ++ " }"

/-- `Nat` term for an index: a literal index is written as a numeral. -/
def natOf (idx : Expr) (term : String) : String :=
  match idx with
  | .lit _ n => toString n
  | _ => s!"{term}.toNat"

/-- If `ls` are only immutable, effect-free `let`s, wrap them around `t` as a term. -/
def letsTerm? (ls : List DoS) (t : String) : Option String := do
  let texts ← ls.mapM fun
    | .line x true false =>
      if x.startsWith "let " && !x.startsWith "let mut " && !(x.splitOn " ← ").length > 1
      then some x else none
    | _ => none
  if texts.isEmpty then some t else some ("(" ++ "; ".intercalate texts ++ "; " ++ t ++ ")")

/-- Term of a (non-short-circuit) binary op; `none` for checked ops, which are effects. -/
def binTerm (op : BinOp) (isBool : Bool) (a b : String) : Option String :=
  if isBool then
    match op with
    | .band => some s!"({a} && {b})"
    | .bor => some s!"({a} || {b})"
    | .bxor => some s!"({a} ^^ {b})"
    | .eq => some s!"({a} == {b})"
    | .ne => some s!"({a} != {b})"
    | _ => none
  else
    match op with
    | .addWrap => some s!"({a} + {b})"
    | .subWrap => some s!"({a} - {b})"
    | .mulWrap => some s!"({a} * {b})"
    | .udivNZ => some s!"({a} / {b})"
    | .uremNZ => some s!"({a} % {b})"
    | .band => some s!"({a} &&& {b})"
    | .bor => some s!"({a} ||| {b})"
    | .bxor => some s!"({a} ^^^ {b})"
    | .shlInRange => some s!"({a} <<< {b})"
    | .lshrInRange => some s!"({a} >>> {b})"
    | .eq => some s!"({a} == {b})"
    | .ne => some s!"({a} != {b})"
    | .ult => some s!"(decide ({a} < {b}))"
    | .ule => some s!"(decide ({a} ≤ {b}))"
    | .ugt => some s!"(decide ({a} > {b}))"
    | .uge => some s!"(decide ({a} ≥ {b}))"
    | _ => none

/-- Name of the checked helper for a trapping op. -/
def checkedHelper : BinOp → Option String
  | .addChecked => some "addC" | .subChecked => some "subC" | .mulChecked => some "mulC"
  | .udivChecked => some "divC" | .uremChecked => some "remC"
  | .shlChecked => some "shlC" | .lshrChecked => some "shrC"
  | _ => none

def castTerm (k : CastKind) (src dst : Ty) (a : String) : CM String := do
  match k with
  | .boolToUInt =>
    let w ← widthOf dst
    pure s!"(if {a} then {litStr w 1} else {litStr w 0})"
  | .zext | .trunc =>
    let ws ← widthOf src
    let wd ← widthOf dst
    if ws == wd then pure a
    else if wd == Width.w128 then pure s!"({a}.toBitVec.setWidth 128)"
    else if ws == Width.w128 then pure s!"(UInt{wd.bits}.ofBitVec ({a}.setWidth {wd.bits}))"
    else pure s!"{a}.toUInt{wd.bits}"

def pair2 (ts : List CE) : String × String × Bool :=
  match ts with
  | [x, y] => (x.term, y.term, x.stable && y.stable)
  | _ => ("", "", true)

/-- The function result for value term `v`: `v` (unless the result is `Unit`) and the current
values of the `&mut` parameters. -/
def retTuple (fc : FCtx) (v : String) : String :=
  tupleTerm ((if fc.retTy.isUnit then [] else [v]) ++ fc.mutParams.map (fc.local ·.name))

mutual
partial def compileExpr (fc : FCtx) : Expr → CM CE
  | .lit ty n => do
    let w ← widthOf ty
    pure { term := litStr w n }
  | .boolLit _ b => pure { term := if b then "true" else "false" }
  | .unit _ => pure { term := "()" }
  | .var _ n _ => pure { term := fc.local n, stable := !fc.assigned.contains n }
  | .const _ n => pure { term := fc.env.gname n }
  | .unary _ op a => do
    let c ← compileExpr fc a
    pure { c with term := match op with
      | .bnot => s!"(~~~{c.term})"
      | .not => s!"(!{c.term})" }
  | .binary ty _ op l r => do
    match op with
    | .and => compileExpr fc (.ite ty l r Expr.ff)
    | .or => compileExpr fc (.ite ty l Expr.tt r)
    | _ =>
      let cl ← compileExpr fc l
      let cr ← compileExpr fc r
      let (lines, ts) ← seqCEs [cl, cr]
      let (a, b, st) := pair2 ts
      let isBool := l.ty.isBool
      match binTerm op isBool a b with
      | some t => pure { lines, term := t, stable := st }
      | none =>
        match checkedHelper op with
        | some h =>
          let w ← widthOf l.ty
          effect lines s!"{wNs w}.{h} {a} {b}"
        | none => throw s!"LeanModel: operator `{op.toString}` not supported on {l.ty}"
  | .cast ty k a => do
    let c ← compileExpr fc a
    let t ← castTerm k a.ty ty c.term
    pure { c with term := t }
  | .intrinsic _ op args => do
    let cs ← args.mapM (compileExpr fc)
    let (lines, ts) ← seqCEs cs
    let w ← match args.head? with
      | some a => widthOf a.ty
      | none => throw s!"LeanModel: intrinsic {op.name} without arguments"
    let argStr := " ".intercalate (ts.map (·.term))
    pure { lines, term := s!"({wNs w}.{op.name} {argStr})", stable := ts.all (·.stable) }
  | .call ty _ callee args => compileCall fc ty callee args
  | .field _ recv r f _ => do
    let c ← compileExpr fc recv
    pure { c with term := s!"({fc.env.accessor r f} {c.term})" }
  | .index _ _ arr idx checked => do
    let ca ← compileExpr fc arr
    let ci ← compileExpr fc idx
    let (lines, ts) ← seqCEs [ca, ci]
    let (a, i, st) := pair2 ts
    if checked then effect lines s!"idxC {a} {natOf idx i}"
    else pure { lines, term := s!"(idxU {a} {natOf idx i})", stable := st }
  | .record _ r fs => do
    let cs ← fs.mapM (compileExpr fc)
    let (lines, ts) ← seqCEs cs
    let term := if ts.isEmpty then s!"{fc.env.rname r}.mk"
      else s!"({fc.env.rname r}.mk {" ".intercalate (ts.map (·.term))})"
    pure { lines, term, stable := ts.all (·.stable) }
  | .arrayLit ty es => do
    let cs ← es.mapM (compileExpr fc)
    let (lines, ts) ← seqCEs cs
    pure { lines, term := s!"(#v[{", ".intercalate (ts.map (·.term))}] : {tyStr fc.env ty})",
           stable := ts.all (·.stable) }
  | .arrayRepeat ty e n => do
    let c ← compileExpr fc e
    pure { c with term := s!"(Vector.replicate {n} {c.term} : {tyStr fc.env ty})" }
  | .ite ty c t e => do
    let cc ← compileExpr fc c
    let ct ← compileExpr fc t
    let ce ← compileExpr fc e
    if let (some tt, some te) := (letsTerm? ct.lines ct.term, letsTerm? ce.lines ce.term) then
      -- inlined branch `let`s may read mutable variables: then the term is not stable
      pure { lines := cc.lines, term := s!"(if {cc.term} then {tt} else {te})",
             stable := cc.stable && ct.stable && ce.stable && ct.lines.isEmpty &&
               ce.lines.isEmpty }
    else if ty.isUnit then
      pure { lines := cc.lines ++ [.ite cc.term ct.lines ce.lines], term := "()" }
    else
      let tmp ← fresh
      let assign (b : CE) : List DoS :=
        if diverges b.lines then b.lines else b.lines ++ [.line s!"{tmp} := {b.term}"]
      pure { lines := cc.lines ++
                [.line s!"let mut {tmp} : {tyStr fc.env ty} := default" true,
                 .ite cc.term (assign ct) (assign ce)],
             term := tmp }
  | .block _ ss r => do
    let ls ← ss.mapM (compileStmt fc)
    let cr ← compileExpr fc r
    pure { cr with lines := ls.foldl (· ++ ·) [] ++ cr.lines }
  | .unreachable ty => pure { term := s!"(default : {tyStr fc.env ty})" }

/-- Evaluate a place's index expressions (root first) with their bounds checks. Returns the
lines, the Lean root variable, and the path (index terms frozen into temps). -/
partial def compilePlace (fc : FCtx) : Place → CM (List DoS × String × List Step)
  | .var _ n _ => pure ([], fc.local n, [])
  | .const _ n => pure ([], fc.env.gname n, [])
  | .index _ _ base idx checked => do
    let (bl, root, path) ← compilePlace fc base
    let len ← match base.ty with
      | .array _ n => pure n
      | t => throw s!"LeanModel: indexing a non-array place of type {t}"
    let ci ← compileExpr fc idx
    -- the index is used after later evaluations (the assigned value, other arguments)
    let (il, iterm) ← if ci.stable then pure (ci.lines, ci.term) else do
      let t ← fresh
      pure (ci.lines ++ [.line s!"let {t} := {ci.term}" true], t)
    let nat := natOf idx iterm
    let chk := if checked then [DoS.line s!"chkIdx {nat} {len}"] else []
    pure (bl ++ il ++ chk, root, path ++ [.idx nat len])
  | .field _ base r f _ => do
    let (bl, root, path) ← compilePlace fc base
    pure (bl, root, path ++ [.fld r f])

partial def compileCall (fc : FCtx) (ty : Ty) (callee : String) (args : List CallArg) :
    CM CE := do
  let some sig := fc.env.sig? callee | throw s!"LeanModel: unknown function `{callee}`"
  let mut ces : Array CE := #[]
  let mut muts : Array (String × List Step) := #[]
  for a in args do
    match a with
    | .val e | .refTemp e => ces := ces.push (← compileExpr fc e)
    | .ref p | .refMut p =>
      let (pl, root, path) ← compilePlace fc p
      let rootStable := !fc.assigned.contains p.root
      ces := ces.push { lines := pl, term := getPath fc.env root path, stable := rootStable }
      if a matches .refMut _ then muts := muts.push (root, path)
  let (lines, ts) ← seqCEs ces.toList
  let callTerm := if ts.isEmpty then sig.lname
    else s!"({sig.lname} {" ".intercalate (ts.map (·.term))})"
  let comps := resultTys ty sig.params
  let n := comps.length
  if n == 0 then
    if sig.mayTrap then return { lines := lines ++ [.line callTerm], term := "()" }
    else return { lines, term := "()" }
  if muts.isEmpty && !sig.mayTrap then
    return { lines, term := callTerm, stable := ts.all (·.stable) }
  let t ← fresh
  let bind := if sig.mayTrap then s!"let {t} ← {callTerm}" else s!"let {t} := {callTerm}"
  let base := if ty.isUnit then 0 else 1
  let wb := muts.toList.zipIdx.map fun ((root, path), k) =>
    DoS.line s!"{root} := {setPath fc.env root path (proj t (base + k) n)}"
  return { lines := lines ++ [.line bind true] ++ wb,
           term := if ty.isUnit then "()" else proj t 0 n }

partial def compileStmt (fc : FCtx) : Stmt → CM (List DoS)
  | .let _ n ty _ init => do
    let c ← compileExpr fc init
    let kw := if fc.assigned.contains n then "let mut" else "let"
    pure (c.lines ++ [.line s!"{kw} {fc.local n} : {tyStr fc.env ty} := {c.term}" true])
  | .assign _ p v => do
    let (pl, root, path) ← compilePlace fc p
    let cv ← compileExpr fc v
    pure (pl ++ cv.lines ++ [.line s!"{root} := {setPath fc.env root path cv.term}"])
  | .forRange _ v w lo hi body => do
    let clo ← compileExpr fc lo
    let chi ← compileExpr fc hi
    let (lines, ts) ← seqCEs [clo, chi]
    let (l, h, _) := pair2 ts
    let bs ← body.mapM (compileStmt fc)
    pure (lines ++ [.loop (fc.local v) s!"(Range{w.bits}.mk {l} {h})" (bs.foldl (· ++ ·) [])])
  | .ret _ v => do
    let c ← compileExpr fc v
    pure (c.lines ++ [.line s!"return {retTuple fc c.term}" false true])
  | .expr _ e => do
    let c ← compileExpr fc e
    pure c.lines
end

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

/-- Lean names for a function's locals (parameters, `let`s, `for` variables). -/
def localNames (env : Env) (names : List String) : List (String × String) := Id.run do
  let mut used : List String := reservedNames ++ env.gnames.map (·.2) ++ env.gnames.map (·.1)
  let mut out : List (String × String) := []
  for n in names do
    if (out.lookup n).isSome then continue
    let base := if n.startsWith "_" || used.contains n then "l_" ++ n else n
    let l := freshName used base
    used := l :: used
    out := out ++ [(n, quoteIdent l)]
  return out

def binderStr (env : Env) (locals : List (String × String)) (ps : List Param) : String :=
  " ".intercalate (ps.map fun p =>
    s!"({(locals.lookup p.name).getD (quoteIdent p.name)} : {tyStr env p.ty})")

def docSig (f : Func) : String :=
  let ps := ", ".intercalate (f.params.map fun p => s!"{p.name}: {p.mode.toString}{p.ty}")
  let kw := if f.isExtern then "extern fun" else if f.isExport then "export fun" else "fun"
  s!"{kw} {f.name}({ps}): {f.ret}"

def renderBody (ind : String) (lines : List DoS) : String :=
  "\n".intercalate (renderSeq ind lines)

/-- Render a pure (`Id`) `do` sequence as a plain Lean term when it only uses immutable
`let`s, `if`s and `return`s (no loops, no mutation): `return v` / the final `pure v` become
`v`, and the code after an `if` with a returning branch moves into the other branch. Plain
terms keep `simp [f]` proofs free of `Id.run`. `none` if the sequence needs `do`. -/
partial def toPureTerm (ind : String) : List DoS → Option (List String)
  | [] => none
  | [.line t _ true] => if t.startsWith "return " then some [ind ++ (t.drop 7).toString] else none
  | [.line t false false] =>
    if t.startsWith "pure " then some [ind ++ (t.drop 5).toString] else none
  | .line t true false :: rest =>
    if t.startsWith "let " && !t.startsWith "let mut " then
      (toPureTerm ind rest).map ([ind ++ t] ++ ·)
    else none
  | .ite c th el :: rest => do
    let (th', el') ←
      if diverges th then some (th, el ++ rest)
      else if diverges el then some (th ++ rest, el)
      else none
    let a ← toPureTerm (ind ++ "  ") th'
    let b ← toPureTerm (ind ++ "  ") el'
    some ([ind ++ s!"if {c} then"] ++ a ++ [ind ++ "else"] ++ b)
  | _ => none

/-- Emit one function. -/
def emitFunc (env : Env) (f : Func) : Except String String := do
  let some sig := env.sig? f.name | throw s!"LeanModel: internal error ({f.name})"
  let comps := resultTys f.ret f.params
  let resTy := tupleTy env comps
  let monTy := if sig.mayTrap then s!"Except Trap {resTy}" else resTy
  let doc := s!"/-- Clever: `{docSig f}` -/\n"
  match f.body with
  | none =>
    let locals := localNames env (f.params.map (·.name))
    let bs := binderStr env locals f.params
    let bs := if bs.isEmpty then "" else " " ++ bs
    return doc ++ s!"opaque {sig.lname}{bs} : {monTy} := .error .unreachable\n"
  | some body =>
    let s := sumExpr {} body
    let locals := localNames env (f.params.map (·.name) ++ s.binders)
    let fc : FCtx := { env, locals, assigned := s.assigned,
                       mutParams := f.params.filter (·.mode == .refMut), retTy := f.ret }
    let (ce, _) ← (compileExpr fc body).run 0
    let ce := { ce with lines := cutDead ce.lines }
    let bs := binderStr env locals f.params
    let header := s!"def {sig.lname}{if bs.isEmpty then "" else " " ++ bs} : {monTy} :="
    let prologue := f.params.filter (s.assigned.contains ·.name) |>.map fun p =>
      DoS.line s!"let mut {fc.local p.name} := {fc.local p.name}" true
    if ce.lines.isEmpty && prologue.isEmpty && !sig.mayTrap then
      return doc ++ header ++ "\n  " ++ retTuple fc ce.term ++ "\n"
    -- peephole: `…; let t ← act; pure t` ⇒ `…; act` (and a lone action needs no `do`)
    let bindPfx := s!"let {ce.term} ← "
    let tailBind? : Option (List DoS × String) :=
      if !sig.mayTrap || !prologue.isEmpty || !fc.mutParams.isEmpty || f.ret.isUnit then none
      else match ce.lines.getLast? with
        | some (.line t true false) =>
          if t.startsWith bindPfx then some (ce.lines.dropLast, (t.drop bindPfx.length).toString)
          else none
        | _ => none
    if let some (pre, act) := tailBind? then
      if pre.isEmpty then return doc ++ header ++ "\n  " ++ act ++ "\n"
      return doc ++ header ++ " do\n" ++ renderBody "  " (pre ++ [.line act]) ++ "\n"
    let final := if diverges ce.lines then [] else [DoS.line s!"pure {retTuple fc ce.term}"]
    if !sig.mayTrap then
      if let some t := toPureTerm "  " (prologue ++ ce.lines ++ final) then
        return doc ++ header ++ "\n" ++ "\n".intercalate t ++ "\n"
    let opener := if sig.mayTrap then "do" else "Id.run do"
    return doc ++ header ++ " " ++ opener ++ "\n" ++
      renderBody "  " (prologue ++ ce.lines ++ final) ++ "\n"

/-- Re-indent captured proof text: the first line is already trimmed; continuation lines keep
their indentation relative to the least-indented one. -/
def proofLines (text : String) : List String :=
  let ls := text.splitOn "\n"
  let blank (l : String) := l.toList.all (·.isWhitespace)
  let indentOf (l : String) := (l.toList.takeWhile (fun c => c == ' ' || c == '\t')).length
  let trimR (cs : List Char) := String.ofList (cs.reverse.dropWhile (·.isWhitespace)).reverse
  match ls with
  | [] => ["sorry"]
  | first :: rest =>
    let m := rest.foldl (fun m l => if blank l then m else min m (indentOf l)) 1000000
    let out := trimR (first.toList.dropWhile (·.isWhitespace)) ::
      rest.map fun l => if blank l then "" else trimR (l.toList.drop m)
    let out := (out.reverse.dropWhile (· == "")).reverse
    if out.all (· == "") then ["sorry"] else out

/-- A law is unproved when it has no proof text (or only whitespace). -/
def lawUnproved (l : Law) : Bool :=
  match l.proof with
  | none => true
  | some t => t.toList.all (·.isWhitespace)

/-- Emit one law: theorem + `.check`. Returns the text and whether it is unproved. -/
def emitLaw (env : Env) (l : Law) : Except String (String × Bool) := do
  let s := sumExpr {} l.claim
  let lname := env.gname l.name
  let locals := localNames env (l.params.map (·.name) ++ s.binders)
  let fc : FCtx := { env, locals, assigned := s.assigned, mutParams := [], retTy := .bool }
  let (ce, _) ← (compileExpr fc l.claim).run 0
  let traps := s.traps || s.calls.any fun c => (env.sig? c).map (·.mayTrap) |>.getD true
  let bs := binderStr env locals l.params
  let bs := if bs.isEmpty then "" else " " ++ bs
  let body (ind : String) := renderBody ind (ce.lines ++ [.line s!"pure {ce.term}"])
  let stmt :=
    if traps then s!"\n    (show Except Trap Bool from do\n{body "      "}) = Except.ok true"
    else if ce.lines.isEmpty then s!" {ce.term} = true"
    else match toPureTerm "      " (ce.lines ++ [.line s!"pure {ce.term}"]) with
      | some t => s!"\n    (\n{"\n".intercalate t}) = true"
      | none => s!"\n    (Id.run do\n{body "      "}) = true"
  let unproved := lawUnproved l
  let proof := match l.proof with
    | some t => if unproved then ["sorry"] else proofLines t
    | none => ["sorry"]
  let proofStr := "\n".intercalate (proof.map ("  " ++ ·))
  -- `Core.Law` is `∀ params, claim = true`: the binders go after the colon so proof text
  -- written for that shape (`intro x; simp`) works; `simp`/`bv_decide`/`omega` still do.
  let allBs := if l.params.isEmpty then "" else s!" ∀{bs},"
  let thm := s!"/-- Clever law `{l.name}`{if unproved then " (unproved)" else ""}. -/\n" ++
    s!"theorem {lname} :{allBs}{stmt} := by\n{proofStr}\n"
  let checkBody :=
    if traps then
      s!"  match (show Except Trap Bool from do\n{body "      "}) with\n  | .ok b => b\n  | .error _ => false"
    else if ce.lines.isEmpty then s!"  {ce.term}"
    else match toPureTerm "    " (ce.lines ++ [.line s!"pure {ce.term}"]) with
      | some t => "\n".intercalate t
      | none => s!"  Id.run do\n{body "    "}"
  let check := s!"/-- Evaluate the claim of law `{l.name}` (`false` if it traps). -/\n" ++
    s!"def {lname}.check{bs} : Bool :=\n{checkBody}\n"
  return (thm ++ "\n" ++ check, unproved)

/-- `f.run`: render a call like `clever run`. -/
def emitRun (env : Env) (f : Func) : String :=
  match env.sig? f.name with
  | none => ""
  | some sig =>
    let locals := localNames env (f.params.map (·.name))
    let n := (resultTys f.ret f.params).length
    let muts := f.params.filter (·.mode == .refMut)
    let base := if f.ret.isUnit then 0 else 1
    let valPart := if f.ret.isUnit then "\"()\"" else s!"Render.render {proj "_r" 0 n}"
    let mutParts := muts.zipIdx.map fun (p, k) =>
      s!" ++ \"\\n{p.name} = \" ++ Render.render {proj "_r" (base + k) n}"
    let render := valPart ++ String.join mutParts
    let call := if f.params.isEmpty then sig.lname
      else s!"{sig.lname} {" ".intercalate (f.params.map fun p => (locals.lookup p.name).getD p.name)}"
    let bs := binderStr env locals f.params
    let bs := if bs.isEmpty then "" else " " ++ bs
    let body := if sig.mayTrap then
        s!"  match {call} with\n  | .ok _r => {render}\n  | .error e => \"trap: \" ++ toString e"
      else s!"  let _r := {call}\n  {render}"
    s!"/-- `clever run {f.name} …` output. -/\ndef {sig.lname}.run{bs} : String :=\n{body}\n"

/-! ## Prelude -/

def preludeCommon : String := "/-- Why a computation trapped (mirrors `Clever.Flow.TrapReason`). -/
inductive Trap where
  | overflow | divByZero | outOfBounds | badShift | unreachable
  deriving Repr, BEq, DecidableEq, Inhabited

def Trap.toString : Trap → String
  | .overflow => \"overflow\" | .divByZero => \"division by zero\"
  | .outOfBounds => \"index out of bounds\" | .badShift => \"shift amount out of range\"
  | .unreachable => \"unreachable\"

instance : ToString Trap := ⟨Trap.toString⟩

-- Lets `decide` settle claims about trapping computations on concrete inputs.
deriving instance DecidableEq for Except

/-- `clever run`-style rendering of values. -/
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

/-- Unchecked array read (Elab proved `i < n`; `default` otherwise). -/
@[simp] def idxU {α : Type} {n : Nat} [Inhabited α] (v : Vector α n) (i : Nat) : α :=
  if h : i < n then v[i] else default

/-- Checked array read. -/
@[simp] def idxC {α : Type} {n : Nat} (v : Vector α n) (i : Nat) : Except Trap α :=
  if h : i < n then .ok v[i] else .error .outOfBounds

/-- Bounds check of a place index. -/
@[simp] def chkIdx (i n : Nat) : Except Trap Unit :=
  if i < n then .ok () else .error .outOfBounds

/-- Array write (no-op out of range; only used after a check or on proved indices). -/
@[simp] def vset {α : Type} {n : Nat} (v : Vector α n) (i : Nat) (x : α) : Vector α n :=
  if h : i < n then v.set i x h else v

/-! Simp lemmas that make `simp [f]` normalise the `do` blocks of the model. -/
@[simp] theorem except_pure_ok {ε α} (a : α) : (pure a : Except ε α) = .ok a := rfl
@[simp] theorem except_ok_bind {ε α β} (a : α) (f : α → Except ε β) :
    ((Except.ok a : Except ε α) >>= f) = f a := rfl
@[simp] theorem except_error_bind {ε α β} (e : ε) (f : α → Except ε β) :
    ((Except.error e : Except ε α) >>= f) = .error e := rfl
@[simp] theorem except_ite_bind {ε α β} (c : Prop) [Decidable c] (x y : Except ε α)
    (f : α → Except ε β) : ((if c then x else y) >>= f) = if c then x >>= f else y >>= f := by
  split <;> rfl
@[simp] theorem except_cond_bind {ε α β} (c : Bool) (x y : Except ε α) (f : α → Except ε β) :
    ((bif c then x else y) >>= f) = bif c then x >>= f else y >>= f := by
  cases c <;> rfl
@[simp] theorem id_run_pure' {α} (x : α) : Id.run (pure x : Id α) = x := rfl

/-- `fuel` iterations of a `for` body starting at index `i`; structural on `fuel`. -/
def loopNat {m : Type u → Type v} {β : Type u} [Monad m] (i : Nat) :
    (fuel : Nat) → β → (Nat → β → m (ForInStep β)) → m β
  | 0, b, _ => pure b
  | n + 1, b, f => do
    match ← f i b with
    | .done b => pure b
    | .yield b => loopNat (i + 1) n b f
"

/-- Prelude helpers for one width. -/
def preludeWidth (w : Width) : String :=
  let n := w.bits
  let ns := wNs w
  let big := w == Width.w128
  let T := if big then "BitVec 128" else s!"UInt{n}"
  let bv (x : String) := if big then x else s!"{x}.toBitVec"
  let ofBv (x : String) := if big then x else s!"UInt{n}.ofBitVec ({x})"
  let ofNat (x : String) := if big then s!"BitVec.ofNat 128 {x}" else s!"UInt{n}.ofNat {x}"
  let wide := match w.double? with
    | some d =>
      let D := if d == Width.w128 then "BitVec 128" else s!"UInt{d.bits}"
      let ofBvD (x : String) := if d == Width.w128 then x else s!"UInt{d.bits}.ofBitVec ({x})"
      let prod := s!"{bv "a"}.setWidth {d.bits} * {bv "b"}.setWidth {d.bits}"
      s!"/-- High {n} bits of the exact product. -/
@[simp] def mulHi (a b : {T}) : {T} := {ofBv s!"({prod}).extractLsb' {n} {n}"}
/-- Exact product. -/
@[simp] def mulWide (a b : {T}) : {D} := {ofBvD prod}
"
    | none => ""
  s!"namespace {ns}
@[simp] def addC (a b : {T}) : Except Trap ({T}) :=
  if BitVec.uaddOverflow {bv "a"} {bv "b"} then .error .overflow else .ok (a + b)
@[simp] def subC (a b : {T}) : Except Trap ({T}) :=
  if a < b then .error .overflow else .ok (a - b)
@[simp] def mulC (a b : {T}) : Except Trap ({T}) :=
  if BitVec.umulOverflow {bv "a"} {bv "b"} then .error .overflow else .ok (a * b)
@[simp] def divC (a b : {T}) : Except Trap ({T}) :=
  if b = 0 then .error .divByZero else .ok (a / b)
@[simp] def remC (a b : {T}) : Except Trap ({T}) :=
  if b = 0 then .error .divByZero else .ok (a % b)
@[simp] def shlC (a b : {T}) : Except Trap ({T}) :=
  if b < {n} then .ok (a <<< b) else .error .badShift
@[simp] def shrC (a b : {T}) : Except Trap ({T}) :=
  if b < {n} then .ok (a >>> b) else .error .badShift
/-- Rotate left by `k mod {n}`. -/
@[simp] def rotl (x k : {T}) : {T} :=
  let s := k % {n}
  (x <<< s) ||| (x >>> (({n} - s) % {n}))
/-- Rotate right by `k mod {n}`. -/
@[simp] def rotr (x k : {T}) : {T} :=
  let s := k % {n}
  (x >>> s) ||| (x <<< (({n} - s) % {n}))
{wide}end {ns}

/-- `for (i in lo until hi)` over `U{n}`. -/
structure Range{n} where
  lo : {T}
  hi : {T}

def Range{n}.forIn \{m : Type u → Type v} \{β : Type u} [Monad m] (r : Range{n}) (b : β)
    (f : {T} → β → m (ForInStep β)) : m β :=
  loopNat r.lo.toNat (r.hi.toNat - r.lo.toNat) b (fun i b => f ({ofNat "i"}) b)

instance [Monad m] : ForIn m Range{n} ({T}) := ⟨Range{n}.forIn⟩
"

def prelude : String :=
  preludeCommon ++ "\n" ++ "\n".intercalate (Width.all.map preludeWidth)

/-! ## Entry points -/

/-- Build the environment (names, function signatures with trap analysis) and the functions
in dependency order. -/
def buildEnv (p : Program) (moduleName : String) : Except String (Env × List Func) := do
  let (gnames, fnames) := buildNames p moduleName
  let sums := p.funcs.map fun f => (f.name, (f.body.map (sumExpr {})).getD {})
  let deps (n : String) := ((sums.lookup n).map (·.calls)).getD []
  for (fn, s) in sums do
    for c in s.calls do
      unless (p.findFunc? c).isSome do throw s!"LeanModel: `{fn}` calls unknown function `{c}`"
  let order ← topoSort (p.funcs.map (·.name)) deps "function"
  let mut sigs : List FnSig := []
  for n in order do
    let some f := p.findFunc? n | throw s!"LeanModel: internal error ({n})"
    let s := (sums.lookup n).getD {}
    let mayTrap := f.isExtern || s.traps ||
      s.calls.any fun c => ((sigs.find? (·.name == c)).map (·.mayTrap)).getD true
    sigs := sigs ++ [{ name := n, lname := (gnames.lookup n).getD (quoteIdent n),
                       params := f.params, ret := f.ret, mayTrap, isExtern := f.isExtern }]
  let funcs := order.filterMap p.findFunc?
  return ({ prog := p, gnames, fnames, sigs }, funcs)

/-- Names of the laws emitted with `by sorry`. -/
def unprovedLaws (p : Program) : List String :=
  (p.laws.filter lawUnproved).map (·.name)

/-- `PROOF_STATUS.md`-style summary of the laws of `p`. -/
def proofStatus (p : Program) (moduleName : String) : String :=
  let row (l : Law) :=
    s!"| `{l.name}` | {if lawUnproved l then "**sorry**" else "proof given"} |"
  s!"# Proof status: `{moduleName}`\n\n| law | status |\n|---|---|\n" ++
    String.join (p.laws.map (row · ++ "\n"))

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
  let (env, funcs) ← buildEnv p moduleName
  let recOrder ← topoSort (p.datas.map (·.name))
    (fun r => ((p.findData? r).map (·.fields.flatMap (tyRecords ·.ty))).getD []) "record"
  let records := recOrder.filterMap p.findData? |>.map (emitRecord env)
  let consts := p.consts.map fun c =>
    s!"/-- Clever: `const {c.name}: {c.ty}` -/\ndef {env.gname c.name} : {tyStr env c.ty} :=\n  {valueTerm env c.value}\n"
  let fs ← funcs.mapM (emitFunc env)
  let laws ← p.laws.mapM (emitLaw env)
  let runs := (funcs.filter (!·.isExtern)).map (emitRun env)
  let unproved := unprovedLaws p
  let unprovedStr := "[" ++ ", ".intercalate (unproved.map fun n => s!"\"{n}\"") ++ "]"
  let unprovedList := if unproved.isEmpty then "none" else ", ".intercalate unproved
  let header := s!"/-
  Lean model of a Clever program, generated by `clever lean` (Clever.Backend.LeanModel).
  Do not edit. Its meaning matches the reference interpreter (Clever/Flow/Interp.lean).
  Functions: {p.funcs.length}, laws: {p.laws.length}, unproved laws (by sorry): {unprovedList}
-/
import Std.Tactic.BVDecide

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit true
-- the kernel needs headroom for `simp` proofs over 64-bit literals
set_option maxRecDepth 100000

namespace {modName}

"
  let sec (title : String) (xs : List String) : String :=
    if xs.isEmpty then "" else s!"/-! ## {title} -/\n\n" ++ "\n".intercalate xs ++ "\n"
  let unprovedDef :=
    s!"/-- Laws stated with `by sorry`. -/\ndef unprovedLaws : List String := {unprovedStr}\n"
  return header ++ "/-! ## Prelude -/\n\n" ++ prelude ++ "\n" ++
    sec "Records" records ++ sec "Constants" consts ++ sec "Functions" fs ++
    sec "Laws" (laws.map (·.1)) ++ sec "Evaluation helpers" (runs ++ [unprovedDef]) ++
    s!"end {modName}\n"

/-- Lean term for a Core value of program `p` (e.g. a `clever run` argument). -/
def argTerm (p : Program) (moduleName : String) (v : Value) : Except String String := do
  let (env, _) ← buildEnv p moduleName
  return valueTerm env v

/-- The call `M.fn.run args` as a Lean term (for `#eval` / `#guard`). -/
def runTerm (p : Program) (moduleName : String) (fn : String) (args : List Value) :
    Except String String := do
  let (env, _) ← buildEnv p moduleName
  let some sig := env.sig? fn | throw s!"LeanModel: no function `{fn}`"
  if sig.isExtern then throw s!"LeanModel: `{fn}` is extern"
  if args.length != sig.params.length then
    throw s!"LeanModel: `{fn}` takes {sig.params.length} arguments, got {args.length}"
  let as := args.map (valueTerm env)
  let qual := s!"{quoteIdent moduleName}.{sig.lname}.run"
  return if as.isEmpty then qual else s!"({qual} {" ".intercalate as})"

/-- `open M in #eval IO.println (M.fn.run args)` (record names in `args` resolve through the
`open`): prints exactly what `clever run fn args` prints. -/
def emitEvalCall (p : Program) (moduleName : String) (fn : String) (args : List Value) :
    Except String String := do
  return s!"open {quoteIdent moduleName} in\n#eval IO.println {← runTerm p moduleName fn args}"

/-- `#guard M.fn.run args == "expected"` (`expected` is the `clever run` output). -/
def emitGuardCall (p : Program) (moduleName : String) (fn : String) (args : List Value)
    (expected : String) : Except String String := do
  return s!"open {quoteIdent moduleName} in\n#guard {← runTerm p moduleName fn args} == {repr expected}"

end Clever.Backend.LeanModel
