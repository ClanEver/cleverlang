import Clever.Core.Core
import Clever.Kernel.Term

/-!
# Clever.Kernel.FromCore — elaborated Core to kernel terms (SPEC-v3 §9.2, §9.6)

`fromCore` gives the kernel the code that ships: the claim of a `law` is translated from the
elaborated Core of the program (`Driver.frontend`), calls are unfolded into the bodies of the
functions they call, and every trap of Core becomes an `assert` (`Term.lean`).

This translation is **trusted and tested**, not proven (§9.6): a wrong translation would
prove a law about different code. `clever kernel eval` evaluates a translated function with
`den` and `tests/kernel/run.sh` compares it with the interpreter (`clever run`) on every
function of `lib/` and `examples/` that the fragment covers.

## The fragment

Scalars only: `Bool` and `U8`..`U128` (signed types are not translated yet). Expressions:
literals, constants, variables, every unsigned and Boolean operator of Core with its trap
(checked `+ - *`, `/ %` by zero, shifts by at least the width), casts (`toUN`, `truncUN`,
`checkedUN`, `Bool.toUN`), `mulHi`, `mulWide`, `rotl`, `rotr`, `if`, blocks, calls of
non-recursive functions with by-value scalar parameters (their `requires` clauses trap as at
run time). Statements: `val`/`var`, assignment to a local, expression statements, `for` over
literal bounds (unrolled, at most `maxUnroll` iterations), and `return` as the last
statement of a function body. Everything else (arrays, records, slices, enums, heap values,
`while`, early `return`, recursion, externs, `suspend` functions) is refused with
`not in the kernel fragment: <construct>`.

## How effects are kept

Local values are substituted. An expression that may trap and whose value is discarded or
bound (a `val` initializer, an expression statement, a call argument) is also recorded as an
**effect**, and the result is `seq e₁ (seq e₂ … value)`, so a trap that the value does not
mention still makes the term trap. A branch's effects are guarded by the branch's condition.
-/

namespace Clever.Kernel.FromCore

open Clever.Core

/-- A kernel term of some type. -/
abbrev KT := Σ t : Ty, Tm t

/-- Limits: how deep calls are unfolded and how many iterations a loop may unroll. -/
def maxDepth : Nat := 64
def maxUnroll : Nat := 64

structure St where
  /-- Current values of the locals in scope. -/
  env : List (String × KT) := []
  /-- Effects recorded so far, oldest first. -/
  eff : Array KT := #[]

abbrev M := StateT St (Except String)

def refuse {α} (what : String) : M α := throw s!"not in the kernel fragment: {what}"

def tyOf : Core.Ty → M (Option Kernel.Ty)
  | .bool => pure (some .bool)
  | .uint w => pure (some (.bv w.bits))
  | .unit => pure none
  | .sint _ => refuse "signed integers"
  | t => refuse s!"values of type {repr t}"

def asBV (w : Nat) (k : KT) : M (Tm (.bv w)) :=
  if h : k.1 = .bv w then pure (h ▸ k.2) else throw s!"kernel translation: expected a {w}-bit word"

def asBool (k : KT) : M (Tm .bool) :=
  if h : k.1 = .bool then pure (h ▸ k.2) else throw "kernel translation: expected a Bool"

def widthOf (k : KT) : M Nat :=
  match k.1 with
  | .bv w => pure w
  | .bool => throw "kernel translation: expected a word"

/-- `seq e₁ (seq e₂ … t)`. -/
def seqs (effs : List KT) (t : Tm ty) : Tm ty :=
  effs.foldr (fun e acc => .seq e.2 acc) t

/-- The effects as one Boolean term (true when none traps). -/
def effTerm (effs : Array KT) : Tm .bool := seqs effs.toList (.blit true)

def pushEff (k : KT) : M Unit := modify fun s => { s with eff := s.eff.push k }

/-- Does the term contain a trap site? Pure terms need not be recorded as effects. -/
def _root_.Clever.Kernel.Tm.mayTrap : Tm t → Bool
  | .var .. | .lit .. | .blit _ => false
  | .bin _ a b | .cmp _ a b | .band a b | .bor a b | .beq a b | .seq a b => a.mayTrap || b.mayTrap
  | .not a | .cast _ a | .extract _ _ a | .bnot a => a.mayTrap
  | .ite c a b => c.mayTrap || a.mayTrap || b.mayTrap
  | .assert .. => true

/-- The size of a term, counting at most `budget + 1` nodes (terms are trees that share
subterms in memory, so an unbounded count can take exponential time). -/
def _root_.Clever.Kernel.Tm.sizeUpTo (budget : Nat) : Tm t → Nat
  | .var .. | .lit .. | .blit _ => 1
  | .bin _ a b | .cmp _ a b | .band a b | .bor a b | .beq a b | .seq a b =>
    let x := a.sizeUpTo budget
    if x > budget then x else x + b.sizeUpTo (budget - x) + 1
  | .not a | .cast _ a | .extract _ _ a | .bnot a => a.sizeUpTo budget + 1
  | .ite c a b =>
    let x := c.sizeUpTo budget
    if x > budget then x else
    let y := a.sizeUpTo (budget - x)
    if x + y > budget then x + y else x + y + b.sizeUpTo (budget - x - y) + 1
  | .assert c a =>
    let x := c.sizeUpTo budget
    if x > budget then x else x + a.sizeUpTo (budget - x) + 1

/-- Terms larger than this are refused (the bit-blaster would not finish either). -/
def maxSize : Nat := 100000

def checkSize (k : KT) : M Unit :=
  if k.2.sizeUpTo maxSize > maxSize then refuse s!"a term of more than {maxSize} nodes" else pure ()

def record (k : KT) : M Unit := do
  checkSize k
  if k.2.mayTrap then pushEff k else pure ()

def mkIte (c : Tm .bool) (a b : KT) : M KT := do
  if h : a.1 = b.1 then
    let b2 := h ▸ b.2
    if a.2.sizeUpTo 2000 ≤ 2000 && b2.sizeUpTo 2000 ≤ 2000 && a.2.render == b2.render then
      return a
    return ⟨a.1, .ite c a.2 (h ▸ b.2)⟩
  else throw "kernel translation: branches of different types"

def lit (w n : Nat) : KT := ⟨.bv w, .lit w n⟩

/-- The program, for constants and callees. -/
structure Ctx where
  prog : Program
  depth : Nat := 0

def constValue (v : Value) : M KT :=
  match v with
  | .bool b => pure ⟨.bool, .blit b⟩
  | .uint w n => pure (lit w.bits n)
  | _ => refuse "constants that are not scalars"

def binop (op : BinOp) (a b : KT) : M KT := do
  match a.1 with
  | .bool =>
    let x ← asBool a; let y ← asBool b
    match op with
    | .and => pure ⟨.bool, .band x y⟩
    | .or => pure ⟨.bool, .bor x y⟩
    | .eq => pure ⟨.bool, .beq x y⟩
    | .ne => pure ⟨.bool, .bnot (.beq x y)⟩
    -- non-short-circuit Boolean `&`, `|`, `^`: both operands are evaluated
    | .band => pure ⟨.bool, .seq y (.band x y)⟩
    | .bor => pure ⟨.bool, .seq y (.bor x y)⟩
    | .bxor => pure ⟨.bool, .bnot (.beq x y)⟩
    | _ => refuse s!"Boolean operator {op.toString}"
  | .bv w =>
    let x ← asBV w a; let y ← asBV w b
    let bv (t : Tm (.bv w)) : M KT := pure ⟨.bv w, t⟩
    let bool (t : Tm .bool) : M KT := pure ⟨.bool, t⟩
    let wide (t : Tm (.bv w)) : Tm (.bv (2 * w)) := .cast (2 * w) t
    match op with
    | .addChecked => let s := Tm.bin .add x y; bv (.assert (.bnot (.cmp .ult s x)) s)
    | .subChecked => bv (.assert (.bnot (.cmp .ult x y)) (.bin .sub x y))
    | .mulChecked =>
      let hi : Tm (.bv w) := .extract w w (.bin .mul (wide x) (wide y))
      bv (.assert (.cmp .eq hi (.lit w 0)) (.bin .mul x y))
    | .addWrap => bv (.bin .add x y)
    | .subWrap => bv (.bin .sub x y)
    | .mulWrap => bv (.bin .mul x y)
    | .udivChecked => bv (.assert (.bnot (.cmp .eq y (.lit w 0))) (.bin .udiv x y))
    | .uremChecked => bv (.assert (.bnot (.cmp .eq y (.lit w 0))) (.bin .urem x y))
    | .udivNZ => bv (.bin .udiv x y)
    | .uremNZ => bv (.bin .urem x y)
    | .band => bv (.bin .and x y)
    | .bor => bv (.bin .or x y)
    | .bxor => bv (.bin .xor x y)
    | .shlChecked => bv (.assert (.cmp .ult y (.lit w w)) (.bin .shl x y))
    | .lshrChecked => bv (.assert (.cmp .ult y (.lit w w)) (.bin .lshr x y))
    | .shlInRange => bv (.bin .shl x y)
    | .lshrInRange => bv (.bin .lshr x y)
    | .eq => bool (.cmp .eq x y)
    | .ne => bool (.bnot (.cmp .eq x y))
    | .ult => bool (.cmp .ult x y)
    | .ule => bool (.cmp .ule x y)
    | .ugt => bool (.cmp .ult y x)
    | .uge => bool (.cmp .ule y x)
    | _ => refuse s!"operator {op.toString} on words"

/-- Rotation by `k mod w`: `(x >> m) | (x << (w - m))`, `m = k % w` (a shift by `w` is 0). -/
def rot (left : Bool) (x k : Tm (.bv w)) : Tm (.bv w) :=
  let m := Tm.bin .urem k (.lit w w)
  let r := Tm.bin .sub (.lit w w) m
  if left then .bin .or (.bin .shl x m) (.bin .lshr x r)
  else .bin .or (.bin .lshr x m) (.bin .shl x r)

/-- The names a statement list assigns (for merging branches). -/
def lookupVar (n : String) : M KT := do
  match (← get).env.lookup n with
  | some v => pure v
  | none => throw s!"kernel translation: unbound variable {n}"

def bindVar (n : String) (v : KT) : M Unit := do
  checkSize v
  modify fun s => { s with env := (n, v) :: s.env.filter (·.1 != n) }

mutual

/-- Translate an expression; `none` for a `Unit` value. -/
partial def expr (cx : Ctx) (e : Expr) : M (Option KT) := do
  match e with
  | .lit t n =>
    match ← tyOf t with
    | some (.bv w) => pure (some (lit w n))
    | _ => refuse "literal"
  | .boolLit _ b => pure (some ⟨.bool, .blit b⟩)
  | .unit _ => pure none
  | .var _ n mode =>
    if mode == .refMut then refuse "`&mut` parameters"
    some <$> lookupVar n
  | .const _ n =>
    match cx.prog.findConst? n with
    | some c => some <$> constValue c.value
    | none => throw s!"kernel translation: unknown constant {n}"
  | .unary _ op a =>
    let some v ← expr cx a | refuse "unit operand"
    match op, v.1 with
    | .bnot, .bv w => pure (some ⟨.bv w, .not (← asBV w v)⟩)
    | .not, .bool => pure (some ⟨.bool, .bnot (← asBool v)⟩)
    | _, _ => refuse "unary operator"
  | .binary _ _ op l r =>
    let some a ← expr cx l | refuse "unit operand"
    -- `&&` / `||` evaluate the right operand lazily: its effects are guarded
    if op == .and || op == .or then
      let x ← asBool a
      let saved ← get
      set { saved with eff := #[] }
      let some b ← expr cx r | refuse "unit operand"
      let y ← asBool b
      let effR := (← get).eff
      set saved
      let y := seqs effR.toList y
      return some ⟨.bool, if op == .and then .band x y else .bor x y⟩
    let some b ← expr cx r | refuse "unit operand"
    some <$> binop op a b
  | .cast t k a =>
    let some v ← expr cx a | refuse "unit operand"
    let some (.bv tw) ← tyOf t | refuse "cast to a non-word type"
    match k, v.1 with
    | .boolToUInt, .bool =>
      pure (some ⟨.bv tw, .ite (← asBool v) (.lit tw 1) (.lit tw 0)⟩)
    | .zext, .bv fw | .trunc, .bv fw => pure (some ⟨.bv tw, .cast tw (← asBV fw v)⟩)
    | .checked, .bv fw =>
      let x ← asBV fw v
      if a.ty.isSInt then refuse "signed casts"
      if tw < fw then
        pure (some ⟨.bv tw, .assert (.cmp .ule x (.lit fw (2 ^ tw - 1))) (.cast tw x)⟩)
      else pure (some ⟨.bv tw, .cast tw x⟩)
    | _, _ => refuse "this cast"
  | .intrinsic t op args =>
    let vs ← args.mapM (expr cx)
    let some (.bv tw) ← tyOf t | refuse "intrinsic result"
    match op, vs with
    | .mulHi, [some a, some b] =>
      let x ← asBV tw a; let y ← asBV tw b
      pure (some ⟨.bv tw, .extract tw tw (.bin .mul (.cast (2 * tw) x) (.cast (2 * tw) y))⟩)
    | .mulWide, [some a, some b] =>
      let w ← widthOf a
      let x ← asBV w a; let y ← asBV w b
      pure (some ⟨.bv tw, .bin .mul (.cast tw x) (.cast tw y)⟩)
    | .rotl, [some a, some b] => pure (some ⟨.bv tw, rot true (← asBV tw a) (← asBV tw b)⟩)
    | .rotr, [some a, some b] => pure (some ⟨.bv tw, rot false (← asBV tw a) (← asBV tw b)⟩)
    | _, _ => refuse s!"intrinsic {op.name}"
  | .call _ _ callee args => call cx callee args
  | .ite _ c a b =>
    let some cv ← expr cx c | refuse "unit condition"
    let ct ← asBool cv
    -- the condition is evaluated before either branch: its trap is an effect even when the
    -- branches agree and the `if` is merged away (`mkIte`)
    record cv
    let saved ← get
    set { saved with eff := #[] }
    let va ← expr cx a
    let sa ← get
    set { saved with eff := #[] }
    let vb ← expr cx b
    let sb ← get
    -- merge: the outer locals take the value of the branch taken
    let mut env : List (String × KT) := []
    for (n, v0) in saved.env do
      let a := (sa.env.lookup n).getD v0
      let b := (sb.env.lookup n).getD v0
      env := env ++ [(n, ← mkIte ct a b)]
    let effs := if sa.eff.isEmpty && sb.eff.isEmpty then saved.eff
      else saved.eff.push ⟨.bool, .ite ct (effTerm sa.eff) (effTerm sb.eff)⟩
    set ({ env, eff := effs } : St)
    match va, vb with
    | some x, some y => some <$> mkIte ct x y
    | _, _ => pure none
  | .block _ stmts result =>
    let saved := (← get).env
    for s in stmts do stmt cx s
    let v ← expr cx result
    -- locals of the block go out of scope; outer locals keep their new values
    modify fun s => { s with env := saved.map fun (n, v0) => (n, (s.env.lookup n).getD v0) }
    pure v
  | .unreachable t =>
    match ← tyOf t with
    | some (.bv w) => pure (some (lit w 0))
    | some .bool => pure (some ⟨.bool, .blit false⟩)
    | none => pure none
  | _ => refuse "this expression (arrays, records, tuples, slices, enums, heap values and Vec operations are not translated; a law over them is tested by `clever test`, not proven)"

/-- Unfold a call: arguments are evaluated in order (their traps are effects), then the
callee's `requires` (each traps when false), then its body. -/
partial def call (cx : Ctx) (callee : String) (args : List CallArg) : M (Option KT) := do
  let some f := cx.prog.findFunc? callee | throw s!"kernel translation: unknown function {callee}"
  if cx.depth ≥ maxDepth then refuse "calls nested deeper than 64"
  if !f.recGroup.isEmpty then refuse s!"recursive function {callee}"
  if f.isExtern then refuse s!"extern function {callee}"
  -- the program fragment (SPEC-v3 §4.2, §10.5): the Lean model leaves it out as well
  if f.isSuspend then refuse s!"suspend function {callee}"
  if f.hw.isSome && f.body.isNone then refuse s!"hardware intrinsic {callee}"
  let some body := f.body | refuse s!"function {callee} without a body"
  let mut vals : List KT := []
  for a in args do
    match a with
    | .val e | .refTemp e =>
      let some v ← expr cx e | refuse "unit argument"
      record v
      vals := vals ++ [v]
    -- a shared borrow of a scalar is its value (it cannot change during the call)
    | .ref (.var ty n mode) =>
      if mode == .refMut then refuse s!"`&mut` arguments (call of {callee})"
      let _ ← tyOf ty
      vals := vals ++ [← lookupVar n]
    | .ref (.const ty n) =>
      let _ ← tyOf ty
      match cx.prog.findConst? n with
      | some c => vals := vals ++ [← constValue c.value]
      | none => throw s!"kernel translation: unknown constant {n}"
    | _ => refuse s!"borrowed arguments other than scalars (call of {callee})"
  if f.params.any (·.mode == .refMut) then refuse s!"`&mut` parameters ({callee})"
  let outer ← get
  set ({ env := f.params.zip vals |>.map (fun (p, v) => (p.name, v)), eff := #[] } : St)
  let cx' : Ctx := { cx with depth := cx.depth + 1 }
  for r in f.requires do
    let some c ← expr cx' r.clause | refuse "unit requires"
    pushEff ⟨.bool, .assert (← asBool c) (.blit true)⟩
  let v ← fnBody cx' body
  let inner ← get
  set { outer with eff := outer.eff ++ inner.eff }
  pure v

/-- A function body: a `return` is accepted only as its last statement. -/
partial def fnBody (cx : Ctx) (body : Expr) : M (Option KT) := do
  match body with
  | .block _ stmts result =>
    match stmts.getLast? with
    | some (.ret _ v) =>
      for s in stmts.dropLast do stmt cx s
      expr cx v
    | _ =>
      for s in stmts do stmt cx s
      expr cx result
  | e => expr cx e

partial def stmt (cx : Ctx) (s : Stmt) : M Unit := do
  match s with
  | .let _ n _ _ init =>
    let some v ← expr cx init | bindVar n ⟨.bool, .blit true⟩
    record v
    bindVar n v
  | .assign _ (.var _ n _) value =>
    let some v ← expr cx value | refuse "unit assignment"
    record v
    bindVar n v
  | .assign .. => refuse "assignment to an element or a field"
  | .expr _ e =>
    if let some v ← expr cx e then record v
  | .forRange _ x w lo hi body =>
    let (.lit _ a, .lit _ b) := (lo, hi) | refuse "`for` with bounds that are not literals"
    if b > a + maxUnroll then refuse s!"`for` with more than {maxUnroll} iterations"
    let saved := (← get).env
    for i in List.range (b - a) do
      bindVar x (lit w.bits (a + i))
      for s in body do stmt cx s
    modify fun st => { st with env := saved.map fun (n, v0) => (n, (st.env.lookup n).getD v0) }
  | .ret .. => refuse "`return` before the end of a function"
  | .while .. => refuse "`while`"
  | .brk .. => refuse "`break`"
  | _ => refuse "this statement"

end

/-- A translated law: its parameters (name, kernel type) and its claim. Parameter `i` is
variable `i`: a word of its width, or for a `Bool` a 1-bit word read as `== 1`. -/
structure KLaw where
  name   : String
  params : List (String × Kernel.Ty)
  claim  : Tm .bool

def paramTerm (i : Nat) : Kernel.Ty → KT
  | .bv w => ⟨.bv w, .var i w⟩
  | .bool => ⟨.bool, .cmp .eq (.var i 1) (.lit 1 1)⟩

def bindParams (ps : List Param) : M (List (String × Kernel.Ty)) := do
  let mut out := []
  for (p, i) in ps.zip (List.range ps.length) do
    if p.mode == .refMut then refuse "`&mut` parameters"
    let some t ← tyOf p.ty | refuse "Unit parameters"
    bindVar p.name (paramTerm i t)
    out := out ++ [(p.name, t)]
  pure out

/-- Translate a law's claim. -/
def law (p : Program) (l : Law) : Except String KLaw := do
  let act : M KLaw := do
    let ps ← bindParams l.params
    let some v ← expr { prog := p } l.claim | refuse "a Unit claim"
    let c ← asBool v
    let claim := seqs (← get).eff.toList c
    checkSize ⟨.bool, claim⟩
    pure { name := l.name, params := ps, claim }
  (·.1) <$> act.run {}

/-- Translate a function to a term over its parameters (variables `0 ..`), for testing the
translation against the interpreter. -/
def func (p : Program) (name : String) : Except String (List (String × Kernel.Ty) × Option KT) := do
  let some f := p.findFunc? name | throw s!"unknown function {name}"
  let act : M (List (String × Kernel.Ty) × Option KT) := do
    let ps ← bindParams f.params
    let args := f.params.map fun q => CallArg.val (.var q.ty q.name .own)
    let v ← call { prog := p } name args
    let effs := (← get).eff.toList
    let r := v.map fun k => (⟨k.1, seqs effs k.2⟩ : KT)
    if let some k := r then checkSize k
    pure (ps, r)
  (·.1) <$> act.run {}

/-- The value of a term with its traps removed (a term that never traps). -/
def strip : Tm t → Tm t
  | .var i w => .var i w
  | .lit w n => .lit w n
  | .blit b => .blit b
  | .bin op a b => .bin op (strip a) (strip b)
  | .not a => .not (strip a)
  | .cast v a => .cast v (strip a)
  | .extract lo len a => .extract lo len (strip a)
  | .cmp op a b => .cmp op (strip a) (strip b)
  | .bnot a => .bnot (strip a)
  | .band a b => .band (strip a) (strip b)
  | .bor a b => .bor (strip a) (strip b)
  | .beq a b => .beq (strip a) (strip b)
  | .ite c a b => .ite (strip c) (strip a) (strip b)
  | .assert _ a => strip a
  | .seq _ b => strip b

/-- A term that never traps and is `true` exactly when `t` does not trap (`Term.ok`). -/
def okTm : Tm t → Tm .bool
  | .var .. | .lit .. | .blit _ => .blit true
  | .bin _ a b | .cmp _ a b | .beq a b | .seq a b => .band (okTm a) (okTm b)
  | .not a | .cast _ a | .extract _ _ a | .bnot a => okTm a
  | .band a b => .band (okTm a) (.bor (.bnot (strip a)) (okTm b))
  | .bor a b => .band (okTm a) (.bor (strip a) (okTm b))
  | .ite c a b => .band (okTm c) (.ite (strip c) (okTm a) (okTm b))
  | .assert c a => .band (.band (okTm c) (strip c)) (okTm a)

/-- The `k`-th `ensures` clause of `f` as a law over `f`'s parameters (SPEC-v3 §9.3): for
every argument, **if the call does not trap**, the clause holds of the arguments and the
result, `!ok(f(x̄)) || claim[result := f(x̄)]`, as the Lean model states it
(`f x̄ = .ok r → claim`). Only scalar results and by-value parameters translate. -/
def ensuresLaw (p : Program) (fname : String) (k : Nat) : Except String KLaw := do
  let some f := p.findFunc? fname | throw s!"unknown function {fname}"
  let some e := f.ensures[k]? | throw s!"{fname} has no ensures clause {k}"
  let act : M KLaw := do
    let ps ← bindParams f.params
    let args := f.params.map fun q => CallArg.val (.var q.ty q.name .own)
    let some r ← call { prog := p } fname args | refuse "a function returning Unit"
    let effs := (← get).eff.toList
    let full : KT := ⟨r.1, seqs effs r.2⟩
    let okc := okTm full.2
    -- the clause, with `result` bound to the value the call returns
    set ({} : St)
    for (q, i) in f.params.zip (List.range f.params.length) do
      let some t ← tyOf q.ty | refuse "Unit parameters"
      bindVar q.name (paramTerm i t)
    bindVar "result" ⟨full.1, strip full.2⟩
    let some v ← expr { prog := p } e.claim | refuse "a Unit claim"
    let c ← asBool v
    let claim := Tm.bor (.bnot okc) (seqs (← get).eff.toList c)
    checkSize ⟨.bool, claim⟩
    pure { name := ensuresName fname k, params := ps, claim }
  (·.1) <$> act.run {}

end Clever.Kernel.FromCore
