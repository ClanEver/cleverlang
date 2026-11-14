import Clever.Core.Core
import Clever.Kernel.Rec.Check

/-!
# Clever.Kernel.Rec.FromCore — elaborated Core to the data kernel's terms (SPEC-v3 §9.3 K1)

The word translation (`Clever/Kernel/FromCore.lean`) unfolds every call and knows scalars
only. This one keeps functions as functions of a signature (`Rec.Sig`), so recursive functions
translate, and gives enums, records and tuples values:

| Core | kernel |
|---|---|
| `Bool`, `U8`..`U128`, `I8`..`I128` | `bool`, `bv w` |
| `Unit` | `unit` |
| a tuple or a record of `n` components | nested pairs, the last component unpaired |
| an `enum` (also `T?` and `Result`) | a datatype; variant `k`'s payload is the tuple of its fields |
| a function of `n` parameters | a function of the tuple of its parameters |

A `&` parameter is its value (it cannot change during the call). `requires` clauses trap at
the start of the body. A call inside a measured recursive group traps unless the callee's
measure is smaller (`recMeasure`), as `Lower` emits it; structural recursion has no guard.

Like the word translation this is **trusted and tested** (§9.6): `clever kernel diff` runs
the translated functions against the interpreter. Every signature it builds is also checked
by the kernel's own type checker (`Sig.ok`) before any proof is accepted.

Not translated yet (refused with `not in the kernel fragment: …`): `&mut` parameters, heap
values (`Buf`, `Bytes`, `Map`), arrays, slices, `while`, `for` over bounds that are not
literals, early `return`, externs, `suspend` functions. Signed arithmetic is written with
the unsigned operations (`Signed`), so the kernel itself has no signed operation.
-/

namespace Clever.Kernel.Rec.FromCore

open Clever.Core
open Clever.Kernel (BOp COp)

abbrev RTy := Clever.Kernel.Rec.Ty
abbrev CTy := Clever.Core.Ty

/-- A term with its type. -/
structure TT where
  tm : Tm
  ty : RTy
  deriving Inhabited

structure St where
  /-- Datatypes by their Core type; the payload types of the constructors. -/
  datas : Array (CTy × List RTy) := #[]
  /-- Functions by name (the body is a placeholder while the function is being translated). -/
  fns : Array (String × Fn) := #[]
  /-- Current values of the locals in scope. -/
  env : List (String × TT) := []
  /-- Effects recorded so far, oldest first. -/
  eff : Array Tm := #[]

abbrev M := StateT St (Except String)

def refuse {α} (what : String) : M α := throw s!"not in the kernel fragment: {what}"

/-! ## Tuples -/

def tupleTy : List RTy → RTy
  | [] => .unit
  | [t] => t
  | t :: ts => .pair t (tupleTy ts)

def tupleTm : List Tm → Tm
  | [] => .lit .unit
  | [t] => t
  | t :: ts => .op2 .pair t (tupleTm ts)

/-- Component `i` of a tuple of `n` components. -/
def proj : Nat → Nat → Tm → Tm
  | 0, _, t | 1, _, t => t
  | _ + 2, 0, t => .op1 .fst t
  | n + 2, i + 1, t => proj (n + 1) i (.op1 .snd t)

/-! ## Sizes and effects -/

/-- The size of a term, counting at most `budget + 1` nodes. -/
def sizeUpTo (budget : Nat) : Tm → Nat
  | .var _ | .lit _ | .trap _ => 1
  | .op1 _ a | .call _ a => sizeUpTo budget a + 1
  | .op2 _ a b =>
    let x := sizeUpTo budget a
    if x > budget then x else x + sizeUpTo (budget - x) b + 1
  | .ite c a b =>
    let x := sizeUpTo budget c
    if x > budget then x else
    let y := sizeUpTo (budget - x) a
    if x + y > budget then x + y else x + y + sizeUpTo (budget - x - y) b + 1

def maxSize : Nat := 100000

def checkSize (t : Tm) : M Unit :=
  if sizeUpTo maxSize t > maxSize then refuse s!"a term of more than {maxSize} nodes" else pure ()

/-- Can evaluation trap or run out of fuel? (a call, a trap, a payload of the wrong variant) -/
def mayFail : Tm → Bool
  | .trap _ | .call .. => true
  | .var _ | .lit _ => false
  | .op1 o a => (match o with | .untag _ => true | _ => false) || mayFail a
  | .op2 _ a b => mayFail a || mayFail b
  | .ite c a b => mayFail c || mayFail a || mayFail b

def seqs (effs : List Tm) (t : Tm) : Tm := effs.foldr Tm.seq t

/-- A `val` bound to a term with a call, or larger than this, is shared (`tailStmts`). -/
def shareSize : Nat := 32

/-- Does the term call a function? -/
def hasCall : Tm → Bool
  | .call .. => true
  | .var _ | .lit _ | .trap _ => false
  | .op1 _ a => hasCall a
  | .op2 _ a b => hasCall a || hasCall b
  | .ite c a b => hasCall c || hasCall a || hasCall b

/-- The effects as one Boolean term (`true` when none fails). -/
def effTerm (effs : Array Tm) : Tm := seqs effs.toList .tt

def pushEff (t : Tm) : M Unit := modify fun s => { s with eff := s.eff.push t }

def record (t : Tm) : M Unit := do
  checkSize t
  if mayFail t then pushEff t else pure ()

def lookupVar (n : String) : M TT := do
  match (← get).env.lookup n with
  | some v => pure v
  | none => throw s!"kernel translation: unbound variable {n}"

def bindVar (n : String) (v : TT) : M Unit := do
  checkSize v.tm
  modify fun s => { s with env := (n, v) :: s.env.filter (·.1 != n) }

def mkIte (c : Tm) (a b : TT) : M TT := do
  if a.ty != b.ty then throw "kernel translation: branches of different types"
  if a.tm == b.tm then return a
  return ⟨.ite c a.tm b.tm, a.ty⟩

def bvLit (w n : Nat) : TT := ⟨.bvLit w n, .bv w⟩
def boolT (t : Tm) : TT := ⟨t, .bool⟩

def asBV (v : TT) : M Nat :=
  match v.ty with
  | .bv w => pure w
  | _ => throw "kernel translation: expected a word"

def asBool (v : TT) : M Tm :=
  if v.ty == .bool then pure v.tm else throw "kernel translation: expected a Bool"

/-! ## Types -/

/-- The kernel type of a Core type; an enum is registered as a datatype the first time. -/
partial def tyOf (p : Program) (t : CTy) : M RTy := do
  match t with
  | .bool => pure .bool
  | .uint w | .sint w => pure (.bv w.bits)
  | .unit => pure .unit
  | .tuple ts => tupleTy <$> ts.mapM (tyOf p)
  | .record n =>
    match p.findData? n with
    | some d => tupleTy <$> d.fields.mapM (fun f => tyOf p f.ty)
    | none => throw s!"kernel translation: unknown record {n}"
  | .adt .. =>
    match (← get).datas.findIdx? (·.1 == t) with
    | some i => pure (.data i)
    | none =>
      let some dd := RecordEnv.enumDef? p.datas t | refuse s!"the type {t}"
      let i := (← get).datas.size
      modify fun s => { s with datas := s.datas.push (t, []) }
      let payloads ← dd.variants.mapM fun v => tupleTy <$> v.fields.mapM (fun f => tyOf p f.ty)
      modify fun s => { s with datas := s.datas.set! i (t, payloads) }
      pure (.data i)
  | t => refuse s!"values of type {t} (heap values, arrays, slices and floats are not translated; a law over them is tested by `clever test`, not proven)"

/-- The number of fields of variant `k` of an enum type. -/
def variantArity (p : Program) (t : CTy) (k : Nat) : M Nat :=
  match RecordEnv.enumDef? p.datas t with
  | some dd =>
    match dd.variants[k]? with
    | some v => pure v.fields.length
    | none => throw s!"kernel translation: {t} has no variant {k}"
  | none => throw s!"kernel translation: {t} is not an enum"

def recordArity (p : Program) (n : String) : M Nat :=
  match p.findData? n with
  | some d => pure d.fields.length
  | none => throw s!"kernel translation: unknown record {n}"

/-! ## Operators -/

def constValue (v : Value) : M TT :=
  match v with
  | .bool b => pure (boolT (.lit (.bool b)))
  | .uint w n | .sint w n => pure (bvLit w.bits n)
  | _ => refuse "constants that are not scalars"

def op2 (o : Op2) (a b : Tm) : Tm := .op2 o a b
def bin (o : BOp) (a b : Tm) : Tm := .op2 (.bin o) a b
def cmp (o : COp) (a b : Tm) : Tm := .op2 (.cmp o) a b

/-! ## Signed arithmetic

`I8`..`I128` are words; their operations are written with the unsigned ones (two's
complement), so the kernel and its soundness proof are unchanged. `x` is negative iff
`x ≥ 2^(w-1)` unsigned; sign extension is `cast (x ^ 2^(w-1)) - 2^(w-1)` at the wider width;
the traps are the ones `Lower` emits (SPEC-v2 §2.3): overflow of `+ - *` outside
`[-2^(w-1), 2^(w-1))`, division by zero and `MIN / -1`, a shift amount of at least `w`. -/

namespace Signed

def msb (w : Nat) : Tm := .bvLit w (2 ^ (w - 1))
/-- `x < 0`. -/
def neg (w : Nat) (x : Tm) : Tm := .op2 (.cmp .ule) (msb w) x
/-- `x < y`, signed. -/
def slt (w : Nat) (x y : Tm) : Tm :=
  .op2 (.cmp .ult) (.op2 (.bin .xor) x (msb w)) (.op2 (.bin .xor) y (msb w))
/-- Sign extension (or the identity) from `fw` to `tw ≥ fw` bits. -/
def sext (fw tw : Nat) (x : Tm) : Tm :=
  if fw == tw then x else
  .op2 (.bin .sub) (.op1 (.cast tw) (.op2 (.bin .xor) x (msb fw))) (.bvLit tw (2 ^ (fw - 1)))
/-- `|x|` as an unsigned word (`|MIN| = 2^(w-1)`). -/
def uabs (w : Nat) (x : Tm) : Tm := .ite (neg w x) (.op2 (.bin .sub) (.bvLit w 0) x) x
/-- `x * y` at `2w` bits, exact. -/
def wideMul (w : Nat) (x y : Tm) : Tm := .op2 (.bin .mul) (sext w (2 * w) x) (sext w (2 * w) y)

/-- A signed operator of Core on two `w`-bit words, `none` if it is not one. -/
def binop (w : Nat) (op : BinOp) (x y : Tm) : Option Tm :=
  let T : Ty := .bv w
  let bin (o : BOp) (a b : Tm) : Tm := .op2 (.bin o) a b
  let lit (n : Nat) : Tm := .bvLit w n
  -- the sign bit of `a` is set: `a ≥ 2^(w-1)`
  let ovf (a : Tm) : Tm := neg w a
  match op with
  | .saddChecked =>
    let s := bin .add x y
    some (.assert T (.bnot (ovf (bin .and (bin .xor x s) (bin .xor y s)))) s)
  | .ssubChecked =>
    let s := bin .sub x y
    some (.assert T (.bnot (ovf (bin .and (bin .xor x y) (bin .xor x s)))) s)
  | .smulChecked =>
    -- the exact product, shifted by 2^(w-1), is below 2^w
    let p := bin .add (wideMul w x y) (.bvLit (2 * w) (2 ^ (w - 1)))
    some (.assert T (.op2 (.cmp .ult) p (.bvLit (2 * w) (2 ^ w))) (bin .mul x y))
  | .sdivChecked | .sremChecked =>
    let ax := uabs w x
    let ay := uabs w y
    let r := if op == .sdivChecked then
        .ite (.bnot (.op2 .eq (neg w x) (neg w y))) (bin .sub (lit 0) (bin .udiv ax ay)) (bin .udiv ax ay)
      else .ite (neg w x) (bin .sub (lit 0) (bin .urem ax ay)) (bin .urem ax ay)
    let minDivMinusOne := Tm.band (.op2 (.cmp .eq) x (lit (2 ^ (w - 1)))) (.op2 (.cmp .eq) y (lit (2 ^ w - 1)))
    some (.assert T (.bnot (.op2 (.cmp .eq) y (lit 0))) (.assert T (.bnot minDivMinusOne) r))
  | .ashrChecked | .ashrInRange =>
    -- `(x ^ msb) >> k` minus `msb >> k`: the floor of the signed value over 2^k
    let r := bin .sub (bin .lshr (bin .xor x (msb w)) y) (bin .lshr (msb w) y)
    some (if op == .ashrChecked then .assert T (.op2 (.cmp .ult) y (lit w)) r else r)
  | _ => none

/-- `x.checkedT()` from `fw` bits (`fs`: signed) to `tw` bits (`ts`): the number must fit. -/
def checkedCast (fs : Bool) (fw : Nat) (ts : Bool) (tw : Nat) (x : Tm) : Tm :=
  let ule (n : Nat) : Tm := .op2 (.cmp .ule) x (.bvLit fw n)
  let fits : List Tm :=
    if fs then
      if ts then
        if tw < fw then
          [.bnot (slt fw x (.bvLit fw (2 ^ fw - 2 ^ (tw - 1)))),
           .bnot (slt fw (.bvLit fw (2 ^ (tw - 1) - 1)) x)]
        else []
      else
        -- not negative, and below 2^tw
        [.bnot (neg fw x)] ++ (if tw < fw then [ule (2 ^ tw - 1)] else [])
    else
      let mx := if ts then 2 ^ (tw - 1) - 1 else 2 ^ tw - 1
      if mx < 2 ^ fw - 1 then [ule mx] else []
  let conv : Tm :=
    if tw ≤ fw then (if tw == fw then x else .op1 (.cast tw) x)
    else if fs then sext fw tw x else .op1 (.cast tw) x
  fits.foldr (fun c t => .assert (.bv tw) c t) conv

end Signed

def binop (op : BinOp) (a b : TT) : M TT := do
  match a.ty with
  | .bool =>
    let x := a.tm; let y ← asBool b
    match op with
    | .and => pure (boolT (.band x y))
    | .or => pure (boolT (.bor x y))
    | .eq => pure (boolT (.eq x y))
    | .ne => pure (boolT (.bnot (.eq x y)))
    -- non-short-circuit `&`, `|`, `^`: both operands are evaluated
    | .band => pure (boolT (.seq y (.band x y)))
    | .bor => pure (boolT (.seq y (.bor x y)))
    | .bxor => pure (boolT (.bnot (.eq x y)))
    | _ => refuse s!"Boolean operator {op.toString}"
  | .bv w =>
    let x := a.tm; let y := b.tm
    if b.ty != .bv w then throw "kernel translation: operands of different widths"
    let T : RTy := .bv w
    let word (t : Tm) : M TT := pure ⟨t, T⟩
    let lit (n : Nat) : Tm := .bvLit w n
    let wide (t : Tm) : Tm := .op1 (.cast (2 * w)) t
    let msb := lit (2 ^ (w - 1))
    match op with
    | .addChecked => let s := bin .add x y; word (.assert T (.bnot (cmp .ult s x)) s)
    | .subChecked => word (.assert T (.bnot (cmp .ult x y)) (bin .sub x y))
    | .mulChecked =>
      let hi : Tm := .op1 (.extract w w) (bin .mul (wide x) (wide y))
      word (.assert T (cmp .eq hi (lit 0)) (bin .mul x y))
    | .addWrap => word (bin .add x y)
    | .subWrap => word (bin .sub x y)
    | .mulWrap => word (bin .mul x y)
    | .udivChecked => word (.assert T (.bnot (cmp .eq y (lit 0))) (bin .udiv x y))
    | .uremChecked => word (.assert T (.bnot (cmp .eq y (lit 0))) (bin .urem x y))
    | .udivNZ => word (bin .udiv x y)
    | .uremNZ => word (bin .urem x y)
    | .band => word (bin .and x y)
    | .bor => word (bin .or x y)
    | .bxor => word (bin .xor x y)
    | .shlChecked => word (.assert T (cmp .ult y (lit w)) (bin .shl x y))
    | .lshrChecked => word (.assert T (cmp .ult y (lit w)) (bin .lshr x y))
    | .shlInRange => word (bin .shl x y)
    | .lshrInRange => word (bin .lshr x y)
    | .eq => pure (boolT (.eq x y))
    | .ne => pure (boolT (.bnot (.eq x y)))
    | .ult => pure (boolT (cmp .ult x y))
    | .ule => pure (boolT (cmp .ule x y))
    | .ugt => pure (boolT (cmp .ult y x))
    | .uge => pure (boolT (cmp .ule y x))
    -- signed comparisons: unsigned ones with the sign bit flipped
    | .slt => pure (boolT (cmp .ult (bin .xor x msb) (bin .xor y msb)))
    | .sle => pure (boolT (cmp .ule (bin .xor x msb) (bin .xor y msb)))
    | .sgt => pure (boolT (cmp .ult (bin .xor y msb) (bin .xor x msb)))
    | .sge => pure (boolT (cmp .ule (bin .xor y msb) (bin .xor x msb)))
    | _ =>
      match Signed.binop w op x y with
      | some t => word t
      | none => refuse s!"operator {op.toString} on words"
  | _ =>
    -- equality of values of one type (enums, tuples)
    if a.ty != b.ty then throw "kernel translation: operands of different types"
    match op with
    | .eq => pure (boolT (.eq a.tm b.tm))
    | .ne => pure (boolT (.bnot (.eq a.tm b.tm)))
    | _ => refuse s!"operator {op.toString} on values that are not words"

/-- Rotation by `k mod w`: `(x >> m) | (x << (w - m))`, `m = k % w` (a shift by `w` is 0). -/
def rot (w : Nat) (left : Bool) (x k : Tm) : Tm :=
  let m := bin .urem k (.bvLit w w)
  let r := bin .sub (.bvLit w w) m
  if left then bin .or (bin .shl x m) (bin .lshr x r) else bin .or (bin .lshr x m) (bin .shl x r)

/-- `ms₁` is lexicographically smaller than `ms₂` (components paired). -/
def lexLt : List (Tm × Tm) → Tm
  | [] => .ff
  | [(a, b)] => cmp .ult a b
  | (a, b) :: rest => .bor (cmp .ult a b) (.band (cmp .eq a b) (lexLt rest))

/-- The program, and the function being translated (for the measure guard). -/
structure Ctx where
  prog : Program
  self : Option Func := none
  /-- The parameters of `self` as terms. -/
  selfEnv : List (String × TT) := []

/-! ## Expressions, statements, functions -/

mutual

partial def expr (cx : Ctx) (e : Expr) : M TT := do
  let p := cx.prog
  match e with
  | .lit t n =>
    match ← tyOf p t with
    | .bv w => pure (bvLit w n)
    | _ => refuse "literal"
  | .boolLit _ b => pure (boolT (.lit (.bool b)))
  | .unit _ => pure ⟨.lit .unit, .unit⟩
  | .var _ n mode =>
    if mode == .refMut then refuse "`&mut` parameters"
    lookupVar n
  | .const _ n =>
    match p.findConst? n with
    | some c => constValue c.value
    | none => throw s!"kernel translation: unknown constant {n}"
  | .unary _ op a =>
    let v ← expr cx a
    match op, v.ty with
    | .bnot, .bv w => pure ⟨.op1 .not v.tm, .bv w⟩
    | .not, .bool => pure (boolT (.bnot v.tm))
    | _, _ => refuse "unary operator"
  | .binary _ _ op l r =>
    let a ← expr cx l
    -- `&&` / `||` evaluate the right operand lazily: its effects are guarded
    if op == .and || op == .or then
      let x ← asBool a
      let saved ← get
      set { saved with eff := #[] }
      let b ← expr cx r
      let y ← asBool b
      let st ← get
      set { st with env := saved.env, eff := saved.eff }
      let y := seqs st.eff.toList y
      return boolT (if op == .and then .band x y else .bor x y)
    let b ← expr cx r
    binop op a b
  | .cast t k a =>
    let v ← expr cx a
    let .bv tw ← tyOf p t | refuse "cast to a type that is not a word"
    match k, v.ty with
    | .boolToUInt, .bool => pure ⟨.ite v.tm (.bvLit tw 1) (.bvLit tw 0), .bv tw⟩
    | .zext, .bv _ | .trunc, .bv _ => pure ⟨.op1 (.cast tw) v.tm, .bv tw⟩
    | .sext, .bv fw =>
      if tw < fw then refuse "this cast"
      pure ⟨Signed.sext fw tw v.tm, .bv tw⟩
    | .checked, .bv fw =>
      -- a checked conversion from or to a signed type has its own range
      if a.ty.isSInt || t.isSInt then
        return ⟨Signed.checkedCast a.ty.isSInt fw t.isSInt tw v.tm, .bv tw⟩
      if tw < fw then
        pure ⟨.assert (.bv tw) (cmp .ule v.tm (.bvLit fw (2 ^ tw - 1))) (.op1 (.cast tw) v.tm), .bv tw⟩
      else pure ⟨.op1 (.cast tw) v.tm, .bv tw⟩
    | _, _ => refuse "this cast"
  | .intrinsic t op args =>
    let vs ← args.mapM (expr cx)
    let .bv tw ← tyOf p t | refuse "intrinsic result"
    match op, vs with
    | .mulHi, [a, b] =>
      pure ⟨.op1 (.extract tw tw) (bin .mul (.op1 (.cast (2 * tw)) a.tm) (.op1 (.cast (2 * tw)) b.tm)), .bv tw⟩
    | .mulWide, [a, b] =>
      pure ⟨bin .mul (.op1 (.cast tw) a.tm) (.op1 (.cast tw) b.tm), .bv tw⟩
    | .rotl, [a, b] => pure ⟨rot tw true a.tm b.tm, .bv tw⟩
    | .rotr, [a, b] => pure ⟨rot tw false a.tm b.tm, .bv tw⟩
    | .smulHi, [a, b] =>
      pure ⟨.op1 (.extract tw tw) (Signed.wideMul tw a.tm b.tm), .bv tw⟩
    | .smulWide, [a, b] =>
      let .bv aw := a.ty | refuse "intrinsic mulWide"
      pure ⟨bin .mul (Signed.sext aw tw a.tm) (Signed.sext aw tw b.tm), .bv tw⟩
    | .uabs, [a] => pure ⟨Signed.uabs tw a.tm, .bv tw⟩
    | _, _ => refuse s!"intrinsic {op.name}"
  | .call _ _ callee args => call cx callee args
  | .ite _ c a b =>
    let cv ← expr cx c
    let ct ← asBool cv
    let saved ← get
    set { saved with eff := #[] }
    let va ← expr cx a
    let sa ← get
    set { sa with env := saved.env, eff := #[] }
    let vb ← expr cx b
    let sb ← get
    -- merge: the outer locals take the value of the branch taken
    let mut env : List (String × TT) := []
    for (n, v0) in saved.env do
      let x := (sa.env.lookup n).getD v0
      let y := (sb.env.lookup n).getD v0
      env := env ++ [(n, ← mkIte ct x y)]
    let effs := if sa.eff.isEmpty && sb.eff.isEmpty then saved.eff
      else saved.eff.push (.ite ct (effTerm sa.eff) (effTerm sb.eff))
    set { sb with env := env, eff := effs }
    mkIte ct va vb
  | .block _ stmts result =>
    let saved := (← get).env
    for s in stmts do stmt cx s
    let v ← expr cx result
    -- locals of the block go out of scope; outer locals keep their new values
    modify fun s => { s with env := saved.map fun (n, v0) => (n, (s.env.lookup n).getD v0) }
    pure v
  | .unreachable t => do let T ← tyOf p t; pure ⟨.trap T, T⟩
  | .unwrapFail t _ => do let T ← tyOf p t; pure ⟨.trap T, T⟩
  | .tuple t es =>
    let vs ← es.mapM (expr cx)
    pure ⟨tupleTm (vs.map (·.tm)), ← tyOf p t⟩
  | .record t _ fs =>
    let vs ← fs.mapM (expr cx)
    pure ⟨tupleTm (vs.map (·.tm)), ← tyOf p t⟩
  | .field t recv rname _ index =>
    let v ← expr cx recv
    pure ⟨proj (← recordArity p rname) index v.tm, ← tyOf p t⟩
  -- `x.share()`: another reference to the same value
  | .sliceOp _ _ .bufShare [pl] [] _ => place cx pl
  | .construct t variant args =>
    let .data d ← tyOf p t | throw "kernel translation: a constructor of a type that is not an enum"
    let vs ← args.mapM (expr cx)
    pure ⟨.op1 (.tag d variant) (tupleTm (vs.map (·.tm))), .data d⟩
  | .variantField t e variant field =>
    let v ← expr cx e
    let n ← variantArity p e.ty variant
    pure ⟨proj n field (.op1 (.untag variant) v.tm), ← tyOf p t⟩
  | .cases t scrut arms dflt =>
    let s ← expr cx scrut
    record s.tm
    let T ← tyOf p t
    let saved ← get
    -- every arm is translated from the state before the `when`; locals assigned in arms are
    -- merged like the branches of an `if`
    let mut out : List (Tm × TT × List (String × TT) × Array Tm) := []
    let mut st := saved
    for arm in arms do
      let .mk variants body := arm
      set { st with env := saved.env, eff := #[] }
      let v ← expr cx body
      st ← get
      let cond := match variants.map (fun k => Tm.op1 (.isTag k) s.tm) with
        | [] => Tm.ff
        | c :: cs => cs.foldl Tm.bor c
      out := out ++ [(cond, v, st.env, st.eff)]
    let last ← match dflt with
      | some d =>
        set { st with env := saved.env, eff := #[] }
        let v ← expr cx d
        st ← get
        pure (v, st.env, st.eff)
      | none =>
        -- exhaustive: no variant is left
        pure ((⟨.trap T, T⟩ : TT), saved.env, (#[] : Array Tm))
    -- fold from the last arm
    let mut res : TT := last.1
    let mut envR : List (String × TT) := last.2.1
    let mut effR : Tm := effTerm last.2.2
    let mut anyEff := !last.2.2.isEmpty
    for (cond, v, envA, effA) in out.reverse do
      res ← mkIte cond v res
      let mut env : List (String × TT) := []
      for (n, v0) in saved.env do
        let x := (envA.lookup n).getD v0
        let y := (envR.lookup n).getD v0
        env := env ++ [(n, ← mkIte cond x y)]
      envR := env
      effR := .ite cond (effTerm effA) effR
      anyEff := anyEff || !effA.isEmpty
    set { st with env := envR, eff := if anyEff then saved.eff.push effR else saved.eff }
    pure res
  | _ => refuse "this expression (arrays, slices, heap values and Vec operations are not translated; a law over them is tested by `clever test`, not proven)"

/-- The value at a place that is read (`&` arguments). -/
partial def place (cx : Ctx) (pl : Place) : M TT := do
  let p := cx.prog
  match pl with
  | .var _ n mode =>
    if mode == .refMut then refuse "`&mut` parameters"
    lookupVar n
  | .const _ n =>
    match p.findConst? n with
    | some c => constValue c.value
    | none => throw s!"kernel translation: unknown constant {n}"
  | .field t base rname _ index =>
    let v ← place cx base
    pure ⟨proj (← recordArity p rname) index v.tm, ← tyOf p t⟩
  | .variantField t base variant field =>
    let v ← place cx base
    let n ← variantArity p base.ty variant
    pure ⟨proj n field (.op1 (.untag variant) v.tm), ← tyOf p t⟩
  | _ => refuse "borrowed elements of arrays and slices"

/-- The index of a function in the signature; translated the first time it is called. -/
partial def fnIndex (cx : Ctx) (name : String) : M Nat := do
  let p := cx.prog
  match (← get).fns.findIdx? (·.1 == name) with
  | some i => pure i
  | none =>
    let some f := p.findFunc? name | throw s!"kernel translation: unknown function {name}"
    if f.isExtern then refuse s!"extern function {name}"
    if f.isSuspend then refuse s!"suspend function {name}"
    if f.hw.isSome && f.body.isNone then refuse s!"hardware intrinsic {name}"
    let some body := f.body | refuse s!"function {name} without a body"
    if f.params.any (·.mode == .refMut) then refuse s!"`&mut` parameters ({name})"
    let ptys ← f.params.mapM fun q => tyOf p q.ty
    let ret ← tyOf p f.ret
    let arg := tupleTy ptys
    let i := (← get).fns.size
    modify fun s => { s with fns := s.fns.push (name, { arg, ret, body := .trap ret }) }
    let outer ← get
    let n := f.params.length
    let penv : List (String × TT) :=
      ((f.params.zip ptys).zipIdx).map fun ((q, T), j) => (q.name, ⟨proj n j (.var 0), T⟩)
    set { outer with env := penv, eff := #[] }
    let cx' : Ctx := { cx with self := some f, selfEnv := penv }
    for r in f.requires do
      let c ← expr cx' r.clause
      pushEff (.assert .bool (← asBool c) .tt)
    let v ← fnBody cx' body
    let inner ← get
    let bodyTm := seqs inner.eff.toList v.tm
    checkSize bodyTm
    set { inner with env := outer.env, eff := outer.eff,
                     fns := inner.fns.set! i (name, { arg, ret, body := bodyTm }) }
    pure i

/-- A call: the arguments in order, then the function. Inside a measured recursive group the
call traps unless the callee's measure at the arguments is below the caller's. -/
partial def call (cx : Ctx) (callee : String) (args : List CallArg) : M TT := do
  let p := cx.prog
  let some f := p.findFunc? callee | throw s!"kernel translation: unknown function {callee}"
  let mut vals : List TT := []
  for a in args do
    match a with
    | .val e | .refTemp e => vals := vals ++ [← expr cx e]
    | .ref pl => vals := vals ++ [← place cx pl]
    | .refMut _ => refuse s!"`&mut` arguments (call of {callee})"
  let i ← fnIndex cx callee
  let ret ← tyOf p f.ret
  let callTm : Tm := .call i (tupleTm (vals.map (·.tm)))
  match cx.self with
  | some self =>
    if self.recGroup.contains callee && !f.decreases.isEmpty then
      -- the callee's measure at the arguments, the caller's at its own parameters
      let saved ← get
      set { saved with env := (f.params.zip vals).map fun ((q : Param), v) => (q.name, v) }
      let ms ← f.decreases.mapM (expr cx)
      set { (← get) with env := cx.selfEnv }
      let ns ← self.decreases.mapM (expr cx)
      let st ← get
      set { st with env := saved.env, eff := saved.eff }
      if ms.length != ns.length then throw "kernel translation: measures of different lengths"
      pure ⟨.assert ret (lexLt ((ms.zip ns).map fun (a, b) => (a.tm, b.tm))) callTm, ret⟩
    else pure ⟨callTm, ret⟩
  | none => pure ⟨callTm, ret⟩

/-- A function body: a `return` is accepted only as its last statement. -/
partial def fnBody (cx : Ctx) (body : Expr) : M TT := do
  match body with
  | .block _ stmts result => tailStmts cx stmts result
  | e => expr cx e

/-- The statements at the top level of a function body, then its result. A `val` bound to a
term with a call (or a large one) is **shared**: the rest of the body becomes a function of the signature (a
continuation) whose argument is the locals in scope and the value, so the call is evaluated
once and the rest refers to it by a variable (instead of a copy of the call at every use). -/
partial def tailStmts (cx : Ctx) (stmts : List Stmt) (result : Expr) : M TT := do
  match stmts with
  | [] => expr cx result
  | [.ret _ v] => expr cx v
  | s :: rest =>
    -- a `for` over literal bounds at the top level: its iterations, in place
    if let .forRange pos x w (.lit t a) (.lit _ b) body := s then
      if b ≤ a + 64 then
        let iters := (List.range (b - a)).flatMap fun i =>
          Stmt.let pos x (.uint w) false (.lit t (a + i)) :: body
        return ← tailStmts cx (iters ++ rest) result
    let bound : Option (Expr × (TT → M Unit)) := match s with
      | .let _ n _ _ init => some (init, fun v => bindVar n v)
      | .assign _ (.var _ n _) value => some (value, fun v => bindVar n v)
      | .letTuple _ names init => some (init, fun v => do
          let k := names.length
          let rec tys : RTy → Nat → List RTy
            | t, 0 => [t]
            | .pair a b, j + 1 => a :: tys b j
            | t, _ => [t]
          let ts := tys v.ty (k - 1)
          for ((nm, _), j) in names.zipIdx do
            if let some x := nm then bindVar x ⟨proj k j v.tm, ts.getD j .unit⟩)
      | _ => none
    -- after a statement, locals that became large (assigned in the branches of an `if`) are
    -- shared too: the rest of the body is a function of their values
    let next : M TT := do
      let large := (← get).env.any fun (_, t) => sizeUpTo shareSize t.tm > shareSize
      if large && !(rest.isEmpty && isTrivialResult result) then
        share cx ⟨.lit .unit, .unit⟩ (fun _ => pure ()) rest result
      else tailStmts cx rest result
    match bound with
    | none => stmt cx s; next
    | some (init, bind) =>
      let v ← expr cx init
      if !(hasCall v.tm || sizeUpTo shareSize v.tm > shareSize) || (rest.isEmpty && isTrivialResult result) then
        record v.tm; bind v; next
      else share cx v bind rest result

/-- A result that does not read a local (the shared value would not be used). -/
partial def isTrivialResult : Expr → Bool
  | .lit .. | .boolLit .. | .unit _ => true
  | _ => false

/-- The continuation of a shared `val`: a new function of the locals in scope (and, in a
measured recursive group, the parameters the measure guard reads) and the value. -/
partial def share (cx : Ctx) (v : TT) (bind : TT → M Unit) (rest : List Stmt) (result : Expr) :
    M TT := do
  let p := cx.prog
  let st ← get
  let env := st.env
  let guard := match cx.self with
    | some f => !f.decreases.isEmpty
    | none => false
  let selfEnv := if guard then cx.selfEnv else []
  let parts : List TT := env.map (·.2) ++ selfEnv.map (·.2) ++ [v]
  let n := parts.length
  let arg := tupleTy (parts.map (·.ty))
  let selfName := match cx.self with
    | some f => f.name
    | none => "law"
  let name := s!"{selfName}.k{st.fns.size}"
  let some f := cx.self | throw "kernel translation: a shared value outside a function"
  let ret ← tyOf p f.ret
  let i := st.fns.size
  modify fun s => { s with fns := s.fns.push (name, { arg, ret, body := .trap ret }) }
  let outer ← get
  let comp (j : Nat) : Tm := proj n j (.var 0)
  let env' := env.zipIdx.map fun ((nm, t), j) => (nm, ⟨comp j, t.ty⟩)
  let selfEnv' := selfEnv.zipIdx.map fun ((nm, t), j) => (nm, (⟨comp (env.length + j), t.ty⟩ : TT))
  set { outer with env := env', eff := #[] }
  bind ⟨comp (n - 1), v.ty⟩
  let cx' := if guard then { cx with selfEnv := selfEnv' } else cx
  let r ← tailStmts cx' rest result
  let inner ← get
  let bodyTm := seqs inner.eff.toList r.tm
  checkSize bodyTm
  set { inner with env := outer.env, eff := outer.eff,
                   fns := inner.fns.set! i (name, { arg, ret, body := bodyTm }) }
  pure ⟨.call i (tupleTm (parts.map (·.tm))), ret⟩

partial def stmt (cx : Ctx) (s : Stmt) : M Unit := do
  match s with
  | .let _ n _ _ init =>
    let v ← expr cx init
    record v.tm
    bindVar n v
  | .assign _ (.var _ n _) value =>
    let v ← expr cx value
    record v.tm
    bindVar n v
  | .assign .. => refuse "assignment to an element or a field"
  | .expr _ e =>
    let v ← expr cx e
    record v.tm
  | .letTuple _ names init =>
    let v ← expr cx init
    record v.tm
    let n := names.length
    let rec tys : RTy → Nat → List RTy
      | t, 0 => [t]
      | .pair a b, k + 1 => a :: tys b k
      | t, _ => [t]
    let ts := tys v.ty (n - 1)
    for ((nm, _), j) in names.zipIdx do
      if let some x := nm then
        bindVar x ⟨proj n j v.tm, ts.getD j .unit⟩
  | .forRange _ x w lo hi body =>
    let (.lit _ a, .lit _ b) := (lo, hi) | refuse "`for` with bounds that are not literals"
    if b > a + 64 then refuse "`for` with more than 64 iterations"
    let saved := (← get).env
    for i in List.range (b - a) do
      bindVar x (bvLit w.bits (a + i))
      for s in body do stmt cx s
    modify fun st => { st with env := saved.map fun (n, v0) => (n, (st.env.lookup n).getD v0) }
  | .ret .. => refuse "`return` before the end of a function"
  | .while .. => refuse "`while`"
  | .brk .. => refuse "`break`"
  | _ => refuse "this statement"

end

/-! ## Laws -/

/-- A translated law. Parameter `i` is variable `i`. -/
structure RLaw where
  name : String
  params : List (String × RTy)
  law : Clever.Kernel.Rec.Law
  deriving Inhabited

def sigOf (st : St) : Sig :=
  { datas := st.datas.toList.map (·.2), fns := st.fns.toList.map (·.2) }

/-- Translate one law's claim in the current signature. -/
def lawM (p : Program) (l : Core.Law) : M RLaw := do
  let saved ← get
  set { saved with env := [], eff := #[] }
  let mut ps : List (String × RTy) := []
  for (q, i) in l.params.zipIdx do
    if q.mode == .refMut then refuse "`&mut` parameters"
    let T ← tyOf p q.ty
    bindVar q.name ⟨.var i, T⟩
    ps := ps ++ [(q.name, T)]
  let v ← expr { prog := p } l.claim
  let c ← asBool v
  let claim := seqs (← get).eff.toList c
  checkSize claim
  modify fun s => { s with env := saved.env, eff := saved.eff }
  pure { name := l.name, params := ps, law := { tys := ps.map (·.2), claim } }

/-- Translate laws into one signature. A law outside the fragment gets its refusal; the
others are unaffected. -/
def laws (p : Program) (ls : List Core.Law) : Sig × List (String × Except String RLaw) × List String :=
  let (st, out) := ls.foldl (init := (({} : St), ([] : List (String × Except String RLaw))))
    fun (st, out) l =>
      match (lawM p l).run st with
      | .ok (r, st') => (st', out ++ [(l.name, .ok r)])
      | .error e => (st, out ++ [(l.name, .error e)])
  (sigOf st, out, st.fns.toList.map (·.1))

/-- The expression of a proof script's argument: the program was elaborated with a helper law
`law clever_kernel_expr_i(<the law's parameters>): { val clever_e = (e); true }`, whose
`val`'s initializer is the expression; it is translated over the parameters, its effects
first. -/
def exprM (p : Program) (l : Core.Law) : M Tm := do
  let saved ← get
  set { saved with env := [], eff := #[] }
  for (q, i) in l.params.zipIdx do
    if q.mode == .refMut then refuse "`&mut` parameters"
    bindVar q.name ⟨.var i, ← tyOf p q.ty⟩
  let init ← match l.claim with
    | .block _ [.let _ _ _ _ init] _ => pure init
    | _ => throw "kernel translation: not a script expression"
  let v ← expr { prog := p } init
  let t := seqs (← get).eff.toList v.tm
  checkSize t
  modify fun s => { s with env := saved.env, eff := saved.eff }
  pure t

/-- `laws`, and then the expressions of proof scripts (helper laws, see `exprM`) in the same
signature, so that a script's terms call the functions its law calls. -/
def lawsAndExprs (p : Program) (ls : List Core.Law) (es : List Core.Law) :
    Sig × List (String × Except String RLaw) × List String × List (String × Except String Tm) :=
  let (st, out) := ls.foldl (init := (({} : St), ([] : List (String × Except String RLaw))))
    fun (st, out) l =>
      match (lawM p l).run st with
      | .ok (r, st') => (st', out ++ [(l.name, .ok r)])
      | .error e => (st, out ++ [(l.name, .error e)])
  let (st, outE) := es.foldl (init := (st, ([] : List (String × Except String Tm))))
    fun (st, out) l =>
      match (exprM p l).run st with
      | .ok (t, st') => (st', out ++ [(l.name, .ok t)])
      | .error e => (st, out ++ [(l.name, .error e)])
  (sigOf st, out, st.fns.toList.map (·.1), outE)

/-- Translate functions into one signature (for testing the translation against the
interpreter): each function's index, or its refusal. -/
def funcs (p : Program) (names : List String) : Sig × List (String × Except String Nat) × List String :=
  let (st, out) := names.foldl (init := (({} : St), ([] : List (String × Except String Nat))))
    fun (st, out) n =>
      match (fnIndex { prog := p } n).run st with
      | .ok (i, st') => (st', out ++ [(n, .ok i)])
      | .error e => (st, out ++ [(n, .error e)])
  (sigOf st, out, st.fns.toList.map (·.1))

/-- The Core types of the datatypes of a signature built from `p`, by index. -/
def dataTypes (p : Program) (names : List String) : List CTy :=
  let st := names.foldl (init := ({} : St)) fun st n =>
    match (fnIndex { prog := p } n).run st with
    | .ok (_, st') => st'
    | .error _ => st
  st.datas.toList.map (·.1)

end Clever.Kernel.Rec.FromCore
