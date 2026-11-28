import X25519
import Lean
namespace X25519
namespace C25519

theorem bnat (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

theorem ac_spec (a b : UInt64) (c : Bool) :
    (addCarry64 a b c).1.toNat + 2^64 * (addCarry64 a b c).2.toNat = a.toNat + b.toNat + c.toNat := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  cases c <;> simp only [addCarry64, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, bnat, ← Bool.decide_or,
    Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ite_false, ite_true, UInt64.toNat_zero,
    UInt64.toNat_one, Nat.add_zero] <;> split <;> omega

theorem sb_spec (a b : UInt64) (c : Bool) :
    (subBorrow64 a b c).1.toNat + b.toNat + c.toNat = a.toNat + 2^64 * (subBorrow64 a b c).2.toNat := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  cases c <;> simp only [subBorrow64, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, bnat, ← Bool.decide_or,
    Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ite_false, ite_true, UInt64.toNat_zero,
    UInt64.toNat_one, Nat.add_zero] <;> (try split) <;> (try split) <;> omega

open Lean Elab Tactic Meta in
/-- Replace an innermost `addCarry64 x y c` / `subBorrow64 x y c` by a fresh pair `qN`, recording
its carry-chain equation as `hqN` (an equality, so `omega` stays fast). -/
elab "gen_carry" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let isC (s : Expr) := s.isAppOfArity ``X25519.addCarry64 3 || s.isAppOfArity ``X25519.subBorrow64 3
  let inner (s : Expr) := isC s && s.getAppArgs.all (fun a => (a.find? isC).isNone)
  let some e := t.find? inner | throwError "gen_carry: no carry step"
  let args := e.getAppArgs
  let spec := if e.isAppOfArity ``X25519.addCarry64 3 then ``ac_spec else ``sb_spec
  let pf ← mkAppM spec args
  let es ← Term.exprToSyntax e
  let ps ← Term.exprToSyntax pf
  let lctx ← getLCtx
  let mut n := 0
  while (lctx.findFromUserName? (Name.mkSimple s!"q{n}")).isSome do n := n + 1
  let q := mkIdent (Name.mkSimple s!"q{n}")
  let hq := mkIdent (Name.mkSimple s!"hq{n}")
  evalTactic (← `(tactic| (have $hq:ident := $ps; generalize $es = $q at *)))

open Lean Elab Tactic Meta in
/-- Bounds of every generalized carry step `qN`: `qN.1 < 2^64`, `qN.2 ≤ 1`. -/
elab "carry_bounds" : tactic => withMainContext do
  let lctx ← getLCtx
  let mut n := 0
  while (lctx.findFromUserName? (Name.mkSimple s!"q{n}")).isSome do
    let q := mkIdent (Name.mkSimple s!"q{n}")
    evalTactic (← `(tactic| (have := UInt64.toNat_lt ($q).1; have := Bool.toNat_le ($q).2)))
    n := n + 1

macro "gen_carries" : tactic => `(tactic| repeat (gen_carry; try simp (config := {decide := true}) only [Vector.getElem_set, ite_true, ite_false] at *))

theorem ctsel (c : Bool) (x y : UInt64) : ctSelect64 (ctBool c) x y = if c then x else y := by
  cases c <;> simp [ctSelect64, ctBool]
  rw [UInt64.xor_comm x y, ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]
  
theorem shl1_or_shr63 (a b : UInt64) :
    ((a <<< 1) ||| (b >>> 63)).toNat = (2 * a.toNat) % 2^64 + b.toNat / 2^63 := by
  have hb := b.toNat_lt
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have h1 : b.toNat / 2^63 < 2^1 := by omega
  have e : a.toNat * 2 ^ 1 % 2 ^ 64 = (a.toNat % 2^63) <<< 1 := by rw [Nat.shiftLeft_eq]; omega
  rw [e, ← Nat.shiftLeft_add_eq_or_of_lt h1, Nat.shiftLeft_eq]; omega

theorem and_mask63 (a : UInt64) : (a &&& 9223372036854775807).toNat = a.toNat % 2^63 := by
  rw [UInt64.toNat_and]; simp only [UInt64.reduceToNat]
  rw [show (9223372036854775807 : Nat) = 2^63 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem mulHi_toNat (a b : UInt64) : (U64.mulHi a b).toNat = a.toNat * b.toNat / 2^64 := by
  simp only [U64.mulHi, UInt64.toNat_ofBitVec, BitVec.extractLsb'_toNat, BitVec.toNat_mul, BitVec.toNat_setWidth, UInt64.toNat_toBitVec]
  have ha := a.toNat_lt; have hb := b.toNat_lt
  rw [Nat.mod_eq_of_lt (a := a.toNat) (by omega), Nat.mod_eq_of_lt (a := b.toNat) (by omega)]
  have : a.toNat * b.toNat < 2^128 := by
    calc a.toNat * b.toNat < 2^64 * 2^64 := Nat.mul_lt_mul'' ha hb
      _ = 2^128 := by rfl
  rw [Nat.mod_eq_of_lt this, Nat.shiftRight_eq_div_pow]
  have : a.toNat * b.toNat / 2^64 < 2^64 := by omega
  omega


theorem ite10 (c : Bool) : (if c then (1 : UInt64) else 0).toNat = c.toNat := by cases c <;> rfl

theorem iteK (c : Bool) (k : UInt64) : (if c then k else 0).toNat = k.toNat * c.toNat := by
  cases c <;> simp

theorem shr63 (x : UInt64) : (x >>> 63).toNat = x.toNat / 2^63 := by
  rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]

theorem shl1 (x : UInt64) : (x <<< 1).toNat = 2 * x.toNat % 2^64 := by
  rw [UInt64.toNat_shiftLeft]; simp [Nat.shiftLeft_eq, Nat.mul_comm]

theorem mw_lo (a b : UInt64) : (UInt64.ofBitVec ((U64.mulWide a b).setWidth 64)).toNat =
    a.toNat * b.toNat % 2^64 := by
  simp only [U64.mulWide, UInt64.toNat_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_mul,
    UInt64.toNat_toBitVec]
  have ha := a.toNat_lt; have hb := b.toNat_lt
  rw [Nat.mod_eq_of_lt (a := a.toNat) (by omega), Nat.mod_eq_of_lt (a := b.toNat) (by omega)]
  rw [Nat.mod_mod_of_dvd _ (by decide)]

theorem mw_hi (a b : UInt64) : (UInt64.ofBitVec ((U64.mulWide a b >>> (64#128)).setWidth 64)).toNat =
    a.toNat * b.toNat / 2^64 := by
  have h := mulHi_toNat a b
  simp only [U64.mulHi, UInt64.toNat_ofBitVec, BitVec.extractLsb'_toNat] at h
  simp only [U64.mulWide, UInt64.toNat_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat]
  simpa [Nat.shiftRight_eq_div_pow] using h

def val4 (a : Vector UInt64 4) : Nat :=
  a[0].toNat + 2^64 * a[1].toNat + 2^128 * a[2].toNat + 2^192 * a[3].toNat



macro "to_nat" : tactic => `(tactic| simp only [ctsel, ite10, iteK, shl1_or_shr63, and_mask63, mulHi_toNat,
  shr63, shl1, mw_lo, mw_hi,
  UInt64.toNat_mul, UInt64.toNat_add, UInt64.reduceToNat, Bool.toNat_false, Bool.toNat_true,
  Nat.add_zero, Nat.zero_add] at *)

macro "unfold_fe" fs:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic| simp only [$fs,*, idxU, Nat.reduceLT, dite_true, val4, Vector.getElem_mk,
     List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ])

macro "unfold_fe0" : tactic =>
  `(tactic| simp only [idxU, Nat.reduceLT, dite_true, val4, Vector.getElem_mk,
     List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ])

theorem hi_lt (x : UInt64) (k : Nat) (hk : 0 < k) : x.toNat * k / 2^64 < k :=
  Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right x.toNat_lt hk)

theorem bool01 (b : Bool) : b.toNat = 0 ∨ b.toNat = 1 := by cases b <;> simp

open Lean Elab Tactic Meta in
/-- Drop every hypothesis that is an inequality (`<`, `≤`), so that `omega` sees only the exact
carry equations (it has no dark shadow, so many bounds with 2^256-sized coefficients make it
slow or incomplete). -/
elab "clear_ineqs" : tactic => withMainContext do
  let mut g ← getMainGoal
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOf ``LT.lt || ty.isAppOf ``LE.le then
      try g ← g.clear d.fvarId catch _ => pure ()
  replaceMainGoal [g]

open Lean Elab Tactic Meta in
/-- Drop the carry-chain equations `hqN` (for side goals that need only bounds). -/
elab "clear_hq" : tactic => withMainContext do
  let mut g ← getMainGoal
  for d in (← getLCtx) do
    if d.userName.toString.startsWith "hq" then
      try g ← g.clear d.fvarId catch _ => pure ()
  replaceMainGoal [g]

open Lean Elab Tactic Meta in
/-- Generalize the term `e` (found syntactically in the goal and hypotheses) into a fresh variable
named `n`, at `instances` transparency (plain `generalize` unfolds `Nat.div` while matching). -/
def genTermAt (e : Expr) (n : Name) : TacticM Unit := withMainContext do
  let mut fvars : Array FVarId := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if (← withReducible (kabstract (← instantiateMVars d.type) e)).hasLooseBVars then
      fvars := fvars.push d.fvarId
  let g ← getMainGoal
  let (_, g) ← g.revert fvars (preserveOrder := true)
  let (_, g) ← g.generalize #[{ expr := e, xName? := some n }] .reducible
  let (_, g) ← g.introNP fvars.size
  replaceMainGoal [g]

open Lean Elab Tactic Meta in
/-- `gen_term e as x`: `generalize e = x at *` at reducible transparency. -/
elab "gen_term " t:term " as " x:ident : tactic => withMainContext do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  genTermAt (← instantiateMVars e) x.getId

open Lean Elab Tactic Meta in
/-- Generalize `x % 2^64` and `x / 2^64` (for one `x` at a time) into `loN`/`hiN` with
`dmN : x = loN + 2^64 * hiN` and `blN : loN < 2^64`. -/
elab "split_divmod" : tactic => withMainContext do
  let is64 (e : Expr) : Bool :=
    (e.isAppOfArity ``HPow.hPow 6 && (e.getArg! 4).nat? == some 2 && (e.getArg! 5).nat? == some 64) ||
    e.nat? == some 18446744073709551616
  let isDM (e : Expr) : Bool :=
    (e.isAppOfArity ``HMod.hMod 6 || e.isAppOfArity ``HDiv.hDiv 6) && is64 (e.getArg! 5) &&
      (e.getArg! 0).isConstOf ``Nat
  let mut found : Option (Expr × Expr) := none
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if let some e := (← instantiateMVars d.type).find? isDM then
      found := some (e.getArg! 4, e.getArg! 5); break
  if found.isNone then
    if let some e := (← instantiateMVars (← getMainTarget)).find? isDM then
      found := some (e.getArg! 4, e.getArg! 5)
  let some (x, m) := found | throwError "split_divmod: nothing to split"
  let lctx ← getLCtx
  let mut n := 0
  while (lctx.findFromUserName? (Name.mkSimple s!"lo{n}")).isSome do n := n + 1
  let dm := mkIdent (Name.mkSimple s!"dm{n}")
  let b := mkIdent (Name.mkSimple s!"bl{n}")
  let xs ← Term.exprToSyntax x
  let ms ← Term.exprToSyntax m
  evalTactic (← `(tactic| (have $dm:ident : $xs = $xs % $ms + 2^64 * ($xs / $ms) := (Nat.mod_add_div _ _).symm; have $b:ident : $xs % $ms < 2^64 := Nat.mod_lt _ (Nat.two_pow_pos 64))))
  -- the subterms `x % m` and `x / m` exactly as they occur (now at least in `dm`)
  let dmTy ← withMainContext do
    let some d := (← getLCtx).findFromUserName? (Name.mkSimple s!"dm{n}") | throwError "dm"
    instantiateMVars d.type
  let some modE := dmTy.find? (fun e => e.isAppOfArity ``HMod.hMod 6 && e.getArg! 4 == x) | throwError "mod"
  let some divE := dmTy.find? (fun e => e.isAppOfArity ``HDiv.hDiv 6 && e.getArg! 4 == x) | throwError "div"
  genTermAt modE (Name.mkSimple s!"lo{n}")
  genTermAt divE (Name.mkSimple s!"hi{n}")

macro "split_divmods" : tactic => `(tactic| repeat split_divmod)

theorem bsum_mod (x y : Bool) : (x.toNat + y.toNat) % 2^64 = x.toNat + y.toNat := by
  cases x <;> cases y <;> decide

theorem bsum_div63 (x y : Bool) : (x.toNat + y.toNat) / 2^63 = 0 := by
  cases x <;> cases y <;> decide

theorem drop_zero {L R k : Nat} (E : L + 2^512 * k = R) (h : R < 2^512) : L = R := by omega

theorem carry0 {s c x : Nat} (h : s + 2^64 * c = x) (hx : x < 2^64) : c = 0 := by omega

theorem dbl_eq (x y : UInt64) :
    ((x <<< 1) ||| (y >>> 63)).toNat + 2^64 * (x.toNat / 2^63) = 2 * x.toNat + y.toNat / 2^63 := by
  rw [shl1_or_shr63]; have := x.toNat_lt; omega

theorem dbl0_eq (x : UInt64) : (x <<< 1).toNat + 2^64 * (x.toNat / 2^63) = 2 * x.toNat := by
  rw [shl1]; have := x.toNat_lt; omega

open Lean Elab Tactic Meta in
/-- Generalize one doubling step `((x <<< 1) ||| (y >>> 63)).toNat` (or `(x <<< 1).toNat`) into
`zN` with the exact equation `hzN` (the bit shifted out is `x.toNat / 2^63`). -/
elab "split_dbl" : tactic => withMainContext do
  let isShl (e : Expr) := e.isAppOfArity ``HShiftLeft.hShiftLeft 6
  let isOr (e : Expr) := e.isAppOfArity ``HOr.hOr 6 && isShl (e.getArg! 4)
  let isZ (e : Expr) : Bool := e.isAppOfArity ``UInt64.toNat 1 && (isOr (e.getArg! 0) || isShl (e.getArg! 0))
  let mut found : Option Expr := none
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if let some e := (← instantiateMVars d.type).find? isZ then found := some e; break
  if found.isNone then
    if let some e := (← instantiateMVars (← getMainTarget)).find? isZ then found := some e
  let some e := found | throwError "split_dbl: nothing to split"
  let inner := e.getArg! 0
  let lctx ← getLCtx
  let mut n := 0
  while (lctx.findFromUserName? (Name.mkSimple s!"z{n}")).isSome do n := n + 1
  let hz := mkIdent (Name.mkSimple s!"hz{n}")
  let pf ← if isOr inner then
      mkAppM ``dbl_eq #[(inner.getArg! 4).getArg! 4, (inner.getArg! 5).getArg! 4]
    else mkAppM ``dbl0_eq #[inner.getArg! 4]
  let ps ← Term.exprToSyntax pf
  evalTactic (← `(tactic| have $hz:ident := $ps))
  genTermAt e (Name.mkSimple s!"z{n}")

macro "split_dbls" : tactic => `(tactic| repeat split_dbl)

open Lean Elab Tactic Meta in
/-- Generalize one `x / 2^63` into an atom `oN` (the bits shifted out by a doubling). -/
elab "gen_div63" : tactic => withMainContext do
  let is63 (e : Expr) : Bool :=
    (e.isAppOfArity ``HPow.hPow 6 && (e.getArg! 4).nat? == some 2 && (e.getArg! 5).nat? == some 63) ||
    e.nat? == some 9223372036854775808
  let isD (e : Expr) : Bool := e.isAppOfArity ``HDiv.hDiv 6 && is63 (e.getArg! 5)
  let mut found : Option Expr := none
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if let some e := (← instantiateMVars d.type).find? isD then found := some e; break
  if found.isNone then
    if let some e := (← instantiateMVars (← getMainTarget)).find? isD then found := some e
  let some e := found | throwError "gen_div63: nothing"
  let lctx ← getLCtx
  let mut n := 0
  while (lctx.findFromUserName? (Name.mkSimple s!"o{n}")).isSome do n := n + 1
  genTermAt e (Name.mkSimple s!"o{n}")

theorem shr63_eq1 (x : UInt64) : ((x >>> 63 == 1) = true) ↔ 2^63 ≤ x.toNat := by
  rw [beq_iff_eq, ← UInt64.toNat_inj, shr63]; have := x.toNat_lt; simp; omega

theorem bool01' {n : Nat} (h : n ≤ 1) : n = 0 ∨ n = 1 := by omega

def val8 (t : Vector UInt64 8) : Nat :=
  t[0].toNat + 2^64 * t[1].toNat + 2^128 * t[2].toNat + 2^192 * t[3].toNat +
  2^256 * t[4].toNat + 2^320 * t[5].toNat + 2^384 * t[6].toNat + 2^448 * t[7].toNat

theorem forIn_r32 {β : Type} (r : Range32) (b : β) (f : UInt32 → β → Except Trap (ForInStep β)) :
    forIn r b f = Range32.forIn r b f := rfl

theorem mul_le64 (x y : UInt64) : x.toNat * y.toNat ≤ (2^64 - 1) * (2^64 - 1) :=
  Nat.mul_le_mul (by have := x.toNat_lt; omega) (by have := y.toNat_lt; omega)

theorem val4_lt (a : Vector UInt64 4) : val4 a < 2^256 := by
  have := a[0].toNat_lt; have := a[1].toNat_lt; have := a[2].toNat_lt; have := a[3].toNat_lt
  unfold val4; omega

theorem val4_mul (a : Vector UInt64 4) (b : Nat) : val4 a * b =
    a[0].toNat * b + 2^64 * (a[1].toNat * b) + 2^128 * (a[2].toNat * b) + 2^192 * (a[3].toNat * b) := by
  unfold val4; grind

macro "unroll" fs:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic| simp (config := {decide := true}) only [$fs,*, forIn_r32, BitVec.uaddOverflow, BitVec.toNat_ofNat,
    Range32.forIn_eq, loopNat, UInt32.reduceToNat, Nat.reduceSub, Nat.reduceAdd,
    UInt32.reduceOfNat, U32.addC, UInt32.reduceAdd, UInt32.toBitVec_ofNat, ite_false, Bool.false_eq_true,
    except_ok_bind, idxC, chkIdx, idxU, Nat.reduceLT, dite_true, ite_true, except_pure_ok, vset,
    Vector.getElem_set, Nat.reduceEqDiff, Except.ok.injEq, exists_eq_left'])

