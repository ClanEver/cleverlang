import Clever.Flow.Lower
import Clever.Flow.CallSem
import Clever.Kernel.CoreSem

/-!
# Clever.Flow.LowerSound — Core → Flow lowering preserves the semantics (scalar fragment)

`Clever/Flow/Lower.lean` lowers typed Core to Flow. Its recursive functions (`scalar`,
`binary`, `stmtLower`, …) form one `partial` block, which Lean cannot unfold; the code each
construct of the scalar fragment emits is in total definitions that block calls
(`Lower.binScheme`, `shortCircuit`, `unaryScheme`, `castScheme`, `iteScheme`,
`letScheme`, `forScheme`). This file proves those schemes against the two reference
semantics:

* the source: `Clever/Kernel/CoreSem.lean` (`CoreSem.evalBin`, `evalCast`, `eval`), whose
  values are Core `Value`s and whose outcomes are a value, a trap, or `err` (not described);
* the target: `Clever/Flow/CallSem.lean` (`CallSem.exec`), which is `FlowSem.exec` (the
  validator's semantics) plus direct calls.

A Core value of a scalar type lives in Flow as a number (`fv`): `uint w n` as `n` in a
`bv w`, `bool b` as `0`/`1` in a `bv 1`. Each theorem says: run the scheme from any lowering
state (not ghost code); it appends code `cs`, allocates only fresh locals (ids from the
state's `locals.size` on) and returns an operand; whenever the operands hold Core values the
scheme's Core operation maps to a result, running `cs` falls through with the result operand
holding that result and every older local unchanged; whenever the Core operation traps,
running `cs` traps, with the reason the trap table of `Lower.lean` gives.

The schemes (`binScheme_sound`, `unaryScheme_sound`, `castScheme_sound`) are theorems about
the code `Lower` runs. The recursion that strings them together cannot be unfolded, so
`Ref.lowerE` restates it, total by fuel, calling the very same schemes (and Lower's own
`stabilize`, `need`, `wOfTy`, `collect`); `lowerE_pure` proves it sound for the pure
fragment (literals, variables, unary and binary operators with every check, `&&`/`||`,
conversions, value and `Unit` `if`). That the real `Lower` agrees with `Ref.lowerE` beyond
calling the same schemes is not proved here. `Ref.lowerSs`, `Ref.lowerFn` and
`Ref.lowerProg` (statements, `for` loops, calls, whole functions) are defined but have no
theorem yet.
-/

namespace Clever.Flow.LowerSound

open Clever.Flow Lower CallSem
open Clever.Flow.FlowSem (State opnd Out Res)
open Clever.Core (Ty Width Value)

/-! ## Running the lowering monad -/

theorem run_bind {α β : Type} (k : M α) (f : α → M β) (ctx : Ctx) (s : St) :
    ((k >>= f).run ctx).run s = (match (k.run ctx).run s with
      | .ok (a, s1) => ((f a).run ctx).run s1
      | .error e => .error e) := by
  simp only [ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind]
  cases k ctx s with
  | error e => rfl
  | ok p => rfl

theorem run_pure {α : Type} (a : α) (ctx : Ctx) (s : St) :
    ((pure a : M α).run ctx).run s = .ok (a, s) := rfl

theorem fresh_run (ty : VTy) (name : String) (mu : Bool) (ctx : Ctx) (s : St) :
    ((fresh ty name mu).run ctx).run s =
      .ok (s.locals.size,
        { s with locals := s.locals.push { id := s.locals.size, name, ty, mutable := mu } }) :=
  rfl

theorem emit_run (i : Inst) (ctx : Ctx) (s : St) :
    ((emit i).run ctx).run s = .ok ((), { s with code := s.code.push i }) := rfl

theorem bin_run (op : BinOp) (w : W) (a b : Operand) (name : String) (ctx : Ctx) (s : St) :
    ((bin op w a b name).run ctx).run s =
      .ok (.local s.locals.size, { s with
        locals := s.locals.push (Local.mk s.locals.size name (if op.isComparison then .bv .w1 else .bv w) false)
        code := s.code.push (.bin s.locals.size op w a b) }) := rfl

theorem trapIf_run (c : Operand) (r : TrapReason) (ctx : Ctx) (s : St) (hg : s.ghost = false) :
    ((trapIf c r).run ctx).run s =
      .ok ((), { s with sites := s.sites.push { pos := s.here.1, text := s.here.2, reason := r }
                        code := s.code.push (.ite c [.trap r s.sites.size] []) }) := by
  simp [trapIf, hg, newSite, emit, bind, ReaderT.bind, StateT.bind, get, getThe,
    MonadStateOf.get, ReaderT.run, StateT.run, set, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, pure, ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift,
    MonadLift.monadLift, StateT.get, StateT.set, Except.bind]

theorem collect_run {α : Type} (k : M α) (ctx : Ctx) (s : St) :
    ((collect k).run ctx).run s = (match (k.run ctx).run { s with code := #[] } with
      | .ok (r, s1) => .ok ((r, s1.code.toList),
          { s1 with code := s.code, cowFacts := s.cowFacts.filter s1.cowFacts.contains })
      | .error e => .error e) := by
  simp only [collect, bind, ReaderT.bind, StateT.bind, get, getThe, MonadStateOf.get,
    ReaderT.run, StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    ReaderT.pure, StateT.pure, Except.pure, liftM, monadLift, MonadLift.monadLift, StateT.get,
    Except.bind]
  cases k ctx { s with code := #[] } with
  | error e => rfl
  | ok p => rfl

theorem w_beq (a b : W) : (a == b) = decide (a = b) := by cases a <;> cases b <;> rfl

/-- What running a scheme did to the lowering state: appended `cs` to the code, allocated
locals (never fewer), and left the bindings, the slots, the ghost flag and the labels as
they were. -/
structure Grew (s s' : St) (cs : List Inst) : Prop where
  code : s'.code.toList = s.code.toList ++ cs
  size : s.locals.size ≤ s'.locals.size
  vars : s'.vars = s.vars
  varSlots : s'.varSlots = s.varSlots
  ghost : s'.ghost = s.ghost
  labels : s'.labels = s.labels

/-! ## Values and states -/

/-- The Flow value of a scalar Core value: `uint w n ↦ n`, `bool b ↦ 0/1`. -/
def fv : Value → Nat
  | .uint _ n => n
  | .bool b => b.toNat
  | _ => 0

/-- `v` is a value of the scalar type `t` (a `U*` below its bound, or a `Bool`). -/
def VRel : Ty → Value → Prop
  | .uint cw, .uint cw' n => cw' = cw ∧ n < 2 ^ cw.bits
  | .bool, .bool _ => True
  | _, _ => False

/-- `o` is an immediate or a local allocated before `n`. -/
def Below (n : Nat) : Operand → Prop
  | .imm .. => True
  | .local i => @LT.lt Nat instLTNat i n

/-- `σ'` agrees with `σ` on every local allocated before `n`. -/
def Same (n : Nat) (σ σ' : State) : Prop := ∀ i, i < n → σ'.env[i]? = σ.env[i]?

theorem Below.mono {n m : Nat} {o : Operand} (h : Below n o) (hm : n ≤ m) : Below m o := by
  cases o with
  | imm => trivial
  | «local» i => exact Nat.lt_of_lt_of_le h hm

theorem Same.refl (n : Nat) (σ : State) : Same n σ σ := fun _ _ => rfl

theorem Same.trans {n : Nat} {σ1 σ2 σ3 : State} (h1 : Same n σ1 σ2) (h2 : Same n σ2 σ3) :
    Same n σ1 σ3 := fun i hi => (h2 i hi).trans (h1 i hi)

theorem Same.mono {n m : Nat} {σ σ' : State} (h : Same m σ σ') (hm : n ≤ m) : Same n σ σ' :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi hm)

theorem Same.set {n d : Nat} {σ : State} {v : Nat} (h : n ≤ d) : Same n σ (σ.set d v) := by
  intro i hi
  have hne : ¬ d = i := Nat.ne_of_gt (Nat.lt_of_lt_of_le hi h)
  simp only [State.set, Std.TreeMap.getElem?_insert, Nat.compare_eq_eq, hne, ↓reduceIte]

theorem opnd_set_self (σ : State) (d v : Nat) : opnd (σ.set d v) (.local d) = some v := by
  simp [opnd, State.set]

theorem opnd_set_below {σ : State} {d v : Nat} {o : Operand} (h : Below d o) :
    opnd (σ.set d v) o = opnd σ o := by
  cases o with
  | imm => rfl
  | «local» i =>
    have h' : i < d := h
    have hne : ¬ d = i := Nat.ne_of_gt h'
    simp only [opnd, State.set, Std.TreeMap.getElem?_insert, Nat.compare_eq_eq, hne, ↓reduceIte]

theorem opnd_same {n : Nat} {σ σ' : State} {o : Operand} (hb : Below n o) (hs : Same n σ σ') :
    opnd σ' o = opnd σ o := by
  cases o with
  | imm => rfl
  | «local» i => exact hs i hb

/-! ## Running Flow code, one instruction at a time -/

section Steps

variable {call : Oracle} {σ : State} {rest : List Inst} {o : Out}

/-- One step of a straight-line instruction `i` from `σ` to `σ1`. -/
theorem reach_step {i : Inst} {σ1 : State}
    (he : ∀ n, exec call (n + 1) (i :: rest) σ = exec call n rest σ1)
    (h : Reach call rest σ1 o) : Reach call (i :: rest) σ o := by
  obtain ⟨n, hn, ho⟩ := h
  exact ⟨n + 1, by rw [he, hn], ho⟩

theorem reach_bin {d : LocalId} {op : BinOp} {w : W} {a b : Operand} {x y : Nat}
    (ha : opnd σ a = some x) (hb : opnd σ b = some y)
    (h : Reach call rest (σ.set d (Interp.binNat op w x y)) o) :
    Reach call (.bin d op w a b :: rest) σ o :=
  reach_step (fun n => by simp only [exec, ha, hb]) h

theorem reach_not {d : LocalId} {w : W} {a : Operand} {x : Nat} (ha : opnd σ a = some x)
    (h : Reach call rest (σ.set d (Interp.notNat w x)) o) : Reach call (.not d w a :: rest) σ o :=
  reach_step (fun n => by simp only [exec, ha]) h

theorem reach_zext {d : LocalId} {f t : W} {a : Operand} {x : Nat} (ha : opnd σ a = some x)
    (h : Reach call rest (σ.set d x) o) : Reach call (.zext d f t a :: rest) σ o :=
  reach_step (fun n => by simp only [exec, ha]) h

theorem reach_trunc {d : LocalId} {f t : W} {a : Operand} {x : Nat} (ha : opnd σ a = some x)
    (h : Reach call rest (σ.set d (FlowSem.truncNat t x)) o) :
    Reach call (.trunc d f t a :: rest) σ o :=
  reach_step (fun n => by simp only [exec, ha]) h

theorem reach_mov {d : LocalId} {a : Operand} {x : Nat} (ha : opnd σ a = some x)
    (h : Reach call rest (σ.set d x) o) : Reach call (.mov d a :: rest) σ o :=
  reach_step (fun n => by simp only [exec, ha]) h

theorem reach_trap {r : TrapReason} {k : Nat} : Reach call (.trap r k :: rest) σ (.trap r σ) :=
  ⟨1, by simp [exec], by simp⟩

theorem reach_br {l : String} : Reach call (.br l :: rest) σ (.br l σ) :=
  ⟨1, by simp [exec], by simp⟩

theorem exec_ite_eq {c : Operand} {t e : List Inst} {v : Nat} (hc : opnd σ c = some v)
    (n : Nat) : exec call (n + 1) (.ite c t e :: rest) σ =
      thenK call n rest (exec call n (if v ≠ 0 then t else e) σ) := by
  simp only [exec, hc]
  cases exec call n (if v ≠ 0 then t else e) σ <;> rfl

/-- A branch: the arm its condition picks, then the rest. -/
theorem reach_ite {c : Operand} {t e : List Inst} {v : Nat} (hc : opnd σ c = some v)
    (h : Reach call ((if v ≠ 0 then t else e) ++ rest) σ o) :
    Reach call (.ite c t e :: rest) σ o := by
  obtain ⟨r, ⟨N, hN, hr⟩, hk⟩ := reach_append.1 h
  rcases hk with ⟨σ', rfl, M, hM, ho⟩ | ⟨hs, rfl⟩
  · refine ⟨N + M + 1, ?_, ho⟩
    rw [exec_ite_eq hc, exec_mono (OLe.refl call) N M _ _ (by rw [hN]; exact hr), hN]
    simp only [thenK]
    rw [Nat.add_comm, exec_mono (OLe.refl call) M N _ _ (by rw [hM]; exact ho), hM]
  · refine ⟨N + 1, ?_, hr⟩
    rw [exec_ite_eq hc, hN]
    cases r <;> simp_all [thenK, Stops]

theorem reach_brIf_no {c : Operand} {l : String} (hc : opnd σ c = some 0)
    (h : Reach call rest σ o) : Reach call (.brIf c l :: rest) σ o :=
  reach_step (fun n => by simp [exec, hc]) h

theorem reach_brIf_yes {c : Operand} {l : String} {v : Nat} (hc : opnd σ c = some v)
    (hv : v ≠ 0) : Reach call (.brIf c l :: rest) σ (.br l σ) :=
  ⟨1, by simp [exec, hc, hv], by simp⟩

/-- A check `ite c [trap r k] []` that does not fire. -/
theorem reach_check_pass {c : Operand} {r : TrapReason} {k : Nat} (hc : opnd σ c = some 0)
    (h : Reach call rest σ o) : Reach call (.ite c [.trap r k] [] :: rest) σ o :=
  reach_ite hc (by simpa using h)

/-- A check that fires. -/
theorem reach_check_fire {c : Operand} {r : TrapReason} {k : Nat} {v : Nat}
    (hc : opnd σ c = some v) (hv : v ≠ 0) :
    Reach call (.ite c [.trap r k] [] :: rest) σ (.trap r σ) :=
  reach_ite hc (by simpa [hv] using (reach_trap : Reach call (.trap r k :: rest) σ _))

end Steps

/-! ## The operators -/

theorem wOf_bits (cw : Width) : (wOf cw).bits = cw.bits := by cases cw <;> rfl

theorem wOf_modulus (cw : Width) : (wOf cw).modulus = 2 ^ cw.bits := by
  cases cw <;> rfl

/-- The operators `CoreSem.evalBin` describes: the unsigned and Boolean ones (the signed
ones are `err` there, `&&`/`||` short-circuit and have their own scheme). -/
def uOp : Core.BinOp → Bool
  | .addChecked | .subChecked | .mulChecked | .addWrap | .subWrap | .mulWrap
  | .udivChecked | .uremChecked | .udivNZ | .uremNZ | .band | .bor | .bxor
  | .shlChecked | .lshrChecked | .shlInRange | .lshrInRange
  | .eq | .ne | .ult | .ule | .ugt | .uge => true
  | _ => false

/-- The reason a check of `op` traps with (`Lower.lean`, *Checks*). -/
def trapOf : Core.BinOp → TrapReason
  | .udivChecked | .uremChecked => .divByZero
  | .shlChecked | .lshrChecked => .badShift
  | _ => .overflow

/-- The Flow operator of an operator whose scheme is one instruction. -/
def flowOp : Core.BinOp → Option BinOp
  | .addWrap => some .add | .subWrap => some .sub | .mulWrap => some .mul
  | .udivNZ => some .udiv | .uremNZ => some .urem
  | .band => some .and | .bor => some .or | .bxor => some .xor
  | .shlInRange => some .shl | .lshrInRange => some .lshr
  | .eq => some .eq | .ne => some .ne | .ult => some .ult | .ule => some .ule
  | .ugt => some .ugt | .uge => some .uge
  | _ => none

theorem binScheme_one (op : Core.BinOp) (op' : BinOp) (h : flowOp op = some op') (w : W)
    (lv rv : Operand) : binScheme op w lv rv = bin op' w lv rv := by
  cases op <;> simp [flowOp] at h <;> subst h <;> rfl

theorem width_bne_self (w : Width) : (w != w) = false := by cases w <;> rfl

theorem toNat_beq (x y : Nat) : (x == y).toNat = (decide (x = y)).toNat := by
  by_cases h : x = y <;> simp [h]

theorem toNat_bne (x y : Nat) : (x != y).toNat = (decide (x ≠ y)).toNat := by
  by_cases h : x = y <;> simp [h]

/-- A one-instruction operator computes what `evalBin` computes. -/
theorem one_val (op : Core.BinOp) (op' : BinOp) (h : flowOp op = some op') (t : Ty) (w : W)
    (ht : scalarW? t = some w) (a b v : Value) (ha : VRel t a) (hb : VRel t b)
    (he : Kernel.CoreSem.evalBin op a b = .ok v) :
    Interp.binNat op' w (fv a) (fv b) = fv v := by
  cases t with
  | uint cw =>
    simp only [scalarW?, Option.some.injEq] at ht; subst ht
    cases a with
    | uint ca x =>
      cases b with
      | uint cb y =>
        have hm := wOf_modulus cw
        have hk := wOf_bits cw
        obtain ⟨h1, hx⟩ := ha
        obtain ⟨h2, hy⟩ := hb
        subst h1 h2
        cases op <;> simp [flowOp] at h <;> subst h <;>
          simp only [Kernel.CoreSem.evalBin, width_bne_self, Bool.false_eq_true,
            ↓reduceIte] at he
        all_goals
          (repeat' split at he) <;> cases he <;>
          simp only [fv, Interp.binNat, hm, hk, toNat_beq, toNat_bne] <;>
          (repeat' split) <;>
          first | rfl | omega | simp_all | (rw [Nat.mod_eq_of_lt hy]; congr 1; omega)
      | _ => simp [VRel] at hb
    | _ => simp [VRel] at ha
  | bool =>
    simp only [scalarW?, Option.some.injEq] at ht; subst ht
    cases a with
    | bool x =>
      cases b with
      | bool y =>
        cases op <;> simp [flowOp] at h <;> subst h <;>
          simp only [Kernel.CoreSem.evalBin] at he <;> cases he <;>
          cases x <;> cases y <;> rfl
      | _ => simp [VRel] at hb
    | _ => simp [VRel] at ha
  | _ => simp [VRel] at ha

theorem one_noTrap (op : Core.BinOp) (op' : BinOp) (h : flowOp op = some op') (a b : Value) :
    Kernel.CoreSem.evalBin op a b ≠ .trap := by
  intro he
  cases op <;> simp [flowOp] at h <;> cases a <;> cases b <;>
    simp only [Kernel.CoreSem.evalBin] at he <;> (repeat' split at he) <;> simp at he

/-- The scheme of `op` on operands of type `t` (`Bool` or `U*`, Flow width `w`). -/
def SchemeOk (op : Core.BinOp) (t : Ty) (lv rv res : Operand) (n : Nat) (cs : List Inst) : Prop :=
  ∀ (call : Oracle) (σ : State) (a b : Value), VRel t a → VRel t b →
    Below n lv → Below n rv → opnd σ lv = some (fv a) → opnd σ rv = some (fv b) →
    (∀ v, Kernel.CoreSem.evalBin op a b = .ok v →
      ∃ σ', Reach call cs σ (.next σ') ∧ opnd σ' res = some (fv v) ∧ Same n σ σ') ∧
    (Kernel.CoreSem.evalBin op a b = .trap → ∃ σ', Reach call cs σ (.trap (trapOf op) σ'))

theorem runs_of {α : Type} {k : M α} {ctx : Ctx} {s : St} {P : α → St → Prop} (r : α × St)
    (hr : (k.run ctx).run s = .ok r) (hp : P r.1 r.2) :
    ∃ a s', (k.run ctx).run s = .ok (a, s') ∧ P a s' := ⟨r.1, r.2, hr, hp⟩

/-- The operands of a `U*` operator: values of one width, below its bound. -/
theorem uint_args {t : Ty} {w : W} (ht : scalarW? t = some w) {a b : Value} (ha : VRel t a)
    (hb : VRel t b) :
    (∃ cw x y, t = .uint cw ∧ w = wOf cw ∧ a = .uint cw x ∧ b = .uint cw y ∧
      x < (wOf cw).modulus ∧ y < (wOf cw).modulus) ∨
    (∃ x y, t = .bool ∧ w = .w1 ∧ a = .bool x ∧ b = .bool y) := by
  cases t with
  | uint cw =>
    simp only [scalarW?, Option.some.injEq] at ht
    cases a <;> cases b <;> simp only [VRel] at ha hb
    obtain ⟨rfl, hx⟩ := ha; obtain ⟨rfl, hy⟩ := hb
    exact Or.inl ⟨_, _, _, rfl, ht.symm, rfl, rfl, by rw [wOf_modulus]; exact hx,
      by rw [wOf_modulus]; exact hy⟩
  | bool =>
    simp only [scalarW?, Option.some.injEq] at ht
    cases a <;> cases b <;> simp only [VRel] at ha hb
    exact Or.inr ⟨_, _, rfl, ht.symm, rfl, rfl⟩
  | _ => simp [VRel] at ha

theorem toNat_decide_eq_zero (p : Prop) [Decidable p] : (decide p).toNat = 0 ↔ ¬ p := by
  by_cases h : p <;> simp [h]

theorem toNat_decide_ne_zero (p : Prop) [Decidable p] : (decide p).toNat ≠ 0 ↔ p := by
  by_cases h : p <;> simp [h]

/-- `x + y` checked: the sum, and the carry test `s <u x`. -/
theorem addChecked_ok (call : Oracle) (σ : State) (n k : Nat) (w : W) (lv rv : Operand) (x y : Nat)
    (hx : x < w.modulus) (hy : y < w.modulus) (hs : x + y < w.modulus)
    (hl : Below n lv) (ea : opnd σ lv = some x) (eb : opnd σ rv = some y) :
    ∃ σ', Reach call [.bin n .add w lv rv, .bin (n + 1) .ult w (.local n) lv,
        .ite (.local (n + 1)) [.trap .overflow k] []] σ (.next σ') ∧
      opnd σ' (.local n) = some (x + y) ∧ Same n σ σ' := by
  have hc : Interp.binNat .ult w (Interp.binNat .add w x y) x = 0 := by
    simp only [Interp.binNat, Nat.mod_eq_of_lt hs]
    rw [toNat_decide_eq_zero]; omega
  refine ⟨_, reach_bin ea eb (reach_bin (opnd_set_self _ _ _) (by rw [opnd_set_below hl]; exact ea)
    (reach_check_pass (by rw [opnd_set_self, hc]) reach_nil)), ?_, ?_⟩
  · rw [opnd_set_below (show Below (n + 1) (.local n) from Nat.lt_succ_self n), opnd_set_self,
      Interp.binNat, Nat.mod_eq_of_lt hs]
  · exact (Same.set (Nat.le_refl n)).trans (Same.set (Nat.le_succ n))

theorem addChecked_trap (call : Oracle) (σ : State) (n k : Nat) (w : W) (lv rv : Operand)
    (x y : Nat) (hx : x < w.modulus) (hy : y < w.modulus) (hs : ¬ x + y < w.modulus)
    (hl : Below n lv) (ea : opnd σ lv = some x) (eb : opnd σ rv = some y) :
    ∃ σ', Reach call [.bin n .add w lv rv, .bin (n + 1) .ult w (.local n) lv,
        .ite (.local (n + 1)) [.trap .overflow k] []] σ (.trap .overflow σ') := by
  have hc : Interp.binNat .ult w (Interp.binNat .add w x y) x ≠ 0 := by
    apply (toNat_decide_ne_zero _).2
    show (x + y) % w.modulus < x
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  exact ⟨_, reach_bin ea eb (reach_bin (opnd_set_self _ _ _) (by rw [opnd_set_below hl]; exact ea)
    (reach_check_fire (opnd_set_self _ _ _) hc))⟩

theorem subChecked_ok (call : Oracle) (σ : State) (n k : Nat) (w : W) (lv rv : Operand) (x y : Nat)
    (hx : x < w.modulus) (hy : y < w.modulus) (hs : y ≤ x) (hl : Below n lv) (hr : Below n rv)
    (ea : opnd σ lv = some x) (eb : opnd σ rv = some y) :
    ∃ σ', Reach call [.bin n .ult w lv rv, .ite (.local n) [.trap .overflow k] [],
        .bin (n + 1) .sub w lv rv] σ (.next σ') ∧
      opnd σ' (.local (n + 1)) = some (x - y) ∧ Same n σ σ' := by
  have hc : Interp.binNat .ult w x y = 0 := by
    apply (toNat_decide_eq_zero _).2; omega
  refine ⟨_, reach_bin ea eb (reach_check_pass (by rw [opnd_set_self, hc])
    (reach_bin (by rw [opnd_set_below hl]; exact ea) (by rw [opnd_set_below hr]; exact eb)
      reach_nil)), ?_, ?_⟩
  · rw [opnd_set_self]; simp only [Interp.binNat, Nat.mod_eq_of_lt hy]
    rw [show x + (w.modulus - y) = (x - y) + w.modulus by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · exact (Same.set (Nat.le_refl n)).trans (Same.set (Nat.le_succ n))

theorem subChecked_trap (call : Oracle) (σ : State) (n k : Nat) (w : W) (lv rv : Operand)
    (x y : Nat) (hs : ¬ y ≤ x) (ea : opnd σ lv = some x) (eb : opnd σ rv = some y) :
    ∃ σ', Reach call [.bin n .ult w lv rv, .ite (.local n) [.trap .overflow k] [],
        .bin (n + 1) .sub w lv rv] σ (.trap .overflow σ') := by
  have hc : Interp.binNat .ult w x y ≠ 0 := by
    apply (toNat_decide_ne_zero _).2; omega
  exact ⟨_, reach_bin ea eb (reach_check_fire (opnd_set_self _ _ _) hc)⟩

theorem mul_div_lt (m x y : Nat) (hx : x < m) (hy : y < m) : x * y / m < m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · omega
  · exact (Nat.div_lt_iff_lt_mul hm).2 (Nat.mul_lt_mul_of_lt_of_lt hx hy)

theorem mulChecked_ok (call : Oracle) (σ : State) (n k : Nat) (w : W) (lv rv : Operand)
    (x y : Nat) (hx : x < w.modulus) (hy : y < w.modulus) (hs : x * y < w.modulus)
    (hl : Below n lv) (hr : Below n rv) (ea : opnd σ lv = some x) (eb : opnd σ rv = some y) :
    ∃ σ', Reach call [.bin n .mulhiU w lv rv, .bin (n + 1) .ne w (.local n) (.imm w 0),
        .ite (.local (n + 1)) [.trap .overflow k] [], .bin (n + 1 + 1) .mul w lv rv] σ (.next σ') ∧
      opnd σ' (.local (n + 1 + 1)) = some (x * y) ∧ Same n σ σ' := by
  have hc : Interp.binNat .ne w (Interp.binNat .mulhiU w x y) 0 = 0 := by
    apply (toNat_decide_eq_zero _).2
    show ¬ (x * y / w.modulus % w.modulus ≠ 0)
    rw [Nat.div_eq_of_lt hs]; simp
  have hb2 : Below (n + 1) lv := hl.mono (Nat.le_succ n)
  have hr2 : Below (n + 1) rv := hr.mono (Nat.le_succ n)
  refine ⟨_, reach_bin ea eb (reach_bin (opnd_set_self _ _ _) rfl
    (reach_check_pass (by rw [opnd_set_self, hc])
      (reach_bin (by rw [opnd_set_below hb2, opnd_set_below hl]; exact ea)
        (by rw [opnd_set_below hr2, opnd_set_below hr]; exact eb) reach_nil))), ?_, ?_⟩
  · rw [opnd_set_self]; simp only [Interp.binNat, Nat.mod_eq_of_lt hs]
  · exact ((Same.set (Nat.le_refl n)).trans (Same.set (Nat.le_succ n))).trans
      (Same.set (by omega))

theorem mulChecked_trap (call : Oracle) (σ : State) (n k : Nat) (w : W) (lv rv : Operand)
    (x y : Nat) (hx : x < w.modulus) (hy : y < w.modulus) (hs : ¬ x * y < w.modulus)
    (ea : opnd σ lv = some x) (eb : opnd σ rv = some y) :
    ∃ σ', Reach call [.bin n .mulhiU w lv rv, .bin (n + 1) .ne w (.local n) (.imm w 0),
        .ite (.local (n + 1)) [.trap .overflow k] [], .bin (n + 1 + 1) .mul w lv rv] σ
        (.trap .overflow σ') := by
  have hc : Interp.binNat .ne w (Interp.binNat .mulhiU w x y) 0 ≠ 0 := by
    apply (toNat_decide_ne_zero _).2
    show x * y / w.modulus % w.modulus ≠ 0
    rw [Nat.mod_eq_of_lt (mul_div_lt _ _ _ hx hy)]
    intro h0
    have hpos : 0 < w.modulus := by omega
    have := (Nat.div_eq_zero_iff_lt hpos).1 h0
    omega
  exact ⟨_, reach_bin ea eb (reach_bin (opnd_set_self _ _ _) rfl
    (reach_check_fire (opnd_set_self _ _ _) hc))⟩

/-- The `U128` product check: `q = p / x` must give back `y`. -/
theorem mul_div_check (m x y : Nat) (hx : 0 < x) (hy : y < m) :
    (x * y % m) / x = y ↔ x * y < m := by
  constructor
  · intro h
    by_cases hc : x * y < m
    · exact hc
    · exfalso
      have hlt : x * y % m < x * y := by
        have := Nat.mod_lt (x * y) (show 0 < m by omega)
        omega
      have : x * y % m / x < y := by
        rw [Nat.div_lt_iff_lt_mul hx, Nat.mul_comm y x]; exact hlt
      omega
  · intro h
    rw [Nat.mod_eq_of_lt h, Nat.mul_div_cancel_left _ hx]

/-- A check on `(ca, cb)` (`d := ca cop cb`, trap `r` if nonzero), then `lv op rv`: the shape
of the division and shift schemes. When the check passes. -/
theorem check_op_ok (call : Oracle) (σ : State) (n k : Nat) (w : W) (cop op : BinOp) (r : TrapReason)
    (ca cb lv rv : Operand) (cx cy x y : Nat) (hl : Below n lv) (hr : Below n rv)
    (eca : opnd σ ca = some cx) (ecb : opnd σ cb = some cy)
    (ea : opnd σ lv = some x) (eb : opnd σ rv = some y) (hc : Interp.binNat cop w cx cy = 0) :
    ∃ σ', Reach call [.bin n cop w ca cb, .ite (.local n) [.trap r k] [], .bin (n + 1) op w lv rv] σ
        (.next σ') ∧ opnd σ' (.local (n + 1)) = some (Interp.binNat op w x y) ∧ Same n σ σ' := by
  refine ⟨_, reach_bin eca ecb (reach_check_pass (by rw [opnd_set_self, hc])
    (reach_bin (by rw [opnd_set_below hl]; exact ea) (by rw [opnd_set_below hr]; exact eb)
      reach_nil)), by rw [opnd_set_self], ?_⟩
  exact (Same.set (Nat.le_refl n)).trans (Same.set (Nat.le_succ n))

theorem check_op_ok' (call : Oracle) (σ : State) (n k : Nat) (w : W) (cop op : BinOp)
    (r : TrapReason) (ca cb lv rv : Operand) (cx cy x y z : Nat) (hl : Below n lv) (hr : Below n rv)
    (eca : opnd σ ca = some cx) (ecb : opnd σ cb = some cy)
    (ea : opnd σ lv = some x) (eb : opnd σ rv = some y) (hc : Interp.binNat cop w cx cy = 0)
    (hz : Interp.binNat op w x y = z) :
    ∃ σ', Reach call [.bin n cop w ca cb, .ite (.local n) [.trap r k] [], .bin (n + 1) op w lv rv] σ
        (.next σ') ∧ opnd σ' (.local (n + 1)) = some z ∧ Same n σ σ' := by
  rw [← hz]; exact check_op_ok call σ n k w cop op r ca cb lv rv cx cy x y hl hr eca ecb ea eb hc

/-- The same when the check fires. -/
theorem check_op_trap (call : Oracle) (σ : State) (n k : Nat) (w : W) (cop op : BinOp)
    (r : TrapReason) (ca cb lv rv : Operand) (cx cy : Nat)
    (eca : opnd σ ca = some cx) (ecb : opnd σ cb = some cy) (hc : Interp.binNat cop w cx cy ≠ 0) :
    ∃ σ', Reach call [.bin n cop w ca cb, .ite (.local n) [.trap r k] [], .bin (n + 1) op w lv rv] σ
        (.trap r σ') :=
  ⟨_, reach_bin eca ecb (reach_check_fire (opnd_set_self _ _ _) hc)⟩

/-- The `U128` product: `p = x * y`, and if `x ≠ 0` the check `p / x = y`. -/
theorem mul128_ok (call : Oracle) (σ : State) (n k : Nat) (w : W) (lv rv : Operand) (x y : Nat)
    (hy : y < w.modulus) (hs : x * y < w.modulus) (hl : Below n lv) (hr : Below n rv)
    (ea : opnd σ lv = some x) (eb : opnd σ rv = some y) :
    ∃ σ', Reach call [.bin n .mul w lv rv, .bin (n + 1) .ne w lv (.imm w 0),
        .ite (.local (n + 1)) [.bin (n + 1 + 1) .udiv w (.local n) lv,
          .bin (n + 1 + 1 + 1) .ne w (.local (n + 1 + 1)) rv, .ite (.local (n + 1 + 1 + 1)) [.trap .overflow k] []] []]
        σ (.next σ') ∧ opnd σ' (.local n) = some (x * y) ∧ Same n σ σ' := by
  have hp : Interp.binNat .mul w x y = x * y := Nat.mod_eq_of_lt hs
  have hl1 : Below (n + 1) lv := hl.mono (Nat.le_succ n)
  have hr1 : Below (n + 1) rv := hr.mono (Nat.le_succ n)
  have e1 : opnd ((σ.set n (Interp.binNat .mul w x y)).set (n + 1)
      (Interp.binNat .ne w x 0)) (.local n) = some (x * y) := by
    rw [opnd_set_below (show Below (n + 1) (.local n) from Nat.lt_succ_self n), opnd_set_self, hp]
  have s1 : Same n σ ((σ.set n (Interp.binNat .mul w x y)).set (n + 1) (Interp.binNat .ne w x 0)) :=
    (Same.set (Nat.le_refl n)).trans (Same.set (Nat.le_succ n))
  by_cases hx0 : x = 0
  · subst hx0
    have hz : Interp.binNat .ne w 0 0 = 0 := (toNat_decide_eq_zero _).2 (by simp)
    refine ⟨_, reach_bin ea eb (reach_bin (by rw [opnd_set_below hl]; exact ea) rfl
      (reach_ite (by rw [opnd_set_self]) (by simp only [hz]; exact reach_nil))), ?_, s1⟩
    rw [hz] at e1; exact e1
  · have hnz : Interp.binNat .ne w x 0 ≠ 0 := (toNat_decide_ne_zero _).2 hx0
    have hq : Interp.binNat .udiv w (x * y) x = y := by
      simp only [Interp.binNat, hx0, ↓reduceIte]; exact Nat.mul_div_cancel_left _ (by omega)
    have hc : Interp.binNat .ne w y y = 0 := (toNat_decide_eq_zero _).2 (by simp)
    have eb3 : opnd (((σ.set n (Interp.binNat .mul w x y)).set (n + 1)
        (Interp.binNat .ne w x 0)).set (n + 1 + 1) (Interp.binNat .udiv w (x * y) x)) rv = some y := by
      rw [opnd_set_below (hr.mono (by omega)), opnd_set_below hr1, opnd_set_below hr]; exact eb
    exact ⟨_, reach_bin ea eb (reach_bin (by rw [opnd_set_below hl]; exact ea) rfl
      (reach_ite (by rw [opnd_set_self]) (by
        rw [if_pos hnz, List.append_nil]
        exact reach_bin e1 (by rw [opnd_set_below hl1, opnd_set_below hl]; exact ea)
          (reach_bin (by rw [opnd_set_self, hq]) eb3
            (reach_check_pass (by rw [opnd_set_self, hc]) reach_nil))))),
      by rw [opnd_set_below (show Below (n + 1 + 1 + 1) (.local n) from by simp [Below]; omega),
        opnd_set_below (show Below (n + 1 + 1) (.local n) from by simp [Below]; omega), e1],
      (s1.trans (Same.set (by omega))).trans (Same.set (by omega))⟩

theorem mul128_trap (call : Oracle) (σ : State) (n k : Nat) (w : W) (lv rv : Operand) (x y : Nat)
    (hy : y < w.modulus) (hs : ¬ x * y < w.modulus) (hl : Below n lv) (hr : Below n rv)
    (ea : opnd σ lv = some x) (eb : opnd σ rv = some y) :
    ∃ σ', Reach call [.bin n .mul w lv rv, .bin (n + 1) .ne w lv (.imm w 0),
        .ite (.local (n + 1)) [.bin (n + 1 + 1) .udiv w (.local n) lv,
          .bin (n + 1 + 1 + 1) .ne w (.local (n + 1 + 1)) rv, .ite (.local (n + 1 + 1 + 1)) [.trap .overflow k] []] []]
        σ (.trap .overflow σ') := by
  have hx0 : x ≠ 0 := by intro h; subst h; simp at hs; omega
  have hl1 : Below (n + 1) lv := hl.mono (Nat.le_succ n)
  have hr1 : Below (n + 1) rv := hr.mono (Nat.le_succ n)
  have hnz : Interp.binNat .ne w x 0 ≠ 0 := (toNat_decide_ne_zero _).2 hx0
  have hq : Interp.binNat .udiv w (Interp.binNat .mul w x y) x ≠ y := by
    simp only [Interp.binNat, hx0, ↓reduceIte]
    intro h; exact hs ((mul_div_check _ _ _ (by omega) hy).1 h)
  have hc : Interp.binNat .ne w (Interp.binNat .udiv w (Interp.binNat .mul w x y) x) y ≠ 0 :=
    (toNat_decide_ne_zero _).2 hq
  have eb3 : opnd ((((σ.set n (Interp.binNat .mul w x y)).set (n + 1)
      (Interp.binNat .ne w x 0)).set (n + 1 + 1)
      (Interp.binNat .udiv w (Interp.binNat .mul w x y) x))) rv = some y := by
    rw [opnd_set_below (hr.mono (by omega)), opnd_set_below hr1, opnd_set_below hr]; exact eb
  exact ⟨_, reach_bin ea eb (reach_bin (by rw [opnd_set_below hl]; exact ea) rfl
    (reach_ite (by rw [opnd_set_self]) (by
      rw [if_pos hnz, List.append_nil]
      exact reach_bin (by rw [opnd_set_below (show Below (n + 1) (.local n) from
          Nat.lt_succ_self n), opnd_set_self]) (by rw [opnd_set_below hl1, opnd_set_below hl]; exact ea)
        (reach_bin (opnd_set_self _ _ _) eb3 (reach_check_fire (opnd_set_self _ _ _) hc)))))⟩

theorem runs_of_some {α : Type} {k : M (Option α)} {ctx : Ctx} {s : St} {P : α → St → Prop}
    (r : α × St) (hr : (k.run ctx).run s = .ok (some r.1, r.2)) (hp : P r.1 r.2) :
    ∃ a s', (k.run ctx).run s = .ok (some a, s') ∧ P a s' := ⟨r.1, r.2, hr, hp⟩

/-- `binScheme` is sound for every operator `CoreSem` describes. -/
theorem binScheme_sound (op : Core.BinOp) (hop : uOp op = true) (t : Ty) (w : W)
    (ht : scalarW? t = some w) (lv rv : Operand) (ctx : Ctx) (s : St) (hg : s.ghost = false) :
    ∃ res s', ((binScheme op w lv rv).run ctx).run s = .ok (res, s') ∧ ∃ cs, Grew s s' cs ∧
      Below s'.locals.size res ∧ SchemeOk op t lv rv res s.locals.size cs := by
  by_cases h1 : ∃ op', flowOp op = some op'
  · obtain ⟨op', h1⟩ := h1
    rw [binScheme_one op op' h1]
    refine runs_of _ (bin_run _ _ _ _ _ _ _) ?_
    refine ⟨[.bin s.locals.size op' w lv rv], ⟨by simp, by simp, rfl, rfl, rfl, rfl⟩,
      by simp [Below], ?_⟩
    intro call σ a b ha hb hl hr ea eb
    exact ⟨fun v he => ⟨_, reach_bin ea eb reach_nil,
        by rw [opnd_set_self, one_val op op' h1 t w ht a b v ha hb he], Same.set (Nat.le_refl _)⟩,
      fun he => absurd he (one_noTrap op op' h1 a b)⟩
  · cases op <;> simp [uOp] at hop <;> simp [flowOp] at h1
    case addChecked =>
      refine runs_of _ (by simp only [binScheme, run_bind, bin_run, run_pure, trapIf_run, hg]; rfl) ?_
      simp only [Array.size_push]
      refine ⟨_, ⟨by simp only [Array.toList_push, List.append_assoc, List.cons_append,
        List.nil_append, Array.size_push]; rfl, by simp only [Array.size_push]; omega, rfl, rfl,
        by simp [hg], rfl⟩, by simp only [Below, Array.size_push]; omega, ?_⟩
      intro call σ a b ha hb hl hr ea eb
      rcases uint_args ht ha hb with ⟨cw, x, y, rfl, rfl, rfl, rfl, hx, hy⟩ | ⟨x, y, rfl, rfl, rfl, rfl⟩
      · rw [wOf_modulus] at hx hy
        simp only [Kernel.CoreSem.evalBin, width_bne_self, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro v he
          split at he
          · cases he
            obtain ⟨σ', h1, h2, h3⟩ := addChecked_ok call σ s.locals.size s.sites.size (wOf cw) lv rv x y
              (by rw [wOf_modulus]; exact hx) (by rw [wOf_modulus]; exact hy)
              (by rw [wOf_modulus]; assumption) hl ea eb
            exact ⟨σ', h1, h2, h3⟩
          · cases he
        · intro he
          split at he
          · cases he
          · exact addChecked_trap call σ s.locals.size s.sites.size (wOf cw) lv rv x y
              (by rw [wOf_modulus]; exact hx) (by rw [wOf_modulus]; exact hy)
              (by rw [wOf_modulus]; assumption) hl ea eb
      · simp [Kernel.CoreSem.evalBin]
    case subChecked =>
      refine runs_of _ (by simp only [binScheme, run_bind, bin_run, run_pure, trapIf_run, hg]; rfl) ?_
      simp only [Array.size_push]
      refine ⟨_, ⟨by simp only [Array.toList_push, List.append_assoc, List.cons_append,
        List.nil_append, Array.size_push]; rfl, by simp only [Array.size_push]; omega, rfl, rfl,
        by simp [hg], rfl⟩, by simp only [Below, Array.size_push]; omega, ?_⟩
      intro call σ a b ha hb hl hr ea eb
      rcases uint_args ht ha hb with ⟨cw, x, y, rfl, rfl, rfl, rfl, hx, hy⟩ | ⟨x, y, rfl, rfl, rfl, rfl⟩
      · simp only [Kernel.CoreSem.evalBin, width_bne_self, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro v he
          split at he
          · cases he
            exact subChecked_ok call σ s.locals.size s.sites.size (wOf cw) lv rv x y hx hy
              (by assumption) hl hr ea eb
          · cases he
        · intro he
          split at he
          · cases he
          · exact subChecked_trap call σ s.locals.size s.sites.size (wOf cw) lv rv x y
              (by assumption) ea eb
      · simp [Kernel.CoreSem.evalBin]
    case mulChecked =>
      by_cases hw : w = .w128
      · subst hw
        refine runs_of _ (by
          simp only [binScheme, run_bind, bin_run, run_pure, trapIf_run, hg, collect_run, emit_run,
            show (W.w128 == W.w128) = true from rfl, ↓reduceIte]; rfl) ?_
        simp only [Array.size_push]
        refine ⟨_, ⟨by simp only [Array.toList_push, List.append_assoc, List.cons_append,
          List.nil_append, Array.size_push, Array.toList_empty]; rfl,
          by simp only [Array.size_push]; omega, rfl, rfl, by simp [hg], rfl⟩,
          by simp only [Below, Array.size_push]; omega, ?_⟩
        intro call σ a b ha hb hl hr ea eb
        rcases uint_args ht ha hb with ⟨cw, x, y, rfl, hw, rfl, rfl, hx, hy⟩ | ⟨x, y, rfl, hw, rfl, rfl⟩
        · have hc : cw = .w128 := by cases cw <;> first | rfl | cases hw
          subst hc
          simp only [Kernel.CoreSem.evalBin, width_bne_self, Bool.false_eq_true, ↓reduceIte]
          rw [← wOf_modulus] at *
          constructor
          · intro v he
            split at he
            · cases he
              exact mul128_ok call σ s.locals.size s.sites.size _ lv rv x y hy (by assumption)
                hl hr ea eb
            · cases he
          · intro he
            split at he
            · cases he
            · exact mul128_trap call σ s.locals.size s.sites.size _ lv rv x y hy (by assumption)
                hl hr ea eb
        · cases hw
      · refine runs_of _ (by
          simp only [binScheme, run_bind, bin_run, run_pure, trapIf_run, hg, w_beq, hw,
            decide_false, Bool.false_eq_true, ↓reduceIte]; rfl) ?_
        simp only [Array.size_push]
        refine ⟨_, ⟨by simp only [Array.toList_push, List.append_assoc, List.cons_append,
          List.nil_append, Array.size_push]; rfl, by simp only [Array.size_push]; omega, rfl, rfl,
          by simp [hg], rfl⟩, by simp only [Below, Array.size_push]; omega, ?_⟩
        intro call σ a b ha hb hl hr ea eb
        rcases uint_args ht ha hb with ⟨cw, x, y, rfl, rfl, rfl, rfl, hx, hy⟩ | ⟨x, y, rfl, rfl, rfl, rfl⟩
        · simp only [Kernel.CoreSem.evalBin, width_bne_self, Bool.false_eq_true, ↓reduceIte]
          rw [← wOf_modulus] at *
          constructor
          · intro v he
            split at he
            · cases he
              exact mulChecked_ok call σ s.locals.size s.sites.size _ lv rv x y hx hy
                (by assumption) hl hr ea eb
            · cases he
          · intro he
            split at he
            · cases he
            · exact mulChecked_trap call σ s.locals.size s.sites.size _ lv rv x y hx hy
                (by assumption) ea eb
        · simp [Kernel.CoreSem.evalBin]
    all_goals
      have e1 : (Core.BinOp.udivChecked == .udivChecked) = true := rfl
      have e2 : (Core.BinOp.uremChecked == .udivChecked) = false := rfl
      have e3 : (Core.BinOp.shlChecked == .shlChecked) = true := rfl
      have e4 : (Core.BinOp.lshrChecked == .shlChecked) = false := rfl
      refine runs_of _ (by simp only [binScheme, run_bind, bin_run, run_pure, trapIf_run, hg]; rfl) ?_
      simp only [Array.size_push, e1, e2, e3, e4, ↓reduceIte, Bool.false_eq_true]
      refine ⟨_, ⟨by simp only [Array.toList_push, List.append_assoc, List.cons_append,
        List.nil_append]; rfl, by simp only [Array.size_push]; omega, rfl, rfl,
        by simp [hg], rfl⟩, by simp only [Below]; omega, ?_⟩
      intro call σ a b ha hb hl hr ea eb
      rcases uint_args ht ha hb with ⟨cw, x, y, rfl, rfl, rfl, rfl, hx, hy⟩ | ⟨x, y, rfl, rfl, rfl, rfl⟩
      case inr => simp [Kernel.CoreSem.evalBin]
      have hk := wOf_bits cw
      have hm := wOf_modulus cw
      simp only [Kernel.CoreSem.evalBin, width_bne_self, Bool.false_eq_true, ↓reduceIte]
      simp only [fv] at ea eb ⊢
      constructor
      · intro v he
        split at he <;> cases he
        rename_i hcnd
        refine check_op_ok' call σ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl hr eb rfl ea eb ?_ ?_
        · apply (toNat_decide_eq_zero _).2; (try simp only [hk]); omega
        · simp only [fv, Interp.binNat, hm, hk]
          split <;> first | omega | rfl
      · intro he
        split at he <;> cases he
        rename_i hcnd
        refine check_op_trap call σ _ _ _ _ _ _ _ _ _ _ _ _ eb rfl ?_
        apply (toNat_decide_ne_zero _).2; (try simp only [hk]); omega

/-! ## Unary operators -/

/-- `~x` / `!b`, as `CoreSem.eval` computes it. -/
def evalUnary : Core.UnOp → Value → Option Value
  | .bnot, .uint w x => some (.uint w (2 ^ w.bits - 1 - x))
  | .not, .bool b => some (.bool !b)
  | _, _ => none

theorem wOfTy_run (t : Ty) (w : W) (ht : scalarW? t = some w) (ctx : Ctx) (s : St) :
    ((wOfTy t).run ctx).run s = .ok (w, s) := by
  simp only [wOfTy, ht]; rfl

/-- `unaryScheme` computes the operator on the operand's value (a `U*` for `bnot`, a `Bool`
for `not`, of the expression's type `t`). -/
theorem unaryScheme_sound (t : Ty) (w : W) (ht : scalarW? t = some w) (op : Core.UnOp)
    (v : Operand) (ctx : Ctx) (s : St) :
    ∃ res s', ((unaryScheme t op v).run ctx).run s = .ok (some res, s') ∧ ∃ cs, Grew s s' cs ∧
      Below s'.locals.size res ∧
      ∀ (call : Oracle) (σ : State) (a r : Value), VRel t a → opnd σ v = some (fv a) →
        evalUnary op a = some r →
        ∃ σ', Reach call cs σ (.next σ') ∧ opnd σ' res = some (fv r) ∧ Same s.locals.size σ σ' := by
  have main : ∀ w' : W, (((unaryScheme t op v).run ctx).run s =
      .ok (some (.local s.locals.size), { s with
        locals := s.locals.push (Local.mk s.locals.size "t" (.bv w') false)
        code := s.code.push (.not s.locals.size w' v) })) →
      (op = .bnot → w' = w) → (op = .not → w' = .w1) →
      ∃ res s', ((unaryScheme t op v).run ctx).run s = .ok (some res, s') ∧ ∃ cs, Grew s s' cs ∧
      Below s'.locals.size res ∧
      ∀ (call : Oracle) (σ : State) (a r : Value), VRel t a → opnd σ v = some (fv a) →
        evalUnary op a = some r →
        ∃ σ', Reach call cs σ (.next σ') ∧ opnd σ' res = some (fv r) ∧
          Same s.locals.size σ σ' := by
    intro w' hrun hb hn
    refine ⟨.local s.locals.size, _, hrun, [.not s.locals.size w' v],
      ⟨by simp, by simp, rfl, rfl, rfl, rfl⟩, by simp [Below], ?_⟩
    intro call σ a r ha ev he
    refine ⟨_, reach_not ev reach_nil, ?_, Same.set (Nat.le_refl _)⟩
    rw [opnd_set_self]
    cases op <;> cases a <;> simp only [evalUnary] at he <;> try cases he
    · -- `~x` on `U*`
      cases t <;> simp only [VRel] at ha
      obtain ⟨rfl, hx⟩ := ha
      simp only [scalarW?, Option.some.injEq] at ht
      rw [hb rfl, ← ht]
      simp only [fv, Interp.notNat, W.mask, wOf_modulus, Nat.mod_eq_of_lt hx]
    · -- `!b`
      rename_i b
      rw [hn rfl]
      cases b <;> rfl
  cases op
  · refine main w ?_ (fun _ => rfl) (fun h => by cases h)
    simp only [unaryScheme, run_bind, wOfTy_run t w ht, fresh_run, emit_run, run_pure]
  · refine main .w1 ?_ (fun h => by cases h) (fun _ => rfl)
    simp only [unaryScheme, run_bind, fresh_run, emit_run, run_pure]

/-! ## Conversions -/

theorem wOf_inj {a b : Width} (h : wOf a = wOf b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem wOf_ne_w1 (a : Width) : wOf a ≠ .w1 := by cases a <;> nofun

theorem mask_lt_iff (a b : W) : a.mask < b.mask ↔ a.bits < b.bits := by
  simp only [W.mask, W.modulus]
  constructor
  · intro h
    have h1 : 2 ^ a.bits < 2 ^ b.bits := by have := Nat.two_pow_pos a.bits; omega
    exact (Nat.pow_lt_pow_iff_right (by decide)).1 h1
  · intro h
    have := Nat.pow_lt_pow_right (show 1 < 2 by decide) h
    have := Nat.two_pow_pos a.bits
    omega

theorem modulus_le_of_bits {a b : W} (h : a.bits ≤ b.bits) : a.modulus ≤ b.modulus :=
  Nat.pow_le_pow_right (by decide) h

/-- What a cast does to a scheme's operand when `CoreSem.evalCast` describes it. -/
def CastOk (t aty : Ty) (k : Core.CastKind) (v res : Operand) (n : Nat) (cs : List Inst) : Prop :=
  ∀ (call : Oracle) (σ : State) (a : Value), VRel aty a → Below n v → opnd σ v = some (fv a) →
    (∀ r, Kernel.CoreSem.evalCast t k a = .ok r →
      ∃ σ', Reach call cs σ (.next σ') ∧ opnd σ' res = some (fv r) ∧ Same n σ σ') ∧
    (Kernel.CoreSem.evalCast t k a = .trap → ∃ σ', Reach call cs σ (.trap .overflow σ'))

/-- `castScheme` is sound for every conversion from a `Bool` or `U*` to a `U*`. -/
theorem castScheme_sound (cw : Width) (aty : Ty) (haty : aty = .bool ∨ ∃ cw', aty = .uint cw')
    (k : Core.CastKind) (fw : W) (hf : scalarW? aty = some fw) (v : Operand) (ctx : Ctx) (s : St)
    (hg : s.ghost = false) :
    ∃ res s', ((castScheme (.uint cw) aty k fw (wOf cw) v).run ctx).run s = .ok (some res, s') ∧
      ∃ cs, Grew s s' cs ∧ (Below s.locals.size v → Below s'.locals.size res) ∧
        CastOk (.uint cw) aty k v res s.locals.size cs := by
  have hk1 : (Core.CastKind.checked == .checked) = true := rfl
  have hk2 : (Core.CastKind.zext == .checked) = false := rfl
  have hk3 : (Core.CastKind.trunc == .checked) = false := rfl
  have hk4 : (Core.CastKind.boolToUInt == .checked) = false := rfl
  have hk5 : (Core.CastKind.sext == .checked) = false := rfl
  have hmc := wOf_modulus cw
  have hmask : (wOf cw).mask = 2 ^ cw.bits - 1 := by simp only [W.mask, hmc]
  rcases haty with rfl | ⟨cw', rfl⟩
  · -- from `Bool`: only `boolToUInt` is described
    simp only [scalarW?, Option.some.injEq] at hf; subst hf
    have hne : (W.w1 == wOf cw) = false := by
      rw [w_beq]; simp only [decide_eq_false_iff_not]; exact fun h => wOf_ne_w1 cw h.symm
    have hmk : ¬ (wOf cw).mask < W.w1.mask := by
      rw [mask_lt_iff]; cases cw <;> decide
    have hbk : ¬ (wOf cw).bits < W.w1.bits := by cases cw <;> decide
    cases k
    all_goals
      refine runs_of_some (_, _) (by
        simp only [castScheme, Ty.isSInt, Bool.false_eq_true, ↓reduceIte, hk1, hk2, hk3, hk4, hk5,
          hne, hmk, hbk, run_bind, run_pure, List.forIn_nil, fresh_run, emit_run]; rfl) ?_
      try simp only [Array.size_push]
      refine ⟨_, ⟨by simp only [Array.toList_push]; rfl, by simp, rfl, rfl, rfl, rfl⟩,
        fun _ => by simp [Below], ?_⟩
      intro call σ a ha hv ea
      cases a <;> simp only [VRel] at ha
      constructor
      · intro r h
        simp only [Kernel.CoreSem.evalCast] at h
        cases h <;> rename_i b <;>
          exact ⟨_, reach_zext ea reach_nil, by rw [opnd_set_self]; cases b <;> rfl,
            Same.set (Nat.le_refl _)⟩
      · intro h
        simp only [Kernel.CoreSem.evalCast] at h
        cases h
  · -- from `U*`
    simp only [scalarW?, Option.some.injEq] at hf; subst hf
    have hmc' := wOf_modulus cw'
    by_cases hm : (wOf cw).mask < (wOf cw').mask
    · have hne : (wOf cw' == wOf cw) = false := by
        rw [w_beq]; simp only [decide_eq_false_iff_not]; intro h; rw [h] at hm
        exact Nat.lt_irrefl _ hm
      have hb : (wOf cw).bits < (wOf cw').bits := (mask_lt_iff _ _).1 hm
      cases k
      all_goals
        refine runs_of_some (_, _) (by
          simp only [castScheme, Ty.isSInt, Bool.false_eq_true, ↓reduceIte, hk1, hk2, hk3, hk4, hk5,
            hne, hm, hb, run_bind, run_pure, bin_run, trapIf_run, hg, List.forIn_cons,
            List.forIn_nil, fresh_run, emit_run]; rfl) ?_
        try simp only [Array.size_push]
        refine ⟨_, ⟨by simp only [Array.toList_push, List.append_assoc, List.cons_append,
          List.nil_append]; rfl, by simp only [Array.size_push]; omega, rfl, rfl, by simp [hg], rfl⟩,
          fun _ => by simp only [Below]; omega, ?_⟩
        intro call σ a ha hv ea
        cases a <;> simp only [VRel] at ha
        obtain ⟨rfl, hx⟩ := ha
        simp only [fv] at ea ⊢
        constructor
        · intro r h
          simp only [Kernel.CoreSem.evalCast] at h
          (repeat' split at h) <;> cases h
          all_goals first
            | exact ⟨_, reach_zext ea reach_nil, by rw [opnd_set_self], Same.set (Nat.le_refl _)⟩
            | exact ⟨_, reach_trunc ea reach_nil,
                by rw [opnd_set_self]; simp only [FlowSem.truncNat, hmc, fv],
                Same.set (Nat.le_refl _)⟩
            | refine ⟨_, reach_bin ea rfl (reach_check_pass ?_
                (reach_trunc (by rw [opnd_set_below hv]; exact ea) reach_nil)), ?_, ?_⟩
              · rw [opnd_set_self]; congr 1; apply (toNat_decide_eq_zero _).2
                rw [hmask]; omega
              · rw [opnd_set_self]; simp only [FlowSem.truncNat, hmc, fv]
                congr 1; exact Nat.mod_eq_of_lt (by assumption)
              · exact (Same.set (Nat.le_refl _)).trans (Same.set (Nat.le_succ _))
        · intro h
          simp only [Kernel.CoreSem.evalCast] at h
          (repeat' split at h) <;> cases h
          all_goals
            refine ⟨_, reach_bin ea rfl (reach_check_fire (opnd_set_self _ _ _) ?_)⟩
            apply (toNat_decide_ne_zero _).2
            rw [hmask]
            rename_i hlt
            exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) (Nat.not_lt.1 hlt)
    · -- the target is at least as wide: no test
      have hb : ¬ (wOf cw).bits < (wOf cw').bits := fun h => hm ((mask_lt_iff _ _).2 h)
      have hle : (wOf cw').modulus ≤ (wOf cw).modulus := modulus_le_of_bits (by omega)
      by_cases hfw : wOf cw' = wOf cw
      · have hbe : (wOf cw' == wOf cw) = true := by rw [w_beq, hfw]; simp
        cases k
        all_goals
          refine runs_of_some (_, _) (by
            simp only [castScheme, Ty.isSInt, Bool.false_eq_true, ↓reduceIte, hk1, hk2, hk3, hk4,
              hk5, hbe, hm, hb, run_bind, run_pure, List.forIn_nil]; rfl) ?_
          refine ⟨[], ⟨by simp, by simp, rfl, rfl, rfl, rfl⟩, fun h => h, ?_⟩
          intro call σ a ha hv ea
          cases a <;> simp only [VRel] at ha
          obtain ⟨rfl, hx⟩ := ha
          simp only [fv] at ea ⊢
          have hx' := hx
          rw [← hmc', hfw, hmc] at hx'
          constructor
          · intro r h
            simp only [Kernel.CoreSem.evalCast] at h
            (repeat' split at h) <;> cases h
            all_goals refine ⟨σ, reach_nil, ?_, Same.refl _ _⟩
            all_goals simp only [fv, ea]
            all_goals (try rw [Nat.mod_eq_of_lt hx'])
          · intro h
            simp only [Kernel.CoreSem.evalCast] at h
            (repeat' split at h) <;> cases h
            all_goals omega
      · have hbe : (wOf cw' == wOf cw) = false := by
          rw [w_beq]; simp only [decide_eq_false_iff_not]; exact hfw
        cases k
        all_goals
          refine runs_of_some (_, _) (by
            simp only [castScheme, Ty.isSInt, Bool.false_eq_true, ↓reduceIte, hk1, hk2, hk3, hk4,
              hk5, hbe, hm, hb, run_bind, run_pure, List.forIn_nil, fresh_run, emit_run]; rfl) ?_
          refine ⟨_, ⟨by simp only [Array.toList_push]; rfl, by simp, rfl, rfl, rfl, rfl⟩,
            fun _ => by simp [Below], ?_⟩
          intro call σ a ha hv ea
          cases a <;> simp only [VRel] at ha
          obtain ⟨rfl, hx⟩ := ha
          simp only [fv] at ea ⊢
          have hle' := hle
          rw [hmc', hmc] at hle'
          have hx' := Nat.lt_of_lt_of_le hx hle'
          constructor
          · intro r h
            simp only [Kernel.CoreSem.evalCast] at h
            (repeat' split at h) <;> cases h
            all_goals first
              | exact ⟨_, reach_zext ea reach_nil, by rw [opnd_set_self], Same.set (Nat.le_refl _)⟩
              | exact ⟨_, reach_trunc ea reach_nil,
                  by rw [opnd_set_self]; simp only [FlowSem.truncNat, hmc, fv],
                  Same.set (Nat.le_refl _)⟩
          · intro h
            simp only [Kernel.CoreSem.evalCast] at h
            (repeat' split at h) <;> cases h
            all_goals omega

/-! ## The reference lowering of the scalar fragment

`Ref.lowerE` / `Ref.lowerSs` / `Ref.lowerFn` lower the scalar, branch, loop and call fragment
of Core the way `Lower.scalar` / `Lower.stmtLower` / `Lower.lowerFunc` do, calling the very
schemes above, but as total functions (by fuel) that reject everything outside the fragment
(and every program whose types do not line up). -/

namespace Ref

/-- The type of every variable in scope, innermost first. -/
abbrev TEnv := List (String × Ty)

/-- `Bool` or `U*`. -/
def sty : Ty → Bool
  | .bool | .uint _ => true
  | _ => false

/-- The same scalar (or `Unit`) type. -/
def sameTy : Ty → Ty → Bool
  | .bool, .bool => true
  | .uint a, .uint b => decide (a = b)
  | .unit, .unit => true
  | _, _ => false

/-- A value type of the fragment: `Bool`, `U*` or `Unit`. -/
def vty (t : Ty) : Bool := sty t || t.isUnit

/-- The type of `l op r` for operands of type `t` (when `op` is one `evalBin` describes). -/
def resTy (op : Core.BinOp) (t : Ty) : Ty := if op.isComparison then .bool else t

/-- Functions of the fragment: by-value scalar parameters with distinct names, a scalar or
`Unit` result, a body; not extern, not `suspend`, no `requires`, not recursive. -/
def okFn (f : Core.Func) : Bool :=
  !f.isExtern && !f.isSuspend && f.requires.isEmpty && f.recGroup.isEmpty &&
    f.params.all (fun q => q.mode == .own && sty q.ty) && vty f.ret &&
    decide (f.params.map (·.name)).Nodup

mutual

/-- An expression (`Lower.scalar`). -/
def lowerE (p : Core.Program) : Nat → TEnv → Core.Expr → M (Option Operand)
  | 0, _, _ => fail "reference lowering: out of fuel"
  | F + 1, Γ, e =>
    match e with
    | .lit t n => do
      unless t.isUInt do fail "lit"
      pure (some (.imm (← wOfTy t) n))
    | .boolLit t b => do
      unless sameTy t .bool do fail "boolLit"
      pure (some (.imm .w1 (if b then 1 else 0)))
    | .unit t => do
      unless t.isUnit do fail "unit"
      pure none
    | .var t x _ => do
      match Γ.lookup x with
      | some u =>
        unless sameTy u t && vty t do fail "var"
        match (← get).vars[x]? with
        | some (.val o) => pure o
        | some (.slot id _) => pure (some (.local id))
        | _ => fail "var binding"
      | none => fail "unbound"
    | .unary t op a => do
      unless sameTy a.ty t && (match op with | .bnot => t.isUInt | .not => sameTy t .bool) do
        fail "unary"
      let v ← need (← lowerE p F Γ a)
      unaryScheme t op v
    | .binary t _ op l r =>
      if op = .and ∨ op = .or then do
        unless sameTy t .bool && sameTy l.ty .bool && sameTy r.ty .bool do fail "and/or"
        let lv ← need (← lowerE p F Γ l)
        some <$> shortCircuit op lv (do need (← lowerE p F Γ r))
      else do
        unless uOp op && sty l.ty && sameTy r.ty l.ty && sameTy t (resTy op l.ty) do fail "binary"
        let lv ← need (← lowerE p F Γ l)
        let lv ← if pureE r then pure lv else stabilize lv
        let rv ← need (← lowerE p F Γ r)
        let w ← wOfTy l.ty
        let res ← binScheme op w lv rv
        pure (some res)
    | .cast t k a => do
      unless t.isUInt && sty a.ty do fail "cast"
      let v ← need (← lowerE p F Γ a)
      let tw ← wOfTy t
      let fw ← wOfTy a.ty
      castScheme t a.ty k fw tw v
    | .ite t c th el =>
      match c with
      | .boolLit ct b => do
        unless sameTy ct .bool && sameTy th.ty t && sameTy el.ty t && vty t do fail "ite"
        lowerE p F Γ (if b then th else el)
      | _ => do
        unless sameTy c.ty .bool && sameTy th.ty t && sameTy el.ty t && vty t do fail "ite"
        let cv ← need (← lowerE p F Γ c)
        iteScheme t cv (lowerE p F Γ th) (lowerE p F Γ el)
    | .block t ss r => do
      unless sameTy r.ty t && vty t do fail "block"
      let Γ' ← lowerSs p F Γ ss
      lowerE p F Γ' r
    | .call t _ g args => do
      let some f := p.findFunc? g | fail "unknown function"
      unless okFn f && sameTy f.ret t && f.params.length == args.length do fail "call"
      let ops ← lowerArgs p F Γ (f.params.zip args)
      if t.isUnit then
        emit (.call .direct [] g ops)
        pure none
      else
        let d ← fresh (← vtyOf t) "call"
        emit (.call .direct [d] g ops)
        pure (some (.local d))
    | _ => fail "outside the fragment"

/-- By-value scalar arguments (`Lower.callArgs`). -/
def lowerArgs (p : Core.Program) : Nat → TEnv → List (Core.Param × Core.CallArg) → M (List Operand)
  | 0, _, _ => fail "reference lowering: out of fuel"
  | _ + 1, _, [] => pure []
  | F + 1, Γ, (q, a) :: rest =>
    match a with
    | .val e => do
      unless sameTy e.ty q.ty && sty e.ty do fail "argument"
      let v ← need (← lowerE p F Γ e)
      let v ← if rest.all (fun (_, a) => argPure a) then pure v else stabilize v
      let ops ← lowerArgs p F Γ rest
      pure (v :: ops)
    | _ => fail "argument"

/-- Statements (`Lower.stmtLower`); the variables in scope after them. -/
def lowerSs (p : Core.Program) : Nat → TEnv → List Core.Stmt → M TEnv
  | 0, _, _ => fail "reference lowering: out of fuel"
  | _ + 1, Γ, [] => pure Γ
  | F + 1, Γ, s :: ss => do
    let Γ' ← lowerS p F Γ s
    lowerSs p F Γ' ss

def lowerS (p : Core.Program) : Nat → TEnv → Core.Stmt → M TEnv
  | 0, _, _ => fail "reference lowering: out of fuel"
  | F + 1, Γ, st =>
    match st with
    | .let _ x ty mutable init => do
      unless (Γ.lookup x).isNone && sty ty && sameTy init.ty ty do fail "let"
      let v ← need (← lowerE p F Γ init)
      letScheme x ty mutable v
      pure ((x, ty) :: Γ)
    | .assign _ (.var _ x _) v => do
      match Γ.lookup x with
      | some u =>
        unless sty u && sameTy v.ty u do fail "assign"
        match (← get).vars[x]? with
        | some (.slot id _) => do
          emit (.mov id (← need (← lowerE p F Γ v)))
          pure Γ
        | _ => fail "assign to a value"
      | none => fail "unbound"
    | .expr _ e => do
      unless vty e.ty do fail "expr"
      let _ ← lowerE p F Γ e
      pure Γ
    | .forRange _ x w lo hi body => do
      unless (Γ.lookup x).isNone && sameTy lo.ty (.uint w) && sameTy hi.ty (.uint w) &&
          !Core.ParOutline.isParBody body do fail "for"
      let lv ← need (← lowerE p F Γ lo)
      let lv ← if pureE hi then pure lv else stabilize lv
      let hv ← need (← lowerE p F Γ hi)
      let hv ← stabilize hv
      forScheme (wOf w) x lv hv fun _ => do let _ ← lowerSs p F ((x, .uint w) :: Γ) body
      pure Γ
    | .ret _ v => do
      unless vty v.ty do fail "ret"
      let o ← lowerE p F Γ v
      emit (.ret o.toList)
      pure Γ
    | _ => fail "outside the fragment"

end

/-- The parameters, then `return body` (`Lower.lowerFunc` of `Part.body`). -/
def lowerFnM (p : Core.Program) (F : Nat) (f : Core.Func) : M (List LocalId) := do
  unless okFn f do fail "function outside the fragment"
  let ps ← f.params.mapM fun q => do
    let id ← fresh (← vtyOf q.ty) q.name
    bindVar q.name (.val (some (.local id)))
    pure id
  let some b := f.body | fail "no body"
  unless sameTy b.ty f.ret do fail "body type"
  let o ← lowerE p F (f.params.map fun q => (q.name, q.ty)) b
  emit (.ret o.toList)
  pure ps

/-- The lowering context of `p` (only `fail` reads it). -/
def ctxOf (p : Core.Program) (name : String) : Ctx :=
  { env := p.recordEnv, funcs := {}, consts := {}, fname := name }

def lowerFn (p : Core.Program) (F : Nat) (f : Core.Func) : Except String Func := do
  let (ps, st) ← ((lowerFnM p F f).run (ctxOf p f.name)).run {}
  pure { name := f.name, params := ps, results := resultVTys f.ret, locals := st.locals.toList,
         body := st.code.toList }

/-- Every function of `p`, in order. -/
def lowerProg (p : Core.Program) (F : Nat) : Except String Module := do
  let fs ← p.funcs.mapM (lowerFn p F)
  pure { funcs := fs }

end Ref


/-! ## The reference lowering is sound on pure expressions

`lowerE_pure`: for every expression of the pure fragment (`Frag1`: literals, variables,
unary and binary operators, `&&`/`||`, conversions, `if`) that `Ref.lowerE` accepts, the code
it appends behaves as `CoreSem.eval` says. From any Flow state where every variable in scope
holds its value (`Inv`), when the expression evaluates to `v` the code falls through to a
state where the result operand holds `fv v` (no operand for `Unit`), every older local and
every variable keeps its value; when the expression traps, the code traps. -/

/-! ## Inverting runs of the lowering monad -/

theorem run_bind_inv {α β : Type} {k : M α} {f : α → M β} {ctx : Ctx} {s : St} {b : β} {s' : St}
    (h : ((k >>= f).run ctx).run s = .ok (b, s')) :
    ∃ a s1, (k.run ctx).run s = .ok (a, s1) ∧ ((f a).run ctx).run s1 = .ok (b, s') := by
  rw [run_bind] at h
  cases hk : (k.run ctx).run s with
  | error e => rw [hk] at h; cases h
  | ok p => rcases p with ⟨a, s1⟩; rw [hk] at h; exact ⟨a, s1, rfl, h⟩

theorem run_map_inv {α β : Type} {k : M α} {f : α → β} {ctx : Ctx} {s : St} {b : β} {s' : St}
    (h : ((f <$> k).run ctx).run s = .ok (b, s')) :
    ∃ a, (k.run ctx).run s = .ok (a, s') ∧ b = f a := by
  have : ((f <$> k).run ctx).run s = ((k >>= fun a => pure (f a)).run ctx).run s := rfl
  rw [this] at h
  obtain ⟨a, s1, h1, h2⟩ := run_bind_inv h
  simp only [run_pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact ⟨a, h1, rfl⟩

theorem run_fail_inv {α : Type} {msg : String} {ctx : Ctx} {s : St} {a : α} {s' : St}
    (h : (((fail msg : M α)).run ctx).run s = .ok (a, s')) : False := by
  simp [fail, bind, ReaderT.bind, StateT.bind, ReaderT.run, StateT.run, read, readThe,
    MonadReaderOf.read, ReaderT.read, throw, throwThe, MonadExceptOf.throw,
    StateT.lift, liftM, monadLift, MonadLift.monadLift, Except.bind, pure, StateT.pure,
    Except.pure] at h

theorem run_det {α : Type} {k : M α} {ctx : Ctx} {s : St} {a b : α} {s1 s2 : St}
    (h1 : (k.run ctx).run s = .ok (a, s1)) (h2 : (k.run ctx).run s = .ok (b, s2)) :
    a = b ∧ s1 = s2 := by
  rw [h1] at h2; injection h2 with h2; injection h2 with h2 h3; exact ⟨h2, h3⟩

theorem need_inv {o : Option Operand} {ctx : Ctx} {s : St} {a : Operand} {s' : St}
    (h : ((need o).run ctx).run s = .ok (a, s')) : o = some a ∧ s = s' := by
  cases o with
  | none => exact (run_fail_inv h).elim
  | some o =>
    have : ((need (some o)).run ctx).run s = .ok (o, s) := rfl
    obtain ⟨h1, h2⟩ := run_det h this
    exact ⟨by rw [h1], h2.symm⟩

theorem wOfTy_inv {t : Ty} {ctx : Ctx} {s : St} {w : W} {s' : St}
    (h : ((wOfTy t).run ctx).run s = .ok (w, s')) : scalarW? t = some w ∧ s = s' := by
  unfold wOfTy at h
  cases ht : scalarW? t with
  | none => rw [ht] at h; exact (run_fail_inv h).elim
  | some w' =>
    rw [ht] at h
    have : ((pure w' : M W).run ctx).run s = .ok (w', s) := rfl
    obtain ⟨h1, h2⟩ := run_det h this
    exact ⟨by rw [h1], h2.symm⟩

theorem Grew.refl (s : St) : Grew s s [] := ⟨by simp, Nat.le_refl _, rfl, rfl, rfl, rfl⟩

theorem Grew.trans {s1 s2 s3 : St} {c1 c2 : List Inst} (h1 : Grew s1 s2 c1) (h2 : Grew s2 s3 c2) :
    Grew s1 s3 (c1 ++ c2) :=
  ⟨by rw [h2.code, h1.code, List.append_assoc], Nat.le_trans h1.size h2.size,
    h2.vars.trans h1.vars, h2.varSlots.trans h1.varSlots, h2.ghost.trans h1.ghost,
    h2.labels.trans h1.labels⟩

theorem run_get_bind {α : Type} (f : St → M α) (ctx : Ctx) (s : St) :
    ((get >>= f).run ctx).run s = ((f s).run ctx).run s := rfl

theorem localTy_inv {id : LocalId} {ctx : Ctx} {s : St} {ty : VTy} {s' : St}
    (h : ((localTy id).run ctx).run s = .ok (ty, s')) : s' = s := by
  unfold localTy at h
  rw [run_get_bind] at h
  cases hl : s.locals[id]? with
  | none => rw [hl] at h; exact (run_fail_inv h).elim
  | some l =>
    rw [hl] at h
    have : ((pure l.ty : M VTy).run ctx).run s = .ok (l.ty, s) := rfl
    exact (run_det h this).2

/-- `stabilize` keeps the value: an immediate or a temp unchanged, a slot copied. -/
theorem stabilize_spec {o o' : Operand} {ctx : Ctx} {s s' : St}
    (h : ((stabilize o).run ctx).run s = .ok (o', s')) :
    ∃ cs, Grew s s' cs ∧ (Below s.locals.size o → Below s'.locals.size o' ∧
      ∀ (call : Oracle) (σ : State) (x : Nat), opnd σ o = some x →
        ∃ σ', Reach call cs σ (.next σ') ∧ opnd σ' o' = some x ∧ Same s.locals.size σ σ') := by
  cases o with
  | imm w n =>
    have : ((stabilize (.imm w n)).run ctx).run s = .ok (.imm w n, s) := rfl
    obtain ⟨rfl, rfl⟩ := run_det h this
    exact ⟨[], Grew.refl _, fun _ => ⟨trivial, fun call σ x hx => ⟨σ, reach_nil, hx, Same.refl _ _⟩⟩⟩
  | «local» id =>
    unfold stabilize at h
    rw [run_get_bind] at h
    have h2 := h
    by_cases hc : s.varSlots.contains id
    · simp only [hc, ↓reduceIte] at h2
      obtain ⟨ty, s2, h3, h4⟩ := run_bind_inv h2
      rw [localTy_inv h3, run_bind, fresh_run] at h4
      simp only at h4
      rw [run_bind, emit_run] at h4
      simp only at h4
      rw [run_pure] at h4
      injection h4 with h4; injection h4 with h4 h4'; subst h4 h4'
      refine ⟨[.mov s.locals.size (.local id)], ⟨by simp, by simp, rfl, rfl, rfl, rfl⟩,
        fun _ => ⟨by simp [Below], ?_⟩⟩
      intro call σ x hx
      exact ⟨_, reach_mov hx reach_nil, opnd_set_self _ _ _, Same.set (Nat.le_refl _)⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h2
      have : ((pure (Operand.local id) : M Operand).run ctx).run s = .ok (.local id, s) := rfl
      obtain ⟨rfl, rfl⟩ := run_det h2 this
      exact ⟨[], Grew.refl _, fun hb => ⟨hb, fun call σ x hx => ⟨σ, reach_nil, hx, Same.refl _ _⟩⟩⟩

/-- Leaving a scope (`CoreSem.restore`): a variable of the outer scope has its new value. -/
theorem restore_lookup (saved ρ : Kernel.CoreSem.VEnv) (x : String) :
    (Kernel.CoreSem.restore saved ρ).lookup x =
      (saved.lookup x).map fun v0 => (ρ.lookup x).getD v0 := by
  induction saved with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨y, v0⟩ := p
    simp only [Kernel.CoreSem.restore, List.map_cons, List.lookup_cons] at ih ⊢
    by_cases hxy : x == y
    · have := beq_iff_eq.1 hxy; subst this; simp
    · simp only [hxy]; exact ih

/-! ## The pure fragment: expressions of literals, variables, operators, conversions, `if` -/

theorem sameTy_eq {a b : Ty} (h : Ref.sameTy a b = true) : a = b := by
  cases a <;> cases b <;> simp [Ref.sameTy] at h
  all_goals first | rfl | (subst h; rfl)

/-- The binding of a variable holds its value `v` of type `t`: a value operand (allocated,
not a slot) or a slot, holding `fv v`. -/
def BindOk (σ : State) (s : St) (t : Ty) (v : Value) : Binding → Prop
  | .val (some o) => VRel t v ∧ Below s.locals.size o ∧ opnd σ o = some (fv v)
  | .slot id _ => VRel t v ∧ id < s.locals.size ∧ σ.env[id]? = some (fv v)
  | _ => False

/-- Every variable in scope has a value, and its binding holds it. -/
def Inv (Γ : Ref.TEnv) (ρ : Kernel.CoreSem.VEnv) (s : St) (σ : State) : Prop :=
  ∀ x t, Γ.lookup x = some t → ∃ v b, ρ.lookup x = some v ∧ s.vars[x]? = some b ∧ BindOk σ s t v b

/-- The result of an expression of type `t`: an operand holding the value, or nothing for
`Unit`. -/
def ResOk (t : Ty) (o : Option Operand) (v : Value) (σ : State) (n : Nat) : Prop :=
  match o with
  | some op => VRel t v ∧ Below n op ∧ opnd σ op = some (fv v)
  | none => t.isUnit ∧ v = .unit

/-- Variables that keep their values (`lookup` agrees: `restore` may rebuild the list). -/
def SameEnv (ρ ρ' : Kernel.CoreSem.VEnv) : Prop := ∀ x, ρ'.lookup x = ρ.lookup x

theorem Inv.grow {Γ : Ref.TEnv} {ρ : Kernel.CoreSem.VEnv} {s s' : St} {σ σ' : State} {cs : List Inst}
    (h : Inv Γ ρ s σ) (hg : Grew s s' cs) (hs : Same s.locals.size σ σ') : Inv Γ ρ s' σ' := by
  intro x t hx
  obtain ⟨v, b, hv, hb, hok⟩ := h x t hx
  refine ⟨v, b, hv, by rw [hg.vars]; exact hb, ?_⟩
  cases b with
  | val o =>
    cases o with
    | none => exact hok.elim
    | some o =>
      obtain ⟨h1, h2, h3⟩ := hok
      exact ⟨h1, h2.mono hg.size, by rw [opnd_same h2 hs]; exact h3⟩
  | slot id w =>
    obtain ⟨h1, h2, h3⟩ := hok
    exact ⟨h1, Nat.lt_of_lt_of_le h2 hg.size, by rw [hs id h2]; exact h3⟩
  | _ => exact hok.elim

theorem Inv.env {Γ : Ref.TEnv} {ρ ρ' : Kernel.CoreSem.VEnv} {s : St} {σ : State}
    (h : Inv Γ ρ s σ) (he : SameEnv ρ ρ') : Inv Γ ρ' s σ := by
  intro x t hx
  obtain ⟨v, b, hv, hb, hok⟩ := h x t hx
  exact ⟨v, b, by rw [he x]; exact hv, hb, hok⟩

theorem ResOk.grow {t : Ty} {o : Option Operand} {v : Value} {σ σ' : State} {n n' : Nat}
    (h : ResOk t o v σ n) (hn : n ≤ n') (hs : Same n σ σ') : ResOk t o v σ' n' := by
  cases o with
  | none => exact h
  | some op =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, h2.mono hn, by rw [opnd_same h2 hs]; exact h3⟩

/-- The pure fragment. -/
def Frag1 : Core.Expr → Bool
  | .lit .. | .boolLit .. | .unit _ | .var .. => true
  | .unary _ _ a | .cast _ _ a => Frag1 a
  | .binary _ _ _ a b => Frag1 a && Frag1 b
  | .ite _ c a b => Frag1 c && Frag1 a && Frag1 b
  | _ => false

/-- The value of an operator has the operator's result type. -/
theorem evalBin_vrel (op : Core.BinOp) (t : Ty) (a b v : Value) (ha : VRel t a) (hb : VRel t b)
    (he : Kernel.CoreSem.evalBin op a b = .ok v) : VRel (Ref.resTy op t) v := by
  cases t with
  | uint cw =>
    have hm : 0 < 2 ^ cw.bits := Nat.two_pow_pos _
    cases a <;> cases b <;> simp only [VRel] at ha hb
    obtain ⟨rfl, hx⟩ := ha
    obtain ⟨rfl, hy⟩ := hb
    cases op <;>
      simp only [Kernel.CoreSem.evalBin, width_bne_self, Bool.false_eq_true, ↓reduceIte] at he <;>
      (repeat' split at he) <;> cases he <;>
      simp only [Ref.resTy, Core.BinOp.isComparison, Bool.false_eq_true, ↓reduceIte, VRel,
        true_and]
    all_goals first
      | omega
      | exact Nat.mod_lt _ hm
      | exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
      | exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx
      | exact Nat.lt_of_le_of_lt Nat.and_le_left hx
      | exact Nat.or_lt_two_pow hx hy
      | exact Nat.xor_lt_two_pow hx hy
      | exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hx
      | trivial
  | bool =>
    cases a <;> cases b <;> simp only [VRel] at ha hb
    cases op <;> simp only [Kernel.CoreSem.evalBin] at he <;> cases he <;>
      simp [Ref.resTy, Core.BinOp.isComparison, VRel]
  | _ => simp [VRel] at ha

theorem evalCast_vrel (cw : Width) (k : Core.CastKind) (a r : Value)
    (he : Kernel.CoreSem.evalCast (.uint cw) k a = .ok r) : VRel (.uint cw) r := by
  have hm : 0 < 2 ^ cw.bits := Nat.two_pow_pos _
  cases k <;> cases a <;> simp only [Kernel.CoreSem.evalCast] at he <;>
    (repeat' split at he) <;> cases he <;> simp only [VRel, true_and]
  all_goals first
    | assumption
    | exact Nat.mod_lt _ hm
    | (rename_i b; cases b <;> simp <;> cases cw <;> decide)

theorem evalUnary_vrel (t : Ty) (op : Core.UnOp) (a r : Value) (ha : VRel t a)
    (he : evalUnary op a = some r) : VRel t r := by
  cases op <;> cases a <;> simp only [evalUnary] at he <;> cases he
  · cases t <;> simp only [VRel] at ha ⊢
    obtain ⟨rfl, hx⟩ := ha
    exact ⟨rfl, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)⟩
  · cases t <;> simp only [VRel] at ha ⊢

theorem fail_bind_inv {α β : Type} {msg : String} {f : α → M β} {ctx : Ctx} {s : St} {b : β}
    {s' : St} (h : (((fail msg : M α) >>= f).run ctx).run s = .ok (b, s')) : False := by
  obtain ⟨a, s1, h1, _⟩ := run_bind_inv h
  exact run_fail_inv h1

/-- `unless c do fail ..; k`: `c` holds and `k` ran. -/
theorem unless_inv {α : Type} {c : Bool} {k : M α} {msg : String} {f : Unit → M α}
    {ctx : Ctx} {s : St} {a : α} {s' : St}
    (h : ((if c = true then k else ((fail msg : M Unit) >>= f)).run ctx).run s = .ok (a, s')) :
    c = true ∧ (k.run ctx).run s = .ok (a, s') := by
  by_cases hc : c = true
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; exact (fail_bind_inv h).elim

theorem pure_inv {α : Type} {a b : α} {ctx : Ctx} {s s' : St}
    (h : ((pure a : M α).run ctx).run s = .ok (b, s')) : a = b ∧ s = s' := by
  rw [run_pure] at h; injection h with h; injection h with h1 h2; exact ⟨h1, h2⟩

theorem emit_inv {i : Inst} {ctx : Ctx} {s s' : St} {u : Unit}
    (h : ((emit i).run ctx).run s = .ok (u, s')) : s' = { s with code := s.code.push i } := by
  rw [emit_run] at h; injection h with h; injection h with h1 h2; exact h2.symm

theorem collect_inv {α : Type} {k : M α} {ctx : Ctx} {s s' : St} {a : α} {body : List Inst}
    (h : ((collect k).run ctx).run s = .ok ((a, body), s')) :
    ∃ s1, (k.run ctx).run { s with code := #[] } = .ok (a, s1) ∧ body = s1.code.toList ∧
      s' = { s1 with code := s.code, cowFacts := s.cowFacts.filter s1.cowFacts.contains } := by
  rw [collect_run] at h
  cases hk : (k.run ctx).run { s with code := #[] } with
  | error e => rw [hk] at h; cases h
  | ok p =>
    rcases p with ⟨a1, s1⟩
    rw [hk] at h
    injection h with h; injection h with h1 h2; injection h1 with h1 h3
    subst h1 h3 h2
    exact ⟨s1, rfl, rfl, rfl⟩

theorem R_bind_ok {α β : Type} {x : Kernel.CoreSem.R α} {f : α → Kernel.CoreSem.R β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | trap => cases h
  | err => cases h

theorem R_bind_trap {α β : Type} {x : Kernel.CoreSem.R α} {f : α → Kernel.CoreSem.R β}
    (h : (x >>= f) = .trap) : x = .trap ∨ ∃ a, x = .ok a ∧ f a = .trap := by
  cases x with
  | ok a => exact Or.inr ⟨a, rfl, h⟩
  | trap => exact Or.inl rfl
  | err => cases h

theorem Inv.mono {Γ : Ref.TEnv} {ρ : Kernel.CoreSem.VEnv} {s s' : St} {σ σ' : State}
    (h : Inv Γ ρ s σ) (hv : s'.vars = s.vars) (hn : s.locals.size ≤ s'.locals.size)
    (hs : Same s.locals.size σ σ') : Inv Γ ρ s' σ' := by
  intro x t hx
  obtain ⟨v, b, hv', hb, hok⟩ := h x t hx
  refine ⟨v, b, hv', by rw [hv]; exact hb, ?_⟩
  cases b with
  | val o =>
    cases o with
    | none => exact hok.elim
    | some o =>
      obtain ⟨h1, h2, h3⟩ := hok
      exact ⟨h1, h2.mono hn, by rw [opnd_same h2 hs]; exact h3⟩
  | slot id w =>
    obtain ⟨h1, h2, h3⟩ := hok
    exact ⟨h1, Nat.lt_of_lt_of_le h2 hn, by rw [hs id h2]; exact h3⟩
  | _ => exact hok.elim

theorem Grew.cs_eq {s s' : St} {c1 c2 : List Inst} (h1 : Grew s s' c1) (h2 : Grew s s' c2) :
    c1 = c2 := by
  have := h1.code.symm.trans h2.code
  exact List.append_cancel_left this

theorem SameEnv.refl (ρ : Kernel.CoreSem.VEnv) : SameEnv ρ ρ := fun _ => rfl

theorem SameEnv.trans {ρ1 ρ2 ρ3 : Kernel.CoreSem.VEnv} (h1 : SameEnv ρ1 ρ2) (h2 : SameEnv ρ2 ρ3) :
    SameEnv ρ1 ρ3 := fun x => (h2 x).trans (h1 x)

theorem SameEnv.restore {ρ ρ1 ρ2 : Kernel.CoreSem.VEnv} (h1 : SameEnv ρ ρ1) (h2 : SameEnv ρ1 ρ2) :
    SameEnv ρ (Kernel.CoreSem.restore ρ1 ρ2) := by
  intro x
  rw [restore_lookup, h2 x, h1 x]
  cases ρ.lookup x <;> rfl

/-- The statement for one expression: what lowering it does to the state (always), and
what its code does when `CoreSem` evaluates the expression to a value or a trap. -/
def PureOk (p : Core.Program) (call : Oracle) (n : Nat) (Γ : Ref.TEnv) (e : Core.Expr)
    (s : St) (o : Option Operand) (s' : St) : Prop :=
  ∃ cs, Grew s s' cs ∧
    ∀ (ρ : Kernel.CoreSem.VEnv) (σ : State), Inv Γ ρ s σ →
      (∀ v ρ', Kernel.CoreSem.eval n p ρ e = .ok (v, ρ') →
        SameEnv ρ ρ' ∧ ∃ σ', Reach call cs σ (.next σ') ∧ ResOk e.ty o v σ' s'.locals.size ∧
          Same s.locals.size σ σ') ∧
      (Kernel.CoreSem.eval n p ρ e = .trap → ∃ r σ', Reach call cs σ (.trap r σ'))

/-- An expression whose code is empty. -/
theorem pureOk_const (p : Core.Program) (call : Oracle) (n : Nat) (Γ : Ref.TEnv) (e : Core.Expr)
    (s : St) (o : Option Operand)
    (hv : ∀ ρ σ v ρ', Inv Γ ρ s σ → Kernel.CoreSem.eval n p ρ e = .ok (v, ρ') →
      SameEnv ρ ρ' ∧ ResOk e.ty o v σ s.locals.size)
    (ht : ∀ ρ, Kernel.CoreSem.eval n p ρ e ≠ .trap) : PureOk p call n Γ e s o s := by
  refine ⟨[], Grew.refl s, fun ρ σ hi => ⟨fun v ρ' he => ?_, fun he => absurd he (ht ρ)⟩⟩
  obtain ⟨h1, h2⟩ := hv ρ σ v ρ' hi he
  exact ⟨h1, σ, reach_nil, h2, Same.refl _ _⟩

theorem eval_zero {p : Core.Program} {ρ : Kernel.CoreSem.VEnv} {e : Core.Expr} :
    Kernel.CoreSem.eval 0 p ρ e = .err := by simp [Kernel.CoreSem.eval]

/-- A non-short-circuit operator: both operands, left to right, then `evalBin`. -/
theorem eval_binary (n : Nat) (p : Core.Program) (ρ : Kernel.CoreSem.VEnv) (t : Ty) (pos : Pos)
    (op : Core.BinOp) (l r : Core.Expr) (h : ¬ (op = .and ∨ op = .or)) :
    Kernel.CoreSem.eval (n + 1) p ρ (.binary t pos op l r) =
      (Kernel.CoreSem.eval n p ρ l >>= fun (x, ρ1) =>
        Kernel.CoreSem.eval n p ρ1 r >>= fun (y, ρ2) =>
          Kernel.CoreSem.evalBin op x y >>= fun v => pure (v, ρ2)) := by
  cases op <;> simp at h <;> simp only [Kernel.CoreSem.eval]

theorem vtyOf_inv {t : Ty} {ctx : Ctx} {s : St} {vt : VTy} {s' : St}
    (h : ((vtyOf t).run ctx).run s = .ok (vt, s')) : valTy? t = some vt ∧ s = s' := by
  unfold vtyOf at h
  cases ht : valTy? t with
  | none => rw [ht] at h; exact (run_fail_inv h).elim
  | some v =>
    rw [ht] at h
    obtain ⟨h1, h2⟩ := pure_inv h
    exact ⟨by rw [h1], h2⟩

/-- One arm of a value `if`: the arm's code, then its value moved into the result slot `d`.
`S` is the state the arm is lowered from (inside `collect`, so its code is empty). -/
theorem arm_spec (p : Core.Program) (call : Oracle) (F : Nat)
    (ih : ∀ (n : Nat) (Γ : Ref.TEnv) (e : Core.Expr) (ctx : Ctx) (s : St) (o : Option Operand)
      (s' : St), Frag1 e = true → ((Ref.lowerE p F Γ e).run ctx).run s = .ok (o, s') →
      s.ghost = false → PureOk p call n Γ e s o s')
    (Γ : Ref.TEnv) (e : Core.Expr) (hf : Frag1 e = true) (d : LocalId) (ctx : Ctx) (S S' : St)
    (u : Unit)
    (h : ((do emit (.mov d (← need (← Ref.lowerE p F Γ e)))).run ctx).run S = .ok (u, S'))
    (hS : S.code = #[]) (hg : S.ghost = false) (hd : d < S.locals.size) :
    ∃ ce ve S2, S' = { S2 with code := S2.code.push (.mov d ve) } ∧
      S2.code.toList = ce ∧ Grew S S2 ce ∧
      ∀ (n : Nat) (ρ : Kernel.CoreSem.VEnv) (σ : State), Inv Γ ρ S σ →
        (∀ v ρ', Kernel.CoreSem.eval n p ρ e = .ok (v, ρ') →
          SameEnv ρ ρ' ∧ VRel e.ty v ∧ ∃ σ', Reach call (ce ++ [.mov d ve]) σ (.next (σ'.set d (fv v))) ∧
            Same S.locals.size σ σ') ∧
        (Kernel.CoreSem.eval n p ρ e = .trap → ∃ r σ', Reach call (ce ++ [.mov d ve]) σ (.trap r σ')) := by
  obtain ⟨oe, S2, h3, h2⟩ := run_bind_inv h
  obtain ⟨ve, S1, h1, h4⟩ := run_bind_inv h2
  obtain ⟨rfl, rfl⟩ := need_inv h1
  have hS' := emit_inv h4
  obtain ⟨ce, ge, -⟩ := ih 0 Γ e ctx S (some ve) S2 hf h3 hg
  refine ⟨ce, ve, S2, hS', by rw [ge.code, hS]; rfl, ge, ?_⟩
  · intro n ρ σ hi
    obtain ⟨ce', ge', ke⟩ := ih n Γ e ctx S (some ve) S2 hf h3 hg
    rw [Grew.cs_eq ge' ge] at ke
    refine ⟨fun v ρ' he => ?_, fun he => ?_⟩
    · obtain ⟨henv, σ1, hr1, ⟨hv1, hb1, ho1⟩, hs1⟩ := (ke ρ σ hi).1 v ρ' he
      exact ⟨henv, hv1, σ1, reach_seq hr1 (reach_mov ho1 reach_nil), hs1⟩
    · obtain ⟨r, σ1, hr1⟩ := (ke ρ σ hi).2 he
      exact ⟨r, σ1, reach_stop hr1 trivial⟩

/-- One arm of a `Unit` `if`: the arm's code. -/
theorem uarm_spec (p : Core.Program) (call : Oracle) (F : Nat)
    (ih : ∀ (n : Nat) (Γ : Ref.TEnv) (e : Core.Expr) (ctx : Ctx) (s : St) (o : Option Operand)
      (s' : St), Frag1 e = true → ((Ref.lowerE p F Γ e).run ctx).run s = .ok (o, s') →
      s.ghost = false → PureOk p call n Γ e s o s')
    (Γ : Ref.TEnv) (e : Core.Expr) (hf : Frag1 e = true) (hu : e.ty.isUnit = true) (ctx : Ctx)
    (S S' : St) (u : Unit)
    (h : ((do let _ ← Ref.lowerE p F Γ e).run ctx).run S = .ok (u, S'))
    (hS : S.code = #[]) (hg : S.ghost = false) :
    ∃ ce, S'.code.toList = ce ∧ Grew S S' ce ∧
      ∀ (n : Nat) (ρ : Kernel.CoreSem.VEnv) (σ : State), Inv Γ ρ S σ →
        (∀ v ρ', Kernel.CoreSem.eval n p ρ e = .ok (v, ρ') →
          SameEnv ρ ρ' ∧ v = .unit ∧ ∃ σ', Reach call ce σ (.next σ') ∧ Same S.locals.size σ σ') ∧
        (Kernel.CoreSem.eval n p ρ e = .trap → ∃ r σ', Reach call ce σ (.trap r σ')) := by
  obtain ⟨oe, S2, h3, h2⟩ := run_bind_inv h
  obtain ⟨rfl, rfl⟩ := pure_inv h2
  obtain ⟨ce, ge, -⟩ := ih 0 Γ e ctx S oe S2 hf h3 hg
  refine ⟨ce, by rw [ge.code, hS]; rfl, ge, ?_⟩
  intro n ρ σ hi
  obtain ⟨ce', ge', ke⟩ := ih n Γ e ctx S oe S2 hf h3 hg
  rw [Grew.cs_eq ge' ge] at ke
  refine ⟨fun v ρ' he => ?_, fun he => (ke ρ σ hi).2 he⟩
  obtain ⟨henv, σ1, hr1, hres, hs1⟩ := (ke ρ σ hi).1 v ρ' he
  refine ⟨henv, ?_, σ1, hr1, hs1⟩
  cases oe with
  | none => exact hres.2
  | some op =>
    obtain ⟨hv, -, -⟩ := hres
    cases hty : e.ty <;> rw [hty] at hu hv <;> simp [Ty.isUnit, VRel] at hu hv

/-- A value `if` whose condition is not a literal. -/
theorem ite_value (p : Core.Program) (call : Oracle) (F : Nat)
    (ih : ∀ (n : Nat) (Γ : Ref.TEnv) (e : Core.Expr) (ctx : Ctx) (s : St) (o : Option Operand)
      (s' : St), Frag1 e = true → ((Ref.lowerE p F Γ e).run ctx).run s = .ok (o, s') →
      s.ghost = false → PureOk p call n Γ e s o s')
    (n : Nat) (Γ : Ref.TEnv) (t : Ty) (c th el : Core.Expr) (hfc : Frag1 c = true)
    (hft : Frag1 th = true) (hfe : Frag1 el = true) (hcb : c.ty = .bool) (htt : th.ty = t)
    (het : el.ty = t) (hun : t.isUnit = false) (ctx : Ctx) (s : St) (o : Option Operand) (s' : St)
    (hg : s.ghost = false)
    (h : ((Ref.lowerE p F Γ c >>= fun oc => need oc >>= fun cv =>
      iteScheme t cv (Ref.lowerE p F Γ th) (Ref.lowerE p F Γ el)).run ctx).run s = .ok (o, s')) :
    PureOk p call n Γ (.ite t c th el) s o s' := by
  obtain ⟨oc, s1, h1, h2⟩ := run_bind_inv h
  obtain ⟨cv, s2, h3, h4⟩ := run_bind_inv h2
  obtain ⟨rfl, rfl⟩ := need_inv h3
  simp only [iteScheme, hun, Bool.false_eq_true, ↓reduceIte] at h4
  obtain ⟨vt, s3, h5, h6⟩ := run_bind_inv h4
  obtain ⟨-, rfl⟩ := vtyOf_inv h5
  rw [run_bind, fresh_run] at h6
  simp only at h6
  obtain ⟨cc, gc, -⟩ := ih 0 Γ c ctx s (some cv) s1 hfc h1 hg
  have hg1 : s1.ghost = false := gc.ghost.trans hg
  obtain ⟨⟨u1, tb⟩, S2, h7, h8⟩ := run_bind_inv h6
  obtain ⟨T1, hT1, htb, hS2⟩ := collect_inv h7
  obtain ⟨cth, vth, T2, hT2, hT2c, gth, kth⟩ := arm_spec p call F ih Γ th hft s1.locals.size ctx _
    T1 u1 hT1 rfl hg1 (by simp)
  obtain ⟨⟨u2, eb⟩, S3, h9, h10⟩ := run_bind_inv h8
  obtain ⟨E1, hE1, heb, hS3⟩ := collect_inv h9
  have hS2g : S2.ghost = false := by rw [hS2, hT2]; exact gth.ghost.trans hg1
  have hS2s : s1.locals.size < S2.locals.size := by
    rw [hS2, hT2]; have := gth.size; simp only [Array.size_push] at this ⊢; omega
  obtain ⟨cel, vel, E2, hE2, hE2c, gel, kel⟩ := arm_spec p call F ih Γ el hfe s1.locals.size ctx _
    E1 u2 hE1 rfl hS2g hS2s
  obtain ⟨u3, S4, h11, h12⟩ := run_bind_inv h10
  have hS4 := emit_inv h11
  obtain ⟨rfl, rfl⟩ := pure_inv h12
  have htb' : tb = cth ++ [.mov s1.locals.size vth] := by
    rw [htb, hT2, Array.toList_push, hT2c]
  have heb' : eb = cel ++ [.mov s1.locals.size vel] := by
    rw [heb, hE2, Array.toList_push, hE2c]
  subst htb' heb'
  -- what the lowering did to the state
  have hsz : s1.locals.size < S4.locals.size := by
    rw [hS4, hS3, hE2]; have := gel.size; simp only at this ⊢; omega
  have gall : Grew s S4 (cc ++ [.ite cv (cth ++ [.mov s1.locals.size vth])
      (cel ++ [.mov s1.locals.size vel])]) := by
    refine ⟨?_, Nat.le_trans gc.size (Nat.le_of_lt hsz), ?_, ?_, ?_, ?_⟩
    · rw [hS4, hS3, hS2]; simp only [Array.toList_push, gc.code, List.append_assoc]
    · rw [hS4, hS3, hE2, gel.vars, hS2, hT2, gth.vars, gc.vars]
    · rw [hS4, hS3, hE2, gel.varSlots, hS2, hT2, gth.varSlots, gc.varSlots]
    · rw [hS4, hS3, hE2, gel.ghost, hS2, hT2, gth.ghost, gc.ghost]
    · rw [hS4, hS3, hE2, gel.labels, hS2, hT2, gth.labels, gc.labels]
  refine ⟨_, gall, fun ρ σ hi => ?_⟩
  cases n with
  | zero => exact ⟨fun v ρ' he => by simp [eval_zero] at he, fun he => by simp [eval_zero] at he⟩
  | succ n =>
  obtain ⟨cc', gc', kc⟩ := ih n Γ c ctx s (some cv) s1 hfc h1 hg
  rw [Grew.cs_eq gc' gc] at kc
  have arms : ∀ v ρ1, Kernel.CoreSem.eval n p ρ c = .ok (v, ρ1) →
      ∃ σ1, Reach call cc σ (.next σ1) ∧ SameEnv ρ ρ1 ∧ opnd σ1 cv = some (fv v) ∧
        VRel .bool v ∧ Same s.locals.size σ σ1 ∧ Inv Γ ρ1 s1 σ1 := by
    intro v ρ1 hec
    obtain ⟨henv1, σ1, hr1, ⟨hv1, hb1, ho1⟩, hs1⟩ := (kc ρ σ hi).1 v ρ1 hec
    rw [hcb] at hv1
    exact ⟨σ1, hr1, henv1, ho1, hv1, hs1, (hi.env henv1).mono gc.vars gc.size hs1⟩
  refine ⟨fun v ρ' he => ?_, fun he => ?_⟩
  · simp only [Kernel.CoreSem.eval] at he
    obtain ⟨⟨vc, ρ1⟩, hec, hm⟩ := R_bind_ok he
    obtain ⟨σ1, hr1, henv1, ho1, hv1, hs1, hi1⟩ := arms vc ρ1 hec
    cases vc <;> simp only [VRel] at hv1
    rename_i b
    cases b
    · dsimp only at hm
      obtain ⟨⟨r, ρ2⟩, her, hm2⟩ := R_bind_ok hm
      simp only [Kernel.CoreSem.pure_ok] at hm2
      injection hm2 with hm2; injection hm2 with e1 e2; subst e1 e2
      obtain ⟨henv2, hvr, σ2, hr2, hs2⟩ := (kel n ρ1 σ1 (hi1.mono (by rw [hS2, hT2, gth.vars])
        (Nat.le_of_lt hS2s) (Same.refl _ _))).1 r ρ2 her
      refine ⟨SameEnv.restore henv1 henv2, σ2.set s1.locals.size (fv r), reach_seq hr1 (reach_ite ho1 ?_),
        ⟨by rw [← het]; exact hvr, hsz, opnd_set_self _ _ _⟩, ?_⟩
      · simp only [fv, Bool.toNat_false, ne_eq, not_true_eq_false, ↓reduceIte, List.append_nil]
        exact hr2
      · exact (hs1.trans (hs2.mono (Nat.le_trans gc.size (Nat.le_of_lt hS2s)))).trans
          (Same.set gc.size)
    · dsimp only at hm
      obtain ⟨⟨r, ρ2⟩, her, hm2⟩ := R_bind_ok hm
      simp only [Kernel.CoreSem.pure_ok] at hm2
      injection hm2 with hm2; injection hm2 with e1 e2; subst e1 e2
      obtain ⟨henv2, hvr, σ2, hr2, hs2⟩ := (kth n ρ1 σ1 (hi1.mono rfl (by simp)
        (Same.refl _ _))).1 r ρ2 her
      refine ⟨SameEnv.restore henv1 henv2, σ2.set s1.locals.size (fv r), reach_seq hr1 (reach_ite ho1 ?_),
        ⟨by rw [← htt]; exact hvr, hsz, opnd_set_self _ _ _⟩, ?_⟩
      · simp only [fv, Bool.toNat_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte,
          List.append_nil]
        exact hr2
      · exact (hs1.trans (hs2.mono (Nat.le_trans gc.size (by simp)))).trans (Same.set gc.size)
  · simp only [Kernel.CoreSem.eval] at he
    rcases R_bind_trap he with hec | ⟨⟨vc, ρ1⟩, hec, hm⟩
    · obtain ⟨r, σ1, hr1⟩ := (kc ρ σ hi).2 hec
      exact ⟨r, σ1, reach_stop hr1 trivial⟩
    obtain ⟨σ1, hr1, henv1, ho1, hv1, hs1, hi1⟩ := arms vc ρ1 hec
    cases vc <;> simp only [VRel] at hv1
    rename_i b
    cases b
    · dsimp only at hm
      rcases R_bind_trap hm with her | ⟨⟨r, ρ2⟩, her, hm2⟩
      · obtain ⟨rr, σ2, hr2⟩ := (kel n ρ1 σ1 (hi1.mono (by rw [hS2, hT2, gth.vars])
          (Nat.le_of_lt hS2s) (Same.refl _ _))).2 her
        refine ⟨rr, σ2, reach_seq hr1 (reach_ite ho1 ?_)⟩
        simp only [fv, Bool.toNat_false, ne_eq, not_true_eq_false, ↓reduceIte, List.append_nil]
        exact hr2
      · simp only [Kernel.CoreSem.pure_ok] at hm2; cases hm2
    · dsimp only at hm
      rcases R_bind_trap hm with her | ⟨⟨r, ρ2⟩, her, hm2⟩
      · obtain ⟨rr, σ2, hr2⟩ := (kth n ρ1 σ1 (hi1.mono rfl (by simp) (Same.refl _ _))).2 her
        refine ⟨rr, σ2, reach_seq hr1 (reach_ite ho1 ?_)⟩
        simp only [fv, Bool.toNat_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte,
          List.append_nil]
        exact hr2
      · simp only [Kernel.CoreSem.pure_ok] at hm2; cases hm2

/-- A `Unit` `if` whose condition is not a literal. -/
theorem ite_unit (p : Core.Program) (call : Oracle) (F : Nat)
    (ih : ∀ (n : Nat) (Γ : Ref.TEnv) (e : Core.Expr) (ctx : Ctx) (s : St) (o : Option Operand)
      (s' : St), Frag1 e = true → ((Ref.lowerE p F Γ e).run ctx).run s = .ok (o, s') →
      s.ghost = false → PureOk p call n Γ e s o s')
    (n : Nat) (Γ : Ref.TEnv) (t : Ty) (c th el : Core.Expr) (hfc : Frag1 c = true)
    (hft : Frag1 th = true) (hfe : Frag1 el = true) (hcb : c.ty = .bool) (htt : th.ty = t)
    (het : el.ty = t) (hun : t.isUnit = true) (ctx : Ctx) (s : St) (o : Option Operand) (s' : St)
    (hg : s.ghost = false)
    (h : ((Ref.lowerE p F Γ c >>= fun oc => need oc >>= fun cv =>
      iteScheme t cv (Ref.lowerE p F Γ th) (Ref.lowerE p F Γ el)).run ctx).run s = .ok (o, s')) :
    PureOk p call n Γ (.ite t c th el) s o s' := by
  obtain ⟨oc, s1, h1, h2⟩ := run_bind_inv h
  obtain ⟨cv, s2, h3, h4⟩ := run_bind_inv h2
  obtain ⟨rfl, rfl⟩ := need_inv h3
  simp only [iteScheme, hun, ↓reduceIte] at h4
  obtain ⟨cc, gc, -⟩ := ih 0 Γ c ctx s (some cv) s1 hfc h1 hg
  have hg1 : s1.ghost = false := gc.ghost.trans hg
  obtain ⟨⟨u1, tb⟩, S2, h7, h8⟩ := run_bind_inv h4
  obtain ⟨T1, hT1, htb, hS2⟩ := collect_inv h7
  obtain ⟨cth, hT1c, gth, kth⟩ := uarm_spec p call F ih Γ th hft (by rw [htt]; exact hun) ctx _
    T1 u1 hT1 rfl hg1
  obtain ⟨⟨u2, eb⟩, S3, h9, h10⟩ := run_bind_inv h8
  obtain ⟨E1, hE1, heb, hS3⟩ := collect_inv h9
  have hS2g : S2.ghost = false := by rw [hS2]; exact gth.ghost.trans hg1
  obtain ⟨cel, hE1c, gel, kel⟩ := uarm_spec p call F ih Γ el hfe (by rw [het]; exact hun) ctx _
    E1 u2 hE1 rfl hS2g
  obtain ⟨u3, S4, h11, h12⟩ := run_bind_inv h10
  have hS4 := emit_inv h11
  obtain ⟨rfl, rfl⟩ := pure_inv h12
  rw [hT1c] at htb
  rw [hE1c] at heb
  subst tb; subst eb
  have gall : Grew s S4 (cc ++ [.ite cv cth cel]) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hS4, hS3, hS2]; simp only [Array.toList_push, gc.code, List.append_assoc]
    · rw [hS4, hS3]; have := gel.size; have := gth.size; have := gc.size; rw [hS2] at *; simp only at *; omega
    · rw [hS4, hS3, gel.vars, hS2, gth.vars, gc.vars]
    · rw [hS4, hS3, gel.varSlots, hS2, gth.varSlots, gc.varSlots]
    · rw [hS4, hS3, gel.ghost, hS2, gth.ghost, gc.ghost]
    · rw [hS4, hS3, gel.labels, hS2, gth.labels, gc.labels]
  refine ⟨_, gall, fun ρ σ hi => ?_⟩
  cases n with
  | zero => exact ⟨fun v ρ' he => by simp [eval_zero] at he, fun he => by simp [eval_zero] at he⟩
  | succ n =>
  obtain ⟨cc', gc', kc⟩ := ih n Γ c ctx s (some cv) s1 hfc h1 hg
  rw [Grew.cs_eq gc' gc] at kc
  have arms : ∀ v ρ1, Kernel.CoreSem.eval n p ρ c = .ok (v, ρ1) →
      ∃ σ1, Reach call cc σ (.next σ1) ∧ SameEnv ρ ρ1 ∧ opnd σ1 cv = some (fv v) ∧
        VRel .bool v ∧ Same s.locals.size σ σ1 ∧ Inv Γ ρ1 s1 σ1 := by
    intro v ρ1 hec
    obtain ⟨henv1, σ1, hr1, ⟨hv1, hb1, ho1⟩, hs1⟩ := (kc ρ σ hi).1 v ρ1 hec
    rw [hcb] at hv1
    exact ⟨σ1, hr1, henv1, ho1, hv1, hs1, (hi.env henv1).mono gc.vars gc.size hs1⟩
  have hiT : ∀ ρ1 σ1, Inv Γ ρ1 s1 σ1 → Inv Γ ρ1 { s1 with code := #[] } σ1 :=
    fun ρ1 σ1 hi1 => hi1.mono rfl (Nat.le_refl _) (Same.refl _ _)
  have hiE : ∀ ρ1 σ1, Inv Γ ρ1 s1 σ1 → Inv Γ ρ1 { S2 with code := #[] } σ1 :=
    fun ρ1 σ1 hi1 => hi1.mono (by rw [hS2, gth.vars]) (by rw [hS2]; exact gth.size)
      (Same.refl _ _)
  refine ⟨fun v ρ' he => ?_, fun he => ?_⟩
  · simp only [Kernel.CoreSem.eval] at he
    obtain ⟨⟨vc, ρ1⟩, hec, hm⟩ := R_bind_ok he
    obtain ⟨σ1, hr1, henv1, ho1, hv1, hs1, hi1⟩ := arms vc ρ1 hec
    cases vc <;> simp only [VRel] at hv1
    rename_i b
    cases b
    · dsimp only at hm
      obtain ⟨⟨r, ρ2⟩, her, hm2⟩ := R_bind_ok hm
      simp only [Kernel.CoreSem.pure_ok] at hm2
      injection hm2 with hm2; injection hm2 with e1 e2; subst e1 e2
      obtain ⟨henv2, hvr, σ2, hr2, hs2⟩ := (kel n ρ1 σ1 (hiE ρ1 σ1 hi1)).1 r ρ2 her
      refine ⟨SameEnv.restore henv1 henv2, σ2, reach_seq hr1 (reach_ite ho1 ?_), ⟨hun, hvr⟩,
        hs1.trans (hs2.mono (by rw [hS2]; exact Nat.le_trans gc.size gth.size))⟩
      simp only [fv, Bool.toNat_false, ne_eq, not_true_eq_false, ↓reduceIte, List.append_nil]
      exact hr2
    · dsimp only at hm
      obtain ⟨⟨r, ρ2⟩, her, hm2⟩ := R_bind_ok hm
      simp only [Kernel.CoreSem.pure_ok] at hm2
      injection hm2 with hm2; injection hm2 with e1 e2; subst e1 e2
      obtain ⟨henv2, hvr, σ2, hr2, hs2⟩ := (kth n ρ1 σ1 (hiT ρ1 σ1 hi1)).1 r ρ2 her
      refine ⟨SameEnv.restore henv1 henv2, σ2, reach_seq hr1 (reach_ite ho1 ?_), ⟨hun, hvr⟩,
        hs1.trans (hs2.mono gc.size)⟩
      simp only [fv, Bool.toNat_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte,
        List.append_nil]
      exact hr2
  · simp only [Kernel.CoreSem.eval] at he
    rcases R_bind_trap he with hec | ⟨⟨vc, ρ1⟩, hec, hm⟩
    · obtain ⟨r, σ1, hr1⟩ := (kc ρ σ hi).2 hec
      exact ⟨r, σ1, reach_stop hr1 trivial⟩
    obtain ⟨σ1, hr1, henv1, ho1, hv1, hs1, hi1⟩ := arms vc ρ1 hec
    cases vc <;> simp only [VRel] at hv1
    rename_i b
    cases b
    · dsimp only at hm
      rcases R_bind_trap hm with her | ⟨⟨r, ρ2⟩, her, hm2⟩
      · obtain ⟨rr, σ2, hr2⟩ := (kel n ρ1 σ1 (hiE ρ1 σ1 hi1)).2 her
        refine ⟨rr, σ2, reach_seq hr1 (reach_ite ho1 ?_)⟩
        simp only [fv, Bool.toNat_false, ne_eq, not_true_eq_false, ↓reduceIte, List.append_nil]
        exact hr2
      · simp only [Kernel.CoreSem.pure_ok] at hm2; cases hm2
    · dsimp only at hm
      rcases R_bind_trap hm with her | ⟨⟨r, ρ2⟩, her, hm2⟩
      · obtain ⟨rr, σ2, hr2⟩ := (kth n ρ1 σ1 (hiT ρ1 σ1 hi1)).2 her
        refine ⟨rr, σ2, reach_seq hr1 (reach_ite ho1 ?_)⟩
        simp only [fv, Bool.toNat_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte,
          List.append_nil]
        exact hr2
      · simp only [Kernel.CoreSem.pure_ok] at hm2; cases hm2

theorem lowerE_pure (p : Core.Program) (call : Oracle) :
    ∀ (F n : Nat) (Γ : Ref.TEnv) (e : Core.Expr) (ctx : Ctx) (s : St) (o : Option Operand)
      (s' : St), Frag1 e = true → ((Ref.lowerE p F Γ e).run ctx).run s = .ok (o, s') →
      s.ghost = false → PureOk p call n Γ e s o s' := by
  intro F
  induction F with
  | zero =>
    intro n Γ e ctx s o s' _ h
    simp only [Ref.lowerE] at h
    exact (run_fail_inv h).elim
  | succ F ih =>
    intro n Γ e ctx s o s' hf h hg
    cases e with
    | lit t k =>
      simp only [Ref.lowerE] at h
      obtain ⟨ht, h⟩ := unless_inv h
      obtain ⟨w, s1, h1, h2⟩ := run_bind_inv h
      obtain ⟨hw, rfl⟩ := wOfTy_inv h1
      obtain ⟨rfl, rfl⟩ := pure_inv h2
      cases t <;> simp only [Ty.isUInt, Bool.false_eq_true] at ht
      rename_i cw
      simp only [scalarW?, Option.some.injEq] at hw; subst hw
      refine pureOk_const p call n Γ _ s _ ?_ ?_
      · intro ρ σ v ρ' _ he
        cases n with
        | zero => simp [eval_zero] at he
        | succ n =>
          simp only [Kernel.CoreSem.eval] at he
          split at he <;> cases he
          exact ⟨fun _ => rfl, ⟨rfl, by assumption⟩, trivial, rfl⟩
      · intro ρ he
        cases n with
        | zero => simp [eval_zero] at he
        | succ n => simp only [Kernel.CoreSem.eval] at he; split at he <;> cases he
    | boolLit t b =>
      simp only [Ref.lowerE] at h
      obtain ⟨ht, h⟩ := unless_inv h
      obtain ⟨rfl, rfl⟩ := pure_inv h
      have := sameTy_eq ht; subst this
      refine pureOk_const p call n Γ _ s _ ?_ ?_
      · intro ρ σ v ρ' _ he
        cases n with
        | zero => simp [eval_zero] at he
        | succ n =>
          simp only [Kernel.CoreSem.eval] at he; cases he
          exact ⟨fun _ => rfl, trivial, trivial, by cases b <;> rfl⟩
      · intro ρ he
        cases n with
        | zero => simp [eval_zero] at he
        | succ n => simp only [Kernel.CoreSem.eval] at he; cases he
    | unit t =>
      simp only [Ref.lowerE] at h
      obtain ⟨ht, h⟩ := unless_inv h
      obtain ⟨rfl, rfl⟩ := pure_inv h
      refine pureOk_const p call n Γ _ s _ ?_ ?_
      · intro ρ σ v ρ' _ he
        cases n with
        | zero => simp [eval_zero] at he
        | succ n =>
          simp only [Kernel.CoreSem.eval] at he; cases he
          exact ⟨fun _ => rfl, ht, rfl⟩
      · intro ρ he
        cases n with
        | zero => simp [eval_zero] at he
        | succ n => simp only [Kernel.CoreSem.eval] at he; cases he
    | var t x m =>
      simp only [Ref.lowerE] at h
      cases hx : Γ.lookup x with
      | none => rw [hx] at h; exact (run_fail_inv h).elim
      | some u =>
        rw [hx] at h
        simp only at h
        obtain ⟨hu, h0⟩ := unless_inv h
        clear h
        simp only [Bool.and_eq_true] at hu
        have hut := sameTy_eq hu.1; subst hut
        rw [run_get_bind] at h0
        have key : ∀ ob : Option Operand, (∀ ρ σ v b, Inv Γ ρ s σ → ρ.lookup x = some v →
            s.vars[x]? = some b → BindOk σ s u v b → ResOk u ob v σ s.locals.size) →
            o = ob → s = s' → PureOk p call n Γ (.var u x m) s o s' := by
          rintro ob hob rfl rfl
          refine pureOk_const p call n Γ _ s _ ?_ ?_
          · intro ρ σ v ρ' hi he
            cases n with
            | zero => simp [eval_zero] at he
            | succ n =>
              simp only [Kernel.CoreSem.eval] at he
              obtain ⟨v1, b, hv1, hb, hok⟩ := hi x u hx
              rw [hv1] at he; cases he
              exact ⟨fun _ => rfl, hob ρ σ v b hi hv1 hb hok⟩
          · intro ρ he
            cases n with
            | zero => simp [eval_zero] at he
            | succ n =>
              simp only [Kernel.CoreSem.eval] at he
              split at he <;> cases he
        cases hb : s.vars[x]? with
        | none => rw [hb] at h0; exact (run_fail_inv h0).elim
        | some b =>
          rw [hb] at h0
          cases b with
          | val ob =>
            obtain ⟨h1, h2⟩ := pure_inv h0
            refine key ob (fun ρ σ v b hi hv hb' hok => ?_) h1.symm h2
            rw [hb] at hb'; cases hb'
            cases ob with
            | none => exact hok.elim
            | some o => exact hok
          | slot id w =>
            obtain ⟨h1, h2⟩ := pure_inv h0
            refine key (some (.local id)) (fun ρ σ v b hi hv hb' hok => ?_) h1.symm h2
            rw [hb] at hb'; cases hb'
            obtain ⟨k1, k2, k3⟩ := hok
            exact ⟨k1, k2, k3⟩
          | mem q => exact (run_fail_inv h0).elim
          | slice q l => exact (run_fail_inv h0).elim
    | unary t op a =>
      simp only [Ref.lowerE] at h
      obtain ⟨hc, h0⟩ := unless_inv h
      clear h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hat, hop⟩ := hc
      have hat := sameTy_eq hat
      have hfa : Frag1 a = true := by simpa [Frag1] using hf
      obtain ⟨oa, s1, h1, h2⟩ := run_bind_inv h0
      obtain ⟨v, s2, h3, h4⟩ := run_bind_inv h2
      obtain ⟨rfl, rfl⟩ := need_inv h3
      obtain ⟨w, hw⟩ : ∃ w, scalarW? t = some w := by
        cases op <;> cases t <;> simp_all [Ty.isUInt, Ref.sameTy, scalarW?]
      obtain ⟨res, s3, hr, cu, gu, bu, ku⟩ := unaryScheme_sound t w hw op v ctx s1
      obtain ⟨rfl, rfl⟩ := run_det h4 hr
      obtain ⟨ca, ga, -⟩ := ih 0 Γ a ctx s (some v) s1 hfa h1 hg
      refine ⟨ca ++ cu, ga.trans gu, fun ρ σ hi => ⟨fun r ρ' he => ?_, fun he => ?_⟩⟩
      · cases n with
        | zero => simp [eval_zero] at he
        | succ n =>
          obtain ⟨ca', ga', ka⟩ := ih n Γ a ctx s (some v) s1 hfa h1 hg
          rw [Grew.cs_eq ga' ga] at ka
          simp only [Kernel.CoreSem.eval] at he
          obtain ⟨⟨va, ρ1⟩, hea, hm⟩ := R_bind_ok he
          have hu : evalUnary op va = some r ∧ ρ' = ρ1 := by
            cases op <;> cases va <;> dsimp only at hm <;>
              (try simp only [Kernel.CoreSem.pure_ok] at hm) <;> cases hm <;> exact ⟨rfl, rfl⟩
          obtain ⟨hu, rfl⟩ := hu
          obtain ⟨henv, σ1, hr1, ⟨hv1, hb1, ho1⟩, hs1⟩ := (ka ρ σ hi).1 va ρ' hea
          rw [hat] at hv1
          obtain ⟨σ2, hr2, ho2, hs2⟩ := ku call σ1 va r hv1 ho1 hu
          exact ⟨henv, σ2, reach_seq hr1 hr2, ⟨evalUnary_vrel t op va r hv1 hu, bu, ho2⟩,
            hs1.trans (hs2.mono ga.size)⟩
      · cases n with
        | zero => simp [eval_zero] at he
        | succ n =>
          obtain ⟨ca', ga', ka⟩ := ih n Γ a ctx s (some v) s1 hfa h1 hg
          rw [Grew.cs_eq ga' ga] at ka
          simp only [Kernel.CoreSem.eval] at he
          rcases R_bind_trap he with hea | ⟨⟨va, ρ1⟩, hea, hm⟩
          · obtain ⟨r, σ1, hr1⟩ := (ka ρ σ hi).2 hea
            exact ⟨r, σ1, reach_stop hr1 trivial⟩
          · cases op <;> cases va <;> simp at hm
    | cast t k a =>
      simp only [Ref.lowerE] at h
      obtain ⟨hc, h0⟩ := unless_inv h
      clear h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨htu, hsa⟩ := hc
      have hfa : Frag1 a = true := by simpa [Frag1] using hf
      obtain ⟨oa, s1, h1, h2⟩ := run_bind_inv h0
      obtain ⟨v, s2, h3, h4⟩ := run_bind_inv h2
      obtain ⟨rfl, rfl⟩ := need_inv h3
      obtain ⟨tw, s3, h5, h6⟩ := run_bind_inv h4
      obtain ⟨htw, rfl⟩ := wOfTy_inv h5
      obtain ⟨fw, s4, h7, h8⟩ := run_bind_inv h6
      obtain ⟨hfw, rfl⟩ := wOfTy_inv h7
      cases t <;> simp only [Ty.isUInt, Bool.false_eq_true] at htu
      rename_i cw
      simp only [scalarW?, Option.some.injEq] at htw; subst htw
      have haty : a.ty = .bool ∨ ∃ cw', a.ty = .uint cw' := by
        revert hsa; cases a.ty <;> simp [Ref.sty]
      obtain ⟨ca, ga, -⟩ := ih 0 Γ a ctx s (some v) s1 hfa h1 hg
      have hg1 : s1.ghost = false := ga.ghost.trans hg
      obtain ⟨res, s5, hr, cu, gu, bu, ku⟩ := castScheme_sound cw a.ty haty k fw hfw v ctx s1 hg1
      obtain ⟨rfl, rfl⟩ := run_det h8 hr
      refine ⟨ca ++ cu, ga.trans gu, fun ρ σ hi => ⟨fun r ρ' he => ?_, fun he => ?_⟩⟩
      · cases n with
        | zero => simp [eval_zero] at he
        | succ n =>
          obtain ⟨ca', ga', ka⟩ := ih n Γ a ctx s (some v) s1 hfa h1 hg
          rw [Grew.cs_eq ga' ga] at ka
          simp only [Kernel.CoreSem.eval] at he
          obtain ⟨⟨va, ρ1⟩, hea, hm⟩ := R_bind_ok he
          obtain ⟨r1, hc1, hm2⟩ := R_bind_ok hm
          simp only [Kernel.CoreSem.pure_ok] at hm2; injection hm2 with hm2; injection hm2 with e1 e2; subst e1 e2
          obtain ⟨henv, σ1, hr1, ⟨hv1, hb1, ho1⟩, hs1⟩ := (ka ρ σ hi).1 va ρ1 hea
          obtain ⟨σ2, hr2, ho2, hs2⟩ := (ku call σ1 va hv1 hb1 ho1).1 r1 hc1
          exact ⟨henv, σ2, reach_seq hr1 hr2, ⟨evalCast_vrel cw k va r1 hc1, bu hb1, ho2⟩,
            hs1.trans (hs2.mono ga.size)⟩
      · cases n with
        | zero => simp [eval_zero] at he
        | succ n =>
          obtain ⟨ca', ga', ka⟩ := ih n Γ a ctx s (some v) s1 hfa h1 hg
          rw [Grew.cs_eq ga' ga] at ka
          simp only [Kernel.CoreSem.eval] at he
          rcases R_bind_trap he with hea | ⟨⟨va, ρ1⟩, hea, hm⟩
          · obtain ⟨r, σ1, hr1⟩ := (ka ρ σ hi).2 hea
            exact ⟨r, σ1, reach_stop hr1 trivial⟩
          · rcases R_bind_trap hm with hc1 | ⟨r1, hc1, hm2⟩
            · obtain ⟨henv, σ1, hr1, ⟨hv1, hb1, ho1⟩, hs1⟩ := (ka ρ σ hi).1 va ρ1 hea
              obtain ⟨σ2, hr2⟩ := (ku call σ1 va hv1 hb1 ho1).2 hc1
              exact ⟨_, σ2, reach_seq hr1 hr2⟩
            · simp only [Kernel.CoreSem.pure_ok] at hm2; cases hm2
    | binary t pos op l r =>
      simp only [Frag1, Bool.and_eq_true] at hf
      obtain ⟨hfl, hfr⟩ := hf
      simp only [Ref.lowerE] at h
      by_cases hsc : op = .and ∨ op = .or
      · simp only [hsc, ↓reduceIte] at h
        obtain ⟨hc, h0⟩ := unless_inv h
        clear h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨htb, hlb⟩, hrb⟩ := hc
        have htb := sameTy_eq htb
        have hlb := sameTy_eq hlb
        have hrb := sameTy_eq hrb
        obtain ⟨ol, s1, h1, h2⟩ := run_bind_inv h0
        obtain ⟨lv, s2, h3, h4⟩ := run_bind_inv h2
        obtain ⟨rfl, rfl⟩ := need_inv h3
        obtain ⟨ro, h5, rfl⟩ := run_map_inv h4
        unfold shortCircuit at h5
        rw [run_bind, fresh_run] at h5
        simp only at h5
        obtain ⟨⟨u, rb⟩, s6, h6, h7⟩ := run_bind_inv h5
        obtain ⟨s7, h8, hbody, hs6⟩ := collect_inv h6
        obtain ⟨ro', s8, h9, h10⟩ := run_bind_inv h8
        have hs7 := emit_inv h10
        obtain ⟨orr, s9, h11, h12⟩ := run_bind_inv h9
        obtain ⟨rfl, rfl⟩ := need_inv h12
        obtain ⟨cl, gl, -⟩ := ih 0 Γ l ctx s (some lv) s1 hfl h1 hg
        have hg1 : s1.ghost = false := gl.ghost.trans hg
        obtain ⟨cr, gr, -⟩ := ih 0 Γ r ctx _ (some ro') s9 hfr h11 hg1
        subst hs7 hs6
        simp only at hbody
        -- the code of the right operand, then the move into the result slot
        have hrb' : rb = cr ++ [.mov s1.locals.size ro'] := by
          rw [hbody, Array.toList_push, gr.code]; rfl
        subst hrb'
        have hgr := gr
        obtain ⟨-, grs, grv, grsl, grg, grl⟩ := hgr
        simp only [Array.size_push] at grs
        -- the code: the left operand, then one branch
        have key : ∀ (X : Inst) (s10 : St), s10.code = s1.code.push X →
            s10.locals = s9.locals → s10.vars = s9.vars → s10.varSlots = s9.varSlots →
            s10.ghost = s9.ghost → s10.labels = s9.labels → Grew s s10 (cl ++ [X]) := by
          intro X s10 e1 e2 e3 e4 e5 e6
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [e1]; simp only [Array.toList_push, gl.code, List.append_assoc]
          · rw [e2]; have := gl.size; omega
          · rw [e3, grv, gl.vars]
          · rw [e4, grsl, gl.varSlots]
          · rw [e5, grg, gl.ghost]
          · rw [e6, grl, gl.labels]
        rcases hsc with rfl | rfl
        · -- `l && r`
          simp only [show (Core.BinOp.and == .and) = true from rfl, ↓reduceIte] at h7
          obtain ⟨u2, s10, h13, h14⟩ := run_bind_inv h7
          have hs10 := emit_inv h13
          obtain ⟨rfl, rfl⟩ := pure_inv h14
          refine ⟨_, key (.ite lv (cr ++ [.mov s1.locals.size ro']) [.mov s1.locals.size .false_])
            _ (by rw [hs10]) (by rw [hs10]) (by rw [hs10]) (by rw [hs10]) (by rw [hs10])
            (by rw [hs10]), fun ρ σ hi => ?_⟩
          have hsz : s1.locals.size < s10.locals.size := by
            rw [hs10]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) grs
          cases n with
          | zero => exact ⟨fun v ρ' he => by simp [eval_zero] at he, fun he => by simp [eval_zero] at he⟩
          | succ n =>
          obtain ⟨cl', gl', kl⟩ := ih n Γ l ctx s (some lv) s1 hfl h1 hg
          rw [Grew.cs_eq gl' gl] at kl
          obtain ⟨cr', gr', kr⟩ := ih n Γ r ctx _ (some ro') s9 hfr h11 hg1
          rw [Grew.cs_eq gr' gr] at kr
          refine ⟨fun v ρ' he => ?_, fun he => ?_⟩
          · simp only [Kernel.CoreSem.eval] at he
            obtain ⟨⟨vl, ρ1⟩, hel, hm⟩ := R_bind_ok he
            obtain ⟨henv1, σ1, hr1, ⟨hv1, hbl, ho1⟩, hs1⟩ := (kl ρ σ hi).1 vl ρ1 hel
            rw [hlb] at hv1
            cases vl <;> simp only [VRel] at hv1
            rename_i b
            cases b
            · dsimp only at hm
              simp only [Kernel.CoreSem.pure_ok] at hm
              injection hm with hm; injection hm with e1 e2; subst e1 e2
              refine ⟨henv1, _, reach_seq hr1 (reach_ite ho1 ?_), ⟨by rw [htb]; trivial,
                hsz, opnd_set_self _ _ _⟩, hs1.trans (Same.set gl.size)⟩
              simp only [fv, Bool.toNat_false, ne_eq, not_true_eq_false, ↓reduceIte,
                List.append_nil]
              exact reach_mov rfl reach_nil
            · dsimp only at hm
              obtain ⟨⟨vr, ρ2⟩, her, hm2⟩ := R_bind_ok hm
              have hi1 := (hi.env henv1).mono gl.vars gl.size hs1
              obtain ⟨henv2, σ2, hr2, ⟨hv2, hbr, ho2⟩, hs2⟩ := (kr ρ1 σ1 (hi1.mono rfl (by simp) (Same.refl _ _))).1 vr ρ2 her
              rw [hrb] at hv2
              cases vr <;> simp only [VRel] at hv2
              rename_i c
              simp only [Kernel.CoreSem.pure_ok] at hm2
              injection hm2 with hm2; injection hm2 with e1 e2; subst e1 e2
              refine ⟨SameEnv.restore henv1 henv2, σ2.set s1.locals.size (fv (.bool c)), reach_seq hr1 (reach_ite ho1 ?_),
                ⟨by rw [htb]; trivial, hsz, opnd_set_self _ _ _⟩, ?_⟩
              · simp only [fv, Bool.toNat_true, ne_eq, Nat.one_ne_zero, not_false_eq_true,
                  ↓reduceIte, List.append_nil]
                exact reach_seq hr2 (reach_mov ho2 reach_nil)
              · exact (hs1.trans ((hs2.mono (by simp; have := gl.size; omega)))).trans
                  (Same.set gl.size)
          · simp only [Kernel.CoreSem.eval] at he
            rcases R_bind_trap he with hel | ⟨⟨vl, ρ1⟩, hel, hm⟩
            · obtain ⟨rr, σ1, hr1⟩ := (kl ρ σ hi).2 hel
              exact ⟨rr, σ1, reach_stop hr1 trivial⟩
            obtain ⟨henv1, σ1, hr1, ⟨hv1, hbl, ho1⟩, hs1⟩ := (kl ρ σ hi).1 vl ρ1 hel
            rw [hlb] at hv1
            cases vl <;> simp only [VRel] at hv1
            rename_i b
            cases b
            · dsimp only at hm; simp only [Kernel.CoreSem.pure_ok] at hm; cases hm
            · dsimp only at hm
              have hi1 := (hi.env henv1).mono gl.vars gl.size hs1
              rcases R_bind_trap hm with her | ⟨⟨vr, ρ2⟩, her, hm2⟩
              · obtain ⟨rr, σ2, hr2⟩ := (kr ρ1 σ1 (hi1.mono rfl (by simp) (Same.refl _ _))).2 her
                refine ⟨rr, σ2, reach_seq hr1 (reach_ite ho1 ?_)⟩
                simp only [fv, Bool.toNat_true, ne_eq, Nat.one_ne_zero, not_false_eq_true,
                  ↓reduceIte, List.append_nil]
                exact reach_stop hr2 trivial
              · cases vr <;> simp at hm2
        · -- `l || r`
          simp only [show (Core.BinOp.or == .and) = false from rfl, Bool.false_eq_true,
            ↓reduceIte] at h7
          obtain ⟨u2, s10, h13, h14⟩ := run_bind_inv h7
          have hs10 := emit_inv h13
          obtain ⟨rfl, rfl⟩ := pure_inv h14
          refine ⟨_, key (.ite lv [.mov s1.locals.size .true_] (cr ++ [.mov s1.locals.size ro']))
            _ (by rw [hs10]) (by rw [hs10]) (by rw [hs10]) (by rw [hs10]) (by rw [hs10])
            (by rw [hs10]), fun ρ σ hi => ?_⟩
          have hsz : s1.locals.size < s10.locals.size := by
            rw [hs10]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) grs
          cases n with
          | zero => exact ⟨fun v ρ' he => by simp [eval_zero] at he, fun he => by simp [eval_zero] at he⟩
          | succ n =>
          obtain ⟨cl', gl', kl⟩ := ih n Γ l ctx s (some lv) s1 hfl h1 hg
          rw [Grew.cs_eq gl' gl] at kl
          obtain ⟨cr', gr', kr⟩ := ih n Γ r ctx _ (some ro') s9 hfr h11 hg1
          rw [Grew.cs_eq gr' gr] at kr
          refine ⟨fun v ρ' he => ?_, fun he => ?_⟩
          · simp only [Kernel.CoreSem.eval] at he
            obtain ⟨⟨vl, ρ1⟩, hel, hm⟩ := R_bind_ok he
            obtain ⟨henv1, σ1, hr1, ⟨hv1, hbl, ho1⟩, hs1⟩ := (kl ρ σ hi).1 vl ρ1 hel
            rw [hlb] at hv1
            cases vl <;> simp only [VRel] at hv1
            rename_i b
            cases b
            · dsimp only at hm
              obtain ⟨⟨vr, ρ2⟩, her, hm2⟩ := R_bind_ok hm
              have hi1 := (hi.env henv1).mono gl.vars gl.size hs1
              obtain ⟨henv2, σ2, hr2, ⟨hv2, hbr, ho2⟩, hs2⟩ :=
                (kr ρ1 σ1 (hi1.mono rfl (by simp) (Same.refl _ _))).1 vr ρ2 her
              rw [hrb] at hv2
              cases vr <;> simp only [VRel] at hv2
              rename_i c
              simp only [Kernel.CoreSem.pure_ok] at hm2
              injection hm2 with hm2; injection hm2 with e1 e2; subst e1 e2
              refine ⟨SameEnv.restore henv1 henv2, σ2.set s1.locals.size (fv (.bool c)),
                reach_seq hr1 (reach_ite ho1 ?_), ⟨by rw [htb]; trivial, hsz, opnd_set_self _ _ _⟩, ?_⟩
              · simp only [fv, Bool.toNat_false, ne_eq, not_true_eq_false, ↓reduceIte,
                  List.append_nil]
                exact reach_seq hr2 (reach_mov ho2 reach_nil)
              · exact (hs1.trans ((hs2.mono (by simp; have := gl.size; omega)))).trans
                  (Same.set gl.size)
            · dsimp only at hm
              simp only [Kernel.CoreSem.pure_ok] at hm
              injection hm with hm; injection hm with e1 e2; subst e1 e2
              refine ⟨henv1, _, reach_seq hr1 (reach_ite ho1 ?_), ⟨by rw [htb]; trivial,
                hsz, opnd_set_self _ _ _⟩, hs1.trans (Same.set gl.size)⟩
              simp only [fv, Bool.toNat_true, ne_eq, Nat.one_ne_zero, not_false_eq_true,
                ↓reduceIte, List.append_nil]
              exact reach_mov rfl reach_nil
          · simp only [Kernel.CoreSem.eval] at he
            rcases R_bind_trap he with hel | ⟨⟨vl, ρ1⟩, hel, hm⟩
            · obtain ⟨rr, σ1, hr1⟩ := (kl ρ σ hi).2 hel
              exact ⟨rr, σ1, reach_stop hr1 trivial⟩
            obtain ⟨henv1, σ1, hr1, ⟨hv1, hbl, ho1⟩, hs1⟩ := (kl ρ σ hi).1 vl ρ1 hel
            rw [hlb] at hv1
            cases vl <;> simp only [VRel] at hv1
            rename_i b
            cases b
            · dsimp only at hm
              have hi1 := (hi.env henv1).mono gl.vars gl.size hs1
              rcases R_bind_trap hm with her | ⟨⟨vr, ρ2⟩, her, hm2⟩
              · obtain ⟨rr, σ2, hr2⟩ := (kr ρ1 σ1 (hi1.mono rfl (by simp) (Same.refl _ _))).2 her
                refine ⟨rr, σ2, reach_seq hr1 (reach_ite ho1 ?_)⟩
                simp only [fv, Bool.toNat_false, ne_eq, not_true_eq_false, ↓reduceIte,
                  List.append_nil]
                exact reach_stop hr2 trivial
              · cases vr <;> simp at hm2
            · dsimp only at hm; simp only [Kernel.CoreSem.pure_ok] at hm; cases hm
      · simp only [hsc, ↓reduceIte] at h
        obtain ⟨hc, h0⟩ := unless_inv h
        clear h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨⟨hu, hsl⟩, hrl⟩, htr⟩ := hc
        have hrl := sameTy_eq hrl
        have htr := sameTy_eq htr
        obtain ⟨ol, s1, h1, h2⟩ := run_bind_inv h0
        obtain ⟨lv, s2, h3, h4⟩ := run_bind_inv h2
        obtain ⟨rfl, rfl⟩ := need_inv h3
        have hsplit : ∃ lv' s3, (∃ cs, Grew s1 s3 cs ∧ (Below s1.locals.size lv →
            Below s3.locals.size lv' ∧ ∀ (call : Oracle) (σ : State) (x : Nat),
              opnd σ lv = some x → ∃ σ', Reach call cs σ (.next σ') ∧ opnd σ' lv' = some x ∧
                Same s1.locals.size σ σ')) ∧
            (((Ref.lowerE p F Γ r >>= fun o => need o >>= fun rv => wOfTy l.ty >>= fun w =>
              binScheme op w lv' rv >>= fun res => pure (some res)).run ctx).run s3 =
              .ok (o, s')) := by
          by_cases hp : pureE r = true
          · simp only [hp, ↓reduceIte] at h4
            obtain ⟨lv', s3, h5, h6⟩ := run_bind_inv h4
            obtain ⟨rfl, rfl⟩ := pure_inv h5
            exact ⟨lv, s1, ⟨[], Grew.refl _, fun hb => ⟨hb, fun _ σ x hx =>
              ⟨σ, reach_nil, hx, Same.refl _ _⟩⟩⟩, h6⟩
          · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h4
            obtain ⟨lv', s3, h5, h6⟩ := run_bind_inv h4
            exact ⟨lv', s3, stabilize_spec h5, h6⟩
        obtain ⟨lv', s3, ⟨cst, gst, kst⟩, h6⟩ := hsplit
        obtain ⟨orr, s4, h7, h8⟩ := run_bind_inv h6
        obtain ⟨rv, s5, h9, h10⟩ := run_bind_inv h8
        obtain ⟨rfl, rfl⟩ := need_inv h9
        obtain ⟨w, s6, h11, h12⟩ := run_bind_inv h10
        obtain ⟨hw, rfl⟩ := wOfTy_inv h11
        obtain ⟨res, s7, h13, h14⟩ := run_bind_inv h12
        obtain ⟨rfl, rfl⟩ := pure_inv h14
        obtain ⟨cl, gl, -⟩ := ih 0 Γ l ctx s (some lv) s1 hfl h1 hg
        have hg3 : s3.ghost = false := gst.ghost.trans (gl.ghost.trans hg)
        obtain ⟨cr, gr, -⟩ := ih 0 Γ r ctx s3 (some rv) s4 hfr h7 hg3
        have hg4 : s4.ghost = false := gr.ghost.trans hg3
        obtain ⟨res', s8, hb1, cb, gb, bb, kb⟩ := binScheme_sound op hu l.ty w hw lv' rv ctx s4 hg4
        obtain ⟨rfl, rfl⟩ := run_det h13 hb1
        have gall := ((gl.trans gst).trans gr).trans gb
        rw [List.append_assoc, List.append_assoc] at gall
        refine ⟨cl ++ (cst ++ (cr ++ cb)), gall,
          fun ρ σ hi => ⟨fun v ρ' he => ?_, fun he => ?_⟩⟩
        · cases n with
          | zero => simp [eval_zero] at he
          | succ n =>
            obtain ⟨cl', gl', kl⟩ := ih n Γ l ctx s (some lv) s1 hfl h1 hg
            rw [Grew.cs_eq gl' gl] at kl
            obtain ⟨cr', gr', kr⟩ := ih n Γ r ctx s3 (some rv) s4 hfr h7 hg3
            rw [Grew.cs_eq gr' gr] at kr
            rw [eval_binary n p ρ t pos op l r hsc] at he
            obtain ⟨⟨x, ρ1⟩, hel, he2⟩ := R_bind_ok he
            obtain ⟨⟨y, ρ2⟩, her, he3⟩ := R_bind_ok he2
            obtain ⟨v1, hb, he4⟩ := R_bind_ok he3
            simp only [Kernel.CoreSem.pure_ok] at he4
            injection he4 with he4; injection he4 with e1 e2; subst e1 e2
            obtain ⟨henv1, σ1, hr1, ⟨hv1, hbl, ho1⟩, hs1⟩ := (kl ρ σ hi).1 x ρ1 hel
            obtain ⟨hb3, kst'⟩ := kst hbl
            obtain ⟨σ2, hr2, ho2, hs2⟩ := kst' call σ1 (fv x) ho1
            have hi2 : Inv Γ ρ1 s3 σ2 :=
              ((hi.env henv1).mono gl.vars gl.size hs1).mono gst.vars gst.size hs2
            obtain ⟨henv2, σ3, hr3, ⟨hv3, hbr, ho3⟩, hs3⟩ := (kr ρ1 σ2 hi2).1 y ρ2 her
            rw [hrl] at hv3
            have ho2' : opnd σ3 lv' = some (fv x) := by rw [opnd_same hb3 hs3]; exact ho2
            obtain ⟨σ4, hr4, ho4, hs4⟩ := ((kb call σ3 x y hv1 hv3 (hb3.mono gr.size) hbr ho2' ho3).1
              v1 hb)
            refine ⟨henv1.trans henv2, σ4, reach_seq hr1 (reach_seq hr2 (reach_seq hr3 hr4)), ?_, ?_⟩
            · rw [htr]
              exact ⟨evalBin_vrel op l.ty x y v1 hv1 hv3 hb, bb, ho4⟩
            · exact ((hs1.trans (hs2.mono gl.size)).trans (hs3.mono (Nat.le_trans gl.size gst.size))).trans
                (hs4.mono (Nat.le_trans (Nat.le_trans gl.size gst.size) gr.size))
        · cases n with
          | zero => simp [eval_zero] at he
          | succ n =>
            obtain ⟨cl', gl', kl⟩ := ih n Γ l ctx s (some lv) s1 hfl h1 hg
            rw [Grew.cs_eq gl' gl] at kl
            obtain ⟨cr', gr', kr⟩ := ih n Γ r ctx s3 (some rv) s4 hfr h7 hg3
            rw [Grew.cs_eq gr' gr] at kr
            rw [eval_binary n p ρ t pos op l r hsc] at he
            rcases R_bind_trap he with hel | ⟨⟨x, ρ1⟩, hel, he2⟩
            · obtain ⟨rr, σ1, hr1⟩ := (kl ρ σ hi).2 hel
              exact ⟨rr, σ1, reach_stop hr1 trivial⟩
            obtain ⟨henv1, σ1, hr1, ⟨hv1, hbl, ho1⟩, hs1⟩ := (kl ρ σ hi).1 x ρ1 hel
            obtain ⟨hb3, kst'⟩ := kst hbl
            obtain ⟨σ2, hr2, ho2, hs2⟩ := kst' call σ1 (fv x) ho1
            have hi2 : Inv Γ ρ1 s3 σ2 :=
              ((hi.env henv1).mono gl.vars gl.size hs1).mono gst.vars gst.size hs2
            rcases R_bind_trap he2 with her | ⟨⟨y, ρ2⟩, her, he3⟩
            · obtain ⟨rr, σ3, hr3⟩ := (kr ρ1 σ2 hi2).2 her
              exact ⟨rr, σ3, reach_seq hr1 (reach_seq hr2 (reach_stop hr3 trivial))⟩
            obtain ⟨henv2, σ3, hr3, ⟨hv3, hbr, ho3⟩, hs3⟩ := (kr ρ1 σ2 hi2).1 y ρ2 her
            rw [hrl] at hv3
            have ho2' : opnd σ3 lv' = some (fv x) := by rw [opnd_same hb3 hs3]; exact ho2
            rcases R_bind_trap he3 with hb | ⟨v1, hb, he4⟩
            · obtain ⟨σ4, hr4⟩ := (kb call σ3 x y hv1 hv3 (hb3.mono gr.size) hbr ho2' ho3).2 hb
              exact ⟨_, σ4, reach_seq hr1 (reach_seq hr2 (reach_seq hr3 hr4))⟩
            · simp only [Kernel.CoreSem.pure_ok] at he4; cases he4
    | ite t c th el =>
      simp only [Frag1, Bool.and_eq_true] at hf
      obtain ⟨⟨hfc, hft⟩, hfe⟩ := hf
      cases c with
      | boolLit ct b =>
        -- a literal condition: only the arm it picks is lowered (as `Lower.scalar` does)
        simp only [Ref.lowerE] at h
        obtain ⟨hc, h0⟩ := unless_inv h
        clear h
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨⟨-, htt⟩, het⟩, -⟩ := hc
        have htt := sameTy_eq htt
        have het := sameTy_eq het
        have key : ∀ (a : Core.Expr), Frag1 a = true → a.ty = t →
            ((Ref.lowerE p F Γ a).run ctx).run s = .ok (o, s') →
            (∀ m ρ, Kernel.CoreSem.eval (m + 1) p ρ (.ite t (.boolLit ct b) th el) =
              (Kernel.CoreSem.eval m p ρ a >>= fun (r, ρ2) =>
                pure (r, Kernel.CoreSem.restore ρ ρ2))) →
            PureOk p call n Γ (.ite t (.boolLit ct b) th el) s o s' := by
          intro a hfa hat h0 heq
          obtain ⟨ca, ga, -⟩ := ih 0 Γ a ctx s o s' hfa h0 hg
          refine ⟨ca, ga, fun ρ σ hi => ?_⟩
          cases n with
          | zero => exact ⟨fun v ρ' he => by simp [eval_zero] at he, fun he => by simp [eval_zero] at he⟩
          | succ n =>
          obtain ⟨ca', ga', ka⟩ := ih n Γ a ctx s o s' hfa h0 hg
          rw [Grew.cs_eq ga' ga] at ka
          rw [heq] at ⊢
          refine ⟨fun v ρ' he => ?_, fun he => ?_⟩
          · obtain ⟨⟨r, ρ2⟩, hea, hm⟩ := R_bind_ok he
            simp only [Kernel.CoreSem.pure_ok] at hm
            injection hm with hm; injection hm with e1 e2; subst e1 e2
            obtain ⟨henv, σ1, hr1, hres, hs1⟩ := (ka ρ σ hi).1 r ρ2 hea
            refine ⟨SameEnv.restore (SameEnv.refl ρ) henv, σ1, hr1, ?_, hs1⟩
            show ResOk t o r σ1 s'.locals.size
            rw [← hat]; exact hres
          · rcases R_bind_trap he with hea | ⟨⟨r, ρ2⟩, hea, hm⟩
            · exact (ka ρ σ hi).2 hea
            · simp only [Kernel.CoreSem.pure_ok] at hm; cases hm
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at h0
          refine key el hfe het h0 (fun m ρ => ?_)
          cases m with
          | zero => simp [Kernel.CoreSem.eval]
          | succ m => simp only [Kernel.CoreSem.eval]; rfl
        · simp only [↓reduceIte] at h0
          refine key th hft htt h0 (fun m ρ => ?_)
          cases m with
          | zero => simp [Kernel.CoreSem.eval]
          | succ m => simp only [Kernel.CoreSem.eval]; rfl
      | _ =>
        first
          | (exfalso; simp [Frag1] at hfc; done)
          | (simp only [Ref.lowerE] at h
             obtain ⟨hc, h0⟩ := unless_inv h
             clear h
             simp only [Bool.and_eq_true] at hc
             obtain ⟨⟨⟨hcb, htt⟩, het⟩, -⟩ := hc
             have hcb := sameTy_eq hcb
             have htt := sameTy_eq htt
             have het := sameTy_eq het
             cases hu : t.isUnit
             · exact ite_value p call F ih n Γ t _ th el hfc hft hfe hcb htt het hu ctx s o s' hg h0
             · exact ite_unit p call F ih n Γ t _ th el hfc hft hfe hcb htt het hu ctx s o s' hg h0)
    | _ => simp [Frag1] at hf

end Clever.Flow.LowerSound
