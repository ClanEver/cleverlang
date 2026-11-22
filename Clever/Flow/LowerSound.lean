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

end Clever.Flow.LowerSound
