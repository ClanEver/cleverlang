import Clever.Backend.WasmPasses.Stackify
import Clever.Backend.WasmProofs.Base

/-!
# Clever.Backend.WasmProofs.Stackify — stackification is sound

`stackify_fref`: replacing a function's body by `WasmDirect.stackify w body` refines it
(`FRef`, `Clever/Backend/WasmProofs/Base.lean`) for every window `w`.

The three passes of `Clever/Backend/WasmPasses/Stackify.lean`:

* **Forwarding** (`stkScan`) is an exact equivalence: `X := E; local.set t` is stack-neutral,
  and commutes with every straight-line instruction `j` of `Q` that does not mention `t`,
  writes no local `E` reads and (if `E` loads) writes no memory (`commute1`), because a pure
  expression's value is a function of the locals it reads and the memory (`evalE`). Then
  `local.set t; local.get t` is `local.tee t`. `Q` never pops below its start, so it cannot
  fail where `E` would have trapped first.
* **Dead tees** (`dropDeadTees`): configurations that agree outside the never-read locals
  (`Agree`) stay so; a function's result only looks at the stack, the memory and the globals.
* **Tees** (`teeL`) is an exact equivalence.
-/

namespace Clever.Backend.Wasm

open Clever.Backend.WasmDirect

/-! ## Small facts -/

theorem Cfg.eta (c : Cfg) : ({ c with stack := c.stack } : Cfg) = c := rfl

@[simp] theorem Cfg.setLocal_stack (c : Cfg) (t v : Nat) : (c.setLocal t v).stack = c.stack := rfl
@[simp] theorem Cfg.setLocal_mem (c : Cfg) (t v : Nat) : (c.setLocal t v).mem = c.mem := rfl
@[simp] theorem Cfg.setLocal_globals (c : Cfg) (t v : Nat) : (c.setLocal t v).globals = c.globals := rfl
@[simp] theorem Cfg.push_stack (c : Cfg) (v : Nat) : (c.push v).stack = v :: c.stack := rfl
@[simp] theorem Cfg.push_locals (c : Cfg) (v : Nat) : (c.push v).locals = c.locals := rfl
@[simp] theorem Cfg.push_mem (c : Cfg) (v : Nat) : (c.push v).mem = c.mem := rfl

theorem popN_len : ∀ (n : Nat) (st : List Nat), n ≤ st.length →
    ∃ args r, popN n st = some (args, r) ∧ r.length = st.length - n ∧
      ∀ s, popN n (st ++ s) = some (args, r ++ s)
  | 0, st, _ => ⟨[], st, rfl, by simp, fun _ => rfl⟩
  | n + 1, st, h => by
    obtain ⟨args, r, h1, h2, h3⟩ := popN_len n st (by omega)
    cases r with
    | nil => simp at h2; omega
    | cons v r' =>
      refine ⟨v :: args, r', by simp [popN, h1], by simp at h2 ⊢; omega, fun s => ?_⟩
      simp [popN, h3]

theorem execI_eq_step {i : Instr} (h : i.isStraight = true) (C : Ctx) (n : Nat) (c : Cfg) :
    execI C n i c = step C i c := by
  cases i <;> simp [Instr.isStraight] at h <;> simp only [execI]

theorem isExpr_straight {i : Instr} (h : i.isExpr = true) : i.isStraight = true := by
  cases i <;> simp_all [Instr.isExpr, Instr.isStraight]

/-! ## Pure expressions -/

/-- One expression instruction on a value stack; `none` is a trap. -/
def stepE (L : Nat → Nat) (m : Mem) (i : Instr) (st : List Nat) : Option (List Nat) :=
  match i with
  | .const t k => some (k % 2 ^ t.bits :: st)
  | .get x => some (L x :: st)
  | .num op =>
    match popN op.arity st with
    | some (args, s) =>
      match op.eval args with
      | some v => some (v :: s)
      | none => none
    | none => none
  | .load k off =>
    match st with
    | a :: s =>
      if a % 2 ^ 32 + off + k.bytes ≤ m.size then
        let raw := m.read (a % 2 ^ 32 + off) k.bytes
        some ((if k.signed then ofInt k.vt.bits (sval (8 * k.bytes) raw) else raw) :: s)
      else none
    | [] => none
  | _ => none

/-- A pure expression on a value stack; `none` is a trap. -/
def evalE (L : Nat → Nat) (m : Mem) : List Instr → List Nat → Option (List Nat)
  | [], st => some st
  | i :: is, st =>
    match stepE L m i st with
    | some st' => evalE L m is st'
    | none => none

theorem stepE_exec {C : Ctx} {i : Instr} (hi : i.isExpr = true) {st s : List Nat} {c : Cfg}
    (hp : i.effect.1 ≤ st.length) (hc : c.stack = st ++ s) :
    step C i c = (match stepE c.locals c.mem i st with
      | some st' => .next { c with stack := st' ++ s }
      | none => .trap) ∧
    ∀ st', stepE c.locals c.mem i st = some st' → st'.length = st.length - i.effect.1 + 1 := by
  cases i with
  | const t k =>
    refine ⟨?_, ?_⟩
    · simp only [step, stepE, Cfg.push, hc]; rfl
    · intro st' h; simp [stepE] at h; subst h; simp [Instr.effect]
  | get x =>
    refine ⟨?_, ?_⟩
    · simp only [step, stepE, Cfg.push, hc]; rfl
    · intro st' h; simp [stepE] at h; subst h; simp [Instr.effect]
  | num op =>
    simp only [Instr.effect] at hp
    obtain ⟨args, r, h1, h2, h3⟩ := popN_len op.arity st hp
    refine ⟨?_, ?_⟩
    · simp only [step, stepE, hc, h3, h1]
      cases op.eval args <;> rfl
    · intro st' h
      simp only [stepE, h1] at h
      cases he : op.eval args with
      | none => rw [he] at h; simp at h
      | some v => rw [he] at h; simp at h; subst h; simp [Instr.effect, h2]
  | load k off =>
    simp only [Instr.effect] at hp
    cases st with
    | nil => simp at hp
    | cons a st0 =>
      refine ⟨?_, ?_⟩
      · simp only [step, stepE, hc, List.cons_append]
        split <;> rfl
      · intro st' h
        simp only [stepE] at h
        split at h
        · simp at h; subst h; simp [Instr.effect]
        · simp at h
  | _ => simp [Instr.isExpr] at hi

theorem pure_exec {C : Ctx} {n : Nat} : ∀ (e : List Instr) (h : Nat) (st s : List Nat) (c : Cfg),
    isPureExpr h e = true → st.length = h → c.stack = st ++ s →
    execL C n e c = match evalE c.locals c.mem e st with
      | some st' => .next { c with stack := st' ++ s }
      | none => .trap
  | [], h, st, s, c, _, _, hc => by
    simp only [execL_nil, evalE, ← hc]
  | i :: is, h, st, s, c, he, hl, hc => by
    simp only [isPureExpr, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨hx, hp⟩, hr⟩ := he
    obtain ⟨h1, h2⟩ := stepE_exec (C := C) hx (by omega) hc
    rw [execL_cons, execI_eq_step (isExpr_straight hx), h1]
    simp only [evalE]
    cases hs : stepE c.locals c.mem i st with
    | none => rfl
    | some st' =>
      simp only [Out.bind_next]
      exact pure_exec is _ st' s _ hr (by rw [h2 st' hs, hl]) rfl

theorem evalE_len : ∀ (e : List Instr) (h : Nat) (L : Nat → Nat) (m : Mem) (st st' : List Nat),
    isPureExpr h e = true → st.length = h → evalE L m e st = some st' → st'.length = 1
  | [], h, L, m, st, st', he, hl, hv => by
    simp [isPureExpr] at he; simp [evalE] at hv; subst hv; omega
  | i :: is, h, L, m, st, st', he, hl, hv => by
    simp only [isPureExpr, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨hx, hp⟩, hr⟩ := he
    simp only [evalE] at hv
    cases hs : stepE L m i st with
    | none => rw [hs] at hv; simp at hv
    | some st1 =>
      rw [hs] at hv
      -- the length of one step, through `stepE_exec` on a dummy configuration
      have hlen := (stepE_exec (C := ⟨fun _ _ _ _ => .err, fun _ => (0, 0)⟩) hx (by omega)
        (c := { stack := st ++ [], locals := L, globals := fun _ => 0, mem := m }) rfl).2 st1 hs
      exact evalE_len is _ L m st1 st' hr (by rw [hlen, hl]) hv

theorem evalE_congr : ∀ (e : List Instr) (L L' : Nat → Nat) (m m' : Mem) (st : List Nat),
    (∀ x, (∃ i ∈ e, i.reads? = some x) → L x = L' x) →
    (e.any Instr.isLoad = true → m = m') →
    evalE L m e st = evalE L' m' e st
  | [], _, _, _, _, _, _, _ => rfl
  | i :: is, L, L', m, m', st, hL, hm => by
    have hstep : stepE L m i st = stepE L' m' i st := by
      cases i with
      | get x => simp only [stepE, hL x ⟨.get x, List.mem_cons_self, rfl⟩]
      | load k off =>
        have : m = m' := hm (by simp [Instr.isLoad])
        subst this; rfl
      | _ => rfl
    simp only [evalE, hstep]
    cases stepE L' m' i st with
    | none => rfl
    | some st' =>
      exact evalE_congr is L L' m m' st'
        (fun x ⟨j, hj, hr⟩ => hL x ⟨j, List.mem_cons_of_mem _ hj, hr⟩)
        (fun h => hm (by simp [List.any_cons, h]))

/-! ## Straight-line instructions -/

/-- `step` on a configuration whose local `t` was set, when `i` does not mention `t`. -/
def Out.mapCfg (f : Cfg → Cfg) : Out → Out
  | .next c => .next (f c)
  | .br d c => .br d (f c)
  | .ret c => .ret (f c)
  | o => o

theorem setLocal_comm (c : Cfg) {i t : Nat} (h : i ≠ t) (v w : Nat) :
    (c.setLocal i w).setLocal t v = (c.setLocal t v).setLocal i w := by
  simp only [Cfg.setLocal]
  congr 1
  funext j
  by_cases h1 : j = i <;> by_cases h2 : j = t <;> simp_all

theorem step_setLocal (C : Ctx) {i : Instr} {t : Nat} (hs : i.isStraight = true)
    (ht : i.local? ≠ some t) (c : Cfg) (v : Nat) :
    step C i (c.setLocal t v) = (step C i c).mapCfg (·.setLocal t v) := by
  cases i with
  | const _ _ => rfl
  | num op =>
    simp only [step, Cfg.setLocal_stack]
    cases popN op.arity c.stack with
    | none => rfl
    | some r => obtain ⟨args, s⟩ := r; simp only; cases op.eval args <;> rfl
  | select _ =>
    simp only [step, Cfg.setLocal_stack]
    split <;> rfl
  | drop => simp only [step, Cfg.setLocal_stack]; split <;> rfl
  | get x =>
    have hx : x ≠ t := fun h => ht (by simp [Instr.local?, h])
    simp only [step, Out.mapCfg, Cfg.push, Cfg.setLocal, hx, ↓reduceIte]
  | set x =>
    have hx : x ≠ t := fun h => ht (by simp [Instr.local?, h])
    simp only [step, Cfg.setLocal_stack]
    cases c.stack with
    | nil => rfl
    | cons w s => simp only [Out.mapCfg]; congr 1; exact (setLocal_comm { c with stack := s } hx v w).symm
  | tee x =>
    have hx : x ≠ t := fun h => ht (by simp [Instr.local?, h])
    simp only [step, Cfg.setLocal_stack]
    cases c.stack with
    | nil => rfl
    | cons w s => simp only [Out.mapCfg]; congr 1; exact (setLocal_comm c hx v w).symm
  | gget _ => rfl
  | gset _ => simp only [step, Cfg.setLocal_stack]; split <;> rfl
  | load k off =>
    simp only [step, Cfg.setLocal_stack, Cfg.setLocal_mem]
    split <;> (try split) <;> simp_all [Out.mapCfg, Cfg.setLocal]
  | store k off =>
    simp only [step, Cfg.setLocal_stack, Cfg.setLocal_mem]
    split <;> (try split) <;> simp_all [Out.mapCfg, Cfg.setLocal]
  | memCopy =>
    simp only [step, Cfg.setLocal_stack, Cfg.setLocal_mem]
    split <;> (try split) <;> simp_all [Out.mapCfg, Cfg.setLocal]
  | memFill =>
    simp only [step, Cfg.setLocal_stack, Cfg.setLocal_mem]
    split <;> (try split) <;> simp_all [Out.mapCfg, Cfg.setLocal]
  | memSize => rfl
  | memGrow =>
    simp only [step, Cfg.setLocal_stack, Cfg.setLocal_mem]
    cases c.stack with
    | nil => rfl
    | cons k s =>
      simp only
      split <;> rename_i hc <;> simp only [hc, ↓reduceIte, Out.mapCfg] <;> rfl
  | _ => simp [Instr.isStraight] at hs

/-- A straight-line instruction with enough operands traps or falls through; it changes
only the local it writes, the memory only if it writes memory, and the height by its
effect. -/
theorem step_straight (C : Ctx) {i : Instr} (hs : i.isStraight = true) (c : Cfg)
    (hp : i.effect.1 ≤ c.stack.length) :
    step C i c = .trap ∨ ∃ c', step C i c = .next c' ∧
      c'.stack.length = c.stack.length - i.effect.1 + i.effect.2 ∧
      (∀ x, i.writes? ≠ some x → c'.locals x = c.locals x) ∧
      (i.writesMem = false → c'.mem = c.mem) := by
  obtain ⟨st, L, g, m⟩ := c
  cases i with
  | const _ _ => exact .inr ⟨_, rfl, by simp [Instr.effect], fun _ _ => rfl, fun _ => rfl⟩
  | get _ => exact .inr ⟨_, rfl, by simp [Instr.effect], fun _ _ => rfl, fun _ => rfl⟩
  | gget _ => exact .inr ⟨_, rfl, by simp [Instr.effect], fun _ _ => rfl, fun _ => rfl⟩
  | memSize => exact .inr ⟨_, rfl, by simp [Instr.effect], fun _ _ => rfl, fun _ => rfl⟩
  | num op =>
    simp only [Instr.effect] at hp
    obtain ⟨args, r, h1, h2, _⟩ := popN_len op.arity st hp
    simp only [step, h1]
    cases op.eval args with
    | none => exact .inl rfl
    | some v => exact .inr ⟨_, rfl, by simp [Instr.effect, h2] <;> omega, fun _ _ => rfl, fun _ => rfl⟩
  | select _ =>
    simp only [Instr.effect] at hp
    match st, hp with
    | k :: b :: a :: s, _ =>
      exact .inr ⟨_, rfl, by simp [Instr.effect], fun _ _ => rfl, fun _ => rfl⟩
  | drop =>
    simp only [Instr.effect] at hp
    match st, hp with
    | _ :: s, _ => exact .inr ⟨_, rfl, by simp [Instr.effect], fun _ _ => rfl, fun _ => rfl⟩
  | set x =>
    simp only [Instr.effect] at hp
    match st, hp with
    | w :: s, _ =>
      refine .inr ⟨_, rfl, by simp [Instr.effect, Cfg.setLocal], fun y hy => ?_, fun _ => rfl⟩
      have : y ≠ x := fun h => hy (by simp [Instr.writes?, h])
      simp [Cfg.setLocal, this]
  | tee x =>
    simp only [Instr.effect] at hp
    match st, hp with
    | w :: s, _ =>
      refine .inr ⟨_, rfl, by simp [Instr.effect, Cfg.setLocal], fun y hy => ?_, fun _ => rfl⟩
      have : y ≠ x := fun h => hy (by simp [Instr.writes?, h])
      simp [Cfg.setLocal, this]
  | gset _ =>
    simp only [Instr.effect] at hp
    match st, hp with
    | w :: s, _ => exact .inr ⟨_, rfl, by simp [Instr.effect, Cfg.setGlobal], fun _ _ => rfl, fun _ => rfl⟩
  | load k off =>
    simp only [Instr.effect] at hp
    match st, hp with
    | a :: s, _ =>
      simp only [step]
      split
      · exact .inr ⟨_, rfl, by simp [Instr.effect], fun _ _ => rfl, fun _ => rfl⟩
      · exact .inl rfl
  | store k off =>
    simp only [Instr.effect] at hp
    match st, hp with
    | v :: a :: s, _ =>
      simp only [step]
      split
      · exact .inr ⟨_, rfl, by simp [Instr.effect], fun _ _ => rfl,
          fun h => by simp [Instr.writesMem] at h⟩
      · exact .inl rfl
  | memCopy =>
    simp only [Instr.effect] at hp
    match st, hp with
    | n :: s :: d :: st', _ =>
      simp only [step]
      split
      · exact .inr ⟨_, rfl, by simp [Instr.effect], fun _ _ => rfl,
          fun h => by simp [Instr.writesMem] at h⟩
      · exact .inl rfl
  | memFill =>
    simp only [Instr.effect] at hp
    match st, hp with
    | n :: v :: d :: st', _ =>
      simp only [step]
      split
      · exact .inr ⟨_, rfl, by simp [Instr.effect], fun _ _ => rfl,
          fun h => by simp [Instr.writesMem] at h⟩
      · exact .inl rfl
  | memGrow =>
    simp only [Instr.effect] at hp
    match st, hp with
    | k :: s, _ =>
      simp only [step]
      split
      · exact .inr ⟨_, rfl, by simp [Instr.effect], fun _ _ => rfl,
          fun h => by simp [Instr.writesMem] at h⟩
      · exact .inr ⟨_, rfl, by simp [Instr.effect], fun _ _ => rfl, fun _ => rfl⟩
  | _ => simp [Instr.isStraight] at hs


/-! ## Forwarding -/

theorem bind_next_self (o : Out) : o.bind Out.next = o := by cases o <;> rfl

theorem execL_nil_fun (C : Ctx) (n : Nat) : execL C n [] = Out.next := by
  funext c; exact execL_nil C n c

theorem execL_single (C : Ctx) (n : Nat) (i : Instr) (c : Cfg) :
    execL C n [i] c = execI C n i c := by
  rw [execL_cons, execL_nil_fun, bind_next_self]

theorem mapCfg_bind_next (f : Cfg → Cfg) (o : Out) :
    (o.mapCfg f).bind Out.next = o.mapCfg f := bind_next_self _

/-- `E; local.set t` with `E` pure. -/
theorem X_exec {C : Ctx} {n : Nat} {e : List Instr} (he : isPureExpr 0 e = true) (t : Nat)
    (c : Cfg) :
    execL C n (e ++ [.set t]) c = match evalE c.locals c.mem e [] with
      | some st' => .next (c.setLocal t (st'.headD 0))
      | none => .trap := by
  rw [execL_append, pure_exec e 0 [] c.stack c he rfl (by simp)]
  cases hv : evalE c.locals c.mem e [] with
  | none => rfl
  | some st' =>
    have hl := evalE_len e 0 c.locals c.mem [] st' he rfl hv
    match st', hl with
    | [v], _ =>
      simp only [Out.bind_next, execL_single, execI_eq_step (i := .set t) rfl]
      rfl

theorem commute1 {C : Ctx} {n : Nat} {e : List Instr} {j : Instr} {t : Nat} {c : Cfg}
    (he : isPureExpr 0 e = true) (hj : j.isStraight = true) (hp : j.effect.1 ≤ c.stack.length)
    (ht : j.local? ≠ some t)
    (hw : ∀ w, j.writes? = some w → ∀ i ∈ e, i.reads? ≠ some w)
    (hm : e.any Instr.isLoad = true → j.writesMem = false) :
    execL C n (e ++ [.set t] ++ [j]) c = execL C n (j :: (e ++ [.set t])) c := by
  rw [execL_append, X_exec he, execL_cons, execI_eq_step hj]
  rcases step_straight C hj c hp with htr | ⟨c', hc', _, hloc, hmem⟩
  · rw [htr]
    cases evalE c.locals c.mem e [] with
    | none => rfl
    | some st' =>
      simp only [Out.bind_next, execL_single, execI_eq_step hj, step_setLocal C hj ht, htr]
      rfl
  · rw [hc', Out.bind_next, X_exec he]
    have hev : evalE c'.locals c'.mem e [] = evalE c.locals c.mem e [] := by
      apply evalE_congr
      · intro x ⟨i, hi, hr⟩
        by_cases hx : j.writes? = some x
        · exact absurd hr (hw x hx i hi)
        · exact hloc x hx
      · intro hl; exact hmem (hm hl)
    rw [hev]
    cases evalE c.locals c.mem e [] with
    | none => rfl
    | some st' =>
      simp only [Out.bind_next, execL_single, execI_eq_step hj, step_setLocal C hj ht, hc']
      rfl

theorem commuteQ {C : Ctx} {n : Nat} {e : List Instr} {t : Nat}
    (he : isPureExpr 0 e = true) :
    ∀ (q : List Instr) (h : Nat) (c : Cfg), noUnder h q = true → h ≤ c.stack.length →
    (∀ j ∈ q, j.local? ≠ some t) →
    (∀ j ∈ q, ∀ w, j.writes? = some w → ∀ i ∈ e, i.reads? ≠ some w) →
    (e.any Instr.isLoad = true → ∀ j ∈ q, j.writesMem = false) →
    execL C n (e ++ [.set t] ++ q) c = execL C n (q ++ (e ++ [.set t])) c
  | [], _, c, _, _, _, _, _ => by simp
  | j :: q, h, c, hu, hh, ht, hw, hm => by
    simp only [noUnder, Bool.and_eq_true, decide_eq_true_eq] at hu
    obtain ⟨⟨hs, hp⟩, hu⟩ := hu
    have hp' : j.effect.1 ≤ c.stack.length := by omega
    have h1 : execL C n (e ++ [.set t] ++ j :: q) c =
        (execL C n (e ++ [.set t] ++ [j]) c).bind (execL C n q) := by
      rw [← execL_append]; simp
    rw [h1, commute1 he hs hp' (ht j List.mem_cons_self) (hw j List.mem_cons_self)
      (fun hl => hm hl j List.mem_cons_self), List.cons_append, execL_cons, execL_cons,
      execI_eq_step hs]
    rcases step_straight C hs c hp' with htr | ⟨c', hc', hlen, _, _⟩
    · rw [htr]; rfl
    · rw [hc', Out.bind_next, Out.bind_next, ← execL_append]
      exact commuteQ he q _ c' hu (by omega)
        (fun j hj => ht j (List.mem_cons_of_mem _ hj))
        (fun j hj => hw j (List.mem_cons_of_mem _ hj))
        (fun hl j hj => hm hl j (List.mem_cons_of_mem _ hj))

theorem set_get_tee (C : Ctx) (n : Nat) (t : Nat) (c : Cfg) :
    execL C n [.set t, .get t] c = execL C n [.tee t] c := by
  obtain ⟨st, L, g, m⟩ := c
  rw [execL_single, execL_cons, execI_eq_step (i := .set t) rfl, execI_eq_step (i := .tee t) rfl]
  cases st with
  | nil => rfl
  | cons v s =>
    simp only [step, Out.bind_next, execL_single, execI_eq_step (i := .get t) rfl]
    simp [Cfg.setLocal, Cfg.push]

theorem canMove_spec {t : Nat} {e q : List Instr} (h : canMove t e q = true) :
    isPureExpr 0 e = true ∧ noUnder 0 q = true ∧ (∀ j ∈ q, j.local? ≠ some t) ∧
    (∀ j ∈ q, ∀ w, j.writes? = some w → ∀ i ∈ e, i.reads? ≠ some w) ∧
    (e.any Instr.isLoad = true → ∀ j ∈ q, j.writesMem = false) := by
  simp only [canMove, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · intro j hj w hw i hi
    have := h4 j hj
    rw [hw] at this
    simp only [List.all_eq_true, bne_iff_ne, ne_eq] at this
    exact this i hi
  · intro hl j hj
    rcases h5 with h5 | h5
    · rw [h5] at hl; simp at hl
    · simpa using h5 j hj

/-- The forwarding rewrite, from every configuration. -/
theorem forward_core {t : Nat} {e q : List Instr} (h : canMove t e q = true) :
    SRef (e ++ [.set t] ++ q ++ [.get t]) (q ++ e ++ [.tee t]) := by
  obtain ⟨he, hu, ht, hw, hm⟩ := canMove_spec h
  intro C n c _
  symm
  rw [execL_append, commuteQ he q 0 c hu (Nat.zero_le _) ht hw hm, ← execL_append,
    show q ++ (e ++ [.set t]) ++ [.get t] = (q ++ e) ++ [.set t, .get t] by simp]
  simp only [execL_append]
  congr 1
  funext c'
  exact set_get_tee C n t c'

theorem SRef.append_left {P Q : List Instr} (A : List Instr) (h : SRef P Q) :
    SRef (A ++ P) (A ++ Q) := by
  intro C n c hP
  simp only [execL_append] at hP ⊢
  cases hx : execL C n A c with
  | next c' => rw [hx] at hP; exact h C n c' hP
  | _ => rfl

theorem splitAtSet_spec (t : Nat) : ∀ (k : Nat) (rev q q' rest : List Instr),
    splitAtSet t k rev q = some (q', rest) → q.reverse ++ rev = q'.reverse ++ .set t :: rest
  | _, [], _, _, _, h => by simp [splitAtSet] at h
  | 0, _ :: _, _, _, _, h => by simp [splitAtSet] at h
  | k + 1, i :: r, q, q', rest, h => by
    simp only [splitAtSet] at h
    cases i with
    | set u =>
      simp only at h
      split at h
      · rename_i hu; simp at h; obtain ⟨rfl, rfl⟩ := h; subst hu; rfl
      · have := splitAtSet_spec t k r _ q' rest h; simpa using this
    | _ =>
      have := splitAtSet_spec t k r _ q' rest h; simpa using this

theorem takeExpr_spec : ∀ (need : Nat) (rev acc e rest : List Instr),
    takeExpr need rev acc = some (e, rest) → acc.reverse ++ rev = e.reverse ++ rest
  | _, [], _, _, _, h => by simp [takeExpr] at h
  | need, i :: r, acc, e, rest, h => by
    simp only [takeExpr] at h
    split at h
    · split at h
      · simp at h; obtain ⟨rfl, rfl⟩ := h; simp
      · split at h
        · simp at h
        · have := takeExpr_spec _ r (i :: acc) e rest h; simpa using this
    · simp at h

theorem forward_spec {w t : Nat} {rev rev' : List Instr} (h : forward w t rev = some rev') :
    ∃ q e rest' : List Instr, rev.reverse = rest'.reverse ++ e ++ [.set t] ++ q ∧ canMove t e q = true ∧
      rev'.reverse = rest'.reverse ++ q ++ e ++ [.tee t] := by
  simp only [forward] at h
  split at h
  · simp at h
  · rename_i q rest hs
    split at h
    · simp at h
    · rename_i e rest' hx
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h
        subst h
        have h1 := splitAtSet_spec t w rev [] q rest hs
        have h2 := takeExpr_spec 1 rest [] e rest' hx
        simp only [List.reverse_nil, List.nil_append] at h1 h2
        refine ⟨q, e, rest', ?_, hc, by simp⟩
        rw [h1, h2]; simp
      · simp at h

/-- The scan's invariant: the code emitted so far refines the code read so far. -/
theorem stkScan_ref (w : Nat) (L : List Instr) :
    ∀ (rev I : List Instr), PRef I rev.reverse → PRef (I ++ L) (stkScan w L rev) := by
  match L with
  | [] => intro rev I h; simpa [stkScan] using h
  | i :: is =>
    intro rev I h
    have gen : ∀ j : Instr, stkScan w (i :: is) rev = stkScan w is (j :: rev) → j = i →
        PRef (I ++ i :: is) (stkScan w (i :: is) rev) := by
      intro j hj hji
      subst hji
      rw [hj]
      have := stkScan_ref w is (j :: rev) (I ++ [j]) (by simpa using PRef.append h (PRef.refl [j]))
      simpa using this
    cases i with
    | get t =>
      simp only [stkScan]
      cases hf : forward w t rev with
      | some rev' =>
        simp only
        obtain ⟨q, e, rest', h1, hc, h2⟩ := forward_spec hf
        have hI : PRef (I ++ [.get t]) rev'.reverse := by
          refine PRef.trans (PRef.append h (PRef.refl [.get t])) ?_
          rw [h1, h2]
          have := SRef.append_left rest'.reverse (forward_core hc)
          simpa using this
        have := stkScan_ref w is rev' (I ++ [.get t]) hI
        simpa using this
      | none =>
        simp only
        have := stkScan_ref w is (.get t :: rev) (I ++ [.get t])
          (by simpa using PRef.append h (PRef.refl [.get t]))
        simpa using this
    | block b =>
      simp only [stkScan]
      have hb := stkScan_ref w b [] [] (PRef.refl [])
      have := stkScan_ref w is (.block (stkScan w b []) :: rev) (I ++ [.block b])
        (by simpa using PRef.append h (PRef.cons (IRef.block (by simpa using hb)) (PRef.refl [])))
      simpa using this
    | loop b =>
      simp only [stkScan]
      have hb := stkScan_ref w b [] [] (PRef.refl [])
      have := stkScan_ref w is (.loop (stkScan w b []) :: rev) (I ++ [.loop b])
        (by simpa using PRef.append h (PRef.cons (IRef.loop (by simpa using hb)) (PRef.refl [])))
      simpa using this
    | ite t e =>
      simp only [stkScan]
      have ht := stkScan_ref w t [] [] (PRef.refl [])
      have he := stkScan_ref w e [] [] (PRef.refl [])
      have := stkScan_ref w is (.ite (stkScan w t []) (stkScan w e []) :: rev) (I ++ [.ite t e])
        (by simpa using PRef.append h (PRef.cons
          (IRef.ite (by simpa using ht) (by simpa using he)) (PRef.refl [])))
      simpa using this
    | _ => exact gen _ (by simp only [stkScan]) rfl
termination_by sizeOf L


theorem stkScan_pref (w : Nat) (body : List Instr) : PRef body (stkScan w body []) := by
  simpa using stkScan_ref w body [] [] (PRef.refl [])

/-! ## `local.set x; local.get x` → `local.tee x` -/

theorem set_get_sref (x : Nat) : SRef [.set x, .get x] [.tee x] :=
  fun C n c _ => (set_get_tee C n x c).symm

theorem teeAcc_ref (L : List Instr) :
    ∀ (acc I : List Instr), PRef I acc.reverse → PRef (I ++ L) (teeAcc L acc) := by
  match L with
  | [] => intro acc I h; simpa [teeAcc] using h
  | i :: is =>
    intro acc I h
    have gen : ∀ j : Instr, teeAcc (i :: is) acc = teeAcc is (j :: acc) → j = i →
        PRef (I ++ i :: is) (teeAcc (i :: is) acc) := by
      intro j hj hji
      subst hji
      rw [hj]
      have := teeAcc_ref is (j :: acc) (I ++ [j]) (by simpa using PRef.append h (PRef.refl [j]))
      simpa using this
    cases i with
    | get y =>
      match acc, h with
      | .set x :: acc', h =>
        by_cases hxy : x = y
        · subst hxy
          have hI : PRef (I ++ [.get x]) (Instr.tee x :: acc').reverse := by
            refine PRef.trans (PRef.append h (PRef.refl [.get x])) ?_
            have := SRef.append_left acc'.reverse (set_get_sref x)
            simpa using this
          have := teeAcc_ref is (.tee x :: acc') (I ++ [.get x]) hI
          simpa [teeAcc] using this
        · exact gen _ (by simp [teeAcc, hxy]) rfl
      | [], h => exact gen _ (by simp [teeAcc]) rfl
      | .const .. :: _, h | .num _ :: _, h | .select _ :: _, h | .drop :: _, h
      | .get _ :: _, h | .tee _ :: _, h | .gget _ :: _, h | .gset _ :: _, h
      | .load .. :: _, h | .store .. :: _, h | .memCopy :: _, h | .memFill :: _, h
      | .memSize :: _, h | .memGrow :: _, h | .block _ :: _, h | .loop _ :: _, h
      | .ite .. :: _, h | .br _ :: _, h | .brIf _ :: _, h | .ret :: _, h
      | .unreachable :: _, h | .call _ :: _, h => exact gen _ (by simp [teeAcc]) rfl
    | block b =>
      simp only [teeAcc]
      have hb := teeAcc_ref b [] [] (PRef.refl [])
      have := teeAcc_ref is (.block (teeAcc b []) :: acc) (I ++ [.block b])
        (by simpa using PRef.append h (PRef.cons (IRef.block (by simpa using hb)) (PRef.refl [])))
      simpa using this
    | loop b =>
      simp only [teeAcc]
      have hb := teeAcc_ref b [] [] (PRef.refl [])
      have := teeAcc_ref is (.loop (teeAcc b []) :: acc) (I ++ [.loop b])
        (by simpa using PRef.append h (PRef.cons (IRef.loop (by simpa using hb)) (PRef.refl [])))
      simpa using this
    | ite t e =>
      simp only [teeAcc]
      have ht := teeAcc_ref t [] [] (PRef.refl [])
      have he := teeAcc_ref e [] [] (PRef.refl [])
      have := teeAcc_ref is (.ite (teeAcc t []) (teeAcc e []) :: acc) (I ++ [.ite t e])
        (by simpa using PRef.append h (PRef.cons
          (IRef.ite (by simpa using ht) (by simpa using he)) (PRef.refl [])))
      simpa using this
    | _ => exact gen _ (by simp only [teeAcc]) rfl
termination_by sizeOf L

theorem teeL_pref (body : List Instr) : PRef body (teeL body) := by
  simpa [teeL] using teeAcc_ref body [] [] (PRef.refl [])

/-! ## Dead tees -/

/-- Configurations that agree except on the locals `D` marks. -/
def Agree (D : Nat → Bool) (c c' : Cfg) : Prop :=
  c.stack = c'.stack ∧ c.globals = c'.globals ∧ c.mem = c'.mem ∧
  ∀ x, D x = false → c.locals x = c'.locals x

/-- `o'` refines `o` up to the locals `D` marks. -/
def SORel (D : Nat → Bool) : Out → Out → Prop
  | .next c, .next c' => Agree D c c'
  | .br d c, .br d' c' => d = d' ∧ Agree D c c'
  | .ret c, .ret c' => Agree D c c'
  | .trap, .trap => True
  | .err, _ => True
  | _, _ => False

theorem SORel.bind {D : Nat → Bool} {o o' : Out} {k k' : Cfg → Out} (h : SORel D o o')
    (hk : ∀ c c', Agree D c c' → SORel D (k c) (k' c')) : SORel D (o.bind k) (o'.bind k') := by
  cases o <;> cases o' <;> simp_all [SORel, Out.bind]

theorem SORel.exitBlock {D : Nat → Bool} {o o' : Out} (h : SORel D o o') :
    SORel D o.exitBlock o'.exitBlock := by
  cases o <;> cases o' <;> simp_all [SORel, Out.exitBlock]
  rename_i d c d' c'
  obtain ⟨rfl, h⟩ := h
  cases d <;> simp [h]

theorem loopIter_rel {D : Nat → Bool} {body body' : Cfg → Out}
    (hb : ∀ c c', Agree D c c' → SORel D (body c) (body' c')) :
    ∀ k c c', Agree D c c' → SORel D (loopIter body k c) (loopIter body' k c') := by
  intro k
  induction k with
  | zero => intro c c' _; simp [loopIter, SORel]
  | succ k ih =>
    intro c c' hA
    simp only [loopIter]
    have h1 := hb c c' hA
    cases hx : body c <;> cases hy : body' c' <;> rw [hx, hy] at h1 <;> simp_all [SORel]
    rename_i d c1 d' c1'
    obtain ⟨rfl, h1⟩ := h1
    cases d with
    | zero => exact ih c1 c1' h1
    | succ d => simp [h1]

theorem step_agree {C C' : Ctx} (hC : CRef C C') {D : Nat → Bool} (i : Instr)
    (hr : ∀ y, i.reads? = some y → D y = false) {c c' : Cfg} (hA : Agree D c c') :
    SORel D (step C i c) (step C' i c') := by
  obtain ⟨st, L, g, m⟩ := c
  obtain ⟨st', L', g', m'⟩ := c'
  obtain ⟨h1, h2, h3, hL⟩ := hA
  simp only at h1 h2 h3 hL
  subst h1 h2 h3
  cases i with
  | get x =>
    have hx := hr x rfl
    simp [step, SORel, Agree, Cfg.push]; exact ⟨hL x hx, hL⟩
  | set x =>
    simp only [step]
    cases st with
    | nil => simp [SORel]
    | cons v s =>
      simp only [SORel, Agree, Cfg.setLocal, true_and]
      intro y hy; split <;> simp_all
  | tee x =>
    simp only [step]
    cases st with
    | nil => simp [SORel]
    | cons v s =>
      simp only [SORel, Agree, Cfg.setLocal, true_and]
      intro y hy; split <;> simp_all
  | call f =>
    rw [step_call, step_call, hC.1]
    cases popN (C.arity f).1 st with
    | none => simp [SORel]
    | some r =>
      obtain ⟨args, s⟩ := r
      simp only
      cases hcall : C.call f args m g with
      | err => simp [SORel]
      | trap => rw [hC.2 _ _ _ _ (by rw [hcall]; simp)]; simp [hcall, SORel]
      | ret vs m2 g2 =>
        rw [hC.2 _ _ _ _ (by rw [hcall]; simp), hcall]
        simp [SORel, Agree]; exact hL
  | const _ _ => simp [step, SORel, Agree, Cfg.push]; exact hL
  | num op =>
    simp only [step]
    split <;> (try split) <;> simp_all [SORel, Agree]
  | select _ => simp only [step]; split <;> simp_all [SORel, Agree]
  | drop => simp only [step]; split <;> simp_all [SORel, Agree]
  | gget _ => simp [step, SORel, Agree, Cfg.push]; exact hL
  | gset _ => simp only [step]; split <;> simp_all [SORel, Agree, Cfg.setGlobal]
  | load k off => simp only [step]; split <;> (try split) <;> simp_all [SORel, Agree]
  | store k off => simp only [step]; split <;> (try split) <;> simp_all [SORel, Agree]
  | memCopy => simp only [step]; split <;> (try split) <;> simp_all [SORel, Agree]
  | memFill => simp only [step]; split <;> (try split) <;> simp_all [SORel, Agree]
  | memSize => simp [step, SORel, Agree, Cfg.push]; exact hL
  | memGrow => simp only [step]; split <;> (try split) <;> simp_all [SORel, Agree]
  | br _ => simp [step, SORel, Agree]; exact hL
  | brIf _ => simp only [step]; split <;> (try split) <;> simp_all [SORel, Agree]
  | ret => simp [step, SORel, Agree]; exact hL
  | unreachable => simp [step, SORel]
  | block _ => simp [step, SORel]
  | loop _ => simp [step, SORel]
  | ite _ _ => simp [step, SORel]

theorem readsLocal_cons (x : Nat) (i : Instr) (is : List Instr) :
    readsLocal x (i :: is) = ((match i with
      | .get y => y == x
      | .block b | .loop b => readsLocal x b
      | .ite t e => readsLocal x t || readsLocal x e
      | _ => false) || readsLocal x is) := by
  cases i <;> simp [readsLocal]

/-- Code that reads no local `D` marks maps `D`-agreeing configurations to `D`-related
outcomes, with its dead tees removed. -/
theorem drop_rel {C C' : Ctx} (hC : CRef C C') (n : Nat) (D : Nat → Bool) (P : List Instr) :
    ∀ (c c' : Cfg), (∀ x, D x = true → readsLocal x P = false) → Agree D c c' →
      SORel D (execL C n P c) (execL C' n (dropDeadTees D P) c') := by
  match P with
  | [] => intro c c' _ hA; simp [dropDeadTees, execL_nil, SORel, hA]
  | i :: is =>
    intro c c' hR hA
    have hRs : ∀ x, D x = true → readsLocal x is = false := by
      intro x hx; have := hR x hx; rw [readsLocal_cons, Bool.or_eq_false_iff] at this
      exact this.2
    have hrest : ∀ c c', Agree D c c' → SORel D (execL C n is c) (execL C' n (dropDeadTees D is) c') :=
      fun c c' h => drop_rel hC n D is c c' hRs h
    -- an instruction that `dropDeadTees` keeps as it is
    have keep : ∀ (j : Instr), j = i → dropDeadTees D (i :: is) = j :: dropDeadTees D is →
        (∀ y, j.reads? = some y → D y = false) → execI C n j c = step C j c →
        execI C' n j c' = step C' j c' →
        SORel D (execL C n (i :: is) c) (execL C' n (dropDeadTees D (i :: is)) c') := by
      intro j hj hd hr he he'
      subst hj
      rw [hd, execL_cons, execL_cons, he, he']
      exact SORel.bind (step_agree hC _ hr hA) hrest
    cases i with
    | tee t =>
      by_cases ht : D t = true
      · simp only [dropDeadTees, ht, ↓reduceIte]
        rw [execL_cons, execI_eq_step (i := .tee t) rfl]
        obtain ⟨st, L, g, m⟩ := c
        cases st with
        | nil => simp [step, SORel]
        | cons v s =>
          simp only [step, Out.bind_next]
          apply hrest
          obtain ⟨h1, h2, h3, hL⟩ := hA
          refine ⟨h1, h2, h3, fun y hy => ?_⟩
          simp only [Cfg.setLocal]
          have : y ≠ t := fun h => by subst h; simp_all
          simp only [this, ↓reduceIte]; exact hL y hy
      · exact keep _ rfl (by simp [dropDeadTees, ht]) (by simp [Instr.reads?]) rfl rfl
    | get y =>
      exact keep _ rfl (by simp [dropDeadTees]) (fun z hz => by
        simp [Instr.reads?] at hz; subst hz
        cases hd : D y
        · rfl
        · have := hR y hd; simp [readsLocal] at this) rfl rfl
    | block b =>
      have hb := drop_rel hC n D b c c' (fun x hx => by have := hR x hx; simp [readsLocal] at this; exact this.1) hA
      simp only [dropDeadTees, execL_cons, execI]
      exact SORel.bind (SORel.exitBlock hb) hrest
    | loop b =>
      have hb : ∀ c c', Agree D c c' → SORel D (execL C n b c) (execL C' n (dropDeadTees D b) c') :=
        fun c c' h => drop_rel hC n D b c c' (fun x hx => by have := hR x hx; simp [readsLocal] at this; exact this.1) h
      simp only [dropDeadTees, execL_cons, execI]
      exact SORel.bind (loopIter_rel hb n c c' hA) hrest
    | ite t e =>
      have hR2 : ∀ x, D x = true → readsLocal x t = false ∧ readsLocal x e = false := by
        intro x hx; have := hR x hx; simp [readsLocal] at this; exact this.1
      simp only [dropDeadTees, execL_cons, execI]
      obtain ⟨h1, h2, h3, hL⟩ := hA
      rw [← h1]
      cases c.stack with
      | nil => simp [SORel]
      | cons v s =>
        simp only
        apply SORel.bind _ hrest
        by_cases hv : v % 2 ^ 32 ≠ 0
        · simp only [hv, ↓reduceIte, ne_eq, not_false_eq_true]
          exact SORel.exitBlock (drop_rel hC n D t _ _ (fun x hx => (hR2 x hx).1) ⟨rfl, h2, h3, hL⟩)
        · simp only [hv, ↓reduceIte]
          exact SORel.exitBlock (drop_rel hC n D e _ _ (fun x hx => (hR2 x hx).2) ⟨rfl, h2, h3, hL⟩)
    | const _ _ => exact keep _ rfl (by simp [dropDeadTees]) (by simp [Instr.reads?]) rfl rfl
    | num _ => exact keep _ rfl (by simp [dropDeadTees]) (by simp [Instr.reads?]) rfl rfl
    | select _ => exact keep _ rfl (by simp [dropDeadTees]) (by simp [Instr.reads?]) rfl rfl
    | drop => exact keep _ rfl (by simp [dropDeadTees]) (by simp [Instr.reads?]) rfl rfl
    | set _ => exact keep _ rfl (by simp [dropDeadTees]) (by simp [Instr.reads?]) rfl rfl
    | gget _ => exact keep _ rfl (by simp [dropDeadTees]) (by simp [Instr.reads?]) rfl rfl
    | gset _ => exact keep _ rfl (by simp [dropDeadTees]) (by simp [Instr.reads?]) rfl rfl
    | load _ _ => exact keep _ rfl (by simp [dropDeadTees]) (by simp [Instr.reads?]) rfl rfl
    | store _ _ => exact keep _ rfl (by simp [dropDeadTees]) (by simp [Instr.reads?]) rfl rfl
    | memCopy => exact keep _ rfl (by simp [dropDeadTees]) (by simp [Instr.reads?]) rfl rfl
    | memFill => exact keep _ rfl (by simp [dropDeadTees]) (by simp [Instr.reads?]) rfl rfl
    | memSize => exact keep _ rfl (by simp [dropDeadTees]) (by simp [Instr.reads?]) rfl rfl
    | memGrow => exact keep _ rfl (by simp [dropDeadTees]) (by simp [Instr.reads?]) rfl rfl
    | br _ => exact keep _ rfl (by simp [dropDeadTees]) (by simp [Instr.reads?]) rfl rfl
    | brIf _ => exact keep _ rfl (by simp [dropDeadTees]) (by simp [Instr.reads?]) rfl rfl
    | ret => exact keep _ rfl (by simp [dropDeadTees]) (by simp [Instr.reads?]) rfl rfl
    | unreachable => exact keep _ rfl (by simp [dropDeadTees]) (by simp [Instr.reads?]) rfl rfl
    | call _ => exact keep _ rfl (by simp [dropDeadTees]) (by simp [Instr.reads?]) rfl rfl
termination_by sizeOf P


theorem readSet_contains (P : List Instr) :
    ∀ (m : Std.TreeMap Nat Unit) (x : Nat),
      (readSet P m).contains x = (m.contains x || readsLocal x P) := by
  match P with
  | [] => intro m x; simp [readSet, readsLocal]
  | i :: is =>
    intro m x
    cases i with
    | get y =>
      rw [readSet, readSet_contains is, readsLocal_cons, Std.TreeMap.contains_insert]
      simp only
      by_cases hy : y = x
      · subst hy; simp
      · have : (compare y x == .eq) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]; rw [Nat.compare_eq_eq]; exact hy
        have h2 : (y == x) = false := by simpa using hy
        rw [this, h2]; simp
    | block b =>
      rw [readSet, readSet_contains is, readsLocal_cons, readSet_contains b]; simp [Bool.or_assoc]
    | loop b =>
      rw [readSet, readSet_contains is, readsLocal_cons, readSet_contains b]; simp [Bool.or_assoc]
    | ite t e =>
      rw [readSet, readSet_contains is, readsLocal_cons, readSet_contains e, readSet_contains t]
      simp only
      cases m.contains x <;> cases readsLocal x t <;> cases readsLocal x e <;> simp
    | _ => simp [readSet, readSet_contains is, readsLocal_cons]
termination_by sizeOf P

theorem drop_fref (f : Fn) (D : Nat → Bool) (hR : ∀ x, D x = true → readsLocal x f.body = false) :
    FRef f { f with body := dropDeadTees D f.body } := by
  refine ⟨rfl, rfl, ?_⟩
  intro C C' hC n args m g h
  have hr := SORel.exitBlock (drop_rel hC n D f.body
      { stack := [], locals := initLocals args, globals := g, mem := m }
      { stack := [], locals := initLocals args, globals := g, mem := m } hR
      ⟨rfl, rfl, rfl, fun _ _ => rfl⟩)
  simp only [runFn] at h ⊢
  revert h hr
  generalize (execL C n f.body
    { stack := [], locals := initLocals args, globals := g, mem := m }).exitBlock = o
  generalize (execL C' n (dropDeadTees D f.body)
    { stack := [], locals := initLocals args, globals := g, mem := m }).exitBlock = o'
  intro h hr
  cases o <;> cases o' <;> simp_all [SORel, Agree]

theorem FRef.comp {f g h : Fn} (h1 : FRef f g) (h2 : FRef g h) : FRef f h :=
  ⟨by rw [h2.1, h1.1], by rw [h2.2.1, h1.2.1], fun C C' hC n args m gl hf => by
    have e1 := h1.2.2 C C' hC n args m gl hf
    have hne : runFn C' n g args m gl ≠ .err := by rw [e1]; exact hf
    rw [h2.2.2 C' C' (CRef.refl C') n args m gl hne, e1]⟩

/-- **Stackification is sound**: for every window, the stackified body refines the body. -/
theorem stackify_fref (w : Nat) (f : Fn) :
    FRef f { f with body := WasmDirect.stackify w f.body } := by
  have h1 : FRef f { f with body := stkScan w f.body [] } :=
    FRef.of_body rfl rfl (stkScan_pref w f.body)
  have hR : ∀ x, (fun t => !(readSet (stkScan w f.body []) {}).contains t) x = true →
      readsLocal x (stkScan w f.body []) = false := by
    intro x hx
    simp only [Bool.not_eq_true', readSet_contains] at hx
    simpa using hx
  have h2 := drop_fref { f with body := stkScan w f.body [] } _ hR
  have h3 := FRef.of_body
    (f := { f with body := (dropDeadTees (fun t => !(readSet (stkScan w f.body []) {}).contains t)
      (stkScan w f.body [])) })
    (f' := { f with body := teeL (dropDeadTees
      (fun t => !(readSet (stkScan w f.body []) {}).contains t) (stkScan w f.body [])) })
    rfl rfl (teeL_pref _)
  exact FRef.comp h1 (FRef.comp h2 h3)

end Clever.Backend.Wasm
