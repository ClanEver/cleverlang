import Clever.Backend.WasmSem

/-!
# Clever.Backend.WasmProofs.Base — refinement of Wasm code, and what every pass proof uses

`o'` *refines* `o` (`ORef o o'`) when `o'` is `o` whenever `o` is not `err`: a pass may turn
a run the semantics does not describe into anything, and must keep every other run exactly.
Programs refine (`PRef P Q`) when this holds from every configuration, with every oracle,
including a refined one on the transformed side (`CRef`): the callees of a transformed
module are transformed too. `modCall_ref` lifts a per-function refinement to whole modules
by induction on the call depth.
-/

namespace Clever.Backend.Wasm

/-- `o'` refines `o`. -/
def ORef (o o' : Out) : Prop := o ≠ .err → o' = o

/-- The oracle `C'` refines `C`. -/
def CRef (C C' : Ctx) : Prop :=
  C'.arity = C.arity ∧ ∀ f args m g, C.call f args m g ≠ .err → C'.call f args m g = C.call f args m g

/-- Instruction refinement. -/
def IRef (i i' : Instr) : Prop :=
  ∀ C C', CRef C C' → ∀ n c, execI C n i c ≠ .err → execI C' n i' c = execI C n i c

/-- Program refinement. -/
def PRef (P Q : List Instr) : Prop :=
  ∀ C C', CRef C C' → ∀ n c, execL C n P c ≠ .err → execL C' n Q c = execL C n P c

/-! ## Unfolding -/

/-- Continue with `k` after a fallthrough. -/
def Out.bind (o : Out) (k : Cfg → Out) : Out :=
  match o with
  | .next c => k c
  | o => o

@[simp] theorem Out.bind_next (c : Cfg) (k : Cfg → Out) : (Out.next c).bind k = k c := rfl
@[simp] theorem Out.bind_err (k : Cfg → Out) : Out.err.bind k = .err := rfl
@[simp] theorem Out.bind_trap (k : Cfg → Out) : Out.trap.bind k = .trap := rfl
@[simp] theorem Out.bind_br (d : Nat) (c : Cfg) (k : Cfg → Out) : (Out.br d c).bind k = .br d c := rfl
@[simp] theorem Out.bind_ret (c : Cfg) (k : Cfg → Out) : (Out.ret c).bind k = .ret c := rfl

theorem execL_nil (C : Ctx) (n : Nat) (c : Cfg) : execL C n [] c = .next c := by
  simp [execL]

theorem execL_cons (C : Ctx) (n : Nat) (i : Instr) (is : List Instr) (c : Cfg) :
    execL C n (i :: is) c = (execI C n i c).bind (execL C n is) := by
  simp only [execL]
  cases execI C n i c <;> rfl

theorem execL_append (C : Ctx) (n : Nat) (xs ys : List Instr) (c : Cfg) :
    execL C n (xs ++ ys) c = (execL C n xs c).bind (execL C n ys) := by
  induction xs generalizing c with
  | nil => simp [execL_nil]
  | cons i is ih =>
    rw [List.cons_append, execL_cons, execL_cons]
    cases execI C n i c <;> simp [ih]

theorem bind_ne_err {o : Out} {k : Cfg → Out} (h : o.bind k ≠ .err) : o ≠ .err := by
  intro h'; subst h'; exact h rfl

/-! ## Oracle refinement lifts to every program -/

theorem step_call (C : Ctx) (f : Nat) (c : Cfg) :
    step C (.call f) c =
      match popN (C.arity f).1 c.stack with
      | some (args, s) =>
        match C.call f args c.mem c.globals with
        | .ret vs m g => .next { c with stack := vs.reverse ++ s, mem := m, globals := g }
        | .trap => .trap
        | .err => .err
      | none => .err := rfl

theorem step_ref {C C' : Ctx} (hC : CRef C C') (i : Instr) (c : Cfg) (h : step C i c ≠ .err) :
    step C' i c = step C i c := by
  cases i with
  | call f =>
    rw [step_call] at h ⊢
    rw [step_call, hC.1]
    cases hp : popN (C.arity f).1 c.stack with
    | none => rfl
    | some r =>
      rw [hp] at h
      obtain ⟨args, s⟩ := r
      simp only at h ⊢
      have hne : C.call f args c.mem c.globals ≠ .err := by
        intro he; rw [he] at h; exact h rfl
      rw [hC.2 _ _ _ _ hne]
  | _ => rfl

theorem loopIter_ref {body body' : Cfg → Out}
    (hb : ∀ c, body c ≠ .err → body' c = body c) :
    ∀ k c, loopIter body k c ≠ .err → loopIter body' k c = loopIter body k c := by
  intro k
  induction k with
  | zero => intro c h; simp [loopIter] at h
  | succ k ih =>
    intro c h
    simp only [loopIter] at h ⊢
    have hne : body c ≠ .err := by
      intro he; rw [he] at h; exact h rfl
    rw [hb c hne]
    cases hbc : body c with
    | br d c' =>
      cases d with
      | zero => rw [hbc] at h; exact ih c' h
      | succ d => rfl
    | _ => rfl

theorem exitBlock_err {o : Out} (h : o.exitBlock ≠ .err) : o ≠ .err := by
  intro he; subst he; exact h rfl

mutual
theorem execI_ref {C C' : Ctx} (hC : CRef C C') (n : Nat) :
    ∀ (i : Instr) (c : Cfg), execI C n i c ≠ .err → execI C' n i c = execI C n i c
  | .block b, c, h => by
    simp only [execI] at h ⊢
    rw [execL_ref hC n b c (exitBlock_err h)]
  | .loop b, c, h => by
    simp only [execI] at h ⊢
    exact loopIter_ref (fun c hc => execL_ref hC n b c hc) n c h
  | .ite t e, c, h => by
    simp only [execI] at h ⊢
    cases hs : c.stack with
    | nil => rfl
    | cons v s =>
      rw [hs] at h
      simp only at h ⊢
      by_cases hv : v % 2 ^ 32 ≠ 0
      · simp only [if_pos hv] at h ⊢; rw [execL_ref hC n t _ (exitBlock_err h)]
      · simp only [if_neg hv] at h ⊢; rw [execL_ref hC n e _ (exitBlock_err h)]
  | .const t k, c, h => by simp only [execI] at h ⊢; exact step_ref hC _ c h
  | .num op, c, h => by simp only [execI] at h ⊢; exact step_ref hC _ c h
  | .select t, c, h => by simp only [execI] at h ⊢; exact step_ref hC _ c h
  | .drop, c, h => by simp only [execI] at h ⊢; exact step_ref hC _ c h
  | .get i, c, h => by simp only [execI] at h ⊢; exact step_ref hC _ c h
  | .set i, c, h => by simp only [execI] at h ⊢; exact step_ref hC _ c h
  | .tee i, c, h => by simp only [execI] at h ⊢; exact step_ref hC _ c h
  | .gget i, c, h => by simp only [execI] at h ⊢; exact step_ref hC _ c h
  | .gset i, c, h => by simp only [execI] at h ⊢; exact step_ref hC _ c h
  | .load k o, c, h => by simp only [execI] at h ⊢; exact step_ref hC _ c h
  | .store k o, c, h => by simp only [execI] at h ⊢; exact step_ref hC _ c h
  | .memCopy, c, h => by simp only [execI] at h ⊢; exact step_ref hC _ c h
  | .memFill, c, h => by simp only [execI] at h ⊢; exact step_ref hC _ c h
  | .memSize, c, h => by simp only [execI] at h ⊢; exact step_ref hC _ c h
  | .memGrow, c, h => by simp only [execI] at h ⊢; exact step_ref hC _ c h
  | .br d, c, h => by simp only [execI] at h ⊢; exact step_ref hC _ c h
  | .brIf d, c, h => by simp only [execI] at h ⊢; exact step_ref hC _ c h
  | .ret, c, h => by simp only [execI] at h ⊢; exact step_ref hC _ c h
  | .unreachable, c, h => by simp only [execI] at h ⊢; exact step_ref hC _ c h
  | .call f, c, h => by simp only [execI] at h ⊢; exact step_ref hC _ c h

theorem execL_ref {C C' : Ctx} (hC : CRef C C') (n : Nat) :
    ∀ (xs : List Instr) (c : Cfg), execL C n xs c ≠ .err → execL C' n xs c = execL C n xs c
  | [], c, _ => rfl
  | i :: is, c, h => by
    simp only [execL_cons] at h ⊢
    have hi := bind_ne_err h
    rw [execI_ref hC n i c hi]
    cases hx : execI C n i c with
    | next c' =>
      rw [hx] at h
      exact execL_ref hC n is c' h
    | _ => rfl
end

theorem IRef.refl (i : Instr) : IRef i i := fun _ _ hC n c h => execI_ref hC n i c h

theorem PRef.refl (P : List Instr) : PRef P P := fun _ _ hC n c h => execL_ref hC n P c h

theorem CRef.refl (C : Ctx) : CRef C C := ⟨rfl, fun _ _ _ _ _ => rfl⟩

/-! ## Composition -/

theorem PRef.cons {i i' : Instr} {P Q : List Instr} (hi : IRef i i') (hP : PRef P Q) :
    PRef (i :: P) (i' :: Q) := by
  intro C C' hC n c h
  simp only [execL_cons] at h ⊢
  have h1 := bind_ne_err h
  rw [hi C C' hC n c h1]
  cases hx : execI C n i c with
  | next c' => rw [hx] at h; exact hP C C' hC n c' h
  | _ => rfl

theorem PRef.append {P Q P' Q' : List Instr} (h1 : PRef P Q) (h2 : PRef P' Q') :
    PRef (P ++ P') (Q ++ Q') := by
  intro C C' hC n c h
  simp only [execL_append] at h ⊢
  have h0 := bind_ne_err h
  rw [h1 C C' hC n c h0]
  cases hx : execL C n P c with
  | next c' => rw [hx] at h; exact h2 C C' hC n c' h
  | _ => rfl

/-- Refinement with the same oracle on both sides, from every configuration. -/
def SRef (P Q : List Instr) : Prop :=
  ∀ C n c, execL C n P c ≠ .err → execL C n Q c = execL C n P c

/-- A same-oracle refinement is a refinement (the refined oracle is pushed into `P`). -/
theorem PRef.of_sref {P Q : List Instr} (h : SRef P Q) : PRef P Q := by
  intro C C' hC n c hP
  have h1 : execL C' n P c = execL C n P c := execL_ref hC n P c hP
  have h2 : execL C' n P c ≠ .err := by rw [h1]; exact hP
  rw [h C' n c h2, h1]

theorem PRef.trans {P Q R : List Instr} (h1 : PRef P Q) (h2 : SRef Q R) : PRef P R := by
  intro C C' hC n c hP
  have hQ := h1 C C' hC n c hP
  have hQne : execL C' n Q c ≠ .err := by rw [hQ]; exact hP
  rw [h2 C' n c hQne, hQ]

theorem PRef.trans' {P Q R : List Instr} (h1 : PRef P Q) (h2 : PRef Q R) : PRef P R := by
  intro C C' hC n c hP
  have hQ := h1 C C' hC n c hP
  have hQne : execL C' n Q c ≠ .err := by rw [hQ]; exact hP
  rw [h2 C' C' (CRef.refl C') n c hQne, hQ]

/-! ## Congruence through structured control -/

theorem IRef.block {b b' : List Instr} (h : PRef b b') : IRef (.block b) (.block b') := by
  intro C C' hC n c hx
  simp only [execI] at hx ⊢
  rw [h C C' hC n c (exitBlock_err hx)]

theorem IRef.loop {b b' : List Instr} (h : PRef b b') : IRef (.loop b) (.loop b') := by
  intro C C' hC n c hx
  simp only [execI] at hx ⊢
  exact loopIter_ref (fun c hc => h C C' hC n c hc) n c hx

theorem IRef.ite {t t' e e' : List Instr} (ht : PRef t t') (he : PRef e e') :
    IRef (.ite t e) (.ite t' e') := by
  intro C C' hC n c hx
  simp only [execI] at hx ⊢
  cases hs : c.stack with
  | nil => rfl
  | cons v s =>
    rw [hs] at hx
    simp only at hx ⊢
    by_cases hv : v % 2 ^ 32 ≠ 0
    · simp only [if_pos hv] at hx ⊢; rw [ht C C' hC n _ (exitBlock_err hx)]
    · simp only [if_neg hv] at hx ⊢; rw [he C C' hC n _ (exitBlock_err hx)]

/-! ## Functions and modules -/

/-- Function refinement: the same signature, and every call refines, with every pair of
refining oracles. -/
def FRef (f f' : Fn) : Prop :=
  f'.params.length = f.params.length ∧ f'.results.length = f.results.length ∧
  ∀ C C', CRef C C' → ∀ n args m g, runFn C n f args m g ≠ .err →
    runFn C' n f' args m g = runFn C n f args m g

/-- A body refinement gives a function refinement (locals may differ: `runFn` starts every
local at the argument or 0 whatever its declared type). -/
theorem FRef.of_body {f f' : Fn} (hp : f'.params.length = f.params.length)
    (hr : f'.results = f.results) (hb : PRef f.body f'.body) : FRef f f' := by
  refine ⟨hp, by rw [hr], ?_⟩
  intro C C' hC n args m g h
  simp only [runFn] at h ⊢
  have hne : execL C n f.body { stack := [], locals := initLocals args, globals := g, mem := m } ≠ .err := by
    intro he; rw [he] at h; exact h rfl
  rw [hb C C' hC n _ hne, hr]

theorem modCall_ref (M M' : Module) (host : Nat → List Nat → Mem → (Nat → Nat) → COut)
    (hi : M'.imports = M.imports) (ha : M'.importArity = M.importArity)
    (hl : M'.funcs.length = M.funcs.length)
    (hf : ∀ (k : Nat) (f : Fn), M.funcs[k]? = some f → ∃ f', M'.funcs[k]? = some f' ∧ FRef f f') :
    ∀ n f args m g, modCall M host n f args m g ≠ .err →
      modCall M' host n f args m g = modCall M host n f args m g := by
  have harity : M'.arity = M.arity := by
    funext f
    simp only [Module.arity, hi, ha]
    split
    · rfl
    · cases h : M.funcs[f - M.imports]? with
      | none =>
        have : M'.funcs[f - M.imports]? = none := by
          rw [List.getElem?_eq_none_iff] at h ⊢; omega
        rw [this]
      | some fn =>
        obtain ⟨f', h', hr⟩ := hf _ fn h
        rw [h']; simp [hr.1, hr.2.1]
  intro n
  induction n with
  | zero => intro f args m g h; simp [modCall] at h
  | succ n ih =>
    intro f args m g h
    simp only [modCall, hi] at h ⊢
    split
    · rfl
    · rename_i hlt
      rw [if_neg hlt] at h
      cases hk : M.funcs[f - M.imports]? with
      | none => rw [hk] at h; exact absurd rfl h
      | some fn =>
        rw [hk] at h
        obtain ⟨f', h', hr⟩ := hf _ fn hk
        rw [h']
        simp only
        rw [hr.1]
        split
        · rename_i hlen
          simp only [if_pos hlen] at h
          have hC : CRef { call := modCall M host n, arity := M.arity }
              { call := modCall M' host n, arity := M'.arity } :=
            ⟨harity, fun f args m g h => ih f args m g h⟩
          exact hr.2.2 _ _ hC n args m g h
        · rename_i hlen
          simp only [if_neg hlen] at h; exact absurd rfl h

end Clever.Backend.Wasm
