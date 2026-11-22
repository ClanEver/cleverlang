import Clever.Backend.WasmPasses.Coalesce
import Clever.Backend.WasmProofs.Base

/-!
# Clever.Backend.WasmProofs.Coalesce — local coalescing is correct

`WasmDirect.coalesce` renames locals by a map `ρ` that a greedy colouring proposes, and keeps
the renaming only if the ownership analysis `chkL` accepts it. This file proves that an
accepted renaming refines the function (`coalesce_fref`), for every argument list (also one
longer than the parameters, whose extra values start the declared locals), every oracle
and every amount of fuel.

The invariant (`Inv ρ o c c'`): the original configuration `c` and the renamed one `c'`
have the same stack, globals and memory, and every local `x` that owns its slot in `o`
(`ownOf o (ρ x) = some x`) has its value there: `c'.locals (ρ x) = c.locals x`. A run of
code the checker accepts ends with the invariant of its fallthrough ownership, or of the
ownership its branch target expects (`CORel`).
-/

namespace Clever.Backend.Wasm

open Clever.Backend.WasmDirect

/-! ## Ownership lists -/

theorem ownOf_keepKeys (p : Nat → Bool) :
    ∀ (o : Own) (s : Nat), ownOf (keepKeys p o) s = if p s then ownOf o s else none
  | [], s => by simp [keepKeys, ownOf]
  | (s', y) :: o, s => by
    have ih := ownOf_keepKeys p o s
    simp only [keepKeys] at ih ⊢
    rw [List.filter_cons]
    by_cases hp : p s' = true
    · simp only [hp, ite_true, ownOf]
      by_cases hs : s' = s
      · subst hs; simp [hp]
      · simp only [hs, ite_false]; exact ih
    · simp only [hp, ownOf]
      by_cases hs : s' = s
      · subst hs; simp only [Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; simp [hp]
      · simp only [hs, ite_false, Bool.false_eq_true]; exact ih

theorem ownOf_ownSet (o : Own) (s x t : Nat) :
    ownOf (ownSet o s x) t = if s = t then some x else ownOf o t := by
  simp only [ownSet, ownOf]
  by_cases h : s = t
  · simp [h]
  · simp only [h, ite_false]
    rw [ownOf_keepKeys]
    have : (t != s) = true := by simp; exact fun h' => h h'.symm
    simp [this]

theorem ownOf_some_mem : ∀ (o : Own) (s y : Nat), ownOf o s = some y → ∃ y', (s, y') ∈ o
  | [], s, y, h => by simp [ownOf] at h
  | (s', y') :: o, s, y, h => by
    simp only [ownOf] at h
    by_cases hs : s' = s
    · subst hs; exact ⟨y', List.mem_cons_self⟩
    · simp only [hs, ite_false] at h
      obtain ⟨y'', h''⟩ := ownOf_some_mem o s y h
      exact ⟨y'', List.mem_cons_of_mem _ h''⟩

/-- `t ⊑ o`: every owner of `t` is an owner in `o`. -/
def OwnLe (t o : Own) : Prop := ∀ s y, ownOf t s = some y → ownOf o s = some y

/-- `ownMap` looks up what `ownOf` does. -/
theorem ownMap_get (o : Own) (s : Nat) : (ownMap o)[s]? = ownOf o s := by
  induction o with
  | nil => simp [ownMap, ownOf]
  | cons e o ih =>
    obtain ⟨s', y⟩ := e
    simp only [ownMap, List.foldr_cons] at ih ⊢
    rw [Std.TreeMap.getElem?_insert, ih]
    simp only [ownOf]
    by_cases h : s' = s
    · subst h; simp
    · have hc : compare s' s ≠ .eq := by rw [Ne, Nat.compare_eq_eq]; exact h
      simp [hc, h]

theorem subOwn_le {t cur : Own} (h : subOwn t cur = true) : OwnLe t cur := by
  intro s y hs
  obtain ⟨y', hm⟩ := ownOf_some_mem t s y hs
  simp only [subOwn, List.all_eq_true, ownMap_get] at h
  have := h _ hm
  simp only [beq_iff_eq] at this
  rw [this, hs]

theorem ownOf_keepKeys_le (p : Nat → Bool) (o : Own) : OwnLe (keepKeys p o) o := by
  intro s y h
  rw [ownOf_keepKeys] at h
  by_cases hp : p s = true
  · simpa [hp] using h
  · simp [hp] at h

theorem meetOwn_le_left (a b : Own) : OwnLe (meetOwn a b) a := by
  unfold meetOwn
  exact ownOf_keepKeys_le _ a

theorem meetOwn_le_right (a b : Own) : OwnLe (meetOwn a b) b := by
  intro s y h
  simp only [meetOwn, ownMap_get] at h
  rw [ownOf_keepKeys] at h
  by_cases hp : ((ownOf a s).isSome && ownOf a s == ownOf b s) = true
  · simp only [hp, ite_true] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rw [← hp.2, h]
  · simp [hp] at h

theorem entryOwn_le (ρ : Nat → Nat) (o : Own) (b : List Instr) : OwnLe (entryOwn ρ o b) o := by
  unfold entryOwn
  exact ownOf_keepKeys_le _ o

theorem OwnLe.trans {a b c : Own} (h1 : OwnLe a b) (h2 : OwnLe b c) : OwnLe a c :=
  fun s y h => h2 s y (h1 s y h)

theorem OwnLe.refl (a : Own) : OwnLe a a := fun _ _ h => h

theorem OwnLe.nil (a : Own) : OwnLe [] a := fun _ _ h => by simp [ownOf] at h

/-! ## The invariant -/

/-- The renamed configuration `c'` agrees with the original `c` on everything but locals,
and every owner holds its value. -/
def Inv (ρ : Nat → Nat) (o : Own) (c c' : Cfg) : Prop :=
  c'.stack = c.stack ∧ c'.globals = c.globals ∧ c'.mem = c.mem ∧
    ∀ x, ownOf o (ρ x) = some x → c'.locals (ρ x) = c.locals x

theorem Inv.mono {ρ : Nat → Nat} {o t : Own} {c c' : Cfg} (h : Inv ρ o c c') (hle : OwnLe t o) :
    Inv ρ t c c' :=
  ⟨h.1, h.2.1, h.2.2.1, fun x hx => h.2.2.2 x (hle _ _ hx)⟩

/-- How a run of the original code and of the renamed code relate: when the original does
not fail, both end the same way, with the invariant of the fallthrough ownership `o`, of
the ownership a branch target expects (`L`), or none (a return: only the stack, globals
and memory matter). -/
def CORel (ρ : Nat → Nat) (L : List Own) (o : Own) (r r' : Out) : Prop :=
  r ≠ .err →
    match r, r' with
    | .next c, .next c' => Inv ρ o c c'
    | .br d c, .br d' c' => d' = d ∧ Inv ρ (L.getD d []) c c'
    | .ret c, .ret c' => Inv ρ [] c c'
    | .trap, .trap => True
    | _, _ => False

/-! ## Instructions that do not touch locals -/

def Out.withLocals (o : Out) (l : Nat → Nat) : Out :=
  match o with
  | .next c => .next { c with locals := l }
  | .br d c => .br d { c with locals := l }
  | .ret c => .ret { c with locals := l }
  | o => o

/-- The instructions that neither touch locals nor branch. -/
def Instr.plain : Instr → Bool
  | .const .. | .num _ | .select _ | .drop | .gget _ | .gset _ | .load .. | .store ..
  | .memCopy | .memFill | .memSize | .memGrow | .call _ | .unreachable => true
  | _ => false

theorem step_plain_locals (C : Ctx) (i : Instr) (hi : i.plain = true) (c : Cfg) (l : Nat → Nat) :
    step C i { c with locals := l } = (step C i c).withLocals l := by
  rcases c with ⟨st, lo, gl, me⟩
  cases i <;> simp only [Instr.plain, Bool.false_eq_true] at hi <;> simp only [step]
  all_goals first
    | rfl
    | (split <;> (try split) <;> (try split) <;> simp_all [Out.withLocals, Cfg.setGlobal])

theorem step_plain_kind (C : Ctx) (i : Instr) (hi : i.plain = true) (c : Cfg) :
    (∃ c1, step C i c = .next c1 ∧ c1.locals = c.locals) ∨ step C i c = .trap ∨
      step C i c = .err := by
  rcases c with ⟨st, lo, gl, me⟩
  cases i <;> simp only [Instr.plain, Bool.false_eq_true] at hi <;> simp only [step]
  all_goals first
    | (left; exact ⟨_, rfl, rfl⟩)
    | (right; right; rfl)
    | (right; left; rfl)
    | (simp; done)
    | (split <;> (try split) <;> (try split) <;> simp_all [Cfg.setGlobal])

theorem cfg_eq_of_inv {ρ : Nat → Nat} {o : Own} {c c' : Cfg} (h : Inv ρ o c c') :
    c' = { c with locals := c'.locals } := by
  rcases c with ⟨st, lo, gl, me⟩
  rcases c' with ⟨st', lo', gl', me'⟩
  obtain ⟨h1, h2, h3, _⟩ := h
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

theorem plain_rel (ρ : Nat → Nat) {C C' : Ctx} (hC : CRef C C') (i : Instr) (hi : i.plain = true)
    (L : List Own) (o : Own) (c c' : Cfg) (hI : Inv ρ o c c') :
    CORel ρ L o (step C i c) (step C' i c') := by
  intro hne
  have hc' := cfg_eq_of_inv hI
  have hloc : step C i c' = (step C i c).withLocals c'.locals := by
    rw [hc']; exact step_plain_locals C i hi c _
  rcases step_plain_kind C i hi c with ⟨c1, h1, hl⟩ | ht | he
  · rw [h1] at hloc
    have hn : step C i c' ≠ .err := by rw [hloc]; simp [Out.withLocals]
    rw [step_ref hC i c' hn, hloc, h1]
    simp only [Out.withLocals]
    refine ⟨rfl, rfl, rfl, fun x hx => ?_⟩
    rw [hl]; exact hI.2.2.2 x hx
  · rw [ht] at hloc
    have hn : step C i c' ≠ .err := by rw [hloc]; simp [Out.withLocals]
    rw [step_ref hC i c' hn, hloc, ht]
    simp [Out.withLocals]
  · exact absurd he hne

/-! ## Code without branches to a label never branches to it -/

theorem step_br_only (C : Ctx) (i : Instr) (c c1 : Cfg) (d : Nat) (h : step C i c = .br d c1) :
    i = .br d ∨ i = .brIf d := by
  by_cases hp : i.plain = true
  · rcases step_plain_kind C i hp c with ⟨c2, h2, _⟩ | h2 | h2 <;> rw [h2] at h <;> cases h
  cases i with
  | br d' => simp only [step] at h; cases h; exact .inl rfl
  | brIf d' =>
    simp only [step] at h
    split at h
    · split at h
      · cases h; exact .inr rfl
      · cases h
    · cases h
  | get x => simp [step] at h
  | set x => simp only [step] at h; split at h <;> cases h
  | tee x => simp only [step] at h; split at h <;> cases h
  | ret => simp [step] at h
  | block b => simp [step] at h
  | loop b => simp [step] at h
  | ite t e => simp [step] at h
  | _ => simp [Instr.plain] at hp

theorem exitBlock_br {r : Out} {d : Nat} {c : Cfg} (h : r.exitBlock = .br d c) : r = .br (d + 1) c := by
  cases r with
  | br d' c' => cases d' with
    | zero => simp [Out.exitBlock] at h
    | succ d' => simp only [Out.exitBlock] at h; cases h; rfl
  | _ => simp [Out.exitBlock] at h

theorem loopIter_br {body : Cfg → Out} {d : Nat}
    (hb : ∀ c c1, body c ≠ .br (d + 1) c1) : ∀ k c c1, loopIter body k c ≠ .br d c1 := by
  intro k
  induction k with
  | zero => intro c c1 h; simp [loopIter] at h
  | succ k ih =>
    intro c c1 h
    simp only [loopIter] at h
    cases hbc : body c with
    | br d' c' =>
      rw [hbc] at h
      cases d' with
      | zero => exact ih c' c1 h
      | succ d' =>
        simp only at h; cases h; exact hb c c1 hbc
    | _ => rw [hbc] at h; cases h

theorem noBr_cons {d : Nat} {i : Instr} {is : List Instr} (h : noBr d (i :: is) = true) :
    noBr d [i] = true ∧ noBr d is = true := by
  cases i <;> simp_all [noBr]

mutual
theorem noBr_execI (C : Ctx) (n : Nat) :
    ∀ (i : Instr) (d : Nat) (c c1 : Cfg), noBr d [i] = true → execI C n i c ≠ .br d c1
  | .block b, d, c, c1, h, he => by
    simp only [noBr, Bool.and_true] at h
    simp only [execI] at he
    exact noBr_execL C n b (d + 1) c c1 h (exitBlock_br he)
  | .loop b, d, c, c1, h, he => by
    simp only [noBr, Bool.and_true] at h
    simp only [execI] at he
    exact loopIter_br (fun c c1 => noBr_execL C n b (d + 1) c c1 h) n c c1 he
  | .ite t e, d, c, c1, h, he => by
    simp only [noBr, Bool.and_true, Bool.and_eq_true] at h
    simp only [execI] at he
    split at he
    · split at he
      · exact noBr_execL C n t (d + 1) _ c1 h.1 (exitBlock_br he)
      · exact noBr_execL C n e (d + 1) _ c1 h.2 (exitBlock_br he)
    · cases he
  | .br d', d, c, c1, h, he => by
    simp only [noBr, Bool.and_true, bne_iff_ne, ne_eq] at h
    simp only [execI, step] at he; cases he; exact h rfl
  | .brIf d', d, c, c1, h, he => by
    simp only [noBr, Bool.and_true, bne_iff_ne, ne_eq] at h
    simp only [execI] at he
    rcases step_br_only C _ c c1 d he with h' | h' <;> cases h' <;> exact h rfl
  | .const t k, d, c, c1, _, he => by
    simp only [execI] at he; rcases step_br_only C _ c c1 d he with h' | h' <;> cases h'
  | .num op, d, c, c1, _, he => by
    simp only [execI] at he; rcases step_br_only C _ c c1 d he with h' | h' <;> cases h'
  | .select t, d, c, c1, _, he => by
    simp only [execI] at he; rcases step_br_only C _ c c1 d he with h' | h' <;> cases h'
  | .drop, d, c, c1, _, he => by
    simp only [execI] at he; rcases step_br_only C _ c c1 d he with h' | h' <;> cases h'
  | .get x, d, c, c1, _, he => by
    simp only [execI] at he; rcases step_br_only C _ c c1 d he with h' | h' <;> cases h'
  | .set x, d, c, c1, _, he => by
    simp only [execI] at he; rcases step_br_only C _ c c1 d he with h' | h' <;> cases h'
  | .tee x, d, c, c1, _, he => by
    simp only [execI] at he; rcases step_br_only C _ c c1 d he with h' | h' <;> cases h'
  | .gget x, d, c, c1, _, he => by
    simp only [execI] at he; rcases step_br_only C _ c c1 d he with h' | h' <;> cases h'
  | .gset x, d, c, c1, _, he => by
    simp only [execI] at he; rcases step_br_only C _ c c1 d he with h' | h' <;> cases h'
  | .load k o, d, c, c1, _, he => by
    simp only [execI] at he; rcases step_br_only C _ c c1 d he with h' | h' <;> cases h'
  | .store k o, d, c, c1, _, he => by
    simp only [execI] at he; rcases step_br_only C _ c c1 d he with h' | h' <;> cases h'
  | .memCopy, d, c, c1, _, he => by
    simp only [execI] at he; rcases step_br_only C _ c c1 d he with h' | h' <;> cases h'
  | .memFill, d, c, c1, _, he => by
    simp only [execI] at he; rcases step_br_only C _ c c1 d he with h' | h' <;> cases h'
  | .memSize, d, c, c1, _, he => by
    simp only [execI] at he; rcases step_br_only C _ c c1 d he with h' | h' <;> cases h'
  | .memGrow, d, c, c1, _, he => by
    simp only [execI] at he; rcases step_br_only C _ c c1 d he with h' | h' <;> cases h'
  | .ret, d, c, c1, _, he => by
    simp only [execI] at he; rcases step_br_only C _ c c1 d he with h' | h' <;> cases h'
  | .unreachable, d, c, c1, _, he => by
    simp only [execI] at he; rcases step_br_only C _ c c1 d he with h' | h' <;> cases h'
  | .call f, d, c, c1, _, he => by
    simp only [execI] at he; rcases step_br_only C _ c c1 d he with h' | h' <;> cases h'

theorem noBr_execL (C : Ctx) (n : Nat) :
    ∀ (is : List Instr) (d : Nat) (c c1 : Cfg), noBr d is = true → execL C n is c ≠ .br d c1
  | [], d, c, c1, _, he => by simp [execL] at he
  | i :: is, d, c, c1, h, he => by
    have h := noBr_cons h
    rw [execL_cons] at he
    cases hx : execI C n i c with
    | next c' =>
      rw [hx] at he
      exact noBr_execL C n is d c' c1 h.2 he
    | br d' c' =>
      rw [hx] at he
      simp only [Out.bind_br] at he
      cases he
      exact noBr_execI C n i d c c1 h.1 hx
    | _ => rw [hx] at he; cases he
end

/-! ## Soundness of the checker -/

def Instr.nested : Instr → Bool
  | .block _ | .loop _ | .ite _ _ => true
  | _ => false

theorem Inv.pop {ρ : Nat → Nat} {o : Own} {c c' : Cfg} (h : Inv ρ o c c') (s : List Nat) :
    Inv ρ o { c with stack := s } { c' with stack := s } :=
  ⟨rfl, h.2.1, h.2.2.1, h.2.2.2⟩

theorem Inv.setLocal {ρ : Nat → Nat} {o : Own} {c c' : Cfg} (h : Inv ρ o c c') (x v : Nat) :
    Inv ρ (ownSet o (ρ x) x) (c.setLocal x v) (c'.setLocal (ρ x) v) := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun y hy => ?_⟩
  simp only [Cfg.setLocal]
  rw [ownOf_ownSet] at hy
  by_cases h1 : ρ x = ρ y
  · simp only [h1, ite_true, Option.some.injEq] at hy
    subst hy; simp
  · simp only [h1, ite_false] at hy
    have hyx : y ≠ x := fun e => h1 (by rw [e])
    simp only [Ne.symm h1, ite_false, hyx]
    exact h.2.2.2 y hy

theorem flat_sound (ρ : Nat → Nat) {C C' : Ctx} (hC : CRef C C') (n : Nat) (i : Instr)
    (hf : i.nested = false) (L : List Own) (o o' : Own) (c c' : Cfg)
    (hk : chkI ρ L o i = some o') (hI : Inv ρ o c c') :
    CORel ρ L o' (execI C n i c) (execI C' n (renI ρ i) c') := by
  by_cases hp : i.plain = true
  · have hk' : o = o' := by
      cases i <;> simp [Instr.plain] at hp <;> simpa [chkI] using hk
    have hr : renI ρ i = i := by cases i <;> simp [Instr.plain] at hp <;> rfl
    have he : ∀ C n c, execI C n i c = step C i c := by
      cases i <;> simp [Instr.plain] at hp <;> intros <;> rfl
    subst hk'
    rw [hr, he, he]
    exact plain_rel ρ hC i hp L o c c' hI
  cases i with
  | get x =>
    simp only [chkI] at hk
    split at hk
    · rename_i hown
      simp only [Option.some.injEq] at hk
      subst hk
      intro _
      simp only [execI, step, renI, Cfg.push]
      exact ⟨by rw [hI.1, hI.2.2.2 x hown], hI.2.1, hI.2.2.1, hI.2.2.2⟩
    · cases hk
  | set x =>
    simp only [chkI, Option.some.injEq] at hk
    subst hk
    intro hne
    simp only [execI, renI] at hne ⊢
    simp only [step] at hne ⊢
    rw [hI.1]
    cases hs : c.stack with
    | nil => rw [hs] at hne; exact absurd rfl hne
    | cons v s =>
      simp only
      exact (hI.pop s).setLocal x v
  | tee x =>
    simp only [chkI, Option.some.injEq] at hk
    subst hk
    intro hne
    simp only [execI, renI] at hne ⊢
    simp only [step] at hne ⊢
    rw [hI.1]
    cases hs : c.stack with
    | nil => rw [hs] at hne; exact absurd rfl hne
    | cons v s =>
      simp only
      exact hI.setLocal x v
  | br d =>
    simp only [chkI] at hk
    split at hk
    · rename_i hsub
      simp only [Option.some.injEq] at hk
      subst hk
      intro _
      simp only [execI, step, renI]
      exact ⟨by trivial, hI.mono (subOwn_le hsub)⟩
    · cases hk
  | brIf d =>
    simp only [chkI] at hk
    split at hk
    · rename_i hsub
      simp only [Option.some.injEq] at hk
      subst hk
      intro hne
      simp only [execI, renI] at hne ⊢
      simp only [step] at hne ⊢
      rw [hI.1]
      cases hs : c.stack with
      | nil => rw [hs] at hne; exact absurd rfl hne
      | cons v s =>
        try simp only
        by_cases hv : v % 2 ^ 32 ≠ 0
        · rw [ite_eq_left hv, ite_eq_left hv]
          exact ⟨by trivial, (hI.pop s).mono (subOwn_le hsub)⟩
        · rw [ite_eq_right hv, ite_eq_right hv]
          exact hI.pop s
    · cases hk
  | ret =>
    simp only [chkI, Option.some.injEq] at hk
    subst hk
    intro _
    simp only [execI, step, renI]
    exact hI.mono (OwnLe.nil _)
  | block b => simp [Instr.nested] at hf
  | loop b => simp [Instr.nested] at hf
  | ite t e => simp [Instr.nested] at hf
  | _ => simp [Instr.plain] at hp

theorem exitBlock_rel {ρ : Nat → Nat} {L : List Own} {oe oend o' : Own} {r r' : Out}
    (h : CORel ρ (oe :: L) oend r r') (hN : OwnLe o' oend)
    (hB : (∀ c, r ≠ .br 0 c) ∨ OwnLe o' oe) :
    CORel ρ L o' r.exitBlock r'.exitBlock := by
  intro hne
  have hr : r ≠ .err := exitBlock_err hne
  have h := h hr
  cases r with
  | next c =>
    cases r' <;> simp only at h
    exact h.mono hN
  | br d c =>
    cases r' with
    | br d' c' =>
      simp only at h
      obtain ⟨hd, hi⟩ := h
      subst hd
      cases d' with
      | zero =>
        simp only [Out.exitBlock]
        rcases hB with hB | hB
        · exact absurd rfl (hB c)
        · exact hi.mono hB
      | succ d =>
        simp only [Out.exitBlock]
        exact ⟨by trivial, hi⟩
    | _ => simp only at h
  | ret c =>
    cases r' <;> simp only at h
    exact h
  | trap =>
    cases r' <;> simp only at h
    simp [Out.exitBlock]
  | err => exact absurd rfl hr

theorem loop_rel {ρ : Nat → Nat} {L : List Own} {oe o' : Own} {body body' : Cfg → Out}
    (hb : ∀ c c', Inv ρ oe c c' → CORel ρ (oe :: L) o' (body c) (body' c')) :
    ∀ k c c', Inv ρ oe c c' → CORel ρ L o' (loopIter body k c) (loopIter body' k c') := by
  intro k
  induction k with
  | zero => intro c c' _ hne; simp [loopIter] at hne
  | succ k ih =>
    intro c c' hI hne
    simp only [loopIter] at hne ⊢
    have hbe : body c ≠ .err := by intro he; rw [he] at hne; exact hne rfl
    have h := hb c c' hI hbe
    revert hne h
    cases body c with
    | next c1 =>
      cases body' c' <;> simp only <;> intro _ h <;> first | exact h | exact absurd h id
    | br d c1 =>
      cases body' c' with
      | br d' c1' =>
        intro hne h
        obtain ⟨hd, hi⟩ := h
        subst hd
        cases d' with
        | zero => exact ih c1 c1' hi hne
        | succ d => simp only; exact ⟨by trivial, hi⟩
      | _ => intro _ h; exact absurd h id
    | ret c1 =>
      cases body' c' <;> simp only <;> intro _ h <;> first | exact h | exact absurd h id
    | trap =>
      cases body' c' <;> simp only <;> intro _ h <;> first | exact h | exact absurd h id
    | err => intro hne; exact absurd rfl hne

theorem CORel.bind {ρ : Nat → Nat} {L : List Own} {o1 o' : Own} {r r' : Out}
    {k k' : Cfg → Out} (h : CORel ρ L o1 r r')
    (hk : ∀ c c', Inv ρ o1 c c' → CORel ρ L o' (k c) (k' c')) :
    CORel ρ L o' (r.bind k) (r'.bind k') := by
  intro hne
  have hr : r ≠ .err := bind_ne_err hne
  have h := h hr
  cases r with
  | next c =>
    cases r' <;> simp only at h
    exact hk c _ h hne
  | br d c => cases r' <;> simp only at h; exact h
  | ret c => cases r' <;> simp only at h; exact h
  | trap => cases r' <;> simp only at h; simp
  | err => exact absurd rfl hr

mutual
theorem chkI_sound (ρ : Nat → Nat) {C C' : Ctx} (hC : CRef C C') (n : Nat) :
    ∀ (i : Instr) (L : List Own) (o o' : Own) (c c' : Cfg),
      chkI ρ L o i = some o' → Inv ρ o c c' →
      CORel ρ L o' (execI C n i c) (execI C' n (renI ρ i) c')
  | .block b, L, o, o', c, c', hk, hI => by
    simp only [chkI] at hk
    cases hb : chkL ρ (blockTarget ρ (entryOwn ρ o b) b :: L) (entryOwn ρ o b) b with
    | none => rw [hb] at hk; cases hk
    | some oend =>
      rw [hb] at hk
      simp only [Option.some.injEq] at hk
      subst hk
      simp only [execI, renI]
      have h := chkL_sound ρ hC n b _ _ _ c c' hb (hI.mono (entryOwn_le ρ o b))
      by_cases hn : noBr 0 b = true
      · simp only [hn, ite_true]
        exact exitBlock_rel h (OwnLe.refl _) (.inl fun c1 => noBr_execL C n b 0 c c1 hn)
      · simp only [hn]
        exact exitBlock_rel h (meetOwn_le_right _ _) (.inr (meetOwn_le_left _ _))
  | .loop b, L, o, o', c, c', hk, hI => by
    simp only [chkI] at hk
    simp only [execI, renI]
    exact loop_rel (fun c c' h => chkL_sound ρ hC n b _ _ _ c c' hk h) n c c'
      (hI.mono (entryOwn_le ρ o b))
  | .ite t e, L, o, o', c, c', hk, hI => by
    simp only [chkI] at hk
    have hle : OwnLe (entryOwn ρ (entryOwn ρ o t) e) o :=
      (entryOwn_le _ _ _).trans (entryOwn_le _ _ _)
    cases ht : chkL ρ (entryOwn ρ (entryOwn ρ o t) e :: L) (entryOwn ρ (entryOwn ρ o t) e) t with
    | none => rw [ht] at hk; cases hk
    | some ot =>
      cases he : chkL ρ (entryOwn ρ (entryOwn ρ o t) e :: L) (entryOwn ρ (entryOwn ρ o t) e) e with
      | none => rw [ht, he] at hk; cases hk
      | some oe' =>
        rw [ht, he] at hk
        simp only [Option.some.injEq] at hk
        subst hk
        intro hne
        simp only [execI, renI] at hne ⊢
        rw [hI.1]
        cases hs : c.stack with
        | nil => rw [hs] at hne; exact absurd rfl hne
        | cons v s =>
          rw [hs] at hne
          try simp only at hne ⊢
          have hIs := (hI.pop s).mono hle
          by_cases hv : v % 2 ^ 32 ≠ 0
          · rw [ite_eq_left hv] at hne; rw [ite_eq_left hv, ite_eq_left hv]
            have h := chkL_sound ρ hC n t _ _ _ _ _ ht hIs
            by_cases hn : (noBr 0 t && noBr 0 e) = true
            · simp only [hn, ite_true]
              simp only [Bool.and_eq_true] at hn
              exact exitBlock_rel h (meetOwn_le_left _ _)
                (.inl fun c1 => noBr_execL C n t 0 _ c1 hn.1) hne
            · simp only [hn]
              exact exitBlock_rel h ((meetOwn_le_right _ _).trans (meetOwn_le_left _ _))
                (.inr (meetOwn_le_left _ _)) hne
          · rw [ite_eq_right hv] at hne; rw [ite_eq_right hv, ite_eq_right hv]
            have h := chkL_sound ρ hC n e _ _ _ _ _ he hIs
            by_cases hn : (noBr 0 t && noBr 0 e) = true
            · simp only [hn, ite_true]
              simp only [Bool.and_eq_true] at hn
              exact exitBlock_rel h (meetOwn_le_right _ _)
                (.inl fun c1 => noBr_execL C n e 0 _ c1 hn.2) hne
            · simp only [hn]
              exact exitBlock_rel h ((meetOwn_le_right _ _).trans (meetOwn_le_right _ _))
                (.inr (meetOwn_le_left _ _)) hne
  | .const t k, L, o, o', c, c', hk, hI => flat_sound ρ hC n _ rfl L o o' c c' hk hI
  | .num op, L, o, o', c, c', hk, hI => flat_sound ρ hC n _ rfl L o o' c c' hk hI
  | .select t, L, o, o', c, c', hk, hI => flat_sound ρ hC n _ rfl L o o' c c' hk hI
  | .drop, L, o, o', c, c', hk, hI => flat_sound ρ hC n _ rfl L o o' c c' hk hI
  | .get x, L, o, o', c, c', hk, hI => flat_sound ρ hC n _ rfl L o o' c c' hk hI
  | .set x, L, o, o', c, c', hk, hI => flat_sound ρ hC n _ rfl L o o' c c' hk hI
  | .tee x, L, o, o', c, c', hk, hI => flat_sound ρ hC n _ rfl L o o' c c' hk hI
  | .gget x, L, o, o', c, c', hk, hI => flat_sound ρ hC n _ rfl L o o' c c' hk hI
  | .gset x, L, o, o', c, c', hk, hI => flat_sound ρ hC n _ rfl L o o' c c' hk hI
  | .load k off, L, o, o', c, c', hk, hI => flat_sound ρ hC n _ rfl L o o' c c' hk hI
  | .store k off, L, o, o', c, c', hk, hI => flat_sound ρ hC n _ rfl L o o' c c' hk hI
  | .memCopy, L, o, o', c, c', hk, hI => flat_sound ρ hC n _ rfl L o o' c c' hk hI
  | .memFill, L, o, o', c, c', hk, hI => flat_sound ρ hC n _ rfl L o o' c c' hk hI
  | .memSize, L, o, o', c, c', hk, hI => flat_sound ρ hC n _ rfl L o o' c c' hk hI
  | .memGrow, L, o, o', c, c', hk, hI => flat_sound ρ hC n _ rfl L o o' c c' hk hI
  | .br d, L, o, o', c, c', hk, hI => flat_sound ρ hC n _ rfl L o o' c c' hk hI
  | .brIf d, L, o, o', c, c', hk, hI => flat_sound ρ hC n _ rfl L o o' c c' hk hI
  | .ret, L, o, o', c, c', hk, hI => flat_sound ρ hC n _ rfl L o o' c c' hk hI
  | .unreachable, L, o, o', c, c', hk, hI => flat_sound ρ hC n _ rfl L o o' c c' hk hI
  | .call f, L, o, o', c, c', hk, hI => flat_sound ρ hC n _ rfl L o o' c c' hk hI

theorem chkL_sound (ρ : Nat → Nat) {C C' : Ctx} (hC : CRef C C') (n : Nat) :
    ∀ (is : List Instr) (L : List Own) (o o' : Own) (c c' : Cfg),
      chkL ρ L o is = some o' → Inv ρ o c c' →
      CORel ρ L o' (execL C n is c) (execL C' n (renL ρ is) c')
  | [], L, o, o', c, c', hk, hI => by
    simp only [chkL, Option.some.injEq] at hk
    subst hk
    intro _
    simp only [execL, renL]
    exact hI
  | i :: is, L, o, o', c, c', hk, hI => by
    simp only [chkL] at hk
    cases h1 : chkI ρ L o i with
    | none => rw [h1] at hk; cases hk
    | some o1 =>
      rw [h1] at hk
      simp only at hk
      simp only [renL]
      rw [execL_cons, execL_cons]
      exact (chkI_sound ρ hC n i L o o1 c c' h1 hI).bind
        (fun c1 c1' h => chkL_sound ρ hC n is L o1 o' c1 c1' hk h)
end

/-! ## Functions -/

theorem ownOf_diag : ∀ (l : List Nat) (s y : Nat), ownOf (l.map fun p => (p, p)) s = some y → s = y
  | [], s, y, h => by simp [ownOf] at h
  | p :: l, s, y, h => by
    simp only [List.map_cons, ownOf] at h
    by_cases hp : p = s
    · subst hp; simp only [ite_true, Option.some.injEq] at h; exact h
    · simp only [hp, ite_false] at h; exact ownOf_diag l s y h

/-- A renaming the checker accepts refines the function. -/
theorem renamed_fref (params results locals tys : List VT) (body : List Instr) (f : Nat → Nat)
    (hchk : (chkL f [[]] ((List.range params.length).map fun p => (p, p)) body).isSome = true) :
    FRef { params, results, locals, body }
         { params, results, locals := tys, body := renL f body } := by
  refine ⟨rfl, rfl, ?_⟩
  intro C C' hC n args m g h
  obtain ⟨oend, hk⟩ := Option.isSome_iff_exists.mp hchk
  have hI : Inv f ((List.range params.length).map fun p => (p, p))
      { stack := [], locals := initLocals args, globals := g, mem := m }
      { stack := [], locals := initLocals args, globals := g, mem := m } :=
    ⟨rfl, rfl, rfl, fun x hx => by rw [ownOf_diag _ _ _ hx]⟩
  have hR := chkL_sound f hC n body [[]] _ oend _ _ hk hI
  simp only [runFn] at h ⊢
  generalize execL C n body { stack := [], locals := initLocals args, globals := g, mem := m } = r
    at hR h
  generalize execL C' n (renL f body) { stack := [], locals := initLocals args, globals := g, mem := m } = r'
    at hR
  have hr : r ≠ .err := by intro he; subst he; exact h rfl
  have hR := hR hr
  cases r with
  | next c1 =>
    cases r' <;> simp only at hR
    obtain ⟨h1, h2, h3, _⟩ := hR
    simp only [Out.exitBlock, h1, h2, h3]
  | br d c1 =>
    cases r' with
    | br d' c1' =>
      simp only at hR
      obtain ⟨hd, h1, h2, h3, _⟩ := hR
      subst hd
      cases d' with
      | zero => simp only [Out.exitBlock, h1, h2, h3]
      | succ d => simp [Out.exitBlock] at h
    | _ => simp only at hR
  | ret c1 =>
    cases r' <;> simp only at hR
    obtain ⟨h1, h2, h3, _⟩ := hR
    simp only [Out.exitBlock, h1, h2, h3]
  | trap => cases r' <;> simp only at hR; rfl
  | err => exact absurd rfl hr

theorem coalesce_cases (params locals : List VT) (body : List Instr) :
    WasmDirect.coalesce params locals body = (locals, body) ∨
      ∃ (f : Nat → Nat) (tys : List VT),
        WasmDirect.coalesce params locals body = (tys, renL f body) ∧
        (chkL f [[]] ((List.range params.length).map fun p => (p, p)) body).isSome = true := by
  unfold WasmDirect.coalesce
  dsimp only
  split
  · rename_i h; exact .inr ⟨_, _, rfl, h⟩
  · exact .inl rfl

/-- **Local coalescing is correct**: the coalesced function refines the original one, with
every pair of refining oracles, for every argument list, memory, globals and fuel. -/
theorem coalesce_fref (params results locals : List VT) (body : List Instr) :
    FRef { params, results, locals, body }
         { params, results, locals := (WasmDirect.coalesce params locals body).1,
           body := (WasmDirect.coalesce params locals body).2 } := by
  rcases coalesce_cases params locals body with h | ⟨f, tys, h, hchk⟩
  · rw [h]
    exact FRef.of_body rfl rfl (PRef.refl body)
  · rw [h]
    exact renamed_fref params results locals tys body f hchk

end Clever.Backend.Wasm
