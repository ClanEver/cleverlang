import Clever.Kernel.Rec.FromCore
import Clever.Kernel.Rec.CoreSem
import Clever.Kernel.Rec.Lim
import Clever.Kernel.FromCoreSound

/-!
# Clever.Kernel.Rec.FromCoreSound — the data kernel's translation preserves Core's meaning

`Clever/Kernel/Rec/FromCore.lean` translates Core laws into the data kernel's terms. This file
proves that, on the data fragment of Core, the translated claim means what the Core claim
means (`Clever/Kernel/Rec/CoreSem.lean`), traps included — the counterpart for the data kernel
of `Clever/Kernel/FromCoreSound.lean`:

* `law_sound`: when `lawM` translates a law of the fragment (`fragLaw`), at argument values
  each of its parameter's type, encoded as kernel values (`enc`), the claim evaluates — in the
  signature of any later state `sf` of the translation (`Ext`), the one the law is checked in,
  under its least fixed point (`cT`, `Clever/Kernel/Rec/Lim.lean`) — to `true`, `false` or a
  trap exactly when the Core claim does (`law_sound_den`: the same with the kernel's fuel);
* `law_valid`: a law whose kernel claim is proven (holds at every typed assignment) never
  evaluates to `false` and never traps in Core.

The fragment (`fragE`): Booleans, words (`U8`..`U128`, `I8`..`I128` as bits), `Unit`, tuples,
records and enums (`T?`, `Result`): literals, locals, constants, the unsigned and Boolean
operators, `&&`/`||`, equality of data, unsigned conversions, `if`, blocks with `val`/`var`,
assignments to locals, `when` (at least one arm, with or without `else`), constructors, fields
of records and of variants, `unreachable` and `!!`. A law outside the fragment is translated as
before; this file claims nothing about it.

## How

The translation is a structural recursion on a budget (`expr fuel …`); the proof is an
induction on it (`All n`), one statement per translation function, as in the word proof. A
Core value and the term the translation holds for it are related by `Rel`: the term evaluates
to the value's encoding (`enc`: a tuple or a record is nested pairs, the last component
unpaired; variant `k` of an enum is `tag d k` of the tuple of its fields, `d` the datatype the
translation registered for the enum), and its kernel type agrees with the value where the
translation reads it (`TyOK`). A trap of the Core expression is a trap of one of the effects
the translation recorded, or of the term itself, which then `mayFail`s (so `record` recorded it).

Terms are evaluated with a callee `C` that never runs out of fuel (`NoMore`; in the end `cT S`
for the final signature `S`), so the translation's terms may call the functions of the
signature: the Core functions it translated (`St.userFns`), its join points and helpers. What
the proof keeps of the state along a step (`Step`): datatypes and functions are only added, an
entry once made is never changed (`FP`), terms call only functions registered so far
(`cbelow`, so `record`'s view of which helpers are total agrees with the final one, `TP`). What
a step's meaning rests on (`GP`): the final state extends it (`Ext`; the open frames `O`
excepted), and every Core function registered is called right up to the Core fuel at hand
(`CallOK`, `CallRel`). Each Core function the translation finishes is called right one fuel
further (`Good`, kept by every step: `GS`); `callOK_all` is the induction on Core's fuel that
ties the two.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Clever.Kernel.Rec.FromCoreSound

open Clever.Core
open Clever.Kernel.Rec
open Clever.Kernel.Rec.FromCore
open Clever.Kernel.Rec.CoreSem (DV VEnv)
open Clever.Kernel.CoreSem (R)

/-! ## The state monad of the translation -/

theorem bind_ok {α β} {x : M α} {f : α → M β} {s s'' : St} {b : β}
    (h : (x >>= f) s = .ok (b, s'')) : ∃ a s', x s = .ok (a, s') ∧ f a s' = .ok (b, s'') := by
  simp only [bind, StateT.bind] at h
  cases hx : x s with
  | error e => simp only [hx, Except.bind] at h; cases h
  | ok p =>
    obtain ⟨a, s'⟩ := p
    refine ⟨a, s', rfl, ?_⟩
    simpa only [hx, Except.bind] using h

theorem map_ok {α β} {f : α → β} {x : M α} {s s' : St} {b : β}
    (h : (f <$> x) s = .ok (b, s')) : ∃ a, x s = .ok (a, s') ∧ b = f a := by
  simp only [Functor.map, StateT.map] at h
  cases hx : x s with
  | error e => simp only [hx, bind, Except.bind] at h; cases h
  | ok p =>
    obtain ⟨a, s1⟩ := p
    simp only [hx, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨a, rfl, rfl⟩

theorem pure_ok {α} {a b : α} {s s' : St} (h : (pure a : M α) s = .ok (b, s')) : b = a ∧ s' = s := by
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem get_ok {s a s' : St} (h : (get : M St) s = .ok (a, s')) : a = s ∧ s' = s := by
  simp only [get, getThe, MonadStateOf.get, StateT.get, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem set_ok {s s1 s' : St} {u : PUnit} (h : (set s1 : M PUnit) s = .ok (u, s')) : s' = s1 := by
  simp only [set, MonadStateOf.set, StateT.set, pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at h
  exact h.2.symm

theorem modify_ok {s s' : St} {f : St → St} {u : PUnit} (h : (modify f : M PUnit) s = .ok (u, s')) :
    s' = f s := by
  simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  exact h.2.symm

theorem throw_ne {α} {e : String} {s : St} {p : α × St} : ¬ ((throw e : M α) s = .ok p) := by
  simp [throw, throwThe, MonadExceptOf.throw, StateT.lift, bind, Except.bind]

theorem refuse_ne {α} {e : String} {s : St} {p : α × St} : ¬ ((refuse e : M α) s = .ok p) :=
  throw_ne

theorem tooDeep_ne {α} {s : St} {p : α × St} : ¬ ((tooDeep : M α) s = .ok p) := throw_ne

/-! ## Evaluation with a callee that never runs out of fuel

Terms are evaluated with a callee `C` that never answers `.more`: in the end `cT S`, the least
fixed point of the final signature with divergence a trap (`Clever/Kernel/Rec/Lim.lean`), which
unfolds exactly (`Unf`). A value or a trap under it is what the kernel's fuel semantics says
(`cT_ok_den`, `holds_cT`). -/

/-- A callee whose calls never answer `.more`. -/
class NoMore (C : Nat → Val → Res) : Prop where
  ne : ∀ f x, C f x ≠ .more

instance (S : Sig) : NoMore (cT S) := ⟨cT_ne_more S⟩

/-- A term's meaning under the callee `C`. -/
abbrev ev (C : Nat → Val → Res) (A : Env) (t : Tm) : Res := denWith C A t

/-- `mayFailT`, where the functions `T` names are total (in the end: the sequence helpers of
the final signature, `totalIn`). -/
abbrev mayFail0 (T : Nat → Bool) (t : Tm) : Bool := mayFailT T t

variable {C : Nat → Val → Res} [NoMore C] {Tot : Nat → Bool} {sf : St} {G : String → Bool}

theorem ofOption_ne_more (o : Option Val) : Res.ofOption o ≠ .more := by
  cases o <;> simp [Res.ofOption]

theorem bind_ne_more {r : Res} {f : Val → Res} (hr : r ≠ .more) (hf : ∀ v, f v ≠ .more) :
    r.bind f ≠ .more := by
  cases r <;> simp_all [Res.bind]

theorem ev_ne_more (A : Env) : ∀ t : Tm, ev C A t ≠ .more := by
  intro t
  induction t with
  | var i => simp [ev, denWith]
  | lit v => simp [ev, denWith]
  | trap T => simp [ev, denWith]
  | op1 o a ih => exact bind_ne_more ih (fun _ => ofOption_ne_more _)
  | op2 o a b iha ihb =>
    exact bind_ne_more iha (fun _ => bind_ne_more ihb (fun _ => ofOption_ne_more _))
  | ite c a b ihc iha ihb =>
    refine bind_ne_more ihc (fun x => ?_)
    cases x with
    | bool b => cases b <;> assumption
    | _ => simp [Res.sel]
  | call f a ih => exact bind_ne_more ih (fun _ => NoMore.ne _ _)

/-- Fewer total functions: more terms may fail. -/
theorem mayFailT_anti {t1 t2 : Nat → Bool} (h : ∀ f, t1 f = true → t2 f = true) :
    ∀ t : Tm, mayFailT t2 t = true → mayFailT t1 t = true := by
  intro t
  induction t with
  | var i | lit v => simp [mayFailT]
  | trap T => simp [mayFailT]
  | op1 o a ih =>
    simp only [mayFailT, Bool.or_eq_true]
    intro h; rcases h with h | h
    · exact .inl h
    · exact .inr (ih h)
  | op2 o a b iha ihb =>
    simp only [mayFailT, Bool.or_eq_true]
    intro h; rcases h with h | h
    · exact .inl (iha h)
    · exact .inr (ihb h)
  | ite c a b ihc iha ihb =>
    simp only [mayFailT, Bool.or_eq_true]
    intro h; rcases h with (h | h) | h
    · exact .inl (.inl (ihc h))
    · exact .inl (.inr (iha h))
    · exact .inr (ihb h)
  | call f a ih =>
    simp only [mayFailT, Bool.or_eq_true, Bool.not_eq_true']
    intro hh; rcases hh with hh | hh
    · cases h1 : t1 f
      · exact .inl rfl
      · rw [h f h1] at hh; cases hh
    · exact .inr (ih hh)

/-- The term calls only functions below `n` (those registered so far). -/
def cbelow (n : Nat) : Tm → Bool
  | .var _ | .lit _ | .trap _ => true
  | .op1 _ a => cbelow n a
  | .op2 _ a b => cbelow n a && cbelow n b
  | .ite c a b => cbelow n c && cbelow n a && cbelow n b
  | .call f a => decide (f < n) && cbelow n a

theorem cb_mono {n n' : Nat} (h : n ≤ n') : ∀ t : Tm, cbelow n t = true → cbelow n' t = true := by
  intro t
  induction t with
  | var i | lit v | trap T => intro _; rfl
  | op1 o a ih => exact ih
  | op2 o a b iha ihb =>
    simp only [cbelow, Bool.and_eq_true]; exact fun h => ⟨iha h.1, ihb h.2⟩
  | ite c a b ihc iha ihb =>
    simp only [cbelow, Bool.and_eq_true]; exact fun h => ⟨⟨ihc h.1.1, iha h.1.2⟩, ihb h.2⟩
  | call f a ih =>
    simp only [cbelow, Bool.and_eq_true, decide_eq_true_eq]; exact fun h => ⟨by omega, ih h.2⟩

/-- Which functions `record` takes for total at state `s` (the sequence helpers). -/
abbrev totalIn (s : St) (f : Nat) : Bool := totalFn s f

/-- The functions of `s` are total exactly where `T` says. -/
def TP (T : Nat → Bool) (s : St) : Prop := ∀ f, f < s.fns.size → totalIn s f = T f

theorem mf_eq {T : Nat → Bool} {s : St} (hT : TP T s) :
    ∀ t : Tm, cbelow s.fns.size t = true → mayFailT (totalIn s) t = mayFail0 T t := by
  intro t
  induction t with
  | var i | lit v | trap T => intro _; rfl
  | op1 o a ih => intro h; simp only [mayFailT, mayFail0] at ih ⊢; rw [ih h]
  | op2 o a b iha ihb =>
    intro h; simp only [cbelow, Bool.and_eq_true] at h
    simp only [mayFailT, mayFail0] at iha ihb ⊢; rw [iha h.1, ihb h.2]
  | ite c a b ihc iha ihb =>
    intro h; simp only [cbelow, Bool.and_eq_true] at h
    simp only [mayFailT, mayFail0] at ihc iha ihb ⊢; rw [ihc h.1.1, iha h.1.2, ihb h.2]
  | call f a ih =>
    intro h; simp only [cbelow, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [mayFailT, mayFail0] at ih ⊢; rw [ih h.2, hT f h.1]
/-! ## Values as kernel values -/

/-- A tuple of values: nested pairs, the last one unpaired (`tupleTm`). -/
def tupV : List Val → Val
  | [] => .unit
  | [v] => v
  | v :: vs => .pair v (tupV vs)

/-- The datatype the translation registered for an enum type (keys `K`, `St.datas`). -/
def dIdx (K : List CTy) (t : CTy) : Nat := (K.findIdx? (tyEq · (eraseTyT t))).getD 0

mutual
/-- A Core value as the kernel value the translation gives it. -/
def enc (K : List CTy) : DV → Val
  | .bool b => .bool b
  | .word w n => .bv w.bits (BitVec.ofNat w.bits n)
  | .unit => .unit
  | .tup vs => tupV (encs K vs)
  | .vnt t k fs => .tag (dIdx K t) k (tupV (encs K fs))
  | .seq ety xs => listLit (dIdx K (.buf ety)) (encs K xs)
def encs (K : List CTy) : List DV → List Val
  | [] => []
  | v :: vs => enc K v :: encs K vs
end

mutual
/-- The kernel type the translation holds for a value agrees with it where the translation
reads it: a Boolean is `.bool`, a `w`-bit word `.bv w` (and its number is below `2^w`), a
tuple's components agree, a sequence's type is the datatype registered for `.buf ety`. -/
def TyOK (K : List CTy) : RTy → DV → Prop
  | T, .bool _ => T = .bool
  | T, .word w n => T = .bv w.bits ∧ n < 2 ^ w.bits
  | _, .unit => True
  | T, .tup vs => TyOKs K T vs
  | _, .vnt .. => True
  | T, .seq ety _ => ∃ d, T = .data d ∧ K.findIdx? (tyEq · (.buf (eraseTyT ety))) = some d
def TyOKs (K : List CTy) : RTy → List DV → Prop
  | _, [] => True
  | T, [v] => TyOK K T v
  | T, v :: v' :: vs => ∃ A B, T = .pair A B ∧ TyOK K A v ∧ TyOKs K B (v' :: vs)
end

/-! ## Association lists -/

theorem lookup_filter {β} (l : List (String × β)) (x y : String) :
    (l.filter (·.1 != x)).lookup y = if y = x then none else l.lookup y := by
  induction l with
  | nil => simp [List.lookup]
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    by_cases hax : a = x
    · subst hax
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false, ih,
        List.lookup_cons]
      by_cases hy : y = a
      · simp [hy]
      · have : (y == a) = false := by simpa using hy
        simp [hy, this]
    · have hb : (a != x) = true := by simpa using hax
      simp only [List.filter_cons, hb, ite_true, List.lookup_cons, ih]
      by_cases hy : y = x
      · subst hy
        have : (y == a) = false := by simp; exact fun h => hax h.symm
        simp [this]
      · simp [hy]

theorem lookup_set {β} (l : List (String × β)) (x y : String) (v : β) :
    ((x, v) :: l.filter (·.1 != x)).lookup y = if y = x then some v else l.lookup y := by
  simp only [List.lookup_cons, lookup_filter]
  by_cases h : y = x
  · simp [h]
  · have : (y == x) = false := by simpa using h
    simp [h, this]

theorem lookup_mapv {β γ} (l : List (String × β)) (f : String → β → γ) (y : String) :
    (l.map fun (p : String × β) => (p.1, f p.1 p.2)).lookup y = (l.lookup y).map (f y) := by
  induction l with
  | nil => simp [List.lookup]
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    simp only [List.map_cons, List.lookup_cons, ih]
    by_cases h : y = a
    · subst h; simp
    · have : (y == a) = false := by simpa using h
      simp [this]

theorem restoreV_lookup (saved env : VEnv) (y : String) :
    (CoreSem.restore saved env).lookup y = (saved.lookup y).map fun v0 => (env.lookup y).getD v0 := by
  have := lookup_mapv saved (fun x v0 => (env.lookup x).getD v0) y
  simpa [CoreSem.restore] using this

theorem restoreT_lookup (saved env : List (String × TT)) (y : String) :
    (saved.map fun (p : String × TT) => (p.1, (env.lookup p.1).getD p.2)).lookup y =
      (saved.lookup y).map fun v0 => (env.lookup y).getD v0 :=
  lookup_mapv saved (fun x v0 => (env.lookup x).getD v0) y

theorem mem_of_lookup {β} {l : List (String × β)} {x : String} {v : β} (h : l.lookup x = some v) :
    (x, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    simp only [List.lookup_cons] at h
    by_cases hx : x = a
    · subst hx; simp at h; subst h; simp
    · have : (x == a) = false := by simpa using hx
      simp only [this] at h
      exact List.mem_cons_of_mem _ (ih h)

/-! ## What a translated term means -/

/-- A Core value and the term the translation holds for it. -/
def Rel (C : Nat → Val → Res) (K : List CTy) (A : Env) (v : DV) (t : TT) : Prop :=
  ev C A t.tm = .ok (enc K v) ∧ TyOK K t.ty v

/-- The locals: the same names, related values. -/
def EnvRel (C : Nat → Val → Res) (K : List CTy) (A : Env) (ρ : VEnv) (env : List (String × TT)) : Prop :=
  ∀ x, match ρ.lookup x, env.lookup x with
    | some v, some t => Rel C K A v t
    | none, none => True
    | _, _ => False

def okR : Res → Bool
  | .ok _ => true
  | _ => false

/-- Every effect evaluates. -/
def allOk (C : Nat → Val → Res) (A : Env) (l : List Tm) : Bool := l.all fun t => okR (ev C A t)

/-- How an expression's translation and its evaluation agree: a value is the term's, a trap is
an effect's or the term's (which then `mayFail`s, so `record` keeps it). -/
def OutE (C : Nat → Val → Res) (T : Nat → Bool) (K : List CTy) (A : Env) (res : R (DV × VEnv))
    (s : St) (r : TT) : Prop :=
  match res with
  | .ok (v, ρ') => allOk C A s.eff.toList = true ∧ Rel C K A v r ∧ EnvRel C K A ρ' s.env
  | .trap => allOk C A s.eff.toList = false ∨ (ev C A r.tm = .trap ∧ mayFail0 T r.tm = true)
  | .err => True

/-- The same for statements (no value: a trap is in the effects). -/
def OutS (C : Nat → Val → Res) (K : List CTy) (A : Env) (res : R VEnv) (s : St) : Prop :=
  match res with
  | .ok ρ' => allOk C A s.eff.toList = true ∧ EnvRel C K A ρ' s.env
  | .trap => allOk C A s.eff.toList = false
  | .err => True

/-- The keys of the datatypes registered so far (`tyOf`). -/
def keys (s : St) : List CTy := s.datas.toList.map (·.1)

/-- Datatypes are only appended (existing entries keep both key and payload). -/
def DExt (s s' : St) : Prop := ∃ l, s'.datas.toList = s.datas.toList ++ l

theorem DExt.refl (s : St) : DExt s s := ⟨[], by simp⟩

theorem DExt.trans {s1 s2 s3 : St} (h1 : DExt s1 s2) (h2 : DExt s2 s3) : DExt s1 s3 := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2; exact ⟨a ++ b, by rw [hb, ha, List.append_assoc]⟩

theorem DExt.of_eq {s s' : St} (hd : s'.datas = s.datas) : DExt s s' := ⟨[], by simp [hd]⟩

theorem DExt.keys {s s' : St} (h : DExt s s') : ∃ l, keys s' = keys s ++ l := by
  obtain ⟨l, hl⟩ := h; exact ⟨l.map (·.1), by simp [FromCoreSound.keys, hl]⟩

theorem DExt.size {s s' : St} (h : DExt s s') : s.datas.size ≤ s'.datas.size := by
  obtain ⟨l, hl⟩ := h
  have := congrArg List.length hl
  simp at this; omega

theorem DExt.same {s s' : St} (h : DExt s s') {k : Nat} (hk : k < s.datas.size) :
    s'.datas[k]? = s.datas[k]? := by
  obtain ⟨l, hl⟩ := h
  rw [← Array.getElem?_toList, ← Array.getElem?_toList, hl, List.getElem?_append_left (by simp [hk])]

/-- Every list datatype entry in `s` maps its element type `e` to a matching kernel type `E`. -/
def DatasOK (p : Program) (K : List CTy) (s : St) : Prop :=
  ∀ d e E, s.datas[d]? = some (Clever.Core.Ty.buf e, [Clever.Kernel.Rec.Ty.unit, Clever.Kernel.Rec.Ty.pair E (Clever.Kernel.Rec.Ty.data d)]) →
    ∀ v, CoreSem.hasTy p e v = true → TyOK K E v

theorem DatasOK.empty (p : Program) (K : List CTy) : DatasOK p K {} := by
  intro d e E h; simp at h

/-- Every sequence helper registered in `s.helpers` has the matching body at its index in `s.fns`. -/
def HelpersOK (s : St) : Prop :=
  ∀ nm i, (nm, i) ∈ s.helpers →
    (∀ d : Nat, nm = s!"$len{d}" → ∃ fn, s.fns[i]? = some (nm, fn) ∧
      fn.body = .ite (isNilTm v0) (u64 0) (.op2 (.bin .add) (.call i (tailTm v0)) (u64 1))) ∧
    (∀ d : Nat, nm = s!"$get{d}" → ∃ fn E, s.fns[i]? = some (nm, fn) ∧
      fn.body = .ite (isNilTm (.op1 .fst v0)) (.trap E)
        (.ite (.eq (.op1 .snd v0) (u64 0)) (headTm (.op1 .fst v0))
          (.call i (pairTm (tailTm (.op1 .fst v0)) (.op2 (.bin .sub) (.op1 .snd v0) (u64 1)))))) ∧
    (∀ d : Nat, nm = s!"$set{d}" → ∃ fn, s.fns[i]? = some (nm, fn) ∧
      fn.body = .ite (isNilTm (.op1 .fst v0)) (.trap (.data d))
        (.ite (.eq (.op1 .fst (.op1 .snd v0)) (u64 0))
          (consTm d (.op1 .snd (.op1 .snd v0)) (tailTm (.op1 .fst v0)))
          (consTm d (headTm (.op1 .fst v0))
            (.call i (pairTm (tailTm (.op1 .fst v0))
              (pairTm (.op2 (.bin .sub) (.op1 .fst (.op1 .snd v0)) (u64 1))
                (.op1 .snd (.op1 .snd v0)))))))) ∧
    (∀ d : Nat, nm = s!"$app{d}" → ∃ fn, s.fns[i]? = some (nm, fn) ∧
      fn.body = .ite (isNilTm (.op1 .fst v0)) (.op1 .snd v0)
        (consTm d (headTm (.op1 .fst v0)) (.call i (pairTm (tailTm (.op1 .fst v0)) (.op1 .snd v0))))) ∧
    (∀ d : Nat, nm = s!"$take{d}" → ∃ fn, s.fns[i]? = some (nm, fn) ∧
      fn.body = .ite (isNilTm (.op1 .fst v0)) (nilTm d)
        (.ite (.eq (.op1 .snd v0) (u64 0)) (nilTm d)
          (consTm d (headTm (.op1 .fst v0))
            (.call i (pairTm (tailTm (.op1 .fst v0)) (.op2 (.bin .sub) (.op1 .snd v0) (u64 1))))))) ∧
    (∀ d : Nat, nm = s!"$drop{d}" → ∃ fn, s.fns[i]? = some (nm, fn) ∧
      fn.body = .ite (.eq (.op1 .snd v0) (u64 0)) (.op1 .fst v0)
        (.ite (isNilTm (.op1 .fst v0)) (nilTm d)
          (.call i (pairTm (tailTm (.op1 .fst v0)) (.op2 (.bin .sub) (.op1 .snd v0) (u64 1)))))) ∧
    (∀ d : Nat, nm = s!"$rep{d}" → ∃ fn, s.fns[i]? = some (nm, fn) ∧
      fn.body = .ite (.eq (.op1 .fst v0) (u64 0)) (nilTm d)
        (consTm d (.op1 .snd v0)
          (.call i (pairTm (.op2 (.bin .sub) (.op1 .fst v0) (u64 1)) (.op1 .snd v0)))))

theorem HelpersOK.empty : HelpersOK {} := by
  intro nm i h; simp at h

/-- The functions only grow: the entries made so far stay as they are (an entry is set once,
by the frame that pushed it, before the frame ends, so a step that starts after the push leaves
it alone), and so do the Core functions registered so far. -/
structure FP (s s' : St) : Prop where
  size : s.fns.size ≤ s'.fns.size
  same : ∀ i, i < s.fns.size → s'.fns[i]? = s.fns[i]?
  users : ∀ g i, s.userFns.lookup g = some i → s'.userFns.lookup g = some i
  helpers : ∃ l, s'.helpers = l ++ s.helpers ∧ ∀ e ∈ l, s.fns.size ≤ e.2 ∧ e.2 < s'.fns.size
  /-- A Core function registered in the step has an entry of its name. -/
  uname : ∀ g i, s'.userFns.lookup g = some i → s.userFns.lookup g = some i ∨ (s'.fns[i]?).map (·.1) = some g
  /-- Only entries made in the step are certified in it. -/
  cert : ∀ j ∈ s'.cert, j ∈ s.cert ∨ (s.fns.size ≤ j ∧ j < s'.fns.size)
  memo : s'.memo = s.memo
  /-- A Core function registered in the step has a new entry. -/
  ufresh : ∀ g i, s'.userFns.lookup g = some i → s.userFns.lookup g = some i ∨ s.fns.size ≤ i

theorem FP.refl (s : St) : FP s s :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ h => h, ⟨[], by simp⟩, fun _ _ h => .inl h, fun _ h => .inl h, rfl,
   fun _ _ h => .inl h⟩

theorem FP.trans {s1 s2 s3 : St} (h1 : FP s1 s2) (h2 : FP s2 s3) : FP s1 s3 := by
  obtain ⟨l1, e1, b1⟩ := h1.helpers
  obtain ⟨l2, e2, b2⟩ := h2.helpers
  refine ⟨Nat.le_trans h1.size h2.size, fun i hi => by rw [h2.same i (by have := h1.size; omega), h1.same i hi],
   fun g i h => h2.users g i (h1.users g i h),
   ⟨l2 ++ l1, by rw [e2, e1, List.append_assoc], fun e he => by
     rcases List.mem_append.1 he with he | he
     · exact ⟨Nat.le_trans h1.size (b2 e he).1, (b2 e he).2⟩
     · exact ⟨(b1 e he).1, Nat.lt_of_lt_of_le (b1 e he).2 h2.size⟩⟩, fun g i h => ?_, fun j hj => ?_, by rw [h2.memo, h1.memo], fun g i h => ?_⟩
  · rcases h2.uname g i h with h | h
    · rcases h1.uname g i h with h' | h'
      · exact .inl h'
      · right
        have hi : i < s2.fns.size := by
          cases hx : s2.fns[i]? with
          | none => rw [hx] at h'; cases h'
          | some _ => exact (Array.getElem?_eq_some_iff.1 hx).1
        rw [h2.same i hi]; exact h'
    · exact .inr h
  · rcases h2.cert j hj with h | ⟨ha, hb⟩
    · rcases h1.cert j h with h' | ⟨ha', hb'⟩
      · exact .inl h'
      · exact .inr ⟨ha', Nat.lt_of_lt_of_le hb' h2.size⟩
    · exact .inr ⟨Nat.le_trans h1.size ha, hb⟩
  · rcases h2.ufresh g i h with h | h
    · exact h1.ufresh g i h
    · exact .inr (Nat.le_trans h1.size h)

theorem FP.of_eq {s s' : St} (hf : s'.fns = s.fns) (hu : s'.userFns = s.userFns)
    (hh : s'.helpers = s.helpers := by rfl) (hc : s'.cert = s.cert := by rfl)
    (hm : s'.memo = s.memo := by rfl) : FP s s' :=
  ⟨by rw [hf]; exact Nat.le_refl _, fun _ _ => by rw [hf], fun _ _ h => by rw [hu]; exact h,
   ⟨[], by rw [hh]; rfl, by simp⟩, fun _ _ h => .inl (by rw [← hu]; exact h),
   fun _ h => .inl (by rw [← hc]; exact h), hm, fun _ _ h => .inl (by rw [← hu]; exact h)⟩

theorem FP.hw {s s' : St} (h : FP s s') (hw : ∀ e ∈ s.helpers, e.2 < s.fns.size) :
    ∀ e ∈ s'.helpers, e.2 < s'.fns.size := by
  intro e he
  obtain ⟨lh, ehl, bhl⟩ := h.helpers
  rw [ehl] at he
  rcases List.mem_append.1 he with h' | h'
  · exact (bhl e h').2
  · exact Nat.lt_of_lt_of_le (hw e h') h.size

/-- What every step of the translation keeps: datatypes are only added, effects only appended,
functions only added. -/
structure Step (s s' : St) : Prop where
  dext : DExt s s'
  eff : ∃ l, s'.eff.toList = s.eff.toList ++ l
  fns : FP s s'

theorem Step.keys {s s' : St} (h : Step s s') : ∃ l, keys s' = keys s ++ l := h.dext.keys

theorem Step.refl (s : St) : Step s s := ⟨DExt.refl s, ⟨[], by simp⟩, FP.refl s⟩

theorem Step.trans {s1 s2 s3 : St} (h1 : Step s1 s2) (h2 : Step s2 s3) : Step s1 s3 := by
  obtain ⟨d1, ⟨b, hb⟩, f1⟩ := h1
  obtain ⟨d2, ⟨d, hd⟩, f2⟩ := h2
  exact ⟨d1.trans d2, ⟨b ++ d, by rw [hd, hb, List.append_assoc]⟩, f1.trans f2⟩

theorem keysExt_trans {s1 s2 s3 : St} (h1 : ∃ l, keys s2 = keys s1 ++ l) (h2 : ∃ l, keys s3 = keys s2 ++ l) :
    ∃ l, keys s3 = keys s1 ++ l := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2; exact ⟨a ++ b, by rw [hb, ha, List.append_assoc]⟩

/-- Terms of the locals and the effects call only functions registered so far, and every effect
may fail (it was recorded because it may). -/
def NC (T : Nat → Bool) (s : St) : Prop :=
  (∀ p ∈ s.env, cbelow s.fns.size p.2.tm = true) ∧ (∀ t ∈ s.eff.toList, cbelow s.fns.size t = true) ∧
    (∀ t ∈ s.eff.toList, mayFail0 T t = true) ∧ (∀ e ∈ s.helpers, e.2 < s.fns.size)

theorem NC.grow {T : Nat → Bool} {s s' : St} (h : NC T s) (he : s'.env = s.env) (hf : s'.eff = s.eff)
    (hn : s.fns.size ≤ s'.fns.size) (hh : s'.helpers = s.helpers := by rfl) : NC T s' :=
  ⟨by rw [he]; exact fun p hp => cb_mono hn _ (h.1 p hp),
   by rw [hf]; exact fun t ht => cb_mono hn _ (h.2.1 t ht),
   by rw [hf]; exact h.2.2.1,
   by rw [hh]; exact fun e he => Nat.lt_of_lt_of_le (h.2.2.2 e he) hn⟩

/-- `K` extends the keys of `s`: the datatypes the translation registers later. -/
def KPre (s : St) (K : List CTy) : Prop := ∃ l, K = keys s ++ l

theorem KPre.of_step {s s' : St} {K : List CTy} (h : Step s s') (hK : KPre s' K) : KPre s K := by
  obtain ⟨a, ha⟩ := h.keys
  obtain ⟨b, hb⟩ := hK
  exact ⟨a ++ b, by rw [hb, ha, List.append_assoc]⟩

theorem kpre_of_keys {s1 s2 : St} {K : List CTy} (h : ∃ l, keys s2 = keys s1 ++ l) (hK : KPre s2 K) :
    KPre s1 K := by
  obtain ⟨a, ha⟩ := h; obtain ⟨b, hb⟩ := hK; exact ⟨a ++ b, by rw [hb, ha, List.append_assoc]⟩

/-- Totality at an index is decided by the entry's name and the helpers registered at it: a
later state that keeps the name and registers helpers only at new indices agrees. -/
theorem totalIn_eq {s s' : St} {f : Nat} (hf : f < s.fns.size)
    (hname : (s'.fns[f]?).map (·.1) = (s.fns[f]?).map (·.1))
    (hh : ∃ l, s'.helpers = l ++ s.helpers ∧ ∀ e ∈ l, s.fns.size ≤ e.2) :
    totalIn s' f = totalIn s f := by
  obtain ⟨l, hl, hb⟩ := hh
  unfold totalIn totalFn
  cases hx : s.fns[f]? with
  | none => rw [Array.getElem?_eq_getElem hf] at hx; cases hx
  | some e =>
    obtain ⟨n, fn⟩ := e
    rw [hx] at hname
    cases hy : s'.fns[f]? with
    | none => rw [hy] at hname; cases hname
    | some e' =>
      obtain ⟨n', fn'⟩ := e'
      rw [hy] at hname
      simp only [Option.map_some, Option.some.injEq] at hname
      subst hname
      have : l.contains (n', f) = false := by
        rw [Bool.eq_false_iff]; intro hc
        have := hb _ (List.elem_iff.1 hc)
        simp at this; omega
      simp only []
      rw [hl, List.contains_append, this, Bool.false_or]

theorem totalIn_fp {s s' : St} (h : FP s s') {f : Nat} (hf : f < s.fns.size) :
    totalIn s' f = totalIn s f :=
  totalIn_eq hf (by rw [h.same f hf]) (by obtain ⟨l, e, b⟩ := h.helpers; exact ⟨l, e, fun x hx => (b x hx).1⟩)

theorem TP.of_fp {T : Nat → Bool} {s s' : St} (h : FP s s') (hT : TP T s') : TP T s := by
  intro f hf
  rw [← totalIn_fp h hf]
  exact hT f (by have := h.size; omega)

theorem TP.of_step {T : Nat → Bool} {s s' : St} (h : Step s s') (hT : TP T s') : TP T s :=
  TP.of_fp h.fns hT

/-! ### The final state, and the Core functions in it

The signature a law is checked in is that of a later state `sf` of the translation (all laws of
a program share one signature). `Ext sf O s`: `sf` extends `s`; the entries `s` has finished —
all but the frames `O` still being made, each pushed before the step at hand began — are `sf`'s,
and every entry keeps its name and types. -/

def hd (e : String × Fn) : String × Ty × Ty := (e.1, e.2.arg, e.2.ret)

structure Ext (sf : St) (O : List Nat) (s : St) : Prop where
  size : s.fns.size ≤ sf.fns.size
  same : ∀ i, i < s.fns.size → i ∉ O → sf.fns[i]? = s.fns[i]?
  head : ∀ i, i < s.fns.size → (sf.fns[i]?).map hd = (s.fns[i]?).map hd
  users : ∀ g i, s.userFns.lookup g = some i → sf.userFns.lookup g = some i
  helpers : ∃ l, sf.helpers = l ++ s.helpers ∧ ∀ e ∈ l, s.fns.size ≤ e.2
  dsame : ∀ k, k < s.datas.size → sf.datas[k]? = s.datas[k]?

theorem Ext.of_fp {sf : St} {O : List Nat} {s s' : St} (hd : DExt s s') (h : FP s s')
    (he : Ext sf O s') : Ext sf O s := by
  obtain ⟨l1, e1, b1⟩ := h.helpers
  obtain ⟨l2, e2, b2⟩ := he.helpers
  exact ⟨Nat.le_trans h.size he.size,
   fun i hi hO => by rw [he.same i (by have := h.size; omega) hO, h.same i hi],
   fun i hi => by rw [he.head i (by have := h.size; omega), h.same i hi],
   fun g i hg => he.users g i (h.users g i hg),
   ⟨l2 ++ l1, by rw [e2, e1, List.append_assoc], fun e hm => by
     rcases List.mem_append.1 hm with hm | hm
     · exact Nat.le_trans h.size (b2 e hm)
     · exact (b1 e hm).1⟩,
   fun k hk => by rw [he.dsame k (Nat.lt_of_lt_of_le hk hd.size), hd.same hk]⟩

/-- The result type of entry `i` of `sf`. -/
def retOf (sf : St) (i : Nat) : RTy := ((sf.fns[i]?).map (·.2.ret)).getD .unit

/-- Core's call of `g` at fuel `m` (at arguments of its parameters' types) and the callee's answer
at entry `i` agree (including `&mut` final values packed into the result tuple). -/
def CallRel (C : Nat → Val → Res) (sf : St) (p : Program) (K : List CTy) (m : Nat) (g : String)
    (i : Nat) : Prop :=
  ∀ vs, match CoreSem.callFnMut m p g vs with
    | .ok (v, ms) =>
      let res := if ms.isEmpty then v else .tup (v :: ms)
      C i (tupV (encs K vs)) = .ok (enc K res) ∧ TyOK K (retOf sf i) res
    | .trap => C i (tupV (encs K vs)) = .trap
    | .err => True

/-- Every Core function registered in `s` is called right, at fuel up to `m`. -/
def CallOK (C : Nat → Val → Res) (sf : St) (p : Program) (K : List CTy) (m : Nat) (s : St) : Prop :=
  ∀ g i, s.userFns.lookup g = some i → ∀ m', m' ≤ m → CallRel C sf p K m' g i

/-- The Core functions `s` has finished are called right one fuel further than those of `s`
are: what their translated bodies give (the induction of `callOK_all`). -/
def Good (C : Nat → Val → Res) (sf : St) (p : Program) (K : List CTy) (O : List Nat) (s : St) : Prop :=
  ∀ g i, s.userFns.lookup g = some i → i ∉ O → ∀ m, CallOK C sf p K m s →
    CallRel C sf p K (m + 1) g i

theorem CallOK.of_fp {C : Nat → Val → Res} {sf : St} {p : Program} {K : List CTy} {m : Nat}
    {s s' : St} (h : FP s s') (hc : CallOK C sf p K m s') : CallOK C sf p K m s :=
  fun g i hg m' hm' => hc g i (h.users g i hg) m' hm'

theorem CallOK.mono {C : Nat → Val → Res} {sf : St} {p : Program} {K : List CTy} {m m' : Nat}
    {s : St} (hm : m' ≤ m) (hc : CallOK C sf p K m s) : CallOK C sf p K m' s :=
  fun g i hg k hk => hc g i hg k (Nat.le_trans hk hm)

/-- The global facts a step's meaning rests on: the datatypes `K`, the total functions `T`, the
final state `sf` (with the open frames `O`, all pushed before `s`) and the Core functions called
right at fuel up to `m`. -/
structure GQ (T : Nat → Bool) (sf : St) (O : List Nat) (s s' : St) (K : List CTy) : Prop where
  open_lt : ∀ i ∈ O, i < s.fns.size
  ext : Ext sf O s'
  kpre : KPre s' K
  tp : TP T s'
  /-- Of the state the step starts from: the entries of registered functions bear their names,
  helpers are in range, and no `when` scrutinee is memoized. -/
  un : ∀ g i, s.userFns.lookup g = some i → (s.fns[i]?).map (·.1) = some g
  hw : ∀ e ∈ s.helpers, e.2 < s.fns.size
  mem : s.memo = []

structure GP (C : Nat → Val → Res) (T : Nat → Bool) (sf : St) (p : Program) (O : List Nat)
    (s s' : St) (K : List CTy) (m : Nat) : Prop where
  q : GQ T sf O s s' K
  call : CallOK C sf p K m s'
  dok : DatasOK p K sf
  hok : HelpersOK sf

/-- Datatypes and functions only grow (effects and locals may be anything: a step between two
paths that resets them). -/
structure KF (s s' : St) : Prop where
  dext : DExt s s'
  fns : FP s s'

theorem KF.keys {s s' : St} (h : KF s s') : ∃ l, keys s' = keys s ++ l := h.dext.keys

theorem KF.refl (s : St) : KF s s := ⟨DExt.refl s, FP.refl s⟩

theorem KF.trans {s1 s2 s3 : St} (h1 : KF s1 s2) (h2 : KF s2 s3) : KF s1 s3 :=
  ⟨h1.dext.trans h2.dext, h1.fns.trans h2.fns⟩

theorem KF.of_eq {s s' : St} (hd : s'.datas = s.datas) (hf : s'.fns = s.fns)
    (hu : s'.userFns = s.userFns) (hh : s'.helpers = s.helpers := by rfl)
    (hc : s'.cert = s.cert := by rfl) (hm : s'.memo = s.memo := by rfl) : KF s s' :=
  ⟨DExt.of_eq hd, FP.of_eq hf hu hh hc hm⟩

theorem Step.kf {s s' : St} (h : Step s s') : KF s s' := ⟨h.dext, h.fns⟩

theorem KPre.of_kf {s s' : St} {K : List CTy} (h : KF s s') (hK : KPre s' K) : KPre s K :=
  kpre_of_keys h.keys hK

/-- A segment `s1 .. s2` of a step `s .. s'`. -/
theorem GQ.sub {T : Nat → Bool} {sf : St} {O : List Nat} {s s1 s2 s' : St} {K : List CTy}
    (h1 : KF s s1) (h2 : KF s2 s') (h : GQ T sf O s s' K) : GQ T sf O s1 s2 K :=
  ⟨fun i hi => Nat.le_trans (h.open_lt i hi) h1.fns.size, h.ext.of_fp h2.dext h2.fns,
   KPre.of_kf h2 h.kpre, TP.of_fp h2.fns h.tp,
   fun g i hg => by
     rcases h1.fns.uname g i hg with h' | h'
     · have := h.un g i h'
       have hi : i < s.fns.size := by
         cases hx : s.fns[i]? with
         | none => rw [hx] at this; cases this
         | some _ => exact (Array.getElem?_eq_some_iff.1 hx).1
       rw [h1.fns.same i hi]; exact this
     · exact h',
   fun e he => by
     obtain ⟨lh, ehl, bhl⟩ := h1.fns.helpers
     rw [ehl] at he
     rcases List.mem_append.1 he with h' | h'
     · exact (bhl e h').2
     · exact Nat.lt_of_lt_of_le (h.hw e h') h1.fns.size,
   by rw [h1.fns.memo]; exact h.mem⟩

/-- The first of two steps. -/
theorem GQ.l {T : Nat → Bool} {sf : St} {O : List Nat} {s s1 s' : St} {K : List CTy}
    (h2 : Step s1 s') (h : GQ T sf O s s' K) : GQ T sf O s s1 K := h.sub (KF.refl s) h2.kf

/-- The second of two steps. -/
theorem GQ.r {T : Nat → Bool} {sf : St} {O : List Nat} {s s1 s' : St} {K : List CTy}
    (h1 : Step s s1) (h : GQ T sf O s s' K) : GQ T sf O s1 s' K := h.sub h1.kf (KF.refl s')

theorem GP.sub {C : Nat → Val → Res} {T : Nat → Bool} {sf : St} {p : Program} {O : List Nat}
    {s s1 s2 s' : St} {K : List CTy} {m : Nat} (h1 : KF s s1) (h2 : KF s2 s')
    (h : GP C T sf p O s s' K m) : GP C T sf p O s1 s2 K m :=
  ⟨h.q.sub h1 h2, h.call.of_fp h2.fns, h.dok, h.hok⟩

theorem GP.l {C : Nat → Val → Res} {T : Nat → Bool} {sf : St} {p : Program} {O : List Nat}
    {s s1 s' : St} {K : List CTy} {m : Nat} (h2 : Step s1 s') (h : GP C T sf p O s s' K m) :
    GP C T sf p O s s1 K m := h.sub (KF.refl s) h2.kf

theorem GP.r {C : Nat → Val → Res} {T : Nat → Bool} {sf : St} {p : Program} {O : List Nat}
    {s s1 s' : St} {K : List CTy} {m : Nat} (h1 : Step s s1) (h : GP C T sf p O s s' K m) :
    GP C T sf p O s1 s' K m := h.sub h1.kf (KF.refl s')

theorem GP.mono {C : Nat → Val → Res} {T : Nat → Bool} {sf : St} {p : Program} {O : List Nat}
    {s s' : St} {K : List CTy} {m m' : Nat} (hm : m' ≤ m) (h : GP C T sf p O s s' K m) :
    GP C T sf p O s s' K m' :=
  ⟨h.q, h.call.mono hm, h.dok, h.hok⟩

theorem GP.dn {C : Nat → Val → Res} {T : Nat → Bool} {sf : St} {p : Program} {O : List Nat}
    {s s' : St} {K : List CTy} {m : Nat} (h : GP C T sf p O s s' K (m + 1)) : GP C T sf p O s s' K m :=
  h.mono (Nat.le_succ m)

/-- A step keeps the finished Core functions called right. -/
def GS (C : Nat → Val → Res) (T : Nat → Bool) (sf : St) (p : Program) (s s' : St) : Prop :=
  ∀ K O, GQ T sf O s s' K → DatasOK p K sf → HelpersOK sf → Good C sf p K O s → Good C sf p K O s'

theorem GS.of_users {C : Nat → Val → Res} {T : Nat → Bool} {sf : St} {p : Program} {s s' : St}
    (hu : s'.userFns = s.userFns) : GS C T sf p s s' := by
  intro K O _ _ _ hg g i hgi hO m hc
  rw [hu] at hgi
  exact hg g i hgi hO m (fun g' i' h m' hm => hc g' i' (by rw [hu]; exact h) m' hm)

theorem GS.refl {C : Nat → Val → Res} {T : Nat → Bool} {sf : St} {p : Program} (s : St) :
    GS C T sf p s s := GS.of_users rfl

theorem GS.transK {C : Nat → Val → Res} {T : Nat → Bool} {sf : St} {p : Program} {s s1 s' : St}
    (st1 : KF s s1) (st2 : KF s1 s') (h1 : GS C T sf p s s1) (h2 : GS C T sf p s1 s') :
    GS C T sf p s s' :=
  fun K O hq hd hh hg => h2 K O (hq.sub st1 (KF.refl s')) hd hh (h1 K O (hq.sub (KF.refl s) st2) hd hh hg)

theorem GS.trans {C : Nat → Val → Res} {T : Nat → Bool} {sf : St} {p : Program} {s s1 s' : St}
    (st1 : Step s s1) (st2 : Step s1 s') (h1 : GS C T sf p s s1) (h2 : GS C T sf p s1 s') :
    GS C T sf p s s' := GS.transK st1.kf st2.kf h1 h2

/-- A step that changes only the locals and the effects. -/
theorem GS.of_eq {C : Nat → Val → Res} {T : Nat → Bool} {sf : St} {p : Program} {s s' : St}
    (hu : s'.userFns = s.userFns) : GS C T sf p s s' := GS.of_users hu

theorem allOk_append (A : Env) (l1 l2 : List Tm) :
    allOk C A (l1 ++ l2) = (allOk C A l1 && allOk C A l2) := by
  simp [allOk, List.all_append]

theorem allOk_of_step {A : Env} {s s' : St} (h : Step s s') (h' : allOk C A s'.eff.toList = true) :
    allOk C A s.eff.toList = true := by
  obtain ⟨_, ⟨l, hl⟩, _⟩ := h
  rw [hl, allOk_append, Bool.and_eq_true] at h'
  exact h'.1

theorem allOk_false_step {A : Env} {s s' : St} (h : Step s s') (h' : allOk C A s.eff.toList = false) :
    allOk C A s'.eff.toList = false := by
  cases h2 : allOk C A s'.eff.toList with
  | false => rfl
  | true => rw [allOk_of_step h h2] at h'; cases h'

theorem okR_ev {A : Env} {t : Tm} : okR (ev C A t) = false ↔ ev C A t = .trap := by
  have := ev_ne_more (C := C) A t
  cases h : ev C A t <;> simp_all [okR]

theorem ev_seq (A : Env) (a b : Tm) : ev C A (Tm.seq a b) = (ev C A a).bind fun _ => ev C A b := by
  simp only [Tm.seq, ev, denWith]
  cases denWith C A a with
  | ok x => cases denWith C A b <;> rfl
  | trap => rfl
  | more => rfl

theorem allOk_cons (A : Env) (e : Tm) (l : List Tm) :
    allOk C A (e :: l) = (okR (ev C A e) && allOk C A l) := by simp [allOk]

theorem ev_cases (A : Env) (t : Tm) : ev C A t = .trap ∨ ∃ v, ev C A t = .ok v := by
  have := ev_ne_more (C := C) A t
  cases h : ev C A t <;> simp_all

/-- The pending effects, then `t`. -/
theorem ev_seqs (A : Env) (l : List Tm) (t : Tm) :
    ev C A (seqs l t) = if allOk C A l then ev C A t else .trap := by
  induction l with
  | nil => simp [seqs, allOk]
  | cons e l ih =>
    have h1 : seqs (e :: l) t = Tm.seq e (seqs l t) := rfl
    rw [h1, ev_seq, ih, allOk_cons]
    rcases ev_cases (C := C) A e with h | ⟨v, h⟩
    · simp [h, Res.bind, okR]
    · simp [h, Res.bind, okR]

theorem ev_effTerm (A : Env) (e : Array Tm) :
    ev C A (effTerm e) = if allOk C A e.toList then .ok (.bool true) else .trap := by
  simp only [effTerm, ev_seqs]; rfl

theorem cb_seqs (n : Nat) (l : List Tm) (t : Tm) :
    cbelow n (seqs l t) = (l.all (cbelow n) && cbelow n t) := by
  induction l with
  | nil => simp [seqs]
  | cons e l ih =>
    simp only [seqs, List.foldr_cons] at ih ⊢
    simp only [Tm.seq, cbelow, ih, List.all_cons, Bool.and_true, Bool.and_assoc]

/-! ## The translation's primitive steps -/

theorem checkSize_ok {t : Tm} {s s' : St} {u : Unit} (h : checkSize t s = .ok (u, s')) : s' = s := by
  unfold checkSize at h
  split at h
  · exact absurd h refuse_ne
  · exact (pure_ok h).2

theorem pushEff_ok {t : Tm} {s s' : St} {u : Unit} (h : pushEff t s = .ok (u, s')) :
    s' = { s with eff := s.eff.push t } := by
  unfold pushEff at h; exact modify_ok h

theorem record_ok0 {t : Tm} {s s' : St} {u : Unit} (h : record t s = .ok (u, s')) :
    (s' = { s with eff := s.eff.push t } ∧ mayFailT (totalIn s) t = true) ∨
      (s' = s ∧ mayFailT (totalIn s) t = false) := by
  unfold record at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  have := checkSize_ok h1; subst this
  obtain ⟨st, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨rfl, rfl⟩ := get_ok h3
  split at h4
  · rename_i hm
    exact .inl ⟨pushEff_ok h4, hm⟩
  · rename_i hm
    exact .inr ⟨(pure_ok h4).2, Bool.eq_false_iff.2 hm⟩

/-- `record`: the term is recorded iff it may fail (where its calls are of functions registered
so far, whose totality `T` gives). -/
theorem record_ok {t : Tm} {s s' : St} {u : Unit} (h : record t s = .ok (u, s')) :
    (s' = { s with eff := s.eff.push t } ∧
      ∀ T, TP T s → cbelow s.fns.size t = true → mayFail0 T t = true) ∨
      (s' = s ∧ ∀ T, TP T s → cbelow s.fns.size t = true → mayFail0 T t = false) := by
  rcases record_ok0 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1, fun T hT hc => by rw [← mf_eq hT t hc]; exact h2⟩
  · exact .inr ⟨h1, fun T hT hc => by rw [← mf_eq hT t hc]; exact h2⟩

theorem bindVar_ok {x : String} {v : TT} {s s' : St} {u : Unit} (h : bindVar x v s = .ok (u, s')) :
    s' = { s with env := (x, v) :: s.env.filter (·.1 != x) } := by
  unfold bindVar at h
  obtain ⟨_, s1, h1, h2⟩ := bind_ok h
  have := checkSize_ok h1; subst this
  exact modify_ok h2

theorem lookupVar_ok {x : String} {v : TT} {s s' : St} (h : lookupVar x s = .ok (v, s')) :
    s' = s ∧ s.env.lookup x = some v := by
  unfold lookupVar at h
  obtain ⟨s0, s1, h1, h2⟩ := bind_ok h
  obtain ⟨ha, hb⟩ := get_ok h1
  subst ha hb
  cases hl : List.lookup x s1.env with
  | none => simp only [hl] at h2; exact absurd h2 throw_ne
  | some v' => simp only [hl] at h2; obtain ⟨rfl, rfl⟩ := pure_ok h2; exact ⟨rfl, rfl⟩

theorem asBool_ok {v : TT} {t : Tm} {s s' : St} (h : asBool v s = .ok (t, s')) :
    s' = s ∧ v.ty = .bool ∧ t = v.tm := by
  unfold asBool at h
  split at h
  · rename_i hb; obtain ⟨rfl, rfl⟩ := pure_ok h; exact ⟨rfl, by simpa using hb, rfl⟩
  · exact absurd h throw_ne

theorem emit_ok {t r : Tm} {s s' : St} (h : emit t s = .ok (r, s')) :
    r = seqs s.eff.toList t ∧ s' = { s with eff := #[] } := by
  unfold emit at h
  obtain ⟨e, s1, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := get_ok h1
  obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
  have := modify_ok h3; subst this
  obtain ⟨_, s3, h5, h6⟩ := bind_ok h4
  have := checkSize_ok h5; subst this
  obtain ⟨rfl, rfl⟩ := pure_ok h6
  exact ⟨rfl, rfl⟩

theorem mkIte_ok {c : Tm} {a b k : TT} {s s' : St} (h : mkIte c a b s = .ok (k, s')) :
    s' = s ∧ k.ty = a.ty ∧ a.ty = b.ty ∧
      (∀ (C : Nat → Val → Res) A (x : Bool), ev C A c = .ok (.bool x) →
        ev C A k.tm = ev C A (if x then a.tm else b.tm)) ∧
      (∀ n, cbelow n c = true → cbelow n a.tm = true → cbelow n b.tm = true → cbelow n k.tm = true) ∧
      (∀ T (x : Bool), mayFail0 T (if x then a.tm else b.tm) = true → mayFail0 T k.tm = true) := by
  unfold mkIte at h
  split at h
  · obtain ⟨_, _, h1, _⟩ := bind_ok h; exact absurd h1 throw_ne
  · rename_i hty
    have hty' : a.ty = b.ty := by simpa using hty
    dsimp only at h
    split at h
    · rename_i heq
      have he : a.tm = b.tm := by simpa using heq
      obtain ⟨hk, hs⟩ := pure_ok h
      subst hs; rw [hk]
      refine ⟨rfl, rfl, hty', fun C A x _ => by cases x <;> simp [he], fun n _ h1 _ => h1,
        fun T x hx => ?_⟩
      cases x <;> simp_all
    · obtain ⟨hk, hs⟩ := pure_ok h
      subst hs; rw [hk]
      refine ⟨rfl, rfl, hty', fun C A x hx => ?_, fun n h1 h2 h3 => ?_, fun T x hx => ?_⟩
      · simp only [ev, denWith] at hx ⊢
        rw [hx]; cases x <;> rfl
      · simp [cbelow, h1, h2, h3]
      · simp only [mayFail0, mayFailT, Bool.or_eq_true]
        cases x <;> simp_all

/-- `mergeEnv`: the merged locals are those of `saved`, each the branch value under `c`. -/
theorem mergeEnv_ok {c : Tm} {ea eb : List (String × TT)} :
    ∀ {saved res : List (String × TT)} {s s' : St}, mergeEnv c ea eb saved s = .ok (res, s') →
    s' = s ∧ ∀ x, (res.lookup x).isSome = (saved.lookup x).isSome ∧
      ∀ k v0, res.lookup x = some k → saved.lookup x = some v0 →
        (∀ (C : Nat → Val → Res) A cb, ev C A c = .ok (.bool cb) →
          ev C A k.tm = ev C A (if cb then (ea.lookup x).getD v0 else (eb.lookup x).getD v0).tm ∧
          k.ty = ((ea.lookup x).getD v0).ty ∧ k.ty = ((eb.lookup x).getD v0).ty) ∧
        (∀ n, cbelow n c = true → cbelow n ((ea.lookup x).getD v0).tm = true →
          cbelow n ((eb.lookup x).getD v0).tm = true → cbelow n k.tm = true) := by
  intro saved
  induction saved with
  | nil =>
    intro res s s' h
    simp only [mergeEnv] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨rfl, fun x => ⟨rfl, by simp [List.lookup]⟩⟩
  | cons e rest ih =>
    intro res s s' h
    obtain ⟨n, v0⟩ := e
    simp only [mergeEnv] at h
    obtain ⟨m, s1, h1, h2⟩ := bind_ok h
    obtain ⟨r, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    obtain ⟨rfl, hty, hty2, hm, hnc, -⟩ := mkIte_ok h1
    obtain ⟨rfl, hr⟩ := ih h3
    refine ⟨rfl, fun x => ?_⟩
    by_cases hx : x = n
    · subst hx
      simp only [List.lookup_cons, beq_self_eq_true, Option.isSome_some, true_and]
      intro k v1 hk hv
      simp only [Option.some.injEq] at hk hv
      subst hk hv
      exact ⟨fun C A cb hc => ⟨by rw [hm C A cb hc]; cases cb <;> rfl, hty, hty.trans hty2⟩, hnc⟩
    · have : (x == n) = false := by simpa using hx
      simp only [List.lookup_cons, this]
      exact hr x
/-! ## Lists in the translation monad -/

def Forall2 {α β} (r : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => r a b ∧ Forall2 r as bs
  | _, _ => False

theorem Forall2.length {α β} {r : α → β → Prop} : ∀ {xs : List α} {ys : List β}, Forall2 r xs ys →
    xs.length = ys.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [Forall2.length h.2]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem mapM_ok {α β} {f : α → M β} {Q : St → St → Prop} {R : α → β → Prop}
    (hrefl : ∀ s, Q s s) (htrans : ∀ {s1 s2 s3}, Q s1 s2 → Q s2 s3 → Q s1 s3)
    (hf : ∀ a s b s', f a s = .ok (b, s') → Q s s' ∧ R a b) :
    ∀ {l : List α} {s s' : St} {r : List β}, l.mapM f s = .ok (r, s') → Q s s' ∧ Forall2 R l r := by
  intro l
  induction l with
  | nil =>
    intro s s' r h
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨hrefl _, trivial⟩
  | cons a l ih =>
    intro s s' r h
    rw [List.mapM_cons] at h
    obtain ⟨b, s1, h1, h2⟩ := bind_ok h
    obtain ⟨bs, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    obtain ⟨q1, r1⟩ := hf a s b s1 h1
    obtain ⟨q2, r2⟩ := ih h3
    exact ⟨htrans q1 q2, r1, r2⟩

/-! ## Types -/

/-- `tyOf` changes only the datatypes, and only adds to them. -/
def TyQ (s s' : St) : Prop :=
  s'.env = s.env ∧ s'.eff = s.eff ∧
    (s'.fns = s.fns ∧ s'.userFns = s.userFns ∧ s'.helpers = s.helpers ∧ s'.cert = s.cert ∧ s'.memo = s.memo) ∧
    DExt s s'

theorem TyQ.refl (s : St) : TyQ s s := ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, DExt.refl s⟩

theorem TyQ.trans {s1 s2 s3 : St} (h1 : TyQ s1 s2) (h2 : TyQ s2 s3) : TyQ s1 s3 := by
  obtain ⟨e1, f1, ⟨g1, u1, w1, c1, m1⟩, d1⟩ := h1
  obtain ⟨e2, f2, ⟨g2, u2, w2, c2, m2⟩, d2⟩ := h2
  exact ⟨e2.trans e1, f2.trans f1, ⟨g2.trans g1, u2.trans u1, w2.trans w1, c2.trans c1, m2.trans m1⟩,
    d1.trans d2⟩

theorem TyQ.step {s s' : St} (h : TyQ s s') : Step s s' := by
  obtain ⟨_, he, ⟨hg, hu, hw, hc, hm⟩, hd⟩ := h
  exact ⟨hd, ⟨[], by simp [he]⟩, FP.of_eq hg hu hw hc hm⟩

theorem keys_push (s : St) (k : CTy) (x : List RTy) :
    keys { s with datas := s.datas.push (k, x) } = keys s ++ [k] := by
  simp [keys, Array.toList_push]

theorem keys_set (s : St) (i : Nat) (k : CTy) (x : List RTy) (hk : (keys s)[i]? = some k) :
    keys { s with datas := s.datas.set! i (k, x) } = keys s := by
  simp only [keys, Array.toList_set!, List.map_set] at hk ⊢
  have hi : i < (s.datas.toList.map (·.1)).length := by
    rcases Nat.lt_or_ge i (s.datas.toList.map (·.1)).length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hk; cases hk
  have : (s.datas.toList.map (·.1))[i] = k := by
    rw [List.getElem?_eq_getElem hi] at hk; exact Option.some.inj hk
  rw [← this, List.set_getElem_self]

/-- A new datatype: its key pushed, then made (`TyQ`), then its constructors set. -/
theorem register_q {s s3 s4 : St} {k : CTy} {x : List RTy}
    (hq : TyQ { s with datas := s.datas.push (k, []) } s3)
    (h4 : s4 = { s3 with datas := s3.datas.set! s.datas.size (k, x) }) : TyQ s s4 := by
  subst h4
  obtain ⟨e1, f1, ⟨g1, u1, w1, c1, m1⟩, l1, hl1⟩ := hq
  refine ⟨by simpa using e1, by simpa using f1, ⟨by simpa using g1, by simpa using u1, by simpa using w1,
    by simpa using c1, by simpa using m1⟩, (k, x) :: l1, ?_⟩
  simp only [Array.toList_set!, hl1, Array.toList_push, List.append_assoc, List.singleton_append]
  rw [List.set_append]; simp

theorem tyOf_q : ∀ (fu : Nat) (p : Program) (t0 : CTy) (s s' : St) (T : RTy),
    tyOfN fu p t0 s = .ok (T, s') → TyQ s s' := by
  intro fu
  induction fu with
  | zero => intro p t0 s s' T h; simp only [tyOfN] at h; exact absurd h tooDeep_ne
  | succ fu ih =>
    intro p t0 s s' T h
    have hl : ∀ (l : List CTy) {s s' : St} {Ts : List RTy}, l.mapM (tyOfN fu p) s = .ok (Ts, s') →
        TyQ s s' := by
      intro l s s' Ts h
      exact (mapM_ok TyQ.refl TyQ.trans (R := fun _ _ => True)
        (fun a s b s' h => ⟨ih p a s s' b h, trivial⟩) h).1
    have hf : ∀ (l : List FieldDef) {s s' : St} {Ts : List RTy},
        l.mapM (fun f => tyOfN fu p f.ty) s = .ok (Ts, s') → TyQ s s' := by
      intro l s s' Ts h
      exact (mapM_ok TyQ.refl TyQ.trans (R := fun _ _ => True)
        (fun (a : FieldDef) s b s' h => ⟨ih p a.ty s s' b h, trivial⟩) h).1
    have hbuf : ∀ (e : CTy) {s s' : St} {T : RTy},
        (do
          let __do_lift ← get
          match Array.findIdx? (fun x => tyEq x.fst e.buf) __do_lift.datas with
            | some i => pure (Ty.data i)
            | none => do
              let __do_lift ← get
              modify fun s =>
                  { datas := s.datas.push (e.buf, []), fns := s.fns, env := s.env, eff := s.eff,
                    memo := s.memo, invs := s.invs, broke := s.broke, dispN := s.dispN,
                    measures := s.measures, userFns := s.userFns, helpers := s.helpers, cert := s.cert }
              let E ← tyOfN fu p e
              modify fun s =>
                  { datas := s.datas.set! __do_lift.datas.size
                      (e.buf, [Ty.unit, Ty.pair E (Ty.data __do_lift.datas.size)]),
                    fns := s.fns, env := s.env, eff := s.eff, memo := s.memo, invs := s.invs,
                    broke := s.broke, dispN := s.dispN, measures := s.measures, userFns := s.userFns,
                    helpers := s.helpers, cert := s.cert }
              pure (Ty.data __do_lift.datas.size) : M RTy) s = .ok (T, s') → TyQ s s' := by
      intro e s s' T h
      obtain ⟨st, s1, h1, h2⟩ := bind_ok h
      obtain ⟨ha, hb⟩ := get_ok h1
      subst ha hb
      cases hfi : Array.findIdx? (fun (x : CTy × List RTy) => tyEq x.fst e.buf) s1.datas with
      | some i => simp only [hfi] at h2; obtain ⟨-, rfl⟩ := pure_ok h2; exact TyQ.refl _
      | none =>
        simp only [hfi] at h2
        obtain ⟨st2, s2, h3, h4⟩ := bind_ok h2
        obtain ⟨rfl, rfl⟩ := get_ok h3
        obtain ⟨_, s3, h5, h6⟩ := bind_ok h4
        have := modify_ok h5; subst this
        obtain ⟨E, s4, h7, h8⟩ := bind_ok h6
        obtain ⟨_, s5, h9, h10⟩ := bind_ok h8
        obtain ⟨-, rfl⟩ := pure_ok h10
        exact register_q (ih p _ _ _ _ h7) (modify_ok h9)
    simp only [tyOfN] at h
    generalize eraseTyT t0 = t at h
    cases t with
    | bool | uint _ | sint _ | unit => obtain ⟨-, rfl⟩ := pure_ok h; exact TyQ.refl _
    | tuple ts => obtain ⟨Ts, h1, -⟩ := map_ok h; exact hl _ h1
    | record n =>
      simp only at h
      cases hd : p.findData? n with
      | some d => simp only [hd] at h; obtain ⟨Ts, h1, -⟩ := map_ok h; exact hf _ h1
      | none => simp only [hd] at h; exact absurd h throw_ne
    | adt n as =>
      simp only at h
      obtain ⟨st, s1, h1, h2⟩ := bind_ok h
      obtain ⟨ha, hb⟩ := get_ok h1
      subst ha hb
      cases hfi : Array.findIdx? (fun (x : CTy × List RTy) => tyEq x.fst (Ty.adt n as)) s1.datas with
      | some i => simp only [hfi] at h2; obtain ⟨-, rfl⟩ := pure_ok h2; exact TyQ.refl _
      | none =>
        simp only [hfi] at h2
        cases hdd : RecordEnv.enumDef? p.datas (Ty.adt n as) with
        | none => simp only [hdd] at h2; exact absurd h2 refuse_ne
        | some dd =>
          simp only [hdd] at h2
          obtain ⟨st2, s2, h3, h4⟩ := bind_ok h2
          obtain ⟨rfl, rfl⟩ := get_ok h3
          obtain ⟨_, s3, h5, h6⟩ := bind_ok h4
          have := modify_ok h5; subst this
          obtain ⟨pl, s4, h7, h8⟩ := bind_ok h6
          have q1 := (mapM_ok TyQ.refl TyQ.trans (R := fun _ _ => True)
            (fun (a : VariantDef) s b s' h => by
              obtain ⟨Ts, h1, -⟩ := map_ok h
              exact ⟨hf _ h1, trivial⟩) h7).1
          obtain ⟨_, s5, h9, h10⟩ := bind_ok h8
          obtain ⟨-, rfl⟩ := pure_ok h10
          exact register_q q1 (modify_ok h9)
    | buf e => exact hbuf e h
    | array e _ => exact hbuf e h
    | slice e => exact hbuf e h
    | float _ _ | vec _ _ | tvar _ | str | rawPtr => exact absurd h refuse_ne

theorem findIdx_keys (s : St) (t : CTy) :
    (keys s).findIdx? (tyEq · t) = s.datas.findIdx? (fun x => tyEq x.1 t) := by
  rcases hs : s.datas with ⟨l⟩
  simp [keys, hs, List.findIdx?_map]; rfl

/-- The datatype `tyOf` gives an enum is the first with its (erased) type as key. -/
theorem tyOf_adt : ∀ (fu : Nat) (p : Program) (t0 : CTy) (s s' : St) (T : RTy) (n : String)
    (as : List CTy), tyOfN fu p t0 s = .ok (T, s') → eraseTyT t0 = .adt n as →
    ∃ d, T = .data d ∧ (keys s').findIdx? (tyEq · (eraseTyT t0)) = some d := by
  intro fu p t0 s s' T n as h hE
  cases fu with
  | zero => simp only [tyOfN] at h; exact absurd h tooDeep_ne
  | succ fu =>
    simp only [tyOfN] at h
    rw [hE] at h ⊢
    simp only at h
    obtain ⟨st, s1, h1, h2⟩ := bind_ok h
    obtain ⟨ha, hb⟩ := get_ok h1
    subst ha hb
    cases hfi : Array.findIdx? (fun (x : CTy × List RTy) => tyEq x.fst (Ty.adt n as)) s1.datas with
    | some i =>
      simp only [hfi] at h2; obtain ⟨rfl, rfl⟩ := pure_ok h2
      exact ⟨i, rfl, by rw [findIdx_keys, hfi]⟩
    | none =>
      simp only [hfi] at h2
      cases hdd : RecordEnv.enumDef? p.datas (Ty.adt n as) with
      | none => simp only [hdd] at h2; exact absurd h2 refuse_ne
      | some dd =>
        simp only [hdd] at h2
        obtain ⟨st2, s2, h3, h4⟩ := bind_ok h2
        obtain ⟨ha2, hb2⟩ := get_ok h3
        subst ha2 hb2
        obtain ⟨_, s3, h5, h6⟩ := bind_ok h4
        have := modify_ok h5; subst this
        obtain ⟨pl, s4, h7, h8⟩ := bind_ok h6
        have q1 := (mapM_ok TyQ.refl TyQ.trans (R := fun _ _ => True)
          (fun (a : VariantDef) s b s' h => by
            obtain ⟨Ts, h1, -⟩ := map_ok h
            exact ⟨(mapM_ok TyQ.refl TyQ.trans (R := fun _ _ => True)
              (fun (a : FieldDef) s b s' h => ⟨tyOf_q fu p a.ty s s' b h, trivial⟩) h1).1,
              trivial⟩) h7).1
        obtain ⟨_, s5, h9, h10⟩ := bind_ok h8
        have h9' := modify_ok h9
        obtain ⟨hT, hs'⟩ := pure_ok h10
        subst hs'
        subst h9'
        refine ⟨_, hT, ?_⟩
        obtain ⟨l1, hk1⟩ := q1.2.2.2.keys
        have hnone : (keys s2).findIdx? (tyEq · (Ty.adt n as)) = none := by
          rw [findIdx_keys, hfi]
        rw [keys_set _ _ _ _ (by rw [hk1, keys_push]; simp [List.getElem?_append_right,
          show (keys s2).length = s2.datas.size by simp [keys]]), hk1, keys_push,
          List.append_assoc, List.findIdx?_append, hnone]
        simp [List.findIdx?_cons, tyEq_refl, keys]

/-- The datatype `tyOf` gives a sequence type is the first with `.buf e` as key. -/
theorem tyOf_seq : ∀ (fu : Nat) (p : Program) (t0 : CTy) (s s' : St) (T : RTy) (e : CTy),
    tyOfN fu p t0 s = .ok (T, s') →
    (eraseTyT t0 = .buf e ∨ eraseTyT t0 = .slice e ∨ ∃ k, eraseTyT t0 = .array e k) →
    ∃ d, T = .data d ∧ (keys s').findIdx? (tyEq · (.buf e)) = some d := by
  intro fu p t0 s s' T e h hE
  cases fu with
  | zero => simp only [tyOfN] at h; exact absurd h tooDeep_ne
  | succ fu =>
    have hgo : ∀ (s s' : St) (T : RTy),
        (do
          let __do_lift ← get
          match Array.findIdx? (fun x => tyEq x.fst e.buf) __do_lift.datas with
            | some i => pure (Ty.data i)
            | none => do
              let __do_lift ← get
              modify fun s =>
                  { datas := s.datas.push (e.buf, []), fns := s.fns, env := s.env, eff := s.eff,
                    memo := s.memo, invs := s.invs, broke := s.broke, dispN := s.dispN,
                    measures := s.measures, userFns := s.userFns, helpers := s.helpers, cert := s.cert }
              let E ← tyOfN fu p e
              modify fun s =>
                  { datas := s.datas.set! __do_lift.datas.size
                      (e.buf, [Ty.unit, Ty.pair E (Ty.data __do_lift.datas.size)]),
                    fns := s.fns, env := s.env, eff := s.eff, memo := s.memo, invs := s.invs,
                    broke := s.broke, dispN := s.dispN, measures := s.measures, userFns := s.userFns,
                    helpers := s.helpers, cert := s.cert }
              pure (Ty.data __do_lift.datas.size) : M RTy) s = .ok (T, s') →
        ∃ d, T = .data d ∧ (keys s').findIdx? (tyEq · (.buf e)) = some d := by
      intro s s' T h
      obtain ⟨st, s1, h1, h2⟩ := bind_ok h
      obtain ⟨ha, hb⟩ := get_ok h1; subst ha hb
      cases hfi : Array.findIdx? (fun (x : CTy × List RTy) => tyEq x.fst e.buf) s1.datas with
      | some i =>
        simp only [hfi] at h2; obtain ⟨rfl, rfl⟩ := pure_ok h2
        exact ⟨i, rfl, by rw [findIdx_keys, hfi]⟩
      | none =>
        simp only [hfi] at h2
        obtain ⟨st2, s2, h3, h4⟩ := bind_ok h2
        obtain ⟨ha2, hb2⟩ := get_ok h3; subst ha2 hb2
        obtain ⟨_, s3, h5, h6⟩ := bind_ok h4
        have := modify_ok h5; subst this
        obtain ⟨E, s4, h7, h8⟩ := bind_ok h6
        have q1 := tyOf_q fu p e _ _ _ h7
        obtain ⟨_, s5, h9, h10⟩ := bind_ok h8
        have h9' := modify_ok h9
        obtain ⟨hT, hs'⟩ := pure_ok h10; subst hs' h9'
        refine ⟨_, hT, ?_⟩
        obtain ⟨l1, hk1⟩ := q1.2.2.2.keys
        have hnone : (keys s2).findIdx? (tyEq · (.buf e)) = none := by rw [findIdx_keys, hfi]
        rw [keys_set _ _ _ _ (by rw [hk1, keys_push]; simp [List.getElem?_append_right,
          show (keys s2).length = s2.datas.size by simp [keys]]), hk1, keys_push,
          List.append_assoc, List.findIdx?_append, hnone]
        simp [List.findIdx?_cons, tyEq_refl, keys]
    simp only [tyOfN] at h
    rcases hE with hE | hE | ⟨k, hE⟩ <;> (rw [hE] at h; exact hgo s s' T h)

theorem tyoks_tuple {K : List CTy} {p : Program} :
    ∀ {ts : List CTy} {Ts : List RTy} {vs : List DV},
    Forall2 (fun a b => ∀ v, CoreSem.hasTy p a v = true → TyOK K b v) ts Ts →
    CoreSem.hasTys p ts vs = true → TyOKs K (tupleTy Ts) vs
  | [], [], [], _, _ => by simp [TyOKs]
  | [t], [T], [v], h, hv => by
    simp only [CoreSem.hasTys, Bool.and_eq_true] at hv
    simp only [tupleTy, TyOKs]; exact h.1 v hv.1
  | t :: t' :: ts, T :: T' :: Ts, v :: v' :: vs, h, hv => by
    rw [CoreSem.hasTys, Bool.and_eq_true] at hv
    simp only [tupleTy, TyOKs]
    exact ⟨T, tupleTy (T' :: Ts), rfl, h.1 v hv.1, tyoks_tuple h.2 hv.2⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => h.elim
  | [], [], _ :: _, _, hv => by simp [CoreSem.hasTys] at hv
  | _ :: _, _ :: _, [], _, hv => by simp [CoreSem.hasTys] at hv
  | [_], [_], _ :: _ :: _, _, hv => by simp [CoreSem.hasTys] at hv
  | [_], _ :: _ :: _, _, h, _ => by simp [Forall2] at h
  | _ :: _ :: _, [_], _, h, _ => by simp [Forall2] at h
  | _ :: _ :: _, _ :: _ :: _, [_], _, hv => by simp [CoreSem.hasTys] at hv

theorem forall2_map_fields {R : CTy → RTy → Prop} :
    ∀ {fs : List FieldDef} {Ts : List RTy}, Forall2 (fun (f : FieldDef) b => R f.ty b) fs Ts →
    Forall2 R (fs.map (·.ty)) Ts
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨h.1, forall2_map_fields h.2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- A value of type `t` agrees with the kernel type `tyOf` gives `t`. -/
theorem tyOf_tyok : ∀ (fu : Nat) (p : Program) (K : List CTy) (t0 : CTy) (v : DV) (s s' : St) (T : RTy),
    KPre s' K → CoreSem.hasTy p t0 v = true → tyOfN fu p t0 s = .ok (T, s') → TyOK K T v := by
  intro fu
  induction fu with
  | zero => intro p K t0 v s s' T _ _ h; simp only [tyOfN] at h; exact absurd h tooDeep_ne
  | succ fu ih =>
    intro p K t0 v s s' T hK hv h
    cases v with
    | unit => simp [TyOK]
    | vnt => simp [TyOK]
    | bool b =>
      simp only [tyOfN] at h
      simp only [CoreSem.hasTy] at hv
      generalize eraseTyT t0 = t at h hv
      cases t <;> simp at hv
      obtain ⟨rfl, rfl⟩ := pure_ok h; simp [TyOK]
    | word w n =>
      simp only [tyOfN] at h
      simp only [CoreSem.hasTy] at hv
      generalize eraseTyT t0 = t at h hv
      cases t <;> simp at hv
      · obtain ⟨rfl, rfl⟩ := pure_ok h; simp [TyOK, hv.1, hv.2]
      · obtain ⟨rfl, rfl⟩ := pure_ok h; simp [TyOK, hv.1, hv.2]
    | tup vs =>
      simp only [tyOfN] at h
      simp only [CoreSem.hasTy] at hv
      generalize eraseTyT t0 = t at h hv
      cases t <;> simp only [Bool.false_eq_true] at hv <;> simp only at h
      case tuple ts =>
        obtain ⟨Ts, h1, rfl⟩ := map_ok h
        have hrel : ∀ {l : List CTy} {s1 s2 : St} {Rs : List RTy},
            l.mapM (tyOfN fu p) s1 = .ok (Rs, s2) → KPre s2 K →
            Forall2 (fun a b => ∀ v, CoreSem.hasTy p a v = true → TyOK K b v) l Rs := by
          intro l
          induction l with
          | nil => intro s1 s2 Rs hm _; rw [List.mapM_nil] at hm; obtain ⟨rfl, -⟩ := pure_ok hm; trivial
          | cons a l ihl =>
            intro s1 s2 Rs hm hK2
            rw [List.mapM_cons] at hm
            obtain ⟨b, sa, ha, hm2⟩ := bind_ok hm
            obtain ⟨bs, sb, hbs, hm3⟩ := bind_ok hm2
            obtain ⟨rfl, rfl⟩ := pure_ok hm3
            have qb := (mapM_ok TyQ.refl TyQ.trans (R := fun _ _ => True)
              (fun a' s' b' s'' h' => ⟨tyOf_q fu p a' s' s'' b' h', trivial⟩) hbs).1
            exact ⟨fun v hv => ih p K a v s1 sa b (KPre.of_step qb.step hK2) hv ha, ihl hbs hK2⟩
        simp only [TyOK]
        exact tyoks_tuple (hrel h1 hK) hv
      case record r =>
        cases hd : p.findData? r with
        | none => simp [hd] at hv
        | some d =>
          simp only [hd] at hv h
          obtain ⟨Ts, h1, rfl⟩ := map_ok h
          have hrel : ∀ {l : List FieldDef} {s1 s2 : St} {Rs : List RTy},
              l.mapM (fun f => tyOfN fu p f.ty) s1 = .ok (Rs, s2) → KPre s2 K →
              Forall2 (fun (a : FieldDef) b => ∀ v, CoreSem.hasTy p a.ty v = true → TyOK K b v) l Rs := by
            intro l
            induction l with
            | nil => intro s1 s2 Rs hm _; rw [List.mapM_nil] at hm; obtain ⟨rfl, -⟩ := pure_ok hm; trivial
            | cons a l ihl =>
              intro s1 s2 Rs hm hK2
              rw [List.mapM_cons] at hm
              obtain ⟨b, sa, ha, hm2⟩ := bind_ok hm
              obtain ⟨bs, sb, hbs, hm3⟩ := bind_ok hm2
              obtain ⟨rfl, rfl⟩ := pure_ok hm3
              have qb := (mapM_ok TyQ.refl TyQ.trans (R := fun _ _ => True)
                (fun (a' : FieldDef) s' b' s'' h' => ⟨tyOf_q fu p a'.ty s' s'' b' h', trivial⟩) hbs).1
              exact ⟨fun v hv => ih p K a.ty v s1 sa b (KPre.of_step qb.step hK2) hv ha, ihl hbs hK2⟩
          simp only [TyOK]
          exact tyoks_tuple (forall2_map_fields (hrel h1 hK)) hv
    | seq ety xs =>
      simp only [CoreSem.hasTy] at hv
      have hcase : ∃ e, (eraseTyT t0 = .buf e ∨ eraseTyT t0 = .slice e ∨ ∃ k, eraseTyT t0 = .array e k) ∧
          tyEq (eraseTyT ety) e = true := by
        cases hE : eraseTyT t0 <;> simp only [hE, Bool.and_eq_true, Bool.false_eq_true] at hv
        case buf e => exact ⟨e, .inl rfl, hv.1⟩
        case array e k => exact ⟨e, .inr (.inr ⟨k, rfl⟩), hv.1.1⟩
        case slice e => exact ⟨e, .inr (.inl rfl), hv.1⟩
      obtain ⟨e, hE, hte⟩ := hcase
      obtain ⟨d, rfl, hfi⟩ := tyOf_seq (fu + 1) p t0 s s' T e h hE
      obtain ⟨l, rfl⟩ := hK
      have heq : eraseTyT ety = e := (tyEq_iff _ _).1 hte
      refine ⟨d, rfl, ?_⟩
      rw [heq, List.findIdx?_append, hfi]; rfl

/-! ## Equality of data -/

theorem tupV_cons2 (v v' : Val) (vs : List Val) : tupV (v :: v' :: vs) = .pair v (tupV (v' :: vs)) := rfl

theorem encs_length (K : List CTy) : ∀ vs : List DV, (encs K vs).length = vs.length
  | [] => rfl
  | _ :: vs => by simp [encs, encs_length K vs]

theorem hasTys_length {p : Program} : ∀ {ts : List CTy} {vs : List DV}, CoreSem.hasTys p ts vs = true →
    ts.length = vs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    rw [CoreSem.hasTys, Bool.and_eq_true] at h; simp [hasTys_length h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [CoreSem.hasTys] at h

theorem bv_ofNat_inj {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : BitVec.ofNat w a = BitVec.ofNat w b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

theorem hasTy_cross {p : Program} {t : CTy} {a b : DV} (ha : CoreSem.hasTy p t a = true)
    (hb : CoreSem.hasTy p t b = true)
    (hab : match a, b with
      | .bool _, .bool _ | .word .., .word .. | .unit, .unit | .tup _, .tup _
      | .vnt .., .vnt .. | .seq .., .seq .. => False
      | _, _ => True) : False := by
  cases a <;> cases b <;> simp only at hab <;> simp only [CoreSem.hasTy] at ha hb <;>
    (generalize eraseTyT t = t' at ha hb; cases t' <;> simp_all)

mutual
/-- On two values of one type, equality is equality of their encodings. -/
theorem enc_beq (K : List CTy) (p : Program) : ∀ (t : CTy) (a b : DV),
    CoreSem.hasTy p t a = true → CoreSem.hasTy p t b = true →
    (CoreSem.DV.beq a b = true ↔ enc K a = enc K b)
  | t, .bool x, .bool y, _, _ => by simp [CoreSem.DV.beq, enc]
  | t, .word w x, .word w' y, ha, hb => by
    simp only [CoreSem.hasTy] at ha hb
    generalize eraseTyT t = t' at ha hb
    have hw : w = w' ∧ x < 2 ^ w.bits ∧ y < 2 ^ w'.bits := by
      cases t' <;> simp_all
    obtain ⟨rfl, hx, hy⟩ := hw
    simp only [CoreSem.DV.beq, enc, decide_true, Bool.true_and, beq_iff_eq, Val.bv.injEq,
      heq_eq_eq, true_and]
    exact ⟨fun h => h ▸ rfl, bv_ofNat_inj hx hy⟩
  | t, .unit, .unit, _, _ => by simp [CoreSem.DV.beq, enc]
  | t, .tup as, .tup bs, ha, hb => by
    simp only [CoreSem.hasTy] at ha hb
    simp only [CoreSem.DV.beq, enc]
    generalize eraseTyT t = t' at ha hb
    cases t' <;> simp only [Bool.false_eq_true] at ha hb
    case tuple ts => exact enc_beqs K p ts as bs ha hb
    case record r =>
      cases hd : p.findData? r with
      | none => simp [hd] at ha
      | some d => simp only [hd] at ha hb; exact enc_beqs K p _ as bs ha hb
  | t, .vnt t1 k as, .vnt t2 j bs, ha, hb => by
    simp only [CoreSem.hasTy] at ha hb
    simp only [CoreSem.DV.beq, enc]
    generalize ht : eraseTyT t = t' at ha hb
    cases t' <;> simp only [Bool.false_eq_true] at ha hb
    case adt n args =>
      simp only [Bool.and_eq_true] at ha hb
      have e1 := tyEq_sound _ _ ha.1
      have e2 := tyEq_sound _ _ hb.1
      have hd : dIdx K t1 = dIdx K t2 := by simp only [dIdx, e1, e2]
      rw [hd]
      cases hdd : RecordEnv.enumDef? p.datas (Ty.adt n args) with
      | none => simp [hdd] at ha
      | some dd =>
        simp only [hdd] at ha hb
        cases hk : dd.variants[k]? with
        | none => simp [hk] at ha
        | some vd =>
          cases hj : dd.variants[j]? with
          | none => simp [hj] at hb
          | some vd' =>
            simp only [hk, hj] at ha hb
            by_cases hkj : k = j
            · subst hkj
              rw [hk] at hj; cases hj
              simp only [beq_self_eq_true, Bool.true_and, Val.tag.injEq, true_and]
              exact enc_beqs K p _ as bs ha.2 hb.2
            · have : (k == j) = false := by simpa using hkj
              simp [this, hkj]
  | t, .seq e1 as, .seq e2 bs, ha, hb => by
    simp only [CoreSem.hasTy] at ha hb
    simp only [CoreSem.DV.beq, enc]
    have hse : ∃ e, tyEq (eraseTyT e1) e = true ∧ tyEq (eraseTyT e2) e = true ∧
        CoreSem.hasTyAll p e as = true ∧ CoreSem.hasTyAll p e bs = true := by
      cases ht : eraseTyT t <;> simp only [ht, Bool.and_eq_true, Bool.false_eq_true] at ha hb
      case buf e => exact ⟨e, ha.1, hb.1, ha.2, hb.2⟩
      case array e k => exact ⟨e, ha.1.1, hb.1.1, ha.2, hb.2⟩
      case slice e => exact ⟨e, ha.1, hb.1, ha.2, hb.2⟩
    obtain ⟨e, he1, he2, has, hbs⟩ := hse
    have e1' := tyEq_sound _ _ he1
    have e2' := tyEq_sound _ _ he2
    have hd : dIdx K (.buf e1) = dIdx K (.buf e2) := by
      simp only [dIdx, eraseTyT, e1', e2']
    rw [hd]
    exact enc_beqs_list K p e (dIdx K (.buf e2)) as bs has hbs
  | t, .bool _, .word .., ha, hb | t, .bool _, .unit, ha, hb | t, .bool _, .tup _, ha, hb
  | t, .bool _, .vnt .., ha, hb | t, .bool _, .seq .., ha, hb
  | t, .word .., .bool _, ha, hb | t, .word .., .unit, ha, hb
  | t, .word .., .tup _, ha, hb | t, .word .., .vnt .., ha, hb | t, .word .., .seq .., ha, hb
  | t, .unit, .bool _, ha, hb | t, .unit, .word .., ha, hb | t, .unit, .tup _, ha, hb
  | t, .unit, .vnt .., ha, hb | t, .unit, .seq .., ha, hb
  | t, .tup _, .bool _, ha, hb | t, .tup _, .word .., ha, hb | t, .tup _, .unit, ha, hb
  | t, .tup _, .vnt .., ha, hb | t, .tup _, .seq .., ha, hb
  | t, .vnt .., .bool _, ha, hb | t, .vnt .., .word .., ha, hb
  | t, .vnt .., .unit, ha, hb | t, .vnt .., .tup _, ha, hb | t, .vnt .., .seq .., ha, hb
  | t, .seq .., .bool _, ha, hb | t, .seq .., .word .., ha, hb | t, .seq .., .unit, ha, hb
  | t, .seq .., .tup _, ha, hb | t, .seq .., .vnt .., ha, hb =>
    (hasTy_cross ha hb trivial).elim
theorem enc_beqs_list (K : List CTy) (p : Program) (e : CTy) (d : Nat) : ∀ (as bs : List DV),
    CoreSem.hasTyAll p e as = true → CoreSem.hasTyAll p e bs = true →
    (CoreSem.DV.beqs as bs = true ↔ listLit d (encs K as) = listLit d (encs K bs))
  | [], [], _, _ => by simp [CoreSem.DV.beqs, encs, listLit]
  | [], _ :: _, _, _ => by simp [CoreSem.DV.beqs, encs, listLit]
  | _ :: _, [], _, _ => by simp [CoreSem.DV.beqs, encs, listLit]
  | a :: as, b :: bs, ha, hb => by
    simp only [CoreSem.hasTyAll, Bool.and_eq_true] at ha hb
    simp only [CoreSem.DV.beqs, Bool.and_eq_true, encs, listLit, List.foldr_cons,
      Val.tag.injEq, Val.pair.injEq, true_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨(enc_beq K p e a b ha.1 hb.1).1 h1, (enc_beqs_list K p e d as bs ha.2 hb.2).1 h2⟩,
      fun ⟨h1, h2⟩ => ⟨(enc_beq K p e a b ha.1 hb.1).2 h1, (enc_beqs_list K p e d as bs ha.2 hb.2).2 h2⟩⟩
theorem enc_beqs (K : List CTy) (p : Program) : ∀ (ts : List CTy) (as bs : List DV),
    CoreSem.hasTys p ts as = true → CoreSem.hasTys p ts bs = true →
    (CoreSem.DV.beqs as bs = true ↔ tupV (encs K as) = tupV (encs K bs))
  | [], [], [], _, _ => by simp [CoreSem.DV.beqs, encs, tupV]
  | [t], [a], [b], ha, hb => by
    rw [CoreSem.hasTys, Bool.and_eq_true] at ha hb
    simp only [CoreSem.DV.beqs, Bool.and_true, encs, tupV]
    exact enc_beq K p t a b ha.1 hb.1
  | t :: t' :: ts, a :: a' :: as, b :: b' :: bs, ha, hb => by
    rw [CoreSem.hasTys, Bool.and_eq_true] at ha hb
    rw [CoreSem.DV.beqs, Bool.and_eq_true, enc_beq K p t a b ha.1 hb.1,
      enc_beqs K p (t' :: ts) _ _ ha.2 hb.2]
    simp only [encs, tupV_cons2, Val.pair.injEq]
  | [], _ :: _, _, ha, _ | [], _, _ :: _, _, hb | _ :: _, [], _, ha, _
  | _ :: _, _, [], _, hb => by simp_all [CoreSem.hasTys]
  | [_], _ :: _ :: _, _, ha, _ | [_], _, _ :: _ :: _, _, hb => by
    rw [CoreSem.hasTys, Bool.and_eq_true] at *; simp_all [CoreSem.hasTys]
  | _ :: _ :: _, [_], _, ha, _ | _ :: _ :: _, _, [_], _, hb => by
    rw [CoreSem.hasTys, Bool.and_eq_true] at *; simp_all [CoreSem.hasTys]
end

/-! ## Operators -/

/-- The binary operators of the fragment: the word semantics' (unsigned and Boolean), equality
of any type, and the short-circuit `&&`/`||`. -/
def opOK : BinOp → Bool
  | .addChecked | .subChecked | .mulChecked | .addWrap | .subWrap | .mulWrap
  | .udivChecked | .uremChecked | .udivNZ | .uremNZ | .band | .bor | .bxor
  | .shlChecked | .lshrChecked | .shlInRange | .lshrInRange
  | .eq | .ne | .ult | .ule | .ugt | .uge | .and | .or => true
  | _ => false

/-- A value and its term, or a trap of the term (which `mayFail`s). -/
def OutV (C : Nat → Val → Res) (Tot : Nat → Bool) (K : List CTy) (A : Env) (r : R DV) (k : TT) : Prop :=
  match r with
  | .ok v => Rel C K A v k
  | .trap => ev C A k.tm = .trap ∧ mayFail0 Tot k.tm = true
  | .err => True

theorem rel_word {K : List CTy} {A : Env} {w : Width} {n : Nat} {t : TT} :
    Rel C K A (.word w n) t ↔ t.ty = .bv w.bits ∧ ∃ X : BitVec w.bits, ev C A t.tm = .ok (.bv w.bits X) ∧
      X.toNat = n := by
  simp only [Rel, enc, TyOK]
  constructor
  · rintro ⟨he, hty, hn⟩
    exact ⟨hty, _, he, by simp [Nat.mod_eq_of_lt hn]⟩
  · rintro ⟨hty, X, he, rfl⟩
    exact ⟨by rw [he, BitVec.ofNat_toNat, BitVec.setWidth_eq], hty, X.isLt⟩

theorem rel_bool {K : List CTy} {A : Env} {b : Bool} {t : TT} :
    Rel C K A (.bool b) t ↔ t.ty = .bool ∧ ev C A t.tm = .ok (.bool b) := by
  simp only [Rel, enc, TyOK]; exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem okR_ok {A : Env} {t : Tm} {v : Val} (h : ev C A t = .ok v) : okR (ev C A t) = true := by
  simp [h, okR]

theorem ev_op1_trap {A : Env} {o : Op1} {a : Tm} (h : ev C A a = .trap) : ev C A (.op1 o a) = .trap := by
  simp only [ev, denWith] at h ⊢; rw [h]; rfl

theorem ev_op2_trap {A : Env} {o : Op2} {a b : Tm} (h : ev C A a = .trap ∨ ev C A b = .trap) :
    ev C A (.op2 o a b) = .trap := by
  rcases h with h | h
  · simp only [ev, denWith] at h ⊢; rw [h]; rfl
  · rcases ev_cases (C := C) A a with ha | ⟨v, ha⟩
    · simp only [ev, denWith] at ha ⊢; rw [ha]; rfl
    · simp only [ev, denWith] at h ha ⊢; rw [ha]; simp only [Res.bind, h]

theorem ev_ite_trap {A : Env} {c a b : Tm} (h : ev C A c = .trap) : ev C A (.ite c a b) = .trap := by
  simp only [ev, denWith] at h ⊢; rw [h]; rfl

/-- `assert c a` traps where `a` does, whatever `c` is. -/
theorem ev_assert_trap {A : Env} {T : RTy} {c a : Tm} (h : ev C A a = .trap) :
    ev C A (Tm.assert T c a) = .trap := by
  simp only [Tm.assert, ev, denWith] at h ⊢
  rcases ev_cases (C := C) A c with hc | ⟨v, hc⟩
  · simp only [ev] at hc; rw [hc]; rfl
  · simp only [ev] at hc; rw [hc]
    simp only [Res.bind, Res.sel]
    split <;> simp_all

theorem ev_bin {A : Env} {o : BOp} {x y : Tm} {w : Nat} {X Y : BitVec w}
    (hx : ev C A x = .ok (.bv w X)) (hy : ev C A y = .ok (.bv w Y)) :
    ev C A (bin o x y) = .ok (.bv w (o.eval X Y)) := by
  simp only [ev, bin, denWith] at hx hy ⊢; simp [hx, hy, Res.bind, Op2.eval, Res.ofOption]

theorem ev_cmp {A : Env} {o : COp} {x y : Tm} {w : Nat} {X Y : BitVec w}
    (hx : ev C A x = .ok (.bv w X)) (hy : ev C A y = .ok (.bv w Y)) :
    ev C A (cmp o x y) = .ok (.bool (o.eval X Y)) := by
  simp only [ev, cmp, denWith] at hx hy ⊢; simp [hx, hy, Res.bind, Op2.eval, Res.ofOption]

theorem ev_lit (A : Env) (w n : Nat) : ev C A (Tm.bvLit w n) = .ok (.bv w (BitVec.ofNat w n)) := rfl

theorem ev_bnot {A : Env} {t : Tm} {b : Bool} (h : ev C A t = .ok (.bool b)) :
    ev C A (Tm.bnot t) = .ok (.bool !b) := by
  simp only [ev, Tm.bnot, denWith] at h ⊢; simp [h, Res.bind, Op1.eval, Res.ofOption]

theorem ev_cast {A : Env} {t : Tm} {w v : Nat} {X : BitVec w} (h : ev C A t = .ok (.bv w X)) :
    ev C A (.op1 (.cast v) t) = .ok (.bv v (X.setWidth v)) := by
  simp only [ev, denWith] at h ⊢; simp [h, Res.bind, Op1.eval, Res.ofOption]

theorem ev_extract {A : Env} {t : Tm} {w lo len : Nat} {X : BitVec w} (h : ev C A t = .ok (.bv w X)) :
    ev C A (.op1 (.extract lo len) t) = .ok (.bv len (X.extractLsb' lo len)) := by
  simp only [ev, denWith] at h ⊢; simp [h, Res.bind, Op1.eval, Res.ofOption]

theorem ev_assert {A : Env} {T : RTy} {c a : Tm} {b : Bool} (h : ev C A c = .ok (.bool b)) :
    ev C A (Tm.assert T c a) = if b then ev C A a else .trap := by
  simp only [ev, Tm.assert, denWith] at h ⊢; rw [h]; cases b <;> rfl

theorem mayFail0_assert (T : RTy) (c a : Tm) : mayFail0 Tot (Tm.assert T c a) = true := by
  simp [mayFail0, mayFailT, Tm.assert]

theorem outv_word {K : List CTy} {A : Env} {k : TT} {w : Width} {n : Nat} (hty : k.ty = .bv w.bits)
    {X : BitVec w.bits} (he : ev C A k.tm = .ok (.bv w.bits X)) (hn : X.toNat = n) :
    OutV C Tot K A (.ok (.word w n)) k := rel_word.2 ⟨hty, X, he, hn⟩

theorem outv_bool {K : List CTy} {A : Env} {k : TT} {b : Bool} (hty : k.ty = .bool)
    (he : ev C A k.tm = .ok (.bool b)) : OutV C Tot K A (.ok (.bool b)) k := rel_bool.2 ⟨hty, he⟩

/-- The result of `binop` on words. -/
theorem binop_bv_val {op : BinOp} {w : Nat} {xa : Tm} {b k : TT} {s s' : St} (K : List CTy)
    (h : binop op ⟨xa, .bv w⟩ b s = .ok (k, s')) (hop : opOK op = true)
    (hne : op ≠ .eq ∧ op ≠ .ne ∧ op ≠ .and ∧ op ≠ .or) :
    b.ty = .bv w ∧ s' = s ∧ (∀ n, cbelow n xa = true → cbelow n b.tm = true → cbelow n k.tm = true) ∧
    (∀ A, (ev C A xa = .trap ∧ mayFail0 Tot xa = true) ∨ (ev C A b.tm = .trap ∧ mayFail0 Tot b.tm = true) →
      ev C A k.tm = .trap ∧ mayFail0 Tot k.tm = true) ∧
    ∀ A (wd : Width) (X Y : BitVec w), wd.bits = w → ev C A xa = .ok (.bv w X) →
      ev C A b.tm = .ok (.bv w Y) →
      OutV C Tot K A (Clever.Kernel.CoreSem.evalBin op (.uint wd X.toNat) (.uint wd Y.toNat) >>=
        CoreSem.ofValue) k := by
  obtain ⟨xb, tb⟩ := b
  unfold binop at h
  simp only at h
  split at h
  · obtain ⟨_, _, h1, _⟩ := bind_ok h; exact absurd h1 throw_ne
  · rename_i hb
    have hb' : tb = .bv w := by simpa using hb
    subst hb'
    refine ⟨rfl, ?_⟩
    cases op <;> simp only [opOK, Bool.false_eq_true] at hop <;> simp only at h <;>
      simp only [ne_eq, not_true_eq_false, false_and, and_false] at hne <;>
      obtain ⟨rfl, rfl⟩ := pure_ok h <;>
      refine ⟨rfl, ?_, ?_, ?_⟩
    -- no calls
    case' addChecked.refine_1 | subChecked.refine_1 | mulChecked.refine_1 | addWrap.refine_1
      | subWrap.refine_1 | mulWrap.refine_1 | udivChecked.refine_1 | uremChecked.refine_1
      | udivNZ.refine_1 | uremNZ.refine_1 | band.refine_1 | bor.refine_1 | bxor.refine_1
      | shlChecked.refine_1 | lshrChecked.refine_1 | shlInRange.refine_1 | lshrInRange.refine_1
      | ult.refine_1 | ule.refine_1 | ugt.refine_1 | uge.refine_1 =>
      intro n h1 h2
      simp [cbelow, Tm.assert, Tm.bnot, Tm.bvLit, bin, cmp, boolT, h1, h2]
    -- strict in both operands
    case' addChecked.refine_2 | subChecked.refine_2 | mulChecked.refine_2 | addWrap.refine_2
      | subWrap.refine_2 | mulWrap.refine_2 | udivChecked.refine_2 | uremChecked.refine_2
      | udivNZ.refine_2 | uremNZ.refine_2 | band.refine_2 | bor.refine_2 | bxor.refine_2
      | shlChecked.refine_2 | lshrChecked.refine_2 | shlInRange.refine_2 | lshrInRange.refine_2
      | ult.refine_2 | ule.refine_2 | ugt.refine_2 | uge.refine_2 =>
      intro A hA
      have h : ev C A xa = .trap ∨ ev C A xb = .trap := hA.imp (·.1) (·.1)
      refine ⟨?_, ?_⟩
      · first
          | exact ev_assert_trap (ev_op2_trap h)
          | exact ev_op2_trap h
          | exact ev_op2_trap h.symm
      · rcases hA with ⟨_, hm⟩ | ⟨_, hm⟩ <;>
          simp_all [mayFail0, mayFailT, Tm.assert, Tm.bnot, Tm.bvLit, bin, cmp, boolT]
    -- the value
    all_goals
      intro A wd X Y hw hX hY
      subst hw
      have hXl := X.isLt; have hYl := Y.isLt
      simp only [Clever.Kernel.CoreSem.evalBin, Clever.Kernel.FromCoreSound.Width.bne_self,
        Bool.false_eq_true, ite_false]
    case addChecked.refine_3 =>
      have hs := ev_bin (o := .add) hX hY
      have hc := ev_bnot (ev_cmp (o := .ult) hs hX)
      simp only [COp.eval, BOp.eval, Clever.Kernel.FromCoreSound.bv_add_ult, Bool.not_not] at hc
      split
      · rename_i hlt
        simp only [Clever.Kernel.CoreSem.ok_bind, CoreSem.ofValue]
        exact outv_word rfl (by simp only [ev_assert hc, hlt, decide_true, ite_true, hs, BOp.eval])
          (Clever.Kernel.FromCoreSound.bv_add_toNat hlt)
      · rename_i hlt
        simp only [Clever.Kernel.CoreSem.trap_bind]
        exact ⟨by simp only [ev_assert hc, hlt, decide_false, Bool.false_eq_true, ite_false],
          mayFail0_assert _ _ _⟩
    case subChecked.refine_3 =>
      have hc := ev_bnot (ev_cmp (o := .ult) hX hY)
      simp only [COp.eval, BitVec.ult] at hc
      split
      · rename_i hle
        simp only [Clever.Kernel.CoreSem.ok_bind, CoreSem.ofValue]
        have : (!decide (X.toNat < Y.toNat)) = true := by simp; omega
        exact outv_word rfl (by simp only [ev_assert hc, this, ite_true, ev_bin hX hY, BOp.eval])
          (Clever.Kernel.FromCoreSound.bv_sub_toNat hle)
      · rename_i hle
        simp only [Clever.Kernel.CoreSem.trap_bind]
        have : (!decide (X.toNat < Y.toNat)) = false := by simp; omega
        exact ⟨by simp only [ev_assert hc, this, Bool.false_eq_true, ite_false],
          mayFail0_assert _ _ _⟩
    case mulChecked.refine_3 =>
      have hh := ev_extract (lo := wd.bits) (len := wd.bits)
        (ev_bin (o := .mul) (ev_cast (v := 2 * wd.bits) hX) (ev_cast (v := 2 * wd.bits) hY))
      have hc := ev_cmp (o := .eq) hh (ev_lit A wd.bits 0)
      simp only [COp.eval, BOp.eval] at hc
      rw [show BitVec.ofNat wd.bits 0 = 0#wd.bits from rfl,
        Clever.Kernel.FromCoreSound.bv_mul_hi] at hc
      split
      · rename_i hlt
        simp only [Clever.Kernel.CoreSem.ok_bind, CoreSem.ofValue]
        exact outv_word rfl (by simp only [ev_assert hc, hlt, decide_true, ite_true, ev_bin hX hY,
          BOp.eval]) (Clever.Kernel.FromCoreSound.bv_mul_toNat hlt)
      · rename_i hlt
        simp only [Clever.Kernel.CoreSem.trap_bind]
        exact ⟨by simp only [ev_assert hc, hlt, decide_false, Bool.false_eq_true, ite_false],
          mayFail0_assert _ _ _⟩
    case addWrap.refine_3 =>
      simp only [Clever.Kernel.CoreSem.ok_bind, CoreSem.ofValue]
      exact outv_word rfl (ev_bin hX hY) (by simp [BOp.eval, BitVec.toNat_add])
    case subWrap.refine_3 =>
      simp only [Clever.Kernel.CoreSem.ok_bind, CoreSem.ofValue]
      exact outv_word rfl (ev_bin hX hY) (Clever.Kernel.FromCoreSound.bv_sub_wrap X Y)
    case mulWrap.refine_3 =>
      simp only [Clever.Kernel.CoreSem.ok_bind, CoreSem.ofValue]
      exact outv_word rfl (ev_bin hX hY) (by simp [BOp.eval, BitVec.toNat_mul])
    case udivChecked.refine_3 | uremChecked.refine_3 =>
      have hc := ev_bnot (ev_cmp (o := .eq) hY (ev_lit A wd.bits 0))
      simp only [COp.eval] at hc
      rw [show BitVec.ofNat wd.bits 0 = 0#wd.bits from rfl,
        Clever.Kernel.FromCoreSound.bv_eq_zero] at hc
      split
      · rename_i hz
        simp only [Clever.Kernel.CoreSem.trap_bind]
        exact ⟨by simp only [ev_assert hc, hz, decide_true, Bool.not_true, Bool.false_eq_true,
          ite_false], mayFail0_assert _ _ _⟩
      · rename_i hz
        simp only [Clever.Kernel.CoreSem.ok_bind, CoreSem.ofValue]
        apply outv_word rfl
        · rw [ev_assert hc]; simp only [hz, decide_false, Bool.not_false, ite_true]
          exact ev_bin hX hY
        · simp [BOp.eval, BitVec.toNat_udiv, BitVec.toNat_umod]
    case udivNZ.refine_3 | uremNZ.refine_3 =>
      split
      · simp only [Clever.Kernel.CoreSem.err_bind]; trivial
      · simp only [Clever.Kernel.CoreSem.ok_bind, CoreSem.ofValue]
        exact outv_word rfl (ev_bin hX hY) (by simp [BOp.eval, BitVec.toNat_udiv, BitVec.toNat_umod])
    case band.refine_3 | bor.refine_3 | bxor.refine_3 =>
      simp only [Clever.Kernel.CoreSem.ok_bind, CoreSem.ofValue]
      exact outv_word rfl (ev_bin hX hY) (by simp [BOp.eval])
    case shlChecked.refine_3 | lshrChecked.refine_3 =>
      have hc := ev_cmp (o := .ult) hY (ev_lit A wd.bits wd.bits)
      simp only [COp.eval, Clever.Kernel.FromCoreSound.bv_ult_w] at hc
      split
      · rename_i hlt
        simp only [Clever.Kernel.CoreSem.ok_bind, CoreSem.ofValue]
        apply outv_word rfl
        · rw [ev_assert hc]; simp only [hlt, decide_true, ite_true]
          exact ev_bin hX hY
        · simp [BOp.eval, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_shiftLeft,
            BitVec.toNat_ushiftRight]
      · rename_i hlt
        simp only [Clever.Kernel.CoreSem.trap_bind]
        exact ⟨by simp only [ev_assert hc, hlt, decide_false, Bool.false_eq_true, ite_false],
          mayFail0_assert _ _ _⟩
    case shlInRange.refine_3 | lshrInRange.refine_3 =>
      split
      · simp only [Clever.Kernel.CoreSem.ok_bind, CoreSem.ofValue]
        refine outv_word rfl (ev_bin hX hY) ?_
        simp [BOp.eval, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_shiftLeft,
          BitVec.toNat_ushiftRight]
      · simp only [Clever.Kernel.CoreSem.err_bind]; trivial
    case ult.refine_3 | ule.refine_3 | ugt.refine_3 | uge.refine_3 =>
      simp only [Clever.Kernel.CoreSem.ok_bind, CoreSem.ofValue]
      refine outv_bool rfl ?_
      first
        | (rw [show (boolT (cmp .ult xa xb)).tm = cmp .ult xa xb from rfl, ev_cmp hX hY]
           simp [COp.eval, BitVec.ult])
        | (rw [show (boolT (cmp .ule xa xb)).tm = cmp .ule xa xb from rfl, ev_cmp hX hY]
           simp [COp.eval, BitVec.ule])
        | (rw [show (boolT (cmp .ult xb xa)).tm = cmp .ult xb xa from rfl, ev_cmp hY hX]
           simp [COp.eval, BitVec.ult])
        | (rw [show (boolT (cmp .ule xb xa)).tm = cmp .ule xb xa from rfl, ev_cmp hY hX]
           simp [COp.eval, BitVec.ule])

/-- The result of `binop` on Booleans (`&&`/`||` are translated before `binop`). -/
theorem binop_bool_val {op : BinOp} {xa : Tm} {b k : TT} {s s' : St} (K : List CTy)
    (h : binop op ⟨xa, .bool⟩ b s = .ok (k, s'))
    (hne : op ≠ .eq ∧ op ≠ .ne ∧ op ≠ .and ∧ op ≠ .or) :
    b.ty = .bool ∧ s' = s ∧ (∀ n, cbelow n xa = true → cbelow n b.tm = true → cbelow n k.tm = true) ∧
    (∀ A, (ev C A xa = .trap ∧ mayFail0 Tot xa = true) ∨ (ev C A b.tm = .trap ∧ mayFail0 Tot b.tm = true) →
      ev C A k.tm = .trap ∧ mayFail0 Tot k.tm = true) ∧
    ∀ A (x y : Bool), ev C A xa = .ok (.bool x) → ev C A b.tm = .ok (.bool y) →
      OutV C Tot K A (Clever.Kernel.CoreSem.evalBin op (.bool x) (.bool y) >>= CoreSem.ofValue) k := by
  unfold binop at h
  simp only at h
  obtain ⟨yb, s1, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, hbt, rfl⟩ := asBool_ok h1
  refine ⟨hbt, ?_⟩
  cases op <;> simp only at h2 <;>
    simp only [ne_eq, not_true_eq_false, false_and, and_false] at hne <;>
    first | exact absurd h2 refuse_ne | (obtain ⟨rfl, rfl⟩ := pure_ok h2)
  case band | bor =>
    refine ⟨rfl, fun n hc1 hc2 => by simp [cbelow, boolT, Tm.seq, Tm.band, Tm.bor, Tm.ff, Tm.tt,
      hc1, hc2], ?_, ?_⟩
    · intro A hA
      have h : ev C A xa = .trap ∨ ev C A b.tm = .trap := hA.imp (·.1) (·.1)
      refine ⟨ev_op1_trap (ev_op2_trap (h.symm.imp id ev_ite_trap)), ?_⟩
      rcases hA with ⟨_, hm⟩ | ⟨_, hm⟩ <;>
        simp_all [mayFail0, mayFailT, boolT, Tm.seq, Tm.band, Tm.bor]
    · intro A x y hx hy
      simp only [ev] at hx hy
      simp only [Clever.Kernel.CoreSem.evalBin, Clever.Kernel.CoreSem.ok_bind, CoreSem.ofValue]
      refine outv_bool rfl ?_
      simp only [ev, boolT, Tm.seq, Tm.band, Tm.bor, Tm.ff, Tm.tt, denWith, hx, hy]
      cases x <;> cases y <;> rfl
  case bxor =>
    refine ⟨rfl, fun n hc1 hc2 => by simp [cbelow, boolT, Tm.bnot, Tm.eq, hc1, hc2], ?_, ?_⟩
    · intro A hA
      have h : ev C A xa = .trap ∨ ev C A b.tm = .trap := hA.imp (·.1) (·.1)
      refine ⟨ev_op1_trap (ev_op2_trap h), ?_⟩
      rcases hA with ⟨_, hm⟩ | ⟨_, hm⟩ <;> simp_all [mayFail0, mayFailT, boolT, Tm.bnot, Tm.eq]
    · intro A x y hx hy
      simp only [ev] at hx hy
      simp only [Clever.Kernel.CoreSem.evalBin, Clever.Kernel.CoreSem.ok_bind, CoreSem.ofValue]
      refine outv_bool rfl ?_
      simp only [ev, boolT, Tm.bnot, Tm.eq, denWith, hx, hy]
      cases x <;> cases y <;> rfl

/-- `==` and `!=` are translated alike at every type. -/
theorem binop_eqne {op : BinOp} {a b k : TT} {s s' : St} (h : binop op a b s = .ok (k, s'))
    (hop : op = .eq ∨ op = .ne) :
    s' = s ∧ k.ty = .bool ∧ k.tm = (if op = .eq then Tm.eq a.tm b.tm else Tm.bnot (Tm.eq a.tm b.tm)) := by
  obtain ⟨xa, ta⟩ := a
  unfold binop at h
  rcases hop with rfl | rfl <;> cases ta <;> try simp only at h
  all_goals first
    | (obtain ⟨yb, s1, h1, h2⟩ := bind_ok h
       obtain ⟨rfl, -, rfl⟩ := asBool_ok h1
       obtain ⟨rfl, rfl⟩ := pure_ok h2
       simp [boolT])
    | (split at h
       · obtain ⟨_, _, h1, _⟩ := bind_ok h; exact absurd h1 throw_ne
       · try simp only at h
         obtain ⟨rfl, rfl⟩ := pure_ok h; simp [boolT])

theorem rel_ok {K : List CTy} {A : Env} {v : DV} {t : TT} (h : Rel C K A v t) : okR (ev C A t.tm) = true :=
  okR_ok h.1

/-- `binop`: strict in both operands, and the value `evalBin` gives. -/
theorem binop_ok {op : BinOp} {a b k : TT} {s s' : St} (K : List CTy) (p : Program) (t : CTy)
    (h : binop op a b s = .ok (k, s')) (hop : opOK op = true) (hao : op ≠ .and ∧ op ≠ .or) :
    s' = s ∧ (∀ n, cbelow n a.tm = true → cbelow n b.tm = true → cbelow n k.tm = true) ∧
    (∀ A, (ev C A a.tm = .trap ∧ mayFail0 Tot a.tm = true) ∨ (ev C A b.tm = .trap ∧ mayFail0 Tot b.tm = true) →
      ev C A k.tm = .trap ∧ mayFail0 Tot k.tm = true) ∧
    ∀ A va vb, Rel C K A va a → Rel C K A vb b → OutV C Tot K A (CoreSem.evalBin p t op va vb) k := by
  by_cases heq : op = .eq ∨ op = .ne
  · obtain ⟨rfl, hty, htm⟩ := binop_eqne h heq
    have hstrict : ∀ A, (ev C A a.tm = .trap ∧ mayFail0 Tot a.tm = true) ∨
        (ev C A b.tm = .trap ∧ mayFail0 Tot b.tm = true) → ev C A k.tm = .trap ∧ mayFail0 Tot k.tm = true := by
      intro A hA
      have h : ev C A a.tm = .trap ∨ ev C A b.tm = .trap := hA.imp (·.1) (·.1)
      rw [htm]
      split
      · exact ⟨ev_op2_trap h, by rcases hA with ⟨_, hm⟩ | ⟨_, hm⟩ <;> simp_all [mayFail0, mayFailT, Tm.eq]⟩
      · exact ⟨ev_op1_trap (ev_op2_trap h),
          by rcases hA with ⟨_, hm⟩ | ⟨_, hm⟩ <;> simp_all [mayFail0, mayFailT, Tm.eq, Tm.bnot]⟩
    refine ⟨rfl, fun n h1 h2 => by rw [htm]; split <;> simp [cbelow, Tm.eq, Tm.bnot, h1, h2],
      hstrict, fun A va vb ha hb => ?_⟩
    have hev : ev C A (Tm.eq a.tm b.tm) = .ok (.bool (enc K va == enc K vb)) := by
      have h1 := ha.1; have h2 := hb.1
      simp only [ev] at h1 h2
      simp only [ev, Tm.eq, denWith]
      rw [h1, h2]; rfl
    rcases heq with rfl | rfl
    · simp only [CoreSem.evalBin]
      split
      · rename_i hty2
        simp only [Bool.and_eq_true] at hty2
        refine outv_bool hty ?_
        rw [htm]; simp only [↓reduceIte]; rw [hev]
        congr 2
        rw [Bool.eq_iff_iff, enc_beq K p t va vb hty2.1 hty2.2, beq_iff_eq]
      · trivial
    · simp only [CoreSem.evalBin]
      split
      · rename_i hty2
        simp only [Bool.and_eq_true] at hty2
        refine outv_bool hty ?_
        rw [htm]; simp only [reduceCtorEq, ↓reduceIte]; rw [ev_bnot hev]
        congr 2
        rw [Bool.eq_iff_iff, Bool.not_eq_true', Bool.not_eq_true', Bool.eq_false_iff,
          Bool.eq_false_iff, ne_eq, ne_eq, enc_beq K p t va vb hty2.1 hty2.2, beq_iff_eq]
      · trivial
  · have hne : op ≠ .eq ∧ op ≠ .ne ∧ op ≠ .and ∧ op ≠ .or :=
      ⟨fun e => heq (.inl e), fun e => heq (.inr e), hao.1, hao.2⟩
    have hev : ∀ va vb, CoreSem.evalBin p t op va vb =
        (match va.scalar, vb.scalar with
         | some a, some b => Clever.Kernel.CoreSem.evalBin op a b >>= CoreSem.ofValue
         | _, _ => .err) := by
      intro va vb
      cases op <;> first | rfl | (exfalso; simp_all)
    obtain ⟨xa, ta⟩ := a
    cases ta with
    | bool =>
      obtain ⟨hbt, rfl, hnc, hst, hval⟩ := binop_bool_val (C := C) (Tot := Tot) K h hne
      refine ⟨rfl, hnc, hst, fun A va vb ha hb => ?_⟩
      rw [hev]
      cases va with
      | bool x =>
        obtain ⟨-, hx⟩ := rel_bool.1 ha
        cases vb with
        | bool y => exact hval A x y hx (rel_bool.1 hb).2
        | word w n => exact absurd (rel_word.1 hb).1 (by rw [hbt]; simp)
        | _ => trivial
      | word w n => exact absurd (rel_word.1 ha).1 (by simp)
      | _ => trivial
    | bv w =>
      obtain ⟨hbt, rfl, hnc, hst, hval⟩ := binop_bv_val (C := C) (Tot := Tot) K h hop hne
      refine ⟨rfl, hnc, hst, fun A va vb ha hb => ?_⟩
      rw [hev]
      cases va with
      | word wd x =>
        obtain ⟨hwa, X, hX, rfl⟩ := rel_word.1 ha
        simp only [Ty.bv.injEq] at hwa
        subst hwa
        cases vb with
        | word wd' y =>
          obtain ⟨hwb, Y, hY, rfl⟩ := rel_word.1 hb
          rw [hbt] at hwb
          simp only [Ty.bv.injEq] at hwb
          have := Clever.Kernel.FromCoreSound.Width.bits_inj hwb
          subst this
          exact hval A wd X Y rfl hX hY
        | bool _ => exact absurd (rel_bool.1 hb).1 (by rw [hbt]; simp)
        | _ => trivial
      | bool _ => exact absurd (rel_bool.1 ha).1 (by simp)
      | _ => trivial
    | _ =>
      exfalso
      unfold binop at h
      simp only at h
      split at h
      · obtain ⟨_, _, h1, _⟩ := bind_ok h; exact absurd h1 throw_ne
      · cases op <;> simp_all <;> exact absurd h refuse_ne

/-! ## The fragment -/

/-- The conversions of the fragment (`sext` is signed). -/
def castOK : CastKind → Bool
  | .zext | .trunc | .boolToUInt | .checked => true
  | _ => false

/-- A place the fragment reads: a local, a constant, a field of a record or of a variant at one. -/
def fragPl : Place → Bool
  | .var .. | .const .. => true
  | .field _ b _ _ _ | .variantField _ b _ _ => fragPl b
  | _ => false

mutual
/-- An expression of the fragment (see the module doc), everywhere inside it; it calls only the
Core functions `G` names. -/
def fragE (G : String → Bool) : Expr → Bool
  | .lit .. | .boolLit .. | .unit _ | .var .. | .const .. | .unreachable _ | .unwrapFail .. => true
  | .unary _ _ a | .field _ a _ _ _ | .variantField _ a _ _ | .arrayRepeat _ a _ => fragE G a
  | .cast t k a => castOK k && !(a.ty.isSInt || t.isSInt) && fragE G a
  | .binary _ _ op a b => opOK op && fragE G a && fragE G b
  | .ite _ c a b => fragE G c && fragE G a && fragE G b
  | .block _ ss r => fragSs G ss && fragE G r
  | .tuple _ es | .record _ _ es | .construct _ _ es | .arrayLit _ es => fragEs G es
  | .cases _ sc arms d => fragE G sc && !(sc matches .call ..) && fragArms G arms && fragOpt G d && !arms.isEmpty
  | .call _ _ g args => G g && fragArgs G args
  | .ofPlace _ pl => fragPl pl
  | .index _ _ a i _ => fragE G a && fragE G i
  | .sliceOp _ _ op pls args _ => fragSliceOp G op pls args
  | _ => false
def fragSliceOp (G : String → Bool) (op : SliceOp) (pls : List Place) (args : List Expr) : Bool :=
  match op, pls, args with
  | .bufShare, [pl], [] => fragPl pl
  | .len, [pl], [] => fragPl pl
  | .bufNew, [], [] => true
  | .bufWithCap, [], [e] => fragE G e
  | .bufLit _, [], [] => true
  | .bufOfSlice, [pl], [] => fragPl pl
  | .bufZeros, [], [e] => fragE G e
  | .bufPush, [.var ..], [v] => fragE G v
  | .bufAppend, [.var .., pl2], [] => fragPl pl2
  | .bufTruncate, [.var ..], [e] => fragE G e
  | .bufResize, [.var ..], [ne, fe] | .bufResizeUninit, [.var ..], [ne, fe] =>
    fragE G ne && fragE G fe
  | .bufSwap, [pl], [] => fragPl pl
  | .bufSwap, [.var ..], [ie, je] => fragE G ie && fragE G je
  | .copyFrom, [.var .., pl2], [] => fragPl pl2
  | .fill, [.var ..], [fe] => fragE G fe
  | _, _, _ => false
def fragEs (G : String → Bool) : List Expr → Bool
  | [] => true
  | e :: es => fragE G e && fragEs G es
def fragArms (G : String → Bool) : List CaseArm → Bool
  | [] => true
  | .mk _ b :: arms => fragE G b && fragArms G arms
def fragOpt (G : String → Bool) : Option Expr → Bool
  | some e => fragE G e
  | none => true
def fragS (G : String → Bool) : Stmt → Bool
  | .let _ _ _ _ e | .expr _ e | .letTuple _ _ e => fragE G e
  | .assign _ (.var ..) e => fragE G e
  | .assign _ (.index _ _ (.var ..) i _) e => fragE G i && fragE G e
  | .forRange _ _ _ (.lit _ a) (.lit _ b) body => decide (b ≤ a + 64) && fragSs G body
  | _ => false
def fragSs (G : String → Bool) : List Stmt → Bool
  | [] => true
  | s :: ss => fragS G s && fragSs G ss
def fragArgs (G : String → Bool) : List CallArg → Bool
  | [] => true
  | a :: as => fragArg G a && fragArgs G as
def fragArg (G : String → Bool) : CallArg → Bool
  | .val e | .refTemp e => fragE G e
  | .ref pl => fragPl pl
  | .refMut _ => false
end

/-- A law of the fragment: its claim. -/
def fragLaw (G : String → Bool) (l : Clever.Core.Law) : Bool := fragE G l.claim

theorem fragPl_ctl : ∀ pl : Place, fragPl pl = true → True := fun _ _ => trivial

mutual
theorem frag_ctl (G : String → Bool) : ∀ e : Expr, fragE G e = true → exprCtl e = false
  | .lit .., _ | .boolLit .., _ | .unit _, _ | .var .., _ | .const .., _ | .unreachable _, _
  | .unwrapFail .., _ => by simp [exprCtl]
  | .unary _ _ a, h | .field _ a _ _ _, h | .variantField _ a _ _, h => by
    simp only [fragE] at h; simp [exprCtl, frag_ctl G a h]
  | .cast _ _ a, h => by
    simp only [fragE, Bool.and_eq_true] at h; simp [exprCtl, frag_ctl G a h.2]
  | .binary _ _ _ a b, h => by
    simp only [fragE, Bool.and_eq_true] at h; simp [exprCtl, frag_ctl G a h.1.2, frag_ctl G b h.2]
  | .ite _ c a b, h => by
    simp only [fragE, Bool.and_eq_true] at h
    simp [exprCtl, frag_ctl G c h.1.1, frag_ctl G a h.1.2, frag_ctl G b h.2]
  | .block _ ss r, h => by
    simp only [fragE, Bool.and_eq_true] at h; simp [exprCtl, fragSs_ctl G ss h.1, frag_ctl G r h.2]
  | .tuple _ es, h | .record _ _ es, h | .construct _ _ es, h | .arrayLit _ es, h => by
    simp only [fragE] at h; simp [exprCtl, fragEs_ctl G es h]
  | .cases _ sc arms d, h => by
    simp only [fragE, Bool.and_eq_true] at h
    simp [exprCtl, frag_ctl G sc h.1.1.1.1, fragArms_ctl G arms h.1.1.2, fragOpt_ctl G d h.1.2]
  | .call _ _ _ args, h => by
    simp only [fragE, Bool.and_eq_true] at h; simp [exprCtl, fragArgs_ctl G args h.2]
  | .ofPlace .., _ | .sliceOp .., _ | .index .., _ | .arrayRepeat .., _ => rfl
  | .intrinsic .., h | .prim .., h => by simp [fragE] at h
theorem fragEs_ctl (G : String → Bool) : ∀ es : List Expr, fragEs G es = true → exprsCtl es = false
  | [], _ => rfl
  | e :: es, h => by
    simp only [fragEs, Bool.and_eq_true] at h; simp [exprsCtl, frag_ctl G e h.1, fragEs_ctl G es h.2]
theorem fragArms_ctl (G : String → Bool) : ∀ arms : List CaseArm, fragArms G arms = true → armsCtl arms = false
  | [], _ => rfl
  | .mk _ b :: arms, h => by
    simp only [fragArms, Bool.and_eq_true] at h
    simp [armsCtl, frag_ctl G b h.1, fragArms_ctl G arms h.2]
theorem fragOpt_ctl (G : String → Bool) : ∀ d : Option Expr, fragOpt G d = true → optCtl d = false
  | some e, h => by simp only [fragOpt] at h; simp [optCtl, frag_ctl G e h]
  | none, _ => rfl
theorem fragS_ctl (G : String → Bool) : ∀ st : Stmt, fragS G st = true → stmtCtl st = false
  | .let _ _ _ _ e, h | .expr _ e, h | .letTuple _ _ e, h => by
    simp only [fragS] at h; simp [stmtCtl, frag_ctl G e h]
  | .assign _ (.var ..) e, h => by simp only [fragS] at h; simp [stmtCtl, frag_ctl G e h]
  | .assign _ (.index _ _ (.var ..) _ _) e, h => by
    simp only [fragS, Bool.and_eq_true] at h; simp [stmtCtl, frag_ctl G e h.2]
  | .forRange _ _ _ (.lit _ a) (.lit _ b) body, h => by
    simp only [fragS, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [stmtCtl, fragSs_ctl G body h.2, decide_eq_false (by omega : ¬ b > a + 64)]
  | .assign _ (.const ..) _, h | .assign _ (.index _ _ (.const ..) _ _) _, h
  | .assign _ (.index _ _ (.index ..) _ _) _, h | .assign _ (.index _ _ (.field ..) _ _) _, h
  | .assign _ (.index _ _ (.sub ..) _ _) _, h | .assign _ (.index _ _ (.records ..) _ _) _, h
  | .assign _ (.index _ _ (.variantField ..) _ _) _, h
  | .assign _ (.field ..) _, h | .assign _ (.sub ..) _, h | .assign _ (.records ..) _, h
  | .assign _ (.variantField ..) _, h
  | .forRange _ _ _ (.lit ..) (.boolLit ..) _, h | .forRange _ _ _ (.lit ..) (.unit _) _, h
  | .forRange _ _ _ (.lit ..) (.var ..) _, h | .forRange _ _ _ (.lit ..) (.const ..) _, h
  | .forRange _ _ _ (.lit ..) (.unary ..) _, h | .forRange _ _ _ (.lit ..) (.binary ..) _, h
  | .forRange _ _ _ (.lit ..) (.cast ..) _, h | .forRange _ _ _ (.lit ..) (.ite ..) _, h
  | .forRange _ _ _ (.lit ..) (.block ..) _, h | .forRange _ _ _ (.lit ..) (.unreachable _) _, h
  | .forRange _ _ _ (.lit ..) (.unwrapFail ..) _, h | .forRange _ _ _ (.lit ..) (.tuple ..) _, h
  | .forRange _ _ _ (.lit ..) (.record ..) _, h | .forRange _ _ _ (.lit ..) (.field ..) _, h
  | .forRange _ _ _ (.lit ..) (.construct ..) _, h | .forRange _ _ _ (.lit ..) (.variantField ..) _, h
  | .forRange _ _ _ (.lit ..) (.cases ..) _, h | .forRange _ _ _ (.lit ..) (.call ..) _, h
  | .forRange _ _ _ (.lit ..) (.ofPlace ..) _, h | .forRange _ _ _ (.lit ..) (.sliceOp ..) _, h
  | .forRange _ _ _ (.lit ..) (.intrinsic ..) _, h | .forRange _ _ _ (.lit ..) (.index ..) _, h
  | .forRange _ _ _ (.lit ..) (.arrayLit ..) _, h | .forRange _ _ _ (.lit ..) (.arrayRepeat ..) _, h
  | .forRange _ _ _ (.lit ..) (.prim ..) _, h
  | .forRange _ _ _ (.boolLit ..) _ _, h | .forRange _ _ _ (.unit _) _ _, h
  | .forRange _ _ _ (.var ..) _ _, h | .forRange _ _ _ (.const ..) _ _, h
  | .forRange _ _ _ (.unary ..) _ _, h | .forRange _ _ _ (.binary ..) _ _, h
  | .forRange _ _ _ (.cast ..) _ _, h | .forRange _ _ _ (.ite ..) _ _, h
  | .forRange _ _ _ (.block ..) _ _, h | .forRange _ _ _ (.unreachable _) _ _, h
  | .forRange _ _ _ (.unwrapFail ..) _ _, h | .forRange _ _ _ (.tuple ..) _ _, h
  | .forRange _ _ _ (.record ..) _ _, h | .forRange _ _ _ (.field ..) _ _, h
  | .forRange _ _ _ (.construct ..) _ _, h | .forRange _ _ _ (.variantField ..) _ _, h
  | .forRange _ _ _ (.cases ..) _ _, h | .forRange _ _ _ (.call ..) _ _, h
  | .forRange _ _ _ (.ofPlace ..) _ _, h | .forRange _ _ _ (.sliceOp ..) _ _, h
  | .forRange _ _ _ (.intrinsic ..) _ _, h | .forRange _ _ _ (.index ..) _ _, h
  | .forRange _ _ _ (.arrayLit ..) _ _, h | .forRange _ _ _ (.arrayRepeat ..) _ _, h
  | .forRange _ _ _ (.prim ..) _ _, h
  | .ret .., h | .forChunks .., h | .while .., h | .brk _, h => by
    simp [fragS] at h
theorem fragSs_ctl (G : String → Bool) : ∀ ss : List Stmt, fragSs G ss = true → stmtsCtl ss = false
  | [], _ => rfl
  | st :: ss, h => by
    simp only [fragSs, Bool.and_eq_true] at h; simp [stmtsCtl, fragS_ctl G st h.1, fragSs_ctl G ss h.2]
theorem fragArgs_ctl (G : String → Bool) : ∀ as : List CallArg, fragArgs G as = true → argsCtl as = false
  | [], _ => rfl
  | a :: as, h => by
    simp only [fragArgs, Bool.and_eq_true] at h; simp [argsCtl, fragArg_ctl G a h.1, fragArgs_ctl G as h.2]
theorem fragArg_ctl (G : String → Bool) : ∀ a : CallArg, fragArg G a = true → argCtl a = false
  | .val e, h | .refTemp e, h => by simp only [fragArg] at h; simp [argCtl, frag_ctl G e h]
  | .ref _, _ => rfl
  | .refMut _, h => by simp [fragArg] at h
end

theorem fragArgs_noMut (G : String → Bool) (p : Program) (c : String) : ∀ as : List CallArg,
    fragArgs G as = true → callNeedsJoin p c as = false
  | [], _ => rfl
  | a :: as, h => by
    simp only [fragArgs, Bool.and_eq_true] at h
    have ih := fragArgs_noMut G p c as h.2
    simp only [callNeedsJoin, List.any_cons] at ih ⊢
    rw [ih]
    cases a <;> simp_all [fragArg]

mutual
/-- The fragment needs no continuation-passing translation. -/
theorem frag_k (G : String → Bool) (p : Program) : ∀ e : Expr, fragE G e = true → exprK? p e = false
  | .block _ ss r, h => by
    simp only [fragE, Bool.and_eq_true] at h; simp [exprK?, fragSs_k G p ss h.1, frag_k G p r h.2]
  | .ite _ c a b, h => by
    simp only [fragE, Bool.and_eq_true] at h
    simp [exprK?, frag_ctl G c h.1.1, frag_k G p a h.1.2, frag_k G p b h.2]
  | .cases _ sc arms d, h => by
    simp only [fragE, Bool.and_eq_true] at h
    simp [exprK?, frag_ctl G sc h.1.1.1.1, fragArms_k G p arms h.1.1.2, fragOpt_k G p d h.1.2]
  | .binary _ _ _ a b, h => by
    simp only [fragE, Bool.and_eq_true] at h; simp [exprK?, frag_k G p a h.1.2, frag_k G p b h.2]
  | .call _ _ c args, h => by
    simp only [fragE, Bool.and_eq_true] at h
    simp [exprK?, fragArgs_noMut G p c args h.2, fragArgs_ctl G args h.2]
  | .lit .., h | .boolLit .., h | .unit _, h | .var .., h | .const .., h | .unreachable _, h
  | .unwrapFail .., h | .unary .., h | .field .., h | .variantField .., h | .cast .., h
  | .tuple .., h | .record .., h | .construct .., h | .intrinsic .., h | .index .., h
  | .arrayLit .., h | .arrayRepeat .., h | .prim .., h | .ofPlace .., h | .sliceOp .., h => by
    simp only [exprK?]; exact frag_ctl G _ h
theorem fragArms_k (G : String → Bool) (p : Program) : ∀ arms : List CaseArm, fragArms G arms = true → armsK? p arms = false
  | [], _ => rfl
  | .mk _ b :: arms, h => by
    simp only [fragArms, Bool.and_eq_true] at h
    simp [armsK?, frag_k G p b h.1, fragArms_k G p arms h.2]
theorem fragOpt_k (G : String → Bool) (p : Program) : ∀ d : Option Expr, fragOpt G d = true → optK? p d = false
  | some e, h => by simp only [fragOpt] at h; simp [optK?, frag_k G p e h]
  | none, _ => rfl
theorem fragS_k (G : String → Bool) (p : Program) : ∀ st : Stmt, fragS G st = true → stmtK? p st = false
  | .let _ _ _ _ e, h | .expr _ e, h | .letTuple _ _ e, h => by
    simp only [fragS] at h; simp [stmtK?, frag_k G p e h]
  | .assign _ (.var ..) e, h => by simp only [fragS] at h; simp [stmtK?, frag_k G p e h]
  | .assign _ (.index _ _ (.var ..) _ _) e, h => by
    simp only [fragS, Bool.and_eq_true] at h; simp [stmtK?, frag_k G p e h.2]
  | .forRange _ _ _ (.lit _ a) (.lit _ b) body, h => by
    simp only [fragS, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [stmtK?, fragSs_k G p body h.2, decide_eq_false (by omega : ¬ b > a + 64)]
  | .assign _ (.const ..) _, h | .assign _ (.index _ _ (.const ..) _ _) _, h
  | .assign _ (.index _ _ (.index ..) _ _) _, h | .assign _ (.index _ _ (.field ..) _ _) _, h
  | .assign _ (.index _ _ (.sub ..) _ _) _, h | .assign _ (.index _ _ (.records ..) _ _) _, h
  | .assign _ (.index _ _ (.variantField ..) _ _) _, h
  | .assign _ (.field ..) _, h | .assign _ (.sub ..) _, h | .assign _ (.records ..) _, h
  | .assign _ (.variantField ..) _, h
  | .forRange _ _ _ (.lit ..) (.boolLit ..) _, h | .forRange _ _ _ (.lit ..) (.unit _) _, h
  | .forRange _ _ _ (.lit ..) (.var ..) _, h | .forRange _ _ _ (.lit ..) (.const ..) _, h
  | .forRange _ _ _ (.lit ..) (.unary ..) _, h | .forRange _ _ _ (.lit ..) (.binary ..) _, h
  | .forRange _ _ _ (.lit ..) (.cast ..) _, h | .forRange _ _ _ (.lit ..) (.ite ..) _, h
  | .forRange _ _ _ (.lit ..) (.block ..) _, h | .forRange _ _ _ (.lit ..) (.unreachable _) _, h
  | .forRange _ _ _ (.lit ..) (.unwrapFail ..) _, h | .forRange _ _ _ (.lit ..) (.tuple ..) _, h
  | .forRange _ _ _ (.lit ..) (.record ..) _, h | .forRange _ _ _ (.lit ..) (.field ..) _, h
  | .forRange _ _ _ (.lit ..) (.construct ..) _, h | .forRange _ _ _ (.lit ..) (.variantField ..) _, h
  | .forRange _ _ _ (.lit ..) (.cases ..) _, h | .forRange _ _ _ (.lit ..) (.call ..) _, h
  | .forRange _ _ _ (.lit ..) (.ofPlace ..) _, h | .forRange _ _ _ (.lit ..) (.sliceOp ..) _, h
  | .forRange _ _ _ (.lit ..) (.intrinsic ..) _, h | .forRange _ _ _ (.lit ..) (.index ..) _, h
  | .forRange _ _ _ (.lit ..) (.arrayLit ..) _, h | .forRange _ _ _ (.lit ..) (.arrayRepeat ..) _, h
  | .forRange _ _ _ (.lit ..) (.prim ..) _, h
  | .forRange _ _ _ (.boolLit ..) _ _, h | .forRange _ _ _ (.unit _) _ _, h
  | .forRange _ _ _ (.var ..) _ _, h | .forRange _ _ _ (.const ..) _ _, h
  | .forRange _ _ _ (.unary ..) _ _, h | .forRange _ _ _ (.binary ..) _ _, h
  | .forRange _ _ _ (.cast ..) _ _, h | .forRange _ _ _ (.ite ..) _ _, h
  | .forRange _ _ _ (.block ..) _ _, h | .forRange _ _ _ (.unreachable _) _ _, h
  | .forRange _ _ _ (.unwrapFail ..) _ _, h | .forRange _ _ _ (.tuple ..) _ _, h
  | .forRange _ _ _ (.record ..) _ _, h | .forRange _ _ _ (.field ..) _ _, h
  | .forRange _ _ _ (.construct ..) _ _, h | .forRange _ _ _ (.variantField ..) _ _, h
  | .forRange _ _ _ (.cases ..) _ _, h | .forRange _ _ _ (.call ..) _ _, h
  | .forRange _ _ _ (.ofPlace ..) _ _, h | .forRange _ _ _ (.sliceOp ..) _ _, h
  | .forRange _ _ _ (.intrinsic ..) _ _, h | .forRange _ _ _ (.index ..) _ _, h
  | .forRange _ _ _ (.arrayLit ..) _ _, h | .forRange _ _ _ (.arrayRepeat ..) _ _, h
  | .forRange _ _ _ (.prim ..) _ _, h
  | .ret .., h | .forChunks .., h | .while .., h | .brk _, h => by
    simp [fragS] at h
theorem fragSs_k (G : String → Bool) (p : Program) : ∀ ss : List Stmt, fragSs G ss = true → stmtsK? p ss = false
  | [], _ => rfl
  | st :: ss, h => by
    simp only [fragSs, Bool.and_eq_true] at h; simp [stmtsK?, fragS_k G p st h.1, fragSs_k G p ss h.2]
end

/-! ### `for`-freedom (for `evalK_lift` on direct function bodies) -/

mutual
def noForS : Stmt → Bool
  | .forRange .. => false
  | .assign _ (.index _ _ (.var ..) i _) e => !exprCtl i && noForE i && noForE e
  | .let _ _ _ _ e | .assign _ _ e | .expr _ e | .letTuple _ _ e | .ret _ e => noForE e
  | .while _ c m b => noForE c && (match m with | some e => noForE e | none => true) && noForSs b
  | .forChunks _ _ _ _ b => noForSs b
  | .brk _ => true
def noForSs : List Stmt → Bool
  | [] => true
  | s :: ss => noForS s && noForSs ss
def noForE : Expr → Bool
  | .block _ ss r => noForSs ss && noForE r
  | .ite _ c a b => noForE c && noForE a && noForE b
  | .cases _ s arms d => noForE s && noForArms arms && noForOpt d
  | .binary _ _ _ a b => noForE a && noForE b
  | _ => true
def noForArms : List CaseArm → Bool
  | [] => true
  | .mk _ b :: arms => noForE b && noForArms arms
def noForOpt : Option Expr → Bool
  | none => true
  | some e => noForE e
end

theorem noForArms_mem : ∀ {arms : List CaseArm} {vs : List Nat} {b : Expr}, noForArms arms = true →
    CaseArm.mk vs b ∈ arms → noForE b = true
  | [], _, _, _, h => by simp at h
  | .mk ws b' :: arms, vs, b, hc, hm => by
    simp only [noForArms, Bool.and_eq_true] at hc
    simp only [List.mem_cons] at hm
    rcases hm with hm | hm
    · cases hm; exact hc.1
    · exact noForArms_mem hc.2 hm

def noForBody : Expr → Bool
  | .block _ ss r => noForSs ss && noForE r
  | e => noForE e

/-! ### CPS fragment (`fragKE`/`fragKS`) and hidden-name discipline (`noDollar`) -/

def noDollar (x : String) : Bool := x.toList.head? != some '$'

mutual
/-- An expression of the full CPS fragment: all direct expressions plus early `return`, `break`,
runtime-bound `for` loops, `while` loops (with or without `decreases`), and `&mut` calls. -/
def fragKE (G : String → Bool) : Expr → Bool
  | .lit .. | .boolLit .. | .unit _ | .var .. | .const .. | .unreachable _ | .unwrapFail .. => true
  | .unary _ _ a | .field _ a _ _ _ | .variantField _ a _ _ | .arrayRepeat _ a _ => fragE G a
  | .cast t k a => castOK k && !(a.ty.isSInt || t.isSInt) && fragE G a
  | .binary _ _ op a b =>
    if op == .and || op == .or then fragE G a && fragKE G b
    else opOK op && fragKE G a && fragKE G b
  | .ite _ c a b => fragE G c && fragKE G a && fragKE G b
  | .block _ ss r => fragKSs G ss && fragKE G r
  | .tuple _ es | .record _ _ es | .construct _ _ es | .arrayLit _ es => fragEs G es
  | .cases _ sc arms d => fragE G sc && !(sc matches .call ..) && fragKArms G arms && fragKOpt G d && !arms.isEmpty
  | .call _ _ g args => G g && fragKArgs G args
  | .ofPlace _ pl => fragPl pl
  | .index _ _ a i _ => fragE G a && fragE G i
  | .sliceOp _ _ op pls args _ => fragSliceOp G op pls args
  | _ => false
def fragKArms (G : String → Bool) : List CaseArm → Bool
  | [] => true
  | .mk _ b :: arms => fragKE G b && fragKArms G arms
def fragKOpt (G : String → Bool) : Option Expr → Bool
  | some e => fragKE G e
  | none => true
def fragKS (G : String → Bool) : Stmt → Bool
  | .let _ _ _ _ e | .expr _ e => fragKE G e
  | .letTuple _ _ e => fragE G e
  | .assign _ (.var ..) e => fragKE G e
  | .assign _ (.index _ _ (.var ..) i _) e => fragE G i && fragKE G e
  | .ret _ e => fragKE G e
  | .brk _ => true
  | .forRange _ _ _ lo hi body => fragE G lo && fragE G hi && fragKSs G body
  | .while _ c m body => fragE G c && (match m with | some e => fragE G e | none => true) && fragKSs G body
  | _ => false
def fragKSs (G : String → Bool) : List Stmt → Bool
  | [] => true
  | s :: ss => fragKS G s && fragKSs G ss
def fragKArgs (G : String → Bool) : List CallArg → Bool
  | [] => true
  | a :: as => fragKArg G a && fragKArgs G as
def fragKArg (G : String → Bool) : CallArg → Bool
  | .val e | .refTemp e => fragE G e
  | .ref pl => fragPl pl
  | .refMut (.var ..) => true
  | .refMut (.index _ _ (.var ..) i _) => fragE G i
  | .refMut _ => false
end

mutual
/-- No user identifier in a place starts with `$` (reserved for compiler hidden locals). -/
def noDollarPl : Place → Bool
  | .var _ x _ => noDollar x
  | .const .. => true
  | .index _ _ b i _ => noDollarPl b && noDollarE i
  | .sub _ _ b o n _ => noDollarPl b && noDollarE o && noDollarE n
  | .field _ b _ _ _ | .variantField _ b _ _ => noDollarPl b
  | .records _ _ b _ _ _ => noDollarPl b
def noDollarPls : List Place → Bool
  | [] => true
  | p :: ps => noDollarPl p && noDollarPls ps
def noDollarE : Expr → Bool
  | .var _ x _ => noDollar x
  | .lit .. | .boolLit .. | .unit _ | .const .. | .unreachable _ | .unwrapFail .. => true
  | .unary _ _ a | .cast _ _ a | .field _ a _ _ _ | .variantField _ a _ _ | .arrayRepeat _ a _ => noDollarE a
  | .binary _ _ _ a b | .index _ _ a b _ => noDollarE a && noDollarE b
  | .ite _ c a b => noDollarE c && noDollarE a && noDollarE b
  | .block _ ss r => noDollarSs ss && noDollarE r
  | .tuple _ es | .record _ _ es | .construct _ _ es | .arrayLit _ es | .intrinsic _ _ es | .prim _ _ es => noDollarEs es
  | .cases _ sc arms d => noDollarE sc && noDollarArms arms && noDollarOpt d
  | .call _ _ _ args => noDollarArgs args
  | .ofPlace _ pl => noDollarPl pl
  | .sliceOp _ _ _ pls args _ => noDollarPls pls && noDollarEs args
def noDollarEs : List Expr → Bool
  | [] => true
  | e :: es => noDollarE e && noDollarEs es
def noDollarArms : List CaseArm → Bool
  | [] => true
  | .mk _ b :: arms => noDollarE b && noDollarArms arms
def noDollarOpt : Option Expr → Bool
  | some e => noDollarE e
  | none => true
def noDollarS : Stmt → Bool
  | .let _ x _ _ e => noDollar x && noDollarE e
  | .letTuple _ ns e => ns.all (fun (nm, _) => match nm with | some x => noDollar x | none => true) && noDollarE e
  | .assign _ pl e => noDollarPl pl && noDollarE e
  | .expr _ e | .ret _ e => noDollarE e
  | .brk _ => true
  | .forRange _ x _ lo hi body => noDollar x && noDollarE lo && noDollarE hi && noDollarSs body
  | .while _ c m body => noDollarE c && noDollarOpt m && noDollarSs body
  | .forChunks _ _ _ _ body => noDollarSs body
def noDollarSs : List Stmt → Bool
  | [] => true
  | s :: ss => noDollarS s && noDollarSs ss
def noDollarArgs : List CallArg → Bool
  | [] => true
  | a :: as => noDollarArg a && noDollarArgs as
def noDollarArg : CallArg → Bool
  | .val e | .refTemp e => noDollarE e
  | .ref pl | .refMut pl => noDollarPl pl
end

/-- A law of the full CPS fragment: its claim (with no `$`-prefixed user identifiers). -/
def fragKLaw (G : String → Bool) (l : Clever.Core.Law) : Bool :=
  l.params.all (fun q => noDollar q.name) && fragKE G l.claim && noDollarE l.claim

/-! ### Functions of the fragment -/

/-- The statements of a function body: of the fragment, the last one possibly a `return`. -/
def fragTail (G : String → Bool) : List Stmt → Bool
  | [] => true
  | [.ret _ v] => fragE G v
  | s :: ss => fragS G s && fragTail G ss

/-- A function body of the fragment, translated directly (`fnBody`). -/
def fragBody (G : String → Bool) : Expr → Bool
  | .block _ ss r => fragTail G ss && fragE G r
  | e => fragE G e

/-- Distinct names (true of elaborated Core's parameter lists). -/
def nodupStr : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupStr xs

/-- A Core function of the fragment: may have `&mut` parameters, early `return`, `while` loops,
runtime-bound `for` loops, sequences, and recursive/helper calls; no `decreases` on recursive
functions, no loop invariants, not extern or `suspend`, distinct non-`$` parameter names. -/
def fragFn (G : String → Bool) (p : Program) (f : Func) : Bool :=
  !f.isExtern && !f.isSuspend && f.decreases.isEmpty && f.loopInvs.isEmpty &&
    !totalHelper f.name && nodupStr (f.params.map (·.name)) &&
    f.params.all (fun q => noDollar q.name) &&
    f.requires.all (fun r => fragE G r.clause && noDollarE r.clause) &&
    (match f.body with
     | some b =>
       fragKE G b && noDollarE b &&
       (if f.params.any (·.mode == .refMut) || bodyNeedsK p b then true
        else fragBody G b && noForBody b)
     | none => false)

/-- Every function `G` names is a function of the fragment. -/
def FragG (p : Program) (G : String → Bool) : Prop :=
  ∀ g, G g = true → ∃ f, p.findFunc? g = some f ∧ f.name = g ∧ fragFn G p f = true

/-! ## The statements, one per function of the translation -/

/-- `expr` keeps the invariants, and its term means what the expression means. -/
def PE1 (C : Nat → Val → Res) (Tot : Nat → Bool) (sf : St) (G : String → Bool) (n : Nat) (cx : Ctx)
    (e : Expr) : Prop :=
  FragG cx.prog G → ∀ (s s' : St) (r : TT), expr n cx e s = .ok (r, s') →
  Step s s' ∧ (TP Tot s' → NC Tot s → NC Tot s' ∧ cbelow s'.fns.size r.tm = true) ∧
  GS C Tot sf cx.prog s s' ∧
  ∀ K A m ρ O, NC Tot s → GP C Tot sf cx.prog O s s' K m → EnvRel C K A ρ s.env →
    allOk C A s.eff.toList = true → OutE C Tot K A (CoreSem.eval m cx.prog ρ e) s' r

/-- The same for `stmt`. -/
def PS1 (C : Nat → Val → Res) (Tot : Nat → Bool) (sf : St) (G : String → Bool) (n : Nat) (cx : Ctx)
    (st : Stmt) : Prop :=
  FragG cx.prog G → ∀ (s s' : St) (u : Unit), stmt n cx st s = .ok (u, s') →
  Step s s' ∧ (TP Tot s' → NC Tot s → NC Tot s') ∧
  GS C Tot sf cx.prog s s' ∧
  ∀ K A m ρ O, NC Tot s → GP C Tot sf cx.prog O s s' K m → EnvRel C K A ρ s.env →
    allOk C A s.eff.toList = true → OutS C K A (CoreSem.exec m cx.prog ρ st) s'

/-- A Core result and a kernel answer agree. -/
def Fin (K : List CTy) (r : R DV) (x : Res) : Prop :=
  match r with
  | .ok d => x = .ok (enc K d)
  | .trap => x = .trap
  | .err => True

/-- The meaning of statements then a result, as a function body: the result, or the value of a
`return` among the statements (`ss` with fuel `m1`, `r` with fuel `m2`). -/
def tailK (m1 m2 : Nat) (p : Program) (ρ : VEnv) (ss : List Stmt) (r : Expr) : R DV := do
  let o ← CoreSem.execsK m1 p ρ ss
  match o with
  | .val _ ρ1 => do
    let o2 ← CoreSem.evalK m2 p ρ1 r
    match o2 with
    | .val v _ | .ret v _ => pure v
    | .brk _ => .err
  | .ret v _ => pure v
  | .brk _ => .err

/-- `fnIndex` registers a Core function of `G` (translating its body the first time). -/
def PF1 (C : Nat → Val → Res) (Tot : Nat → Bool) (sf : St) (G : String → Bool) (n : Nat) (cx : Ctx)
    (g : String) : Prop :=
  FragG cx.prog G → G g = true → ∀ (s s' : St) (i : Nat), fnIndex n cx g s = .ok (i, s') →
    KF s s' ∧ s'.env = s.env ∧ s'.eff = s.eff ∧ GS C Tot sf cx.prog s s' ∧
    s'.userFns.lookup g = some i

/-- `tailStmts`: the statements of a function body then its result, translated directly; the
term with its effects means the body's result. -/
def PT1 (C : Nat → Val → Res) (Tot : Nat → Bool) (sf : St) (G : String → Bool) (n : Nat) (cx : Ctx)
    (ss : List Stmt) (r : Expr) : Prop :=
  FragG cx.prog G → (∀ f, cx.self = some f → f.decreases.isEmpty = true) →
  fragTail G ss = true → fragE G r = true → noForSs ss = true → noForE r = true →
  ∀ (s s' : St) (v : TT), tailStmts n cx ss r s = .ok (v, s') →
    Step s s' ∧ GS C Tot sf cx.prog s s' ∧
    ∀ K A M ρ O, NC Tot s → GP C Tot sf cx.prog O s s' K M → EnvRel C K A ρ s.env →
      allOk C A s.eff.toList = true → ∀ m1 m2, m1 ≤ M → m2 ≤ M →
      Fin K (tailK m1 m2 cx.prog ρ ss r) (ev C A (seqs s'.eff.toList v.tm))

/-- Every variable in `dom` is currently bound in `ρ`. -/
def HasScope (dom : List String) (ρ : VEnv) : Prop :=
  ∀ x ∈ dom, (ρ.lookup x).isSome = true

/-- All local names in `s.env` are distinct (so `visible s.env = s.env`). -/
def NodupEnv (s : St) : Prop :=
  nodupStr (s.env.map (·.1)) = true

/-- Every `$`-prefixed hidden local in `s.env` carries a tag strictly below `(fnsSize, envLen)`
(or for `$loop{id}.*`, `id < fnsSize`), so freshly minted `$tmp`/`$idx`/`$loop` names never collide
with existing entries of `s.env`. -/
def dollarKeyOK (fnsSize envLen : Nat) (x : String) : Prop :=
  noDollar x = true ∨
  (∃ (id : Nat) (suf : String), x = s!"$loop{id}.{suf}" ∧ id < fnsSize) ∨
  (∃ (F L : Nat), x = s!"$tmp{F}.{L}" ∧ (F < fnsSize ∨ (F = fnsSize ∧ L < envLen))) ∨
  (∃ (F L j : Nat), x = s!"$idx{F}.{L}.{j}" ∧ (F < fnsSize ∨ (F = fnsSize ∧ L < envLen)))

/-- Every entry of `s.env` satisfies `dollarKeyOK s.fns.size s.env.length`. -/
def FreshDollar (s : St) : Prop :=
  ∀ p ∈ s.env, dollarKeyOK s.fns.size s.env.length p.1

/-- Context invariant for CPS translation (`exprK` / `stmtsK`): `cx.muts` matches `cx.self`'s
`&mut` parameters and `cx.self` has no `decreases` or `loopInvs`. -/
def CtxOK (cx : Ctx) : Prop :=
  (∀ f, cx.self = some f → f.decreases.isEmpty = true ∧ f.loopInvs.isEmpty = true ∧
    cx.muts = (f.params.filter (·.mode == .refMut)).map (·.name)) ∧
  (cx.self = none → cx.muts = [])

/-- Encoding of a function's final answer `(dv, ρ)` given its `&mut` parameter list `mutPs`. -/
def encFinal (p : Program) (K : List CTy) (mutPs : List Param) (dv : DV) (ρ : VEnv) : Option Val :=
  if mutPs.isEmpty then some (enc K dv)
  else (CoreSem.readMutOuts p ρ mutPs).map fun mvs => tupV (enc K dv :: encs K mvs)

/-- A Core CPS outcome (`Out`) matched against a kernel `Res`. -/
def OutK (RVal : DV → VEnv → Res → Prop) (RRet : DV → VEnv → Res → Prop)
    (RBrk : VEnv → Res → Prop) (o : R CoreSem.Out) (x : Res) : Prop :=
  match o with
  | .ok (.val dv ρ') => RVal dv ρ' x
  | .ok (.ret dv ρ') => RRet dv ρ' x
  | .ok (.brk ρ') => RBrk ρ' x
  | .trap => x = .trap
  | .err => True

/-- Structural soundness of a `kv` continuation: it only extends the signature, preserves `Good`,
and propagates any already-trapped pending effect or trapping value unconditionally. -/
def KvStruct (C : Nat → Val → Res) (Tot : Nat → Bool) (sf : St) (cx : Ctx) (kv : TT → M Tm) : Prop :=
  ∀ (v : TT) (s0 s1 : St) (t : Tm), kv v s0 = .ok (t, s1) →
    KF s0 s1 ∧ GS C Tot sf cx.prog s0 s1 ∧
    (∀ A, allOk C A s0.eff.toList = false → ev C A t = .trap) ∧
    (∀ A, TP Tot s1 → NC Tot s0 → cbelow s0.fns.size v.tm = true →
      ev C A v.tm = .trap → mayFail0 Tot v.tm = true → ev C A t = .trap)

/-- Structural soundness of a `next` continuation. -/
def NextStruct (C : Nat → Val → Res) (Tot : Nat → Bool) (sf : St) (cx : Ctx) (next : M Tm) : Prop :=
  ∀ (s0 s1 : St) (t : Tm), next s0 = .ok (t, s1) →
    KF s0 s1 ∧ GS C Tot sf cx.prog s0 s1 ∧ (∀ A, allOk C A s0.eff.toList = false → ev C A t = .trap)

/-- Structural soundness of `k.ret` and `k.brk`. -/
def KStruct (C : Nat → Val → Res) (Tot : Nat → Bool) (sf : St) (cx : Ctx) (k : K) : Prop :=
  (∀ kr, k.ret = some kr → ∀ (fin : Tm) (s0 s1 : St) (t : Tm), kr fin s0 = .ok (t, s1) →
    KF s0 s1 ∧ GS C Tot sf cx.prog s0 s1 ∧ s1.eff = #[] ∧
    (∀ A, allOk C A s0.eff.toList = false → ev C A t = .trap) ∧
    (∀ A, ev C A fin = .trap → ev C A t = .trap)) ∧
  (∀ kb, k.brk = some kb → ∀ (s0 s1 : St) (t : Tm), kb s0 = .ok (t, s1) →
    KF s0 s1 ∧ GS C Tot sf cx.prog s0 s1 ∧ (∀ A, allOk C A s0.eff.toList = false → ev C A t = .trap))

/-- Semantic soundness of a `kv` continuation at datatypes `Ks`, fuel bound `Mf`, and minimum
function-table size `Fmin`. -/
def KvSem (C : Nat → Val → Res) (Tot : Nat → Bool) (sf : St) (cx : Ctx) (Ks : List CTy) (Mf Fmin : Nat)
    (kv : TT → FromCore.M Tm) (RVal : DV → VEnv → Res → Prop) : Prop :=
  ∀ (v : TT) (s0 s1 : St) (t : Tm), kv v s0 = .ok (t, s1) →
    ∀ A ρ O, NC Tot s0 → NodupEnv s0 → FreshDollar s0 → Fmin ≤ s0.fns.size →
      cbelow s0.fns.size v.tm = true →
      GP C Tot sf cx.prog O s0 s1 Ks Mf → EnvRel C Ks A ρ s0.env → HasScope cx.muts ρ →
      allOk C A s0.eff.toList = true →
        ∀ dv, Rel C Ks A dv v → RVal dv ρ (ev C A t)

/-- Semantic soundness of a `next` continuation at datatypes `Ks`, fuel bound `Mf`, and minimum
function-table size `Fmin`. -/
def NextSem (C : Nat → Val → Res) (Tot : Nat → Bool) (sf : St) (cx : Ctx) (Ks : List CTy) (Mf Fmin : Nat)
    (next : FromCore.M Tm) (RNext : VEnv → Res → Prop) : Prop :=
  ∀ (s0 s1 : St) (t : Tm), next s0 = .ok (t, s1) →
    ∀ A ρ O, NC Tot s0 → NodupEnv s0 → FreshDollar s0 → Fmin ≤ s0.fns.size →
      GP C Tot sf cx.prog O s0 s1 Ks Mf →
      EnvRel C Ks A ρ s0.env → HasScope cx.muts ρ →
      allOk C A s0.eff.toList = true → RNext ρ (ev C A t)

/-- Semantic soundness of `k.ret` and `k.brk` at datatypes `Ks`, fuel bound `Mf`, and break scope
`brkNames`. Note `k.ret` never reads `s0.env` (the `&mut` values are already packed into `fin`). -/
def KSem (C : Nat → Val → Res) (Tot : Nat → Bool) (sf : St) (cx : Ctx) (Ks : List CTy) (Mf : Nat)
    (k : FromCore.K) (brkNames : List String) (RRet : DV → VEnv → Res → Prop) (RBrk : VEnv → Res → Prop) : Prop :=
  (∀ kr, k.ret = some kr → ∀ (fin : Tm) (s0 s1 : St) (t : Tm), kr fin s0 = .ok (t, s1) →
    ∀ A O, NC Tot s0 → cbelow s0.fns.size fin = true → GP C Tot sf cx.prog O s0 s1 Ks Mf →
      allOk C A s0.eff.toList = true →
        ∀ dv ρ, match cx.self with
          | some f =>
            let mutPs := f.params.filter (·.mode == .refMut)
            match encFinal cx.prog Ks mutPs dv ρ with
            | some fv => ev C A fin = .ok fv → RRet dv ρ (ev C A t)
            | none => True
          | none => ev C A fin = .ok (enc Ks dv) → RRet dv ρ (ev C A t)) ∧
  (∀ kb, k.brk = some kb → ∀ (s0 s1 : St) (t : Tm), kb s0 = .ok (t, s1) →
    ∀ A ρ O, NC Tot s0 → GP C Tot sf cx.prog O s0 s1 Ks Mf → EnvRel C Ks A ρ s0.env →
      HasScope cx.muts ρ → HasScope brkNames ρ →
      allOk C A s0.eff.toList = true → RBrk ρ (ev C A t)) ∧
  (∀ dv ρ1 ρ2 x, (∀ y ∈ cx.muts, ρ1.lookup y = ρ2.lookup y) → RRet dv ρ1 x → RRet dv ρ2 x) ∧
  (∀ ρ1 ρ2 x, (∀ y ∈ brkNames, ρ1.lookup y = ρ2.lookup y) → RBrk ρ1 x → RBrk ρ2 x) ∧
  (k.ret.isSome = true → ∀ f, cx.self = some f → ∀ dv ρ x,
    encFinal cx.prog Ks (f.params.filter (·.mode == .refMut)) dv ρ = none → RRet dv ρ x)

/-- Soundness of `exprK` on the full CPS fragment (`fragKE`). -/
def PEK1 (C : Nat → Val → Res) (Tot : Nat → Bool) (sf : St) (G : String → Bool) (n : Nat) (cx : Ctx)
    (e : Expr) : Prop :=
  FragG cx.prog G → CtxOK cx → fragKE G e = true → noDollarE e = true →
  ∀ (k : K) (kv : TT → M Tm) (s s' : St) (t : Tm),
    KStruct C Tot sf cx k → KvStruct C Tot sf cx kv →
    exprK n cx k e kv s = .ok (t, s') →
    KF s s' ∧ GS C Tot sf cx.prog s s' ∧
    (∀ A, allOk C A s.eff.toList = false → ev C A t = .trap) ∧
    ∀ K M brkNames RVal RRet RBrk,
      KSem C Tot sf cx K M k brkNames RRet RBrk →
      KvSem C Tot sf cx K M s.fns.size kv RVal →
      ∀ A ρ O, NC Tot s → NodupEnv s → FreshDollar s → GP C Tot sf cx.prog O s s' K M →
        EnvRel C K A ρ s.env → HasScope cx.muts ρ → HasScope brkNames ρ →
        allOk C A s.eff.toList = true → ∀ m ≤ M, OutK RVal RRet RBrk (CoreSem.evalK m cx.prog ρ e) (ev C A t)

/-- Soundness of `stmtsK` on the full CPS fragment (`fragKSs`). -/
def PSK1 (C : Nat → Val → Res) (Tot : Nat → Bool) (sf : St) (G : String → Bool) (n : Nat) (cx : Ctx)
    (ss : List Stmt) : Prop :=
  FragG cx.prog G → CtxOK cx → fragKSs G ss = true → noDollarSs ss = true →
  ∀ (k : K) (next : M Tm) (s s' : St) (t : Tm),
    KStruct C Tot sf cx k → NextStruct C Tot sf cx next →
    stmtsK n cx k ss next s = .ok (t, s') →
    KF s s' ∧ GS C Tot sf cx.prog s s' ∧
    (∀ A, allOk C A s.eff.toList = false → ev C A t = .trap) ∧
    ∀ K M brkNames RNext RRet RBrk,
      KSem C Tot sf cx K M k brkNames RRet RBrk →
      NextSem C Tot sf cx K M s.fns.size next RNext →
      ∀ A ρ O, NC Tot s → NodupEnv s → FreshDollar s → GP C Tot sf cx.prog O s s' K M →
        EnvRel C K A ρ s.env → HasScope cx.muts ρ → HasScope brkNames ρ →
        allOk C A s.eff.toList = true →
          ∀ m ≤ M, OutK (fun _ ρ' x => RNext ρ' x) RRet RBrk (CoreSem.execsK m cx.prog ρ ss) (ev C A t)

structure All (C : Nat → Val → Res) (Tot : Nat → Bool) (sf : St) (G : String → Bool) (n : Nat) : Prop where
  e : ∀ cx e, fragE G e = true → PE1 C Tot sf G n cx e
  s : ∀ cx st, fragS G st = true → PS1 C Tot sf G n cx st
  f : ∀ cx g, PF1 C Tot sf G n cx g
  t : ∀ cx ss r, PT1 C Tot sf G n cx ss r
  ek : ∀ cx e, PEK1 C Tot sf G n cx e
  sk : ∀ cx ss, PSK1 C Tot sf G n cx ss

theorem all_zero : All C Tot sf G 0 :=
  ⟨fun _ _ _ _ _ _ _ h => by simp only [expr] at h; exact absurd h tooDeep_ne,
   fun _ _ _ _ _ _ _ h => by simp only [stmt] at h; exact absurd h tooDeep_ne,
   fun _ _ _ _ _ _ _ h => by simp only [fnIndex] at h; exact absurd h tooDeep_ne,
   fun _ _ _ _ _ _ _ _ _ _ _ _ h => by simp only [tailStmts] at h; exact absurd h tooDeep_ne,
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => by simp only [exprK] at h; exact absurd h tooDeep_ne,
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => by simp only [stmtsK] at h; exact absurd h tooDeep_ne⟩

theorem tyOf_q' {p : Program} {t : CTy} {s s' : St} {T : RTy} (h : tyOf p t s = .ok (T, s')) :
    TyQ s s' := tyOf_q _ _ _ _ _ _ h

theorem tyOf_tyok' {p : Program} {K : List CTy} {t : CTy} {v : DV} {s s' : St} {T : RTy}
    (hK : KPre s' K) (hv : CoreSem.hasTy p t v = true) (h : tyOf p t s = .ok (T, s')) : TyOK K T v :=
  tyOf_tyok _ _ _ _ _ _ _ _ hK hv h

theorem TyQ.nc {s s' : St} (h : TyQ s s') (hn : NC Tot s) : NC Tot s' :=
  hn.grow h.1 h.2.1 (Nat.le_of_eq (by rw [h.2.2.1.1])) h.2.2.1.2.2.1

theorem TyQ.gs {p : Program} {s s' : St} (h : TyQ s s') : GS C Tot sf p s s' := GS.of_users h.2.2.1.2.1

theorem TyQ.size {s s' : St} (h : TyQ s s') : s'.fns.size = s.fns.size := by rw [h.2.2.1.1]

/-- A leaf: nothing changes but the datatypes, and the term calls nothing. -/
theorem leaf_nc {s s' : St} {t : Tm} (h : TyQ s s') (ht : ∀ n, cbelow n t = true) :
    TP Tot s' → NC Tot s → NC Tot s' ∧ cbelow s'.fns.size t = true :=
  fun _ hn => ⟨h.nc hn, ht _⟩

theorem OutE_err {K : List CTy} {A : Env} {s : St} {r : TT} : OutE C Tot K A .err s r := trivial

/-- A step that keeps the locals and the effects, with a value. -/
theorem out_value {K : List CTy} {A : Env} {ρ : VEnv} {s s' : St} {v : DV} {r : TT}
    (he : s'.env = s.env) (hf : s'.eff = s.eff) (hρ : EnvRel C K A ρ s.env)
    (hok : allOk C A s.eff.toList = true) (hv : Rel C K A v r) : OutE C Tot K A (.ok (v, ρ)) s' r :=
  ⟨by rw [hf]; exact hok, hv, by rw [he]; exact hρ⟩

/-! ## Leaves -/

theorem pe_lit {n : Nat} {cx : Ctx} {t : CTy} {k : Nat} : PE1 C Tot sf G (n + 1) cx (.lit t k) := by
  intro hP s s' r h
  simp only [expr, Bool.false_eq_true, ite_false] at h
  obtain ⟨T, s1, h1, h2⟩ := bind_ok h
  have hq := tyOf_q' h1
  cases T with
  | bv w =>
    obtain ⟨rfl, rfl⟩ := pure_ok h2
    refine ⟨hq.step, leaf_nc hq (fun _ => rfl), hq.gs, fun K A m ρ O hN hG hρ hok => ?_⟩
    cases m with
    | zero => exact trivial
    | succ m =>
      have hv : ∀ w', t = .uint w' ∨ t = .sint w' → k < 2 ^ w'.bits →
          OutE C Tot K A (.ok (.word w' k, ρ)) s' (bvLit w k) := by
        intro w' ht hk
        have hty := tyOf_tyok' (K := K) hG.q.kpre (v := .word w' k) (by
          rcases ht with rfl | rfl <;> simp [CoreSem.hasTy, eraseTyT, hk]) h1
        simp only [TyOK, Ty.bv.injEq] at hty
        obtain ⟨rfl, -⟩ := hty
        exact out_value hq.1 hq.2.1 hρ hok
          (rel_word.2 ⟨rfl, _, rfl, by simp [Nat.mod_eq_of_lt hk]⟩)
      simp only [CoreSem.eval]
      cases t with
      | uint w' =>
        by_cases hk : k < 2 ^ w'.bits
        · simp only [hk, ite_true]; exact hv w' (.inl rfl) hk
        · simp only [hk, ite_false]; exact trivial
      | sint w' =>
        by_cases hk : k < 2 ^ w'.bits
        · simp only [hk, ite_true]; exact hv w' (.inr rfl) hk
        · simp only [hk, ite_false]; exact trivial
      | _ => exact trivial
  | _ => exact absurd h2 refuse_ne

theorem pe_boolLit {n : Nat} {cx : Ctx} {t : CTy} {b : Bool} : PE1 C Tot sf G (n + 1) cx (.boolLit t b) := by
  intro hP s s' r h
  simp only [expr, Bool.false_eq_true, ite_false] at h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  refine ⟨Step.refl _, leaf_nc (TyQ.refl _) (fun _ => rfl), GS.refl _, fun K A m ρ O hN hG hρ hok => ?_⟩
  cases m with
  | zero => exact trivial
  | succ m => exact out_value rfl rfl hρ hok (rel_bool.2 ⟨rfl, rfl⟩)

theorem pe_unit {n : Nat} {cx : Ctx} {t : CTy} : PE1 C Tot sf G (n + 1) cx (.unit t) := by
  intro hP s s' r h
  simp only [expr, Bool.false_eq_true, ite_false] at h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  refine ⟨Step.refl _, leaf_nc (TyQ.refl _) (fun _ => rfl), GS.refl _, fun K A m ρ O hN hG hρ hok => ?_⟩
  cases m with
  | zero => exact trivial
  | succ m => exact out_value rfl rfl hρ hok ⟨rfl, trivial⟩

theorem pe_var {n : Nat} {cx : Ctx} {t : CTy} {x : String} {mode : BorrowMode} :
    PE1 C Tot sf G (n + 1) cx (.var t x mode) := by
  intro hP s s' r h
  simp only [expr, Bool.false_eq_true, ite_false] at h
  obtain ⟨rfl, hl⟩ := lookupVar_ok h
  refine ⟨Step.refl _, fun _ hn => ⟨hn, hn.1 _ (mem_of_lookup hl)⟩, GS.refl _, fun K A m ρ O hN hG hρ hok => ?_⟩
  cases m with
  | zero => exact trivial
  | succ m =>
    simp only [CoreSem.eval]
    have := hρ x
    rw [hl] at this
    cases hv : ρ.lookup x with
    | none => rw [hv] at this; exact this.elim
    | some v => rw [hv] at this; exact out_value rfl rfl hρ hok this

theorem pe_unreachable {n : Nat} {cx : Ctx} {t : CTy} : PE1 C Tot sf G (n + 1) cx (.unreachable t) := by
  intro hP s s' r h
  simp only [expr, Bool.false_eq_true, ite_false] at h
  obtain ⟨T, s1, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok h2
  have hq := tyOf_q' h1
  refine ⟨hq.step, leaf_nc hq (fun _ => rfl), hq.gs, fun K A m ρ O hN hG hρ hok => ?_⟩
  cases m with
  | zero => exact trivial
  | succ m => exact .inr ⟨rfl, rfl⟩

theorem pe_unwrapFail {n : Nat} {cx : Ctx} {t : CTy} {pos : Pos} :
    PE1 C Tot sf G (n + 1) cx (.unwrapFail t pos) := by
  intro hP s s' r h
  simp only [expr, Bool.false_eq_true, ite_false] at h
  obtain ⟨T, s1, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok h2
  have hq := tyOf_q' h1
  refine ⟨hq.step, leaf_nc hq (fun _ => rfl), hq.gs, fun K A m ρ O hN hG hρ hok => ?_⟩
  cases m with
  | zero => exact trivial
  | succ m => exact .inr ⟨rfl, rfl⟩

theorem mapM_ok_mem {α β} {f : α → M β} {Q : St → St → Prop} {R : α → β → Prop}
    (hrefl : ∀ s, Q s s) (htrans : ∀ {s1 s2 s3}, Q s1 s2 → Q s2 s3 → Q s1 s3) :
    ∀ {l : List α}, (∀ a ∈ l, ∀ s b s', f a s = .ok (b, s') → Q s s' ∧ R a b) →
    ∀ {s s' : St} {r : List β}, l.mapM f s = .ok (r, s') → Q s s' ∧ Forall2 R l r := by
  intro l
  induction l with
  | nil =>
    intro _ s s' r h
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨hrefl _, trivial⟩
  | cons a l ih =>
    intro hf s s' r h
    rw [List.mapM_cons] at h
    obtain ⟨b, s1, h1, h2⟩ := bind_ok h
    obtain ⟨bs, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    obtain ⟨q1, r1⟩ := hf a (List.mem_cons_self) s b s1 h1
    obtain ⟨q2, r2⟩ := ih (fun a ha => hf a (List.mem_cons_of_mem _ ha)) h3
    exact ⟨htrans q1 q2, r1, r2⟩

/-- `constVal` changes only the datatypes (through `tyOf`). -/
theorem constVal_q : ∀ (n : Nat) (p : Program) (t : CTy) (v : Value) (s s' : St) (x : Val),
    sizeOf v < n → constVal p t v s = .ok (x, s') → TyQ s s' := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ n ih =>
    intro p t v s s' x hn h
    rw [constVal.eq_def] at h
    cases v with
    | bool b => obtain ⟨-, rfl⟩ := pure_ok h; exact TyQ.refl _
    | uint w k => obtain ⟨-, rfl⟩ := pure_ok h; exact TyQ.refl _
    | sint w k => obtain ⟨-, rfl⟩ := pure_ok h; exact TyQ.refl _
    | array ety xs =>
      cases t with
      | array e len =>
        simp only at h
        obtain ⟨T, s1, h1, h2⟩ := bind_ok h
        have q1 := tyOf_q' h1
        cases T with
        | data d =>
          simp only at h2
          obtain ⟨vs, s2, h3, h4⟩ := bind_ok h2
          obtain ⟨-, rfl⟩ := pure_ok h4
          have q2 := (mapM_ok_mem TyQ.refl TyQ.trans (R := fun _ _ => True)
            (fun a ha s b s' h => ⟨ih p e a s s' b (by
              have := List.sizeOf_lt_of_mem ha
              simp only [Value.array.sizeOf_spec] at hn; omega) h, trivial⟩) h3).1
          exact q1.trans q2
        | _ => exact absurd h2 throw_ne
      | _ => exact absurd h refuse_ne
    | _ => exact absurd h refuse_ne

theorem constVal_ne_trap (p : Program) (x : String) : CoreSem.constVal p x ≠ .trap := by
  simp only [CoreSem.constVal]
  split
  · split
    · simp
    · split <;> simp
    · simp
  · simp

theorem pe_const {n : Nat} {cx : Ctx} {t : CTy} {x : String} : PE1 C Tot sf G (n + 1) cx (.const t x) := by
  intro hP s s' r h
  simp only [expr, Bool.false_eq_true, ite_false] at h
  cases hc : cx.prog.findConst? x with
  | none => simp only [hc] at h; exact absurd h throw_ne
  | some c =>
    simp only [hc] at h
    -- what `CoreSem` says of the constant
    have hk : ∀ K A ρ, EnvRel C K A ρ s.env → allOk C A s.eff.toList = true →
        (∀ v, CoreSem.constVal cx.prog x = .ok v → s' = s ∧ Rel C K A v r) →
        ∀ m, OutE C Tot K A (CoreSem.eval m cx.prog ρ (.const t x)) s' r := by
      intro K A ρ hρ hok hval m
      cases m with
      | zero => exact trivial
      | succ m =>
        simp only [CoreSem.eval]
        cases hv : CoreSem.constVal cx.prog x with
        | ok v =>
          obtain ⟨rfl, hr⟩ := hval v hv
          exact out_value rfl rfl hρ hok hr
        | trap => exact absurd hv (constVal_ne_trap _ _)
        | err => exact trivial
    simp only [constValueT] at h
    cases hv : c.value with
    | bool b =>
      simp only [hv, constValue] at h
      obtain ⟨rfl, rfl⟩ := pure_ok h
      refine ⟨Step.refl _, leaf_nc (TyQ.refl _) (fun _ => rfl), GS.refl _, fun K A m ρ O hN hG hρ hok => hk K A ρ hρ hok
        (fun v hv' => ⟨rfl, ?_⟩) m⟩
      simp only [CoreSem.constVal, hc, hv] at hv'; cases hv'
      exact rel_bool.2 ⟨rfl, rfl⟩
    | uint w k =>
      simp only [hv, constValue] at h
      obtain ⟨rfl, rfl⟩ := pure_ok h
      refine ⟨Step.refl _, leaf_nc (TyQ.refl _) (fun _ => rfl), GS.refl _, fun K A m ρ O hN hG hρ hok => hk K A ρ hρ hok
        (fun v hv' => ⟨rfl, ?_⟩) m⟩
      simp only [CoreSem.constVal, hc, hv] at hv'
      split at hv'
      · rename_i hlt; cases hv'
        exact rel_word.2 ⟨rfl, _, rfl, by simp [Nat.mod_eq_of_lt hlt]⟩
      · cases hv'
    | _ =>
      -- not a value `CoreSem` describes (`err`); `constVal` changes only the datatypes
      simp only [hv] at h
      obtain ⟨v, s1, h1, h2⟩ := bind_ok h
      obtain ⟨T, s2, h3, h4⟩ := bind_ok h2
      obtain ⟨rfl, rfl⟩ := pure_ok h4
      have q := (constVal_q _ _ _ _ _ _ _ (Nat.lt_succ_self _) h1).trans (tyOf_q' h3)
      refine ⟨q.step, leaf_nc q (fun _ => rfl), q.gs, fun K A m ρ O hN hG hρ hok => hk K A ρ hρ hok
        (fun v' hv' => ?_) m⟩
      simp [CoreSem.constVal, hc, hv] at hv'

/-! ## Operators, conversions -/

theorem mayFail0_op1 (o : Op1) (a : Tm) (h : mayFail0 Tot a = true) : mayFail0 Tot (.op1 o a) = true := by
  simp [mayFail0, mayFailT] at h ⊢; simp [h]

theorem pe_unary {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} {t : CTy} {op : UnOp} {a : Expr}
    (hf : fragE G a = true) : PE1 C Tot sf G (n + 1) cx (.unary t op a) := by
  intro hP s s' r h
  simp only [expr, Bool.false_eq_true, ite_false] at h
  obtain ⟨v, s1, h1, h2⟩ := bind_ok h
  obtain ⟨st1, nc1, gs1, out1⟩ := ih.e cx a hf hP s s1 v h1
  -- the term: a function of the operand's
  obtain ⟨hr, rfl, hk⟩ : (r.tm = .op1 .not v.tm ∧ r.ty = v.ty ∧ op = .bnot ∨
      r.tm = .op1 .bnot v.tm ∧ r.ty = .bool ∧ v.ty = .bool ∧ op = .not) ∧ s' = s1 ∧ True := by
    obtain ⟨vt, vty⟩ := v
    cases op <;> cases vty <;> simp only at h2 <;>
      first | exact absurd h2 refuse_ne | (obtain ⟨rfl, rfl⟩ := pure_ok h2; simp [boolT, Tm.bnot])
  have htm : ∃ o, r.tm = .op1 o v.tm := by rcases hr with ⟨e, -⟩ | ⟨e, -⟩ <;> exact ⟨_, e⟩
  obtain ⟨o, ho⟩ := htm
  refine ⟨st1, fun hT hn => ⟨(nc1 hT hn).1, by rw [ho]; exact (nc1 hT hn).2⟩, gs1,
    fun K A m ρ O hN hG hρ hok => ?_⟩
  cases m with
  | zero => exact trivial
  | succ m =>
    have o1 := out1 K A m ρ O hN hG.dn hρ hok
    simp only [CoreSem.eval]
    cases he : CoreSem.eval m cx.prog ρ a with
    | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
    | trap =>
      simp only [he] at o1
      simp only [Clever.Kernel.CoreSem.trap_bind]
      rcases o1 with o1 | ⟨o1, o2⟩
      · exact .inl o1
      · exact .inr ⟨by rw [ho]; exact ev_op1_trap o1, by rw [ho]; exact mayFail0_op1 _ _ o2⟩
    | ok res =>
      obtain ⟨va, ρ1⟩ := res
      simp only [he] at o1
      obtain ⟨hok1, hrel, henv⟩ := o1
      simp only [Clever.Kernel.CoreSem.ok_bind]
      rcases hr with ⟨e, hty, rfl⟩ | ⟨e, hty, hvt, rfl⟩
      · cases va with
        | word w x =>
          obtain ⟨hw, X, hX, rfl⟩ := rel_word.1 hrel
          refine ⟨hok1, rel_word.2 ⟨by rw [hty, hw], ~~~X, ?_, ?_⟩, henv⟩
          · rw [e]; simp only [ev, denWith] at hX ⊢; simp [hX, Res.bind, Op1.eval, Res.ofOption]
          · simp [BitVec.toNat_not]
        | _ => exact trivial
      · cases va with
        | bool b =>
          obtain ⟨-, hb⟩ := rel_bool.1 hrel
          refine ⟨hok1, rel_bool.2 ⟨hty, ?_⟩, henv⟩
          rw [e]; exact ev_bnot hb
        | _ => exact trivial

theorem eval_binary {m : Nat} {p : Program} {ρ : VEnv} {t : CTy} {pos : Pos} {op : BinOp}
    {a b : Expr} (hop : op ≠ .and ∧ op ≠ .or) :
    CoreSem.eval (m + 1) p ρ (.binary t pos op a b) = (do
      let (x, ρ1) ← CoreSem.eval m p ρ a
      let (y, ρ2) ← CoreSem.eval m p ρ1 b
      let r ← CoreSem.evalBin p a.ty op x y
      pure (r, ρ2)) := by
  cases op <;> first | rfl | (exfalso; simp_all)

theorem outE_of_outV {K : List CTy} {A : Env} {r : R DV} {ρ : VEnv} {s : St} {k : TT}
    (hok : allOk C A s.eff.toList = true) (henv : EnvRel C K A ρ s.env) (h : OutV C Tot K A r k) :
    OutE C Tot K A (do let v ← r; pure (v, ρ)) s k := by
  cases r with
  | ok v => exact ⟨hok, h, henv⟩
  | trap => exact .inr h
  | err => trivial

theorem pe_binary {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} {t : CTy} {pos : Pos} {op : BinOp}
    {l r0 : Expr} (hop : opOK op = true) (hao : op ≠ .and ∧ op ≠ .or) (hl : fragE G l = true)
    (hr : fragE G r0 = true) : PE1 C Tot sf G (n + 1) cx (.binary t pos op l r0) := by
  intro hP s s' r h
  simp only [expr, Bool.false_eq_true, ite_false] at h
  obtain ⟨a, s1, h1, h2⟩ := bind_ok h
  have hc : (op == .and || op == .or) = false := by
    cases op <;> first | rfl | (exfalso; simp_all)
  simp only [hc, Bool.false_eq_true, ite_false] at h2
  obtain ⟨b, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨st1, nc1, gs1, out1⟩ := ih.e cx l hl hP s s1 a h1
  obtain ⟨st2, nc2, gs2, out2⟩ := ih.e cx r0 hr hP s1 s2 b h3
  obtain ⟨rfl, hnc, hstrict, hval⟩ := binop_ok (C := C) (Tot := Tot) (K := []) cx.prog l.ty h4 hop hao
  refine ⟨st1.trans st2, fun hT hn =>
    ⟨(nc2 hT (nc1 (TP.of_step st2 hT) hn).1).1,
     hnc _ (cb_mono st2.fns.size _ (nc1 (TP.of_step st2 hT) hn).2) (nc2 hT (nc1 (TP.of_step st2 hT) hn).1).2⟩,
    GS.trans st1 st2 gs1 gs2, fun K A m ρ O hN hG hρ hok => ?_⟩
  obtain ⟨-, -, hstrict, hval⟩ := binop_ok (C := C) (Tot := Tot) K cx.prog l.ty h4 hop hao
  cases m with
  | zero => exact trivial
  | succ m =>
    rw [eval_binary hao]
    have o1 := out1 K A m ρ O hN (hG.dn.l st2) hρ hok
    cases he1 : CoreSem.eval m cx.prog ρ l with
    | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
    | trap =>
      simp only [he1] at o1
      simp only [Clever.Kernel.CoreSem.trap_bind]
      rcases o1 with o1 | o1
      · exact .inl (allOk_false_step st2 o1)
      · exact .inr (hstrict A (.inl o1))
    | ok res1 =>
      obtain ⟨x, ρ1⟩ := res1
      simp only [he1] at o1
      obtain ⟨hok1, hrel1, henv1⟩ := o1
      simp only [Clever.Kernel.CoreSem.ok_bind]
      have o2 := out2 K A m ρ1 O (nc1 (TP.of_step st2 hG.q.tp) hN).1 (hG.dn.r st1) henv1 hok1
      cases he2 : CoreSem.eval m cx.prog ρ1 r0 with
      | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
      | trap =>
        simp only [he2] at o2
        simp only [Clever.Kernel.CoreSem.trap_bind]
        rcases o2 with o2 | o2
        · exact .inl o2
        · exact .inr (hstrict A (.inr o2))
      | ok res2 =>
        obtain ⟨y, ρ2⟩ := res2
        simp only [he2] at o2
        obtain ⟨hok2, hrel2, henv2⟩ := o2
        simp only [Clever.Kernel.CoreSem.ok_bind]
        exact outE_of_outV hok2 henv2 (hval A x y hrel1 hrel2)

/-! ## Joining two paths -/

theorem mayFail0_seqs (l : List Tm) (t : Tm) :
    mayFail0 Tot (seqs l t) = (l.any (mayFail0 Tot) || mayFail0 Tot t) := by
  induction l with
  | nil => simp [seqs]
  | cons e l ih =>
    simp only [seqs, List.foldr_cons] at ih ⊢
    simp only [Tm.seq, mayFail0, mayFailT] at ih ⊢
    simp only [ih, List.any_cons, Bool.false_or, Bool.or_assoc]

/-- Effects that trap, each of which may fail: their sequence may fail. -/
theorem mayFail0_of_trap {A : Env} {l : List Tm} (hl : ∀ t ∈ l, mayFail0 Tot t = true)
    (h : allOk C A l = false) (t : Tm) : mayFail0 Tot (seqs l t) = true := by
  rw [mayFail0_seqs]
  simp only [allOk, List.all_eq_false] at h
  obtain ⟨e, he, -⟩ := h
  simp only [Bool.or_eq_true, List.any_eq_true]
  exact .inl ⟨e, he, hl e he⟩

theorem lookup_getD_mem {l saved : List (String × TT)} {x : String} {v0 : TT}
    (hv : saved.lookup x = some v0) :
    (x, (l.lookup x).getD v0) ∈ l ∨ (x, (l.lookup x).getD v0) ∈ saved := by
  cases h : l.lookup x with
  | none => exact .inr (by simpa using mem_of_lookup hv)
  | some v => exact .inl (by simpa using mem_of_lookup h)

/-- The merged locals call only functions below `N`. -/
theorem mergeEnv_nc {N : Nat} {c : Tm} {ea eb : List (String × TT)} (hc : cbelow N c = true)
    (ha : ∀ p ∈ ea, cbelow N p.2.tm = true) (hb : ∀ p ∈ eb, cbelow N p.2.tm = true) :
    ∀ {saved res : List (String × TT)} {s s' : St}, (∀ p ∈ saved, cbelow N p.2.tm = true) →
    mergeEnv c ea eb saved s = .ok (res, s') → ∀ p ∈ res, cbelow N p.2.tm = true := by
  intro saved
  induction saved with
  | nil =>
    intro res s s' _ h
    simp only [mergeEnv] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    simp
  | cons e rest ih =>
    intro res s s' hs h
    obtain ⟨n, v0⟩ := e
    simp only [mergeEnv] at h
    obtain ⟨m, s1, h1, h2⟩ := bind_ok h
    obtain ⟨r, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    obtain ⟨rfl, -, -, -, hnc, -⟩ := mkIte_ok h1
    have hv0 : cbelow N v0.tm = true := hs _ List.mem_cons_self
    have hx : ∀ (l : List (String × TT)), (∀ p ∈ l, cbelow N p.2.tm = true) →
        cbelow N ((l.lookup n).getD v0).tm = true := by
      intro l hl
      cases h : l.lookup n with
      | none => exact hv0
      | some v => exact hl _ (mem_of_lookup h)
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hnc N hc (hx ea ha) (hx eb hb)
    · exact ih (fun p hp => hs p (List.mem_cons_of_mem _ hp)) h3 p hp

/-- The locals after a branch on `c`: the merged terms mean the values of the branch taken. -/
theorem EnvRel.merge {K : List CTy} {A : Env} {c : Tm} {cb : Bool} {ρs ρ' : VEnv}
    {saved ea eb res : List (String × TT)} {s s' : St}
    (hs : EnvRel C K A ρs saved) (hbr : EnvRel C K A ρ' (if cb then ea else eb))
    (hm : mergeEnv c ea eb saved s = .ok (res, s')) (hc : ev C A c = .ok (.bool cb)) :
    EnvRel C K A (CoreSem.restore ρs ρ') res := by
  obtain ⟨-, hres⟩ := mergeEnv_ok hm
  intro x
  obtain ⟨hsome, hval⟩ := hres x
  have h1 := hs x
  rw [restoreV_lookup]
  cases hsx : saved.lookup x with
  | none =>
    rw [hsx] at h1
    cases hrx : res.lookup x with
    | none => cases hρ : ρs.lookup x <;> simp_all
    | some _ => rw [hrx, hsx] at hsome; cases hsome
  | some v0 =>
    rw [hsx] at h1
    cases hrx : res.lookup x with
    | none => rw [hrx, hsx] at hsome; cases hsome
    | some k =>
      cases hρx : ρs.lookup x with
      | none => rw [hρx] at h1; exact h1.elim
      | some v1 =>
        rw [hρx] at h1
        obtain ⟨hev, hta, htb⟩ := (hval k v0 hrx hsx).1 C A cb hc
        simp only [Option.map_some]
        have branch : ∀ (ρ' : VEnv) (e' : List (String × TT)), EnvRel C K A ρ' e' →
            ev C A k.tm = ev C A ((e'.lookup x).getD v0).tm → k.ty = ((e'.lookup x).getD v0).ty →
            Rel C K A ((ρ'.lookup x).getD v1) k := by
          intro ρ' e' he' hev' hty'
          have h2 := he' x
          cases hρ' : ρ'.lookup x with
          | none =>
            cases he'x : e'.lookup x with
            | none =>
              simp only [he'x, Option.getD_none] at hev' hty'
              exact ⟨by rw [hev']; exact h1.1, by rw [hty']; exact h1.2⟩
            | some _ => rw [hρ', he'x] at h2; exact h2.elim
          | some va =>
            cases he'x : e'.lookup x with
            | none => rw [hρ', he'x] at h2; exact h2.elim
            | some ta =>
              rw [hρ', he'x] at h2
              simp only [he'x, Option.getD_some] at hev' hty'
              exact ⟨by rw [hev']; exact h2.1, by rw [hty']; exact h2.2⟩
        cases cb with
        | true => exact branch ρ' ea (by simpa using hbr) (by simpa using hev) hta
        | false => exact branch ρ' eb (by simpa using hbr) (by simpa using hev) htb

theorem EnvRel.of_lookup {K : List CTy} {A : Env} {ρ ρ' : VEnv} {env : List (String × TT)}
    (h : EnvRel C K A ρ env) (he : ∀ x, ρ'.lookup x = ρ.lookup x) : EnvRel C K A ρ' env := by
  intro x; rw [he x]; exact h x

theorem restore_self (ρ : VEnv) (x : String) : (CoreSem.restore ρ ρ).lookup x = ρ.lookup x := by
  rw [restoreV_lookup]; cases h : ρ.lookup x <;> simp

/-! ## `&&` and `||` -/

/-- How `&&`/`||` are translated: the right operand from no effects, its effects guarded by the
left one, the locals it assigns merged under the left one. -/
theorem andor_ok {n : Nat} {cx : Ctx} {t : CTy} {pos : Pos} {op : BinOp} {l r0 : Expr}
    {s s' : St} {k : TT} (h : expr (n + 1) cx (.binary t pos op l r0) s = .ok (k, s'))
    (hop : op = .and ∨ op = .or) :
    ∃ a s1 b s2 env, expr n cx l s = .ok (a, s1) ∧ a.ty = .bool ∧
      expr n cx r0 { s1 with eff := #[] } = .ok (b, s2) ∧ b.ty = .bool ∧
      mergeEnv a.tm (if op = .and then s2.env else s1.env) (if op = .and then s1.env else s2.env)
        s1.env s2 = .ok (env, s2) ∧
      s' = { s2 with env := env, eff := s1.eff } ∧
      k = boolT (if op = .and then Tm.band a.tm (seqs s2.eff.toList b.tm)
        else Tm.bor a.tm (seqs s2.eff.toList b.tm)) := by
  simp only [expr, Bool.false_eq_true, ite_false] at h
  obtain ⟨a, s1, h1, h2⟩ := bind_ok h
  have hc : (op == .and || op == .or) = true := by rcases hop with rfl | rfl <;> rfl
  simp only [hc, ite_true] at h2
  obtain ⟨x, s3, h3, h4⟩ := bind_ok h2
  obtain ⟨rfl, hat, rfl⟩ := asBool_ok h3
  obtain ⟨sv, s4, h5, h6⟩ := bind_ok h4
  obtain ⟨rfl, rfl⟩ := get_ok h5
  obtain ⟨_, s5, h7, h8⟩ := bind_ok h6
  have := set_ok h7; subst this
  obtain ⟨b, s6, h9, h10⟩ := bind_ok h8
  obtain ⟨y, s7, h11, h12⟩ := bind_ok h10
  obtain ⟨rfl, hbt, rfl⟩ := asBool_ok h11
  obtain ⟨st, s8, h13, h14⟩ := bind_ok h12
  obtain ⟨rfl, rfl⟩ := get_ok h13
  rcases hop with rfl | rfl
  · simp only [show (BinOp.and == BinOp.and) = true from rfl, ite_true] at h14
    obtain ⟨env, s9, h15, h16⟩ := bind_ok h14
    obtain ⟨_, s10, h17, h18⟩ := bind_ok h16
    have := set_ok h17; subst this
    obtain ⟨rfl, rfl⟩ := pure_ok h18
    obtain ⟨rfl, -⟩ := mergeEnv_ok h15
    exact ⟨_, _, _, _, env, h1, hat, h9, hbt, by simpa using h15, rfl, by simp⟩
  · simp only [show (BinOp.or == BinOp.and) = false from rfl, Bool.false_eq_true, ite_false] at h14
    obtain ⟨env, s9, h15, h16⟩ := bind_ok h14
    obtain ⟨_, s10, h17, h18⟩ := bind_ok h16
    have := set_ok h17; subst this
    obtain ⟨rfl, rfl⟩ := pure_ok h18
    obtain ⟨rfl, -⟩ := mergeEnv_ok h15
    exact ⟨_, _, _, _, env, h1, hat, h9, hbt, by simpa using h15, rfl, by simp⟩

theorem nc_clear {s : St} (h : NC Tot s) : NC Tot { s with eff := #[] } := ⟨h.1, by simp, by simp, h.2.2.2⟩

theorem keys_clear (s : St) : keys { s with eff := #[] } = keys s := rfl

theorem pe_andor {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} {t : CTy} {pos : Pos} {op : BinOp} {l r0 : Expr}
    (hop : op = .and ∨ op = .or) (hl : fragE G l = true) (hr : fragE G r0 = true) :
    PE1 C Tot sf G (n + 1) cx (.binary t pos op l r0) := by
  intro hP s s' k h
  obtain ⟨a, s1, b, s2, env, h1, hat, h3, hbt, hm, rfl, rfl⟩ := andor_ok h hop
  obtain ⟨st1, nc1, gs1, out1⟩ := ih.e cx l hl hP s s1 a h1
  obtain ⟨st2, nc2, gs2, out2⟩ := ih.e cx r0 hr hP _ s2 b h3
  have kf1 : KF s1 { s1 with eff := #[] } := KF.of_eq rfl rfl rfl
  have kf2 : KF s2 { s2 with env := env, eff := s1.eff } := KF.of_eq rfl rfl rfl
  have hstep : Step s { s2 with env := env, eff := s1.eff } := by
    obtain ⟨d1, ⟨e1, he1⟩, f1⟩ := st1
    obtain ⟨d2, -, f2⟩ := st2
    exact ⟨d1.trans (kf1.dext.trans (d2.trans kf2.dext)), ⟨e1, he1⟩,
      f1.trans (kf1.fns.trans (f2.trans kf2.fns))⟩
  have hnc : TP Tot { s2 with env := env, eff := s1.eff } → NC Tot s →
      NC Tot { s2 with env := env, eff := s1.eff } ∧
      cbelow s2.fns.size (boolT (if op = .and then Tm.band a.tm (seqs s2.eff.toList b.tm)
        else Tm.bor a.tm (seqs s2.eff.toList b.tm))).tm = true := by
    intro hT hn
    have hT2 : TP Tot s2 := hT
    have hT1 : TP Tot s1 := (TP.of_step st2 hT2 : TP Tot { s1 with eff := #[] })
    obtain ⟨n1, ha⟩ := nc1 hT1 hn
    obtain ⟨n2, hb⟩ := nc2 hT2 (nc_clear n1)
    have hz := st2.fns.size
    have ha' : cbelow s2.fns.size a.tm = true := cb_mono hz _ ha
    have hseq : cbelow s2.fns.size (seqs s2.eff.toList b.tm) = true := by
      rw [cb_seqs]; simp only [hb, Bool.and_true, List.all_eq_true]
      exact fun x hx => n2.2.1 x hx
    have h1env : ∀ p ∈ s1.env, cbelow s2.fns.size p.2.tm = true := fun p hp => cb_mono hz _ (n1.1 p hp)
    refine ⟨⟨?_, fun t ht => cb_mono hz _ (n1.2.1 t ht), n1.2.2.1, n2.2.2.2⟩, ?_⟩
    · rcases hop with rfl | rfl
      · exact mergeEnv_nc ha' n2.1 h1env h1env (by simpa using hm)
      · exact mergeEnv_nc ha' h1env n2.1 h1env (by simpa using hm)
    · rcases hop with rfl | rfl <;> simp [boolT, Tm.band, Tm.bor, cbelow, ha', hseq, Tm.ff, Tm.tt]
  refine ⟨hstep, hnc, GS.transK st1.kf (kf1.trans (st2.kf.trans kf2)) gs1
    (GS.transK kf1 (st2.kf.trans kf2) (GS.of_eq rfl) (GS.transK st2.kf kf2 gs2 (GS.of_eq rfl))),
    fun K A m ρ O hN hG hρ hok => ?_⟩
  have hT2 : TP Tot s2 := hG.q.tp
  have hT1 : TP Tot s1 := (TP.of_step st2 hT2 : TP Tot { s1 with eff := #[] })
  obtain ⟨n1, -⟩ := nc1 hT1 hN
  obtain ⟨n2, -⟩ := nc2 hT2 (nc_clear n1)
  cases m with
  | zero => exact trivial
  | succ m =>
    have o1 := out1 K A m ρ O hN (hG.dn.sub (KF.refl s) (kf1.trans (st2.kf.trans kf2))) hρ hok
    have e1 : (BinOp.and == BinOp.and) = true := rfl
    have e2 : (BinOp.or == BinOp.and) = false := rfl
    -- the term, under the left operand's value `cb`
    have hsel : ∀ cb, ev C A a.tm = .ok (.bool cb) →
        ev C A (boolT (if op = .and then Tm.band a.tm (seqs s2.eff.toList b.tm)
          else Tm.bor a.tm (seqs s2.eff.toList b.tm))).tm =
        if cb = (op == .and) then ev C A (seqs s2.eff.toList b.tm) else .ok (.bool cb) := by
      intro cb hcb
      simp only [ev] at hcb
      rcases hop with rfl | rfl <;> cases cb <;>
        simp [boolT, Tm.band, Tm.bor, Tm.ff, Tm.tt, ev, denWith, hcb, Res.bind, Res.sel, e1, e2]
    -- the right operand, when the left one selects it
    have right : ∀ (cb : Bool) ρ1, cb = (op == .and) → ev C A a.tm = .ok (.bool cb) →
        allOk C A s1.eff.toList = true → EnvRel C K A ρ1 s1.env →
        OutE C Tot K A (do
          let (u, ρ2) ← CoreSem.eval m cx.prog ρ1 r0
          match u with
          | .bool c => pure (.bool c, CoreSem.restore ρ1 ρ2)
          | _ => .err) { s2 with env := env, eff := s1.eff }
          (boolT (if op = .and then Tm.band a.tm (seqs s2.eff.toList b.tm)
            else Tm.bor a.tm (seqs s2.eff.toList b.tm))) := by
      intro cb ρ1 hc hcb hok1 henv1
      have hk := hsel cb hcb
      rw [ite_eq_left hc] at hk
      have o2 := out2 K A m ρ1 O (nc_clear n1) (hG.dn.sub (st1.kf.trans kf1) kf2) henv1 (by simp [allOk])
      cases he : CoreSem.eval m cx.prog ρ1 r0 with
      | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
      | trap =>
        rw [he] at o2
        simp only [Clever.Kernel.CoreSem.trap_bind]
        refine .inr ⟨?_, ?_⟩
        · rw [hk, ev_seqs]
          rcases o2 with o2 | ⟨o2, -⟩
          · rw [o2]; rfl
          · split <;> first | exact o2 | rfl
        · have hm2 : mayFail0 Tot (seqs s2.eff.toList b.tm) = true := by
            rcases o2 with o2 | ⟨-, o2⟩
            · exact mayFail0_of_trap n2.2.2.1 o2 _
            · rw [mayFail0_seqs, o2]; simp
          rcases hop with rfl | rfl <;>
            simp_all [boolT, Tm.band, Tm.bor, mayFail0, mayFailT, Tm.ff, Tm.tt]
      | ok res =>
        obtain ⟨u, ρ2⟩ := res
        rw [he] at o2
        obtain ⟨hok2, hrel2, henv2⟩ := o2
        simp only [Clever.Kernel.CoreSem.ok_bind]
        cases u with
        | bool c =>
          refine ⟨hok1, rel_bool.2 ⟨by simp [boolT], ?_⟩, ?_⟩
          · rw [hk, ev_seqs, ite_eq_left hok2]; exact (rel_bool.1 hrel2).2
          · rcases hop with rfl | rfl
            · simp only [e1] at hc; subst hc
              exact EnvRel.merge henv1 (by simpa using henv2) (by simpa using hm) hcb
            · simp only [e2] at hc; subst hc
              exact EnvRel.merge henv1 (by simpa using henv2) (by simpa using hm) hcb
        | _ => trivial
    -- the left operand
    cases he1 : CoreSem.eval m cx.prog ρ l with
    | err => rcases hop with rfl | rfl <;> simp only [CoreSem.eval, he1] <;> trivial
    | trap =>
      rw [he1] at o1
      have ht : OutE C Tot K A .trap { s2 with env := env, eff := s1.eff }
          (boolT (if op = .and then Tm.band a.tm (seqs s2.eff.toList b.tm)
            else Tm.bor a.tm (seqs s2.eff.toList b.tm))) := by
        rcases o1 with o1 | ⟨o1, o2⟩
        · exact .inl o1
        · refine .inr ⟨?_, ?_⟩
          · rcases hop with rfl | rfl <;> simp only [boolT, ite_true, reduceCtorEq, ite_false,
              Tm.band, Tm.bor] <;> exact ev_ite_trap o1
          · rcases hop with rfl | rfl <;> simp_all [boolT, Tm.band, Tm.bor, mayFail0, mayFailT]
      rcases hop with rfl | rfl <;> simp only [CoreSem.eval, he1] <;> exact ht
    | ok res1 =>
      obtain ⟨va, ρ1⟩ := res1
      rw [he1] at o1
      obtain ⟨hok1, hrel1, henv1⟩ := o1
      cases va with
      | bool cb =>
        have hcb := (rel_bool.1 hrel1).2
        by_cases hc : cb = (op == .and)
        · have := right cb ρ1 hc hcb hok1 henv1
          rcases hop with rfl | rfl
          · simp only [e1] at hc; subst hc
            simp only [CoreSem.eval, he1, Clever.Kernel.CoreSem.ok_bind]; exact this
          · simp only [e2] at hc; subst hc
            simp only [CoreSem.eval, he1, Clever.Kernel.CoreSem.ok_bind]; exact this
        · -- the right operand is not evaluated: the left one's value, the locals as they were
          have hk := hsel cb hcb
          rw [ite_eq_right hc] at hk
          have henv : EnvRel C K A ρ1 env := by
            refine EnvRel.of_lookup (ρ := CoreSem.restore ρ1 ρ1) ?_ (fun x => (restore_self ρ1 x).symm)
            rcases hop with rfl | rfl
            · simp only [e1] at hc
              have : cb = false := by simpa using hc
              subst this
              exact EnvRel.merge henv1 (by simpa using henv1) (by simpa using hm) hcb
            · simp only [e2] at hc
              have : cb = true := by simpa using hc
              subst this
              exact EnvRel.merge henv1 (by simpa using henv1) (by simpa using hm) hcb
          rcases hop with rfl | rfl
          · simp only [e1] at hc
            have : cb = false := by simpa using hc
            subst this
            simp only [CoreSem.eval, he1, Clever.Kernel.CoreSem.ok_bind]
            exact ⟨hok1, rel_bool.2 ⟨by simp [boolT], hk⟩, henv⟩
          · simp only [e2] at hc
            have : cb = true := by simpa using hc
            subst this
            simp only [CoreSem.eval, he1, Clever.Kernel.CoreSem.ok_bind]
            exact ⟨hok1, rel_bool.2 ⟨by simp [boolT], hk⟩, henv⟩
      | _ => rcases hop with rfl | rfl <;> simp only [CoreSem.eval, he1] <;> trivial

/-! ## Conversions -/

theorem pe_cast {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} {t : CTy} {ck : CastKind} {a : Expr}
    (hk : castOK ck = true) (hs : (a.ty.isSInt || t.isSInt) = false) (hf : fragE G a = true) :
    PE1 C Tot sf G (n + 1) cx (.cast t ck a) := by
  intro hP s s' r h
  simp only [expr, Bool.false_eq_true, ite_false] at h
  obtain ⟨v, s1, h1, h2⟩ := bind_ok h
  obtain ⟨T, s2, h3, h4⟩ := bind_ok h2
  obtain ⟨st1, nc1, gs1, out1⟩ := ih.e cx a hf hP s s1 v h1
  have q2 := tyOf_q' h3
  cases T with
  | bv tw =>
    simp only at h4
    -- the term: strict in the operand's
    have hshape : s' = s2 ∧ r.ty = .bv tw ∧ (∀ A, ev C A v.tm = .trap → ev C A r.tm = .trap) ∧
        (mayFail0 Tot v.tm = true → mayFail0 Tot r.tm = true) ∧
        (∀ n, cbelow n v.tm = true → cbelow n r.tm = true) ∧
        ((ck = .boolToUInt ∧ v.ty = .bool ∧ r.tm = .ite v.tm (.bvLit tw 1) (.bvLit tw 0)) ∨
         (∃ fw, (ck = .zext ∨ ck = .trunc) ∧ v.ty = .bv fw ∧ r.tm = .op1 (.cast tw) v.tm) ∨
         (∃ fw, ck = .checked ∧ v.ty = .bv fw ∧
           r.tm = if tw < fw then Tm.assert (.bv tw) (cmp .ule v.tm (.bvLit fw (2 ^ tw - 1)))
             (.op1 (.cast tw) v.tm) else .op1 (.cast tw) v.tm)) := by
      obtain ⟨vt, vty⟩ := v
      cases ck <;> simp only [castOK, Bool.false_eq_true] at hk <;> cases vty <;>
        simp only at h4 <;> first | exact absurd h4 refuse_ne | skip
      · obtain ⟨rfl, rfl⟩ := pure_ok h4
        refine ⟨rfl, rfl, fun A h => ev_op1_trap h, fun h => mayFail0_op1 _ _ h,
          fun n h => by simp [cbelow, h], .inr (.inl ⟨_, .inl rfl, rfl, rfl⟩)⟩
      · obtain ⟨rfl, rfl⟩ := pure_ok h4
        refine ⟨rfl, rfl, fun A h => ev_op1_trap h, fun h => mayFail0_op1 _ _ h,
          fun n h => by simp [cbelow, h], .inr (.inl ⟨_, .inr rfl, rfl, rfl⟩)⟩
      · obtain ⟨rfl, rfl⟩ := pure_ok h4
        refine ⟨rfl, rfl, fun A h => ev_ite_trap h, fun h => by simp [mayFail0, mayFailT] at h ⊢; simp [h],
          fun n h => by simp [cbelow, h, Tm.bvLit], .inl ⟨rfl, rfl, rfl⟩⟩
      · rename_i fw
        simp only [hs, Bool.false_eq_true, ite_false] at h4
        split at h4
        · obtain ⟨rfl, rfl⟩ := pure_ok h4
          rename_i hlt
          refine ⟨rfl, rfl, fun A h => ev_assert_trap (ev_op1_trap h), fun _ => mayFail0_assert _ _ _,
            fun n h => by simp [cbelow, h, Tm.assert, Tm.bvLit, cmp], .inr (.inr ⟨fw, rfl, rfl, by simp [hlt]⟩)⟩
        · obtain ⟨rfl, rfl⟩ := pure_ok h4
          rename_i hlt
          refine ⟨rfl, rfl, fun A h => ev_op1_trap h, fun h => mayFail0_op1 _ _ h,
            fun n h => by simp [cbelow, h], .inr (.inr ⟨fw, rfl, rfl, by simp [hlt]⟩)⟩
    obtain ⟨rfl, hty, htrap, hmf, hnc, hform⟩ := hshape
    refine ⟨st1.trans q2.step, fun hT hn => ⟨q2.nc (nc1 (TP.of_step q2.step hT) hn).1,
      by rw [q2.size]; exact hnc _ (nc1 (TP.of_step q2.step hT) hn).2⟩, GS.trans st1 q2.step gs1 q2.gs,
      fun K A m ρ O hN hG hρ hok => ?_⟩
    cases m with
    | zero => exact trivial
    | succ m =>
      have o1 := out1 K A m ρ O hN (hG.dn.l q2.step) hρ hok
      simp only [CoreSem.eval, hs, Bool.false_eq_true, ite_false]
      cases he : CoreSem.eval m cx.prog ρ a with
      | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
      | trap =>
        rw [he] at o1
        simp only [Clever.Kernel.CoreSem.trap_bind]
        rcases o1 with o1 | ⟨o1, o2⟩
        · exact .inl (by rw [q2.2.1]; exact o1)
        · exact .inr ⟨htrap A o1, hmf o2⟩
      | ok res =>
        obtain ⟨va, ρ1⟩ := res
        rw [he] at o1
        obtain ⟨hok1, hrel, henv⟩ := o1
        simp only [Clever.Kernel.CoreSem.ok_bind]
        have hok2 : allOk C A s'.eff.toList = true := by rw [q2.2.1]; exact hok1
        have henv2 : EnvRel C K A ρ1 s'.env := by rw [q2.1]; exact henv
        -- the target is an unsigned type of `tw` bits
        have htw : ∀ w, t = .uint w → tw = w.bits := by
          intro w ht
          have := tyOf_tyok' (K := K) hG.q.kpre (v := .word w 0) (by subst ht; simp [CoreSem.hasTy, eraseTyT, Nat.two_pow_pos]) h3
          simp only [TyOK, Ty.bv.injEq] at this
          exact this.1
        apply outE_of_outV hok2 henv2
        simp only [CoreSem.evalCast]
        rcases hform with ⟨rfl, hvt, htm⟩ | ⟨fw, hck, hvt, htm⟩ | ⟨fw, rfl, hvt, htm⟩
        · -- `Bool` to a word
          cases va with
          | bool b =>
            obtain ⟨-, hb⟩ := rel_bool.1 hrel
            simp only [CoreSem.DV.scalar]
            cases t with
            | uint w =>
              have := htw w rfl; subst this
              simp only [Clever.Kernel.CoreSem.evalCast, Clever.Kernel.CoreSem.ok_bind,
                CoreSem.ofValue]
              refine outv_word hty (X := if b then 1#w.bits else 0#w.bits) ?_ ?_
              · rw [htm]; simp only [ev, denWith] at hb ⊢; rw [hb]; cases b <;> rfl
              · have : 1 < 2 ^ w.bits := Nat.one_lt_two_pow (by cases w <;> simp [Width.bits])
                cases b <;> simp [Nat.mod_eq_of_lt this, Nat.two_pow_pos]
            | _ => cases b <;> trivial
          | word w x => exact absurd (rel_word.1 hrel).1 (by rw [hvt]; simp)
          | _ => trivial
        · -- zero extension, truncation
          cases va with
          | word w x =>
            obtain ⟨hw, X, hX, rfl⟩ := rel_word.1 hrel
            rw [hvt] at hw; simp only [Ty.bv.injEq] at hw; subst hw
            simp only [CoreSem.DV.scalar]
            cases t with
            | uint w' =>
              have := htw w' rfl; subst this
              rcases hck with rfl | rfl
              · simp only [Clever.Kernel.CoreSem.evalCast]
                split
                · rename_i hlt
                  simp only [Clever.Kernel.CoreSem.ok_bind, CoreSem.ofValue]
                  refine outv_word hty (by rw [htm]; exact ev_cast hX) ?_
                  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]
                · trivial
              · simp only [Clever.Kernel.CoreSem.evalCast, Clever.Kernel.CoreSem.ok_bind,
                  CoreSem.ofValue]
                refine outv_word hty (by rw [htm]; exact ev_cast hX) ?_
                simp [BitVec.toNat_setWidth]
            | _ => rcases hck with rfl | rfl <;> trivial
          | bool _ => exact absurd (rel_bool.1 hrel).1 (by rw [hvt]; simp)
          | _ => trivial
        · -- a checked conversion: the number must fit
          cases va with
          | word w x =>
            obtain ⟨hw, X, hX, rfl⟩ := rel_word.1 hrel
            rw [hvt] at hw; simp only [Ty.bv.injEq] at hw; subst hw
            simp only [CoreSem.DV.scalar]
            cases t with
            | uint w' =>
              have := htw w' rfl; subst this
              simp only [Clever.Kernel.CoreSem.evalCast]
              have hXl := X.isLt
              by_cases hlt : w'.bits < w.bits
              · rw [ite_eq_left hlt] at htm
                have hc := ev_cmp (o := .ule) hX (ev_lit A w.bits (2 ^ w'.bits - 1))
                have hlit : (BitVec.ofNat w.bits (2 ^ w'.bits - 1)).toNat = 2 ^ w'.bits - 1 := by
                  simp only [BitVec.toNat_ofNat]
                  apply Nat.mod_eq_of_lt
                  have := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt; omega
                simp only [COp.eval, BitVec.ule, hlit] at hc
                split
                · rename_i hfit
                  simp only [Clever.Kernel.CoreSem.ok_bind, CoreSem.ofValue]
                  have := Nat.two_pow_pos w'.bits
                  have : decide (X.toNat ≤ 2 ^ w'.bits - 1) = true := by simp; omega
                  refine outv_word hty (by rw [htm, ev_assert hc, this]; simp only [↓reduceIte]
                                           exact ev_cast hX) ?_
                  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hfit]
                · rename_i hfit
                  simp only [Clever.Kernel.CoreSem.trap_bind]
                  have := Nat.two_pow_pos w'.bits
                  have : decide (X.toNat ≤ 2 ^ w'.bits - 1) = false := by simp; omega
                  exact ⟨by rw [htm, ev_assert hc, this]; rfl, by rw [htm]; exact mayFail0_assert _ _ _⟩
              · rw [ite_eq_right hlt] at htm
                have hfit : X.toNat < 2 ^ w'.bits := by
                  have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hlt); omega
                simp only [hfit, ite_true, Clever.Kernel.CoreSem.ok_bind, CoreSem.ofValue]
                refine outv_word hty (by rw [htm]; exact ev_cast hX) ?_
                simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hfit]
            | _ => trivial
          | bool _ => exact absurd (rel_bool.1 hrel).1 (by rw [hvt]; simp)
          | _ => trivial
  | _ => exact absurd h4 refuse_ne

/-! ## Tuples, records, constructors, fields -/

theorem tupleTm_cb (N : Nat) : ∀ ts : List Tm, (∀ t ∈ ts, cbelow N t = true) → cbelow N (tupleTm ts) = true
  | [], _ => rfl
  | [t], h => h t List.mem_cons_self
  | t :: t' :: ts, h => by
    simp only [tupleTm, cbelow, Bool.and_eq_true]
    exact ⟨h t List.mem_cons_self, tupleTm_cb N (t' :: ts) (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

theorem tupleTm_trap {A : Env} : ∀ ts : List Tm, (∃ t ∈ ts, ev C A t = .trap ∧ mayFail0 Tot t = true) →
    ev C A (tupleTm ts) = .trap ∧ mayFail0 Tot (tupleTm ts) = true
  | [], ⟨_, h, _⟩ => by simp at h
  | [t], ⟨t', h, h2⟩ => by simp only [List.mem_singleton] at h; subst h; exact h2
  | t :: t' :: ts, ⟨x, hx, h1, h2⟩ => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨ev_op2_trap (.inl h1), by simp [tupleTm, mayFail0, mayFailT] at h2 ⊢; simp [h2]⟩
    · have ih := tupleTm_trap (t' :: ts) ⟨x, by simpa using hx, h1, h2⟩
      exact ⟨ev_op2_trap (.inr ih.1), by simp only [tupleTm, mayFail0, mayFailT] at ih ⊢; simp [ih.2]⟩

theorem tupleTm_ok {K : List CTy} {A : Env} : ∀ {dvs : List DV} {vs : List TT},
    Forall2 (Rel C K A) dvs vs → ev C A (tupleTm (vs.map (·.tm))) = .ok (tupV (encs K dvs))
  | [], [], _ => rfl
  | [dv], [v], h => by simpa [tupleTm, encs, tupV] using h.1.1
  | dv :: dv' :: dvs, v :: v' :: vs, h => by
    have ih := tupleTm_ok h.2
    have h1 := h.1.1
    simp only [List.map_cons, tupleTm, encs, tupV_cons2] at ih ⊢
    simp only [ev, denWith] at ih h1 ⊢
    rw [h1, ih]; rfl
  | [], _ :: _, h | _ :: _, [], h => h.elim
  | [_], _ :: _ :: _, h => h.2.elim
  | _ :: _ :: _, [_], h => h.2.elim

theorem proj_trap {A : Env} : ∀ (n i : Nat) (t : Tm), ev C A t = .trap → ev C A (proj n i t) = .trap
  | 0, _, _, h | 1, _, _, h => h
  | _ + 2, 0, _, h => ev_op1_trap h
  | n + 2, i + 1, t, h => proj_trap (n + 1) i _ (ev_op1_trap h)

theorem proj_mayFail0 : ∀ (n i : Nat) (t : Tm), mayFail0 Tot t = true → mayFail0 Tot (proj n i t) = true
  | 0, _, _, h | 1, _, _, h => h
  | _ + 2, 0, _, h => mayFail0_op1 _ _ h
  | n + 2, i + 1, t, h => proj_mayFail0 (n + 1) i _ (mayFail0_op1 _ _ h)

theorem proj_cb (N : Nat) : ∀ (n i : Nat) (t : Tm), cbelow N t = true → cbelow N (proj n i t) = true
  | 0, _, _, h | 1, _, _, h => h
  | _ + 2, 0, _, h => by simp [proj, cbelow, h]
  | n + 2, i + 1, t, h => proj_cb N (n + 1) i _ (by simp [cbelow, h])

/-- Component `i` of a tuple of `vals.length` components. -/
theorem ev_proj {A : Env} : ∀ (vals : List Val) (i : Nat) (t : Tm) (hi : i < vals.length),
    ev C A t = .ok (tupV vals) → ev C A (proj vals.length i t) = .ok vals[i]
  | [v], 0, t, _, h => by simpa [tupV, proj] using h
  | v :: v' :: vs, 0, t, _, h => by
    show ev C A (proj (vs.length + 2) 0 t) = _
    simp only [ev, proj, denWith] at h ⊢; rw [h]; simp [tupV, Res.bind, Op1.eval, Res.ofOption]
  | v :: v' :: vs, i + 1, t, hi, h => by
    have h' : ev C A (.op1 .snd t) = .ok (tupV (v' :: vs)) := by
      simp only [ev, denWith] at h ⊢; rw [h]; simp [tupV, Res.bind, Op1.eval, Res.ofOption]
    have := ev_proj (v' :: vs) i _ (by simp at hi ⊢; omega) h'
    show ev C A (proj (vs.length + 2) (i + 1) t) = _
    simpa [proj] using this
  | [], _, _, hi, _ => by simp at hi
  | [_], _ + 1, _, hi, _ => by simp at hi

theorem forall2_get {K : List CTy} {A : Env} : ∀ {dvs : List DV} {vs : List TT}, Forall2 (Rel C K A) dvs vs →
    vs.length = dvs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [forall2_get h.2]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem encs_getElem (K : List CTy) : ∀ (vs : List DV) (i : Nat) (h : i < (encs K vs).length),
    (encs K vs)[i] = enc K (vs[i]'(by rw [encs_length] at h; exact h))
  | _ :: _, 0, _ => rfl
  | _ :: vs, i + 1, h => by simp only [encs, List.getElem_cons_succ]; exact encs_getElem K vs i _

theorem ev_proj_encs {A : Env} {K : List CTy} {fs : List DV} {i : Nat} {t : Tm} (hi : i < fs.length)
    (h : ev C A t = .ok (tupV (encs K fs))) : ev C A (proj fs.length i t) = .ok (enc K fs[i]) := by
  have := ev_proj (encs K fs) i t (by rw [encs_length]; exact hi) h
  rw [encs_getElem] at this
  simpa [encs_length] using this

/-- A list of expressions' translations and their evaluation agree. -/
def OutEs (C : Nat → Val → Res) (Tot : Nat → Bool) (K : List CTy) (A : Env) (res : R (List DV × VEnv))
    (s : St) (vs : List TT) : Prop :=
  match res with
  | .ok (dvs, ρ') => allOk C A s.eff.toList = true ∧ Forall2 (Rel C K A) dvs vs ∧ EnvRel C K A ρ' s.env
  | .trap => allOk C A s.eff.toList = false ∨ ∃ v ∈ vs, ev C A v.tm = .trap ∧ mayFail0 Tot v.tm = true
  | .err => True

theorem pe_list {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} (hP : FragG cx.prog G) : ∀ (es : List Expr), fragEs G es = true →
    ∀ (s s' : St) (vs : List TT), es.mapM (expr n cx) s = .ok (vs, s') →
    Step s s' ∧ (TP Tot s' → NC Tot s → NC Tot s' ∧ ∀ v ∈ vs, cbelow s'.fns.size v.tm = true) ∧
    GS C Tot sf cx.prog s s' ∧
    ∀ K A m ρ O, NC Tot s → GP C Tot sf cx.prog O s s' K m → EnvRel C K A ρ s.env →
      allOk C A s.eff.toList = true → OutEs C Tot K A (CoreSem.evals m cx.prog ρ es) s' vs := by
  intro es
  induction es with
  | nil =>
    intro _ s s' vs h
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine ⟨Step.refl _, fun _ hn => ⟨hn, by simp⟩, GS.refl _, fun K A m ρ O hN hG hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m => exact ⟨hok, trivial, hρ⟩
  | cons e es ihl =>
    intro hf s s' vs h
    simp only [fragEs, Bool.and_eq_true] at hf
    rw [List.mapM_cons] at h
    obtain ⟨v, s1, h1, h2⟩ := bind_ok h
    obtain ⟨vs', s2, h3, h4⟩ := bind_ok h2
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    obtain ⟨st1, nc1, gs1, out1⟩ := ih.e cx e hf.1 hP s s1 v h1
    obtain ⟨st2, nc2, gs2, out2⟩ := ihl hf.2 s1 _ vs' h3
    refine ⟨st1.trans st2, fun hT hn => ⟨(nc2 hT (nc1 (TP.of_step st2 hT) hn).1).1, ?_⟩,
      GS.trans st1 st2 gs1 gs2, fun K A m ρ O hN hG hρ hok => ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact cb_mono st2.fns.size _ (nc1 (TP.of_step st2 hT) hn).2
      · exact (nc2 hT (nc1 (TP.of_step st2 hT) hn).1).2 x hx
    cases m with
    | zero => trivial
    | succ m =>
      simp only [CoreSem.evals]
      have o1 := out1 K A m ρ O hN (hG.dn.l st2) hρ hok
      cases he : CoreSem.eval m cx.prog ρ e with
      | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
      | trap =>
        rw [he] at o1
        simp only [Clever.Kernel.CoreSem.trap_bind]
        rcases o1 with o1 | o1
        · exact .inl (allOk_false_step st2 o1)
        · exact .inr ⟨v, List.mem_cons_self, o1⟩
      | ok res =>
        obtain ⟨dv, ρ1⟩ := res
        rw [he] at o1
        obtain ⟨hok1, hrel, henv⟩ := o1
        simp only [Clever.Kernel.CoreSem.ok_bind]
        have o2 := out2 K A m ρ1 O (nc1 (TP.of_step st2 hG.q.tp) hN).1 (hG.dn.r st1) henv hok1
        cases he2 : CoreSem.evals m cx.prog ρ1 es with
        | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
        | trap =>
          rw [he2] at o2
          simp only [Clever.Kernel.CoreSem.trap_bind]
          rcases o2 with o2 | ⟨x, hx, o2⟩
          · exact .inl o2
          · exact .inr ⟨x, List.mem_cons_of_mem _ hx, o2⟩
        | ok res2 =>
          obtain ⟨dvs, ρ2⟩ := res2
          rw [he2] at o2
          obtain ⟨hok2, hrel2, henv2⟩ := o2
          simp only [Clever.Kernel.CoreSem.ok_bind]
          exact ⟨hok2, ⟨hrel, hrel2⟩, henv2⟩

theorem mem_map_tm {vs : List TT} {P : Tm → Prop} (h : ∃ v ∈ vs, P v.tm) : ∃ t ∈ vs.map (·.tm), P t := by
  obtain ⟨v, hv, hp⟩ := h; exact ⟨v.tm, List.mem_map.2 ⟨v, hv, rfl⟩, hp⟩

theorem typed_ok {p : Program} {t : CTy} {v v' : DV} {ρ ρ' : VEnv}
    (h : CoreSem.typed p t v ρ = .ok (v', ρ')) : CoreSem.hasTy p t v = true ∧ v' = v ∧ ρ' = ρ := by
  simp only [CoreSem.typed] at h
  split at h
  · cases h; exact ⟨‹_›, rfl, rfl⟩
  · cases h

theorem typed_ne_trap {p : Program} {t : CTy} {v : DV} {ρ : VEnv} : CoreSem.typed p t v ρ ≠ .trap := by
  simp only [CoreSem.typed]; split <;> simp

/-- A tuple or a record of the values of `es`, checked against its type `t`. -/
theorem pe_tuple_gen {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} {t : CTy} {es : List Expr} {e : Expr}
    (hf : fragEs G es = true)
    (hev : ∀ m ρ, CoreSem.eval (m + 1) cx.prog ρ e = (do
      let (vs, ρ1) ← CoreSem.evals m cx.prog ρ es
      CoreSem.typed cx.prog t (.tup vs) ρ1))
    (htr : ∀ s s' r, expr (n + 1) cx e s = .ok (r, s') → ∃ vs s1 T,
      es.mapM (expr n cx) s = .ok (vs, s1) ∧ tyOf cx.prog t s1 = .ok (T, s') ∧
      r = ⟨tupleTm (vs.map (·.tm)), T⟩) :
    PE1 C Tot sf G (n + 1) cx e := by
  intro hP s s' r h
  obtain ⟨vs, s1, T, h1, h3, rfl⟩ := htr s s' r h
  obtain ⟨st1, nc1, gs1, out1⟩ := pe_list ih hP es hf s s1 vs h1
  have q2 := tyOf_q' h3
  refine ⟨st1.trans q2.step, fun hT hn => ⟨q2.nc (nc1 (TP.of_step q2.step hT) hn).1, by
    rw [q2.size]; exact tupleTm_cb _ _ (by
      intro x hx; obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx; exact (nc1 (TP.of_step q2.step hT) hn).2 v hv)⟩,
    GS.trans st1 q2.step gs1 q2.gs, fun K A m ρ O hN hG hρ hok => ?_⟩
  cases m with
  | zero => trivial
  | succ m =>
    rw [hev]
    have o1 := out1 K A m ρ O hN (hG.dn.l q2.step) hρ hok
    cases he : CoreSem.evals m cx.prog ρ es with
    | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
    | trap =>
      rw [he] at o1
      simp only [Clever.Kernel.CoreSem.trap_bind]
      rcases o1 with o1 | o1
      · exact .inl (by rw [q2.2.1]; exact o1)
      · exact .inr (tupleTm_trap _ (mem_map_tm o1))
    | ok res =>
      obtain ⟨dvs, ρ1⟩ := res
      rw [he] at o1
      obtain ⟨hok1, hrel, henv⟩ := o1
      simp only [Clever.Kernel.CoreSem.ok_bind]
      cases ht : CoreSem.typed cx.prog t (.tup dvs) ρ1 with
      | err => trivial
      | trap => exact absurd ht typed_ne_trap
      | ok res2 =>
        obtain ⟨v', ρ'⟩ := res2
        obtain ⟨hty, rfl, rfl⟩ := typed_ok ht
        exact ⟨by rw [q2.2.1]; exact hok1, ⟨tupleTm_ok hrel, tyOf_tyok' hG.q.kpre hty h3⟩,
          by rw [q2.1]; exact henv⟩

theorem pe_tuple {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} {t : CTy} {es : List Expr}
    (hf : fragEs G es = true) : PE1 C Tot sf G (n + 1) cx (.tuple t es) :=
  pe_tuple_gen ih hf (fun _ _ => rfl) (fun s s' r h => by
    simp only [expr, Bool.false_eq_true, ite_false] at h
    obtain ⟨vs, s1, h1, h2⟩ := bind_ok h
    obtain ⟨T, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    exact ⟨vs, s1, T, h1, h3, rfl⟩)

theorem pe_record {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} {t : CTy} {nm : String} {es : List Expr}
    (hf : fragEs G es = true) : PE1 C Tot sf G (n + 1) cx (.record t nm es) :=
  pe_tuple_gen ih hf (fun _ _ => rfl) (fun s s' r h => by
    simp only [expr, Bool.false_eq_true, ite_false] at h
    obtain ⟨vs, s1, h1, h2⟩ := bind_ok h
    obtain ⟨T, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    exact ⟨vs, s1, T, h1, h3, rfl⟩)

theorem dIdx_of {s : St} {K : List CTy} {t : CTy} {d : Nat} (hK : KPre s K)
    (h : (keys s).findIdx? (tyEq · (eraseTyT t)) = some d) : dIdx K t = d := by
  obtain ⟨l, rfl⟩ := hK
  simp [dIdx, List.findIdx?_append, h]

theorem pe_construct {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} {t : CTy} {k : Nat} {es : List Expr}
    (hf : fragEs G es = true) : PE1 C Tot sf G (n + 1) cx (.construct t k es) := by
  intro hP s s' r h
  simp only [expr, Bool.false_eq_true, ite_false] at h
  obtain ⟨T, s1, h1, h2⟩ := bind_ok h
  have q1 := tyOf_q' h1
  cases T with
  | data d =>
    simp only at h2
    obtain ⟨vs, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    obtain ⟨st2, nc2, gs2, out2⟩ := pe_list ih hP es hf s1 _ vs h3
    refine ⟨q1.step.trans st2, fun hT hn => ⟨(nc2 hT (q1.nc hn)).1, by
      simp only [cbelow]; exact tupleTm_cb _ _ (by
        intro x hx; obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx; exact (nc2 hT (q1.nc hn)).2 v hv)⟩,
      GS.trans q1.step st2 q1.gs gs2, fun K A m ρ O hN hG hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m =>
      simp only [CoreSem.eval]
      have o2 := out2 K A m ρ O (q1.nc hN) (hG.dn.r q1.step) (by rw [q1.1]; exact hρ) (by rw [q1.2.1]; exact hok)
      cases he : CoreSem.evals m cx.prog ρ es with
      | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
      | trap =>
        rw [he] at o2
        simp only [Clever.Kernel.CoreSem.trap_bind]
        rcases o2 with o2 | o2
        · exact .inl o2
        · have := tupleTm_trap _ (mem_map_tm o2)
          exact .inr ⟨ev_op1_trap this.1, mayFail0_op1 _ _ this.2⟩
      | ok res =>
        obtain ⟨dvs, ρ1⟩ := res
        rw [he] at o2
        obtain ⟨hok2, hrel, henv⟩ := o2
        simp only [Clever.Kernel.CoreSem.ok_bind]
        cases ht : CoreSem.typed cx.prog t (.vnt t k dvs) ρ1 with
        | err => trivial
        | trap => exact absurd ht typed_ne_trap
        | ok res2 =>
          obtain ⟨v', ρ'⟩ := res2
          obtain ⟨hty, rfl, rfl⟩ := typed_ok ht
          -- an enum: `tyOf` found or registered its datatype
          have hadt : ∃ nm as, eraseTyT t = .adt nm as := by
            simp only [CoreSem.hasTy] at hty
            generalize eraseTyT t = t' at hty
            cases t' <;> simp at hty
            exact ⟨_, _, rfl⟩
          obtain ⟨nm, as, hE⟩ := hadt
          obtain ⟨d', hd', hidx⟩ := tyOf_adt _ _ _ _ _ _ nm as h1 hE
          cases hd'
          have hdi : dIdx K t = d := dIdx_of (KPre.of_step st2 hG.q.kpre) hidx
          refine ⟨hok2, ⟨?_, trivial⟩, henv⟩
          have hv := tupleTm_ok hrel
          simp only [ev, denWith] at hv ⊢
          rw [hv]
          simp [enc, hdi, Res.bind, Op1.eval, Res.ofOption]
  | _ => exact absurd h2 throw_ne

theorem recordArity_ok {p : Program} {nm : String} {k : Nat} {s s' : St}
    (h : recordArity p nm s = .ok (k, s')) : s' = s ∧ ∃ d, p.findData? nm = some d ∧ k = d.fields.length := by
  unfold recordArity at h
  cases hd : p.findData? nm with
  | none => simp only [hd] at h; exact absurd h throw_ne
  | some d => simp only [hd] at h; obtain ⟨rfl, rfl⟩ := pure_ok h; exact ⟨rfl, d, rfl, rfl⟩

theorem variantArity_ok {p : Program} {t : CTy} {j k : Nat} {s s' : St}
    (h : variantArity p t j s = .ok (k, s')) : s' = s ∧ CoreSem.arity? p t j = some k := by
  unfold variantArity at h
  cases hdd : RecordEnv.enumDef? p.datas t with
  | none => simp only [hdd] at h; exact absurd h throw_ne
  | some dd =>
    simp only [hdd] at h
    cases hvd : dd.variants[j]? with
    | none => simp only [hvd] at h; exact absurd h throw_ne
    | some vd =>
      simp only [hvd] at h; obtain ⟨rfl, rfl⟩ := pure_ok h
      exact ⟨rfl, by simp [CoreSem.arity?, hdd, hvd]⟩

/-- A component of a value, checked against its type `t` (fields of records and variants). -/
theorem pe_component {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} (hP : FragG cx.prog G) {t : CTy} {e a : Expr} (hf : fragE G a = true)
    (pick : DV → Option (Nat × List DV × Nat)) (wrap : Tm → Tm)
    (hev : ∀ m ρ, CoreSem.eval (m + 1) cx.prog ρ e = (do
      let (v, ρ1) ← CoreSem.eval m cx.prog ρ a
      match pick v with
      | some (k, fs, i) =>
        if k = fs.length then
          match fs[i]? with
          | some x => CoreSem.typed cx.prog t x ρ1
          | none => .err
        else .err
      | none => .err))
    (hwrap : ∀ A x v fs k i, pick v = some (k, fs, i) → ev C A x = .ok (enc K0 v) →
      ev C A (wrap x) = .ok (tupV (encs K0 fs)))
    (htrap : ∀ A x, ev C A x = .trap → ev C A (wrap x) = .trap)
    (hmf : ∀ x, mayFail0 Tot x = true → mayFail0 Tot (wrap x) = true)
    (hnc : ∀ N x, cbelow N x = true → cbelow N (wrap x) = true)
    (htr : ∀ s s' r, expr (n + 1) cx e s = .ok (r, s') → ∃ v s1 k i T,
      expr n cx a s = .ok (v, s1) ∧ tyOf cx.prog t s1 = .ok (T, s') ∧
      r = ⟨proj k i (wrap v.tm), T⟩ ∧
      ∀ v' fs k' i', pick v' = some (k', fs, i') → k' = k ∧ i' = i) :
    ∀ s s' r, expr (n + 1) cx e s = .ok (r, s') →
    Step s s' ∧ (TP Tot s' → NC Tot s → NC Tot s' ∧ cbelow s'.fns.size r.tm = true) ∧
    GS C Tot sf cx.prog s s' ∧
    ∀ A m ρ O, NC Tot s → GP C Tot sf cx.prog O s s' K0 m → EnvRel C K0 A ρ s.env →
      allOk C A s.eff.toList = true → OutE C Tot K0 A (CoreSem.eval m cx.prog ρ e) s' r := by
  intro s s' r h
  obtain ⟨v, s1, k, i, T, h1, h3, rfl, hpk⟩ := htr s s' r h
  obtain ⟨st1, nc1, gs1, out1⟩ := ih.e cx a hf hP s s1 v h1
  have q2 := tyOf_q' h3
  refine ⟨st1.trans q2.step, fun hT hn => ⟨q2.nc (nc1 (TP.of_step q2.step hT) hn).1,
    by rw [q2.size]; exact proj_cb _ _ _ _ (hnc _ _ (nc1 (TP.of_step q2.step hT) hn).2)⟩,
    GS.trans st1 q2.step gs1 q2.gs, fun A m ρ O hN hG hρ hok => ?_⟩
  cases m with
  | zero => trivial
  | succ m =>
    rw [hev]
    have o1 := out1 K0 A m ρ O hN (hG.dn.l q2.step) hρ hok
    cases he : CoreSem.eval m cx.prog ρ a with
    | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
    | trap =>
      rw [he] at o1
      simp only [Clever.Kernel.CoreSem.trap_bind]
      rcases o1 with o1 | ⟨o1, o2⟩
      · exact .inl (by rw [q2.2.1]; exact o1)
      · exact .inr ⟨proj_trap _ _ _ (htrap A _ o1), proj_mayFail0 _ _ _ (hmf _ o2)⟩
    | ok res =>
      obtain ⟨va, ρ1⟩ := res
      rw [he] at o1
      obtain ⟨hok1, hrel, henv⟩ := o1
      simp only [Clever.Kernel.CoreSem.ok_bind]
      cases hp : pick va with
      | none => trivial
      | some q =>
        obtain ⟨k', fs, i'⟩ := q
        obtain ⟨e1, e2⟩ := hpk va fs k' i' hp
        subst k' i'
        simp only
        split
        · rename_i hlen
          cases hx : fs[i]? with
          | none => trivial
          | some x =>
            simp only
            cases ht : CoreSem.typed cx.prog t x ρ1 with
            | err => trivial
            | trap => exact absurd ht typed_ne_trap
            | ok res2 =>
              obtain ⟨v', ρ'⟩ := res2
              obtain ⟨hty, e1, e2⟩ := typed_ok ht
              subst v' ρ'
              have hi : i < fs.length := by
                rcases Nat.lt_or_ge i fs.length with h | h
                · exact h
                · rw [List.getElem?_eq_none h] at hx; cases hx
              have hfx : fs[i] = x := by rw [List.getElem?_eq_getElem hi] at hx; exact Option.some.inj hx
              refine ⟨by rw [q2.2.1]; exact hok1, ⟨?_, tyOf_tyok' hG.q.kpre hty h3⟩, by rw [q2.1]; exact henv⟩
              have hw := hwrap A v.tm va fs k i hp hrel.1
              rw [hlen, ev_proj_encs hi hw, hfx]
        · trivial

theorem pe_field {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} {t : CTy} {recv : Expr} {rn nm : String}
    {idx : Nat} (hf : fragE G recv = true) : PE1 C Tot sf G (n + 1) cx (.field t recv rn nm idx) := by
  let pick : DV → Option (Nat × List DV × Nat) := fun v => match v, cx.prog.findData? rn with
    | .tup vs, some d => some (d.fields.length, vs, idx)
    | _, _ => none
  have hev : ∀ m ρ, CoreSem.eval (m + 1) cx.prog ρ (.field t recv rn nm idx) = (do
      let (v, ρ1) ← CoreSem.eval m cx.prog ρ recv
      match pick v with
      | some (k, fs, i) =>
        if k = fs.length then
          match fs[i]? with
          | some x => CoreSem.typed cx.prog t x ρ1
          | none => .err
        else .err
      | none => .err) := by
    intro m ρ
    simp only [CoreSem.eval]
    congr 1
    funext x
    obtain ⟨v, ρ1⟩ := x
    simp only [pick]
    cases v with
    | tup vs =>
      cases hd : cx.prog.findData? rn with
      | none => rfl
      | some d =>
        simp only
        by_cases hl : vs.length = d.fields.length
        · simp only [hl, ite_true]; cases vs[idx]? <;> rfl
        · have : ¬ d.fields.length = vs.length := fun e => hl e.symm
          simp [hl, this]
    | _ => rfl
  have htr : ∀ s s' r, expr (n + 1) cx (.field t recv rn nm idx) s = .ok (r, s') → ∃ v s1 k i T,
      expr n cx recv s = .ok (v, s1) ∧ tyOf cx.prog t s1 = .ok (T, s') ∧
      r = ⟨proj k i (id v.tm), T⟩ ∧
      ∀ v' fs k' i', pick v' = some (k', fs, i') → k' = k ∧ i' = i := by
    intro s s' r h
    simp only [expr, Bool.false_eq_true, ite_false] at h
    obtain ⟨v, s1, h1, h2⟩ := bind_ok h
    obtain ⟨k, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨rfl, d, hd, rfl⟩ := recordArity_ok h3
    obtain ⟨T, s3, h5, h6⟩ := bind_ok h4
    obtain ⟨rfl, rfl⟩ := pure_ok h6
    refine ⟨v, _, _, idx, T, h1, h5, rfl, fun v' fs k' i' hp => ?_⟩
    simp only [pick] at hp
    cases v' with
    | tup vs => rw [hd] at hp; simp only [Option.some.injEq, Prod.mk.injEq] at hp; exact ⟨hp.1.symm, hp.2.2.symm⟩
    | _ => simp at hp
  have hwrap : ∀ K A x v fs k i, pick v = some (k, fs, i) → ev C A x = .ok (enc K v) →
      ev C A (id x) = .ok (tupV (encs K fs)) := by
    intro K A x v fs k i hp he
    simp only [pick] at hp
    cases v with
    | tup vs =>
      cases hd : cx.prog.findData? rn with
      | none => simp [hd] at hp
      | some d =>
        simp only [hd, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨-, rfl, -⟩ := hp
        simpa [enc] using he
    | _ => simp at hp
  intro hP s s' r h
  have g := fun K => pe_component (K0 := K) ih hP hf pick id hev (hwrap K) (fun _ _ h => h)
    (fun _ h => h) (fun _ _ h => h) htr s s' r h
  exact ⟨(g []).1, (g []).2.1, (g []).2.2.1, fun K A m ρ => (g K).2.2.2 A m ρ⟩

theorem pe_variantField {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} {t : CTy} {a : Expr} {k i : Nat}
    (hf : fragE G a = true) : PE1 C Tot sf G (n + 1) cx (.variantField t a k i) := by
  let pick : DV → Option (Nat × List DV × Nat) := fun v => match v with
    | .vnt _ j fs => if j = k then (CoreSem.arity? cx.prog a.ty k).map (fun c => (c, fs, i)) else none
    | _ => none
  have hev : ∀ m ρ, CoreSem.eval (m + 1) cx.prog ρ (.variantField t a k i) = (do
      let (v, ρ1) ← CoreSem.eval m cx.prog ρ a
      match pick v with
      | some (c, fs, i) =>
        if c = fs.length then
          match fs[i]? with
          | some x => CoreSem.typed cx.prog t x ρ1
          | none => .err
        else .err
      | none => .err) := by
    intro m ρ
    simp only [CoreSem.eval]
    congr 1
    funext x
    obtain ⟨v, ρ1⟩ := x
    simp only [pick]
    cases v with
    | vnt t' j fs =>
      by_cases hj : j = k
      · subst hj
        cases ha : CoreSem.arity? cx.prog a.ty j with
        | none => simp
        | some c =>
          by_cases hc : c = fs.length
          · subst hc; simp only [ite_true, Option.map_some, and_self]; cases fs[i]? <;> rfl
          · have : ¬ fs.length = c := fun e => hc e.symm
            simp [hc, this]
      · simp [hj]
    | _ => rfl
  have htr : ∀ s s' r, expr (n + 1) cx (.variantField t a k i) s = .ok (r, s') → ∃ v s1 c i' T,
      expr n cx a s = .ok (v, s1) ∧ tyOf cx.prog t s1 = .ok (T, s') ∧
      r = ⟨proj c i' (.op1 (.untag k) v.tm), T⟩ ∧
      ∀ v' fs c' i'', pick v' = some (c', fs, i'') → c' = c ∧ i'' = i' := by
    intro s s' r h
    simp only [expr, Bool.false_eq_true, ite_false] at h
    obtain ⟨v, s1, h1, h2⟩ := bind_ok h
    obtain ⟨c, s2, h3, h4⟩ := bind_ok h2
    obtain ⟨rfl, hc⟩ := variantArity_ok h3
    obtain ⟨T, s3, h5, h6⟩ := bind_ok h4
    obtain ⟨rfl, rfl⟩ := pure_ok h6
    refine ⟨v, _, c, i, T, h1, h5, rfl, fun v' fs c' i'' hp => ?_⟩
    simp only [pick] at hp
    cases v' with
    | vnt t' j fs' =>
      by_cases hj : j = k
      · simp only [hj, ite_true, hc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
        exact ⟨hp.1.symm, hp.2.2.symm⟩
      · simp [hj] at hp
    | _ => simp at hp
  have hwrap : ∀ K A x v fs c i', pick v = some (c, fs, i') → ev C A x = .ok (enc K v) →
      ev C A (.op1 (.untag k) x) = .ok (tupV (encs K fs)) := by
    intro K A x v fs c i' hp he
    simp only [pick] at hp
    cases v with
    | vnt t' j fs' =>
      by_cases hj : j = k
      · subst hj
        cases ha : CoreSem.arity? cx.prog a.ty j with
        | none => simp [ha] at hp
        | some c0 =>
          simp only [ha, ite_true, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
          obtain ⟨-, rfl, -⟩ := hp
          simp only [ev, denWith] at he ⊢
          rw [he]; simp [enc, Res.bind, Op1.eval, Res.ofOption]
      · simp [hj] at hp
    | _ => simp at hp
  intro hP s s' r h
  have g := fun K => pe_component (K0 := K) ih hP hf pick (.op1 (.untag k)) hev (hwrap K)
    (fun _ _ h => ev_op1_trap h) (fun x _ => by simp [mayFail0, mayFailT])
    (fun _ _ h => by simp [cbelow, h]) htr s s' r h
  exact ⟨(g []).1, (g []).2.1, (g []).2.2.1, fun K A m ρ => (g K).2.2.2 A m ρ⟩

/-! ## `if` -/

theorem allOk_push (A : Env) (e : Array Tm) (t : Tm) :
    allOk C A (e.push t).toList = (allOk C A e.toList && okR (ev C A t)) := by
  simp [allOk, Array.toList_push, List.all_append]

theorem allOk_nil (A : Env) : allOk C A (#[] : Array Tm).toList = true := rfl

/-- The effects after an `if`: those before it, then the branch taken's. -/
theorem ite_effs {A : Env} {ct : Tm} {cb : Bool} (hc : ev C A ct = .ok (.bool cb)) (e ea eb : Array Tm) :
    allOk C A (if ea.isEmpty && eb.isEmpty then e else e.push (.ite ct (effTerm ea) (effTerm eb))).toList =
      (allOk C A e.toList && allOk C A (if cb then ea else eb).toList) := by
  split
  · rename_i h
    simp only [Bool.and_eq_true, Array.isEmpty_iff] at h
    obtain ⟨rfl, rfl⟩ := h
    cases cb <;> simp [allOk]
  · rw [allOk_push]
    congr 1
    have hsel : ev C A (.ite ct (effTerm ea) (effTerm eb)) = ev C A (effTerm (if cb then ea else eb)) := by
      simp only [ev, denWith] at hc ⊢; rw [hc]; cases cb <;> rfl
    rw [hsel, ev_effTerm]
    cases cb <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;>
      (split <;> rename_i h <;> simp [okR, h])

theorem effTerm_cb {N : Nat} {e : Array Tm} (h : ∀ t ∈ e.toList, cbelow N t = true) :
    cbelow N (effTerm e) = true := by
  simp only [effTerm, cb_seqs, Tm.tt, cbelow, Bool.and_true, List.all_eq_true]
  exact h

theorem ite_effs_nc {N : Nat} {ct : Tm} {e ea eb : Array Tm} (hc : cbelow N ct = true)
    (he : ∀ t ∈ e.toList, cbelow N t = true)
    (hea : ∀ t ∈ ea.toList, cbelow N t = true) (heb : ∀ t ∈ eb.toList, cbelow N t = true)
    (me : ∀ t ∈ e.toList, mayFail0 Tot t = true) (mea : ∀ t ∈ ea.toList, mayFail0 Tot t = true)
    (meb : ∀ t ∈ eb.toList, mayFail0 Tot t = true) :
    let r := if ea.isEmpty && eb.isEmpty then e else e.push (.ite ct (effTerm ea) (effTerm eb))
    (∀ t ∈ r.toList, cbelow N t = true) ∧ (∀ t ∈ r.toList, mayFail0 Tot t = true) := by
  intro r
  simp only [r]
  split
  · exact ⟨he, me⟩
  · rename_i hne
    simp only [Array.toList_push, List.mem_append, List.mem_singleton]
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · rcases ht with ht | rfl
      · exact he t ht
      · simp [cbelow, hc, effTerm_cb hea, effTerm_cb heb]
    · rcases ht with ht | rfl
      · exact me t ht
      · simp only [Bool.and_eq_true, Array.isEmpty_iff] at hne
        simp only [mayFail0, mayFailT, Bool.or_eq_true]
        have hne' : ea ≠ #[] ∨ eb ≠ #[] := by
          by_cases ha : ea = #[]
          · exact .inr (fun hb => hne ⟨ha, hb⟩)
          · exact .inl ha
        rcases hne' with h | h
        · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil ea.toList (by simpa using h)
          exact .inl (.inr (by
            have := mayFail0_seqs (Tot := Tot) ea.toList Tm.tt
            simp only [effTerm, mayFail0] at this ⊢; rw [this]
            simp only [Bool.or_eq_true, List.any_eq_true]; exact .inl ⟨x, hx, mea x hx⟩))
        · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil eb.toList (by simpa using h)
          exact .inr (by
            have := mayFail0_seqs (Tot := Tot) eb.toList Tm.tt
            simp only [effTerm, mayFail0] at this ⊢; rw [this]
            simp only [Bool.or_eq_true, List.any_eq_true]; exact .inl ⟨x, hx, meb x hx⟩)

theorem record_fns {t : Tm} {s s' : St} (h : record t s = .ok ((), s')) :
    s'.fns = s.fns ∧ s'.userFns = s.userFns ∧ s'.datas = s.datas ∧ s'.env = s.env ∧
      s'.helpers = s.helpers ∧ s'.cert = s.cert ∧ s'.memo = s.memo := by
  rcases record_ok h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem record_nc {t : Tm} {s s' : St} (h : record t s = .ok ((), s')) (hT : TP Tot s) (hn : NC Tot s)
    (ht : cbelow s.fns.size t = true) : NC Tot s' := by
  rcases record_ok h with ⟨rfl, hm⟩ | ⟨rfl, -⟩
  · refine ⟨hn.1, fun x hx => ?_, fun x hx => ?_, hn.2.2.2⟩ <;>
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx <;> rcases hx with hx | rfl
    · exact hn.2.1 x hx
    · exact ht
    · exact hn.2.2.1 x hx
    · exact hm Tot hT ht
  · exact hn

theorem allOk_record {A : Env} {t : Tm} {s s' : St} (h : record t s = .ok ((), s'))
    (hT : TP Tot s) (ht : cbelow s.fns.size t = true) :
    allOk C A s'.eff.toList = (allOk C A s.eff.toList && (okR (ev C A t) || !mayFail0 Tot t)) := by
  rcases record_ok h with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
  · rw [allOk_push, hm Tot hT ht]; simp
  · simp [hm Tot hT ht]

theorem ite_ok {n : Nat} {cx : Ctx} {t : CTy} {c a b : Expr} {s s' : St} {k : TT}
    (h : expr (n + 1) cx (.ite t c a b) s = .ok (k, s')) :
    ∃ cv s1 s2 va sa vb sb env, expr n cx c s = .ok (cv, s1) ∧ cv.ty = .bool ∧
      record cv.tm s1 = .ok ((), s2) ∧ expr n cx a { s2 with eff := #[] } = .ok (va, sa) ∧
      expr n cx b { sa with env := s2.env, eff := #[] } = .ok (vb, sb) ∧
      mergeEnv cv.tm sa.env sb.env s2.env sb = .ok (env, sb) ∧
      mkIte cv.tm va vb s' = .ok (k, s') ∧
      s' = { sb with env := env, eff := if sa.eff.isEmpty && sb.eff.isEmpty then s2.eff
        else s2.eff.push (.ite cv.tm (effTerm sa.eff) (effTerm sb.eff)) } := by
  simp only [expr, Bool.false_eq_true, ite_false] at h
  obtain ⟨cv, s1, h1, h2⟩ := bind_ok h
  obtain ⟨ct, s3, h3, h4⟩ := bind_ok h2
  obtain ⟨rfl, hct, rfl⟩ := asBool_ok h3
  obtain ⟨u, s2, h5, h6⟩ := bind_ok h4
  obtain ⟨sv, s4, h7, h8⟩ := bind_ok h6
  obtain ⟨rfl, rfl⟩ := get_ok h7
  obtain ⟨_, s5, h9, h10⟩ := bind_ok h8
  have := set_ok h9; subst this
  obtain ⟨va, sa, h11, h12⟩ := bind_ok h10
  obtain ⟨sa', s6, h13, h14⟩ := bind_ok h12
  obtain ⟨rfl, rfl⟩ := get_ok h13
  obtain ⟨_, s7, h15, h16⟩ := bind_ok h14
  have := set_ok h15; subst this
  obtain ⟨vb, sb, h17, h18⟩ := bind_ok h16
  obtain ⟨sb', s8, h19, h20⟩ := bind_ok h18
  obtain ⟨rfl, rfl⟩ := get_ok h19
  obtain ⟨env, s9, h21, h22⟩ := bind_ok h20
  obtain ⟨rfl, -⟩ := mergeEnv_ok h21
  obtain ⟨_, s10, h23, h24⟩ := bind_ok h22
  have := set_ok h23; subst this
  have hs' := (mkIte_ok h24).1
  subst hs'
  exact ⟨cv, _, _, va, _, vb, _, env, h1, hct, h5, h11, h17, h21, h24, rfl⟩

theorem pe_ite {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} {t : CTy} {c a b : Expr}
    (hc : fragE G c = true) (ha : fragE G a = true) (hb : fragE G b = true) :
    PE1 C Tot sf G (n + 1) cx (.ite t c a b) := by
  intro hP s s' k h
  obtain ⟨cv, s1, s2, va, sa, vb, sb, env, h1, hct, h3, h4, h5, hm, hk, hs'⟩ := ite_ok h
  obtain ⟨st1, nc1, gs1, out1⟩ := ih.e cx c hc hP s s1 cv h1
  obtain ⟨st4, nc4, gs4, out4⟩ := ih.e cx a ha hP _ sa va h4
  obtain ⟨st5, nc5, gs5, out5⟩ := ih.e cx b hb hP _ sb vb h5
  obtain ⟨-, hkty, hab, hksel, hknc, hkmf⟩ := mkIte_ok hk
  have hrec := record_ok h3
  obtain ⟨rf2, ru2, rd2, he2, rh2, rc2, rm2⟩ := record_fns h3
  have hk2 : keys s2 = keys s1 := by simp only [FromCoreSound.keys, rd2]
  have h2e : ∃ l, s2.eff.toList = s1.eff.toList ++ l := by
    rcases hrec with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨[cv.tm], by simp [Array.toList_push]⟩
    · exact ⟨[], by simp⟩
  have hE : ∀ (x : Tm), ∃ l, (if sa.eff.isEmpty && sb.eff.isEmpty then s2.eff
      else s2.eff.push x).toList = s2.eff.toList ++ l := by
    intro x; split
    · exact ⟨[], by simp⟩
    · exact ⟨[x], by simp [Array.toList_push]⟩
  have kf12 : KF s1 s2 := KF.of_eq rd2 rf2 ru2 rh2 rc2 rm2
  have kf2c : KF s2 { s2 with eff := #[] } := KF.of_eq rfl rfl rfl
  have kfa : KF sa { sa with env := s2.env, eff := #[] } := KF.of_eq rfl rfl rfl
  have kfb : KF sb s' := by subst hs'; exact KF.of_eq rfl rfl rfl
  have kfA : KF s2 sb := kf2c.trans (st4.kf.trans (kfa.trans st5.kf))
  have hst1 : Step s1 s' := by
    obtain ⟨l2, hl2⟩ := h2e
    obtain ⟨lE, hlE⟩ := hE (.ite cv.tm (effTerm sa.eff) (effTerm sb.eff))
    have kf := (kf12.trans (kfA.trans kfb))
    refine ⟨kf.dext, ⟨l2 ++ lE, ?_⟩, kf.fns⟩
    subst hs'; simp only []; rw [hlE, hl2]; simp
  have hst : Step s s' := st1.trans hst1
  have hT_of : TP Tot s' → TP Tot sb ∧ TP Tot sa ∧ TP Tot s2 ∧ TP Tot s1 := by
    intro hT
    have tb : TP Tot sb := TP.of_fp kfb.fns hT
    have ta : TP Tot sa := (TP.of_step st5 tb : TP Tot { sa with env := s2.env, eff := #[] })
    have t2 : TP Tot s2 := (TP.of_step st4 ta : TP Tot { s2 with eff := #[] })
    exact ⟨tb, ta, t2, TP.of_fp kf12.fns t2⟩
  have hgs : GS C Tot sf cx.prog s s' :=
    GS.transK st1.kf (kf12.trans (kfA.trans kfb)) gs1
      (GS.transK kf12 (kfA.trans kfb) (GS.of_eq ru2)
        (GS.transK kf2c (st4.kf.trans (kfa.trans (st5.kf.trans kfb))) (GS.of_eq rfl)
          (GS.transK st4.kf (kfa.trans (st5.kf.trans kfb)) gs4
            (GS.transK kfa (st5.kf.trans kfb) (GS.of_eq rfl)
              (GS.transK st5.kf kfb gs5 (by subst hs'; exact GS.of_eq rfl))))))
  have z1a : s1.fns.size ≤ sa.fns.size := by rw [← rf2]; exact st4.fns.size
  refine ⟨hst, fun hT hn => ?_, hgs, fun K A m ρ O hN hG hρ hok => ?_⟩
  · obtain ⟨tb, ta, t2, t1⟩ := hT_of hT
    obtain ⟨n1, hc1⟩ := nc1 t1 hn
    have n2 := record_nc h3 t1 n1 hc1
    obtain ⟨n4, ha4⟩ := nc4 ta (nc_clear n2)
    obtain ⟨n5, hb5⟩ := nc5 tb ⟨by rw [he2]; exact fun p hp => cb_mono z1a _ (n1.1 p hp), by simp, by simp, n4.2.2.2⟩
    have z1 : s1.fns.size ≤ sb.fns.size := by rw [← rf2]; exact kfA.fns.size
    have z2 : s2.fns.size ≤ sb.fns.size := kfA.fns.size
    have za : sa.fns.size ≤ sb.fns.size := st5.fns.size
    subst hs'
    obtain ⟨hE1, hE2⟩ := ite_effs_nc (N := sb.fns.size) (cb_mono z1 _ hc1)
      (fun t ht => cb_mono z2 _ (n2.2.1 t ht)) (fun t ht => cb_mono za _ (n4.2.1 t ht)) n5.2.1
      n2.2.2.1 n4.2.2.1 n5.2.2.1
    refine ⟨⟨mergeEnv_nc (cb_mono z1 _ hc1) (fun p hp => cb_mono za _ (n4.1 p hp)) n5.1
      (fun p hp => cb_mono z2 _ (n2.1 p hp)) hm, hE1, hE2, n5.2.2.2⟩, ?_⟩
    exact hknc _ (cb_mono z1 _ hc1) (cb_mono za _ ha4) hb5
  · obtain ⟨tb, ta, t2, t1⟩ := hT_of hG.q.tp
    obtain ⟨n1, hc1⟩ := nc1 t1 hN
    have n2 := record_nc h3 t1 n1 hc1
    cases m with
    | zero => exact trivial
    | succ m =>
      simp only [CoreSem.eval]
      have o1 := out1 K A m ρ O hN (hG.dn.sub (KF.refl s) (kf12.trans (kfA.trans kfb))) hρ hok
      cases he : CoreSem.eval m cx.prog ρ c with
      | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
      | trap =>
        rw [he] at o1
        simp only [Clever.Kernel.CoreSem.trap_bind]
        refine .inl ?_
        rcases o1 with o1 | ⟨o1, o2⟩
        · exact allOk_false_step hst1 o1
        · have h2 : allOk C A s2.eff.toList = false := by
            rw [allOk_record h3 t1 hc1, o2]; simp [okR_ev.2 o1]
          subst hs'
          obtain ⟨lE, hlE⟩ := hE (.ite cv.tm (effTerm sa.eff) (effTerm sb.eff))
          show allOk C A (if sa.eff.isEmpty && sb.eff.isEmpty then s2.eff
            else s2.eff.push (.ite cv.tm (effTerm sa.eff) (effTerm sb.eff))).toList = false
          rw [hlE, allOk_append, h2]; rfl
      | ok res =>
        obtain ⟨vc, ρ1⟩ := res
        rw [he] at o1
        obtain ⟨hok1, hrel1, henv1⟩ := o1
        simp only [Clever.Kernel.CoreSem.ok_bind]
        cases vc with
        | bool cb =>
          have hcb := (rel_bool.1 hrel1).2
          have hok2 : allOk C A s2.eff.toList = true := by
            rw [allOk_record h3 t1 hc1, hok1, okR_ok hcb]; rfl
          have henv2 : EnvRel C K A ρ1 s2.env := by rw [he2]; exact henv1
          have heffs := ite_effs hcb s2.eff sa.eff sb.eff
          -- the branch taken
          have branch : ∀ (e : Expr) (vx : TT) (sx s0 : St),
              (∀ K A m ρ O, NC Tot s0 → GP C Tot sf cx.prog O s0 sx K m → EnvRel C K A ρ s0.env →
                allOk C A s0.eff.toList = true → OutE C Tot K A (CoreSem.eval m cx.prog ρ e) sx vx) →
              NC Tot s0 → GP C Tot sf cx.prog O s0 sx K m → s0.env = s2.env → s0.eff = #[] →
              vx = (if cb then va else vb) → sx.env = (if cb then sa.env else sb.env) →
              sx.eff = (if cb then sa.eff else sb.eff) →
              OutE C Tot K A (do
                let (r, ρ2) ← CoreSem.eval m cx.prog ρ1 e
                pure (r, CoreSem.restore ρ1 ρ2)) s' k := by
            intro e vx sx s0 out n0 hKx he0 hf0 hvx hex hfx
            have hvt : (if cb = true then va.tm else vb.tm) = vx.tm := by rw [hvx]; cases cb <;> rfl
            have o := out K A m ρ1 O n0 hKx (by rw [he0]; exact henv2) (by rw [hf0]; rfl)
            cases hb : CoreSem.eval m cx.prog ρ1 e with
            | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
            | trap =>
              rw [hb] at o
              simp only [Clever.Kernel.CoreSem.trap_bind]
              rcases o with o | ⟨o, om⟩
              · refine .inl ?_
                subst hs'
                show allOk C A (if sa.eff.isEmpty && sb.eff.isEmpty then s2.eff
                  else s2.eff.push (.ite cv.tm (effTerm sa.eff) (effTerm sb.eff))).toList = false
                rw [heffs, hok2, ← hfx, o]; rfl
              · refine .inr ⟨?_, hkmf Tot cb (by rw [hvt]; exact om)⟩
                rw [hksel C A cb hcb, hvt]; exact o
            | ok res2 =>
              obtain ⟨r2, ρ2⟩ := res2
              rw [hb] at o
              obtain ⟨hok3, hrel3, henv3⟩ := o
              simp only [Clever.Kernel.CoreSem.ok_bind]
              refine ⟨?_, ⟨by rw [hksel C A cb hcb, hvt]; exact hrel3.1, ?_⟩, ?_⟩
              · subst hs'
                show allOk C A (if sa.eff.isEmpty && sb.eff.isEmpty then s2.eff
                  else s2.eff.push (.ite cv.tm (effTerm sa.eff) (effTerm sb.eff))).toList = true
                rw [heffs, hok2, ← hfx, hok3]; rfl
              · have : k.ty = vx.ty := by rw [hvx, hkty]; cases cb <;> simp [hab]
                rw [this]; exact hrel3.2
              · subst hs'
                exact EnvRel.merge henv2 (by rw [← hex]; exact henv3) hm hcb
          cases cb with
          | true =>
            exact branch a va sa _ out4 (nc_clear n2)
              (hG.dn.sub (st1.kf.trans (kf12.trans kf2c)) (kfa.trans (st5.kf.trans kfb))) rfl rfl rfl rfl rfl
          | false =>
            exact branch b vb sb _ out5 ⟨by rw [he2]; exact fun p hp => cb_mono z1a _ (n1.1 p hp), by simp, by simp,
                st4.fns.hw n2.2.2.2⟩
              (hG.dn.sub (st1.kf.trans (kf12.trans (kf2c.trans (st4.kf.trans kfa)))) kfb) rfl rfl rfl
              rfl rfl
        | _ => trivial

/-! ## Statements and blocks -/

theorem EnvRel.set {K : List CTy} {A : Env} {ρ : VEnv} {env : List (String × TT)} {x : String}
    {v : DV} {k : TT} (h : EnvRel C K A ρ env) (hv : Rel C K A v k) :
    EnvRel C K A (CoreSem.setVar ρ x v) ((x, k) :: env.filter (·.1 != x)) := by
  intro y
  have := h y
  simp only [CoreSem.setVar, lookup_set]
  by_cases hy : y = x
  · simp [hy, hv]
  · simpa [hy] using this

theorem EnvRel.restore {K : List CTy} {A : Env} {ρs ρ : VEnv} {envs env : List (String × TT)}
    (hs : EnvRel C K A ρs envs) (h : EnvRel C K A ρ env) :
    EnvRel C K A (CoreSem.restore ρs ρ) (envs.map fun (p : String × TT) => (p.1, (env.lookup p.1).getD p.2)) := by
  intro y
  have h1 := hs y
  have h2 := h y
  rw [restoreT_lookup, restoreV_lookup]
  revert h1 h2
  cases ρs.lookup y <;> cases envs.lookup y <;> cases ρ.lookup y <;> cases env.lookup y <;>
    simp

/-- A value bound to a local: recorded, then bound. -/
theorem out_bind {K : List CTy} {A : Env} {r : R (DV × VEnv)} {s1 s2 s3 : St} {v : TT} {x : String}
    (ho : OutE C Tot K A r s1 v) (hrec : record v.tm s1 = .ok ((), s2)) (hb : bindVar x v s2 = .ok ((), s3))
    (hT : TP Tot s1) (hc : cbelow s1.fns.size v.tm = true) :
    OutS C K A (do let (dv, ρ1) ← r; pure (CoreSem.setVar ρ1 x dv)) s3 := by
  have hs3 := bindVar_ok hb
  subst hs3
  cases r with
  | err => trivial
  | trap =>
    show allOk C A s2.eff.toList = false
    rw [allOk_record hrec hT hc]
    rcases ho with ho | ⟨ho, hm⟩
    · rw [ho]; rfl
    · rw [hm, okR_ev.2 ho]; simp
  | ok res =>
    obtain ⟨dv, ρ1⟩ := res
    obtain ⟨hok, hrel, henv⟩ := ho
    refine ⟨?_, ?_⟩
    · show allOk C A s2.eff.toList = true
      rw [allOk_record hrec hT hc, hok, okR_ok hrel.1]; rfl
    · show EnvRel C K A (CoreSem.setVar ρ1 x dv) ((x, v) :: s2.env.filter (·.1 != x))
      have : s2.env = s1.env := by rcases record_ok hrec with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
      rw [this]; exact henv.set hrel

/-- An expression evaluated for its effects. -/
theorem out_record {K : List CTy} {A : Env} {r : R (DV × VEnv)} {s1 s2 : St} {v : TT}
    (ho : OutE C Tot K A r s1 v) (hrec : record v.tm s1 = .ok ((), s2)) (hT : TP Tot s1)
    (hc : cbelow s1.fns.size v.tm = true) :
    OutS C K A (do let (_, ρ1) ← r; pure ρ1) s2 := by
  cases r with
  | err => trivial
  | trap =>
    show allOk C A s2.eff.toList = false
    rw [allOk_record hrec hT hc]
    rcases ho with ho | ⟨ho, hm⟩
    · rw [ho]; rfl
    · rw [hm, okR_ev.2 ho]; simp
  | ok res =>
    obtain ⟨dv, ρ1⟩ := res
    obtain ⟨hok, hrel, henv⟩ := ho
    refine ⟨?_, ?_⟩
    · show allOk C A s2.eff.toList = true
      rw [allOk_record hrec hT hc, hok, okR_ok hrel.1]; rfl
    · show EnvRel C K A ρ1 s2.env
      have : s2.env = s1.env := by rcases record_ok hrec with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
      rw [this]; exact henv

theorem record_step {t : Tm} {s s' : St} (h : record t s = .ok ((), s')) : Step s s' := by
  rcases record_ok h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact ⟨DExt.refl _, ⟨[t], by simp [Array.toList_push]⟩, FP.of_eq rfl rfl⟩
  · exact Step.refl _

theorem bindVar_step {x : String} {v : TT} {s s' : St} (h : bindVar x v s = .ok ((), s')) : Step s s' := by
  rw [bindVar_ok h]; exact ⟨DExt.refl _, ⟨[], by simp⟩, FP.of_eq rfl rfl⟩

theorem record_gs {p : Program} {t : Tm} {s s' : St} (h : record t s = .ok ((), s')) :
    GS C Tot sf p s s' := GS.of_eq (record_fns h).2.1

theorem bindVar_gs {p : Program} {x : String} {v : TT} {s s' : St} (h : bindVar x v s = .ok ((), s')) :
    GS C Tot sf p s s' := by rw [bindVar_ok h]; exact GS.of_eq rfl

theorem bindVar_nc {x : String} {v : TT} {s s' : St} (h : bindVar x v s = .ok ((), s')) (hn : NC Tot s)
    (hv : cbelow s.fns.size v.tm = true) : NC Tot s' := by
  rw [bindVar_ok h]
  refine ⟨fun p hp => ?_, hn.2⟩
  simp only [List.mem_cons, List.mem_filter] at hp
  rcases hp with rfl | ⟨hp, -⟩
  · exact hv
  · exact hn.1 p hp

/-- `val x = e`, `x = e` (a local): the value recorded and bound. -/
theorem ps_bind_gen {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} {st : Stmt} {x : String} {init : Expr}
    (hf : fragE G init = true)
    (hex : ∀ m ρ, CoreSem.exec (m + 1) cx.prog ρ st =
      (do let (v, ρ1) ← CoreSem.eval m cx.prog ρ init; pure (CoreSem.setVar ρ1 x v)))
    (htr : ∀ s s', stmt (n + 1) cx st s = .ok ((), s') → ∃ v s1 s2,
      expr n cx init s = .ok (v, s1) ∧ record v.tm s1 = .ok ((), s2) ∧ bindVar x v s2 = .ok ((), s')) :
    PS1 C Tot sf G (n + 1) cx st := by
  intro hP s s' u h
  obtain ⟨v, s1, s2, h1, h2, h3⟩ := htr s s' h
  obtain ⟨st1, nc1, gs1, out1⟩ := ih.e cx init hf hP s s1 v h1
  have st2 := record_step h2
  have st3 := bindVar_step h3
  refine ⟨st1.trans (st2.trans st3), fun hT hn => ?_,
    GS.trans st1 (st2.trans st3) gs1 (GS.trans st2 st3 (record_gs h2) (bindVar_gs h3)),
    fun K A m ρ O hN hG hρ hok => ?_⟩
  · have t1 := TP.of_step (st2.trans st3) hT
    obtain ⟨n1, hc⟩ := nc1 t1 hn
    exact bindVar_nc h3 (record_nc h2 t1 n1 hc) (by rw [(record_fns h2).1]; exact hc)
  · cases m with
    | zero => trivial
    | succ m =>
      rw [hex]
      have t1 := TP.of_step (st2.trans st3) hG.q.tp
      exact out_bind (out1 K A m ρ O hN (hG.dn.l (st2.trans st3)) hρ hok) h2 h3 t1 (nc1 t1 hN).2

theorem ps_let {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} {pos : Pos} {x : String} {t : CTy} {mu : Bool}
    {init : Expr} (hf : fragE G init = true) : PS1 C Tot sf G (n + 1) cx (.let pos x t mu init) :=
  ps_bind_gen ih hf (fun _ _ => rfl) (fun s s' h => by
    simp only [stmt] at h
    obtain ⟨v, s1, h1, h2⟩ := bind_ok h
    obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
    exact ⟨v, s1, s2, h1, h3, h4⟩)

theorem ps_assign {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} {pos : Pos} {t : CTy} {x : String}
    {mode : BorrowMode} {e : Expr} (hf : fragE G e = true) :
    PS1 C Tot sf G (n + 1) cx (.assign pos (.var t x mode) e) :=
  ps_bind_gen ih hf (fun _ _ => rfl) (fun s s' h => by
    simp only [stmt] at h
    obtain ⟨v, s1, h1, h2⟩ := bind_ok h
    cases n with
    | zero => simp only [assignPlace] at h2; exact absurd h2 tooDeep_ne
    | succ n =>
      simp only [assignPlace] at h2
      obtain ⟨_, s2, h3, h4⟩ := bind_ok h2
      exact ⟨v, s1, s2, h1, h3, h4⟩)

theorem ps_expr {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} {pos : Pos} {e : Expr} (hf : fragE G e = true) :
    PS1 C Tot sf G (n + 1) cx (.expr pos e) := by
  intro hP s s' u h
  simp only [stmt] at h
  obtain ⟨v, s1, h1, h2⟩ := bind_ok h
  obtain ⟨st1, nc1, gs1, out1⟩ := ih.e cx e hf hP s s1 v h1
  have st2 := record_step h2
  refine ⟨st1.trans st2, fun hT hn => ?_, GS.trans st1 st2 gs1 (record_gs h2),
    fun K A m ρ O hN hG hρ hok => ?_⟩
  · have t1 := TP.of_step st2 hT
    obtain ⟨n1, hc⟩ := nc1 t1 hn; exact record_nc h2 t1 n1 hc
  · cases m with
    | zero => trivial
    | succ m =>
      simp only [CoreSem.exec]
      have t1 := TP.of_step st2 hG.q.tp
      exact out_record (out1 K A m ρ O hN (hG.dn.l st2) hρ hok) h2 t1 (nc1 t1 hN).2

/-- The statements of a block, in order. -/
theorem pe_stmts {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} (hP : FragG cx.prog G) : ∀ (ss : List Stmt), fragSs G ss = true →
    ∀ (s s' : St) (u : PUnit), (forIn ss PUnit.unit (fun st _ => do
      stmt n cx st
      pure (ForInStep.yield PUnit.unit)) : M PUnit) s = .ok (u, s') →
    Step s s' ∧ (TP Tot s' → NC Tot s → NC Tot s') ∧ GS C Tot sf cx.prog s s' ∧
    ∀ K A m ρ O, NC Tot s → GP C Tot sf cx.prog O s s' K m → EnvRel C K A ρ s.env →
      allOk C A s.eff.toList = true → OutS C K A (CoreSem.execs m cx.prog ρ ss) s' := by
  intro ss
  induction ss with
  | nil =>
    intro _ s s' u h
    simp only [List.forIn_nil] at h
    obtain ⟨-, rfl⟩ := pure_ok h
    refine ⟨Step.refl _, fun _ h => h, GS.refl _, fun K A m ρ O hN hG hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m => exact ⟨hok, hρ⟩
  | cons st ss ihs =>
    intro hf s s' u h
    simp only [fragSs, Bool.and_eq_true] at hf
    simp only [List.forIn_cons] at h
    obtain ⟨r, s1, h1, h2⟩ := bind_ok h
    obtain ⟨_, s0, h3, h4⟩ := bind_ok h1
    obtain ⟨rfl, rfl⟩ := pure_ok h4
    obtain ⟨st1, nc1, gs1, out1⟩ := ih.s cx st hf.1 hP s _ _ h3
    obtain ⟨st2, nc2, gs2, out2⟩ := ihs hf.2 _ s' u h2
    refine ⟨st1.trans st2, fun hT hn => nc2 hT (nc1 (TP.of_step st2 hT) hn), GS.trans st1 st2 gs1 gs2,
      fun K A m ρ O hN hG hρ hok => ?_⟩
    cases m with
    | zero => trivial
    | succ m =>
      simp only [CoreSem.execs]
      have o1 := out1 K A m ρ O hN (hG.dn.l st2) hρ hok
      cases he : CoreSem.exec m cx.prog ρ st with
      | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
      | trap =>
        rw [he] at o1
        simp only [Clever.Kernel.CoreSem.trap_bind]
        exact allOk_false_step st2 o1
      | ok ρ1 =>
        rw [he] at o1
        obtain ⟨hok1, henv1⟩ := o1
        simp only [Clever.Kernel.CoreSem.ok_bind]
        exact out2 K A m ρ1 O (nc1 (TP.of_step st2 hG.q.tp) hN) (hG.dn.r st1) henv1 hok1

theorem pe_block {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} {t : CTy} {ss : List Stmt} {res : Expr}
    (hs : fragSs G ss = true) (hr : fragE G res = true) : PE1 C Tot sf G (n + 1) cx (.block t ss res) := by
  intro hP s s' k h
  simp only [expr, Bool.false_eq_true, ite_false] at h
  obtain ⟨saved, s0, h0, h1⟩ := bind_ok h
  obtain ⟨hsv, hs0⟩ := get_ok h0
  rw [hsv, hs0] at h1
  obtain ⟨_, s1, h2, h3⟩ := bind_ok h1
  obtain ⟨v, s2, h4, h5⟩ := bind_ok h3
  obtain ⟨_, s3, h6, h7⟩ := bind_ok h5
  have hs3 := modify_ok h6
  obtain ⟨hk, hs'⟩ := pure_ok h7
  rw [hk, hs']
  obtain ⟨st1, nc1, gs1, out1⟩ := pe_stmts ih hP ss hs _ s1 _ h2
  obtain ⟨st2, nc2, gs2, out2⟩ := ih.e cx res hr hP s1 s2 v h4
  have st3 : Step s2 s3 := by rw [hs3]; exact ⟨DExt.refl _, ⟨[], by simp⟩, FP.of_eq rfl rfl⟩
  have gs3 : GS C Tot sf cx.prog s2 s3 := by rw [hs3]; exact GS.of_eq rfl
  refine ⟨st1.trans (st2.trans st3), fun hT hn => ?_, GS.trans st1 (st2.trans st3) gs1 (GS.trans st2 st3 gs2 gs3),
    fun K A m ρ O hN hG hρ hok => ?_⟩
  · have t2 : TP Tot s2 := TP.of_step st3 hT
    obtain ⟨n2, hc⟩ := nc2 t2 (nc1 (TP.of_step st2 t2) hn)
    have z : s.fns.size ≤ s3.fns.size := (st1.trans (st2.trans st3)).fns.size
    have e3 : s3.fns = s2.fns := by rw [hs3]
    refine ⟨⟨fun p hp => ?_, by rw [hs3]; exact n2.2⟩, by rw [e3]; exact hc⟩
    rw [hs3] at hp
    simp only [List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    cases hl : s2.env.lookup q.1 with
    | none => simpa [hl, ← e3] using cb_mono z _ (hn.1 q hq)
    | some w => simpa [hl, ← e3] using n2.1 _ (mem_of_lookup hl)
  · cases m with
    | zero => trivial
    | succ m =>
      simp only [CoreSem.eval]
      have o1 := out1 K A m ρ O hN (hG.dn.l (st2.trans st3)) hρ hok
      cases he : CoreSem.execs m cx.prog ρ ss with
      | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
      | trap =>
        rw [he] at o1
        simp only [Clever.Kernel.CoreSem.trap_bind]
        exact .inl (allOk_false_step (st2.trans st3) o1)
      | ok ρ1 =>
        rw [he] at o1
        obtain ⟨hok1, henv1⟩ := o1
        simp only [Clever.Kernel.CoreSem.ok_bind]
        have o2 := out2 K A m ρ1 O (nc1 (TP.of_step (st2.trans st3) hG.q.tp) hN)
          ((hG.dn.r st1).l st3) henv1 hok1
        cases he2 : CoreSem.eval m cx.prog ρ1 res with
        | err => simp only [Clever.Kernel.CoreSem.err_bind]; trivial
        | trap =>
          rw [he2] at o2
          simp only [Clever.Kernel.CoreSem.trap_bind]
          rcases o2 with o2 | o2
          · exact .inl (by rw [hs3]; exact o2)
          · exact .inr o2
        | ok res2 =>
          obtain ⟨v2, ρ2⟩ := res2
          rw [he2] at o2
          obtain ⟨hok2, hrel2, henv2⟩ := o2
          simp only [Clever.Kernel.CoreSem.ok_bind]
          exact ⟨by rw [hs3]; exact hok2, hrel2, by rw [hs3]; exact EnvRel.restore hρ henv2⟩

/-! ## `when` -/

theorem ev_isTag {A : Env} {sc : Tm} {d k : Nat} {X : Val} (h : ev C A sc = .ok (.tag d k X)) (j : Nat) :
    ev C A (.op1 (.isTag j) sc) = .ok (.bool (k == j)) := by
  simp only [ev, denWith] at h ⊢; rw [h]; rfl

theorem ev_foldl_bor {A : Env} : ∀ (cs : List Tm) (c : Tm) (b : Bool), ev C A c = .ok (.bool b) →
    (∀ x ∈ cs, ∃ bx, ev C A x = .ok (.bool bx)) →
    ∃ b', ev C A (cs.foldl Tm.bor c) = .ok (.bool b') ∧ (b' = true ↔ b = true ∨ ∃ x ∈ cs, ev C A x = .ok (.bool true))
  | [], c, b, hc, _ => ⟨b, hc, by simp⟩
  | x :: cs, c, b, hc, hx => by
    obtain ⟨bx, hbx⟩ := hx x List.mem_cons_self
    have hb : ev C A (Tm.bor c x) = .ok (.bool (b || bx)) := by
      simp only [ev, Tm.bor, denWith] at hc hbx ⊢; rw [hc]
      cases b <;> simp only [Res.bind, Res.sel] <;> simp [Tm.tt, denWith, hbx]
    obtain ⟨b', h1, h2⟩ := ev_foldl_bor cs _ _ hb (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    refine ⟨b', h1, ?_⟩
    rw [h2]
    constructor
    · rintro (h | ⟨y, hy, hy'⟩)
      · simp only [Bool.or_eq_true] at h
        rcases h with h | h
        · exact .inl h
        · exact .inr ⟨x, List.mem_cons_self, by rw [hbx, h]⟩
      · exact .inr ⟨y, List.mem_cons_of_mem _ hy, hy'⟩
    · rintro (h | ⟨y, hy, hy'⟩)
      · exact .inl (by simp [h])
      · simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · rw [hbx] at hy'; cases hy'; exact .inl (by simp)
        · exact .inr ⟨y, hy, hy'⟩

/-- An arm's condition: the scrutinee is one of its variants. -/
theorem ev_armCond {A : Env} {sc : Tm} {d k : Nat} {X : Val} (h : ev C A sc = .ok (.tag d k X))
    (vs : List Nat) : ev C A (armCond vs sc) = .ok (.bool (vs.contains k)) := by
  unfold armCond
  cases vs with
  | nil => rfl
  | cons v vs =>
    simp only [List.map_cons]
    obtain ⟨b', h1, h2⟩ := ev_foldl_bor (vs.map fun j => Tm.op1 (.isTag j) sc) _ _ (ev_isTag h v)
      (fun x hx => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
        exact ⟨_, ev_isTag h j⟩)
    rw [h1]
    have hex : (∃ x ∈ vs.map (fun j => Tm.op1 (.isTag j) sc), ev C A x = .ok (.bool true)) ↔
        k ∈ vs := by
      constructor
      · rintro ⟨x, hx, hev⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        rw [ev_isTag h j] at hev
        simp only [Res.ok.injEq, Val.bool.injEq, beq_iff_eq] at hev
        subst hev; exact hj
      · intro hk
        exact ⟨_, List.mem_map.2 ⟨k, hk, rfl⟩, by rw [ev_isTag h k]; simp⟩
    have hc : ((k == v) = true ∨ ∃ x ∈ vs.map (fun j => Tm.op1 (.isTag j) sc),
        ev C A x = .ok (.bool true)) ↔ k = v ∨ k ∈ vs := by
      rw [hex, beq_iff_eq]
    congr 2
    rw [Bool.eq_iff_iff, h2, hc]
    simp [List.contains_cons, List.elem_iff]

theorem armCond_nc {N : Nat} {sc : Tm} (h : cbelow N sc = true) (vs : List Nat) :
    cbelow N (armCond vs sc) = true := by
  unfold armCond
  cases vs with
  | nil => rfl
  | cons v vs =>
    simp only [List.map_cons]
    suffices ∀ (cs : List Nat) (c : Tm), cbelow N c = true →
        cbelow N ((cs.map fun j => Tm.op1 (.isTag j) sc).foldl Tm.bor c) = true from
      this vs _ (by simp [cbelow, h])
    intro cs
    induction cs with
    | nil => intro c hc; exact hc
    | cons j cs ih =>
      intro c hc
      simp only [List.map_cons, List.foldl_cons]
      exact ih _ (by simp [Tm.bor, cbelow, hc, h, Tm.tt])

theorem restore_idem (ρ1 ρ2 : VEnv) (x : String) :
    (CoreSem.restore ρ1 (CoreSem.restore ρ1 ρ2)).lookup x = (CoreSem.restore ρ1 ρ2).lookup x := by
  simp only [restoreV_lookup]; cases ρ1.lookup x <;> simp

/-- An arm of a `when` and its translation: from the locals before the `when` and no effects,
within the step `sBeg .. sEnd` of all the arms. -/
def ArmRel (G : String → Bool) (n : Nat) (cx : Ctx) (sc : Tm) (saved : List (String × TT)) (sBeg sEnd : St) :
    CaseArm → Tm × TT × List (String × TT) × Array Tm → Prop
  | .mk vs body, (cond, v, envA, effA) =>
    cond = armCond vs sc ∧ fragE G body = true ∧ ∃ s0 s1, s0.env = saved ∧ s0.eff = #[] ∧
      expr n cx body s0 = .ok (v, s1) ∧ envA = s1.env ∧ effA = s1.eff ∧ KF sBeg s0 ∧ KF s1 sEnd

theorem Forall2.imp {α β} {r r' : α → β → Prop} (h : ∀ a b, r a b → r' a b) :
    ∀ {xs : List α} {ys : List β}, Forall2 r xs ys → Forall2 r' xs ys
  | [], [], _ => trivial
  | _ :: _, _ :: _, hh => ⟨h _ _ hh.1, Forall2.imp h hh.2⟩
  | [], _ :: _, hh | _ :: _, [], hh => hh.elim

theorem ArmRel.widen {n : Nat} {cx : Ctx} {sc : Tm} {saved : List (String × TT)} {s s1 s' : St}
    (hk : KF s s1) : ∀ a e, ArmRel G n cx sc saved s1 s' a e → ArmRel G n cx sc saved s s' a e
  | .mk vs body, (cond, v, envA, effA), ⟨h1, h2, s0, s2, h3, h4, h5, h6, h7, h8, h9⟩ =>
    ⟨h1, h2, s0, s2, h3, h4, h5, h6, h7, hk.trans h8, h9⟩

/-- The terms of a translated arm call only functions below `N`, and its effects may fail. -/
def EntryNC (Tot : Nat → Bool) (N : Nat) (e : Tm × TT × List (String × TT) × Array Tm) : Prop :=
  cbelow N e.1 = true ∧ cbelow N e.2.1.tm = true ∧ (∀ p ∈ e.2.2.1, cbelow N p.2.tm = true) ∧
    (∀ t ∈ e.2.2.2.toList, cbelow N t = true) ∧ (∀ t ∈ e.2.2.2.toList, mayFail0 Tot t = true)

theorem EntryNC.mono {N N' : Nat} (hz : N ≤ N') {e : Tm × TT × List (String × TT) × Array Tm}
    (h : EntryNC Tot N e) : EntryNC Tot N' e :=
  ⟨cb_mono hz _ h.1, cb_mono hz _ h.2.1, fun p hp => cb_mono hz _ (h.2.2.1 p hp),
   fun t ht => cb_mono hz _ (h.2.2.2.1 t ht), h.2.2.2.2⟩

theorem armsE_ok {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} (hP : FragG cx.prog G) {sc : Tm} {saved : List (String × TT)} :
    ∀ (arms : List CaseArm), fragArms G arms = true → ∀ (s s' : St) out,
    armsE (expr n cx) sc saved arms s = .ok (out, s') →
    KF s s' ∧ GS C Tot sf cx.prog s s' ∧
    (TP Tot s' → (∀ p ∈ saved, cbelow s.fns.size p.2.tm = true) → cbelow s.fns.size sc = true →
      (∀ e ∈ s.helpers, e.2 < s.fns.size) →
      ∀ e ∈ out, EntryNC Tot s'.fns.size e) ∧
    Forall2 (ArmRel G n cx sc saved s s') arms out := by
  intro arms
  induction arms with
  | nil =>
    intro _ s s' out h
    simp only [armsE] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨KF.refl _, GS.refl _, fun _ _ _ _ => by simp, trivial⟩
  | cons arm rest ihr =>
    intro hf s s' out h
    obtain ⟨vs, body⟩ := arm
    simp only [fragArms, Bool.and_eq_true] at hf
    simp only [armsE] at h
    obtain ⟨_, s0, h1, h2⟩ := bind_ok h
    have hs0 := modify_ok h1
    obtain ⟨v, s1, h3, h4⟩ := bind_ok h2
    obtain ⟨st, s2, h5, h6⟩ := bind_ok h4
    obtain ⟨hst, hs2⟩ := get_ok h5
    subst hst hs2
    obtain ⟨r, s3, h7, h8⟩ := bind_ok h6
    obtain ⟨rfl, rfl⟩ := pure_ok h8
    obtain ⟨stb, ncb, gsb, -⟩ := ih.e cx body hf.1 hP s0 _ v h3
    obtain ⟨kfr, gsr, ncr, rr⟩ := ihr hf.2 _ _ r h7
    have kf0 : KF s s0 := by rw [hs0]; exact KF.of_eq rfl rfl rfl
    refine ⟨kf0.trans (stb.kf.trans kfr),
      GS.transK kf0 (stb.kf.trans kfr) (by rw [hs0]; exact GS.of_eq rfl) (GS.transK stb.kf kfr gsb gsr),
      fun hT hsv hsc hhw e he => ?_, ⟨rfl, hf.1, s0, _, by rw [hs0], by rw [hs0], h3, rfl, rfl, kf0, kfr⟩,
      Forall2.imp (ArmRel.widen (kf0.trans stb.kf)) rr⟩
    have z0 : s.fns.size ≤ s0.fns.size := kf0.fns.size
    have z1 := stb.fns.size
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · have t1 := TP.of_fp kfr.fns hT
      obtain ⟨n1, hv⟩ := ncb t1 ⟨by rw [hs0]; exact fun p hp => cb_mono (by rw [← hs0]; exact z0) _ (hsv p hp),
        by rw [hs0]; simp, by rw [hs0]; simp, kf0.fns.hw hhw⟩
      exact EntryNC.mono kfr.fns.size
        ⟨armCond_nc (cb_mono (Nat.le_trans z0 z1) _ hsc) vs, hv, n1.1, n1.2.1, n1.2.2.1⟩
    · exact ncr hT (fun p hp => cb_mono (Nat.le_trans z0 z1) _ (hsv p hp))
        (cb_mono (Nat.le_trans z0 z1) _ hsc) ((kf0.trans stb.kf).fns.hw hhw) e he

theorem foldArms_syn {saved : List (String × TT)} : ∀ (out : List (Tm × TT × List (String × TT) × Array Tm))
    (last : TT × List (String × TT) × Tm × Bool) (s s' : St) (r : TT × List (String × TT) × Tm × Bool),
    foldArms saved out last s = .ok (r, s') →
    s' = s ∧ r.1.ty = last.1.ty ∧
    (∀ N, (∀ e ∈ out, EntryNC Tot N e) → cbelow N last.1.tm = true →
      (∀ p ∈ last.2.1, cbelow N p.2.tm = true) →
      cbelow N last.2.2.1 = true → (∀ p ∈ saved, cbelow N p.2.tm = true) →
      cbelow N r.1.tm = true ∧ (∀ p ∈ r.2.1, cbelow N p.2.tm = true) ∧ cbelow N r.2.2.1 = true) ∧
    ((∀ e ∈ out, ∀ t ∈ e.2.2.2.toList, mayFail0 Tot t = true) → (last.2.2.2 = true → mayFail0 Tot last.2.2.1 = true) →
      r.2.2.2 = true → mayFail0 Tot r.2.2.1 = true) := by
  intro out
  induction out with
  | nil =>
    intro last s s' r h
    simp only [foldArms] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact ⟨rfl, rfl, fun _ _ h1 h2 h3 _ => ⟨h1, h2, h3⟩, fun _ h => h⟩
  | cons e rest ih =>
    intro last s s' r h
    obtain ⟨cond, v, envA, effA⟩ := e
    simp only [foldArms] at h
    obtain ⟨q, s1, h1, h2⟩ := bind_ok h
    obtain ⟨res, envR, effR, any⟩ := q
    obtain ⟨rfl, hty, hnc, hmf⟩ := ih last s s1 _ h1
    simp only at h2
    obtain ⟨res', s2, h3, h4⟩ := bind_ok h2
    obtain ⟨rfl, hk1, hk2, -, hknc, -⟩ := mkIte_ok h3
    obtain ⟨envR', s3, h5, h6⟩ := bind_ok h4
    have hm := h5
    obtain ⟨rfl, -⟩ := mergeEnv_ok h5
    obtain ⟨rfl, rfl⟩ := pure_ok h6
    refine ⟨rfl, by rw [hk1, hk2]; exact hty, fun N hout h1 h2 h3 hsv => ?_, fun hout h1 h2 => ?_⟩
    · obtain ⟨c1, c2, c3, c4, c5⟩ := hout _ List.mem_cons_self
      obtain ⟨r1, r2, r3⟩ := hnc N (fun e he => hout e (List.mem_cons_of_mem _ he)) h1 h2 h3 hsv
      refine ⟨hknc N c1 c2 r1, mergeEnv_nc c1 c3 r2 hsv hm, ?_⟩
      simp [cbelow, c1, effTerm_cb c4, r3]
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Array.isEmpty_iff] at h2
      simp only [mayFail0, mayFailT, Bool.or_eq_true]
      rcases h2 with h2 | h2
      · exact .inr (hmf (fun e he => hout e (List.mem_cons_of_mem _ he)) h1 h2)
      · refine .inl (.inr ?_)
        have hne : effA ≠ #[] := by simpa using h2
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil effA.toList (by simpa using hne)
        have := mayFail0_seqs (Tot := Tot) effA.toList Tm.tt
        simp only [effTerm, mayFail0] at this ⊢; rw [this]
        simp only [Bool.or_eq_true, List.any_eq_true]
        exact .inl ⟨x, hx, hout _ List.mem_cons_self x hx⟩

/-- A `when` once its scrutinee is a value, and its fold's terms: the outcome of the branch
taken, its value the fold's term, its effects the fold's effect term (`okR`), its locals the
fold's locals (restored to the scope before the `when`). -/
def OutW (C : Nat → Val → Res) (Tot : Nat → Bool) (K : List CTy) (A : Env) (ρ1 : VEnv) (w : R (DV × VEnv))
    (r : TT × List (String × TT) × Tm × Bool) : Prop :=
  match w with
  | .ok (v, ρ') => okR (ev C A r.2.2.1) = true ∧ Rel C K A v r.1 ∧
      ∃ ρ'', EnvRel C K A ρ'' r.2.1 ∧ ∀ x, (CoreSem.restore ρ1 ρ'').lookup x = ρ'.lookup x
  | .trap => (ev C A r.2.2.1 = .trap ∧ r.2.2.2 = true) ∨ (ev C A r.1.tm = .trap ∧ mayFail0 Tot r.1.tm = true)
  | .err => True

/-- An arm's body evaluated, its declared locals going out of scope. -/
def armE (m : Nat) (p : Program) (ρ1 : VEnv) (body : Expr) : R (DV × VEnv) := do
  let (r, ρ2) ← CoreSem.eval m p ρ1 body
  pure (r, CoreSem.restore ρ1 ρ2)

/-- What Core does after the scrutinee: the first arm matching variant `k`, or `wd`. -/
def armW (m : Nat) (p : Program) (ρ1 : VEnv) (k : Nat) (wd : R (DV × VEnv)) (arms : List CaseArm) :
    R (DV × VEnv) :=
  match CoreSem.pick arms k with
  | some body => armE m p ρ1 body
  | none => wd

theorem cases_suffix {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} (hP : FragG cx.prog G) {sv : Tm} {saved : List (String × TT)}
    {sBeg sEnd : St} {K : List CTy} {A : Env} {m : Nat} {ρ1 : VEnv} {d k : Nat} {X : Val} {O : List Nat}
    {wd : R (DV × VEnv)} {last : TT × List (String × TT) × Tm × Bool}
    (hsaved : ∀ p ∈ saved, cbelow sBeg.fns.size p.2.tm = true) (hG : GP C Tot sf cx.prog O sBeg sEnd K m)
    (hρ : EnvRel C K A ρ1 saved)
    (hsv : ev C A sv = .ok (.tag d k X))
    (hlast : OutW C Tot K A ρ1 wd last) (hlast2 : last.2.2.2 = false → okR (ev C A last.2.2.1) = true) :
    ∀ (arms : List CaseArm) (out : List (Tm × TT × List (String × TT) × Array Tm)),
    Forall2 (ArmRel G n cx sv saved sBeg sEnd) arms out → ∀ (s s' : St) r,
    foldArms saved out last s = .ok (r, s') →
    OutW C Tot K A ρ1 (armW m cx.prog ρ1 k wd arms) r ∧ (r.2.2.2 = false → okR (ev C A r.2.2.1) = true) ∧
    (arms ≠ [] → ∀ v ρ', armW m cx.prog ρ1 k wd arms = .ok (v, ρ') → EnvRel C K A ρ' r.2.1) := by
  intro arms
  induction arms with
  | nil =>
    intro out hf s s' r h
    cases out with
    | nil =>
      simp only [foldArms] at h
      obtain ⟨rfl, rfl⟩ := pure_ok h
      exact ⟨hlast, hlast2, fun h => absurd rfl h⟩
    | cons _ _ => exact hf.elim
  | cons arm arms' ihA =>
    intro out hf s s' r h
    cases out with
    | nil => exact hf.elim
    | cons e out' =>
      obtain ⟨vs, body⟩ := arm
      obtain ⟨cond, v, envA, effA⟩ := e
      obtain ⟨⟨hcond, hfb, s0, s1, hs0e, hs0f, hexpr, rfl, rfl, hk0, hk1⟩, hrest⟩ := hf
      simp only [foldArms] at h
      obtain ⟨q, sq, h1, h2⟩ := bind_ok h
      obtain ⟨res, envR, effR, any⟩ := q
      obtain ⟨ow, ow2, ows⟩ := ihA out' hrest s sq _ h1
      simp only at h2
      obtain ⟨res', s2, h3, h4⟩ := bind_ok h2
      obtain ⟨-, hkty, hab, hksel, -, hkmf⟩ := mkIte_ok h3
      obtain ⟨envR', s3, h5, h6⟩ := bind_ok h4
      have hm := h5
      obtain ⟨rfl, -⟩ := mergeEnv_ok h5
      obtain ⟨rfl, rfl⟩ := pure_ok h6
      have hc : ev C A cond = .ok (.bool (vs.contains k)) := by rw [hcond]; exact ev_armCond hsv vs
      have heff : ev C A (.ite cond (effTerm s1.eff) effR) =
          if vs.contains k then ev C A (effTerm s1.eff) else ev C A effR := by
        simp only [ev, denWith] at hc ⊢; rw [hc]; cases vs.contains k <;> rfl
      have hW : armW m cx.prog ρ1 k wd (.mk vs body :: arms') =
          if vs.contains k then armE m cx.prog ρ1 body else armW m cx.prog ρ1 k wd arms' := by
        unfold armW; simp only [CoreSem.pick]
        cases hcv : vs.contains k <;> simp only [hcv, ite_true, ite_false, Bool.false_eq_true]
      have hres := hksel C A _ hc
      have h2' : (any || !s1.eff.isEmpty) = false →
          okR (ev C A (.ite cond (effTerm s1.eff) effR)) = true := by
        intro hn
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Array.isEmpty_iff] at hn
        rw [heff]
        split
        · rw [hn.2]; rfl
        · exact ow2 hn.1
      simp only []
      rw [hW]
      by_cases hcb : vs.contains k = true
      · -- this arm is taken
        simp only [hcb, ite_true] at hres heff ⊢
        have o := (ih.e cx body hfb hP s0 s1 v hexpr).2.2.2 K A m ρ1 O
          ⟨by rw [hs0e]; exact fun p hp => cb_mono hk0.fns.size _ (hsaved p hp), by rw [hs0f]; simp,
            by rw [hs0f]; simp, hk0.fns.hw hG.q.hw⟩ (hG.sub hk0 hk1)
          (by rw [hs0e]; exact hρ) (by rw [hs0f]; rfl)
        unfold armE
        cases hb : CoreSem.eval m cx.prog ρ1 body with
        | err =>
          simp only [Clever.Kernel.CoreSem.err_bind]
          exact ⟨trivial, h2', fun _ _ _ h => by cases h⟩
        | trap =>
          rw [hb] at o
          simp only [Clever.Kernel.CoreSem.trap_bind]
          refine ⟨?_, h2', fun _ _ _ h => by cases h⟩
          rcases o with o | ⟨o, om⟩
          · refine .inl ⟨by rw [heff, ev_effTerm, o]; rfl, ?_⟩
            have : s1.eff ≠ #[] := by intro he; rw [he] at o; cases o
            simp [Array.isEmpty_iff, this]
          · exact .inr ⟨by rw [hres]; exact o, hkmf Tot true (by simpa using om)⟩
        | ok res2 =>
          obtain ⟨r2, ρ2⟩ := res2
          rw [hb] at o
          obtain ⟨hok2, hrel2, henv2⟩ := o
          simp only [Clever.Kernel.CoreSem.ok_bind]
          have hstrong : EnvRel C K A (CoreSem.restore ρ1 ρ2) envR' :=
            EnvRel.merge (cb := true) hρ (by simpa using henv2) hm (by rw [hcb] at hc; exact hc)
          refine ⟨⟨by rw [heff, ev_effTerm, hok2]; rfl, ⟨by rw [hres]; exact hrel2.1,
            by rw [hkty]; exact hrel2.2⟩, _, hstrong, restore_idem ρ1 ρ2⟩, h2', ?_⟩
          intro _ v' ρ' hv
          simp only [pure, Res.ok.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, rfl⟩ := hv
          exact hstrong
      · -- the arms after it
        have hcb' : vs.contains k = false := by simpa using hcb
        simp only [hcb', Bool.false_eq_true, ite_false] at hres heff ⊢
        refine ⟨?_, h2', fun _ v' ρ' hv => ?_⟩
        · cases hw : armW m cx.prog ρ1 k wd arms' with
          | err => trivial
          | trap =>
            rw [hw] at ow
            rcases ow with ⟨o1, o2⟩ | ⟨o1, o2⟩
            · exact .inl ⟨by rw [heff]; exact o1, by simp only [Bool.or_eq_true]; exact .inl o2⟩
            · exact .inr ⟨by rw [hres]; exact o1, hkmf Tot false (by simpa using o2)⟩
          | ok res2 =>
            obtain ⟨r2, ρ'⟩ := res2
            rw [hw] at ow
            obtain ⟨o1, o2, ρ'', o3, o4⟩ := ow
            have hm2 := EnvRel.merge (cb := false) hρ (by simpa using o3) hm (by rw [hcb'] at hc; exact hc)
            refine ⟨by rw [heff]; exact o1, ⟨by rw [hres]; exact o2.1, by rw [hkty, hab]; exact o2.2⟩,
              _, hm2, fun x => by rw [restore_idem, o4]⟩
        · have ow' : OutW C Tot K A ρ1 (.ok (v', ρ')) (res, envR, effR, any) := by rw [← hv]; exact ow
          obtain ⟨-, -, ρ'', o3, o4⟩ := ow'
          exact EnvRel.of_lookup (EnvRel.merge (cb := false) hρ (by simpa using o3) hm
            (by rw [hcb'] at hc; exact hc)) (fun x => (o4 x).symm)

theorem effTerm_mayFail0 {e : Array Tm} (hne : e ≠ #[]) (hm : ∀ t ∈ e.toList, mayFail0 Tot t = true) :
    mayFail0 Tot (effTerm e) = true := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil e.toList (by simpa using hne)
  have := mayFail0_seqs (Tot := Tot) e.toList Tm.tt
  simp only [effTerm, mayFail0] at this ⊢; rw [this]
  simp only [Bool.or_eq_true, List.any_eq_true]
  exact .inl ⟨x, hx, hm x hx⟩

theorem okR_effTerm_nil (A : Env) : okR (ev C A (effTerm #[])) = true := by
  rw [ev_effTerm]; rfl

/-- What Core does for the default of a `when` (none: not described). -/
def dfltW (m : Nat) (p : Program) (ρ1 : VEnv) : Option Expr → R (DV × VEnv)
  | some d => armE m p ρ1 d
  | none => .err

theorem eval_cases_vnt {m : Nat} {p : Program} {ρ ρ1 : VEnv} {t t' : CTy} {scrut : Expr}
    {arms : List CaseArm} {dflt : Option Expr} {k : Nat} {fs : List DV}
    (h : CoreSem.eval m p ρ scrut = .ok (.vnt t' k fs, ρ1)) :
    CoreSem.eval (m + 1) p ρ (.cases t scrut arms dflt) = armW m p ρ1 k (dfltW m p ρ1 dflt) arms := by
  simp only [CoreSem.eval, h, Clever.Kernel.CoreSem.ok_bind, armW, armE]
  cases CoreSem.pick arms k <;> cases dflt <;> rfl

theorem pe_cases_core {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} (hP : FragG cx.prog G) {t : CTy} {scrut : Expr} {arms : List CaseArm}
    {dflt : Option Expr} (hsc : fragE G scrut = true) (harms : fragArms G arms = true)
    (hne : arms ≠ []) {s s' S1 S2 S3 S4 S5 S6 : St} {sv : TT} {T : RTy}
    {out : List (Tm × TT × List (String × TT) × Array Tm)}
    {last r : TT × List (String × TT) × Tm × Bool}
    (h1 : expr n cx scrut s = .ok (sv, S1)) (h2 : record sv.tm S1 = .ok ((), S2))
    (h3 : tyOf cx.prog t S2 = .ok (T, S3))
    (h4 : armsE (expr n cx) sv.tm S3.env arms S3 = .ok (out, S4))
    (hlastP : (dflt = none ∧ last = (⟨.trap T, T⟩, S3.env, effTerm #[], false) ∧ S5 = S4) ∨
      (∃ d v sd, dflt = some d ∧ fragE G d = true ∧
        expr n cx d { S4 with env := S3.env, eff := #[] } = .ok (v, sd) ∧
        last = (v, sd.env, effTerm sd.eff, !sd.eff.isEmpty) ∧ S5 = sd))
    (h5 : foldArms S3.env out last S5 = .ok (r, S6))
    (hs' : s' = { S6 with env := r.2.1, eff := if r.2.2.2 then S3.eff.push r.2.2.1 else S3.eff }) :
    Step s s' ∧ (TP Tot s' → NC Tot s → NC Tot s' ∧ cbelow s'.fns.size r.1.tm = true) ∧
    GS C Tot sf cx.prog s s' ∧
    ∀ K A m ρ O, NC Tot s → GP C Tot sf cx.prog O s s' K m → EnvRel C K A ρ s.env →
      allOk C A s.eff.toList = true → OutE C Tot K A (CoreSem.eval m cx.prog ρ (.cases t scrut arms dflt)) s' r.1 := by
  obtain ⟨st1, nc1, gs1, out1⟩ := ih.e cx scrut hsc hP s S1 sv h1
  have st2 := record_step h2
  obtain ⟨rf2, ru2, rd2, he2, rh2, rc2, rm2⟩ := record_fns h2
  have q3 := tyOf_q' h3
  obtain ⟨kfA, gsA, ncA, relA⟩ := armsE_ok ih hP arms harms S3 S4 out h4
  obtain ⟨hS6, hrty, ncF, mfF⟩ := foldArms_syn out last S5 S6 r h5
  subst S6
  -- the default (if any) and its step
  have hd5 : KF S4 S5 ∧ GS C Tot sf cx.prog S4 S5 ∧ ∀ d v sd, dflt = some d → fragE G d = true →
      expr n cx d { S4 with env := S3.env, eff := #[] } = .ok (v, sd) → S5 = sd →
      KF { S4 with env := S3.env, eff := #[] } sd ∧ KF S4 { S4 with env := S3.env, eff := #[] } := by
    have kfc : KF S4 { S4 with env := S3.env, eff := #[] } := KF.of_eq rfl rfl rfl
    rcases hlastP with ⟨hdn, -, hS5⟩ | ⟨d, v, sd, hdd, hfd, hd, -, hS5⟩
    · subst hS5
      refine ⟨KF.refl _, GS.refl _, fun d v sd hdd' => by rw [hdn] at hdd'; cases hdd'⟩
    · obtain ⟨std, -, gsd, -⟩ := ih.e cx d hfd hP _ _ _ hd
      subst hS5
      refine ⟨kfc.trans std.kf, GS.transK kfc std.kf (GS.of_eq rfl) gsd, fun d' v' sd' hdd' hfd' hd' hsd' => ?_⟩
      exact ⟨by rw [← hsd']; exact std.kf, kfc⟩
  obtain ⟨kf45, gs45, hdflt⟩ := hd5
  have kf12 : KF S1 S2 := KF.of_eq rd2 rf2 ru2 rh2 rc2 rm2
  have kf5' : KF S5 s' := by rw [hs']; exact KF.of_eq rfl rfl rfl
  have kf3e : KF S3 s' := kfA.trans (kf45.trans kf5')
  have kf1e : KF S1 s' := kf12.trans (q3.step.kf.trans kf3e)
  have heffs : ∃ l, s'.eff.toList = S3.eff.toList ++ l := by
    rw [hs']; split
    · exact ⟨[r.2.2.1], by simp [Array.toList_push]⟩
    · exact ⟨[], by simp⟩
  have hstep : Step s s' := by
    have kf := st1.kf.trans kf1e
    refine ⟨kf.dext, ?_, kf.fns⟩
    obtain ⟨l, hl⟩ := heffs
    obtain ⟨l1, hl1⟩ := (st1.trans (st2.trans q3.step)).eff
    exact ⟨l1 ++ l, by rw [hl, hl1, List.append_assoc]⟩
  have hgs : GS C Tot sf cx.prog s s' :=
    GS.transK st1.kf kf1e gs1 (GS.transK kf12 (q3.step.kf.trans kf3e) (record_gs h2)
      (GS.transK q3.step.kf kf3e q3.gs (GS.transK kfA (kf45.trans kf5') gsA
        (GS.transK kf45 kf5' gs45 (by rw [hs']; exact GS.of_eq rfl)))))
  -- the totality and the sizes
  have hTs : TP Tot s' → TP Tot S5 ∧ TP Tot S4 ∧ TP Tot S3 ∧ TP Tot S1 := by
    intro hT
    have t5 : TP Tot S5 := TP.of_fp kf5'.fns hT
    have t4 : TP Tot S4 := TP.of_fp kf45.fns t5
    have t3 : TP Tot S3 := TP.of_fp kfA.fns t4
    exact ⟨t5, t4, t3, TP.of_fp (kf12.trans q3.step.kf).fns t3⟩
  have z13 : S1.fns.size ≤ S3.fns.size := (kf12.trans q3.step.kf).fns.size
  have z35 : S3.fns.size ≤ S5.fns.size := (kfA.trans kf45).fns.size
  have z45 : S4.fns.size ≤ S5.fns.size := kf45.fns.size
  -- the locals and effects before the arms
  have hnc3 : TP Tot S1 → NC Tot s → NC Tot S3 ∧ cbelow S1.fns.size sv.tm = true := fun t1 hn =>
    ⟨q3.nc (record_nc h2 t1 (nc1 t1 hn).1 (nc1 t1 hn).2), (nc1 t1 hn).2⟩
  have hlastNC : TP Tot s' → NC Tot s → cbelow S5.fns.size last.1.tm = true ∧
      (∀ p ∈ last.2.1, cbelow S5.fns.size p.2.tm = true) ∧
      cbelow S5.fns.size last.2.2.1 = true ∧ (last.2.2.2 = true → mayFail0 Tot last.2.2.1 = true) := by
    intro hT hn
    obtain ⟨t5, t4, t3, t1⟩ := hTs hT
    obtain ⟨n3, -⟩ := hnc3 t1 hn
    rcases hlastP with ⟨-, hl, -⟩ | ⟨d, v, sd, hdd, hfd, hd, hl, hS5⟩
    · rw [hl]; exact ⟨rfl, fun p hp => cb_mono z35 _ (n3.1 p hp), effTerm_cb (by simp),
        fun h => by cases h⟩
    · rw [hl]
      obtain ⟨kfd, kfc⟩ := hdflt d v sd hdd hfd hd hS5
      subst hS5
      obtain ⟨nsd, hv⟩ := (ih.e cx d hfd hP _ _ _ hd).2.1 t5
        ⟨fun p hp => cb_mono (kfA.trans kfc).fns.size _ (n3.1 p hp), by simp, by simp, (kfA.trans kfc).fns.hw n3.2.2.2⟩
      refine ⟨hv, nsd.1, effTerm_cb nsd.2.1, fun h => effTerm_mayFail0 ?_ nsd.2.2.1⟩
      simpa [Array.isEmpty_iff] using h
  refine ⟨hstep, fun hT hn => ?_, hgs, fun K A m ρ O hN hG hρ hok => ?_⟩
  · obtain ⟨t5, t4, t3, t1⟩ := hTs hT
    obtain ⟨n3, hsvnc⟩ := hnc3 t1 hn
    have hent : ∀ e ∈ out, EntryNC Tot S5.fns.size e := fun e he =>
      (ncA t4 n3.1 (cb_mono z13 _ hsvnc) n3.2.2.2 e he).mono z45
    obtain ⟨l1, l2, l3, l4⟩ := hlastNC hT hn
    obtain ⟨r1, r2, r3⟩ := ncF S5.fns.size hent l1 l2 l3 (fun p hp => cb_mono z35 _ (n3.1 p hp))
    have r4 := mfF (fun e he => (hent e he).2.2.2.2) l4
    have es' : s'.fns = S5.fns := by rw [hs']
    refine ⟨?_, by rw [es']; exact r1⟩
    rw [hs']
    refine ⟨r2, ?_, ?_, (kfA.trans kf45).fns.hw n3.2.2.2⟩
    · split
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton]
        rintro x (hx | rfl)
        · exact cb_mono z35 _ (n3.2.1 x hx)
        · exact r3
      · exact fun x hx => cb_mono z35 _ (n3.2.1 x hx)
    · split
      · rename_i hany
        simp only [Array.toList_push, List.mem_append, List.mem_singleton]
        rintro x (hx | rfl)
        · exact n3.2.2.1 x hx
        · exact r4 hany
      · exact n3.2.2.1
  · obtain ⟨t5, t4, t3, t1⟩ := hTs hG.q.tp
    obtain ⟨n3, hsvnc⟩ := hnc3 t1 hN
    have hfinal : allOk C A s'.eff.toList =
        (allOk C A S3.eff.toList && (!r.2.2.2 || okR (ev C A r.2.2.1))) := by
      rw [hs']; split
      · rename_i h; rw [allOk_push, h]; rfl
      · rename_i h; simp [h]
    cases m with
    | zero => exact trivial
    | succ m =>
      have o1 := out1 K A m ρ O hN (hG.dn.sub (KF.refl s) kf1e) hρ hok
      cases he : CoreSem.eval m cx.prog ρ scrut with
      | err => simp only [CoreSem.eval, he, Clever.Kernel.CoreSem.err_bind]; trivial
      | trap =>
        rw [he] at o1
        simp only [CoreSem.eval, he, Clever.Kernel.CoreSem.trap_bind]
        refine .inl ?_
        have h2f : allOk C A S2.eff.toList = false := by
          rw [allOk_record h2 t1 hsvnc]
          rcases o1 with o1 | ⟨o1, om⟩
          · rw [o1]; rfl
          · rw [om, okR_ev.2 o1]; simp
        rw [hfinal, q3.2.1, h2f]; rfl
      | ok res =>
        obtain ⟨vs, ρ1⟩ := res
        rw [he] at o1
        obtain ⟨hok1, hrel1, henv1⟩ := o1
        have hok3 : allOk C A S3.eff.toList = true := by
          rw [q3.2.1, allOk_record h2 t1 hsvnc, hok1, okR_ok hrel1.1]; rfl
        have hρ1 : EnvRel C K A ρ1 S3.env := by rw [q3.1, he2]; exact henv1
        cases vs with
        | vnt t' k fs =>
          have hsv : ev C A sv.tm = .ok (.tag (dIdx K t') k (tupV (encs K fs))) := hrel1.1
          have hlast : OutW C Tot K A ρ1 (dfltW m cx.prog ρ1 dflt) last ∧ (last.2.2.2 = false → okR (ev C A last.2.2.1) = true) := by
            rcases hlastP with ⟨hdn, hl, -⟩ | ⟨d, v, sd, hdd, hfd, hd, hl, hS5⟩
            · subst hdn hl; exact ⟨trivial, fun _ => okR_effTerm_nil A⟩
            · obtain ⟨kfd, kfc⟩ := hdflt d v sd hdd hfd hd hS5
              subst hdd hl
              have od := (ih.e cx d hfd hP _ _ _ hd).2.2.2 K A m ρ1 O
                ⟨fun p hp => cb_mono (kfA.trans kfc).fns.size _ (n3.1 p hp), by simp, by simp, (kfA.trans kfc).fns.hw n3.2.2.2⟩
                (hG.dn.sub (st1.kf.trans (kf12.trans (q3.step.kf.trans (kfA.trans kfc))))
                  (by rw [← hS5]; exact kf5')) hρ1 rfl
              refine ⟨?_, fun h => ?_⟩
              · show OutW C Tot K A ρ1 (armE m cx.prog ρ1 d) _
                unfold armE
                cases hb : CoreSem.eval m cx.prog ρ1 d with
                | err => trivial
                | trap =>
                  rw [hb] at od
                  rcases od with od | od
                  · refine .inl ⟨by rw [ev_effTerm, od]; rfl, ?_⟩
                    have : sd.eff ≠ #[] := by intro e; rw [e] at od; cases od
                    simpa [Array.isEmpty_iff] using this
                  · exact .inr od
                | ok res2 =>
                  obtain ⟨r2, ρ2⟩ := res2
                  rw [hb] at od
                  obtain ⟨hok2, hrel2, henv2⟩ := od
                  exact ⟨by rw [ev_effTerm, hok2]; rfl, hrel2, ρ2, henv2, fun _ => rfl⟩
              · have : sd.eff = #[] := by simpa [Array.isEmpty_iff] using h
                rw [this]; exact okR_effTerm_nil A
          obtain ⟨ow, -, ows⟩ := cases_suffix ih hP n3.1
            (hG.dn.sub (st1.kf.trans (kf12.trans q3.step.kf)) (kf45.trans kf5')) hρ1 hsv hlast.1 hlast.2
            arms out relA S5 S5 r h5
          rw [eval_cases_vnt he]
          cases hw : armW m cx.prog ρ1 k (dfltW m cx.prog ρ1 dflt) arms with
          | err => trivial
          | trap =>
            rw [hw] at ow
            rcases ow with ⟨o1, o2⟩ | o
            · refine .inl ?_
              rw [hfinal, o2, okR_ev.2 o1]; simp
            · exact .inr o
          | ok res3 =>
            obtain ⟨v3, ρ3⟩ := res3
            rw [hw] at ow
            obtain ⟨o1, o2, -⟩ := ow
            refine ⟨by rw [hfinal, hok3, o1]; simp, o2, ?_⟩
            rw [hs']; exact ows hne v3 ρ3 hw
        | _ => simp only [CoreSem.eval, he, Clever.Kernel.CoreSem.ok_bind]; trivial

theorem pe_cases {n : Nat} (ih : All C Tot sf G n) {cx : Ctx} {t : CTy} {scrut : Expr} {arms : List CaseArm}
    {dflt : Option Expr} (hsc : fragE G scrut = true) (harms : fragArms G arms = true)
    (hd : fragOpt G dflt = true) (hne : arms ≠ []) : PE1 C Tot sf G (n + 1) cx (.cases t scrut arms dflt) := by
  intro hP s s' k h
  simp only [expr, Bool.false_eq_true, ite_false] at h
  obtain ⟨sv, S1, h1, h2⟩ := bind_ok h
  obtain ⟨_, S2, h3, h4⟩ := bind_ok h2
  obtain ⟨T, S3, h5, h6⟩ := bind_ok h4
  obtain ⟨saved, S3', h7, h8⟩ := bind_ok h6
  obtain ⟨hsv, hs3⟩ := get_ok h7
  rw [hsv, hs3] at h8
  obtain ⟨out, S4, h9, h10⟩ := bind_ok h8
  cases dflt with
  | none =>
    simp only at h10
    obtain ⟨last, S4', h11, h12⟩ := bind_ok h10
    obtain ⟨hl, hs4⟩ := pure_ok h11
    rw [hs4] at h12
    obtain ⟨r, S6, h13, h14⟩ := bind_ok h12
    obtain ⟨_, S7, h15, h16⟩ := bind_ok h14
    have hs7 := modify_ok h15
    obtain ⟨hk, hs'⟩ := pure_ok h16
    rw [hk]
    subst hl
    exact pe_cases_core ih hP hsc harms hne h1 h3 h5 h9 (.inl ⟨rfl, rfl, rfl⟩) h13 (by rw [hs', hs7])
  | some d =>
    simp only [fragOpt] at hd
    simp only at h10
    obtain ⟨_, S5, h11, h12⟩ := bind_ok h10
    have hs5 := modify_ok h11
    rw [hs5] at h12
    obtain ⟨v, sd, h13, h14⟩ := bind_ok h12
    obtain ⟨st, sd', h15, h16⟩ := bind_ok h14
    obtain ⟨hst, hsd⟩ := get_ok h15
    rw [hst, hsd] at h16
    obtain ⟨last, sd'', h17, h18⟩ := bind_ok h16
    obtain ⟨hl, hsd2⟩ := pure_ok h17
    rw [hsd2] at h18
    obtain ⟨r, S6, h19, h20⟩ := bind_ok h18
    obtain ⟨_, S7, h21, h22⟩ := bind_ok h20
    have hs7 := modify_ok h21
    obtain ⟨hk, hs'⟩ := pure_ok h22
    rw [hk]
    subst hl
    exact pe_cases_core ih hP hsc harms hne h1 h3 h5 h9 (.inr ⟨d, v, sd, rfl, hd, h13, rfl, rfl⟩) h19
      (by rw [hs', hs7])

end Clever.Kernel.Rec.FromCoreSound
