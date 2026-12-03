/-
Gate 0, part 1: the core logic.

A small first-order logic fragment: natural numbers (zero/succ and numerals), booleans,
unit, pairs and lists, with primitive recursion (`natRec`, `listRec`) as the only recursion,
and calls to earlier definitions of a book. This is the "define" step of define / accelerate / represent (docs/VISION.md): U64,
Bytes and their operations are *defined* here (in `Gate0.Std`), not added as kernel types.

`den` is the reference semantics: a total interpreter. It is also the *reference evaluator*:
run as a program it iterates `natRec` in unary, so `u64.add (2^64-1) 1` costs 2^64 steps,
exactly the wall Bend's unary `Nat` hit. `Gate0.Accel` adds the accelerated evaluator.

Core Lean only; no Mathlib; no axioms beyond propext / Classical.choice / Quot.sound.
-/
namespace Gate0

inductive Ty where
  | nat
  | bool
  | unit
  | prod (a b : Ty)
  | list (a : Ty)
  deriving DecidableEq, Repr, Inhabited

/-- Semantic values (the reference representation: lists of nats, unbounded nats). -/
inductive Val where
  | nat (n : Nat)
  | bool (b : Bool)
  | unit
  | pair (a b : Val)
  | list (vs : List Val)
  deriving Repr, Inhabited

mutual
def Val.decEq : (a b : Val) → Decidable (a = b)
  | .nat a, .nat b => if h : a = b then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .bool a, .bool b => if h : a = b then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .unit, .unit => isTrue rfl
  | .pair a b, .pair c d =>
    match Val.decEq a c, Val.decEq b d with
    | isTrue h1, isTrue h2 => isTrue (h1 ▸ h2 ▸ rfl)
    | isFalse h1, _ => isFalse (by intro e; cases e; exact h1 rfl)
    | _, isFalse h2 => isFalse (by intro e; cases e; exact h2 rfl)
  | .list a, .list b =>
    match Val.decEqList a b with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (by intro e; cases e; exact h rfl)
  | .nat _, .bool _ | .nat _, .unit | .nat _, .pair _ _ | .nat _, .list _
  | .bool _, .nat _ | .bool _, .unit | .bool _, .pair _ _ | .bool _, .list _
  | .unit, .nat _ | .unit, .bool _ | .unit, .pair _ _ | .unit, .list _
  | .pair _ _, .nat _ | .pair _ _, .bool _ | .pair _ _, .unit | .pair _ _, .list _
  | .list _, .nat _ | .list _, .bool _ | .list _, .unit | .list _, .pair _ _ =>
    isFalse (by intro e; cases e)
def Val.decEqList : (a b : List Val) → Decidable (a = b)
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
    match Val.decEq a b, Val.decEqList as bs with
    | isTrue h1, isTrue h2 => isTrue (h1 ▸ h2 ▸ rfl)
    | isFalse h1, _ => isFalse (by intro e; cases e; exact h1 rfl)
    | _, isFalse h2 => isFalse (by intro e; cases e; exact h2 rfl)
  | [], _ :: _ => isFalse (by intro e; cases e)
  | _ :: _, [] => isFalse (by intro e; cases e)
end

instance : DecidableEq Val := Val.decEq

namespace Val
def toNat : Val → Nat
  | nat n => n
  | _ => 0
def toBool : Val → Bool
  | bool b => b
  | _ => false
def toList : Val → List Val
  | list vs => vs
  | _ => []
def fst : Val → Val
  | pair a _ => a
  | _ => unit
def snd : Val → Val
  | pair _ b => b
  | _ => unit
@[simp] theorem toNat_nat (n : Nat) : (nat n).toNat = n := rfl
@[simp] theorem toBool_bool (b : Bool) : (bool b).toBool = b := rfl
@[simp] theorem toList_list (vs : List Val) : (list vs).toList = vs := rfl
@[simp] theorem fst_pair (a b : Val) : (pair a b).fst = a := rfl
@[simp] theorem snd_pair (a b : Val) : (pair a b).snd = b := rfl
end Val

/-- `HasTy τ v`: the value `v` inhabits the type `τ`. -/
def HasTy : Ty → Val → Prop
  | .nat, .nat _ => True
  | .bool, .bool _ => True
  | .unit, .unit => True
  | .prod α β, .pair a b => HasTy α a ∧ HasTy β b
  | .list α, .list vs => ∀ v ∈ vs, HasTy α v
  | _, _ => False

/-- Terms of the logic fragment, de Bruijn indexed.
`natRec n z s`: `s` sees `var 0` = result for the predecessor, `var 1` = the predecessor.
`listRec l z s`: `s` sees `var 0` = result for the tail, `var 1` = tail, `var 2` = head.
`call k a b`: a call of the book's definition `k` (every definition takes two arguments;
unary ones ignore the second). There is no constructor that names a program definition:
the logic fragment cannot call the program fragment (see `Gate0.Fragments`). -/
inductive Tm where
  | var (i : Nat)
  | lit (n : Nat)
  | succ (t : Tm)
  | natRec (n z s : Tm)
  | tt
  | ff
  | ite (c a b : Tm)
  | unit
  | pair (a b : Tm)
  | fst (p : Tm)
  | snd (p : Tm)
  | nil (τ : Ty)
  | cons (h t : Tm)
  | listRec (l z s : Tm)
  | call (k : String) (a b : Tm)
  deriving DecidableEq, Repr, Inhabited

/-- Environments: total maps from de Bruijn indices to values. -/
def scons {α : Type} (v : α) (ρ : Nat → α) : Nat → α
  | 0 => v
  | i + 1 => ρ i

@[simp] theorem scons_zero {α} (v : α) (ρ : Nat → α) : scons v ρ 0 = v := rfl
@[simp] theorem scons_succ {α} (v : α) (ρ : Nat → α) (i : Nat) : scons v ρ (i + 1) = ρ i := rfl

def natIter {α : Type} (z : α) (s : Nat → α → α) : Nat → α
  | 0 => z
  | m + 1 => s m (natIter z s m)

def listIter {α β : Type} (z : α) (s : β → List β → α → α) : List β → α
  | [] => z
  | h :: t => s h t (listIter z s t)

@[simp] theorem natIter_zero {α} (z : α) (s) : natIter z s 0 = z := rfl
@[simp] theorem natIter_succ {α} (z : α) (s) (m : Nat) : natIter z s (m + 1) = s m (natIter z s m) := rfl
@[simp] theorem listIter_nil {α β} (z : α) (s : β → List β → α → α) : listIter z s [] = z := rfl
@[simp] theorem listIter_cons {α β} (z : α) (s : β → List β → α → α) (h t) :
    listIter z s (h :: t) = s h t (listIter z s t) := rfl

/-- The meaning of every definition of a book, as a function of its two arguments. -/
abbrev Fns := String → Val → Val → Val

/-- The reference semantics (and reference evaluator). -/
def den (F : Fns) : Tm → (Nat → Val) → Val
  | .var i, ρ => ρ i
  | .lit n, _ => .nat n
  | .succ t, ρ => .nat ((den F t ρ).toNat + 1)
  | .natRec n z s, ρ =>
      natIter (den F z ρ) (fun m r => den F s (scons r (scons (.nat m) ρ))) (den F n ρ).toNat
  | .tt, _ => .bool true
  | .ff, _ => .bool false
  | .ite c a b, ρ => if (den F c ρ).toBool then den F a ρ else den F b ρ
  | .unit, _ => .unit
  | .pair a b, ρ => .pair (den F a ρ) (den F b ρ)
  | .fst p, ρ => (den F p ρ).fst
  | .snd p, ρ => (den F p ρ).snd
  | .nil _, _ => .list []
  | .cons h t, ρ => .list (den F h ρ :: (den F t ρ).toList)
  | .listRec l z s, ρ =>
      listIter (den F z ρ) (fun h t r => den F s (scons r (scons (.list t) (scons h ρ))))
        (den F l ρ).toList
  | .call k a b, ρ => F k (den F a ρ) (den F b ρ)

/-- The fixed filler for indices outside a closed term's scope. -/
def junk : Nat → Val := fun _ => .unit

/-- The environment of a definition body: `var 0` is the second argument, `var 1` the first. -/
def env2 (a b : Val) : Nat → Val := scons b (scons a junk)

/-! ## Renaming and substitution -/

def Ren.up (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => r i + 1

def Tm.ren (r : Nat → Nat) : Tm → Tm
  | .var i => .var (r i)
  | .lit n => .lit n
  | .succ t => .succ (t.ren r)
  | .natRec n z s => .natRec (n.ren r) (z.ren r) (s.ren (Ren.up (Ren.up r)))
  | .tt => .tt
  | .ff => .ff
  | .ite c a b => .ite (c.ren r) (a.ren r) (b.ren r)
  | .unit => .unit
  | .pair a b => .pair (a.ren r) (b.ren r)
  | .fst p => .fst (p.ren r)
  | .snd p => .snd (p.ren r)
  | .nil τ => .nil τ
  | .cons h t => .cons (h.ren r) (t.ren r)
  | .listRec l z s => .listRec (l.ren r) (z.ren r) (s.ren (Ren.up (Ren.up (Ren.up r))))
  | .call k a b => .call k (a.ren r) (b.ren r)

def Sub.up (σ : Nat → Tm) : Nat → Tm
  | 0 => .var 0
  | i + 1 => (σ i).ren Nat.succ

def Tm.subst (σ : Nat → Tm) : Tm → Tm
  | .var i => σ i
  | .lit n => .lit n
  | .succ t => .succ (t.subst σ)
  | .natRec n z s => .natRec (n.subst σ) (z.subst σ) (s.subst (Sub.up (Sub.up σ)))
  | .tt => .tt
  | .ff => .ff
  | .ite c a b => .ite (c.subst σ) (a.subst σ) (b.subst σ)
  | .unit => .unit
  | .pair a b => .pair (a.subst σ) (b.subst σ)
  | .fst p => .fst (p.subst σ)
  | .snd p => .snd (p.subst σ)
  | .nil τ => .nil τ
  | .cons h t => .cons (h.subst σ) (t.subst σ)
  | .listRec l z s => .listRec (l.subst σ) (z.subst σ) (s.subst (Sub.up (Sub.up (Sub.up σ))))
  | .call k a b => .call k (a.subst σ) (b.subst σ)

theorem scons_ren_up {α} (v : α) (ρ : Nat → α) (r : Nat → Nat) :
    (fun i => scons v ρ (Ren.up r i)) = scons v (fun i => ρ (r i)) := by
  funext i; cases i <;> rfl

theorem den_ren (F : Fns) (t : Tm) : ∀ (r : Nat → Nat) (ρ : Nat → Val),
    den F (t.ren r) ρ = den F t (fun i => ρ (r i)) := by
  induction t with
  | natRec n z s ihn ihz ihs =>
    intro r ρ
    simp only [Tm.ren, den, ihn, ihz, ihs]
    congr 1; funext m x
    congr 1; funext i
    rcases i with _ | _ | i <;> rfl
  | listRec l z s ihl ihz ihs =>
    intro r ρ
    simp only [Tm.ren, den, ihl, ihz, ihs]
    congr 1; funext h t x
    congr 1; funext i
    rcases i with _ | _ | _ | i <;> rfl
  | _ => intros; simp_all [Tm.ren, den]

theorem den_subst (F : Fns) (t : Tm) : ∀ (σ : Nat → Tm) (ρ : Nat → Val),
    den F (t.subst σ) ρ = den F t (fun i => den F (σ i) ρ) := by
  induction t with
  | natRec n z s ihn ihz ihs =>
    intro σ ρ
    simp only [Tm.subst, den, ihn, ihz, ihs]
    congr 1; funext m x
    congr 1; funext i
    rcases i with _ | _ | i
    · rfl
    · simp [Sub.up, Tm.ren, den]
    · simp [Sub.up, den_ren]
  | listRec l z s ihl ihz ihs =>
    intro σ ρ
    simp only [Tm.subst, den, ihl, ihz, ihs]
    congr 1; funext h t x
    congr 1; funext i
    rcases i with _ | _ | _ | i
    · rfl
    · simp [Sub.up, Tm.ren, den]
    · simp [Sub.up, Tm.ren, den]
    · simp [Sub.up, den_ren]
  | _ => intros; simp_all [Tm.subst, den]

/-! ## Scope -/

/-- `closedAt n t`: every free variable of `t` is below `n`. -/
def Tm.closedAt (n : Nat) : Tm → Bool
  | .var i => decide (i < n)
  | .lit _ => true
  | .succ t => t.closedAt n
  | .natRec a z s => a.closedAt n && z.closedAt n && s.closedAt (n + 2)
  | .tt => true
  | .ff => true
  | .ite c a b => c.closedAt n && a.closedAt n && b.closedAt n
  | .unit => true
  | .pair a b => a.closedAt n && b.closedAt n
  | .fst p => p.closedAt n
  | .snd p => p.closedAt n
  | .nil _ => true
  | .cons h t => h.closedAt n && t.closedAt n
  | .listRec l z s => l.closedAt n && z.closedAt n && s.closedAt (n + 3)
  | .call _ a b => a.closedAt n && b.closedAt n

theorem den_scope (F : Fns) (t : Tm) : ∀ (n : Nat) (ρ ρ' : Nat → Val),
    t.closedAt n = true → (∀ i, i < n → ρ i = ρ' i) → den F t ρ = den F t ρ' := by
  induction t with
  | var i => intro n ρ ρ' h e; simp [Tm.closedAt] at h; exact e i h
  | natRec a z s iha ihz ihs =>
    intro n ρ ρ' h e
    simp only [Tm.closedAt, Bool.and_eq_true] at h
    simp only [den, iha n ρ ρ' h.1.1 e, ihz n ρ ρ' h.1.2 e]
    congr 1; funext m x
    apply ihs (n + 2) _ _ h.2
    intro i hi; rcases i with _ | _ | i
    · rfl
    · rfl
    · exact e i (by omega)
  | listRec l z s ihl ihz ihs =>
    intro n ρ ρ' h e
    simp only [Tm.closedAt, Bool.and_eq_true] at h
    simp only [den, ihl n ρ ρ' h.1.1 e, ihz n ρ ρ' h.1.2 e]
    congr 1; funext hd tl x
    apply ihs (n + 3) _ _ h.2
    intro i hi; rcases i with _ | _ | _ | i
    · rfl
    · rfl
    · rfl
    · exact e i (by omega)
  | succ t ih => intro n ρ ρ' h e; simp only [Tm.closedAt] at h; simp only [den, ih n ρ ρ' h e]
  | ite c a b ihc iha ihb =>
    intro n ρ ρ' h e
    simp only [Tm.closedAt, Bool.and_eq_true] at h
    simp only [den, ihc n ρ ρ' h.1.1 e, iha n ρ ρ' h.1.2 e, ihb n ρ ρ' h.2 e]
  | pair a b iha ihb =>
    intro n ρ ρ' h e
    simp only [Tm.closedAt, Bool.and_eq_true] at h
    simp only [den, iha n ρ ρ' h.1 e, ihb n ρ ρ' h.2 e]
  | fst p ih => intro n ρ ρ' h e; simp only [Tm.closedAt] at h; simp only [den, ih n ρ ρ' h e]
  | snd p ih => intro n ρ ρ' h e; simp only [Tm.closedAt] at h; simp only [den, ih n ρ ρ' h e]
  | cons a b iha ihb =>
    intro n ρ ρ' h e
    simp only [Tm.closedAt, Bool.and_eq_true] at h
    simp only [den, iha n ρ ρ' h.1 e, ihb n ρ ρ' h.2 e]
  | call k a b iha ihb =>
    intro n ρ ρ' h e
    simp only [Tm.closedAt, Bool.and_eq_true] at h
    simp only [den, iha n ρ ρ' h.1 e, ihb n ρ ρ' h.2 e]
  | _ => intros; rfl

/-- A closed term means the same thing in every environment. -/
theorem den_closed (F : Fns) (t : Tm) (h : t.closedAt 0 = true) (ρ ρ' : Nat → Val) :
    den F t ρ = den F t ρ' :=
  den_scope F t 0 ρ ρ' h (by intro i hi; omega)

/-! ## Calls -/

/-- `callsIn ok t`: every definition `t` calls satisfies `ok`. -/
def Tm.callsIn (ok : String → Bool) : Tm → Bool
  | .var _ => true
  | .lit _ => true
  | .succ t => t.callsIn ok
  | .natRec a z s => a.callsIn ok && z.callsIn ok && s.callsIn ok
  | .tt => true
  | .ff => true
  | .ite c a b => c.callsIn ok && a.callsIn ok && b.callsIn ok
  | .unit => true
  | .pair a b => a.callsIn ok && b.callsIn ok
  | .fst p => p.callsIn ok
  | .snd p => p.callsIn ok
  | .nil _ => true
  | .cons h t => h.callsIn ok && t.callsIn ok
  | .listRec l z s => l.callsIn ok && z.callsIn ok && s.callsIn ok
  | .call k a b => ok k && a.callsIn ok && b.callsIn ok

/-- Two meanings of the definitions that agree on every name a term calls give it one meaning. -/
theorem den_calls (F G : Fns) (ok : String → Bool) (hFG : ∀ k, ok k = true → F k = G k)
    (t : Tm) : ∀ ρ, t.callsIn ok = true → den F t ρ = den G t ρ := by
  induction t with
  | natRec a z s iha ihz ihs =>
    intro ρ h
    simp only [Tm.callsIn, Bool.and_eq_true] at h
    simp only [den, iha ρ h.1.1, ihz ρ h.1.2]
    congr 1; funext m x; exact ihs _ h.2
  | listRec l z s ihl ihz ihs =>
    intro ρ h
    simp only [Tm.callsIn, Bool.and_eq_true] at h
    simp only [den, ihl ρ h.1.1, ihz ρ h.1.2]
    congr 1; funext hd tl x; exact ihs _ h.2
  | call k a b iha ihb =>
    intro ρ h
    simp only [Tm.callsIn, Bool.and_eq_true] at h
    simp only [den, iha ρ h.1.2, ihb ρ h.2, hFG k h.1.1]
  | _ =>
    intro ρ h
    simp only [Tm.callsIn, Bool.and_eq_true] at h
    simp_all [den]

/-! ## Typing -/

/-- Signatures of the book's definitions: argument types and result type. -/
abbrev Sig := String → Option (Ty × Ty × Ty)

/-- The typing judgement `Γ ⊢ t : τ`, as the checker computes it. -/
def infer (S : Sig) (Γ : List Ty) : Tm → Option Ty
  | .var i => Γ[i]?
  | .lit _ => some .nat
  | .succ t => if infer S Γ t = some .nat then some .nat else none
  | .natRec n z s =>
    match infer S Γ n, infer S Γ z with
    | some .nat, some τ => if infer S (τ :: .nat :: Γ) s = some τ then some τ else none
    | _, _ => none
  | .tt => some .bool
  | .ff => some .bool
  | .ite c a b =>
    match infer S Γ c, infer S Γ a, infer S Γ b with
    | some .bool, some τ, some τ' => if τ = τ' then some τ else none
    | _, _, _ => none
  | .unit => some .unit
  | .pair a b =>
    match infer S Γ a, infer S Γ b with
    | some α, some β => some (.prod α β)
    | _, _ => none
  | .fst p =>
    match infer S Γ p with
    | some (.prod α _) => some α
    | _ => none
  | .snd p =>
    match infer S Γ p with
    | some (.prod _ β) => some β
    | _ => none
  | .nil τ => some (.list τ)
  | .cons h t =>
    match infer S Γ h, infer S Γ t with
    | some α, some (.list β) => if α = β then some (.list α) else none
    | _, _ => none
  | .listRec l z s =>
    match infer S Γ l, infer S Γ z with
    | some (.list α), some τ =>
      if infer S (τ :: .list α :: α :: Γ) s = some τ then some τ else none
    | _, _ => none
  | .call k a b =>
    match S k, infer S Γ a, infer S Γ b with
    | some (α, β, γ), some α', some β' => if α = α' ∧ β = β' then some γ else none
    | _, _, _ => none

def EnvOk (Γ : List Ty) (ρ : Nat → Val) : Prop :=
  ∀ i τ, Γ[i]? = some τ → HasTy τ (ρ i)

def FnsOk (S : Sig) (F : Fns) : Prop :=
  ∀ k α β γ a b, S k = some (α, β, γ) → HasTy α a → HasTy β b → HasTy γ (F k a b)

theorem envOk_cons {Γ : List Ty} {ρ : Nat → Val} {τ : Ty} {v : Val}
    (hv : HasTy τ v) (h : EnvOk Γ ρ) : EnvOk (τ :: Γ) (scons v ρ) := by
  intro i σ hi
  cases i with
  | zero => simp at hi; subst hi; exact hv
  | succ i => exact h i σ (by simpa using hi)

theorem natIter_ty {τ : Ty} {z : Val} {s : Nat → Val → Val} (hz : HasTy τ z)
    (hs : ∀ m r, HasTy τ r → HasTy τ (s m r)) : ∀ n, HasTy τ (natIter z s n)
  | 0 => hz
  | n + 1 => hs n _ (natIter_ty hz hs n)

theorem listIter_ty {τ α : Ty} {z : Val} {s : Val → List Val → Val → Val} (hz : HasTy τ z)
    (hs : ∀ h t r, HasTy α h → (∀ v ∈ t, HasTy α v) → HasTy τ r → HasTy τ (s h t r)) :
    ∀ l : List Val, (∀ v ∈ l, HasTy α v) → HasTy τ (listIter z s l)
  | [], _ => hz
  | h :: t, hl => hs h t _ (hl h (by simp)) (fun v hv => hl v (by simp [hv]))
      (listIter_ty hz hs t (fun v hv => hl v (by simp [hv])))

theorem hasTy_nat {v : Val} (h : HasTy .nat v) : v = .nat v.toNat := by
  cases v <;> simp_all [HasTy, Val.toNat]

theorem hasTy_list {α : Ty} {v : Val} (h : HasTy (.list α) v) :
    v = .list v.toList ∧ ∀ x ∈ v.toList, HasTy α x := by
  cases v <;> simp_all [HasTy, Val.toList]

theorem hasTy_bool {v : Val} (h : HasTy .bool v) : v = .bool v.toBool := by
  cases v <;> simp_all [HasTy, Val.toBool]

/-- Typing is sound: a well-typed term denotes a value of its type (canonicity for the model). -/
theorem infer_sound (S : Sig) (F : Fns) (hF : FnsOk S F) (t : Tm) :
    ∀ (Γ : List Ty) (ρ : Nat → Val) (τ : Ty), infer S Γ t = some τ → EnvOk Γ ρ →
      HasTy τ (den F t ρ) := by
  induction t with
  | var i => intro Γ ρ τ h hρ; exact hρ i τ h
  | lit n => intro Γ ρ τ h _; simp [infer] at h; subst h; simp [den, HasTy]
  | succ t ih =>
    intro Γ ρ τ h _; simp only [infer] at h; split at h <;> simp at h; subst h; simp [den, HasTy]
  | natRec n z s ihn ihz ihs =>
    intro Γ ρ τ h hρ
    simp only [infer] at h
    split at h
    · rename_i τz hn hz
      split at h <;> simp at h
      subst h
      exact natIter_ty (ihz _ _ _ hz hρ)
        (fun m r hr => ihs _ _ _ ‹_› (envOk_cons hr (envOk_cons (by simp [HasTy]) hρ))) _
    · simp at h
  | tt => intro Γ ρ τ h _; simp [infer] at h; subst h; simp [den, HasTy]
  | ff => intro Γ ρ τ h _; simp [infer] at h; subst h; simp [den, HasTy]
  | ite c a b ihc iha ihb =>
    intro Γ ρ τ h hρ
    simp only [infer] at h
    split at h
    · rename_i τa τb hc ha hb
      split at h <;> simp at h
      subst h; subst_vars
      simp only [den]; split
      · exact iha _ _ _ ha hρ
      · exact ihb _ _ _ hb hρ
    · simp at h
  | unit => intro Γ ρ τ h _; simp [infer] at h; subst h; simp [den, HasTy]
  | pair a b iha ihb =>
    intro Γ ρ τ h hρ
    simp only [infer] at h
    split at h
    · rename_i α β ha hb; simp at h; subst h
      exact ⟨iha _ _ _ ha hρ, ihb _ _ _ hb hρ⟩
    · simp at h
  | fst p ih =>
    intro Γ ρ τ h hρ
    simp only [infer] at h
    split at h
    · rename_i α β hp; simp at h; subst h
      have := ih _ _ _ hp hρ
      simp only [den]
      revert this; cases den F p ρ <;> simp [HasTy, Val.fst]
      intro h _; exact h
    · simp at h
  | snd p ih =>
    intro Γ ρ τ h hρ
    simp only [infer] at h
    split at h
    · rename_i α β hp; simp at h; subst h
      have := ih _ _ _ hp hρ
      simp only [den]
      revert this; cases den F p ρ <;> simp [HasTy, Val.snd]
    · simp at h
  | nil τ => intro Γ ρ σ h _; simp [infer] at h; subst h; simp [den, HasTy]
  | cons hd tl ihh iht =>
    intro Γ ρ τ h hρ
    simp only [infer] at h
    split at h
    · rename_i α β hh ht
      split at h <;> simp at h
      subst h; subst_vars
      have h1 := ihh _ _ _ hh hρ
      have h2 := hasTy_list (iht _ _ _ ht hρ)
      simp only [den, HasTy, List.mem_cons]
      rintro v (rfl | hv)
      · exact h1
      · exact h2.2 v hv
    · simp at h
  | listRec l z s ihl ihz ihs =>
    intro Γ ρ τ h hρ
    simp only [infer] at h
    split at h
    · rename_i α τz hl hz
      split at h <;> simp at h
      subst h
      have hl' := hasTy_list (ihl _ _ _ hl hρ)
      exact listIter_ty (α := α) (ihz _ _ _ hz hρ)
        (fun hd tl r hh ht hr => ihs _ _ _ ‹_›
          (envOk_cons hr (envOk_cons (by simpa [HasTy] using ht) (envOk_cons hh hρ)))) _ hl'.2
    · simp at h
  | call k a b iha ihb =>
    intro Γ ρ τ h hρ
    simp only [infer] at h
    split at h
    · rename_i α β γ α' β' hk ha hb
      split at h <;> simp at h
      rename_i e; obtain ⟨rfl, rfl⟩ := e
      subst h
      exact hF k _ _ _ _ _ hk (iha _ _ _ ha hρ) (ihb _ _ _ hb hρ)
    · simp at h

/-- A well-typed term is in scope of its context. -/
theorem infer_closedAt (S : Sig) (t : Tm) :
    ∀ (Γ : List Ty) (τ : Ty), infer S Γ t = some τ → t.closedAt Γ.length = true := by
  induction t with
  | var i =>
    intro Γ τ h; simp only [infer] at h; simp only [Tm.closedAt, decide_eq_true_eq]
    exact (List.getElem?_eq_some_iff.1 h).1
  | natRec n z s ihn ihz ihs =>
    intro Γ τ h; simp only [infer] at h
    split at h
    · split at h <;> simp at h
      simp only [Tm.closedAt, Bool.and_eq_true]
      exact ⟨⟨ihn _ _ ‹_›, ihz _ _ ‹_›⟩, (ihs (_ :: _ :: Γ) _ ‹_› : _)⟩
    · simp at h
  | listRec l z s ihl ihz ihs =>
    intro Γ τ h; simp only [infer] at h
    split at h
    · split at h <;> simp at h
      simp only [Tm.closedAt, Bool.and_eq_true]
      exact ⟨⟨ihl _ _ ‹_›, ihz _ _ ‹_›⟩, (ihs (_ :: _ :: _ :: Γ) _ ‹_› : _)⟩
    · simp at h
  | succ t ih =>
    intro Γ τ h; simp only [infer] at h; split at h <;> simp at h
    exact ih _ _ ‹_›
  | ite c a b ihc iha ihb =>
    intro Γ τ h; simp only [infer] at h
    split at h
    · simp only [Tm.closedAt, Bool.and_eq_true]
      exact ⟨⟨ihc _ _ ‹_›, iha _ _ ‹_›⟩, ihb _ _ ‹_›⟩
    · simp at h
  | pair a b iha ihb =>
    intro Γ τ h; simp only [infer] at h
    split at h
    · simp only [Tm.closedAt, Bool.and_eq_true]; exact ⟨iha _ _ ‹_›, ihb _ _ ‹_›⟩
    · simp at h
  | fst p ih =>
    intro Γ τ h; simp only [infer] at h
    split at h
    · exact ih _ _ ‹_›
    · simp at h
  | snd p ih =>
    intro Γ τ h; simp only [infer] at h
    split at h
    · exact ih _ _ ‹_›
    · simp at h
  | cons hd tl ihh iht =>
    intro Γ τ h; simp only [infer] at h
    split at h
    · simp only [Tm.closedAt, Bool.and_eq_true]; exact ⟨ihh _ _ ‹_›, iht _ _ ‹_›⟩
    · simp at h
  | call k a b iha ihb =>
    intro Γ τ h; simp only [infer] at h
    split at h
    · simp only [Tm.closedAt, Bool.and_eq_true]; exact ⟨iha _ _ ‹_›, ihb _ _ ‹_›⟩
    · simp at h
  | _ => intros; rfl

end Gate0
