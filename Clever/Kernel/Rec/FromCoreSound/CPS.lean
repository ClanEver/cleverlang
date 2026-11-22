import Clever.Kernel.Rec.FromCoreSound.Seq

/-!
# Clever.Kernel.Rec.FromCoreSound.CPS — continuation-passing translation (`exprK`, `stmtsK`, `branchesK`, `callK`, `loopK`)

Soundness of the continuation-passing translation (`PEK1`, `PSK1`), supporting:
- `&mut` state passing (`callK`, `evalMutPlace`, `assignPlacePath`)
- early `return` and `break`
- runtime-bound `for` loops and `while` loops (with or without `decreases`)
- full `exprK` / `stmtsK` control flow (`block`, `ite`, `cases`, `&&`/`||`, binary ops, indexed assignment)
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

variable {C : Nat → Val → Res} [NoMore C] {Tot : Nat → Bool} {sf : St} {G : String → Bool}

/-! ## Section 1: String tag injectivity and `FreshDollar` -/

private def fromDigits : List Char → Nat → Nat
  | [], acc => acc
  | c :: cs, acc => fromDigits cs (acc * 10 + (c.toNat - '0'.toNat))

private theorem digitChar_toNat {d : Nat} (hd : d < 10) :
    (Nat.digitChar d).toNat - '0'.toNat = d ∧ '0'.toNat ≤ (Nat.digitChar d).toNat ∧
    (Nat.digitChar d).toNat ≤ '9'.toNat := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem toDigitsCore_spec : ∀ (fuel n : Nat) (ds : List Char), n ≤ fuel →
    fromDigits (Nat.toDigitsCore 10 fuel n ds) 0 = fromDigits ds n ∧
    ∀ c ∈ Nat.toDigitsCore 10 fuel n ds, c ∈ ds ∨ ('0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat)
  | 0, n, ds, hn => by
    have h0 : n = 0 := by omega
    subst h0; exact ⟨by simp [Nat.toDigitsCore], fun c hc => .inl hc⟩
  | fuel + 1, n, ds, hn => by
    simp only [Nat.toDigitsCore]
    have hd : n % 10 < 10 := Nat.mod_lt n (by omega)
    obtain ⟨hd1, hd2, hd3⟩ := digitChar_toNat hd
    by_cases hz : n / 10 = 0
    · simp only [hz, ↓reduceIte, fromDigits, Nat.zero_mul, Nat.zero_add, hd1, List.mem_cons]
      have hmod : n % 10 = n := by omega
      refine ⟨by rw [hmod], fun c hc => ?_⟩
      rcases hc with rfl | hc
      · exact .inr ⟨hd2, hd3⟩
      · exact .inl hc
    · simp only [hz, ↓reduceIte]
      have hlt : n / 10 ≤ fuel := by omega
      obtain ⟨ih1, ih2⟩ := toDigitsCore_spec fuel (n / 10) (Nat.digitChar (n % 10) :: ds) hlt
      refine ⟨?_, fun c hc => ?_⟩
      · rw [ih1]; simp only [fromDigits, hd1]; congr 1; omega
      · rcases ih2 c hc with hc | hc
        · simp only [List.mem_cons] at hc
          rcases hc with rfl | hc
          · exact .inr ⟨hd2, hd3⟩
          · exact .inl hc
        · exact .inr hc

theorem nat_repr_chars (n : Nat) :
    fromDigits (Nat.repr n).toList 0 = n ∧
    ∀ c ∈ (Nat.repr n).toList, '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat := by
  have hspec := toDigitsCore_spec (n + 1) n [] (by omega)
  have hrep : (Nat.repr n).toList = Nat.toDigitsCore 10 (n + 1) n [] := by
    simp [Nat.repr, Nat.toDigits]
  rw [hrep]
  refine ⟨by simpa [fromDigits] using hspec.1, fun c hc => ?_⟩
  rcases hspec.2 c hc with hc | hc
  · cases hc
  · exact hc

theorem nat_repr_inj {a b : Nat} (h : Nat.repr a = Nat.repr b) : a = b := by
  have h1 := (nat_repr_chars a).1
  have h2 := (nat_repr_chars b).1
  rw [h] at h1; exact h1.symm.trans h2

theorem nat_repr_no_dot (n : Nat) : '.' ∉ (Nat.repr n).toList := by
  intro hmem
  obtain ⟨h1, _⟩ := (nat_repr_chars n).2 '.' hmem
  exact absurd h1 (by decide)

private theorem list_split_dot_inj {a b c d : List Char}
    (ha : '.' ∉ a) (hb : '.' ∉ b) (h : a ++ '.' :: c = b ++ '.' :: d) : a = b ∧ c = d := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp only [List.nil_append, List.cons.injEq] at h; exact ⟨rfl, h.2⟩
    | cons y ys =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) hb
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1.symm ▸ List.mem_cons_self) ha
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      obtain ⟨rfl, rfl⟩ := ih (fun hm => ha (List.mem_cons_of_mem _ hm))
        (fun hm => hb (List.mem_cons_of_mem _ hm)) h2
      exact ⟨rfl, rfl⟩

private theorem str_toList_eq {a b : String} (h : a = b) : a.toList = b.toList := congrArg String.toList h

theorem noDollar_prefix (pre suf : String) (hp : pre.toList.head? = some '$') :
    noDollar (pre ++ suf) = false := by
  simp only [noDollar, String.toList_append]
  cases h : pre.toList with
  | nil => rw [h] at hp; cases hp
  | cons c cs => rw [h] at hp; simp only [List.head?_cons, Option.some.injEq] at hp; subst hp; simp

private theorem string_append_toList (a b : String) : (a ++ b).toList = a.toList ++ b.toList := by
  simp [String.toList_append]

private theorem dollar_kind_disj_loop_tmp (id : Nat) (suf : String) (F L : Nat) :
    s!"$loop{id}.{suf}" ≠ s!"$tmp{F}.{L}" := by
  intro h; have := str_toList_eq h
  simp [toString, string_append_toList] at this

private theorem dollar_kind_disj_loop_idx (id : Nat) (suf : String) (F L j : Nat) :
    s!"$loop{id}.{suf}" ≠ s!"$idx{F}.{L}.{j}" := by
  intro h; have := str_toList_eq h
  simp [toString, string_append_toList] at this

private theorem dollar_kind_disj_tmp_idx (F1 L1 F2 L2 j : Nat) :
    s!"$tmp{F1}.{L1}" ≠ s!"$idx{F2}.{L2}.{j}" := by
  intro h; have := str_toList_eq h
  simp [toString, string_append_toList] at this

theorem loop_tag_inj {id1 id2 : Nat} {s1 s2 : String}
    (h : s!"$loop{id1}.{s1}" = s!"$loop{id2}.{s2}") : id1 = id2 ∧ s1 = s2 := by
  have h1 := str_toList_eq h
  simp only [toString, string_append_toList, List.append_assoc] at h1
  have h2 : (Nat.repr id1).toList ++ '.' :: s1.toList = (Nat.repr id2).toList ++ '.' :: s2.toList := by
    simpa [List.cons_append] using h1
  obtain ⟨ha, hb⟩ := list_split_dot_inj (nat_repr_no_dot id1) (nat_repr_no_dot id2) h2
  refine ⟨nat_repr_inj (String.ext_iff.2 ha), String.ext_iff.2 hb⟩

theorem tmp_tag_inj {F1 L1 F2 L2 : Nat}
    (h : s!"$tmp{F1}.{L1}" = s!"$tmp{F2}.{L2}") : F1 = F2 ∧ L1 = L2 := by
  have h1 := str_toList_eq h
  simp only [toString, string_append_toList, List.append_assoc] at h1
  have h2 : (Nat.repr F1).toList ++ '.' :: (Nat.repr L1).toList =
      (Nat.repr F2).toList ++ '.' :: (Nat.repr L2).toList := by
    simpa [List.cons_append] using h1
  obtain ⟨ha, hb⟩ := list_split_dot_inj (nat_repr_no_dot F1) (nat_repr_no_dot F2) h2
  exact ⟨nat_repr_inj (String.ext_iff.2 ha), nat_repr_inj (String.ext_iff.2 hb)⟩

theorem idx_tag_inj {F1 L1 j1 F2 L2 j2 : Nat}
    (h : s!"$idx{F1}.{L1}.{j1}" = s!"$idx{F2}.{L2}.{j2}") : F1 = F2 ∧ L1 = L2 ∧ j1 = j2 := by
  have h1 := str_toList_eq h
  simp only [toString, string_append_toList, List.append_assoc] at h1
  have h2 : (Nat.repr F1).toList ++ '.' :: ((Nat.repr L1).toList ++ '.' :: (Nat.repr j1).toList) =
      (Nat.repr F2).toList ++ '.' :: ((Nat.repr L2).toList ++ '.' :: (Nat.repr j2).toList) := by
    simpa [List.cons_append] using h1
  obtain ⟨ha, hb⟩ := list_split_dot_inj (nat_repr_no_dot F1) (nat_repr_no_dot F2) h2
  obtain ⟨hc, hd⟩ := list_split_dot_inj (nat_repr_no_dot L1) (nat_repr_no_dot L2) hb
  exact ⟨nat_repr_inj (String.ext_iff.2 ha), nat_repr_inj (String.ext_iff.2 hc),
    nat_repr_inj (String.ext_iff.2 hd)⟩

theorem dollarKeyOK_mono {F1 F2 L1 L2 : Nat} {x : String}
    (hF : F1 ≤ F2) (hL : F1 < F2 ∨ L1 ≤ L2) (h : dollarKeyOK F1 L1 x) : dollarKeyOK F2 L2 x := by
  rcases h with h | ⟨id, suf, rfl, hid⟩ | ⟨F, L, rfl, hFL⟩ | ⟨F, L, j, rfl, hFL⟩
  · exact .inl h
  · exact .inr (.inl ⟨id, suf, rfl, by omega⟩)
  · exact .inr (.inr (.inl ⟨F, L, rfl, by omega⟩))
  · exact .inr (.inr (.inr ⟨F, L, j, rfl, by omega⟩))

theorem freshDollar_not_mem_loop {s : St} (hfd : FreshDollar s) {id : Nat} (hid : s.fns.size ≤ id)
    (suf : String) : s!"$loop{id}.{suf}" ∉ s.env.map (·.1) := by
  intro hm
  rw [List.mem_map] at hm
  obtain ⟨p, hp, hpe⟩ := hm
  have hd := hfd p hp
  rw [hpe] at hd
  rcases hd with hnd | ⟨id', suf', heq, hlt⟩ | ⟨F, L, heq, _⟩ | ⟨F, L, j, heq, _⟩
  · have : noDollar s!"$loop{id}.{suf}" = false := by
      have : s!"$loop{id}.{suf}" = "$loop" ++ (toString id ++ "." ++ suf) := by
        simp only [toString, String.append_assoc]
      rw [this]; exact noDollar_prefix "$loop" _ rfl
    rw [this] at hnd; cases hnd
  · obtain ⟨rfl, -⟩ := loop_tag_inj heq; omega
  · exact dollar_kind_disj_loop_tmp id suf F L heq
  · exact dollar_kind_disj_loop_idx id suf F L j heq

theorem freshDollar_not_mem_tmp {s : St} (hfd : FreshDollar s) {F L : Nat}
    (hFL : s.fns.size < F ∨ (s.fns.size = F ∧ s.env.length ≤ L)) :
    s!"$tmp{F}.{L}" ∉ s.env.map (·.1) := by
  intro hm
  rw [List.mem_map] at hm
  obtain ⟨p, hp, hpe⟩ := hm
  have hd := hfd p hp
  rw [hpe] at hd
  rcases hd with hnd | ⟨id', suf', heq, _⟩ | ⟨F', L', heq, hlt⟩ | ⟨F', L', j, heq, _⟩
  · have : noDollar s!"$tmp{F}.{L}" = false := by
      have : s!"$tmp{F}.{L}" = "$tmp" ++ (toString F ++ "." ++ toString L) := by
        simp only [toString, String.append_assoc]
      rw [this]; exact noDollar_prefix "$tmp" _ rfl
    rw [this] at hnd; cases hnd
  · exact dollar_kind_disj_loop_tmp id' suf' F L heq.symm
  · obtain ⟨rfl, rfl⟩ := tmp_tag_inj heq; omega
  · exact dollar_kind_disj_tmp_idx F L F' L' j heq

theorem freshDollar_not_mem_idx {s : St} (hfd : FreshDollar s) {F L j : Nat}
    (hFL : s.fns.size < F ∨ (s.fns.size = F ∧ s.env.length ≤ L)) :
    s!"$idx{F}.{L}.{j}" ∉ s.env.map (·.1) := by
  intro hm
  rw [List.mem_map] at hm
  obtain ⟨p, hp, hpe⟩ := hm
  have hd := hfd p hp
  rw [hpe] at hd
  rcases hd with hnd | ⟨id', suf', heq, _⟩ | ⟨F', L', heq, _⟩ | ⟨F', L', j', heq, hlt⟩
  · have : noDollar s!"$idx{F}.{L}.{j}" = false := by
      have : s!"$idx{F}.{L}.{j}" = "$idx" ++ (toString F ++ "." ++ toString L ++ "." ++ toString j) := by
        simp only [toString, String.append_assoc]
      rw [this]; exact noDollar_prefix "$idx" _ rfl
    rw [this] at hnd; cases hnd
  · exact dollar_kind_disj_loop_idx id' suf' F L j heq.symm
  · exact dollar_kind_disj_tmp_idx F' L' F L j heq.symm
  · obtain ⟨rfl, rfl, -⟩ := idx_tag_inj heq; omega

theorem nodupStr_length_le : ∀ {l1 l2 : List String}, nodupStr l1 = true →
    (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l2, hnd, hsub => by
    simp only [nodupStr, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    have hx : x ∈ l2 := hsub x List.mem_cons_self
    have hsub' : ∀ y ∈ xs, y ∈ l2.erase x := by
      intro y hy
      have hne : y ≠ x := by
        intro heq; subst heq
        have : xs.contains y = true := List.contains_iff_mem.2 hy
        rw [this] at hnd; cases hnd.1
      exact (List.mem_erase_of_ne hne).2 (hsub y (List.mem_cons_of_mem _ hy))
    have hle := nodupStr_length_le hnd.2 hsub'
    have hlen : (l2.erase x).length + 1 = l2.length := by
      rw [List.length_erase_of_mem hx]; have := List.length_pos_of_mem hx; omega
    simp only [List.length_cons]; omega

theorem nodupStr_length_eq {l1 l2 : List String} (h1 : nodupStr l1 = true) (h2 : nodupStr l2 = true)
    (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1.length = l2.length :=
  Nat.le_antisymm (nodupStr_length_le h1 (fun x hx => (heq x).1 hx))
    (nodupStr_length_le h2 (fun x hx => (heq x).2 hx))

theorem env_mem_map_iff_lookup {env : List (String × TT)} {x : String} :
    x ∈ env.map (·.1) ↔ (env.lookup x).isSome = true := by
  induction env with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, List.lookup_cons]
    by_cases hx : x = p.1
    · subst hx; simp
    · have : (x == p.1) = false := by simpa using hx
      simp [hx, this, ih]

theorem envRel_dom_iff {K : List CTy} {A : Env} {ρ : VEnv} {env : List (String × TT)}
    (h : EnvRel C K A ρ env) (x : String) : (ρ.lookup x).isSome = (env.lookup x).isSome := by
  have hx := h x
  cases h1 : ρ.lookup x <;> cases h2 : env.lookup x <;> simp [h1, h2] at hx ⊢

theorem env_filter_not_mem {env : List (String × TT)} {x : String} (h : x ∉ env.map (·.1)) :
    env.filter (·.1 != x) = env := by
  induction env with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : (p.1 != x) = true := by simp [bne, Ne.symm h.1]
    simp [List.filter_cons, hne, ih h.2]

theorem env_filter_length_mem {env : List (String × TT)} {x : String}
    (hnd : nodupStr (env.map (·.1)) = true) (hm : x ∈ env.map (·.1)) :
    (env.filter (·.1 != x)).length + 1 = env.length := by
  induction env with
  | nil => cases hm
  | cons p ps ih =>
    simp only [List.map_cons, nodupStr, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    simp only [List.map_cons, List.mem_cons] at hm
    rcases hm with rfl | hm'
    · simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hnot : p.1 ∉ ps.map (·.1) := by
        intro hmem; have := List.contains_iff_mem.2 hmem; rw [this] at hnd; cases hnd.1
      rw [env_filter_not_mem hnot]
    · have hne : p.1 ≠ x := by
        intro heq; subst heq; have := List.contains_iff_mem.2 hm'; rw [this] at hnd; cases hnd.1
      have hbn : (p.1 != x) = true := by simp [bne, hne]
      simp only [List.filter_cons, hbn, ↓reduceIte, List.length_cons]
      have := ih hnd.2 hm'; omega

theorem freshDollar_bindVar {x : String} {v : TT} {s s' : St} {u : Unit}
    (h : bindVar x v s = .ok (u, s')) (hnd : NodupEnv s) (hfd : FreshDollar s)
    (hx : dollarKeyOK s.fns.size (if x ∈ s.env.map (·.1) then s.env.length else s.env.length + 1) x) :
    FreshDollar s' := by
  have hs' := bindVar_ok h; subst hs'
  have hlen : ((x, v) :: s.env.filter (·.1 != x)).length =
      if x ∈ s.env.map (·.1) then s.env.length else s.env.length + 1 := by
    by_cases hm : x ∈ s.env.map (·.1)
    · simp only [hm, ↓reduceIte, List.length_cons]
      exact env_filter_length_mem hnd hm
    · simp only [hm, ↓reduceIte, List.length_cons, env_filter_not_mem hm]
  have hle : s.env.length ≤ ((x, v) :: s.env.filter (·.1 != x)).length := by rw [hlen]; split <;> omega
  intro p hp
  simp only [List.mem_cons, List.mem_filter] at hp
  rcases hp with rfl | ⟨hp', _⟩
  · simpa [hlen] using hx
  · exact dollarKeyOK_mono (Nat.le_refl _) (.inr hle) (hfd p hp')

/-! ## Section 2: `EnvEq`, hidden-variable congruence, and `evalK` domain preservation -/

/-- Two Core value environments agree on all user (non-`$`) variables. -/
def EnvEq (ρ1 ρ2 : VEnv) : Prop :=
  ∀ x, noDollar x = true → ρ1.lookup x = ρ2.lookup x

theorem EnvEq.refl (ρ : VEnv) : EnvEq ρ ρ := fun _ _ => rfl
theorem EnvEq.symm {ρ1 ρ2 : VEnv} (h : EnvEq ρ1 ρ2) : EnvEq ρ2 ρ1 := fun x hx => (h x hx).symm
theorem EnvEq.trans {ρ1 ρ2 ρ3 : VEnv} (h1 : EnvEq ρ1 ρ2) (h2 : EnvEq ρ2 ρ3) : EnvEq ρ1 ρ3 :=
  fun x hx => (h1 x hx).trans (h2 x hx)

theorem EnvEq.setVar {ρ1 ρ2 : VEnv} (h : EnvEq ρ1 ρ2) (x : String) (v : DV) :
    EnvEq (CoreSem.setVar ρ1 x v) (CoreSem.setVar ρ2 x v) := by
  intro y hy
  rw [lookup_setVar, lookup_setVar]
  by_cases hyx : y = x
  · simp [hyx]
  · simp [hyx, h y hy]

theorem EnvEq.setVar_dollar {ρ : VEnv} {x : String} (hx : noDollar x = false) (v : DV) :
    EnvEq (CoreSem.setVar ρ x v) ρ := by
  intro y hy
  rw [lookup_setVar]
  have hne : y ≠ x := by intro heq; subst heq; rw [hx] at hy; cases hy
  simp [hne]

theorem EnvEq.restore {ρ0 ρ0' ρ1 ρ1' : VEnv} (h0 : EnvEq ρ0 ρ0') (h1 : EnvEq ρ1 ρ1') :
    EnvEq (CoreSem.restore ρ0 ρ1) (CoreSem.restore ρ0' ρ1') := by
  intro x hx
  rw [lookup_restore, lookup_restore, h0 x hx, h1 x hx]

theorem EnvEq.bindTuple {ρ1 ρ2 : VEnv} (h : EnvEq ρ1 ρ2) :
    ∀ ns vs, EnvEq (CoreSem.bindTuple ρ1 ns vs) (CoreSem.bindTuple ρ2 ns vs)
  | [], _ => h
  | (some _, _) :: _, [] => h
  | (none, _) :: _, [] => h
  | (some x, _) :: ns, v :: vs => EnvEq.bindTuple (h.setVar x v) ns vs
  | (none, _) :: ns, _ :: vs => EnvEq.bindTuple h ns vs

theorem dollar_pres_restore {ρ0 ρ1 : VEnv} (h : ∀ x, noDollar x = false → ρ1.lookup x = ρ0.lookup x) :
    ∀ x, noDollar x = false → (CoreSem.restore ρ0 ρ1).lookup x = ρ0.lookup x := by
  intro x hx; rw [lookup_restore, h x hx]; cases ρ0.lookup x <;> rfl

theorem dollar_pres_setVar {ρ : VEnv} {x : String} (hx : noDollar x = true) (v : DV) :
    ∀ z, noDollar z = false → (CoreSem.setVar ρ x v).lookup z = ρ.lookup z := by
  intro z hz
  rw [lookup_setVar]
  have hne : z ≠ x := by intro heq; subst heq; rw [hx] at hz; cases hz
  simp [hne]

theorem dollar_pres_bindTuple : ∀ (ns : List (Option String × CTy)) (vs : List DV) (ρ : VEnv),
    ns.all (fun (nm, _) => match nm with | some x => noDollar x | none => true) = true →
    ∀ z, noDollar z = false → (CoreSem.bindTuple ρ ns vs).lookup z = ρ.lookup z
  | [], _, _, _, _, _ => rfl
  | (some _, _) :: _, [], _, _, _, _ => rfl
  | (none, _) :: _, [], _, _, _, _ => rfl
  | (none, _) :: ns, _ :: vs, ρ, hnd, z, hz => by
    simp only [List.all_cons, Bool.true_and] at hnd
    exact dollar_pres_bindTuple ns vs ρ hnd z hz
  | (some x, _) :: ns, v :: vs, ρ, hnd, z, hz => by
    simp only [List.all_cons, Bool.and_eq_true] at hnd
    rw [CoreSem.bindTuple, dollar_pres_bindTuple ns vs _ hnd.2 z hz, dollar_pres_setVar hnd.1 v z hz]

theorem readPlace_envEq {p : Program} {ρ1 ρ2 : VEnv} (heq : EnvEq ρ1 ρ2) :
    ∀ pl, noDollarPl pl = true → CoreSem.readPlace p ρ1 pl = CoreSem.readPlace p ρ2 pl := by
  intro pl hnd
  cases pl with
  | var _ x _ =>
    simp only [noDollarPl] at hnd
    simp only [CoreSem.readPlace, heq x hnd]
  | const _ _ => rfl
  | field _ base _ _ _ =>
    simp only [noDollarPl] at hnd
    simp only [CoreSem.readPlace, readPlace_envEq heq base hnd]
  | variantField _ base _ _ =>
    simp only [noDollarPl] at hnd
    simp only [CoreSem.readPlace, readPlace_envEq heq base hnd]
  | _ => rfl

/-- Matching outcomes of `evalK`/`execK` under `EnvEq` (with exact `$`-preservation on `ρ1`). -/
def OutEq (ρ0 : VEnv) (o1 o2 : R CoreSem.Out) : Prop :=
  match o1, o2 with
  | .ok (.val v1 ρ1), .ok (.val v2 ρ2) =>
    v1 = v2 ∧ EnvEq ρ1 ρ2 ∧ (∀ z, noDollar z = false → ρ1.lookup z = ρ0.lookup z)
  | .ok (.ret v1 ρ1), .ok (.ret v2 ρ2) =>
    v1 = v2 ∧ EnvEq ρ1 ρ2 ∧ (∀ z, noDollar z = false → ρ1.lookup z = ρ0.lookup z)
  | .ok (.brk ρ1), .ok (.brk ρ2) =>
    EnvEq ρ1 ρ2 ∧ (∀ z, noDollar z = false → ρ1.lookup z = ρ0.lookup z)
  | .trap, .trap => True
  | .err, .err => True
  | _, _ => False

def ValEq (ρ0 : VEnv) (r1 r2 : R (DV × VEnv)) : Prop :=
  match r1, r2 with
  | .ok (v1, ρ1), .ok (v2, ρ2) =>
    v1 = v2 ∧ EnvEq ρ1 ρ2 ∧ (∀ z, noDollar z = false → ρ1.lookup z = ρ0.lookup z)
  | .trap, .trap => True
  | .err, .err => True
  | _, _ => False

def EnvResEq (ρ0 : VEnv) (r1 r2 : R VEnv) : Prop :=
  match r1, r2 with
  | .ok ρ1, .ok ρ2 =>
    EnvEq ρ1 ρ2 ∧ (∀ z, noDollar z = false → ρ1.lookup z = ρ0.lookup z)
  | .trap, .trap => True
  | .err, .err => True
  | _, _ => False

theorem writeMuts_envEq {p : Program} : ∀ ms vs ρ1 ρ2,
    (∀ m ∈ ms, match m with | .var _ x | .index x _ => noDollar x = true) →
    EnvEq ρ1 ρ2 → EnvResEq ρ1 (CoreSem.writeMuts p ρ1 ms vs) (CoreSem.writeMuts p ρ2 ms vs)
  | [], [], ρ1, ρ2, _, heq => ⟨heq, fun _ _ => rfl⟩
  | [], _ :: _, _, _, _, _ => trivial
  | m :: _, [], _, _, _, _ => by cases m <;> trivial
  | .var ty x :: ms, v :: vs, ρ1, ρ2, hnd, heq => by
    have hx : noDollar x = true := hnd (.var ty x) List.mem_cons_self
    have hnd' : ∀ m ∈ ms, match m with | .var _ z | .index z _ => noDollar z = true :=
      fun m hm => hnd m (List.mem_cons_of_mem _ hm)
    simp only [CoreSem.writeMuts]
    split
    · have hrec := writeMuts_envEq (p := p) ms vs (CoreSem.setVar ρ1 x v) (CoreSem.setVar ρ2 x v) hnd' (heq.setVar x v)
      cases h1 : CoreSem.writeMuts p (CoreSem.setVar ρ1 x v) ms vs <;>
      cases h2 : CoreSem.writeMuts p (CoreSem.setVar ρ2 x v) ms vs <;>
        simp only [EnvResEq, h1, h2] at hrec ⊢
      exact ⟨hrec.1, fun z hz => by rw [hrec.2 z hz, dollar_pres_setVar hx v z hz]⟩
    · trivial
  | .index x k :: ms, v :: vs, ρ1, ρ2, hnd, heq => by
    have hx : noDollar x = true := hnd (.index x k) List.mem_cons_self
    have hnd' : ∀ m ∈ ms, match m with | .var _ z | .index z _ => noDollar z = true :=
      fun m hm => hnd m (List.mem_cons_of_mem _ hm)
    simp only [CoreSem.writeMuts, ← heq x hx]
    split; · trivial
    cases hlu : ρ1.lookup x with
    | none => trivial
    | some vx =>
      cases vx with
      | seq e xs =>
        dsimp only
        split
        · split
          · have hrec := writeMuts_envEq (p := p) ms vs (CoreSem.setVar ρ1 x (.seq e (xs.set k v)))
              (CoreSem.setVar ρ2 x (.seq e (xs.set k v))) hnd' (heq.setVar x _)
            cases h1 : CoreSem.writeMuts p (CoreSem.setVar ρ1 x (.seq e (xs.set k v))) ms vs <;>
            cases h2 : CoreSem.writeMuts p (CoreSem.setVar ρ2 x (.seq e (xs.set k v))) ms vs <;>
              simp only [EnvResEq, h1, h2] at hrec ⊢
            exact ⟨hrec.1, fun z hz => by rw [hrec.2 z hz, dollar_pres_setVar hx _ z hz]⟩
          · trivial
        · trivial
      | _ => trivial

/-- `CoreSem.evalK` preserves the exact domain of `ρ` on `.val`, and never removes variables on
`.ret`/`.brk`; `execK`/`execsK`/`evalFor`/`evalWhile` never remove variables from `ρ`. -/
theorem evalK_dom_core (p : Program) : ∀ n,
    (∀ ρ e o, CoreSem.evalK n p ρ e = .ok o →
      match o with
      | .val _ ρ' => ∀ y, (ρ'.lookup y).isSome = (ρ.lookup y).isSome
      | .ret _ ρ' | .brk ρ' => ∀ y, (ρ.lookup y).isSome = true → (ρ'.lookup y).isSome = true) ∧
    (∀ ρ ss o, CoreSem.execsK n p ρ ss = .ok o →
      match o with
      | .val _ ρ' | .ret _ ρ' | .brk ρ' => ∀ y, (ρ.lookup y).isSome = true → (ρ'.lookup y).isSome = true) ∧
    (∀ ρ s o, CoreSem.execK n p ρ s = .ok o →
      match o with
      | .val _ ρ' | .ret _ ρ' | .brk ρ' => ∀ y, (ρ.lookup y).isSome = true → (ρ'.lookup y).isSome = true) ∧
    (∀ ρ x w i hi body o, CoreSem.evalFor n p ρ x w i hi body = .ok o →
      match o with
      | .val _ ρ' | .ret _ ρ' | .brk ρ' => ∀ y, (ρ'.lookup y).isSome = (ρ.lookup y).isSome) ∧
    (∀ ρ c meas first prev body o, CoreSem.evalWhile n p ρ c meas first prev body = .ok o →
      match o with
      | .val _ ρ' | .ret _ ρ' | .brk ρ' => ∀ y, (ρ'.lookup y).isSome = (ρ.lookup y).isSome) := by
  intro n
  induction n with
  | zero =>
    refine ⟨(fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h),
      (fun _ _ _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ _ h => by cases h)⟩
  | succ n ih =>
    obtain ⟨ihek, ihssk, ihsk, ihf, ihw⟩ := ih
    have hek : ∀ ρ e o, CoreSem.evalK (n + 1) p ρ e = .ok o →
        match o with
        | .val _ ρ' => ∀ y, (ρ'.lookup y).isSome = (ρ.lookup y).isSome
        | .ret _ ρ' | .brk ρ' => ∀ y, (ρ.lookup y).isSome = true → (ρ'.lookup y).isSome = true := by
      intro ρ e o h
      cases e with
      | block _ ss r =>
        simp only [CoreSem.evalK] at h
        obtain ⟨o1, h1, h2⟩ := r_bind_ok h
        cases o1 with
        | val _ ρ1 =>
          obtain ⟨o2, h3, h4⟩ := r_bind_ok h2
          simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h4; subst h4
          cases o2 with
          | val v2 ρ2 => intro y; exact lookup_restore_isSome ρ ρ2 y
          | ret v2 ρ2 => intro y hy; rw [lookup_restore_isSome]; exact hy
          | brk ρ2 => intro y hy; rw [lookup_restore_isSome]; exact hy
        | ret v1 ρ1 =>
          simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2
          intro y hy; rw [lookup_restore_isSome]; exact hy
        | brk ρ1 =>
          simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2
          intro y hy; rw [lookup_restore_isSome]; exact hy
      | ite _ c a b =>
        simp only [CoreSem.evalK] at h
        obtain ⟨o1, h1, h2⟩ := r_bind_ok h
        have hd1 := ihek _ _ _ h1
        cases o1 with
        | val v1 ρ1 =>
          cases v1 <;> (try exact absurd h2 r_err_ne)
          rename_i bv; cases bv <;>
            (obtain ⟨o2, _, h3⟩ := r_bind_ok h2
             simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h3; subst h3
             cases o2 with
             | val _ _ => intro y; rw [lookup_restore_isSome, hd1 y]
             | ret _ _ => intro y hy; rw [lookup_restore_isSome, hd1 y]; exact hy
             | brk _ => intro y hy; rw [lookup_restore_isSome, hd1 y]; exact hy)
        | ret v1 ρ1 => simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2; exact hd1
        | brk ρ1 => simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2; exact hd1
      | cases _ s arms d =>
        simp only [CoreSem.evalK] at h
        obtain ⟨o1, h1, h2⟩ := r_bind_ok h
        have hd1 := ihek _ _ _ h1
        cases o1 with
        | val v1 ρ1 =>
          cases v1 <;> (try exact absurd h2 r_err_ne)
          dsimp only at h2
          cases hpk : CoreSem.pick arms _ with
          | some body =>
            rw [hpk] at h2
            obtain ⟨o2, _, h3⟩ := r_bind_ok h2
            simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h3; subst h3
            cases o2 with
            | val _ _ => intro y; rw [lookup_restore_isSome, hd1 y]
            | ret _ _ => intro y hy; rw [lookup_restore_isSome, hd1 y]; exact hy
            | brk _ => intro y hy; rw [lookup_restore_isSome, hd1 y]; exact hy
          | none =>
            rw [hpk] at h2
            cases d with
            | none => exact absurd h2 r_err_ne
            | some body =>
              obtain ⟨o2, _, h3⟩ := r_bind_ok h2
              simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h3; subst h3
              cases o2 with
              | val _ _ => intro y; rw [lookup_restore_isSome, hd1 y]
              | ret _ _ => intro y hy; rw [lookup_restore_isSome, hd1 y]; exact hy
              | brk _ => intro y hy; rw [lookup_restore_isSome, hd1 y]; exact hy
        | _ => exact absurd h2 r_err_ne
      | binary _ _ op a b =>
        cases op with
        | and | or =>
          simp only [CoreSem.evalK] at h
          obtain ⟨o1, h1, h2⟩ := r_bind_ok h
          have hd1 := ihek _ _ _ h1
          cases o1 with
          | val v1 ρ1 =>
            cases v1 <;> (try exact absurd h2 r_err_ne)
            rename_i bv; cases bv
            all_goals first
              | (simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2; exact hd1)
              | (obtain ⟨o2, _, h3⟩ := r_bind_ok h2
                 cases o2 with
                 | val u ρ2 =>
                   cases u <;> (try exact absurd h3 r_err_ne)
                   simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h3; subst h3
                   intro y; rw [lookup_restore_isSome, hd1 y]
                 | ret v2 ρ2 =>
                   simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h3; subst h3
                   intro y hy; rw [lookup_restore_isSome, hd1 y]; exact hy
                 | brk ρ2 =>
                   simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h3; subst h3
                   intro y hy; rw [lookup_restore_isSome, hd1 y]; exact hy)
          | _ => exact absurd h2 r_err_ne
        | _ =>
          simp only [CoreSem.evalK] at h
          obtain ⟨o1, h1, h2⟩ := r_bind_ok h
          have hd1 := ihek _ _ _ h1
          cases o1 with
          | val x ρ1 =>
            obtain ⟨o2, h3, h4⟩ := r_bind_ok h2
            have hd2 := ihek _ _ _ h3
            cases o2 with
            | val y ρ2 =>
              obtain ⟨r, _, h5⟩ := r_bind_ok h4
              simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h5; subst h5
              intro z; rw [hd2 z, hd1 z]
            | ret v2 ρ2 => simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h4; subst h4; intro z hz; exact hd2 z (by rw [hd1 z]; exact hz)
            | brk ρ2 => simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h4; subst h4; intro z hz; exact hd2 z (by rw [hd1 z]; exact hz)
          | ret v1 ρ1 => simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2; exact hd1
          | brk ρ1 => simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2; exact hd1
      | _ =>
        simp only [CoreSem.evalK] at h
        obtain ⟨⟨v1, ρ1⟩, h1, h2⟩ := r_bind_ok h
        simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2
        exact (eval_dom_eq p n).1 _ _ _ _ h1
    refine ⟨hek, ?_, ?_, ?_, ?_⟩
    · intro ρ ss o h
      cases ss with
      | nil =>
        cases n with
        | zero => cases h
        | succ n' => simp only [CoreSem.execsK, Clever.Kernel.CoreSem.R.ok.injEq] at h; subst h; intro _ hy; exact hy
      | cons s ss =>
        simp only [CoreSem.execsK] at h
        obtain ⟨o1, h1, h2⟩ := r_bind_ok h
        have hd1 := ihsk _ _ _ h1
        cases o1 with
        | val _ ρ1 =>
          have hd2 := ihssk _ _ _ h2
          cases o <;> (intro y hy; exact hd2 y (hd1 y hy))
        | ret v1 ρ1 => simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2; exact hd1
        | brk ρ1 => simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2; exact hd1
    · intro ρ s o h
      cases s with
      | «let» _ x _ _ init =>
        simp only [CoreSem.execK] at h
        obtain ⟨o1, h1, h2⟩ := r_bind_ok h
        have hd1 := ihek _ _ _ h1
        cases o1 with
        | val v1 ρ1 =>
          simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2
          intro y hy; rw [lookup_setVar]
          by_cases hyx : y = x <;> simp [hyx, hd1 y, hy]
        | ret v1 ρ1 => simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2; exact hd1
        | brk ρ1 => simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2; exact hd1
      | assign _ pl value =>
        cases pl with
        | var _ x _ =>
          simp only [CoreSem.execK] at h
          obtain ⟨o1, h1, h2⟩ := r_bind_ok h
          have hd1 := ihek _ _ _ h1
          cases o1 with
          | val v1 ρ1 =>
            simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2
            intro y hy; rw [lookup_setVar]
            by_cases hyx : y = x <;> simp [hyx, hd1 y, hy]
          | ret v1 ρ1 => simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2; exact hd1
          | brk ρ1 => simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2; exact hd1
        | index _ _ base i _ =>
          cases base with
          | var _ x _ =>
            simp only [CoreSem.execK] at h
            cases hlu : ρ.lookup x with
            | none => rw [hlu] at h; exact absurd h r_err_ne
            | some vx =>
              cases vx <;> (try (rw [hlu] at h; exact absurd h r_err_ne))
              rw [hlu] at h
              obtain ⟨o0, h1, h2⟩ := r_bind_ok h
              have hd1 := ihek _ _ _ h1
              cases o0 with
              | val iv ρ1 =>
                obtain ⟨k, _, h3⟩ := r_bind_ok h2
                split at h3
                · obtain ⟨o2, h4, h5⟩ := r_bind_ok h3
                  have hd2 := ihek _ _ _ h4
                  cases o2 with
                  | val v2 ρ2 =>
                    dsimp only at h5
                    cases hlu2 : ρ2.lookup x with
                    | none => rw [hlu2] at h5; exact absurd h5 r_err_ne
                    | some vx2 =>
                      rw [hlu2] at h5
                      cases vx2 <;> (try exact absurd h5 r_err_ne)
                      dsimp only at h5
                      split at h5
                      · split at h5
                        · simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h5; subst h5
                          intro y hy; rw [lookup_setVar]
                          by_cases hyx : y = x <;> simp [hyx, hd2 y, hd1 y, hy]
                        · exact absurd h5 r_err_ne
                      · exact absurd h5 r_trap_ne
                  | ret v2 ρ2 => simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h5; subst h5; intro y hy; exact hd2 y (by rw [hd1 y]; exact hy)
                  | brk ρ2 => simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h5; subst h5; intro y hy; exact hd2 y (by rw [hd1 y]; exact hy)
                · exact absurd h3 r_trap_ne
              | ret v1 ρ1 => simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2; exact hd1
              | brk ρ1 => simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2; exact hd1
          | _ =>
            simp only [CoreSem.execK] at h
            obtain ⟨ρ1, h1, h2⟩ := r_bind_ok h
            simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2
            intro y hy
            exact (hasScope_core p [y] n).2.2.1 ρ _ ρ1 (fun z hz => by simp at hz; subst hz; exact hy) h1 y List.mem_cons_self
        | _ =>
          simp only [CoreSem.execK] at h
          obtain ⟨ρ1, h1, h2⟩ := r_bind_ok h
          simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2
          intro y hy
          exact (hasScope_core p [y] n).2.2.1 ρ _ ρ1 (fun z hz => by simp at hz; subst hz; exact hy) h1 y List.mem_cons_self
      | expr _ e | ret _ e =>
        simp only [CoreSem.execK] at h
        obtain ⟨o1, h1, h2⟩ := r_bind_ok h
        have hd1 := ihek _ _ _ h1
        cases o1 with
        | val v1 ρ1 => simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2; intro y hy; rw [hd1 y]; exact hy
        | ret v1 ρ1 => simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2; exact hd1
        | brk ρ1 => simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2; exact hd1
      | brk _ => simp only [CoreSem.execK, pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h; subst h; intro _ hy; exact hy
      | forRange _ x w lo hi body =>
        simp only [CoreSem.execK] at h
        obtain ⟨⟨lv, ρ1⟩, h1, h2⟩ := r_bind_ok h
        obtain ⟨⟨hv, ρ2⟩, h3, h4⟩ := r_bind_ok h2
        cases lv <;> (try exact absurd h4 r_err_ne)
        cases hv <;> (try exact absurd h4 r_err_ne)
        dsimp only at h4; split at h4
        · have hdf := ihf _ _ _ _ _ _ _ h4
          have hd1 := (eval_dom_eq p n).1 _ _ _ _ h1
          have hd2 := (eval_dom_eq p n).1 _ _ _ _ h3
          cases o <;> (intro y hy; rw [hdf y, hd2 y, hd1 y]; exact hy)
        · exact absurd h4 r_err_ne
      | «while» _ c meas body =>
        simp only [CoreSem.execK] at h
        have hdw := ihw _ _ _ _ _ _ _ h
        cases o <;> (intro y hy; rw [hdw y]; exact hy)
      | _ =>
        simp only [CoreSem.execK] at h
        obtain ⟨ρ1, h1, h2⟩ := r_bind_ok h
        simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2
        intro y hy
        exact (hasScope_core p [y] n).2.2.1 ρ _ ρ1 (fun z hz => by simp at hz; subst hz; exact hy) h1 y List.mem_cons_self
    · intro ρ x w i hi body o h
      simp only [CoreSem.evalFor] at h
      split at h
      · obtain ⟨o1, _, h2⟩ := r_bind_ok h
        cases o1 with
        | val _ ρ1 =>
          have hdf := ihf _ _ _ _ _ _ _ h2
          cases o <;> (intro y; rw [hdf y, lookup_restore_isSome])
        | brk ρ1 => simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2; intro y; exact lookup_restore_isSome ρ ρ1 y
        | ret v1 ρ1 => simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2; intro y; exact lookup_restore_isSome ρ ρ1 y
      · simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h; subst h; intro; rfl
    · intro ρ c meas first prev body o h
      simp only [CoreSem.evalWhile] at h
      obtain ⟨⟨cv, ρ1⟩, h1, h2⟩ := r_bind_ok h
      have hd1 := (eval_dom_eq p n).1 _ _ _ _ h1
      cases cv <;> (try exact absurd h2 r_err_ne)
      rename_i bv; cases bv
      · simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h2; subst h2; exact hd1
      · cases meas with
        | none =>
          obtain ⟨o1, _, h3⟩ := r_bind_ok h2
          cases o1 with
          | val _ ρ2 =>
            have hdw := ihw _ _ _ _ _ _ _ h3
            cases o <;> (intro y; rw [hdw y, lookup_restore_isSome, hd1 y])
          | brk ρ2 => simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h3; subst h3; intro y; rw [lookup_restore_isSome, hd1 y]
          | ret v2 ρ2 => simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h3; subst h3; intro y; rw [lookup_restore_isSome, hd1 y]
        | some m =>
          obtain ⟨⟨mv, ρ2⟩, h3, h4⟩ := r_bind_ok h2
          have hd2 := (eval_dom_eq p n).1 _ _ _ _ h3
          cases mv <;> (try exact absurd h4 r_err_ne)
          dsimp only at h4; split at h4
          · obtain ⟨o1, _, h5⟩ := r_bind_ok h4
            cases o1 with
            | val _ ρ3 =>
              have hdw := ihw _ _ _ _ _ _ _ h5
              cases o <;> (intro y; rw [hdw y, lookup_restore_isSome, hd2 y, hd1 y])
            | brk ρ3 => simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h5; subst h5; intro y; rw [lookup_restore_isSome, hd2 y, hd1 y]
            | ret v3 ρ3 => simp only [pure, Clever.Kernel.CoreSem.pure_ok, Clever.Kernel.CoreSem.R.ok.injEq] at h5; subst h5; intro y; rw [lookup_restore_isSome, hd2 y, hd1 y]
          · exact absurd h4 r_trap_ne

/-! ### Fuel monotonicity for `CoreSem.eval` and lifting `evalK` on control-free expressions -/

theorem eval_mono_core (p : Program) : ∀ n1 n2, n1 ≤ n2 →
    (∀ ρ e, CoreSem.eval n1 p ρ e ≠ .err → CoreSem.eval n2 p ρ e = CoreSem.eval n1 p ρ e) ∧
    (∀ ρ es, CoreSem.evals n1 p ρ es ≠ .err → CoreSem.evals n2 p ρ es = CoreSem.evals n1 p ρ es) ∧
    (∀ ρ ss, CoreSem.execs n1 p ρ ss ≠ .err → CoreSem.execs n2 p ρ ss = CoreSem.execs n1 p ρ ss) ∧
    (∀ ρ s, CoreSem.exec n1 p ρ s ≠ .err → CoreSem.exec n2 p ρ s = CoreSem.exec n1 p ρ s) ∧
    (∀ ρ x w cur k body, CoreSem.evalForUnroll n1 p ρ x w cur k body ≠ .err →
      CoreSem.evalForUnroll n2 p ρ x w cur k body = CoreSem.evalForUnroll n1 p ρ x w cur k body) ∧
    (∀ ρ args, CoreSem.evalArgsMut n1 p ρ args ≠ .err → CoreSem.evalArgsMut n2 p ρ args = CoreSem.evalArgsMut n1 p ρ args) ∧
    (∀ f vs, CoreSem.callFnMut n1 p f vs ≠ .err → CoreSem.callFnMut n2 p f vs = CoreSem.callFnMut n1 p f vs) ∧
    (∀ ρ rs, CoreSem.checkReqs n1 p ρ rs ≠ .err → CoreSem.checkReqs n2 p ρ rs = CoreSem.checkReqs n1 p ρ rs) ∧
    (∀ ρ e, CoreSem.evalK n1 p ρ e ≠ .err → CoreSem.evalK n2 p ρ e = CoreSem.evalK n1 p ρ e) ∧
    (∀ ρ ss, CoreSem.execsK n1 p ρ ss ≠ .err → CoreSem.execsK n2 p ρ ss = CoreSem.execsK n1 p ρ ss) ∧
    (∀ ρ s, CoreSem.execK n1 p ρ s ≠ .err → CoreSem.execK n2 p ρ s = CoreSem.execK n1 p ρ s) ∧
    (∀ ρ x w i hi body, CoreSem.evalFor n1 p ρ x w i hi body ≠ .err →
      CoreSem.evalFor n2 p ρ x w i hi body = CoreSem.evalFor n1 p ρ x w i hi body) ∧
    (∀ ρ c meas first prev body, CoreSem.evalWhile n1 p ρ c meas first prev body ≠ .err →
      CoreSem.evalWhile n2 p ρ c meas first prev body = CoreSem.evalWhile n1 p ρ c meas first prev body) := by
  intro n1
  induction n1 with
  | zero =>
    intro n2 _
    exact ⟨fun _ _ h => absurd rfl h, fun _ _ h => absurd rfl h, fun _ _ h => absurd rfl h,
      fun _ _ h => absurd rfl h, fun _ _ _ _ _ _ h => absurd rfl h, fun _ _ h => absurd rfl h,
      fun _ _ h => absurd rfl h, fun _ _ h => absurd rfl h, fun _ _ h => absurd rfl h,
      fun _ _ h => absurd rfl h, fun _ _ h => absurd rfl h, fun _ _ _ _ _ _ h => absurd rfl h,
      fun _ _ _ _ _ _ h => absurd rfl h⟩
  | succ n1 ih =>
    intro n2 hle
    cases n2 with
    | zero => omega
    | succ n2 =>
      obtain ⟨ihe, ihes, ihss, ihs, ihfu, iham, ihcf, ihcr, ihek, ihssk, ihsk, ihf, ihw⟩ := ih n2 (by omega)
      have bind_mono : ∀ {α β} {a1 a2 : R α} {f1 f2 : α → R β},
          (a1 ≠ .err → a2 = a1) → (∀ x, a1 = .ok x → f1 x ≠ .err → f2 x = f1 x) →
          (a1 >>= f1) ≠ .err → (a2 >>= f2) = (a1 >>= f1) := by
        intro α β a1 a2 f1 f2 ha hf hne
        cases h1 : a1 with
        | err => rw [h1, Clever.Kernel.CoreSem.err_bind] at hne; exact absurd rfl hne
        | trap => rw [ha (by rw [h1]; exact fun h => by cases h), h1, Clever.Kernel.CoreSem.trap_bind, Clever.Kernel.CoreSem.trap_bind]
        | ok x =>
          rw [ha (by rw [h1]; exact fun h => by cases h), h1, Clever.Kernel.CoreSem.ok_bind, Clever.Kernel.CoreSem.ok_bind]
          rw [h1, Clever.Kernel.CoreSem.ok_bind] at hne
          exact hf x h1 hne
      have he : ∀ ρ e, CoreSem.eval (n1 + 1) p ρ e ≠ .err → CoreSem.eval (n2 + 1) p ρ e = CoreSem.eval (n1 + 1) p ρ e := by
        intro ρ e hne
        cases e with
        | lit _ _ | boolLit _ _ | unit _ | var _ _ _ | const _ _ | unreachable _ | unwrapFail _ _ | ofPlace _ _ => rfl
        | unary _ op a =>
          simp only [CoreSem.eval] at hne ⊢
          exact bind_mono (ihe ρ a) (fun _ _ _ => rfl) hne
        | binary _ _ op a b =>
          cases op with
          | and =>
            simp only [CoreSem.eval] at hne ⊢
            refine bind_mono (ihe ρ a) (fun ⟨v, ρ1⟩ _ h => ?_) hne
            cases v with
            | bool bv => cases bv with
              | false => rfl
              | true => exact bind_mono (ihe ρ1 b) (fun _ _ _ => rfl) h
            | _ => rfl
          | or =>
            simp only [CoreSem.eval] at hne ⊢
            refine bind_mono (ihe ρ a) (fun ⟨v, ρ1⟩ _ h => ?_) hne
            cases v with
            | bool bv => cases bv with
              | true => rfl
              | false => exact bind_mono (ihe ρ1 b) (fun _ _ _ => rfl) h
            | _ => rfl
          | _ =>
            simp only [CoreSem.eval] at hne ⊢
            exact bind_mono (ihe ρ a) (fun ⟨_, ρ1⟩ _ h => bind_mono (ihe ρ1 b) (fun _ _ _ => rfl) h) hne
        | cast t k a =>
          simp only [CoreSem.eval] at hne ⊢
          by_cases hc : (a.ty.isSInt || t.isSInt) = true
          · simp [hc]
          · simp only [hc, ↓reduceIte] at hne ⊢
            exact bind_mono (ihe ρ a) (fun _ _ _ => rfl) hne
        | ite _ c a b =>
          simp only [CoreSem.eval] at hne ⊢
          refine bind_mono (ihe ρ c) (fun ⟨v, ρ1⟩ _ h => ?_) hne
          cases v with
          | bool bv => cases bv <;> exact bind_mono (ihe ρ1 _) (fun _ _ _ => rfl) h
          | _ => rfl
        | block _ ss r =>
          simp only [CoreSem.eval] at hne ⊢
          exact bind_mono (ihss ρ ss) (fun ρ1 _ h => bind_mono (ihe ρ1 r) (fun _ _ _ => rfl) h) hne
        | tuple _ es | record _ _ es | construct _ _ es | arrayLit _ es =>
          simp only [CoreSem.eval] at hne ⊢
          exact bind_mono (ihes ρ es) (fun _ _ _ => rfl) hne
        | field _ recv _ _ _ | variantField _ recv _ _ | arrayRepeat _ recv _ =>
          simp only [CoreSem.eval] at hne ⊢
          exact bind_mono (ihe ρ recv) (fun _ _ _ => rfl) hne
        | cases _ s arms d =>
          simp only [CoreSem.eval] at hne ⊢
          refine bind_mono (ihe ρ s) (fun ⟨v, ρ1⟩ _ h => ?_) hne
          cases v with
          | vnt _ k _ =>
            dsimp only at h ⊢
            cases hpk : CoreSem.pick arms k with
            | some body => rw [hpk] at h; exact bind_mono (ihe ρ1 body) (fun _ _ _ => rfl) h
            | none => rw [hpk] at h; cases d with | none => rfl | some body => exact bind_mono (ihe ρ1 body) (fun _ _ _ => rfl) h
          | _ => rfl
        | call _ _ f args =>
          simp only [CoreSem.eval] at hne ⊢
          refine bind_mono (iham ρ args) (fun ⟨vs, ms, ρ1⟩ _ h => ?_) hne
          by_cases hm : ms.isEmpty = true
          · simp only [hm, ↓reduceIte] at h ⊢
            exact bind_mono (ihcf f vs) (fun _ _ _ => rfl) h
          · simp only [hm, ↓reduceIte] at h ⊢
            exact bind_mono (ihcf f vs) (fun _ _ _ => rfl) h
        | index _ _ arr i _ =>
          simp only [CoreSem.eval] at hne ⊢
          exact bind_mono (ihe ρ arr) (fun ⟨_, ρ1⟩ _ h => bind_mono (ihe ρ1 i) (fun _ _ _ => rfl) h) hne
        | sliceOp t _ op pls args _ =>
          simp only [CoreSem.eval] at hne ⊢
          split
          · rfl
          · rfl
          · rfl
          · exact bind_mono (ihe ρ _) (fun _ _ _ => rfl) hne
          · rfl
          · rfl
          · exact bind_mono (ihe ρ _) (fun _ _ _ => rfl) hne
          · rename_i x _ _
            dsimp only at hne
            cases hlu : ρ.lookup x with
            | none => rfl
            | some vx => rw [hlu] at hne; cases vx <;> first | rfl | exact bind_mono (ihe ρ _) (fun _ _ _ => rfl) hne
          · rfl
          · rename_i x _ _
            dsimp only at hne
            cases hlu : ρ.lookup x with
            | none => rfl
            | some vx => rw [hlu] at hne; cases vx <;> first | rfl | exact bind_mono (ihe ρ _) (fun _ _ _ => rfl) hne
          · rename_i x _ _ _
            dsimp only at hne
            cases hlu : ρ.lookup x with
            | none => rfl
            | some vx => rw [hlu] at hne; cases vx <;> first | rfl | exact bind_mono (ihe ρ _) (fun ⟨_, ρ1⟩ _ h => bind_mono (ihe ρ1 _) (fun _ _ _ => rfl) h) hne
          · rename_i x _ _ _
            dsimp only at hne
            cases hlu : ρ.lookup x with
            | none => rfl
            | some vx => rw [hlu] at hne; cases vx <;> first | rfl | exact bind_mono (ihe ρ _) (fun ⟨_, ρ1⟩ _ h => bind_mono (ihe ρ1 _) (fun _ _ _ => rfl) h) hne
          · rfl
          · rename_i x _ _ _
            dsimp only at hne
            cases hlu : ρ.lookup x with
            | none => rfl
            | some vx => rw [hlu] at hne; cases vx <;> first | rfl | exact bind_mono (ihe ρ _) (fun ⟨_, ρ1⟩ _ h => bind_mono (ihe ρ1 _) (fun _ _ _ => rfl) h) hne
          · rfl
          · rename_i x _ _
            dsimp only at hne
            cases hlu : ρ.lookup x with
            | none => rfl
            | some vx => rw [hlu] at hne; cases vx <;> first | rfl | exact bind_mono (ihe ρ _) (fun _ _ _ => rfl) hne
          · rfl
        | intrinsic _ _ _ | prim _ _ _ => rfl
      refine ⟨he, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro ρ es hne
        cases es with
        | nil => rfl
        | cons e es =>
          simp only [CoreSem.evals] at hne ⊢
          exact bind_mono (ihe ρ e) (fun r _ h => bind_mono (ihes r.2 es) (fun _ _ _ => rfl) h) hne
      · intro ρ ss hne
        cases ss with
        | nil => rfl
        | cons s ss =>
          simp only [CoreSem.execs] at hne ⊢
          exact bind_mono (ihs ρ s) (fun ρ1 _ h => ihss ρ1 ss h) hne
      · intro ρ s hne
        cases s with
        | «let» _ _ _ _ e | expr _ e | letTuple _ _ e =>
          simp only [CoreSem.exec] at hne ⊢
          exact bind_mono (ihe ρ e) (fun _ _ _ => rfl) hne
        | assign _ pl e =>
          cases pl with
          | var _ _ _ =>
            simp only [CoreSem.exec] at hne ⊢
            exact bind_mono (ihe ρ e) (fun _ _ _ => rfl) hne
          | index _ _ base i _ =>
            cases base with
            | var _ x _ =>
              simp only [CoreSem.exec] at hne ⊢
              cases hlu : ρ.lookup x with
              | none => rfl
              | some vx =>
                rw [hlu] at hne
                cases vx with
                | seq _ xs =>
                  refine bind_mono (ihe ρ i) (fun r _ h => bind_mono (fun _ => rfl) (fun k _ h2 => ?_) h) hne
                  split <;> rename_i hc
                  · simp only [hc, ↓reduceIte] at h2
                    exact bind_mono (ihe r.2 e) (fun _ _ _ => rfl) h2
                  · rfl
                | _ => rfl
            | _ => rfl
          | _ => rfl
        | forRange _ x w lo hi body =>
          cases lo with
          | lit _ a =>
            cases hi with
            | lit _ b =>
              simp only [CoreSem.exec] at hne ⊢
              split <;> rename_i hc
              · simp only [hc, ↓reduceIte] at hne
                exact bind_mono (ihfu ρ x w a (b - a) body) (fun _ _ _ => rfl) hne
              · rfl
            | _ => rfl
          | _ => rfl
        | _ => rfl
      · intro ρ x w cur k body hne
        cases k with
        | zero => rfl
        | succ k =>
          simp only [CoreSem.evalForUnroll] at hne ⊢
          exact bind_mono (ihss (CoreSem.setVar ρ x (.word w cur)) body)
            (fun ρ1 _ h => ihfu ρ1 x w (cur + 1) k body h) hne
      · intro ρ args hne
        cases args with
        | nil => rfl
        | cons a as =>
          cases a with
          | val e | refTemp e =>
            simp only [CoreSem.evalArgsMut] at hne ⊢
            exact bind_mono (ihe ρ e) (fun r _ h => bind_mono (iham r.2 as) (fun _ _ _ => rfl) h) hne
          | ref pl =>
            simp only [CoreSem.evalArgsMut] at hne ⊢
            exact bind_mono (fun _ => rfl) (fun _ _ h => bind_mono (iham ρ as) (fun _ _ _ => rfl) h) hne
          | refMut pl =>
            cases pl with
            | var _ x _ =>
              simp only [CoreSem.evalArgsMut] at hne ⊢
              cases hlu : ρ.lookup x with
              | none => rfl
              | some _ => rw [hlu] at hne; exact bind_mono (iham ρ as) (fun _ _ _ => rfl) hne
            | index _ _ base i _ =>
              cases base with
              | var _ x _ =>
                simp only [CoreSem.evalArgsMut] at hne ⊢
                cases hlu : ρ.lookup x with
                | none => rfl
                | some vx =>
                  rw [hlu] at hne
                  cases vx with
                  | seq _ xs =>
                    refine bind_mono (ihe ρ i) (fun r _ h => bind_mono (fun _ => rfl) (fun k _ h2 => ?_) h) hne
                    cases hget : xs[k]? with
                    | none => rfl
                    | some v =>
                      rw [hget] at h2
                      dsimp only at h2 ⊢
                      split <;> rename_i hc
                      · simp only [hc, ↓reduceIte] at h2
                        exact bind_mono (iham r.2 as) (fun _ _ _ => rfl) h2
                      · rfl
                  | _ => rfl
              | _ => rfl
            | _ => rfl
      · intro f vs hne
        simp only [CoreSem.callFnMut] at hne ⊢
        cases hf : p.findFunc? f with
        | none => rfl
        | some fn =>
          rw [hf] at hne
          dsimp only at hne ⊢
          split <;> rename_i hc
          · rfl
          · simp only [hc, ↓reduceIte] at hne
            cases hbd : fn.body with
            | none => rfl
            | some body =>
              rw [hbd] at hne
              exact bind_mono (ihcr _ fn.requires) (fun ρ _ h => bind_mono (ihek ρ body) (fun _ _ _ => rfl) h) hne
      · intro ρ rs hne
        cases rs with
        | nil => rfl
        | cons r rs =>
          simp only [CoreSem.checkReqs] at hne ⊢
          refine bind_mono (ihe ρ r.clause) (fun res _ h => ?_) hne
          cases hres : res.1 with
          | bool bv =>
            rw [hres] at h
            cases bv with | false => rfl | true => exact ihcr res.2 rs h
          | _ => rfl
      · intro ρ e hne
        cases e with
        | block _ ss r =>
          simp only [CoreSem.evalK] at hne ⊢
          refine bind_mono (ihssk ρ ss) (fun o _ h => ?_) hne
          cases o with
          | val _ ρ1 => exact bind_mono (ihek ρ1 r) (fun _ _ _ => rfl) h
          | _ => rfl
        | ite _ c a b =>
          simp only [CoreSem.evalK] at hne ⊢
          refine bind_mono (ihek ρ c) (fun o _ h => ?_) hne
          cases o with
          | val v ρ1 =>
            cases v with
            | bool bv => cases bv <;> exact bind_mono (ihek ρ1 _) (fun _ _ _ => rfl) h
            | _ => rfl
          | _ => rfl
        | cases _ s arms d =>
          simp only [CoreSem.evalK] at hne ⊢
          refine bind_mono (ihek ρ s) (fun o _ h => ?_) hne
          cases o with
          | val v ρ1 =>
            cases v with
            | vnt _ k _ =>
              dsimp only at h ⊢
              cases hp : CoreSem.pick arms k with
              | some body =>
                rw [hp] at h
                exact bind_mono (ihek ρ1 body) (fun _ _ _ => rfl) h
              | none =>
                rw [hp] at h
                cases d with
                | none => rfl
                | some body => exact bind_mono (ihek ρ1 body) (fun _ _ _ => rfl) h
            | _ => rfl
          | _ => rfl
        | binary _ _ op a b =>
          cases op with
          | and =>
            simp only [CoreSem.evalK] at hne ⊢
            refine bind_mono (ihek ρ a) (fun o _ h => ?_) hne
            cases o with
            | val v ρ1 =>
              cases v with
              | bool bv => cases bv with | false => rfl | true => exact bind_mono (ihek ρ1 b) (fun _ _ _ => rfl) h
              | _ => rfl
            | _ => rfl
          | or =>
            simp only [CoreSem.evalK] at hne ⊢
            refine bind_mono (ihek ρ a) (fun o _ h => ?_) hne
            cases o with
            | val v ρ1 =>
              cases v with
              | bool bv => cases bv with | true => rfl | false => exact bind_mono (ihek ρ1 b) (fun _ _ _ => rfl) h
              | _ => rfl
            | _ => rfl
          | _ =>
            simp only [CoreSem.evalK] at hne ⊢
            refine bind_mono (ihek ρ a) (fun o _ h => ?_) hne
            cases o with
            | val x ρ1 => exact bind_mono (ihek ρ1 b) (fun _ _ _ => rfl) h
            | _ => rfl
        | _ =>
          simp only [CoreSem.evalK] at hne ⊢
          exact bind_mono (ihe ρ _) (fun _ _ _ => rfl) hne
      · intro ρ ss hne
        cases ss with
        | nil =>
          cases n1 with
          | zero => simp [CoreSem.execsK] at hne
          | succ n1' =>
            cases n2 with
            | zero => omega
            | succ n2' => rfl
        | cons s ss =>
          simp only [CoreSem.execsK] at hne ⊢
          refine bind_mono (ihsk ρ s) (fun o _ h => ?_) hne
          cases o with
          | val _ ρ1 => exact ihssk ρ1 ss h
          | _ => rfl
      · intro ρ s hne
        cases s with
        | «let» _ _ _ _ e | expr _ e | ret _ e =>
          simp only [CoreSem.execK] at hne ⊢
          exact bind_mono (ihek ρ e) (fun _ _ _ => rfl) hne
        | assign _ pl e =>
          cases pl with
          | var _ _ _ =>
            simp only [CoreSem.execK] at hne ⊢
            exact bind_mono (ihek ρ e) (fun _ _ _ => rfl) hne
          | index _ _ base i _ =>
            cases base with
            | var _ x _ =>
              simp only [CoreSem.execK] at hne ⊢
              cases hlu : ρ.lookup x with
              | none => rfl
              | some vx =>
                rw [hlu] at hne
                cases vx with
                | seq _ xs =>
                  refine bind_mono (ihek ρ i) (fun o0 _ h => ?_) hne
                  cases o0 with
                  | val iv ρ1 =>
                    refine bind_mono (fun _ => rfl) (fun k _ h2 => ?_) h
                    split <;> rename_i hc
                    · simp only [hc, ↓reduceIte] at h2
                      exact bind_mono (ihek ρ1 e) (fun _ _ _ => rfl) h2
                    · rfl
                  | _ => rfl
                | _ => rfl
            | _ =>
              simp only [CoreSem.execK] at hne ⊢
              exact bind_mono (ihs ρ _) (fun _ _ _ => rfl) hne
          | _ =>
            simp only [CoreSem.execK] at hne ⊢
            exact bind_mono (ihs ρ _) (fun _ _ _ => rfl) hne
        | brk _ => rfl
        | forRange _ x w lo hi body =>
          simp only [CoreSem.execK] at hne ⊢
          refine bind_mono (ihe ρ lo) (fun r1 _ h => bind_mono (ihe r1.2 hi) (fun r2 _ h2 => ?_) h) hne
          cases hr1 : r1.1 with
          | word wl a =>
            cases hr2 : r2.1 with
            | word wh b =>
              rw [hr1, hr2] at h2
              dsimp only at h2 ⊢
              split <;> rename_i hc
              · simp only [hc, ↓reduceIte] at h2
                exact ihf r2.2 x w a b body h2
              · rfl
            | _ => rfl
          | _ => rfl
        | «while» _ c meas body =>
          simp only [CoreSem.execK] at hne ⊢
          exact ihw ρ c meas true 0 body hne
        | _ =>
          simp only [CoreSem.execK] at hne ⊢
          exact bind_mono (ihs ρ _) (fun _ _ _ => rfl) hne
      · intro ρ x w i hi body hne
        simp only [CoreSem.evalFor] at hne ⊢
        split <;> rename_i hc
        · simp only [hc, ↓reduceIte] at hne
          refine bind_mono (ihssk (CoreSem.setVar ρ x (.word w i)) body) (fun o _ h => ?_) hne
          cases o with
          | val _ ρ1 => exact ihf (CoreSem.restore ρ ρ1) x w (i + 1) hi body h
          | _ => rfl
        · rfl
      · intro ρ c meas first prev body hne
        simp only [CoreSem.evalWhile] at hne ⊢
        refine bind_mono (ihe ρ c) (fun r1 _ h => ?_) hne
        cases hr1 : r1.1 with
        | bool bv =>
          rw [hr1] at h
          cases bv with
          | false => rfl
          | true =>
            cases meas with
            | none =>
              refine bind_mono (ihssk r1.2 body) (fun o _ h2 => ?_) h
              cases o with
              | val _ ρ2 => exact ihw (CoreSem.restore r1.2 ρ2) c none false 0 body h2
              | _ => rfl
            | some m =>
              refine bind_mono (ihe r1.2 m) (fun r2 _ h2 => ?_) h
              cases hr2 : r2.1 with
              | word _ cur =>
                rw [hr2] at h2
                dsimp only at h2 ⊢
                split <;> rename_i hc
                · simp only [hc, ↓reduceIte] at h2
                  refine bind_mono (ihssk r2.2 body) (fun o _ h3 => ?_) h2
                  cases o with
                  | val _ ρ3 => exact ihw (CoreSem.restore r2.2 ρ3) c (some m) false cur body h3
                  | _ => rfl
                · rfl
              | _ => rfl
        | _ => rfl

/-! ## Section 3: CPS translation primitives (`visible_of_nodup`, `restoreScope_ok`, `localsTuple_ok`, `ctlData_ok`, `mkJoin_ok`) -/

theorem visible_of_nodup : ∀ {env : List (String × TT)}, nodupStr (env.map (·.1)) = true → visible env = env
  | [], _ => rfl
  | (x, t) :: rest, h => by
    simp only [List.map_cons, nodupStr, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [visible, visible_of_nodup h.2]
    have hnot : x ∉ rest.map (·.1) := by
      intro hm; have := List.contains_iff_mem.2 hm; rw [this] at h; cases h.1
    rw [env_filter_not_mem hnot]

theorem restoreScope_ok {names : List String} {s s' : St} {u : Unit}
    (h : restoreScope names s = .ok (u, s')) :
    s' = { s with env := s.env.filter fun (n, _) => names.contains n } :=
  modify_ok h

theorem lookup_filter_contains {env : List (String × TT)} {names : List String} (x : String) :
    (env.filter fun (n, _) => names.contains n).lookup x =
      if names.contains x then env.lookup x else none := by
  induction env with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨k, v⟩
    simp only [List.filter_cons]
    by_cases hxp : x = k
    · subst hxp
      cases hc : names.contains x
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, ih]
      · simp only [↓reduceIte, List.lookup, beq_self_eq_true]
    · have hbe : (x == k) = false := by simpa using hxp
      cases hc : names.contains k
      · simp only [Bool.false_eq_true, ↓reduceIte, ih, List.lookup, hbe]
      · simp only [↓reduceIte, List.lookup, hbe, ih]

theorem envRel_restoreScope {K : List CTy} {A : Env} {ρ0 ρ1 : VEnv} {env0 env1 : List (String × TT)}
    (h0 : EnvRel C K A ρ0 env0) (h1 : EnvRel C K A ρ1 env1)
    (hdom : ∀ x, (ρ0.lookup x).isSome = true → (ρ1.lookup x).isSome = true) :
    EnvRel C K A (CoreSem.restore ρ0 ρ1) (env1.filter fun (n, _) => (env0.map (·.1)).contains n) := by
  intro x
  rw [lookup_restore, lookup_filter_contains]
  have h0x := h0 x
  have h1x := h1 x
  cases hl0 : ρ0.lookup x with
  | none =>
    rw [hl0] at h0x
    have hne0 : env0.lookup x = none := by cases he : env0.lookup x <;> simp_all
    have hnc : (env0.map (·.1)).contains x = false := by
      cases hc : (env0.map (·.1)).contains x
      · rfl
      · have := env_mem_map_iff_lookup.1 (List.contains_iff_mem.1 hc)
        rw [hne0] at this; cases this
    simp only [hnc, Bool.false_eq_true, ↓reduceIte]
  | some v0 =>
    rw [hl0] at h0x
    have hne0 : (env0.lookup x).isSome = true := by cases he : env0.lookup x <;> simp_all
    have hc : (env0.map (·.1)).contains x = true := List.contains_iff_mem.2 (env_mem_map_iff_lookup.2 hne0)
    simp only [hc, ↓reduceIte]
    have h1some : (ρ1.lookup x).isSome = true := hdom x (by simp [hl0])
    cases hl1 : ρ1.lookup x with
    | none => rw [hl1] at h1some; cases h1some
    | some v1 =>
      rw [hl1] at h1x
      cases he1 : env1.lookup x with
      | none => rw [he1] at h1x; exact h1x.elim
      | some t1 => rw [he1] at h1x; exact h1x

theorem freshDollar_restoreScope {s0 s1 : St}
    (hnd0 : NodupEnv s0) (hnd1 : NodupEnv s1) (hfd0 : FreshDollar s0)
    (hF : s0.fns.size ≤ s1.fns.size)
    (hsub : ∀ x ∈ s0.env.map (·.1), x ∈ s1.env.map (·.1)) :
    FreshDollar { s1 with env := s1.env.filter fun (n, _) => (s0.env.map (·.1)).contains n } := by
  let env' := s1.env.filter fun (n, _) => (s0.env.map (·.1)).contains n
  have hnd' : nodupStr (env'.map (·.1)) = true := nodupStr_filter_aux hnd1
  have hmem_iff : ∀ x, x ∈ env'.map (·.1) ↔ x ∈ s0.env.map (·.1) := by
    intro x
    constructor
    · intro hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact List.contains_iff_mem.1 (List.mem_filter.1 hp).2
    · intro hx
      obtain ⟨p, hp, hpe⟩ := List.mem_map.1 (hsub x hx)
      rw [← hpe] at hx
      exact List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, List.contains_iff_mem.2 hx⟩, hpe⟩
  have hlen : env'.length = s0.env.length := by
    have := nodupStr_length_eq hnd' hnd0 hmem_iff
    simpa [List.length_map] using this
  intro p hp
  have hpm : p.1 ∈ s0.env.map (·.1) := (hmem_iff p.1).1 (List.mem_map.2 ⟨p, hp, rfl⟩)
  obtain ⟨q, hq, hqp⟩ := List.mem_map.1 hpm
  have hd0 := hfd0 q hq
  rw [hqp] at hd0
  exact dollarKeyOK_mono hF (.inr (by change s0.env.length ≤ env'.length; omega)) hd0

theorem localsTuple_ok {names : List String} {extra : List Tm} {s s' : St} {t : Tm}
    (h : localsTuple names extra s = .ok (t, s')) :
    s' = s ∧ ∃ vs : List TT,
      Forall2 (fun x v => s.env.lookup x = some v) names vs ∧
      t = tupleTm (vs.map (·.tm) ++ extra) := by
  simp only [localsTuple] at h
  obtain ⟨ts, s1, h1, h2⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok h2
  suffices ∀ (ns : List String) (s0 s1 : St) (ts : List Tm),
      (ns.mapM (fun n => do pure (← lookupVar n).tm) : M (List Tm)) s0 = .ok (ts, s1) →
      s1 = s0 ∧ ∃ vs : List TT, Forall2 (fun x v => s0.env.lookup x = some v) ns vs ∧ ts = vs.map (·.tm) by
    obtain ⟨rfl, vs, hvs, rfl⟩ := this names s s' ts h1
    exact ⟨rfl, vs, hvs, rfl⟩
  intro ns
  induction ns with
  | nil =>
    intro s0 s1 ts hm; rw [List.mapM_nil] at hm; obtain ⟨rfl, rfl⟩ := pure_ok hm
    exact ⟨rfl, [], trivial, rfl⟩
  | cons n ns ih =>
    intro s0 s1 ts hm
    rw [List.mapM_cons] at hm
    obtain ⟨tm, sa, h1a, h2a⟩ := bind_ok hm
    obtain ⟨v, sb, hlu, hp⟩ := bind_ok h1a
    obtain ⟨rfl, rfl⟩ := pure_ok hp
    obtain ⟨h_eq, hlu⟩ := lookupVar_ok hlu
    subst h_eq
    obtain ⟨tms, sc, h3a, h4a⟩ := bind_ok h2a
    obtain ⟨rfl, rfl⟩ := pure_ok h4a
    obtain ⟨rfl, vs, hvs, rfl⟩ := ih _ _ tms h3a
    exact ⟨rfl, v :: vs, ⟨hlu, hvs⟩, rfl⟩

theorem localsTuple_vals {K : List CTy} {A : Env} {ρ : VEnv} {env : List (String × TT)}
    (hρ : EnvRel C K A ρ env) : ∀ {ns : List String} {vs : List TT},
    Forall2 (fun x v => env.lookup x = some v) ns vs →
    ∃ dvs : List DV, Forall2 (Rel C K A) dvs vs ∧
      Forall2 (fun x dv => ρ.lookup x = some dv) ns dvs
  | [], [], _ => ⟨[], trivial, trivial⟩
  | n :: ns, v :: vs, ⟨hlu, hrest⟩ => by
    have hnx := hρ n
    rw [hlu] at hnx
    cases hρn : ρ.lookup n with
    | none => rw [hρn] at hnx; exact hnx.elim
    | some dv =>
      rw [hρn] at hnx
      obtain ⟨dvs, hrel, hlook⟩ := localsTuple_vals hρ hrest
      exact ⟨dv :: dvs, ⟨hnx, hrel⟩, ⟨hρn, hlook⟩⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem valsOf_for_env {ρ : VEnv} : ∀ (env : List (String × TT)) (dvs : List DV),
    Forall2 (fun x dv => ρ.lookup x = some dv) (env.map (·.1)) dvs →
    valsOf ρ env = dvs
  | [], [], _ => rfl
  | (x, t) :: rest, dv :: dvs, ⟨h1, h2⟩ => by
    simp only [valsOf, List.map_cons, h1, Option.getD_some]
    exact congrArg (dv :: ·) (valsOf_for_env rest dvs h2)
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem ctlData_ok {state final : RTy} {s s' : St} {d : Nat}
    (h : ctlData state final s = .ok (d, s')) :
    d = s.datas.size ∧
    s' = { s with datas := s.datas.push (.adt s!"$ctl{s.datas.size}" [], [state, final]) } := by
  simp only [ctlData] at h
  obtain ⟨st, s1, hg, h1⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := get_ok hg
  obtain ⟨_, s2, hm, h2⟩ := bind_ok h1; have := modify_ok hm; subst this
  obtain ⟨rfl, rfl⟩ := pure_ok h2
  exact ⟨rfl, rfl⟩

theorem ctlData_step {state final : RTy} {s s' : St} {d : Nat}
    (h : ctlData state final s = .ok (d, s')) :
    Step s s' ∧ s'.env = s.env ∧ s'.eff = s.eff ∧ s'.fns = s.fns ∧
    s'.userFns = s.userFns ∧ s'.helpers = s.helpers ∧ s'.cert = s.cert ∧ s'.memo = s.memo := by
  obtain ⟨rfl, rfl⟩ := ctlData_ok h
  refine ⟨⟨⟨[(.adt s!"$ctl{s.datas.size}" [], [state, final])], by simp [Array.toList_push]⟩,
    ⟨[], by simp⟩, FP.of_eq rfl rfl rfl rfl rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `mkJoin` pushes a new non-user function entry `i = s.fns.size`, builds its body over the
unpacked locals (when `withLocals`) and `extraTys`, and closes the frame. -/
theorem mkJoin_ok [Unf C sf] {name : String} {resTy : RTy} {withLocals : Bool} {extraTys : List RTy}
    {body : Nat → List TT → M Tm} {s s' : St} {i : Nat} {ls : List String}
    (h : mkJoin name resTy withLocals extraTys body s = .ok ((i, ls), s')) :
    let locals := if withLocals then visible s.env else []
    let tys := locals.map (·.2.ty) ++ extraTys
    let n := tys.length
    let nm := s!"{name}${s.fns.size}"
    let sPush : St := { s with fns := s.fns.push (nm, { arg := tupleTy tys, ret := resTy, body := .trap resTy }) }
    let env' := locals.zipIdx.map fun ((x, v), j) => (x, (⟨proj n j (.var 0), v.ty⟩ : TT))
    let extras := extraTys.zipIdx.map fun (T, j) => (⟨proj n (locals.length + j) (.var 0), T⟩ : TT)
    let sBody0 : St := { sPush with env := env', eff := #[] }
    i = s.fns.size ∧ ls = locals.map (·.1) ∧
    ∃ (b : Tm) (inner : St),
      body i extras sBody0 = .ok (b, inner) ∧
      s' = { inner with env := sPush.env, eff := sPush.eff, memo := sPush.memo,
                        fns := inner.fns.set! i (nm, { arg := tupleTy tys, ret := resTy, body := b }) } := by
  simp only [mkJoin] at h
  obtain ⟨st0, s0, hg0, h1⟩ := bind_ok h; obtain ⟨rfl, rfl⟩ := get_ok hg0
  obtain ⟨_, s1, hm1, h2⟩ := bind_ok h1; have := modify_ok hm1; subst this
  obtain ⟨sv, s2, hg2, h3⟩ := bind_ok h2; obtain ⟨rfl, rfl⟩ := get_ok hg2
  obtain ⟨_, s3, hs3, h4⟩ := bind_ok h3; have := set_ok hs3; subst this
  obtain ⟨b, s4, hb, h5⟩ := bind_ok h4
  obtain ⟨_, s5, hchk, h6⟩ := bind_ok h5; rw [checkSize_ok hchk] at h6
  obtain ⟨inner, s6, hg6, h7⟩ := bind_ok h6; obtain ⟨h_in, h_s6⟩ := get_ok hg6; rw [h_in, h_s6] at h7
  obtain ⟨_, s7, hs7, h8⟩ := bind_ok h7; have := set_ok hs7; subst this
  obtain ⟨hp, rfl⟩ := pure_ok h8
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  exact ⟨rfl, rfl, b, s4, hb, rfl⟩

/-- Closing a `mkJoin` frame given `KF sBody0 inner` and `GS sBody0 inner` yields `KF s s'`,
`GS s s'`, and `GQ` inside the body frame. -/
theorem mkJoin_close {p : Program} {s s' inner : St} {nm : String}
    {argT retT : RTy} {bTm : Tm} {env' : List (String × TT)}
    (hs' : s' = { inner with env := s.env, eff := s.eff, memo := s.memo,
                             fns := inner.fns.set! s.fns.size (nm, { arg := argT, ret := retT, body := bTm }) })
    (kfB : KF { s with fns := s.fns.push (nm, { arg := argT, ret := retT, body := .trap retT }), env := env', eff := #[] } inner)
    (gsB : GS C Tot sf p { s with fns := s.fns.push (nm, { arg := argT, ret := retT, body := .trap retT }), env := env', eff := #[] } inner) :
    KF s s' ∧ GS C Tot sf p s s' ∧
    (∀ K O, GQ Tot sf O s s' K →
      GQ Tot sf (s.fns.size :: O) { s with fns := s.fns.push (nm, { arg := argT, ret := retT, body := .trap retT }), env := env', eff := #[] } inner K ∧
      sf.fns[s.fns.size]? = some (nm, { arg := argT, ret := retT, body := bTm })) := by
  let sPush : St := { s with fns := s.fns.push (nm, { arg := argT, ret := retT, body := .trap retT }) }
  let sBody0 : St := { sPush with env := env', eff := #[] }
  have hszA : s.fns.size < sBody0.fns.size := by simp [sBody0, sPush]
  have hsameA : ∀ j, j < s.fns.size → sBody0.fns[j]? = s.fns[j]? := by
    intro j hj; simp [sBody0, sPush, Array.getElem?_push, hj, Nat.ne_of_lt hj]
  have hAi : inner.fns[s.fns.size]? = some (nm, { arg := argT, ret := retT, body := .trap retT }) := by
    rw [kfB.fns.same s.fns.size hszA]; simp [sBody0, sPush, Array.getElem?_push_size]
  have hdA : DExt s sBody0 := ⟨[], by simp [sBody0, sPush]⟩
  have kfA : KF s sBody0 := ⟨hdA, ⟨Nat.le_of_lt hszA, hsameA, fun _ _ h => h,
    ⟨[], by simp [sBody0, sPush]⟩, fun _ _ h => .inl h, fun _ h => .inl h, by simp [sBody0, sPush],
    fun _ _ h => .inl h⟩⟩
  have hkf : KF s s' :=
    kf_frame_close (X := (nm, { arg := argT, ret := retT, body := bTm }))
      hdA hszA hsameA (fun _ _ h => h) ⟨[], by simp [sBody0, sPush]⟩
      (fun _ _ h => .inl h) (fun _ h => .inl h) (fun _ _ h => .inl h) kfB
      (by rw [hs']) (by rw [hs']) (by rw [hs']) (by rw [hs'])
      (.inl (by rw [hs'])) (by rw [hs']) (by rw [hAi]; rfl)
  have hqFrame : ∀ K O, GQ Tot sf O s s' K →
      GQ Tot sf (s.fns.size :: O) sBody0 inner K ∧
      sf.fns[s.fns.size]? = some (nm, { arg := argT, ret := retT, body := bTm }) := by
    intro K O hq
    have hqB := hq.frame (X := (nm, { arg := argT, ret := retT, body := bTm }))
      kfA hszA kfB (by rw [hs']) (by rw [hs']) (by rw [hs']) (by rw [hs'])
      (.inl (by rw [hs'])) (by rw [hAi]; rfl)
    have hlt : s.fns.size < inner.fns.size := Nat.lt_of_lt_of_le hszA kfB.fns.size
    have hnotO : s.fns.size ∉ O := fun hm => Nat.lt_irrefl _ (hq.open_lt _ hm)
    refine ⟨hqB, ?_⟩
    rw [hq.ext.same s.fns.size (by simp [hs', hlt]) hnotO]
    simp [hs', Array.getElem?_setIfInBounds, hlt]
  refine ⟨hkf, fun K O hq hdok hhok hgood => ?_, hqFrame⟩
  have hqB := (hqFrame K O hq).1
  have hgoodA : Good C sf p K (s.fns.size :: O) sBody0 := by
    intro g j hgi hO m hc
    simp only [List.mem_cons, not_or] at hO
    exact hgood g j hgi hO.2 m (hc.of_fp kfA.fns)
  exact Good.of_nonUser_frame (sA := sBody0) hq rfl hszA kfB (by rw [hs']) (gsB K (s.fns.size :: O) hqB hdok hhok hgoodA)

/-! ## Section 4: Fragment compatibility (`fragKE_of_not_k`, `fragKS_of_not_k`) -/

private theorem fragKArgs_of_not_k {p : Program} :
    ∀ args, fragKArgs G args = true → callNeedsJoin p "" args = false → argsCtl args = false → fragArgs G args = true
  | [], _, _, _ => rfl
  | a :: as, hf, hnj, hctl => by
    simp only [fragKArgs, Bool.and_eq_true] at hf
    simp only [callNeedsJoin, List.any_cons, Bool.or_eq_false_iff] at hnj
    simp only [argsCtl, Bool.or_eq_false_iff] at hctl
    simp only [fragArgs, Bool.and_eq_true]
    refine ⟨?_, fragKArgs_of_not_k (p := p) as hf.2 hnj.2 hctl.2⟩
    cases a with
    | val e | refTemp e => exact hf.1
    | ref pl => exact hf.1
    | refMut _ => simp at hnj

theorem fragKE_of_not_k {p : Program} :
    (∀ e, fragKE G e = true → exprK? p e = false → fragE G e = true) ∧
    (∀ arms, fragKArms G arms = true → armsK? p arms = false → fragArms G arms = true) ∧
    (∀ o, fragKOpt G o = true → optK? p o = false → fragOpt G o = true) ∧
    (∀ s, fragKS G s = true → stmtK? p s = false → fragS G s = true) ∧
    (∀ ss, fragKSs G ss = true → stmtsK? p ss = false → fragSs G ss = true) := by
  suffices h :
      (∀ (e : Expr), fragKE G e = true → exprK? p e = false → fragE G e = true) ∧
      (∀ (arms : List CaseArm), fragKArms G arms = true → armsK? p arms = false → fragArms G arms = true) ∧
      (∀ (o : Option Expr), fragKOpt G o = true → optK? p o = false → fragOpt G o = true) ∧
      (∀ (s : Stmt), fragKS G s = true → stmtK? p s = false → fragS G s = true) ∧
      (∀ (ss : List Stmt), fragKSs G ss = true → stmtsK? p ss = false → fragSs G ss = true) from h
  have aux : ∀ sz,
      (∀ e : Expr, sizeOf e < sz → fragKE G e = true → exprK? p e = false → fragE G e = true) ∧
      (∀ arms : List CaseArm, sizeOf arms < sz → fragKArms G arms = true → armsK? p arms = false → fragArms G arms = true) ∧
      (∀ o : Option Expr, sizeOf o < sz → fragKOpt G o = true → optK? p o = false → fragOpt G o = true) ∧
      (∀ s : Stmt, sizeOf s < sz → fragKS G s = true → stmtK? p s = false → fragS G s = true) ∧
      (∀ ss : List Stmt, sizeOf ss < sz → fragKSs G ss = true → stmtsK? p ss = false → fragSs G ss = true) := by
    intro sz
    induction sz with
    | zero => exact ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
    | succ sz ih =>
      obtain ⟨ihe, iha, iho, ihs, ihss⟩ := ih
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro e hsz hf hk
        cases e with
        | lit _ _ | boolLit _ _ | unit _ | var _ _ _ | const _ _ | unreachable _ | unwrapFail _ _
        | unary _ _ _ | cast _ _ _ | tuple _ _ | record _ _ _ | field _ _ _ _ _
        | construct _ _ _ | variantField _ _ _ _ | ofPlace _ _ | arrayLit _ _ | arrayRepeat _ _ _
        | index _ _ _ _ _ | sliceOp _ _ _ _ _ _ =>
          simpa [fragKE, fragE] using hf
        | binary _ _ op a b =>
          simp only [exprK?, Bool.or_eq_false_iff] at hk
          simp only [fragKE, fragE] at hf ⊢
          by_cases hoa : (op == .and || op == .or) = true
          · simp only [hoa, ↓reduceIte, Bool.and_eq_true] at hf
            have hop : opOK op = true := by cases op <;> (try cases hoa) <;> rfl
            simp [hop, hf.1, ihe b (by simp at hsz; omega) hf.2 hk.2]
          · simp only [hoa, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hf
            simp [hf.1.1, ihe a (by simp at hsz; omega) hf.1.2 hk.1, ihe b (by simp at hsz; omega) hf.2 hk.2]
        | ite _ c a b =>
          simp only [exprK?, Bool.or_eq_false_iff] at hk
          simp only [fragKE, fragE, Bool.and_eq_true] at hf ⊢
          exact ⟨⟨hf.1.1, ihe a (by simp at hsz; omega) hf.1.2 hk.1.2⟩, ihe b (by simp at hsz; omega) hf.2 hk.2⟩
        | block _ ss r =>
          simp only [exprK?, Bool.or_eq_false_iff] at hk
          simp only [fragKE, fragE, Bool.and_eq_true] at hf ⊢
          exact ⟨ihss ss (by simp at hsz; omega) hf.1 hk.1, ihe r (by simp at hsz; omega) hf.2 hk.2⟩
        | cases _ sc arms d =>
          simp only [exprK?, Bool.or_eq_false_iff] at hk
          simp only [fragKE, fragE, Bool.and_eq_true] at hf ⊢
          exact ⟨⟨⟨⟨hf.1.1.1.1, hf.1.1.1.2⟩, iha arms (by simp at hsz; omega) hf.1.1.2 hk.1.2⟩,
            iho d (by simp at hsz; omega) hf.1.2 hk.2⟩, hf.2⟩
        | call _ _ g args =>
          simp only [exprK?, Bool.or_eq_false_iff] at hk
          simp only [fragKE, fragE, Bool.and_eq_true] at hf ⊢
          exact ⟨hf.1, fragKArgs_of_not_k (p := p) args hf.2 (by simpa [callNeedsJoin] using hk.1) hk.2⟩
        | intrinsic _ _ _ | prim _ _ _ => simp [fragKE] at hf
      · intro arms hsz hf hk
        cases arms with
        | nil => rfl
        | cons arm rest =>
          cases arm with
          | mk vs b =>
            simp only [armsK?, Bool.or_eq_false_iff] at hk
            simp only [fragKArms, fragArms, Bool.and_eq_true] at hf ⊢
            exact ⟨ihe b (by simp at hsz; omega) hf.1 hk.1, iha rest (by simp at hsz; omega) hf.2 hk.2⟩
      · intro o hsz hf hk
        cases o with
        | none => rfl
        | some e =>
          simp only [optK?] at hk
          simp only [fragKOpt, fragOpt] at hf ⊢
          exact ihe e (by simp at hsz; omega) hf hk
      · intro s hsz hf hk
        cases s with
        | «let» _ _ _ _ e | expr _ e =>
          simp only [stmtK?] at hk
          simp only [fragKS, fragS] at hf ⊢
          exact ihe e (by simp at hsz; omega) hf hk
        | letTuple _ _ e =>
          simpa [fragKS, fragS] using hf
        | assign _ pl e =>
          simp only [stmtK?] at hk
          cases pl with
          | var _ _ _ =>
            simp only [fragKS, fragS] at hf ⊢
            exact ihe e (by simp at hsz; omega) hf hk
          | index _ _ base i _ =>
            cases base with
            | var _ _ _ =>
              simp only [fragKS, fragS, Bool.and_eq_true] at hf ⊢
              exact ⟨hf.1, ihe e (by simp at hsz; omega) hf.2 hk⟩
            | _ => simp [fragKS] at hf
          | _ => simp [fragKS] at hf
        | forRange _ x w lo hi body =>
          simp only [stmtK?, Bool.or_eq_false_iff] at hk
          cases lo with
          | lit _ a =>
            cases hi with
            | lit _ b =>
              simp only [decide_eq_false_iff_not, Nat.not_lt] at hk
              simp only [fragKS, fragS, Bool.and_eq_true, decide_eq_true_eq] at hf ⊢
              exact ⟨hk.1, ihss body (by simp at hsz; omega) hf.2 hk.2⟩
            | _ => simp at hk
          | _ => simp at hk
        | ret _ _ | brk _ | «while» _ _ _ _ => simp [stmtK?, stmtCtl] at hk
        | forChunks _ _ _ _ _ => simp [fragKS] at hf
      · intro ss hsz hf hk
        cases ss with
        | nil => rfl
        | cons s rest =>
          simp only [stmtsK?, Bool.or_eq_false_iff] at hk
          simp only [fragKSs, fragSs, Bool.and_eq_true] at hf ⊢
          exact ⟨ihs s (by simp at hsz; omega) hf.1 hk.1, ihss rest (by simp at hsz; omega) hf.2 hk.2⟩
  exact ⟨fun e => (aux (sizeOf e + 1)).1 e (Nat.lt_succ_self _),
    fun a => (aux (sizeOf a + 1)).2.1 a (Nat.lt_succ_self _),
    fun o => (aux (sizeOf o + 1)).2.2.1 o (Nat.lt_succ_self _),
    fun s => (aux (sizeOf s + 1)).2.2.2.1 s (Nat.lt_succ_self _),
    fun ss => (aux (sizeOf ss + 1)).2.2.2.2 ss (Nat.lt_succ_self _)⟩

/-! ## Section 5: `fragE_to_fragKE`, `noDollar_envEq_core`, `evalK_lift_sub`, `freshDollar_of_envRel` -/

theorem fragArgs_to_fragKArgs {G : String → Bool} : ∀ args, fragArgs G args = true → fragKArgs G args = true
  | [], _ => rfl
  | a :: as, h => by
    cases a with
    | val e | refTemp e | ref pl =>
      simp only [fragArgs, fragArg, fragKArgs, fragKArg, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, fragArgs_to_fragKArgs as h.2⟩
    | refMut _ => simp [fragArgs, fragArg] at h

theorem fragE_to_fragKE {G : String → Bool} :
    (∀ e, fragE G e = true → fragKE G e = true) ∧
    (∀ arms, fragArms G arms = true → fragKArms G arms = true) ∧
    (∀ o, fragOpt G o = true → fragKOpt G o = true) ∧
    (∀ s, fragS G s = true → fragKS G s = true) ∧
    (∀ ss, fragSs G ss = true → fragKSs G ss = true) := by
  have aux : ∀ bound,
      (∀ e, sizeOf e < bound → fragE G e = true → fragKE G e = true) ∧
      (∀ arms, sizeOf arms < bound → fragArms G arms = true → fragKArms G arms = true) ∧
      (∀ o, sizeOf o < bound → fragOpt G o = true → fragKOpt G o = true) ∧
      (∀ s, sizeOf s < bound → fragS G s = true → fragKS G s = true) ∧
      (∀ ss, sizeOf ss < bound → fragSs G ss = true → fragKSs G ss = true) := by
    intro bound
    induction bound with
    | zero => exact ⟨fun _ h => by omega, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
    | succ bound ih =>
      obtain ⟨ihe, iha, iho, ihs, ihss⟩ := ih
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro e hsz hf
        cases e with
        | lit _ _ | boolLit _ _ | unit _ | var _ _ _ | const _ _ | unreachable _ | unwrapFail _ _
        | unary _ _ _ | field _ _ _ _ _ | variantField _ _ _ _ | arrayRepeat _ _ _ | cast _ _ _
        | tuple _ _ | record _ _ _ | construct _ _ _ | arrayLit _ _ | ofPlace _ _ | index _ _ _ _ _ | sliceOp _ _ _ _ _ _ =>
          exact hf
        | binary _ _ op a b =>
          simp only [fragE, Bool.and_eq_true] at hf
          simp only [fragKE]
          split
          · simp only [Bool.and_eq_true]
            exact ⟨hf.1.2, ihe b (by simp at hsz; omega) hf.2⟩
          · simp only [Bool.and_eq_true]
            exact ⟨⟨hf.1.1, ihe a (by simp at hsz; omega) hf.1.2⟩, ihe b (by simp at hsz; omega) hf.2⟩
        | ite _ c a b =>
          simp only [fragE, fragKE, Bool.and_eq_true] at hf ⊢
          exact ⟨⟨hf.1.1, ihe a (by simp at hsz; omega) hf.1.2⟩, ihe b (by simp at hsz; omega) hf.2⟩
        | block _ ss r =>
          simp only [fragE, fragKE, Bool.and_eq_true] at hf ⊢
          exact ⟨ihss ss (by simp at hsz; omega) hf.1, ihe r (by simp at hsz; omega) hf.2⟩
        | cases _ sc arms d =>
          simp only [fragE, fragKE, Bool.and_eq_true] at hf ⊢
          exact ⟨⟨⟨⟨hf.1.1.1.1, hf.1.1.1.2⟩, iha arms (by simp at hsz; omega) hf.1.1.2⟩,
            iho d (by simp at hsz; omega) hf.1.2⟩, hf.2⟩
        | call _ _ g args =>
          simp only [fragE, fragKE, Bool.and_eq_true] at hf ⊢
          exact ⟨hf.1, fragArgs_to_fragKArgs args hf.2⟩
        | intrinsic _ _ _ | prim _ _ _ => simp [fragE] at hf
      · intro arms hsz hf
        cases arms with
        | nil => rfl
        | cons arm rest =>
          cases arm with
          | mk vs b =>
            simp only [fragArms, fragKArms, Bool.and_eq_true] at hf ⊢
            exact ⟨ihe b (by simp at hsz; omega) hf.1, iha rest (by simp at hsz; omega) hf.2⟩
      · intro o hsz hf
        cases o with
        | none => rfl
        | some e =>
          simp only [fragOpt, fragKOpt] at hf ⊢
          exact ihe e (by simp at hsz; omega) hf
      · intro s hsz hf
        cases s with
        | «let» _ _ _ _ e | expr _ e =>
          simp only [fragS, fragKS] at hf ⊢; exact ihe e (by simp at hsz; omega) hf
        | letTuple _ _ e => exact hf
        | assign _ pl e =>
          cases pl with
          | var _ _ _ => simp only [fragS, fragKS] at hf ⊢; exact ihe e (by simp at hsz; omega) hf
          | index _ _ base i _ =>
            cases base with
            | var _ _ _ =>
              simp only [fragS, fragKS, Bool.and_eq_true] at hf ⊢
              exact ⟨hf.1, ihe e (by simp at hsz; omega) hf.2⟩
            | _ => simp [fragS] at hf
          | _ => simp [fragS] at hf
        | forRange _ _ _ lo hi body =>
          cases lo with
          | lit _ a =>
            cases hi with
            | lit _ b =>
              simp only [fragS, fragKS, fragE, Bool.and_eq_true, Bool.true_and] at hf ⊢
              exact ihss body (by simp at hsz; omega) hf.2
            | _ => simp [fragS] at hf
          | _ => simp [fragS] at hf
        | _ => simp [fragS] at hf
      · intro ss hsz hf
        cases ss with
        | nil => rfl
        | cons s rest =>
          simp only [fragSs, fragKSs, Bool.and_eq_true] at hf ⊢
          exact ⟨ihs s (by simp at hsz; omega) hf.1, ihss rest (by simp at hsz; omega) hf.2⟩
  exact ⟨fun e => (aux (sizeOf e + 1)).1 e (Nat.lt_succ_self _),
    fun a => (aux (sizeOf a + 1)).2.1 a (Nat.lt_succ_self _),
    fun o => (aux (sizeOf o + 1)).2.2.1 o (Nat.lt_succ_self _),
    fun s => (aux (sizeOf s + 1)).2.2.2.1 s (Nat.lt_succ_self _),
    fun ss => (aux (sizeOf ss + 1)).2.2.2.2 ss (Nat.lt_succ_self _)⟩

def ValsEq (ρ0 : VEnv) (r1 r2 : R (List DV × VEnv)) : Prop :=
  match r1, r2 with
  | .ok (vs1, ρ1), .ok (vs2, ρ2) =>
    vs1 = vs2 ∧ EnvEq ρ1 ρ2 ∧ (∀ z, noDollar z = false → ρ1.lookup z = ρ0.lookup z)
  | .trap, .trap => True
  | .err, .err => True
  | _, _ => False

def ArgsMutEq (ρ0 : VEnv) (r1 r2 : R (List DV × List CoreSem.MutSlot × VEnv)) : Prop :=
  match r1, r2 with
  | .ok (vs1, ms1, ρ1), .ok (vs2, ms2, ρ2) =>
    vs1 = vs2 ∧ ms1 = ms2 ∧ EnvEq ρ1 ρ2 ∧
    (∀ z, noDollar z = false → ρ1.lookup z = ρ0.lookup z) ∧
    (∀ m ∈ ms1, match m with | .var _ x | .index x _ => noDollar x = true)
  | .trap, .trap => True
  | .err, .err => True
  | _, _ => False

private theorem valEq_bind {α} {P : R α → R α → Prop} (htrap : P .trap .trap) (herr : P .err .err)
    {ρ0 : VEnv} {r1 r2 : R (DV × VEnv)} {f1 f2 : DV × VEnv → R α}
    (hr : ValEq ρ0 r1 r2)
    (hf : ∀ v ρ1 ρ2, EnvEq ρ1 ρ2 → (∀ z, noDollar z = false → ρ1.lookup z = ρ0.lookup z) →
      P (f1 (v, ρ1)) (f2 (v, ρ2))) :
    P (r1 >>= f1) (r2 >>= f2) := by
  cases r1 with
  | err => cases r2 <;> simp only [ValEq] at hr; exact herr
  | trap => cases r2 <;> simp only [ValEq] at hr; exact htrap
  | ok a =>
    cases r2 with
    | ok b =>
      rcases a with ⟨v1, ρ1⟩; rcases b with ⟨v2, ρ2⟩
      obtain ⟨rfl, heq, hpres⟩ := hr; exact hf v1 ρ1 ρ2 heq hpres
    | trap | err => simp only [ValEq] at hr

private theorem valsEq_bind {α} {P : R α → R α → Prop} (htrap : P .trap .trap) (herr : P .err .err)
    {ρ0 : VEnv} {r1 r2 : R (List DV × VEnv)} {f1 f2 : List DV × VEnv → R α}
    (hr : ValsEq ρ0 r1 r2)
    (hf : ∀ vs ρ1 ρ2, EnvEq ρ1 ρ2 → (∀ z, noDollar z = false → ρ1.lookup z = ρ0.lookup z) →
      P (f1 (vs, ρ1)) (f2 (vs, ρ2))) :
    P (r1 >>= f1) (r2 >>= f2) := by
  cases r1 with
  | err => cases r2 <;> simp only [ValsEq] at hr; exact herr
  | trap => cases r2 <;> simp only [ValsEq] at hr; exact htrap
  | ok a =>
    cases r2 with
    | ok b =>
      rcases a with ⟨vs1, ρ1⟩; rcases b with ⟨vs2, ρ2⟩
      obtain ⟨rfl, heq, hpres⟩ := hr; exact hf vs1 ρ1 ρ2 heq hpres
    | trap | err => simp only [ValsEq] at hr

private theorem envResEq_bind {α} {P : R α → R α → Prop} (htrap : P .trap .trap) (herr : P .err .err)
    {ρ0 : VEnv} {r1 r2 : R VEnv} {f1 f2 : VEnv → R α}
    (hr : EnvResEq ρ0 r1 r2)
    (hf : ∀ ρ1 ρ2, EnvEq ρ1 ρ2 → (∀ z, noDollar z = false → ρ1.lookup z = ρ0.lookup z) →
      P (f1 ρ1) (f2 ρ2)) :
    P (r1 >>= f1) (r2 >>= f2) := by
  cases r1 with
  | err => cases r2 <;> simp only [EnvResEq] at hr; exact herr
  | trap => cases r2 <;> simp only [EnvResEq] at hr; exact htrap
  | ok ρ1 =>
    cases r2 with
    | ok ρ2 => obtain ⟨heq, hpres⟩ := hr; exact hf ρ1 ρ2 heq hpres
    | trap | err => simp only [EnvResEq] at hr

private theorem argsMutEq_bind {α} {P : R α → R α → Prop} (htrap : P .trap .trap) (herr : P .err .err)
    {ρ0 : VEnv} {r1 r2 : R (List DV × List CoreSem.MutSlot × VEnv)}
    {f1 f2 : List DV × List CoreSem.MutSlot × VEnv → R α}
    (hr : ArgsMutEq ρ0 r1 r2)
    (hf : ∀ vs ms ρ1 ρ2, EnvEq ρ1 ρ2 → (∀ z, noDollar z = false → ρ1.lookup z = ρ0.lookup z) →
      (∀ m ∈ ms, match m with | .var _ x | .index x _ => noDollar x = true) →
      P (f1 (vs, ms, ρ1)) (f2 (vs, ms, ρ2))) :
    P (r1 >>= f1) (r2 >>= f2) := by
  cases r1 with
  | err => cases r2 <;> simp only [ArgsMutEq] at hr; exact herr
  | trap => cases r2 <;> simp only [ArgsMutEq] at hr; exact htrap
  | ok a =>
    cases r2 with
    | ok b =>
      rcases a with ⟨vs1, ms1, ρ1⟩; rcases b with ⟨vs2, ms2, ρ2⟩
      obtain ⟨rfl, rfl, heq, hpres, hms⟩ := hr; exact hf vs1 ms1 ρ1 ρ2 heq hpres hms
    | trap | err => simp only [ArgsMutEq] at hr

private theorem outEq_bind {α} {P : R α → R α → Prop} (htrap : P .trap .trap) (herr : P .err .err)
    {ρ0 : VEnv} {r1 r2 : R CoreSem.Out} {f1 f2 : CoreSem.Out → R α}
    (hr : OutEq ρ0 r1 r2)
    (hf : ∀ o1 o2, OutEq ρ0 (.ok o1) (.ok o2) → P (f1 o1) (f2 o2)) :
    P (r1 >>= f1) (r2 >>= f2) := by
  cases r1 with
  | err => cases r2 <;> simp only [OutEq] at hr; exact herr
  | trap => cases r2 <;> simp only [OutEq] at hr; exact htrap
  | ok o1 =>
    cases r2 with
    | ok o2 => exact hf o1 o2 hr
    | trap | err => simp only [OutEq] at hr

private theorem r_bind_same {α β} {P : R β → R β → Prop} (htrap : P .trap .trap) (herr : P .err .err)
    (a : R α) {f1 f2 : α → R β} (hf : ∀ x, P (f1 x) (f2 x)) :
    P (a >>= f1) (a >>= f2) := by
  cases a with | err => exact herr | trap => exact htrap | ok x => exact hf x

private theorem outEq_trans {ρ0 ρ1 : VEnv} {o1 o2 : R CoreSem.Out}
    (hpa : ∀ z, noDollar z = false → ρ1.lookup z = ρ0.lookup z) (h : OutEq ρ1 o1 o2) : OutEq ρ0 o1 o2 := by
  cases o1 with
  | err => cases o2 <;> simpa [OutEq] using h
  | trap => cases o2 <;> simpa [OutEq] using h
  | ok oa =>
    cases o2 with
    | err => simpa [OutEq] using h
    | trap => simpa [OutEq] using h
    | ok ob =>
      cases oa <;> cases ob <;> simp only [OutEq] at h ⊢
      · exact ⟨h.1, h.2.1, fun z hz => by rw [h.2.2 z hz, hpa z hz]⟩
      · exact ⟨h.1, h.2.1, fun z hz => by rw [h.2.2 z hz, hpa z hz]⟩
      · exact ⟨h.1, fun z hz => by rw [h.2 z hz, hpa z hz]⟩

private theorem noDollarArms_pick : ∀ {arms : List CaseArm} {k : Nat} {b : Expr},
    noDollarArms arms = true → CoreSem.pick arms k = some b → noDollarE b = true
  | [], _, _, _, h => by simp [CoreSem.pick] at h
  | .mk vs b' :: rest, k, b, hnd, hp => by
    simp only [noDollarArms, Bool.and_eq_true] at hnd
    simp only [CoreSem.pick] at hp
    split at hp
    · cases hp; exact hnd.1
    · exact noDollarArms_pick hnd.2 hp

set_option maxHeartbeats 800000 in
/-- Code with no `$`-prefixed identifiers behaves identically on environments that agree on all
non-`$` variables, and preserves every `$`-prefixed binding in the first environment. -/
theorem noDollar_envEq_core (p : Program) : ∀ n,
    (∀ ρ1 ρ2 e, EnvEq ρ1 ρ2 → noDollarE e = true → ValEq ρ1 (CoreSem.eval n p ρ1 e) (CoreSem.eval n p ρ2 e)) ∧
    (∀ ρ1 ρ2 es, EnvEq ρ1 ρ2 → noDollarEs es = true → ValsEq ρ1 (CoreSem.evals n p ρ1 es) (CoreSem.evals n p ρ2 es)) ∧
    (∀ ρ1 ρ2 ss, EnvEq ρ1 ρ2 → noDollarSs ss = true → EnvResEq ρ1 (CoreSem.execs n p ρ1 ss) (CoreSem.execs n p ρ2 ss)) ∧
    (∀ ρ1 ρ2 s, EnvEq ρ1 ρ2 → noDollarS s = true → EnvResEq ρ1 (CoreSem.exec n p ρ1 s) (CoreSem.exec n p ρ2 s)) ∧
    (∀ ρ1 ρ2 x w cur k body, EnvEq ρ1 ρ2 → noDollar x = true → noDollarSs body = true →
      EnvResEq ρ1 (CoreSem.evalForUnroll n p ρ1 x w cur k body) (CoreSem.evalForUnroll n p ρ2 x w cur k body)) ∧
    (∀ ρ1 ρ2 args, EnvEq ρ1 ρ2 → noDollarArgs args = true →
      ArgsMutEq ρ1 (CoreSem.evalArgsMut n p ρ1 args) (CoreSem.evalArgsMut n p ρ2 args)) ∧
    (∀ ρ1 ρ2 e, EnvEq ρ1 ρ2 → noDollarE e = true → OutEq ρ1 (CoreSem.evalK n p ρ1 e) (CoreSem.evalK n p ρ2 e)) ∧
    (∀ ρ1 ρ2 ss, EnvEq ρ1 ρ2 → noDollarSs ss = true → OutEq ρ1 (CoreSem.execsK n p ρ1 ss) (CoreSem.execsK n p ρ2 ss)) ∧
    (∀ ρ1 ρ2 s, EnvEq ρ1 ρ2 → noDollarS s = true → OutEq ρ1 (CoreSem.execK n p ρ1 s) (CoreSem.execK n p ρ2 s)) ∧
    (∀ ρ1 ρ2 x w i hi body, EnvEq ρ1 ρ2 → noDollar x = true → noDollarSs body = true →
      OutEq ρ1 (CoreSem.evalFor n p ρ1 x w i hi body) (CoreSem.evalFor n p ρ2 x w i hi body)) ∧
    (∀ ρ1 ρ2 c meas first prev body, EnvEq ρ1 ρ2 → noDollarE c = true → noDollarOpt meas = true → noDollarSs body = true →
      OutEq ρ1 (CoreSem.evalWhile n p ρ1 c meas first prev body) (CoreSem.evalWhile n p ρ2 c meas first prev body)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial,
      fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial,
      fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial,
      fun _ _ _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ _ => trivial⟩
  | succ n ih =>
    obtain ⟨ihe, ihes, ihss, ihs, ihfu, iham, ihek, ihssk, ihsk, ihf, ihw⟩ := ih
    have he : ∀ ρ1 ρ2 e, EnvEq ρ1 ρ2 → noDollarE e = true →
        ValEq ρ1 (CoreSem.eval (n + 1) p ρ1 e) (CoreSem.eval (n + 1) p ρ2 e) := by
      intro ρ1 ρ2 e heq hnd
      cases e with
      | lit t k =>
        simp only [CoreSem.eval]; cases t <;> try trivial
        · rename_i w; by_cases hk : k < 2 ^ w.bits <;> simp [hk, ValEq, heq]
        · rename_i w; by_cases hk : k < 2 ^ w.bits <;> simp [hk, ValEq, heq]
      | boolLit _ _ | unit _ => exact ⟨rfl, heq, fun _ _ => rfl⟩
      | var _ x _ =>
        simp only [noDollarE] at hnd
        simp only [CoreSem.eval, ← heq x hnd]
        cases ρ1.lookup x <;> (first | trivial | exact ⟨rfl, heq, fun _ _ => rfl⟩)
      | const _ x =>
        simp only [CoreSem.eval]
        exact r_bind_same trivial trivial (CoreSem.constVal p x) fun _ => ⟨rfl, heq, fun _ _ => rfl⟩
      | unary _ op a =>
        simp only [noDollarE] at hnd
        simp only [CoreSem.eval]
        refine valEq_bind trivial trivial (ihe ρ1 ρ2 a heq hnd) fun v ρa ρb hab hpa => ?_
        cases op <;> cases v <;> (first | trivial | exact ⟨rfl, hab, hpa⟩)
      | binary _ _ op a b =>
        simp only [noDollarE, Bool.and_eq_true] at hnd
        cases op with
        | and =>
          simp only [CoreSem.eval]
          refine valEq_bind trivial trivial (ihe ρ1 ρ2 a heq hnd.1) fun v ρa ρb hab hpa => ?_
          cases v with
          | bool bv =>
            cases bv with
            | false => exact ⟨rfl, hab, hpa⟩
            | true =>
              refine valEq_bind trivial trivial (ihe ρa ρb b hab hnd.2) fun u ρc ρd hcd hpc => ?_
              cases u with
              | bool cv => exact ⟨rfl, hab.restore hcd, fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]⟩
              | _ => trivial
          | _ => trivial
        | or =>
          simp only [CoreSem.eval]
          refine valEq_bind trivial trivial (ihe ρ1 ρ2 a heq hnd.1) fun v ρa ρb hab hpa => ?_
          cases v with
          | bool bv =>
            cases bv with
            | true => exact ⟨rfl, hab, hpa⟩
            | false =>
              refine valEq_bind trivial trivial (ihe ρa ρb b hab hnd.2) fun u ρc ρd hcd hpc => ?_
              cases u with
              | bool cv => exact ⟨rfl, hab.restore hcd, fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]⟩
              | _ => trivial
          | _ => trivial
        | _ =>
          simp only [CoreSem.eval]
          refine valEq_bind trivial trivial (ihe ρ1 ρ2 a heq hnd.1) fun x ρa ρb hab hpa => ?_
          refine valEq_bind trivial trivial (ihe ρa ρb b hab hnd.2) fun y ρc ρd hcd hpc => ?_
          exact r_bind_same trivial trivial _ fun _ => ⟨rfl, hcd, fun z hz => by rw [hpc z hz, hpa z hz]⟩
      | cast t k a =>
        simp only [noDollarE] at hnd
        simp only [CoreSem.eval]; split
        · trivial
        · refine valEq_bind trivial trivial (ihe ρ1 ρ2 a heq hnd) fun v ρa ρb hab hpa => ?_
          exact r_bind_same trivial trivial _ fun _ => ⟨rfl, hab, hpa⟩
      | ite _ c a b =>
        simp only [noDollarE, Bool.and_eq_true] at hnd
        simp only [CoreSem.eval]
        refine valEq_bind trivial trivial (ihe ρ1 ρ2 c heq hnd.1.1) fun v ρa ρb hab hpa => ?_
        cases v with
        | bool bv =>
          cases bv with
          | true =>
            refine valEq_bind trivial trivial (ihe ρa ρb a hab hnd.1.2) fun r ρc ρd hcd hpc => ?_
            exact ⟨rfl, hab.restore hcd, fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]⟩
          | false =>
            refine valEq_bind trivial trivial (ihe ρa ρb b hab hnd.2) fun r ρc ρd hcd hpc => ?_
            exact ⟨rfl, hab.restore hcd, fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]⟩
        | _ => trivial
      | block _ ss r =>
        simp only [noDollarE, Bool.and_eq_true] at hnd
        simp only [CoreSem.eval]
        refine envResEq_bind trivial trivial (ihss ρ1 ρ2 ss heq hnd.1) fun ρa ρb hab hpa => ?_
        refine valEq_bind trivial trivial (ihe ρa ρb r hab hnd.2) fun v ρc ρd hcd hpc => ?_
        exact ⟨rfl, heq.restore hcd, fun z hz => dollar_pres_restore (fun w hw => by rw [hpc w hw, hpa w hw]) z hz⟩
      | unreachable _ | unwrapFail _ _ => trivial
      | tuple t es | record t _ es | construct t _ es =>
        simp only [noDollarE] at hnd
        simp only [CoreSem.eval]
        refine valsEq_bind trivial trivial (ihes ρ1 ρ2 es heq hnd) fun vs ρa ρb hab hpa => ?_
        simp only [CoreSem.typed]; split <;> (first | trivial | exact ⟨rfl, hab, hpa⟩)
      | field t recv r _ i =>
        simp only [noDollarE] at hnd
        simp only [CoreSem.eval]
        refine valEq_bind trivial trivial (ihe ρ1 ρ2 recv heq hnd) fun v ρa ρb hab hpa => ?_
        cases v <;> try trivial
        rename_i vs
        cases p.findData? r <;> try trivial
        dsimp only; split <;> try trivial
        cases vs[i]? <;> try trivial
        simp only [CoreSem.typed]; split <;> (first | trivial | exact ⟨rfl, hab, hpa⟩)
      | variantField t a k i =>
        simp only [noDollarE] at hnd
        simp only [CoreSem.eval]
        refine valEq_bind trivial trivial (ihe ρ1 ρ2 a heq hnd) fun v ρa ρb hab hpa => ?_
        cases v <;> try trivial
        rename_i _ _ fs
        dsimp only; split <;> try trivial
        cases fs[i]? <;> try trivial
        simp only [CoreSem.typed]; split <;> (first | trivial | exact ⟨rfl, hab, hpa⟩)
      | cases _ s arms d =>
        simp only [noDollarE, Bool.and_eq_true] at hnd
        simp only [CoreSem.eval]
        refine valEq_bind trivial trivial (ihe ρ1 ρ2 s heq hnd.1.1) fun v ρa ρb hab hpa => ?_
        cases v with
        | vnt _ k _ =>
          dsimp only
          cases hpk : CoreSem.pick arms k with
          | some body =>
            refine valEq_bind trivial trivial (ihe ρa ρb body hab (noDollarArms_pick hnd.1.2 hpk)) fun r ρc ρd hcd hpc => ?_
            exact ⟨rfl, hab.restore hcd, fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]⟩
          | none =>
            cases d with
            | none => trivial
            | some body =>
              simp only [noDollarOpt] at hnd
              refine valEq_bind trivial trivial (ihe ρa ρb body hab hnd.2) fun r ρc ρd hcd hpc => ?_
              exact ⟨rfl, hab.restore hcd, fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]⟩
        | _ => trivial
      | call _ _ f args =>
        simp only [noDollarE] at hnd
        simp only [CoreSem.eval]
        refine argsMutEq_bind trivial trivial (iham ρ1 ρ2 args heq hnd) fun vs ms ρa ρb hab hpa hms => ?_
        dsimp only; split
        · refine r_bind_same trivial trivial (CoreSem.callFnMut n p f vs) fun res => ?_
          split <;> (first | trivial | exact ⟨rfl, hab, hpa⟩)
        · refine r_bind_same trivial trivial (CoreSem.callFnMut n p f vs) fun res => ?_
          refine envResEq_bind trivial trivial (writeMuts_envEq ms res.2 ρa ρb hms hab) fun ρc ρd hcd hpc => ?_
          exact ⟨rfl, hcd, fun z hz => by rw [hpc z hz, hpa z hz]⟩
      | ofPlace _ pl =>
        simp only [noDollarE] at hnd
        simp only [CoreSem.eval, readPlace_envEq heq pl hnd]
        exact r_bind_same trivial trivial _ fun _ => ⟨rfl, heq, fun _ _ => rfl⟩
      | arrayLit t es =>
        simp only [noDollarE] at hnd
        simp only [CoreSem.eval]
        refine valsEq_bind trivial trivial (ihes ρ1 ρ2 es heq hnd) fun vs ρa ρb hab hpa => ?_
        cases eraseTyT t <;> try trivial
        simp only [CoreSem.typed]; split <;> (first | trivial | exact ⟨rfl, hab, hpa⟩)
      | arrayRepeat t a k =>
        simp only [noDollarE] at hnd
        simp only [CoreSem.eval]
        refine valEq_bind trivial trivial (ihe ρ1 ρ2 a heq hnd) fun v ρa ρb hab hpa => ?_
        cases eraseTyT t <;> try trivial
        dsimp only; split <;> try trivial
        simp only [CoreSem.typed]; split <;> (first | trivial | exact ⟨rfl, hab, hpa⟩)
      | index t _ arr i _ =>
        simp only [noDollarE, Bool.and_eq_true] at hnd
        simp only [CoreSem.eval]
        refine valEq_bind trivial trivial (ihe ρ1 ρ2 arr heq hnd.1) fun av ρa ρb hab hpa => ?_
        refine valEq_bind trivial trivial (ihe ρa ρb i hab hnd.2) fun iv ρc ρd hcd hpc => ?_
        cases av with
        | seq ety xs =>
          refine r_bind_same trivial trivial (CoreSem.idxToNat iv) fun k => ?_
          cases xs[k]? with
          | none => trivial
          | some x => dsimp only; split <;> (first | trivial | exact ⟨rfl, hcd, fun z hz => by rw [hpc z hz, hpa z hz]⟩)
        | _ => trivial
      | sliceOp t _ op pls args _ =>
        simp only [noDollarE, Bool.and_eq_true] at hnd
        cases op with
        | len =>
          rcases pls with _ | ⟨pl, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          rcases args with _ | _ <;> try (simp only [CoreSem.eval]; trivial)
          simp only [CoreSem.eval]; simp only [noDollarPls, Bool.and_true] at hnd
          rw [readPlace_envEq heq pl hnd.1]
          refine r_bind_same trivial trivial _ fun v => ?_
          cases v with
          | seq _ xs => by_cases hl : xs.length < 2 ^ 64 <;> simp [hl, ValEq, heq]
          | _ => trivial
        | copyFrom =>
          rcases pls with _ | ⟨pl1, _ | ⟨pl2, _ | _⟩⟩ <;> try (simp only [CoreSem.eval]; trivial)
          rcases args with _ | _ <;> try (simp only [CoreSem.eval]; trivial)
          cases pl1 with
          | var _ x _ =>
            simp only [CoreSem.eval]
            obtain ⟨hx, hpl2⟩ : noDollar x = true ∧ noDollarPl pl2 = true := by
              simpa [noDollarPls, noDollarPl] using hnd.1
            rw [← heq x hx, readPlace_envEq heq pl2 hpl2]
            cases ρ1.lookup x with
            | none => trivial
            | some vx =>
              cases vx <;> try trivial
              rename_i e xs
              refine r_bind_same trivial trivial _ fun v2 => ?_
              cases v2 <;> try trivial
              rename_i e2 ys
              dsimp only; split <;> try trivial
              split <;> try trivial
              split <;> (first | trivial | exact ⟨rfl, heq.setVar x _, dollar_pres_setVar hx _⟩)
          | _ => simp only [CoreSem.eval]; trivial
        | fill =>
          rcases pls with _ | ⟨pl1, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          rcases args with _ | ⟨fe, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          cases pl1 with
          | var _ x _ =>
            simp only [CoreSem.eval]
            obtain ⟨hx, hfe⟩ : noDollar x = true ∧ noDollarE fe = true := by
              simpa [noDollarPls, noDollarPl, noDollarEs] using hnd
            rw [← heq x hx]
            cases ρ1.lookup x with
            | none => trivial
            | some vx =>
              cases vx <;> try trivial
              rename_i e xs
              refine valEq_bind trivial trivial (ihe ρ1 ρ2 fe heq hfe) fun fv ρa ρb hab hpa => ?_
              dsimp only; split <;> (first | trivial |
                exact ⟨rfl, hab.setVar x _, fun z hz => by rw [dollar_pres_setVar hx _ z hz, hpa z hz]⟩)
          | _ => simp only [CoreSem.eval]; trivial
        | bufNew =>
          cases pls <;> cases args <;> try (simp only [CoreSem.eval]; trivial)
          simp only [CoreSem.eval]; cases eraseTyT t <;> (first | trivial | exact ⟨rfl, heq, fun _ _ => rfl⟩)
        | bufWithCap =>
          rcases pls with _ | _ <;> try (simp only [CoreSem.eval]; trivial)
          rcases args with _ | ⟨e, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          simp only [CoreSem.eval]; simp only [noDollarEs, Bool.and_true] at hnd
          refine valEq_bind trivial trivial (ihe ρ1 ρ2 e heq hnd.2) fun _ ρa ρb hab hpa => ?_
          cases eraseTyT t <;> (first | trivial | exact ⟨rfl, hab, hpa⟩)
        | bufZeros =>
          rcases pls with _ | _ <;> try (simp only [CoreSem.eval]; trivial)
          rcases args with _ | ⟨e, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          simp only [CoreSem.eval]; simp only [noDollarEs, Bool.and_true] at hnd
          refine valEq_bind trivial trivial (ihe ρ1 ρ2 e heq hnd.2) fun nv ρa ρb hab hpa => ?_
          refine r_bind_same trivial trivial (CoreSem.idxToNat nv) fun k => ?_
          cases eraseTyT t <;> try trivial
          rename_i ety; dsimp only; cases CoreSem.zeroOfTy ety with
          | none => trivial
          | some z => exact ⟨rfl, hab, hpa⟩
        | bufLit _ =>
          cases pls <;> cases args <;> try (simp only [CoreSem.eval]; trivial)
          simp only [CoreSem.eval]; cases eraseTyT t <;> try trivial
          rename_i ety; cases ety <;> try trivial
          rename_i w; cases w <;> (first | trivial | exact ⟨rfl, heq, fun _ _ => rfl⟩)
        | bufShare =>
          rcases pls with _ | ⟨pl, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          rcases args with _ | _ <;> try (simp only [CoreSem.eval]; trivial)
          simp only [CoreSem.eval]; simp only [noDollarPls, Bool.and_true] at hnd
          rw [readPlace_envEq heq pl hnd.1]
          exact r_bind_same trivial trivial _ fun _ => ⟨rfl, heq, fun _ _ => rfl⟩
        | bufOfSlice =>
          rcases pls with _ | ⟨pl, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          rcases args with _ | _ <;> try (simp only [CoreSem.eval]; trivial)
          simp only [CoreSem.eval]; simp only [noDollarPls, Bool.and_true] at hnd
          rw [readPlace_envEq heq pl hnd.1]
          refine r_bind_same trivial trivial _ fun v => ?_
          cases v <;> cases eraseTyT t <;> try trivial
          dsimp only; split <;> try trivial
          simp only [CoreSem.typed]; split <;> (first | trivial | exact ⟨rfl, heq, fun _ _ => rfl⟩)
        | bufPush =>
          rcases pls with _ | ⟨pl1, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          rcases args with _ | ⟨ve, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          cases pl1 with
          | var _ x _ =>
            simp only [CoreSem.eval]
            obtain ⟨hx, hve⟩ : noDollar x = true ∧ noDollarE ve = true := by
              simpa [noDollarPls, noDollarPl, noDollarEs] using hnd
            rw [← heq x hx]
            cases ρ1.lookup x with
            | none => trivial
            | some vx =>
              cases vx <;> try trivial
              rename_i e xs
              refine valEq_bind trivial trivial (ihe ρ1 ρ2 ve heq hve) fun val ρa ρb hab hpa => ?_
              dsimp only; split <;> (first | trivial |
                exact ⟨rfl, hab.setVar x _, fun z hz => by rw [dollar_pres_setVar hx _ z hz, hpa z hz]⟩)
          | _ => simp only [CoreSem.eval]; trivial
        | bufAppend =>
          rcases pls with _ | ⟨pl1, _ | ⟨pl2, _ | _⟩⟩ <;> try (simp only [CoreSem.eval]; trivial)
          rcases args with _ | _ <;> try (simp only [CoreSem.eval]; trivial)
          cases pl1 with
          | var _ x _ =>
            simp only [CoreSem.eval]
            obtain ⟨hx, hpl2⟩ : noDollar x = true ∧ noDollarPl pl2 = true := by
              simpa [noDollarPls, noDollarPl] using hnd.1
            rw [← heq x hx, readPlace_envEq heq pl2 hpl2]
            cases ρ1.lookup x with
            | none => trivial
            | some vx =>
              cases vx <;> try trivial
              rename_i e xs
              refine r_bind_same trivial trivial _ fun v2 => ?_
              cases v2 <;> try trivial
              rename_i e2 ys
              dsimp only; split <;> (first | trivial |
                exact ⟨rfl, heq.setVar x _, dollar_pres_setVar hx _⟩)
          | _ => simp only [CoreSem.eval]; trivial
        | bufResize =>
          rcases pls with _ | ⟨pl1, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          rcases args with _ | ⟨ne, _ | ⟨fe, _ | _⟩⟩ <;> try (simp only [CoreSem.eval]; trivial)
          cases pl1 with
          | var _ x _ =>
            simp only [CoreSem.eval]
            obtain ⟨hx, hne, hfe⟩ : noDollar x = true ∧ noDollarE ne = true ∧ noDollarE fe = true := by
              simpa [noDollarPls, noDollarPl, noDollarEs] using hnd
            rw [← heq x hx]
            cases ρ1.lookup x with
            | none => trivial
            | some vx =>
              cases vx <;> try trivial
              rename_i e xs
              refine valEq_bind trivial trivial (ihe ρ1 ρ2 ne heq hne) fun nv ρa ρb hab hpa => ?_
              refine valEq_bind trivial trivial (ihe ρa ρb fe hab hfe) fun fv ρc ρd hcd hpc => ?_
              refine r_bind_same trivial trivial (CoreSem.idxToNat nv) fun k => ?_
              dsimp only; split <;> (first | trivial |
                exact ⟨rfl, hcd.setVar x _, fun z hz => by rw [dollar_pres_setVar hx _ z hz, hpc z hz, hpa z hz]⟩)
          | _ => simp only [CoreSem.eval]; trivial
        | bufResizeUninit =>
          rcases pls with _ | ⟨pl1, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          rcases args with _ | ⟨ne, _ | ⟨fe, _ | _⟩⟩ <;> try (simp only [CoreSem.eval]; trivial)
          cases pl1 with
          | var _ x _ =>
            simp only [CoreSem.eval]
            obtain ⟨hx, hne, hfe⟩ : noDollar x = true ∧ noDollarE ne = true ∧ noDollarE fe = true := by
              simpa [noDollarPls, noDollarPl, noDollarEs] using hnd
            rw [← heq x hx]
            cases ρ1.lookup x with
            | none => trivial
            | some vx =>
              cases vx <;> try trivial
              rename_i e xs
              refine valEq_bind trivial trivial (ihe ρ1 ρ2 ne heq hne) fun nv ρa ρb hab hpa => ?_
              refine valEq_bind trivial trivial (ihe ρa ρb fe hab hfe) fun fv ρc ρd hcd hpc => ?_
              refine r_bind_same trivial trivial (CoreSem.idxToNat nv) fun k => ?_
              dsimp only; split <;> (first | trivial |
                exact ⟨rfl, hcd.setVar x _, fun z hz => by rw [dollar_pres_setVar hx _ z hz, hpc z hz, hpa z hz]⟩)
          | _ => simp only [CoreSem.eval]; trivial
        | bufTruncate =>
          rcases pls with _ | ⟨pl1, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          rcases args with _ | ⟨ne, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          cases pl1 with
          | var _ x _ =>
            simp only [CoreSem.eval]
            obtain ⟨hx, hne⟩ : noDollar x = true ∧ noDollarE ne = true := by
              simpa [noDollarPls, noDollarPl, noDollarEs] using hnd
            rw [← heq x hx]
            cases ρ1.lookup x with
            | none => trivial
            | some vx =>
              cases vx <;> try trivial
              rename_i e xs
              refine valEq_bind trivial trivial (ihe ρ1 ρ2 ne heq hne) fun nv ρa ρb hab hpa => ?_
              refine r_bind_same trivial trivial (CoreSem.idxToNat nv) fun k => ?_
              exact ⟨rfl, hab.setVar x _, fun z hz => by rw [dollar_pres_setVar hx _ z hz, hpa z hz]⟩
          | _ => simp only [CoreSem.eval]; trivial
        | bufSwap =>
          rcases pls with _ | ⟨pl1, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          rcases args with _ | ⟨ie, _ | ⟨je, _ | _⟩⟩ <;> try (simp only [CoreSem.eval]; trivial)
          · simp only [CoreSem.eval]; simp only [noDollarPls, Bool.and_true] at hnd
            rw [readPlace_envEq heq pl1 hnd.1]
            exact r_bind_same trivial trivial _ fun _ => ⟨rfl, heq, fun _ _ => rfl⟩
          · cases pl1 with
            | var _ x _ =>
              simp only [CoreSem.eval]
              obtain ⟨hx, hie, hje⟩ : noDollar x = true ∧ noDollarE ie = true ∧ noDollarE je = true := by
                simpa [noDollarPls, noDollarPl, noDollarEs] using hnd
              rw [← heq x hx]
              cases ρ1.lookup x with
              | none => trivial
              | some vx =>
                cases vx <;> try trivial
                rename_i e xs
                refine valEq_bind trivial trivial (ihe ρ1 ρ2 ie heq hie) fun iv ρa ρb hab hpa => ?_
                refine valEq_bind trivial trivial (ihe ρa ρb je hab hje) fun jv ρc ρd hcd hpc => ?_
                refine r_bind_same trivial trivial (CoreSem.idxToNat iv) fun ii => ?_
                refine r_bind_same trivial trivial (CoreSem.idxToNat jv) fun jj => ?_
                cases xs[ii]? <;> cases xs[jj]? <;> (first | trivial |
                  exact ⟨rfl, hcd.setVar x _, fun z hz => by rw [dollar_pres_setVar hx _ z hz, hpc z hz, hpa z hz]⟩)
            | _ => simp only [CoreSem.eval]; trivial
        | _ => simp only [CoreSem.eval]; trivial
      | intrinsic _ _ _ | prim _ _ _ => trivial
    refine ⟨he, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ρ1 ρ2 es heq hnd
      cases es with
      | nil => exact ⟨rfl, heq, fun _ _ => rfl⟩
      | cons e es =>
        simp only [noDollarEs, Bool.and_eq_true] at hnd
        simp only [CoreSem.evals]
        refine valEq_bind trivial trivial (ihe ρ1 ρ2 e heq hnd.1) fun v ρa ρb hab hpa => ?_
        refine valsEq_bind trivial trivial (ihes ρa ρb es hab hnd.2) fun vs ρc ρd hcd hpc => ?_
        exact ⟨rfl, hcd, fun z hz => by rw [hpc z hz, hpa z hz]⟩
    · intro ρ1 ρ2 ss heq hnd
      cases ss with
      | nil => exact ⟨heq, fun _ _ => rfl⟩
      | cons s ss =>
        simp only [noDollarSs, Bool.and_eq_true] at hnd
        simp only [CoreSem.execs]
        refine envResEq_bind trivial trivial (ihs ρ1 ρ2 s heq hnd.1) fun ρa ρb hab hpa => ?_
        have hrec := ihss ρa ρb ss hab hnd.2
        cases h1 : CoreSem.execs n p ρa ss <;> cases h2 : CoreSem.execs n p ρb ss <;>
          simp only [EnvResEq, h1, h2] at hrec ⊢
        exact ⟨hrec.1, fun z hz => by rw [hrec.2 z hz, hpa z hz]⟩
    · intro ρ1 ρ2 s heq hnd
      cases s with
      | «let» _ x _ _ e =>
        simp only [noDollarS, Bool.and_eq_true] at hnd
        simp only [CoreSem.exec]
        refine valEq_bind trivial trivial (ihe ρ1 ρ2 e heq hnd.2) fun v ρa ρb hab hpa => ?_
        exact ⟨hab.setVar x v, fun z hz => by rw [dollar_pres_setVar hnd.1 v z hz, hpa z hz]⟩
      | assign _ pl e =>
        simp only [noDollarS, Bool.and_eq_true] at hnd
        cases pl with
        | var _ x _ =>
          simp only [noDollarPl] at hnd
          simp only [CoreSem.exec]
          refine valEq_bind trivial trivial (ihe ρ1 ρ2 e heq hnd.2) fun v ρa ρb hab hpa => ?_
          exact ⟨hab.setVar x v, fun z hz => by rw [dollar_pres_setVar hnd.1 v z hz, hpa z hz]⟩
        | index _ _ base i _ =>
          cases base with
          | var _ x _ =>
            simp only [noDollarPl, Bool.and_eq_true] at hnd
            simp only [CoreSem.exec, ← heq x hnd.1.1]
            cases ρ1.lookup x with
            | none => trivial
            | some vx =>
              cases vx <;> try trivial
              rename_i _ xs
              refine valEq_bind trivial trivial (ihe ρ1 ρ2 i heq hnd.1.2) fun iv ρa ρb hab hpa => ?_
              refine r_bind_same trivial trivial (CoreSem.idxToNat iv) fun k => ?_
              dsimp only; split <;> try trivial
              refine valEq_bind trivial trivial (ihe ρa ρb e hab hnd.2) fun v ρc ρd hcd hpc => ?_
              rw [← hcd x hnd.1.1]
              cases ρc.lookup x with
              | none => trivial
              | some vx' =>
                cases vx' <;> try trivial
                rename_i e' xs'
                dsimp only; split <;> try trivial
                split <;> (first | trivial |
                  exact ⟨hcd.setVar x _, fun z hz => by rw [dollar_pres_setVar hnd.1.1 _ z hz, hpc z hz, hpa z hz]⟩)
          | _ => trivial
        | _ => trivial
      | expr _ e =>
        simp only [noDollarS] at hnd
        simp only [CoreSem.exec]
        refine valEq_bind trivial trivial (ihe ρ1 ρ2 e heq hnd) fun _ ρa ρb hab hpa => ⟨hab, hpa⟩
      | letTuple _ ns e =>
        simp only [noDollarS, Bool.and_eq_true] at hnd
        simp only [CoreSem.exec]
        refine valEq_bind trivial trivial (ihe ρ1 ρ2 e heq hnd.2) fun v ρa ρb hab hpa => ?_
        cases v with
        | tup vs =>
          dsimp only; split <;> (first | trivial |
            exact ⟨hab.bindTuple ns vs, fun z hz => by rw [dollar_pres_bindTuple ns vs ρa hnd.1 z hz, hpa z hz]⟩)
        | _ => trivial
      | forRange _ x w lo hi body =>
        cases lo with
        | lit _ a =>
          cases hi with
          | lit _ b =>
            simp only [noDollarS, Bool.and_eq_true] at hnd
            simp only [CoreSem.exec]; split <;> try trivial
            refine envResEq_bind trivial trivial (ihfu ρ1 ρ2 x w a (b - a) body heq hnd.1.1.1 hnd.2) fun ρa ρb hab hpa => ?_
            exact ⟨heq.restore hab, dollar_pres_restore hpa⟩
          | _ => simp only [CoreSem.exec]; trivial
        | _ => simp only [CoreSem.exec]; trivial
      | _ => trivial
    · intro ρ1 ρ2 x w cur k body heq hnx hnb
      cases k with
      | zero => exact ⟨heq, fun _ _ => rfl⟩
      | succ k =>
        simp only [CoreSem.evalForUnroll]
        refine envResEq_bind trivial trivial (ihss _ _ body (heq.setVar x (.word w cur)) hnb) fun ρa ρb hab hpa => ?_
        have hrec := ihfu ρa ρb x w (cur + 1) k body hab hnx hnb
        cases h1 : CoreSem.evalForUnroll n p ρa x w (cur + 1) k body <;>
        cases h2 : CoreSem.evalForUnroll n p ρb x w (cur + 1) k body <;>
          simp only [EnvResEq, h1, h2] at hrec ⊢
        exact ⟨hrec.1, fun z hz => by rw [hrec.2 z hz, hpa z hz, dollar_pres_setVar hnx _ z hz]⟩
    · intro ρ1 ρ2 args heq hnd
      cases args with
      | nil => exact ⟨rfl, rfl, heq, fun _ _ => rfl, fun _ h => by cases h⟩
      | cons a as =>
        simp only [noDollarArgs, Bool.and_eq_true] at hnd
        cases a with
        | val e | refTemp e =>
          simp only [noDollarArg] at hnd
          simp only [CoreSem.evalArgsMut]
          refine valEq_bind trivial trivial (ihe ρ1 ρ2 e heq hnd.1) fun v ρa ρb hab hpa => ?_
          refine argsMutEq_bind trivial trivial (iham ρa ρb as hab hnd.2) fun vs ms ρc ρd hcd hpc hms => ?_
          exact ⟨rfl, rfl, hcd, fun z hz => by rw [hpc z hz, hpa z hz], hms⟩
        | ref pl =>
          simp only [noDollarArg] at hnd
          simp only [CoreSem.evalArgsMut, readPlace_envEq heq pl hnd.1]
          refine r_bind_same trivial trivial _ fun v => ?_
          refine argsMutEq_bind trivial trivial (iham ρ1 ρ2 as heq hnd.2) fun vs ms ρc ρd hcd hpc hms => ?_
          exact ⟨rfl, rfl, hcd, hpc, hms⟩
        | refMut pl =>
          cases pl with
          | var _ x _ =>
            simp only [noDollarArg, noDollarPl] at hnd
            simp only [CoreSem.evalArgsMut, ← heq x hnd.1]
            cases ρ1.lookup x with | none => trivial | some v =>
              refine argsMutEq_bind trivial trivial (iham ρ1 ρ2 as heq hnd.2) fun vs ms ρc ρd hcd hpc hms => ?_
              refine ⟨rfl, rfl, hcd, hpc, fun m hm => ?_⟩
              simp only [List.mem_cons] at hm
              rcases hm with rfl | hm; exact hnd.1; exact hms m hm
          | index t _ base i _ =>
            cases base with
            | var _ x _ =>
              simp only [noDollarArg, noDollarPl, Bool.and_eq_true] at hnd
              simp only [CoreSem.evalArgsMut, ← heq x hnd.1.1]
              cases ρ1.lookup x with
              | none => trivial
              | some vx =>
                cases vx <;> try trivial
                rename_i ety xs
                refine valEq_bind trivial trivial (ihe ρ1 ρ2 i heq hnd.1.2) fun iv ρa ρb hab hpa => ?_
                refine r_bind_same trivial trivial (CoreSem.idxToNat iv) fun k => ?_
                cases xs[k]? with
                | none => trivial
                | some v =>
                  dsimp only; split <;> try trivial
                  refine argsMutEq_bind trivial trivial (iham ρa ρb as hab hnd.2) fun vs ms ρc ρd hcd hpc hms => ?_
                  refine ⟨rfl, rfl, hcd, fun z hz => by rw [hpc z hz, hpa z hz], fun m hm => ?_⟩
                  simp only [List.mem_cons] at hm
                  rcases hm with rfl | hm; exact hnd.1.1; exact hms m hm
            | _ => trivial
          | _ => trivial
    · intro ρ1 ρ2 e heq hnd
      cases e with
      | block _ ss r =>
        simp only [noDollarE, Bool.and_eq_true] at hnd
        simp only [CoreSem.evalK]
        refine outEq_bind trivial trivial (ihssk ρ1 ρ2 ss heq hnd.1) fun o1 o2 ho => ?_
        cases o1 <;> cases o2 <;> simp only [OutEq] at ho
        · obtain ⟨_, hab, hpa⟩ := ho
          refine outEq_bind trivial trivial (ihek _ _ r hab hnd.2) fun o1' o2' ho' => ?_
          cases o1' <;> cases o2' <;> simp only [OutEq] at ho'
          · obtain ⟨rfl, hcd, hpc⟩ := ho'
            exact ⟨rfl, heq.restore hcd, dollar_pres_restore (fun z hz => by rw [hpc z hz, hpa z hz])⟩
          · obtain ⟨rfl, hcd, hpc⟩ := ho'
            exact ⟨rfl, heq.restore hcd, dollar_pres_restore (fun z hz => by rw [hpc z hz, hpa z hz])⟩
          · obtain ⟨hcd, hpc⟩ := ho'
            exact ⟨heq.restore hcd, dollar_pres_restore (fun z hz => by rw [hpc z hz, hpa z hz])⟩
        · obtain ⟨rfl, hab, hpa⟩ := ho
          exact ⟨rfl, heq.restore hab, dollar_pres_restore hpa⟩
        · obtain ⟨hab, hpa⟩ := ho
          exact ⟨heq.restore hab, dollar_pres_restore hpa⟩
      | ite _ c a b =>
        simp only [noDollarE, Bool.and_eq_true] at hnd
        simp only [CoreSem.evalK]
        refine outEq_bind trivial trivial (ihek ρ1 ρ2 c heq hnd.1.1) fun o1 o2 ho => ?_
        cases o1 with
        | val v1 ρa =>
          cases o2 with
          | val v2 ρb =>
            obtain ⟨rfl, hab, hpa⟩ := ho
            cases v1 with
            | bool bv =>
              cases bv with
              | true =>
                refine outEq_bind trivial trivial (ihek ρa ρb a hab hnd.1.2) fun o1' o2' ho' => ?_
                cases o1' <;> cases o2' <;> simp only [OutEq] at ho'
                · obtain ⟨rfl, hcd, hpc⟩ := ho'
                  exact ⟨rfl, hab.restore hcd, fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]⟩
                · obtain ⟨rfl, hcd, hpc⟩ := ho'
                  exact ⟨rfl, hab.restore hcd, fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]⟩
                · obtain ⟨hcd, hpc⟩ := ho'
                  exact ⟨hab.restore hcd, fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]⟩
              | false =>
                refine outEq_bind trivial trivial (ihek ρa ρb b hab hnd.2) fun o1' o2' ho' => ?_
                cases o1' <;> cases o2' <;> simp only [OutEq] at ho'
                · obtain ⟨rfl, hcd, hpc⟩ := ho'
                  exact ⟨rfl, hab.restore hcd, fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]⟩
                · obtain ⟨rfl, hcd, hpc⟩ := ho'
                  exact ⟨rfl, hab.restore hcd, fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]⟩
                · obtain ⟨hcd, hpc⟩ := ho'
                  exact ⟨hab.restore hcd, fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]⟩
            | _ => trivial
          | ret _ _ | brk _ => exact ho.elim
        | ret v1 ρa => cases o2 <;> simp only [OutEq] at ho; exact ho
        | brk ρa => cases o2 <;> simp only [OutEq] at ho; exact ho
      | cases _ s arms d =>
        simp only [noDollarE, Bool.and_eq_true] at hnd
        simp only [CoreSem.evalK]
        refine outEq_bind trivial trivial (ihek ρ1 ρ2 s heq hnd.1.1) fun o1 o2 ho => ?_
        cases o1 with
        | val v1 ρa =>
          cases o2 with
          | val v2 ρb =>
            obtain ⟨rfl, hab, hpa⟩ := ho
            cases v1 with
            | vnt _ k _ =>
              dsimp only
              cases hpk : CoreSem.pick arms k with
              | some body =>
                refine outEq_bind trivial trivial (ihek ρa ρb body hab (noDollarArms_pick hnd.1.2 hpk)) fun o1' o2' ho' => ?_
                cases o1' <;> cases o2' <;> simp only [OutEq] at ho'
                · obtain ⟨rfl, hcd, hpc⟩ := ho'
                  exact ⟨rfl, hab.restore hcd, fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]⟩
                · obtain ⟨rfl, hcd, hpc⟩ := ho'
                  exact ⟨rfl, hab.restore hcd, fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]⟩
                · obtain ⟨hcd, hpc⟩ := ho'
                  exact ⟨hab.restore hcd, fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]⟩
              | none =>
                cases d with
                | none => trivial
                | some body =>
                  simp only [noDollarOpt] at hnd
                  refine outEq_bind trivial trivial (ihek ρa ρb body hab hnd.2) fun o1' o2' ho' => ?_
                  cases o1' <;> cases o2' <;> simp only [OutEq] at ho'
                  · obtain ⟨rfl, hcd, hpc⟩ := ho'
                    exact ⟨rfl, hab.restore hcd, fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]⟩
                  · obtain ⟨rfl, hcd, hpc⟩ := ho'
                    exact ⟨rfl, hab.restore hcd, fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]⟩
                  · obtain ⟨hcd, hpc⟩ := ho'
                    exact ⟨hab.restore hcd, fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]⟩
            | _ => trivial
          | ret _ _ | brk _ => exact ho.elim
        | ret _ _ | brk _ => cases o2 <;> simp only [OutEq] at ho; trivial
      | binary _ _ op a b =>
        simp only [noDollarE, Bool.and_eq_true] at hnd
        cases op with
        | and =>
          simp only [CoreSem.evalK]
          refine outEq_bind trivial trivial (ihek ρ1 ρ2 a heq hnd.1) fun o1 o2 ho => ?_
          cases o1 with
          | val v1 ρa =>
            cases o2 with
            | val v2 ρb =>
              obtain ⟨rfl, hab, hpa⟩ := ho
              cases v1 with
              | bool bv =>
                cases bv with
                | false => exact ⟨rfl, hab, hpa⟩
                | true =>
                  refine outEq_bind trivial trivial (ihek ρa ρb b hab hnd.2) fun o1' o2' ho' => ?_
                  cases o1' with
                  | val u1 ρc =>
                    cases o2' with
                    | val u2 ρd =>
                      obtain ⟨rfl, hcd, hpc⟩ := ho'
                      cases u1 with
                      | bool _ => exact ⟨rfl, hab.restore hcd, fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]⟩
                      | _ => trivial
                    | ret _ _ | brk _ => exact ho'.elim
                  | ret u1 ρc =>
                    cases o2' <;> simp only [OutEq] at ho'
                    obtain ⟨rfl, hcd, hpc⟩ := ho'
                    exact ⟨rfl, hab.restore hcd, fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]⟩
                  | brk ρc =>
                    cases o2' <;> simp only [OutEq] at ho'
                    obtain ⟨hcd, hpc⟩ := ho'
                    exact ⟨hab.restore hcd, fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]⟩
              | _ => trivial
            | ret _ _ | brk _ => exact ho.elim
          | ret _ _ | brk _ => cases o2 <;> simp only [OutEq] at ho; trivial
        | or =>
          simp only [CoreSem.evalK]
          refine outEq_bind trivial trivial (ihek ρ1 ρ2 a heq hnd.1) fun o1 o2 ho => ?_
          cases o1 with
          | val v1 ρa =>
            cases o2 with
            | val v2 ρb =>
              obtain ⟨rfl, hab, hpa⟩ := ho
              cases v1 with
              | bool bv =>
                cases bv with
                | true => exact ⟨rfl, hab, hpa⟩
                | false =>
                  refine outEq_bind trivial trivial (ihek ρa ρb b hab hnd.2) fun o1' o2' ho' => ?_
                  cases o1' with
                  | val u1 ρc =>
                    cases o2' with
                    | val u2 ρd =>
                      obtain ⟨rfl, hcd, hpc⟩ := ho'
                      cases u1 with
                      | bool _ => exact ⟨rfl, hab.restore hcd, fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]⟩
                      | _ => trivial
                    | ret _ _ | brk _ => exact ho'.elim
                  | ret u1 ρc =>
                    cases o2' <;> simp only [OutEq] at ho'
                    obtain ⟨rfl, hcd, hpc⟩ := ho'
                    exact ⟨rfl, hab.restore hcd, fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]⟩
                  | brk ρc =>
                    cases o2' <;> simp only [OutEq] at ho'
                    obtain ⟨hcd, hpc⟩ := ho'
                    exact ⟨hab.restore hcd, fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]⟩
              | _ => trivial
            | ret _ _ | brk _ => exact ho.elim
          | ret _ _ | brk _ => cases o2 <;> simp only [OutEq] at ho; trivial
        | _ =>
          simp only [CoreSem.evalK]
          refine outEq_bind trivial trivial (ihek ρ1 ρ2 a heq hnd.1) fun o1 o2 ho => ?_
          cases o1 <;> cases o2 <;> simp only [OutEq] at ho
          · obtain ⟨rfl, hab, hpa⟩ := ho
            refine outEq_bind trivial trivial (ihek _ _ b hab hnd.2) fun o1' o2' ho' => ?_
            cases o1' <;> cases o2' <;> simp only [OutEq] at ho'
            · obtain ⟨rfl, hcd, hpc⟩ := ho'
              exact r_bind_same trivial trivial _ fun _ => ⟨rfl, hcd, fun z hz => by rw [hpc z hz, hpa z hz]⟩
            · obtain ⟨rfl, hcd, hpc⟩ := ho'
              exact ⟨rfl, hcd, fun z hz => by rw [hpc z hz, hpa z hz]⟩
            · obtain ⟨hcd, hpc⟩ := ho'
              exact ⟨hcd, fun z hz => by rw [hpc z hz, hpa z hz]⟩
          · exact ho
          · exact ho
      | _ =>
        simp only [CoreSem.evalK]
        exact valEq_bind trivial trivial (ihe ρ1 ρ2 _ heq hnd) fun _ _ _ hab hpa => ⟨rfl, hab, hpa⟩
    · intro ρ1 ρ2 ss heq hnd
      cases ss with
      | nil => cases n <;> (first | trivial | exact ⟨rfl, heq, fun _ _ => rfl⟩)
      | cons s ss =>
        simp only [noDollarSs, Bool.and_eq_true] at hnd
        simp only [CoreSem.execsK]
        refine outEq_bind trivial trivial (ihsk ρ1 ρ2 s heq hnd.1) fun o1 o2 ho => ?_
        cases o1 with
        | val v1 ρa =>
          cases o2 with
          | val v2 ρb =>
            obtain ⟨_, hab, hpa⟩ := ho
            exact outEq_trans hpa (ihssk ρa ρb ss hab hnd.2)
          | ret _ _ | brk _ => exact ho.elim
        | ret _ _ => cases o2 <;> simp only [OutEq] at ho; exact ho
        | brk _ => cases o2 <;> simp only [OutEq] at ho; exact ho
    · intro ρ1 ρ2 s heq hnd
      cases s with
      | «let» _ x _ _ e =>
        simp only [noDollarS, Bool.and_eq_true] at hnd
        simp only [CoreSem.execK]
        refine outEq_bind trivial trivial (ihek ρ1 ρ2 e heq hnd.2) fun o1 o2 ho => ?_
        cases o1 <;> cases o2 <;> simp only [OutEq] at ho
        · obtain ⟨rfl, hab, hpa⟩ := ho
          exact ⟨rfl, hab.setVar x _, fun z hz => by rw [dollar_pres_setVar hnd.1 _ z hz, hpa z hz]⟩
        · exact ho
        · exact ho
      | assign _ pl e =>
        simp only [noDollarS, Bool.and_eq_true] at hnd
        cases pl with
        | var _ x _ =>
          simp only [noDollarPl] at hnd
          simp only [CoreSem.execK]
          refine outEq_bind trivial trivial (ihek ρ1 ρ2 e heq hnd.2) fun o1 o2 ho => ?_
          cases o1 <;> cases o2 <;> simp only [OutEq] at ho
          · obtain ⟨rfl, hab, hpa⟩ := ho
            exact ⟨rfl, hab.setVar x _, fun z hz => by rw [dollar_pres_setVar hnd.1 _ z hz, hpa z hz]⟩
          · exact ho
          · exact ho
        | index _ _ base i _ =>
          cases base with
          | var _ x _ =>
            simp only [noDollarPl, Bool.and_eq_true] at hnd
            simp only [CoreSem.execK, ← heq x hnd.1.1]
            cases ρ1.lookup x with
            | none => trivial
            | some vx =>
              cases vx <;> try trivial
              rename_i _ xs
              refine outEq_bind trivial trivial (ihek ρ1 ρ2 i heq hnd.1.2) fun o1 o2 ho => ?_
              cases o1 with
              | val iv ρa =>
                cases o2 with
                | val iv2 ρb =>
                  obtain ⟨rfl, hab, hpa⟩ := ho
                  refine r_bind_same trivial trivial (CoreSem.idxToNat iv) fun k => ?_
                  split <;> try trivial
                  refine outEq_bind trivial trivial (ihek ρa ρb e hab hnd.2) fun o1' o2' ho' => ?_
                  cases o1' with
                  | val v2 ρc =>
                    cases o2' with
                    | val v2' ρd =>
                      obtain ⟨rfl, hcd, hpc⟩ := ho'
                      dsimp only; rw [← hcd x hnd.1.1]
                      cases ρc.lookup x with
                      | none => trivial
                      | some vx' =>
                        cases vx' <;> try trivial
                        rename_i e' xs'
                        dsimp only; split <;> try trivial
                        split <;> (first | trivial |
                          exact ⟨rfl, hcd.setVar x _, fun z hz => by rw [dollar_pres_setVar hnd.1.1 _ z hz, hpc z hz, hpa z hz]⟩)
                    | ret _ _ | brk _ => exact ho'.elim
                  | ret _ _ =>
                    cases o2' <;> simp only [OutEq] at ho'
                    obtain ⟨rfl, hcd, hpc⟩ := ho'
                    exact ⟨rfl, hcd, fun z hz => by rw [hpc z hz, hpa z hz]⟩
                  | brk _ =>
                    cases o2' <;> simp only [OutEq] at ho'
                    obtain ⟨hcd, hpc⟩ := ho'
                    exact ⟨hcd, fun z hz => by rw [hpc z hz, hpa z hz]⟩
                | ret _ _ | brk _ => exact ho.elim
              | ret _ _ => cases o2 <;> simp only [OutEq] at ho; exact ho
              | brk _ => cases o2 <;> simp only [OutEq] at ho; exact ho
          | _ =>
            simp only [CoreSem.execK]
            exact envResEq_bind trivial trivial (ihs ρ1 ρ2 _ heq (by simp [noDollarS, hnd])) fun _ _ hab hpa => ⟨rfl, hab, hpa⟩
        | _ =>
          simp only [CoreSem.execK]
          exact envResEq_bind trivial trivial (ihs ρ1 ρ2 _ heq (by simp [noDollarS, hnd])) fun _ _ hab hpa => ⟨rfl, hab, hpa⟩
      | expr _ e =>
        simp only [noDollarS] at hnd
        simp only [CoreSem.execK]
        refine outEq_bind trivial trivial (ihek ρ1 ρ2 e heq hnd) fun o1 o2 ho => ?_
        cases o1 <;> cases o2 <;> simp only [OutEq] at ho
        · exact ⟨rfl, ho.2⟩
        · exact ho
        · exact ho
      | ret _ e =>
        simp only [noDollarS] at hnd
        simp only [CoreSem.execK]
        refine outEq_bind trivial trivial (ihek ρ1 ρ2 e heq hnd) fun o1 o2 ho => ?_
        cases o1 <;> cases o2 <;> simp only [OutEq] at ho
        · exact ho
        · exact ho
        · exact ho
      | brk _ => exact ⟨heq, fun _ _ => rfl⟩
      | forRange _ x w lo hi body =>
        simp only [noDollarS, Bool.and_eq_true] at hnd
        simp only [CoreSem.execK]
        refine valEq_bind trivial trivial (ihe ρ1 ρ2 lo heq hnd.1.1.2) fun lv ρa ρb hab hpa => ?_
        refine valEq_bind trivial trivial (ihe ρa ρb hi hab hnd.1.2) fun hv ρc ρd hcd hpc => ?_
        cases lv with
        | word wl a =>
          cases hv with
          | word wh b =>
            dsimp only; rw [← hcd x hnd.1.1.1]
            split <;> try trivial
            exact outEq_trans (fun z hz => by rw [hpc z hz, hpa z hz]) (ihf ρc ρd x w a b body hcd hnd.1.1.1 hnd.2)
          | _ => trivial
        | _ => trivial
      | «while» _ c m body =>
        simp only [noDollarS, Bool.and_eq_true] at hnd
        simp only [CoreSem.execK]
        exact ihw ρ1 ρ2 c m true 0 body heq hnd.1.1 hnd.1.2 hnd.2
      | _ =>
        simp only [CoreSem.execK]
        exact envResEq_bind trivial trivial (ihs ρ1 ρ2 _ heq hnd) fun _ _ hab hpa => ⟨rfl, hab, hpa⟩
    · intro ρ1 ρ2 x w i hi body heq hnx hnb
      simp only [CoreSem.evalFor]
      split
      · refine outEq_bind trivial trivial (ihssk _ _ body (heq.setVar x (.word w i)) hnb) fun o1 o2 ho => ?_
        cases o1 with
        | val v1 ρa =>
          cases o2 with
          | val v2 ρb =>
            obtain ⟨_, hab, hpa⟩ := ho
            have hpr : ∀ z, noDollar z = false → (CoreSem.restore ρ1 ρa).lookup z = ρ1.lookup z :=
              dollar_pres_restore (fun z hz => by rw [hpa z hz, dollar_pres_setVar hnx _ z hz])
            exact outEq_trans hpr (ihf (CoreSem.restore ρ1 ρa) (CoreSem.restore ρ2 ρb) x w (i + 1) hi body (heq.restore hab) hnx hnb)
          | ret _ _ | brk _ => exact ho.elim
        | ret v1 ρa =>
          cases o2 <;> simp only [OutEq] at ho
          obtain ⟨rfl, hab, hpa⟩ := ho
          exact ⟨rfl, heq.restore hab, dollar_pres_restore (fun z hz => by rw [hpa z hz, dollar_pres_setVar hnx _ z hz])⟩
        | brk ρa =>
          cases o2 <;> simp only [OutEq] at ho
          obtain ⟨hab, hpa⟩ := ho
          exact ⟨rfl, heq.restore hab, dollar_pres_restore (fun z hz => by rw [hpa z hz, dollar_pres_setVar hnx _ z hz])⟩
      · exact ⟨rfl, heq, fun _ _ => rfl⟩
    · intro ρ1 ρ2 c meas first prev body heq hnc hnm hnb
      simp only [CoreSem.evalWhile]
      refine valEq_bind trivial trivial (ihe ρ1 ρ2 c heq hnc) fun v ρa ρb hab hpa => ?_
      cases v with
      | bool bv =>
        cases bv with
        | false => exact ⟨rfl, hab, hpa⟩
        | true =>
          cases meas with
          | none =>
            refine outEq_bind trivial trivial (ihssk ρa ρb body hab hnb) fun o1 o2 ho => ?_
            cases o1 with
            | val _ ρc =>
              cases o2 with
              | val _ ρd =>
                obtain ⟨_, hcd, hpc⟩ := ho
                have hpr : ∀ z, noDollar z = false → (CoreSem.restore ρa ρc).lookup z = ρ1.lookup z :=
                  fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]
                exact outEq_trans hpr (ihw (CoreSem.restore ρa ρc) (CoreSem.restore ρb ρd) c none false 0 body (hab.restore hcd) hnc rfl hnb)
              | ret _ _ | brk _ => exact ho.elim
            | ret _ ρc =>
              cases o2 <;> simp only [OutEq] at ho
              obtain ⟨rfl, hcd, hpc⟩ := ho
              exact ⟨rfl, hab.restore hcd, fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]⟩
            | brk ρc =>
              cases o2 <;> simp only [OutEq] at ho
              obtain ⟨hcd, hpc⟩ := ho
              exact ⟨rfl, hab.restore hcd, fun z hz => by rw [dollar_pres_restore hpc z hz, hpa z hz]⟩
          | some m =>
            simp only [noDollarOpt] at hnm
            refine valEq_bind trivial trivial (ihe ρa ρb m hab hnm) fun mv ρc ρd hcd hpc => ?_
            cases mv with
            | word w cur =>
              dsimp only; split <;> try trivial
              refine outEq_bind trivial trivial (ihssk ρc ρd body hcd hnb) fun o1 o2 ho => ?_
              cases o1 with
              | val _ ρe =>
                cases o2 with
                | val _ ρf =>
                  obtain ⟨_, hef, hpe⟩ := ho
                  have hpr : ∀ z, noDollar z = false → (CoreSem.restore ρc ρe).lookup z = ρ1.lookup z :=
                    fun z hz => by rw [dollar_pres_restore hpe z hz, hpc z hz, hpa z hz]
                  exact outEq_trans hpr (ihw (CoreSem.restore ρc ρe) (CoreSem.restore ρd ρf) c (some m) false cur body (hcd.restore hef) hnc hnm hnb)
                | ret _ _ | brk _ => exact ho.elim
              | ret _ ρe =>
                cases o2 <;> simp only [OutEq] at ho
                obtain ⟨rfl, hef, hpe⟩ := ho
                exact ⟨rfl, hcd.restore hef, fun z hz => by rw [dollar_pres_restore hpe z hz, hpc z hz, hpa z hz]⟩
              | brk ρe =>
                cases o2 <;> simp only [OutEq] at ho
                obtain ⟨hef, hpe⟩ := ho
                exact ⟨rfl, hcd.restore hef, fun z hz => by rw [dollar_pres_restore hpe z hz, hpc z hz, hpa z hz]⟩
            | _ => trivial
      | _ => trivial

/-- `ρ1` is a sub-environment of `ρ2`: every binding in `ρ1` has the same value in `ρ2`. -/
def SubEnv (ρ1 ρ2 : VEnv) : Prop :=
  ∀ x v, ρ1.lookup x = some v → ρ2.lookup x = some v

theorem SubEnv.refl (ρ : VEnv) : SubEnv ρ ρ := fun _ _ h => h

theorem SubEnv.setVar {ρ1 ρ2 : VEnv} (h : SubEnv ρ1 ρ2) (x : String) (v : DV) :
    SubEnv (CoreSem.setVar ρ1 x v) (CoreSem.setVar ρ2 x v) := by
  intro y w hy
  rw [lookup_setVar] at hy ⊢
  by_cases hyx : y = x
  · simp [hyx] at hy ⊢; exact hy
  · simp [hyx] at hy ⊢; exact h y w hy

theorem SubEnv.bindTuple {ρ1 ρ2 : VEnv} (h : SubEnv ρ1 ρ2) :
    ∀ ns vs, SubEnv (CoreSem.bindTuple ρ1 ns vs) (CoreSem.bindTuple ρ2 ns vs)
  | [], _ => h
  | (some _, _) :: _, [] => h
  | (none, _) :: _, [] => h
  | (some x, _) :: ns, v :: vs => SubEnv.bindTuple (h.setVar x v) ns vs
  | (none, _) :: ns, _ :: vs => SubEnv.bindTuple h ns vs

theorem SubEnv.restore {ρ1 ρ2 ρ1' ρ2' : VEnv} (h12 : SubEnv ρ1 ρ2) (h12' : SubEnv ρ1' ρ2')
    (hdom : ∀ x, (ρ1.lookup x).isSome = true → (ρ1'.lookup x).isSome = true) :
    SubEnv (CoreSem.restore ρ1 ρ1') (CoreSem.restore ρ2 ρ2') := by
  intro x v hx
  rw [lookup_restore] at hx ⊢
  cases hl1 : ρ1.lookup x with
  | none => rw [hl1] at hx; cases hx
  | some v0 =>
    rw [hl1] at hx
    have h20 := h12 x v0 hl1
    rw [h20]
    have h1' := hdom x (by simp [hl1])
    cases hl1' : ρ1'.lookup x with
    | none => rw [hl1'] at h1'; cases h1'
    | some v1' =>
      rw [hl1'] at hx; simp only [Option.isSome_some, ↓reduceIte, Option.orElse_some] at hx
      cases hx
      rw [h12' x v1' hl1']

theorem SubEnv.restore_left {ρ1 ρ1' ρ2' : VEnv} (h12' : SubEnv ρ1' ρ2')
    (hdom : ∀ x, (ρ1.lookup x).isSome = true → (ρ1'.lookup x).isSome = true) :
    SubEnv (CoreSem.restore ρ1 ρ1') ρ2' := by
  intro x v hx
  rw [lookup_restore] at hx
  cases hl1 : ρ1.lookup x with
  | none => rw [hl1] at hx; cases hx
  | some v0 =>
    rw [hl1] at hx
    have h1' := hdom x (by simp [hl1])
    cases hl1' : ρ1'.lookup x with
    | none => rw [hl1'] at h1'; cases h1'
    | some v1' =>
      rw [hl1'] at hx; simp only [Option.isSome_some, ↓reduceIte, Option.orElse_some] at hx
      cases hx
      exact h12' x v1' hl1'

theorem readPlace_subEnv {p : Program} {ρ1 ρ2 : VEnv} (hsub : SubEnv ρ1 ρ2) :
    ∀ pl v, CoreSem.readPlace p ρ1 pl = .ok v → CoreSem.readPlace p ρ2 pl = .ok v := by
  intro pl v h
  cases pl with
  | var _ x _ =>
    simp only [CoreSem.readPlace] at h ⊢
    cases hlu : ρ1.lookup x with
    | none => rw [hlu] at h; cases h
    | some vx => rw [hlu] at h; cases h; rw [hsub x v hlu]
  | const _ _ => exact h
  | field _ base _ _ _ =>
    simp only [CoreSem.readPlace] at h ⊢
    obtain ⟨vb, h1, h2⟩ := r_bind_ok h
    rw [readPlace_subEnv hsub base vb h1]; exact h2
  | variantField _ base _ _ =>
    simp only [CoreSem.readPlace] at h ⊢
    obtain ⟨vb, h1, h2⟩ := r_bind_ok h
    rw [readPlace_subEnv hsub base vb h1]; exact h2
  | _ => cases h

def ValSub (ρ1 : VEnv) (r1 r2 : R (DV × VEnv)) : Prop :=
  match r1 with
  | .err => True
  | .trap => r2 = .trap
  | .ok (v, ρ1') => (∀ z, (ρ1.lookup z).isSome = true → (ρ1'.lookup z).isSome = true) ∧
      ∃ ρ2', r2 = .ok (v, ρ2') ∧ SubEnv ρ1' ρ2'

def ValsSub (ρ1 : VEnv) (r1 r2 : R (List DV × VEnv)) : Prop :=
  match r1 with
  | .err => True
  | .trap => r2 = .trap
  | .ok (vs, ρ1') => (∀ z, (ρ1.lookup z).isSome = true → (ρ1'.lookup z).isSome = true) ∧
      ∃ ρ2', r2 = .ok (vs, ρ2') ∧ SubEnv ρ1' ρ2'

def EnvSub (ρ1 : VEnv) (r1 r2 : R VEnv) : Prop :=
  match r1 with
  | .err => True
  | .trap => r2 = .trap
  | .ok ρ1' => (∀ z, (ρ1.lookup z).isSome = true → (ρ1'.lookup z).isSome = true) ∧
      ∃ ρ2', r2 = .ok ρ2' ∧ SubEnv ρ1' ρ2'

def ArgsMutSub (ρ1 : VEnv) (r1 r2 : R (List DV × List CoreSem.MutSlot × VEnv)) : Prop :=
  match r1 with
  | .err => True
  | .trap => r2 = .trap
  | .ok (vs, ms, ρ1') => (∀ z, (ρ1.lookup z).isSome = true → (ρ1'.lookup z).isSome = true) ∧
      ∃ ρ2', r2 = .ok (vs, ms, ρ2') ∧ SubEnv ρ1' ρ2'

def OutLiftValSub (ρ1 : VEnv) (o1 : R CoreSem.Out) (r2 : R (DV × VEnv)) : Prop :=
  match o1 with
  | .err => True
  | .trap => r2 = .trap
  | .ok (.val v ρ1') => (∀ z, (ρ1.lookup z).isSome = true → (ρ1'.lookup z).isSome = true) ∧
      ∃ ρ2', r2 = .ok (v, ρ2') ∧ SubEnv ρ1' ρ2'
  | .ok (.ret _ _) | .ok (.brk _) => False

def OutLiftEnvSub (ρ1 : VEnv) (o1 : R CoreSem.Out) (r2 : R VEnv) : Prop :=
  match o1 with
  | .err => True
  | .trap => r2 = .trap
  | .ok (.val _ ρ1') => (∀ z, (ρ1.lookup z).isSome = true → (ρ1'.lookup z).isSome = true) ∧
      ∃ ρ2', r2 = .ok ρ2' ∧ SubEnv ρ1' ρ2'
  | .ok (.ret _ _) | .ok (.brk _) => False

theorem writeMuts_subEnv {p : Program} : ∀ ms vs ρ1 ρ2, SubEnv ρ1 ρ2 →
    EnvSub ρ1 (CoreSem.writeMuts p ρ1 ms vs) (CoreSem.writeMuts p ρ2 ms vs)
  | [], [], ρ1, ρ2, hsub => ⟨fun _ h => h, ρ2, rfl, hsub⟩
  | [], _ :: _, _, _, _ => trivial
  | m :: _, [], _, _, _ => by cases m <;> trivial
  | .var ty x :: ms, v :: vs, ρ1, ρ2, hsub => by
    simp only [CoreSem.writeMuts]
    split
    · have hrec := writeMuts_subEnv (p := p) ms vs (CoreSem.setVar ρ1 x v) (CoreSem.setVar ρ2 x v) (hsub.setVar x v)
      cases h1 : CoreSem.writeMuts p (CoreSem.setVar ρ1 x v) ms vs with
      | err => trivial
      | trap => rw [h1] at hrec; exact hrec
      | ok ρa =>
        rw [h1] at hrec
        exact ⟨fun z hz => hrec.1 z (by rw [lookup_setVar]; by_cases hzx : z = x <;> simp [hzx, hz]), hrec.2⟩
    · trivial
  | .index x k :: ms, v :: vs, ρ1, ρ2, hsub => by
    simp only [CoreSem.writeMuts]
    split; · trivial
    cases hlu : ρ1.lookup x with
    | none => trivial
    | some vx =>
      rw [hsub x vx hlu]
      cases vx with
      | seq e xs =>
        dsimp only; split
        · split
          · have hrec := writeMuts_subEnv (p := p) ms vs (CoreSem.setVar ρ1 x (.seq e (xs.set k v)))
              (CoreSem.setVar ρ2 x (.seq e (xs.set k v))) (hsub.setVar x _)
            cases h1 : CoreSem.writeMuts p (CoreSem.setVar ρ1 x (.seq e (xs.set k v))) ms vs with
            | err => trivial
            | trap => rw [h1] at hrec; exact hrec
            | ok ρa =>
              rw [h1] at hrec
              exact ⟨fun z hz => hrec.1 z (by rw [lookup_setVar]; by_cases hzx : z = x <;> simp [hzx, hz]), hrec.2⟩
          · trivial
        · rfl
      | _ => trivial

class SubPred {α β} (P : R α → R β → Prop) : Prop where
  err : ∀ b, P .err b
  trap : P .trap .trap

instance (ρ : VEnv) : SubPred (ValSub ρ) := ⟨fun _ => trivial, rfl⟩
instance (ρ : VEnv) : SubPred (ValsSub ρ) := ⟨fun _ => trivial, rfl⟩
instance (ρ : VEnv) : SubPred (EnvSub ρ) := ⟨fun _ => trivial, rfl⟩
instance (ρ : VEnv) : SubPred (ArgsMutSub ρ) := ⟨fun _ => trivial, rfl⟩
instance (ρ : VEnv) : SubPred (OutLiftValSub ρ) := ⟨fun _ => trivial, rfl⟩
instance (ρ : VEnv) : SubPred (OutLiftEnvSub ρ) := ⟨fun _ => trivial, rfl⟩

private theorem valSub_bind {α β} {P : R α → R β → Prop} [hP : SubPred P]
    {ρ0 : VEnv} {r1 r2 : R (DV × VEnv)} {f1 : DV × VEnv → R α} {f2 : DV × VEnv → R β}
    (hr : ValSub ρ0 r1 r2)
    (hf : ∀ v ρa ρb, (∀ z, (ρ0.lookup z).isSome = true → (ρa.lookup z).isSome = true) →
      SubEnv ρa ρb → P (f1 (v, ρa)) (f2 (v, ρb))) :
    P (r1 >>= f1) (r2 >>= f2) := by
  cases r1 with
  | err => exact hP.err _
  | trap => rw [hr]; exact hP.trap
  | ok p =>
    obtain ⟨hdom, ρb, hr2, hsub⟩ := hr
    rw [hr2]; exact hf p.1 p.2 ρb hdom hsub

private theorem valsSub_bind {α β} {P : R α → R β → Prop} [hP : SubPred P]
    {ρ0 : VEnv} {r1 r2 : R (List DV × VEnv)} {f1 : List DV × VEnv → R α} {f2 : List DV × VEnv → R β}
    (hr : ValsSub ρ0 r1 r2)
    (hf : ∀ vs ρa ρb, (∀ z, (ρ0.lookup z).isSome = true → (ρa.lookup z).isSome = true) →
      SubEnv ρa ρb → P (f1 (vs, ρa)) (f2 (vs, ρb))) :
    P (r1 >>= f1) (r2 >>= f2) := by
  cases r1 with
  | err => exact hP.err _
  | trap => rw [hr]; exact hP.trap
  | ok p =>
    obtain ⟨hdom, ρb, hr2, hsub⟩ := hr
    rw [hr2]; exact hf p.1 p.2 ρb hdom hsub

private theorem envSub_bind {α β} {P : R α → R β → Prop} [hP : SubPred P]
    {ρ0 : VEnv} {r1 r2 : R VEnv} {f1 : VEnv → R α} {f2 : VEnv → R β}
    (hr : EnvSub ρ0 r1 r2)
    (hf : ∀ ρa ρb, (∀ z, (ρ0.lookup z).isSome = true → (ρa.lookup z).isSome = true) →
      SubEnv ρa ρb → P (f1 ρa) (f2 ρb)) :
    P (r1 >>= f1) (r2 >>= f2) := by
  cases r1 with
  | err => exact hP.err _
  | trap => rw [hr]; exact hP.trap
  | ok ρa =>
    obtain ⟨hdom, ρb, hr2, hsub⟩ := hr
    rw [hr2]; exact hf ρa ρb hdom hsub

private theorem argsMutSub_bind {α β} {P : R α → R β → Prop} [hP : SubPred P]
    {ρ0 : VEnv} {r1 r2 : R (List DV × List CoreSem.MutSlot × VEnv)}
    {f1 : List DV × List CoreSem.MutSlot × VEnv → R α} {f2 : List DV × List CoreSem.MutSlot × VEnv → R β}
    (hr : ArgsMutSub ρ0 r1 r2)
    (hf : ∀ vs ms ρa ρb, (∀ z, (ρ0.lookup z).isSome = true → (ρa.lookup z).isSome = true) →
      SubEnv ρa ρb → P (f1 (vs, ms, ρa)) (f2 (vs, ms, ρb))) :
    P (r1 >>= f1) (r2 >>= f2) := by
  cases r1 with
  | err => exact hP.err _
  | trap => rw [hr]; exact hP.trap
  | ok p =>
    obtain ⟨hdom, ρb, hr2, hsub⟩ := hr
    rw [hr2]; exact hf p.1 p.2.1 p.2.2 ρb hdom hsub

private theorem r_bind_sub {α β γ} {P : R β → R γ → Prop} [hP : SubPred P]
    (a : R α) {f1 : α → R β} {f2 : α → R γ} (hf : ∀ x, P (f1 x) (f2 x)) :
    P (a >>= f1) (a >>= f2) := by
  cases a with | err => exact hP.err _ | trap => exact hP.trap | ok x => exact hf x

private theorem readPlace_bind_sub {p : Program} {ρ1 ρ2 : VEnv} (hsub : SubEnv ρ1 ρ2) (pl : Place)
    {β γ} {P : R β → R γ → Prop} [hP : SubPred P]
    {f1 : DV → R β} {f2 : DV → R γ} (hf : ∀ v, P (f1 v) (f2 v)) :
    P (CoreSem.readPlace p ρ1 pl >>= f1) (CoreSem.readPlace p ρ2 pl >>= f2) := by
  cases h : CoreSem.readPlace p ρ1 pl with
  | err => exact hP.err _
  | trap => exact absurd h (readPlace_ne_trap p ρ1 pl)
  | ok v => rw [readPlace_subEnv hsub pl v h]; exact hf v

/-- Direct Core evaluation is monotone under `SubEnv`: adding extra bindings to `ρ` never alters
a non-`.err` outcome of `eval`/`evals`/`execs`/`exec`/`evalForUnroll`/`evalArgsMut`. -/
theorem eval_subEnv_core (p : Program) : ∀ n,
    (∀ ρ1 ρ2 e, SubEnv ρ1 ρ2 → ValSub ρ1 (CoreSem.eval n p ρ1 e) (CoreSem.eval n p ρ2 e)) ∧
    (∀ ρ1 ρ2 es, SubEnv ρ1 ρ2 → ValsSub ρ1 (CoreSem.evals n p ρ1 es) (CoreSem.evals n p ρ2 es)) ∧
    (∀ ρ1 ρ2 ss, SubEnv ρ1 ρ2 → EnvSub ρ1 (CoreSem.execs n p ρ1 ss) (CoreSem.execs n p ρ2 ss)) ∧
    (∀ ρ1 ρ2 s, SubEnv ρ1 ρ2 → EnvSub ρ1 (CoreSem.exec n p ρ1 s) (CoreSem.exec n p ρ2 s)) ∧
    (∀ ρ1 ρ2 x w cur k body, SubEnv ρ1 ρ2 →
      EnvSub ρ1 (CoreSem.evalForUnroll n p ρ1 x w cur k body) (CoreSem.evalForUnroll n p ρ2 x w cur k body)) ∧
    (∀ ρ1 ρ2 args, SubEnv ρ1 ρ2 →
      ArgsMutSub ρ1 (CoreSem.evalArgsMut n p ρ1 args) (CoreSem.evalArgsMut n p ρ2 args)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial,
      fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
  | succ n ih =>
    obtain ⟨ihe, ihes, ihss, ihs, ihfu, iham⟩ := ih
    have he : ∀ ρ1 ρ2 e, SubEnv ρ1 ρ2 → ValSub ρ1 (CoreSem.eval (n + 1) p ρ1 e) (CoreSem.eval (n + 1) p ρ2 e) := by
      intro ρ1 ρ2 e hsub
      cases e with
      | lit t k =>
        simp only [CoreSem.eval]; cases t <;> try trivial
        · rename_i w; by_cases hk : k < 2 ^ w.bits <;> simp [hk, ValSub, hsub]
        · rename_i w; by_cases hk : k < 2 ^ w.bits <;> simp [hk, ValSub, hsub]
      | boolLit _ _ | unit _ => exact ⟨fun _ h => h, ρ2, rfl, hsub⟩
      | var _ x _ =>
        simp only [CoreSem.eval]
        cases hlu : ρ1.lookup x with
        | none => trivial
        | some v => rw [hsub x v hlu]; exact ⟨fun _ h => h, ρ2, rfl, hsub⟩
      | const _ x =>
        simp only [CoreSem.eval]
        exact r_bind_sub (CoreSem.constVal p x) fun _ => ⟨fun _ h => h, ρ2, rfl, hsub⟩
      | unary _ op a =>
        simp only [CoreSem.eval]
        refine valSub_bind (ihe ρ1 ρ2 a hsub) fun v ρa ρb hd hs => ?_
        cases op <;> cases v <;> (first | trivial | exact ⟨hd, ρb, rfl, hs⟩)
      | binary _ _ op a b =>
        cases op with
        | and =>
          simp only [CoreSem.eval]
          refine valSub_bind (ihe ρ1 ρ2 a hsub) fun v ρa ρb hd hs => ?_
          cases v with
          | bool bv =>
            cases bv with
            | false => exact ⟨hd, ρb, rfl, hs⟩
            | true =>
              refine valSub_bind (ihe ρa ρb b hs) fun u ρc ρd hd2 hs2 => ?_
              cases u with
              | bool cv => exact ⟨fun z hz => by rw [lookup_restore_isSome]; exact hd z hz, _, rfl, hs.restore hs2 hd2⟩
              | _ => trivial
          | _ => trivial
        | or =>
          simp only [CoreSem.eval]
          refine valSub_bind (ihe ρ1 ρ2 a hsub) fun v ρa ρb hd hs => ?_
          cases v with
          | bool bv =>
            cases bv with
            | true => exact ⟨hd, ρb, rfl, hs⟩
            | false =>
              refine valSub_bind (ihe ρa ρb b hs) fun u ρc ρd hd2 hs2 => ?_
              cases u with
              | bool cv => exact ⟨fun z hz => by rw [lookup_restore_isSome]; exact hd z hz, _, rfl, hs.restore hs2 hd2⟩
              | _ => trivial
          | _ => trivial
        | _ =>
          simp only [CoreSem.eval]
          refine valSub_bind (ihe ρ1 ρ2 a hsub) fun x ρa ρb hd hs => ?_
          refine valSub_bind (ihe ρa ρb b hs) fun y ρc ρd hd2 hs2 => ?_
          exact r_bind_sub _ fun _ => ⟨fun z hz => hd2 z (hd z hz), ρd, rfl, hs2⟩
      | cast t k a =>
        simp only [CoreSem.eval]; split
        · trivial
        · refine valSub_bind (ihe ρ1 ρ2 a hsub) fun v ρa ρb hd hs => ?_
          exact r_bind_sub _ fun _ => ⟨hd, ρb, rfl, hs⟩
      | ite _ c a b =>
        simp only [CoreSem.eval]
        refine valSub_bind (ihe ρ1 ρ2 c hsub) fun v ρa ρb hd hs => ?_
        cases v with
        | bool bv =>
          cases bv <;>
            (refine valSub_bind (ihe ρa ρb _ hs) fun r ρc ρd hd2 hs2 => ?_
             exact ⟨fun z hz => by rw [lookup_restore_isSome]; exact hd z hz, _, rfl, hs.restore hs2 hd2⟩)
        | _ => trivial
      | block _ ss r =>
        simp only [CoreSem.eval]
        refine envSub_bind (ihss ρ1 ρ2 ss hsub) fun ρa ρb hd hs => ?_
        refine valSub_bind (ihe ρa ρb r hs) fun v ρc ρd hd2 hs2 => ?_
        exact ⟨fun z hz => by rw [lookup_restore_isSome]; exact hz, _, rfl,
          hsub.restore hs2 (fun z hz => hd2 z (hd z hz))⟩
      | unreachable _ | unwrapFail _ _ => rfl
      | tuple t es | record t _ es | construct t _ es =>
        simp only [CoreSem.eval]
        refine valsSub_bind (ihes ρ1 ρ2 es hsub) fun vs ρa ρb hd hs => ?_
        simp only [CoreSem.typed]; split <;> (first | trivial | exact ⟨hd, ρb, rfl, hs⟩)
      | field t recv r _ i =>
        simp only [CoreSem.eval]
        refine valSub_bind (ihe ρ1 ρ2 recv hsub) fun v ρa ρb hd hs => ?_
        cases v <;> try trivial
        rename_i vs
        cases p.findData? r <;> try trivial
        dsimp only; split <;> try trivial
        cases vs[i]? <;> try trivial
        simp only [CoreSem.typed]; split <;> (first | trivial | exact ⟨hd, ρb, rfl, hs⟩)
      | variantField t a k i =>
        simp only [CoreSem.eval]
        refine valSub_bind (ihe ρ1 ρ2 a hsub) fun v ρa ρb hd hs => ?_
        cases v <;> try trivial
        rename_i _ _ fs
        dsimp only; split <;> try trivial
        cases fs[i]? <;> try trivial
        simp only [CoreSem.typed]; split <;> (first | trivial | exact ⟨hd, ρb, rfl, hs⟩)
      | cases _ s arms d =>
        simp only [CoreSem.eval]
        refine valSub_bind (ihe ρ1 ρ2 s hsub) fun v ρa ρb hd hs => ?_
        cases v with
        | vnt _ k _ =>
          dsimp only
          cases CoreSem.pick arms k with
          | some body =>
            refine valSub_bind (ihe ρa ρb body hs) fun r ρc ρd hd2 hs2 => ?_
            exact ⟨fun z hz => by rw [lookup_restore_isSome]; exact hd z hz, _, rfl, hs.restore hs2 hd2⟩
          | none =>
            cases d with
            | none => trivial
            | some body =>
              refine valSub_bind (ihe ρa ρb body hs) fun r ρc ρd hd2 hs2 => ?_
              exact ⟨fun z hz => by rw [lookup_restore_isSome]; exact hd z hz, _, rfl, hs.restore hs2 hd2⟩
        | _ => trivial
      | call _ _ f args =>
        simp only [CoreSem.eval]
        refine argsMutSub_bind (iham ρ1 ρ2 args hsub) fun vs ms ρa ρb hd hs => ?_
        dsimp only; split
        · refine r_bind_sub (CoreSem.callFnMut n p f vs) fun res => ?_
          split <;> (first | trivial | exact ⟨hd, ρb, rfl, hs⟩)
        · refine r_bind_sub (CoreSem.callFnMut n p f vs) fun res => ?_
          refine envSub_bind (writeMuts_subEnv ms res.2 ρa ρb hs) fun ρc ρd hd2 hs2 => ?_
          exact ⟨fun z hz => hd2 z (hd z hz), ρd, rfl, hs2⟩
      | ofPlace _ pl =>
        simp only [CoreSem.eval]
        exact readPlace_bind_sub hsub pl fun _ => ⟨fun _ h => h, ρ2, rfl, hsub⟩
      | arrayLit t es =>
        simp only [CoreSem.eval]
        refine valsSub_bind (ihes ρ1 ρ2 es hsub) fun vs ρa ρb hd hs => ?_
        cases eraseTyT t <;> try trivial
        simp only [CoreSem.typed]; split <;> (first | trivial | exact ⟨hd, ρb, rfl, hs⟩)
      | arrayRepeat t a k =>
        simp only [CoreSem.eval]
        refine valSub_bind (ihe ρ1 ρ2 a hsub) fun v ρa ρb hd hs => ?_
        cases eraseTyT t <;> try trivial
        dsimp only; split <;> try trivial
        simp only [CoreSem.typed]; split <;> (first | trivial | exact ⟨hd, ρb, rfl, hs⟩)
      | index t _ arr i _ =>
        simp only [CoreSem.eval]
        refine valSub_bind (ihe ρ1 ρ2 arr hsub) fun av ρa ρb hd hs => ?_
        refine valSub_bind (ihe ρa ρb i hs) fun iv ρc ρd hd2 hs2 => ?_
        cases av with
        | seq ety xs =>
          refine r_bind_sub (CoreSem.idxToNat iv) fun k => ?_
          cases xs[k]? with
          | none => rfl
          | some x => dsimp only; split <;> (first | trivial | exact ⟨fun z hz => hd2 z (hd z hz), ρd, rfl, hs2⟩)
        | _ => trivial
      | sliceOp t _ op pls args _ =>
        cases op with
        | len =>
          rcases pls with _ | ⟨pl, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          rcases args with _ | _ <;> try (simp only [CoreSem.eval]; trivial)
          simp only [CoreSem.eval]
          refine readPlace_bind_sub hsub pl fun v => ?_
          cases v with
          | seq _ xs => by_cases hl : xs.length < 2 ^ 64 <;> simp [hl, ValSub, hsub]
          | _ => trivial
        | copyFrom =>
          rcases pls with _ | ⟨pl1, _ | ⟨pl2, _ | _⟩⟩ <;> try (simp only [CoreSem.eval]; trivial)
          rcases args with _ | _ <;> try (simp only [CoreSem.eval]; trivial)
          cases pl1 with
          | var _ x _ =>
            simp only [CoreSem.eval]
            cases hlu : ρ1.lookup x with
            | none => trivial
            | some vx =>
              rw [hsub x vx hlu]
              cases vx <;> try trivial
              rename_i e xs
              refine readPlace_bind_sub hsub pl2 fun v2 => ?_
              cases v2 <;> try trivial
              rename_i e2 ys
              dsimp only; split <;> try trivial
              split
              · split <;> (first | trivial |
                  exact ⟨fun z hz => by rw [lookup_setVar]; by_cases hzx : z = x <;> simp [hzx, hz], _, rfl, hsub.setVar x _⟩)
              · rfl
          | _ => simp only [CoreSem.eval]; trivial
        | fill =>
          rcases pls with _ | ⟨pl1, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          rcases args with _ | ⟨fe, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          cases pl1 with
          | var _ x _ =>
            simp only [CoreSem.eval]
            cases hlu : ρ1.lookup x with
            | none => trivial
            | some vx =>
              rw [hsub x vx hlu]
              cases vx <;> try trivial
              rename_i e xs
              refine valSub_bind (ihe ρ1 ρ2 fe hsub) fun fv ρa ρb hd hs => ?_
              dsimp only; split <;> (first | trivial |
                exact ⟨fun z hz => by rw [lookup_setVar]; by_cases hzx : z = x <;> simp [hzx, hd z hz], _, rfl, hs.setVar x _⟩)
          | _ => simp only [CoreSem.eval]; trivial
        | bufNew =>
          cases pls <;> cases args <;> try (simp only [CoreSem.eval]; trivial)
          simp only [CoreSem.eval]; cases eraseTyT t <;> (first | trivial | exact ⟨fun _ h => h, ρ2, rfl, hsub⟩)
        | bufWithCap =>
          rcases pls with _ | _ <;> try (simp only [CoreSem.eval]; trivial)
          rcases args with _ | ⟨e, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          simp only [CoreSem.eval]
          refine valSub_bind (ihe ρ1 ρ2 e hsub) fun _ ρa ρb hd hs => ?_
          cases eraseTyT t <;> (first | trivial | exact ⟨hd, ρb, rfl, hs⟩)
        | bufZeros =>
          rcases pls with _ | _ <;> try (simp only [CoreSem.eval]; trivial)
          rcases args with _ | ⟨e, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          simp only [CoreSem.eval]
          refine valSub_bind (ihe ρ1 ρ2 e hsub) fun nv ρa ρb hd hs => ?_
          refine r_bind_sub (CoreSem.idxToNat nv) fun k => ?_
          cases eraseTyT t <;> try trivial
          rename_i ety; dsimp only; cases CoreSem.zeroOfTy ety with
          | none => trivial
          | some z => exact ⟨hd, ρb, rfl, hs⟩
        | bufLit _ =>
          cases pls <;> cases args <;> try (simp only [CoreSem.eval]; trivial)
          simp only [CoreSem.eval]; cases eraseTyT t <;> try trivial
          rename_i ety; cases ety <;> try trivial
          rename_i w; cases w <;> (first | trivial | exact ⟨fun _ h => h, ρ2, rfl, hsub⟩)
        | bufShare =>
          rcases pls with _ | ⟨pl, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          rcases args with _ | _ <;> try (simp only [CoreSem.eval]; trivial)
          simp only [CoreSem.eval]
          exact readPlace_bind_sub hsub pl fun _ => ⟨fun _ h => h, ρ2, rfl, hsub⟩
        | bufOfSlice =>
          rcases pls with _ | ⟨pl, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          rcases args with _ | _ <;> try (simp only [CoreSem.eval]; trivial)
          simp only [CoreSem.eval]
          refine readPlace_bind_sub hsub pl fun v => ?_
          cases v <;> cases eraseTyT t <;> try trivial
          dsimp only; split <;> try trivial
          simp only [CoreSem.typed]; split <;> (first | trivial | exact ⟨fun _ h => h, ρ2, rfl, hsub⟩)
        | bufPush =>
          rcases pls with _ | ⟨pl1, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          rcases args with _ | ⟨ve, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          cases pl1 with
          | var _ x _ =>
            simp only [CoreSem.eval]
            cases hlu : ρ1.lookup x with
            | none => trivial
            | some vx =>
              rw [hsub x vx hlu]
              cases vx <;> try trivial
              rename_i e xs
              refine valSub_bind (ihe ρ1 ρ2 ve hsub) fun val ρa ρb hd hs => ?_
              dsimp only; split <;> (first | trivial |
                exact ⟨fun z hz => by rw [lookup_setVar]; by_cases hzx : z = x <;> simp [hzx, hd z hz], _, rfl, hs.setVar x _⟩)
          | _ => simp only [CoreSem.eval]; trivial
        | bufAppend =>
          rcases pls with _ | ⟨pl1, _ | ⟨pl2, _ | _⟩⟩ <;> try (simp only [CoreSem.eval]; trivial)
          rcases args with _ | _ <;> try (simp only [CoreSem.eval]; trivial)
          cases pl1 with
          | var _ x _ =>
            simp only [CoreSem.eval]
            cases hlu : ρ1.lookup x with
            | none => trivial
            | some vx =>
              rw [hsub x vx hlu]
              cases vx <;> try trivial
              rename_i e xs
              refine readPlace_bind_sub hsub pl2 fun v2 => ?_
              cases v2 <;> try trivial
              rename_i e2 ys
              dsimp only; split <;> (first | trivial |
                exact ⟨fun z hz => by rw [lookup_setVar]; by_cases hzx : z = x <;> simp [hzx, hz], _, rfl, hsub.setVar x _⟩)
          | _ => simp only [CoreSem.eval]; trivial
        | bufResize =>
          rcases pls with _ | ⟨pl1, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          rcases args with _ | ⟨ne, _ | ⟨fe, _ | _⟩⟩ <;> try (simp only [CoreSem.eval]; trivial)
          cases pl1 with
          | var _ x _ =>
            simp only [CoreSem.eval]
            cases hlu : ρ1.lookup x with
            | none => trivial
            | some vx =>
              rw [hsub x vx hlu]
              cases vx <;> try trivial
              rename_i e xs
              refine valSub_bind (ihe ρ1 ρ2 ne hsub) fun nv ρa ρb hd hs => ?_
              refine valSub_bind (ihe ρa ρb fe hs) fun fv ρc ρd hd2 hs2 => ?_
              refine r_bind_sub (CoreSem.idxToNat nv) fun k => ?_
              dsimp only; split <;> (first | trivial |
                exact ⟨fun z hz => by rw [lookup_setVar]; by_cases hzx : z = x <;> simp [hzx, hd2 z (hd z hz)], _, rfl, hs2.setVar x _⟩)
          | _ => simp only [CoreSem.eval]; trivial
        | bufResizeUninit =>
          rcases pls with _ | ⟨pl1, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          rcases args with _ | ⟨ne, _ | ⟨fe, _ | _⟩⟩ <;> try (simp only [CoreSem.eval]; trivial)
          cases pl1 with
          | var _ x _ =>
            simp only [CoreSem.eval]
            cases hlu : ρ1.lookup x with
            | none => trivial
            | some vx =>
              rw [hsub x vx hlu]
              cases vx <;> try trivial
              rename_i e xs
              refine valSub_bind (ihe ρ1 ρ2 ne hsub) fun nv ρa ρb hd hs => ?_
              refine valSub_bind (ihe ρa ρb fe hs) fun fv ρc ρd hd2 hs2 => ?_
              refine r_bind_sub (CoreSem.idxToNat nv) fun k => ?_
              dsimp only; split <;> (first | trivial |
                exact ⟨fun z hz => by rw [lookup_setVar]; by_cases hzx : z = x <;> simp [hzx, hd2 z (hd z hz)], _, rfl, hs2.setVar x _⟩)
          | _ => simp only [CoreSem.eval]; trivial
        | bufTruncate =>
          rcases pls with _ | ⟨pl1, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          rcases args with _ | ⟨ne, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          cases pl1 with
          | var _ x _ =>
            simp only [CoreSem.eval]
            cases hlu : ρ1.lookup x with
            | none => trivial
            | some vx =>
              rw [hsub x vx hlu]
              cases vx <;> try trivial
              rename_i e xs
              refine valSub_bind (ihe ρ1 ρ2 ne hsub) fun nv ρa ρb hd hs => ?_
              refine r_bind_sub (CoreSem.idxToNat nv) fun k => ?_
              exact ⟨fun z hz => by rw [lookup_setVar]; by_cases hzx : z = x <;> simp [hzx, hd z hz], _, rfl, hs.setVar x _⟩
          | _ => simp only [CoreSem.eval]; trivial
        | bufSwap =>
          rcases pls with _ | ⟨pl1, _ | _⟩ <;> try (simp only [CoreSem.eval]; trivial)
          rcases args with _ | ⟨ie, _ | ⟨je, _ | _⟩⟩ <;> try (simp only [CoreSem.eval]; trivial)
          · simp only [CoreSem.eval]
            exact readPlace_bind_sub hsub pl1 fun _ => ⟨fun _ h => h, ρ2, rfl, hsub⟩
          · cases pl1 with
            | var _ x _ =>
              simp only [CoreSem.eval]
              cases hlu : ρ1.lookup x with
              | none => trivial
              | some vx =>
                rw [hsub x vx hlu]
                cases vx <;> try trivial
                rename_i e xs
                refine valSub_bind (ihe ρ1 ρ2 ie hsub) fun iv ρa ρb hd hs => ?_
                refine valSub_bind (ihe ρa ρb je hs) fun jv ρc ρd hd2 hs2 => ?_
                refine r_bind_sub (CoreSem.idxToNat iv) fun ii => ?_
                refine r_bind_sub (CoreSem.idxToNat jv) fun jj => ?_
                cases xs[ii]? <;> cases xs[jj]? <;> (first | rfl |
                  exact ⟨fun z hz => by rw [lookup_setVar]; by_cases hzx : z = x <;> simp [hzx, hd2 z (hd z hz)], _, rfl, hs2.setVar x _⟩)
            | _ => simp only [CoreSem.eval]; trivial
        | _ => simp only [CoreSem.eval]; trivial
      | intrinsic _ _ _ | prim _ _ _ => trivial
    refine ⟨he, ?_, ?_, ?_, ?_, ?_⟩
    · intro ρ1 ρ2 es hsub
      cases es with
      | nil => exact ⟨fun _ h => h, ρ2, rfl, hsub⟩
      | cons e es =>
        simp only [CoreSem.evals]
        refine valSub_bind (ihe ρ1 ρ2 e hsub) fun v ρa ρb hd hs => ?_
        refine valsSub_bind (ihes ρa ρb es hs) fun vs ρc ρd hd2 hs2 => ?_
        exact ⟨fun z hz => hd2 z (hd z hz), ρd, rfl, hs2⟩
    · intro ρ1 ρ2 ss hsub
      cases ss with
      | nil => exact ⟨fun _ h => h, ρ2, rfl, hsub⟩
      | cons s ss =>
        simp only [CoreSem.execs]
        refine envSub_bind (ihs ρ1 ρ2 s hsub) fun ρa ρb hd hs => ?_
        have hrec := ihss ρa ρb ss hs
        cases h1 : CoreSem.execs n p ρa ss with
        | err => trivial
        | trap => rw [h1] at hrec; exact hrec
        | ok ρc => rw [h1] at hrec; exact ⟨fun z hz => hrec.1 z (hd z hz), hrec.2⟩
    · intro ρ1 ρ2 s hsub
      cases s with
      | «let» _ x _ _ e =>
        simp only [CoreSem.exec]
        refine valSub_bind (ihe ρ1 ρ2 e hsub) fun v ρa ρb hd hs => ?_
        exact ⟨fun z hz => by rw [lookup_setVar]; by_cases hzx : z = x <;> simp [hzx, hd z hz], _, rfl, hs.setVar x v⟩
      | assign _ pl e =>
        cases pl with
        | var _ x _ =>
          simp only [CoreSem.exec]
          refine valSub_bind (ihe ρ1 ρ2 e hsub) fun v ρa ρb hd hs => ?_
          exact ⟨fun z hz => by rw [lookup_setVar]; by_cases hzx : z = x <;> simp [hzx, hd z hz], _, rfl, hs.setVar x v⟩
        | index _ _ base i _ =>
          cases base with
          | var _ x _ =>
            simp only [CoreSem.exec]
            cases hlu : ρ1.lookup x with
            | none => trivial
            | some vx =>
              rw [hsub x vx hlu]
              cases vx <;> try trivial
              rename_i _ xs
              refine valSub_bind (ihe ρ1 ρ2 i hsub) fun iv ρa ρb hd hs => ?_
              refine r_bind_sub (CoreSem.idxToNat iv) fun k => ?_
              dsimp only; split
              · refine valSub_bind (ihe ρa ρb e hs) fun v ρc ρd hd2 hs2 => ?_
                cases hlu2 : ρc.lookup x with
                | none => trivial
                | some vx' =>
                  rw [hs2 x vx' hlu2]
                  cases vx' <;> try trivial
                  rename_i e' xs'
                  dsimp only
                  by_cases hk2 : k < xs'.length
                  · simp only [hk2, ↓reduceIte]
                    by_cases hty : CoreSem.hasTy p e' v = true
                    · simp only [hty, ↓reduceIte]
                      exact ⟨fun z hz => by rw [lookup_setVar]; by_cases hzx : z = x <;> simp [hzx, hd2 z (hd z hz)], _, rfl, hs2.setVar x _⟩
                    · simp only [hty, Bool.false_eq_true, ↓reduceIte]; trivial
                  · simp only [hk2, ↓reduceIte]; rfl
              · rfl
          | _ => trivial
        | _ => trivial
      | expr _ e =>
        simp only [CoreSem.exec]
        exact valSub_bind (ihe ρ1 ρ2 e hsub) fun _ _ ρb hd hs => ⟨hd, ρb, rfl, hs⟩
      | letTuple _ ns e =>
        simp only [CoreSem.exec]
        refine valSub_bind (ihe ρ1 ρ2 e hsub) fun v ρa ρb hd hs => ?_
        cases v with
        | tup vs =>
          dsimp only; split <;> try trivial
          have hdomBT : ∀ (ns' : List (Option String × CTy)) (vs' : List DV) (ρ : VEnv) z,
              (ρ.lookup z).isSome = true → ((CoreSem.bindTuple ρ ns' vs').lookup z).isSome = true := by
            intro ns'
            induction ns' with
            | nil => intro _ _ _ h; exact h
            | cons p ns' ihbt =>
              intro vs' ρ z hz
              rcases p with ⟨nm, _⟩
              cases vs' with
              | nil => cases nm <;> exact hz
              | cons v' vs' =>
                cases nm with
                | none => exact ihbt vs' ρ z hz
                | some x => exact ihbt vs' _ z (by rw [lookup_setVar]; by_cases hzx : z = x <;> simp [hzx, hz])
          exact ⟨fun z hz => hdomBT ns vs ρa z (hd z hz), _, rfl, hs.bindTuple ns vs⟩
        | _ => trivial
      | forRange _ x w lo hi body =>
        cases lo with
        | lit _ a =>
          cases hi with
          | lit _ b =>
            simp only [CoreSem.exec]; split <;> try trivial
            refine envSub_bind (ihfu ρ1 ρ2 x w a (b - a) body hsub) fun ρa ρb hd hs => ?_
            exact ⟨fun z hz => by rw [lookup_restore_isSome]; exact hz, _, rfl, hsub.restore hs hd⟩
          | _ => simp only [CoreSem.exec]; trivial
        | _ => simp only [CoreSem.exec]; trivial
      | _ => trivial
    · intro ρ1 ρ2 x w cur k body hsub
      cases k with
      | zero => exact ⟨fun _ h => h, ρ2, rfl, hsub⟩
      | succ k =>
        simp only [CoreSem.evalForUnroll]
        refine envSub_bind (ihss _ _ body (hsub.setVar x (.word w cur))) fun ρa ρb hd hs => ?_
        have hrec := ihfu ρa ρb x w (cur + 1) k body hs
        cases h1 : CoreSem.evalForUnroll n p ρa x w (cur + 1) k body with
        | err => trivial
        | trap => rw [h1] at hrec; exact hrec
        | ok ρc =>
          rw [h1] at hrec
          exact ⟨fun z hz => hrec.1 z (hd z (by rw [lookup_setVar]; by_cases hzx : z = x <;> simp [hzx, hz])), hrec.2⟩
    · intro ρ1 ρ2 args hsub
      cases args with
      | nil => exact ⟨fun _ h => h, ρ2, rfl, hsub⟩
      | cons a as =>
        cases a with
        | val e | refTemp e =>
          simp only [CoreSem.evalArgsMut]
          refine valSub_bind (ihe ρ1 ρ2 e hsub) fun v ρa ρb hd hs => ?_
          refine argsMutSub_bind (iham ρa ρb as hs) fun vs ms ρc ρd hd2 hs2 => ?_
          exact ⟨fun z hz => hd2 z (hd z hz), ρd, rfl, hs2⟩
        | ref pl =>
          simp only [CoreSem.evalArgsMut]
          refine readPlace_bind_sub hsub pl fun v => ?_
          refine argsMutSub_bind (iham ρ1 ρ2 as hsub) fun vs ms ρc ρd hd2 hs2 => ?_
          exact ⟨hd2, ρd, rfl, hs2⟩
        | refMut pl =>
          cases pl with
          | var _ x _ =>
            simp only [CoreSem.evalArgsMut]
            cases hlu : ρ1.lookup x with | none => trivial | some v =>
              rw [hsub x v hlu]
              refine argsMutSub_bind (iham ρ1 ρ2 as hsub) fun vs ms ρc ρd hd2 hs2 => ?_
              exact ⟨hd2, ρd, rfl, hs2⟩
          | index t _ base i _ =>
            cases base with
            | var _ x _ =>
              simp only [CoreSem.evalArgsMut]
              cases hlu : ρ1.lookup x with
              | none => trivial
              | some vx =>
                rw [hsub x vx hlu]
                cases vx <;> try trivial
                rename_i ety xs
                refine valSub_bind (ihe ρ1 ρ2 i hsub) fun iv ρa ρb hd hs => ?_
                refine r_bind_sub (CoreSem.idxToNat iv) fun k => ?_
                cases xs[k]? with
                | none => rfl
                | some v =>
                  dsimp only; split <;> try trivial
                  refine argsMutSub_bind (iham ρa ρb as hs) fun vs ms ρc ρd hd2 hs2 => ?_
                  exact ⟨fun z hz => hd2 z (hd z hz), ρd, rfl, hs2⟩
            | _ => trivial
          | _ => trivial

private theorem outLiftVal_bind {α β} {P : R α → R β → Prop} [hP : SubPred P]
    {ρ0 : VEnv} {o1 : R CoreSem.Out} {r2 : R (DV × VEnv)} {f1 : CoreSem.Out → R α} {f2 : DV × VEnv → R β}
    (hr : OutLiftValSub ρ0 o1 r2)
    (hf : ∀ v ρa ρb, (∀ z, (ρ0.lookup z).isSome = true → (ρa.lookup z).isSome = true) →
      SubEnv ρa ρb → P (f1 (.val v ρa)) (f2 (v, ρb))) :
    P (o1 >>= f1) (r2 >>= f2) := by
  cases o1 with
  | err => exact hP.err _
  | trap => rw [hr]; exact hP.trap
  | ok o =>
    cases o with
    | val v ρa =>
      obtain ⟨hdom, ρb, hr2, hsub⟩ := hr
      rw [hr2]; exact hf v ρa ρb hdom hsub
    | ret _ _ | brk _ => exact hr.elim

private theorem outLiftEnv_bind {α β} {P : R α → R β → Prop} [hP : SubPred P]
    {ρ0 : VEnv} {o1 : R CoreSem.Out} {r2 : R VEnv} {f1 : CoreSem.Out → R α} {f2 : VEnv → R β}
    (hr : OutLiftEnvSub ρ0 o1 r2)
    (hf : ∀ v ρa ρb, (∀ z, (ρ0.lookup z).isSome = true → (ρa.lookup z).isSome = true) →
      SubEnv ρa ρb → P (f1 (.val v ρa)) (f2 ρb)) :
    P (o1 >>= f1) (r2 >>= f2) := by
  cases o1 with
  | err => exact hP.err _
  | trap => rw [hr]; exact hP.trap
  | ok o =>
    cases o with
    | val v ρa =>
      obtain ⟨hdom, ρb, hr2, hsub⟩ := hr
      rw [hr2]; exact hf v ρa ρb hdom hsub
    | ret _ _ | brk _ => exact hr.elim

private theorem fragArms_pick {G : String → Bool} : ∀ {arms : List CaseArm} {k : Nat} {b : Expr},
    fragArms G arms = true → CoreSem.pick arms k = some b → fragE G b = true
  | [], _, _, _, h => by simp [CoreSem.pick] at h
  | .mk vs b' :: rest, k, b, hf, hp => by
    simp only [fragArms, Bool.and_eq_true] at hf
    simp only [CoreSem.pick] at hp
    split at hp
    · cases hp; exact hf.1
    · exact fragArms_pick hf.2 hp

/-- Lifting `CoreSem.evalK`/`execsK`/`execK`/`evalFor` to direct `CoreSem.eval`/`execs`/`exec`/`evalForUnroll`
on the direct fragment (`fragE`/`fragS`/`fragSs`, including unrolled `for` loops), under `SubEnv`. -/
theorem evalK_lift_sub (p : Program) (G : String → Bool) : ∀ n,
    (∀ ρ1 ρ2 e, SubEnv ρ1 ρ2 → fragE G e = true →
      OutLiftValSub ρ1 (CoreSem.evalK n p ρ1 e) (CoreSem.eval n p ρ2 e)) ∧
    (∀ ρ1 ρ2 ss, SubEnv ρ1 ρ2 → fragSs G ss = true →
      OutLiftEnvSub ρ1 (CoreSem.execsK n p ρ1 ss) (CoreSem.execs n p ρ2 ss)) ∧
    (∀ ρ1 ρ2 s, SubEnv ρ1 ρ2 → fragS G s = true →
      OutLiftEnvSub ρ1 (CoreSem.execK n p ρ1 s) (CoreSem.exec n p ρ2 s)) ∧
    (∀ ρ1 ρ2 x w i b body, SubEnv ρ1 ρ2 → fragSs G body = true →
      OutLiftEnvSub ρ1 (CoreSem.evalFor n p ρ1 x w i b body) (CoreSem.evalForUnroll n p ρ2 x w i (b - i) body)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial,
      fun _ _ _ _ _ _ _ _ _ => trivial⟩
  | succ n ih =>
    obtain ⟨ihe, ihss, ihs, ihf⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ρ1 ρ2 e hsub hf
      have hleaf : ∀ e0, CoreSem.evalK (n + 1) p ρ1 e0 = (do let r ← CoreSem.eval n p ρ1 e0; pure (.val r.1 r.2)) →
          OutLiftValSub ρ1 (CoreSem.evalK (n + 1) p ρ1 e0) (CoreSem.eval (n + 1) p ρ2 e0) := by
        intro e0 heqK
        rw [heqK]
        have hs := (eval_subEnv_core p n).1 ρ1 ρ2 e0 hsub
        cases h1 : CoreSem.eval n p ρ1 e0 with
        | err => trivial
        | trap =>
          rw [h1] at hs
          exact (eval_mono_core p n (n + 1) (Nat.le_succ n)).1 ρ2 e0 (by rw [hs]; exact fun h => by cases h) ▸ hs
        | ok res =>
          rw [h1] at hs
          obtain ⟨hd, ρb, hr2, hsub'⟩ := hs
          have hmono := (eval_mono_core p n (n + 1) (Nat.le_succ n)).1 ρ2 e0 (by rw [hr2]; exact fun h => by cases h)
          exact ⟨hd, ρb, hmono.trans hr2, hsub'⟩
      cases e with
      | block _ ss r =>
        simp only [fragE, Bool.and_eq_true] at hf
        simp only [CoreSem.evalK, CoreSem.eval]
        refine outLiftEnv_bind (ihss ρ1 ρ2 ss hsub hf.1) fun _ ρa ρb hd hs => ?_
        refine outLiftVal_bind (ihe ρa ρb r hs hf.2) fun v ρc ρd hd2 hs2 => ?_
        exact ⟨fun z hz => by rw [lookup_restore_isSome]; exact hz, _, rfl,
          hsub.restore hs2 (fun z hz => hd2 z (hd z hz))⟩
      | ite _ c a b =>
        simp only [fragE, Bool.and_eq_true] at hf
        simp only [CoreSem.evalK, CoreSem.eval]
        refine outLiftVal_bind (ihe ρ1 ρ2 c hsub hf.1.1) fun v ρa ρb hd hs => ?_
        cases v with
        | bool bv =>
          cases bv <;>
            (refine outLiftVal_bind (ihe ρa ρb _ hs (by first | exact hf.1.2 | exact hf.2)) fun r ρc ρd hd2 hs2 => ?_
             exact ⟨fun z hz => by rw [lookup_restore_isSome]; exact hd z hz, _, rfl, hs.restore hs2 hd2⟩)
        | _ => trivial
      | cases _ s arms d =>
        simp only [fragE, Bool.and_eq_true] at hf
        simp only [CoreSem.evalK, CoreSem.eval]
        refine outLiftVal_bind (ihe ρ1 ρ2 s hsub hf.1.1.1.1) fun v ρa ρb hd hs => ?_
        cases v with
        | vnt _ k _ =>
          dsimp only
          cases hpk : CoreSem.pick arms k with
          | some body =>
            refine outLiftVal_bind (ihe ρa ρb body hs (fragArms_pick hf.1.1.2 hpk)) fun r ρc ρd hd2 hs2 => ?_
            exact ⟨fun z hz => by rw [lookup_restore_isSome]; exact hd z hz, _, rfl, hs.restore hs2 hd2⟩
          | none =>
            cases d with
            | none => trivial
            | some body =>
              simp only [fragOpt] at hf
              refine outLiftVal_bind (ihe ρa ρb body hs hf.1.2) fun r ρc ρd hd2 hs2 => ?_
              exact ⟨fun z hz => by rw [lookup_restore_isSome]; exact hd z hz, _, rfl, hs.restore hs2 hd2⟩
        | _ => trivial
      | binary _ _ op a b =>
        simp only [fragE, Bool.and_eq_true] at hf
        cases op with
        | and =>
          simp only [CoreSem.evalK, CoreSem.eval]
          refine outLiftVal_bind (ihe ρ1 ρ2 a hsub hf.1.2) fun v ρa ρb hd hs => ?_
          cases v with
          | bool bv =>
            cases bv with
            | false => exact ⟨hd, ρb, rfl, hs⟩
            | true =>
              refine outLiftVal_bind (ihe ρa ρb b hs hf.2) fun u ρc ρd hd2 hs2 => ?_
              cases u with
              | bool _ => exact ⟨fun z hz => by rw [lookup_restore_isSome]; exact hd z hz, _, rfl, hs.restore hs2 hd2⟩
              | _ => trivial
          | _ => trivial
        | or =>
          simp only [CoreSem.evalK, CoreSem.eval]
          refine outLiftVal_bind (ihe ρ1 ρ2 a hsub hf.1.2) fun v ρa ρb hd hs => ?_
          cases v with
          | bool bv =>
            cases bv with
            | true => exact ⟨hd, ρb, rfl, hs⟩
            | false =>
              refine outLiftVal_bind (ihe ρa ρb b hs hf.2) fun u ρc ρd hd2 hs2 => ?_
              cases u with
              | bool _ => exact ⟨fun z hz => by rw [lookup_restore_isSome]; exact hd z hz, _, rfl, hs.restore hs2 hd2⟩
              | _ => trivial
          | _ => trivial
        | _ =>
          simp only [CoreSem.evalK, CoreSem.eval]
          refine outLiftVal_bind (ihe ρ1 ρ2 a hsub hf.1.2) fun x ρa ρb hd hs => ?_
          refine outLiftVal_bind (ihe ρa ρb b hs hf.2) fun y ρc ρd hd2 hs2 => ?_
          exact r_bind_sub _ fun _ => ⟨fun z hz => hd2 z (hd z hz), ρd, rfl, hs2⟩
      | _ => exact hleaf _ rfl
    · intro ρ1 ρ2 ss hsub hf
      cases ss with
      | nil =>
        cases n with
        | zero => trivial
        | succ n => exact ⟨fun _ h => h, ρ2, rfl, hsub⟩
      | cons s ss =>
        simp only [fragSs, Bool.and_eq_true] at hf
        simp only [CoreSem.execsK, CoreSem.execs]
        refine outLiftEnv_bind (ihs ρ1 ρ2 s hsub hf.1) fun _ ρa ρb hd hs => ?_
        dsimp only
        have hrec := ihss ρa ρb ss hs hf.2
        cases h1 : CoreSem.execsK n p ρa ss with
        | err => trivial
        | trap => rw [h1] at hrec; exact hrec
        | ok o =>
          cases o with
          | val _ ρc =>
            rw [h1] at hrec; exact ⟨fun z hz => hrec.1 z (hd z hz), hrec.2⟩
          | ret _ _ | brk _ => rw [h1] at hrec; exact hrec.elim
    · intro ρ1 ρ2 s hsub hf
      cases s with
      | «let» _ x _ _ e =>
        simp only [fragS] at hf
        simp only [CoreSem.execK, CoreSem.exec]
        refine outLiftVal_bind (ihe ρ1 ρ2 e hsub hf) fun v ρa ρb hd hs => ?_
        exact ⟨fun z hz => by rw [lookup_setVar]; by_cases hzx : z = x <;> simp [hzx, hd z hz], _, rfl, hs.setVar x v⟩
      | assign _ pl e =>
        cases pl with
        | var _ x _ =>
          simp only [fragS] at hf
          simp only [CoreSem.execK, CoreSem.exec]
          refine outLiftVal_bind (ihe ρ1 ρ2 e hsub hf) fun v ρa ρb hd hs => ?_
          exact ⟨fun z hz => by rw [lookup_setVar]; by_cases hzx : z = x <;> simp [hzx, hd z hz], _, rfl, hs.setVar x v⟩
        | index _ _ base i _ =>
          cases base with
          | var _ x _ =>
            simp only [fragS, Bool.and_eq_true] at hf
            simp only [CoreSem.execK, CoreSem.exec]
            cases hlu : ρ1.lookup x with
            | none => trivial
            | some vx =>
              rw [hsub x vx hlu]
              cases vx with
              | seq _ xs =>
                refine outLiftVal_bind (ihe ρ1 ρ2 i hsub hf.1) fun iv ρa ρb hd hs => ?_
                refine r_bind_sub (CoreSem.idxToNat iv) fun k => ?_
                dsimp only
                split
                · refine outLiftVal_bind (ihe ρa ρb e hs hf.2) fun v ρc ρd hd2 hs2 => ?_
                  dsimp only
                  cases hlu2 : ρc.lookup x with
                  | none => trivial
                  | some vx' =>
                    rw [hs2 x vx' hlu2]
                    cases vx' with
                    | seq e' xs' =>
                      dsimp only
                      by_cases hk2 : k < xs'.length
                      · simp only [hk2, ↓reduceIte]
                        by_cases hty : CoreSem.hasTy p e' v = true
                        · simp only [hty, ↓reduceIte]
                          exact ⟨fun z hz => by rw [lookup_setVar]; by_cases hzx : z = x <;> simp [hzx, hd2 z (hd z hz)], _, rfl, hs2.setVar x _⟩
                        · simp only [hty, Bool.false_eq_true, ↓reduceIte]; trivial
                      · simp only [hk2, ↓reduceIte]; rfl
                    | _ => trivial
                · rfl
              | _ => trivial
          | _ => simp [fragS] at hf
        | _ => simp [fragS] at hf
      | expr _ e =>
        simp only [fragS] at hf
        simp only [CoreSem.execK, CoreSem.exec]
        exact outLiftVal_bind (ihe ρ1 ρ2 e hsub hf) fun _ _ ρb hd hs => ⟨hd, ρb, rfl, hs⟩
      | letTuple pos ns e =>
        simp only [CoreSem.execK]
        have hs := (eval_subEnv_core p n).2.2.2.1 ρ1 ρ2 (.letTuple pos ns e) hsub
        cases h1 : CoreSem.exec n p ρ1 (.letTuple pos ns e) with
        | err => trivial
        | trap =>
          rw [h1] at hs
          exact (eval_mono_core p n (n + 1) (Nat.le_succ n)).2.2.2.1 ρ2 _ (by rw [hs]; exact fun h => by cases h) ▸ hs
        | ok ρa =>
          rw [h1] at hs
          obtain ⟨hd, ρb, hr2, hsub'⟩ := hs
          have hmono := (eval_mono_core p n (n + 1) (Nat.le_succ n)).2.2.2.1 ρ2 _ (by rw [hr2]; exact fun h => by cases h)
          exact ⟨hd, ρb, hmono.trans hr2, hsub'⟩
      | forRange _ x w lo hi body =>
        cases lo with
        | lit t1 a =>
          cases hi with
          | lit t2 b =>
            simp only [fragS, Bool.and_eq_true, decide_eq_true_eq] at hf
            have hba : b ≤ a + 64 := hf.1
            have hfb : fragSs G body = true := hf.2
            clear hf
            simp only [CoreSem.execK, CoreSem.exec]
            cases n with
            | zero => trivial
            | succ n' =>
              have hstep : ∀ (wl wh : Width), b < 2 ^ wh.bits →
                  OutLiftEnvSub ρ1
                    (if wl = w ∧ wh = w ∧ (ρ1.lookup x).isNone = true then CoreSem.evalFor (n' + 1) p ρ1 x w a b body else .err)
                    (if (decide (b ≤ a + 64) && decide (b < 2 ^ w.bits)) = true then do
                      let ρ1_1 ← CoreSem.evalForUnroll (n' + 1) p ρ2 x w a (b - a) body
                      pure (CoreSem.restore ρ2 ρ1_1)
                    else .err) := by
                intro wl wh hb
                split <;> try trivial
                rename_i hcond; obtain ⟨rfl, rfl, _⟩ := hcond
                have hgd : (decide (b ≤ a + 64) && decide (b < 2 ^ wh.bits)) = true := by simp [hba, hb]
                simp only [hgd, ↓reduceIte]
                have hrec := ihf ρ1 ρ2 x wh a b body hsub hfb
                cases hfor : CoreSem.evalFor (n' + 1) p ρ1 x wh a b body with
                | err => trivial
                | trap => rw [hfor] at hrec; rw [hrec]; rfl
                | ok o =>
                  cases o with
                  | val _ ρa =>
                    rw [hfor] at hrec
                    obtain ⟨hd, ρb, hr2, hsub'⟩ := hrec
                    have hdom_eq := (evalK_dom_core p (n' + 1)).2.2.2.1 ρ1 x wh a b body _ hfor
                    rw [hr2]
                    refine ⟨hd, CoreSem.restore ρ2 ρb, rfl, fun z v hz => ?_⟩
                    rw [lookup_restore]
                    have h1s : (ρ1.lookup z).isSome = true := by rw [← hdom_eq z, hz]; rfl
                    cases hl1 : ρ1.lookup z with
                    | none => rw [hl1] at h1s; cases h1s
                    | some v0 => rw [hsub z v0 hl1, hsub' z v hz]; rfl
                  | ret _ _ | brk _ => rw [hfor] at hrec; exact hrec.elim
              simp only [CoreSem.eval]
              cases t1 <;> simp only [Clever.Kernel.CoreSem.err_bind] <;> try trivial
              · split <;> simp only [Clever.Kernel.CoreSem.ok_bind, Clever.Kernel.CoreSem.err_bind] <;> try trivial
                cases t2 <;> simp only [Clever.Kernel.CoreSem.err_bind] <;> try trivial
                · split <;> simp only [Clever.Kernel.CoreSem.ok_bind, Clever.Kernel.CoreSem.err_bind] <;> try trivial
                  exact hstep _ _ ‹_›
                · split <;> simp only [Clever.Kernel.CoreSem.ok_bind, Clever.Kernel.CoreSem.err_bind] <;> try trivial
                  exact hstep _ _ ‹_›
              · split <;> simp only [Clever.Kernel.CoreSem.ok_bind, Clever.Kernel.CoreSem.err_bind] <;> try trivial
                cases t2 <;> simp only [Clever.Kernel.CoreSem.err_bind] <;> try trivial
                · split <;> simp only [Clever.Kernel.CoreSem.ok_bind, Clever.Kernel.CoreSem.err_bind] <;> try trivial
                  exact hstep _ _ ‹_›
                · split <;> simp only [Clever.Kernel.CoreSem.ok_bind, Clever.Kernel.CoreSem.err_bind] <;> try trivial
                  exact hstep _ _ ‹_›
          | _ => simp [fragS] at hf
        | _ => simp [fragS] at hf
      | _ => simp [fragS] at hf
    · intro ρ1 ρ2 x w i b body hsub hf
      simp only [CoreSem.evalFor]
      by_cases hlt : i < b
      · have hbi : b - i = (b - (i + 1)) + 1 := by omega
        simp only [hlt, ↓reduceIte, hbi, CoreSem.evalForUnroll]
        refine outLiftEnv_bind (ihss _ _ body (hsub.setVar x (.word w i)) hf) fun _ ρa ρb hd hs => ?_
        dsimp only
        have hdom1 : ∀ z, (ρ1.lookup z).isSome = true → (ρa.lookup z).isSome = true :=
          fun z hz => hd z (by rw [lookup_setVar]; by_cases hzx : z = x <;> simp [hzx, hz])
        have hrec := ihf (CoreSem.restore ρ1 ρa) ρb x w (i + 1) b body (hs.restore_left hdom1) hf
        cases h1 : CoreSem.evalFor n p (CoreSem.restore ρ1 ρa) x w (i + 1) b body with
        | err => trivial
        | trap => rw [h1] at hrec; exact hrec
        | ok o =>
          cases o with
          | val _ ρc =>
            rw [h1] at hrec
            exact ⟨fun z hz => hrec.1 z (by rw [lookup_restore_isSome]; exact hz), hrec.2⟩
          | ret _ _ | brk _ => rw [h1] at hrec; exact hrec.elim
      · have hbi : b - i = 0 := by omega
        simp only [hlt, ↓reduceIte, hbi, CoreSem.evalForUnroll]
        exact ⟨fun _ h => h, ρ2, rfl, hsub⟩

/-- Corollary of `evalK_lift_sub`: when `fragE G e = true`, any non-`.err` outcome of `evalK` is
matched by `eval` with the exact same value and lookup-equal environment. -/
theorem evalK_lift_frag {p : Program} {G : String → Bool} {n : Nat} {ρ : VEnv} {e : Expr}
    (hf : fragE G e = true) :
    match CoreSem.evalK n p ρ e with
    | .err => True
    | .trap => CoreSem.eval n p ρ e = .trap
    | .ok (.val v ρ') => ∃ ρ'', CoreSem.eval n p ρ e = .ok (v, ρ'') ∧ ∀ x, ρ''.lookup x = ρ'.lookup x
    | .ok (.ret _ _) | .ok (.brk _) => False := by
  have h := (evalK_lift_sub p G n).1 ρ ρ e (SubEnv.refl ρ) hf
  cases hk : CoreSem.evalK n p ρ e with
  | err => trivial
  | trap => rw [hk] at h; exact h
  | ok o =>
    cases o with
    | val v ρ' =>
      rw [hk] at h
      obtain ⟨_, ρ'', he, hsub⟩ := h
      have hdk := (evalK_dom_core p n).1 ρ e (.val v ρ') hk
      have hde := (eval_dom_eq p n).1 ρ e v ρ'' he
      refine ⟨ρ'', he, fun x => ?_⟩
      cases hl1 : ρ'.lookup x with
      | some w => exact hsub x w hl1
      | none =>
        have hnone : (ρ''.lookup x).isSome = false := by rw [hde x, ← hdk x, hl1]; rfl
        cases hl2 : ρ''.lookup x with | none => rfl | some _ => rw [hl2] at hnone; cases hnone
    | ret _ _ | brk _ => rw [hk] at h; exact h.elim

/-- Universal `FreshDollar` preservation from `EnvRel`, `NodupEnv`, domain monotonicity, and
`$`-preservation. -/
theorem freshDollar_of_envRel {K : List CTy} {A : Env} {ρ ρ' : VEnv} {s s' : St}
    (hnd : NodupEnv s) (hnd' : NodupEnv s') (hfd : FreshDollar s)
    (hF : s.fns.size ≤ s'.fns.size)
    (hρ : EnvRel C K A ρ s.env) (hρ' : EnvRel C K A ρ' s'.env)
    (hdom : ∀ x, (ρ.lookup x).isSome = true → (ρ'.lookup x).isSome = true)
    (hpres : ∀ x, noDollar x = false → ρ'.lookup x = ρ.lookup x) :
    FreshDollar s' := by
  have hsub : ∀ x ∈ s.env.map (·.1), x ∈ s'.env.map (·.1) := by
    intro x hx
    have h1 := env_mem_map_iff_lookup.1 hx
    have h2 : (ρ.lookup x).isSome = true := by rw [envRel_dom_iff hρ]; exact h1
    have h3 : (s'.env.lookup x).isSome = true := by rw [← envRel_dom_iff hρ']; exact hdom x h2
    exact env_mem_map_iff_lookup.2 h3
  have hlen : s.env.length ≤ s'.env.length := by
    have := nodupStr_length_le hnd hsub
    simpa [List.length_map] using this
  intro p hp
  cases hndp : noDollar p.1 with
  | true => exact .inl hndp
  | false =>
    have h1 : (s'.env.lookup p.1).isSome = true := env_mem_map_iff_lookup.1 (List.mem_map.2 ⟨p, hp, rfl⟩)
    have h2 : (ρ'.lookup p.1).isSome = true := by rw [envRel_dom_iff hρ']; exact h1
    rw [hpres p.1 hndp] at h2
    have h3 : (s.env.lookup p.1).isSome = true := by rw [← envRel_dom_iff hρ]; exact h2
    obtain ⟨q, hq, hqp⟩ := List.mem_map.1 (env_mem_map_iff_lookup.2 h3)
    have hd := hfd q hq
    rw [hqp] at hd
    exact dollarKeyOK_mono hF (.inr hlen) hd

end Clever.Kernel.Rec.FromCoreSound
