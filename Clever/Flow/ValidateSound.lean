import Clever.Flow.Validate
import Clever.Flow.ValidateProofs
import Clever.Flow.ValidateSem

/-!
# Clever.Flow.ValidateSound — the translation validator is sound

`checkFunc_sound`: when `Validate.checkFunc f g` accepts, `g` refines `f` in the semantics
of `Clever/Flow/ValidateSem.lean` (`FlowSem.Refines`), for every pair of well-typed
functions made of the instructions that semantics describes and the walker below covers.

The proof follows the walker. Both sides are evaluated over one hash-consed term graph
(`Store`); a term's meaning is `val`, its value given the arguments, computed over the
graph (an operation from its operands' values, with the interpreter's own operations). The
invariant `Inv` says the graph is well formed (operands come before the node), the
hash-consing index only maps a node to its own id, and every node's static interval holds
its value. Each side's symbolic state is related to the state of its run (`SideRel`: each
local the walker binds holds its term's value; on the input side, each local it does not
bind was never written), and the facts of the path hold (`PathOK`). Every function of the
walker the proof goes through is shown to keep these, by a lemma on what it computes when it
succeeds (`Ok`); a rejection (`throw`) proves nothing and needs nothing.

Standard axioms only (`proofs/validate_audit.lean`).
-/

namespace Clever.Flow.Validate

open Interp (binNat)

/-! ## Running the walker's monad -/

/-- `x`, run with configuration `cfg` from state `st`, succeeds with `a`, in state `st'`. -/
def Ok {α : Type} (x : M α) (cfg : Cfg) (st : St) (a : α) (st' : St) : Prop :=
  ((x.run cfg).run).run st = (.ok a, st')

theorem run_bind {α β} (x : M α) (f : α → M β) (cfg st) :
    (((x >>= f).run cfg).run).run st =
      match ((x.run cfg).run).run st with
      | (.ok a, s1) => (((f a).run cfg).run).run s1
      | (.error e, s1) => (.error e, s1) := by
  rw [ReaderT.run_bind, ExceptT.run_bind, StateT.run_bind]
  rcases h : StateT.run (ExceptT.run (ReaderT.run x cfg)) st with ⟨_ | a, s1⟩ <;> rfl

theorem ok_bind {α β} {x : M α} {f : α → M β} {cfg st b st'} :
    Ok (x >>= f) cfg st b st' ↔ ∃ a st1, Ok x cfg st a st1 ∧ Ok (f a) cfg st1 b st' := by
  simp only [Ok, run_bind]
  constructor
  · intro h
    revert h
    rcases hx : StateT.run (ExceptT.run (ReaderT.run x cfg)) st with ⟨_ | a, s1⟩
    · intro h; injection h with h1; cases h1
    · intro h; exact ⟨a, s1, rfl, h⟩
  · rintro ⟨a, s1, h1, h2⟩
    simp only [h1]; exact h2

theorem ok_pure {α} {a b : α} {cfg st st'} : Ok (pure a : M α) cfg st b st' ↔ b = a ∧ st' = st := by
  simp only [Ok]
  show (Except.ok a, st) = (Except.ok b, st') ↔ _
  simp [eq_comm]

theorem not_ok_throw {α} {e : String} {cfg st a st'} : ¬ Ok (throw e : M α) cfg st a st' := by
  simp only [Ok]
  show ¬ (Except.error e, st) = (Except.ok a, st')
  simp

theorem ok_get {cfg st a st'} : Ok (get : M St) cfg st a st' ↔ a = st ∧ st' = st := by
  simp only [Ok]; show (Except.ok st, st) = (Except.ok a, st') ↔ _; simp [eq_comm]

theorem ok_read {cfg st a st'} : Ok (read : M Cfg) cfg st a st' ↔ a = cfg ∧ st' = st := by
  simp only [Ok]; show (Except.ok cfg, st) = (Except.ok a, st') ↔ _; simp [eq_comm]

theorem ok_set {cfg st s' a st'} : Ok (set s' : M Unit) cfg st a st' ↔ st' = s' := by
  simp only [Ok]; show (Except.ok (), s') = (Except.ok a, st') ↔ _; simp [eq_comm]

theorem ok_modify {f : St → St} {cfg st a st'} : Ok (modify f : M Unit) cfg st a st' ↔ st' = f st := by
  simp only [Ok]; show (Except.ok (), f st) = (Except.ok a, st') ↔ _; simp [eq_comm]

theorem ok_modifyGet {α} {f : St → α × St} {cfg st a st'} :
    Ok (modifyGet f : M α) cfg st a st' ↔ a = (f st).1 ∧ st' = (f st).2 := by
  simp only [Ok]; show (Except.ok (f st).1, (f st).2) = (Except.ok a, st') ↔ _; simp [eq_comm]

theorem ok_ite {α} {c : Prop} [Decidable c] {x y : M α} {cfg st a st'} :
    Ok (if c then x else y) cfg st a st' ↔ (c ∧ Ok x cfg st a st') ∨ (¬ c ∧ Ok y cfg st a st') := by
  by_cases h : c <;> simp [h]

/-! ## The meaning of a term

A term's value is computed over the graph from the arguments (`Env`): an operation from its
operands' values, with the interpreter's operations; a parameter is its argument. Every
other node (an `undef` read, the world, ...) has the value 0 here: nothing the proof uses
depends on it. An operand that does not come before its node (never, by `Inv.wf`) makes the
value 0, which keeps `val` total. -/

/-- The values of the function's inputs, and for each join the path the run took. -/
structure Env where
  arg  : Nat → Nat
  pick : Nat → Nat := fun _ => 0

/-- The operands of a node. -/
def Node.args : Node → List Nat
  | .bin _ _ a b => [a, b]
  | .un _ _ _ a => [a]
  | .sel c a b => [c, a, b]
  | .ptr r o => [r, o]
  | .mem _ as _ => as
  | .load s a _ _ => [s, a]
  | .phi _ ins => ins
  | .op _ as _ => as
  | .res e _ => [e]
  | _ => []

def val (E : Env) (nodes : Array Node) (i : Nat) : Nat :=
  match nodes[i]? with
  | some (.imm n) => n
  | some (.sym k _) => E.arg k
  | some (.bin op w a b) =>
    if h : a < i ∧ b < i then binNat op w (val E nodes a) (val E nodes b) else 0
  | some (.un k fw tw a) => if h : a < i then FlowSem.unNat k fw tw (val E nodes a) else 0
  | some (.sel c a b) =>
    if h : c < i ∧ a < i ∧ b < i then
      (if val E nodes c ≠ 0 then val E nodes a else val E nodes b)
    else 0
  | some (.phi j ins) =>
    match ins[E.pick j]? with
    | some a => if h : a < i then val E nodes a else 0
    | none => 0
  | _ => 0
termination_by i

/-- The value of node `n` from the values of its operands. -/
def nodeVal (E : Env) (nodes : Array Node) : Node → Nat
  | .imm n => n
  | .sym k _ => E.arg k
  | .bin op w a b => binNat op w (val E nodes a) (val E nodes b)
  | .un k fw tw a => FlowSem.unNat k fw tw (val E nodes a)
  | .sel c a b => if val E nodes c ≠ 0 then val E nodes a else val E nodes b
  | .phi j ins =>
    match ins[E.pick j]? with
    | some a => val E nodes a
    | none => 0
  | _ => 0

theorem val_eq (E : Env) (nodes : Array Node) (i : Nat) (n : Node) (h : nodes[i]? = some n)
    (hw : ∀ a ∈ n.args, a < i) : val E nodes i = nodeVal E nodes n := by
  rw [val]; rw [h]
  cases n <;> simp_all [Node.args, nodeVal]
  case phi j ins =>
    cases hp : ins[E.pick j]? with
    | none => rfl
    | some a => simp [hw a (List.mem_of_getElem? hp)]

/-- `nodes'` extends `nodes`: the same nodes at the same ids, maybe more after them. -/
def Prefix (nodes nodes' : Array Node) : Prop :=
  nodes.size ≤ nodes'.size ∧ ∀ i, i < nodes.size → nodes'[i]? = nodes[i]?

theorem Prefix.refl (nodes : Array Node) : Prefix nodes nodes := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Prefix.trans {a b c : Array Node} (h1 : Prefix a b) (h2 : Prefix b c) : Prefix a c :=
  ⟨Nat.le_trans h1.1 h2.1, fun i hi => by rw [h2.2 i (Nat.lt_of_lt_of_le hi h1.1), h1.2 i hi]⟩

theorem Prefix.push (nodes : Array Node) (n : Node) : Prefix nodes (nodes.push n) :=
  ⟨by simp, fun i hi => by simp [Array.getElem?_push, Nat.ne_of_lt hi]⟩

/-- Adding nodes after `i` leaves its value alone. -/
theorem val_prefix (E : Env) {nodes nodes' : Array Node} (hp : Prefix nodes nodes') :
    ∀ i, i < nodes.size → val E nodes' i = val E nodes i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    rw [val, val, hp.2 i hi]
    split <;> try rfl
    · split
      · next h => rw [ih _ h.1 (by omega), ih _ h.2 (by omega)]
      · rfl
    · split
      · next h => rw [ih _ h (by omega)]
      · rfl
    · split
      · next h => rw [ih _ h.1 (by omega), ih _ h.2.1 (by omega), ih _ h.2.2 (by omega)]
      · rfl
    · split
      · split
        · next h => rw [ih _ h (by omega)]
        · rfl
      · rfl

/-! ## The term graph's invariant -/

structure Inv (E : Env) (S : Store) : Prop where
  size : S.srng.size = S.nodes.size
  /-- The hash-consing index maps a node only to its own id. -/
  ix   : ∀ (n : Node) (i : Nat), S.ix[n]? = some i → S.nodes[i]? = some n
  /-- Operands come before their node. -/
  wf   : ∀ (i : Nat) (n : Node), S.nodes[i]? = some n → ∀ a ∈ n.args, a < i
  /-- The static interval of every node holds its value. -/
  srng : ∀ (i : Nat) (r : Rng), S.srng[i]? = some r → r.Mem (val E S.nodes i)
  /-- The operand of a width conversion is a value of its source width. -/
  un   : ∀ (i k : Nat) (fw tw : W) (a : Nat), S.nodes[i]? = some (.un k fw tw a) →
    val E S.nodes a < fw.modulus
  /-- The operands of an operation at width `w` are values of the width. -/
  binOk : ∀ (i : Nat) (op : BinOp) (w : W) (a b : Nat), S.nodes[i]? = some (.bin op w a b) →
    val E S.nodes a < w.modulus ∧ val E S.nodes b < w.modulus

theorem Inv.lt {E : Env} {S : Store} (h : Inv E S) {i : Nat} {n : Node} (hn : S.nodes[i]? = some n) : i < S.nodes.size := by
  rcases Nat.lt_or_ge i S.nodes.size with hi | hi
  · exact hi
  · simp [Array.getElem?_eq_none hi] at hn

theorem Inv.val_eq {E : Env} {S : Store} (h : Inv E S) {i : Nat} {n : Node} (hn : S.nodes[i]? = some n) :
    val E S.nodes i = nodeVal E S.nodes n :=
  Validate.val_eq E S.nodes i n hn (h.wf i n hn)

theorem nodeVal_prefix (E : Env) {nodes nodes' : Array Node} (hp : Prefix nodes nodes')
    (n : Node) (hn : ∀ a ∈ n.args, a < nodes.size) : nodeVal E nodes' n = nodeVal E nodes n := by
  cases n
  case phi j ins =>
    simp only [nodeVal, Node.args] at hn ⊢
    cases hq : ins[E.pick j]? with
    | none => rfl
    | some a => exact val_prefix E hp a (hn a (List.mem_of_getElem? hq))
  all_goals simp only [nodeVal, Node.args, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq] at hn ⊢
  all_goals first
    | rfl
    | (rw [val_prefix E hp _ hn.1, val_prefix E hp _ hn.2])
    | (rw [val_prefix E hp _ hn])
    | (rw [val_prefix E hp _ hn.1, val_prefix E hp _ hn.2.1, val_prefix E hp _ hn.2.2])

/-- The operand of a width conversion is of its source width (what `Inv.un` keeps). -/
def UnOk (E : Env) (nodes : Array Node) : Node → Prop
  | .un _ fw _ a => val E nodes a < fw.modulus
  | .bin _ w a b => val E nodes a < w.modulus ∧ val E nodes b < w.modulus
  | _ => True

theorem getElem?_push_size {α} (xs : Array α) (x : α) : (xs.push x)[xs.size]? = some x := by
  simp [Array.getElem?_push]

theorem getElem?_push_lt {α} (xs : Array α) (x : α) {i : Nat} (h : i < xs.size) :
    (xs.push x)[i]? = xs[i]? := by
  simp [Array.getElem?_push, Nat.ne_of_lt h]

/-- `mk n r` returns an id of node `n`. When the node is new, `r` must hold its value
(`hr`) and its operands must exist (`hargs`); the graph keeps its invariant. -/
theorem mk_spec {E : Env} {n : Node} {r : Rng} {cfg : Cfg} {st st' : St} {i : Nat}
    (hinv : Inv E st.store) (hargs : ∀ a ∈ n.args, a < st.store.nodes.size)
    (hr : r.Mem (nodeVal E st.store.nodes n)) (hun : UnOk E st.store.nodes n)
    (h : Ok (mk n r) cfg st i st') :
    Inv E st'.store ∧ Prefix st.store.nodes st'.store.nodes ∧ st'.store.nodes[i]? = some n ∧
      val E st'.store.nodes i = nodeVal E st.store.nodes n ∧ st'.exits = st.exits ∧
      st'.next = st.next ∧ st'.loads = st.loads := by
  unfold mk at h
  rw [ok_modifyGet] at h
  obtain ⟨hi, hst⟩ := h
  rcases st with ⟨⟨nodes, ix, srng⟩, exits, next, steps, trail, loads⟩
  have hsz : srng.size = nodes.size := hinv.size
  have hix : ∀ (n : Node) (i : Nat), ix[n]? = some i → nodes[i]? = some n := hinv.ix
  have hwf : ∀ (i : Nat) (n : Node), nodes[i]? = some n → ∀ a ∈ n.args, a < i := hinv.wf
  have hsr : ∀ (i : Nat) (r : Rng), srng[i]? = some r → r.Mem (val E nodes i) := hinv.srng
  have hu : ∀ (i k : Nat) (fw tw : W) (a : Nat), nodes[i]? = some (.un k fw tw a) →
      val E nodes a < fw.modulus := hinv.un
  have hbo : ∀ (i : Nat) (op : BinOp) (w : W) (a b : Nat), nodes[i]? = some (.bin op w a b) →
      val E nodes a < w.modulus ∧ val E nodes b < w.modulus := hinv.binOk
  simp only at hargs hr hun hi hst ⊢
  cases hj : ix.get? n with
  | some j =>
    simp only [hj] at hi hst; subst hi; subst hst
    have hn := hix n i (by simpa using hj)
    exact ⟨hinv, Prefix.refl _, hn, Validate.val_eq E nodes i n hn (hwf i n hn), rfl, rfl, rfl⟩
  | none =>
    simp only [hj] at hi hst; subst hi; subst hst
    have hp : Prefix nodes (nodes.push n) := Prefix.push nodes n
    have hv : val E (nodes.push n) nodes.size = nodeVal E nodes n := by
      rw [val_eq E (nodes.push n) nodes.size n (getElem?_push_size _ _) hargs]
      exact nodeVal_prefix E hp n hargs
    -- the ids of the new graph: an old one, or the new node's
    have cases_id : ∀ i', (nodes.push n)[i']? ≠ none →
        (i' < nodes.size ∧ (nodes.push n)[i']? = nodes[i']?) ∨ i' = nodes.size := by
      intro i' hne
      rcases Nat.lt_or_ge i' nodes.size with hlt | hge
      · exact Or.inl ⟨hlt, getElem?_push_lt _ _ hlt⟩
      · right
        rcases Nat.lt_or_ge i' (nodes.size + 1) with hlt' | hge'
        · omega
        · exact absurd (Array.getElem?_eq_none (by simp; omega)) hne
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hp, getElem?_push_size _ _, hv, rfl, rfl, rfl⟩
    · simp [hsz]
    · intro n' i' h'
      simp only at h'
      rw [Std.HashMap.getElem?_insert] at h'
      split at h'
      · next he =>
        have : n = n' := by simpa using he
        subst this; cases h'; exact getElem?_push_size _ _
      · have := hix n' i' h'
        rw [getElem?_push_lt _ _ (Inv.lt (S := ⟨nodes, ix, srng⟩) hinv this)]; exact this
    · intro i' n' h'
      simp only at h'
      rcases cases_id i' (by rw [h']; simp) with ⟨hlt, he⟩ | rfl
      · rw [he] at h'; exact hwf i' n' h'
      · rw [getElem?_push_size] at h'; cases h'; exact hargs
    · intro i' r' h'
      simp only at h'
      have hne : (nodes.push n)[i']? ≠ none := by
        intro hn
        have : (srng.push r)[i']? = none := Array.getElem?_eq_none (by
          have := (Array.getElem?_eq_none_iff).1 hn; simp at this ⊢; omega)
        rw [this] at h'; cases h'
      simp only
      rcases cases_id i' hne with ⟨hlt, _⟩ | rfl
      · rw [getElem?_push_lt _ _ (by omega)] at h'
        rw [val_prefix E hp i' hlt]; exact hsr i' r' h'
      · rw [← hsz, getElem?_push_size] at h'; cases h'
        rw [hv]; exact hr
    · intro i' k fw tw a h'
      simp only at h' ⊢
      rcases cases_id i' (by rw [h']; simp) with ⟨hlt, he⟩ | rfl
      · rw [he] at h'
        have ha : a < nodes.size := Nat.lt_trans (hwf i' _ h' a (by simp [Node.args])) hlt
        rw [val_prefix E hp a ha]; exact hu i' k fw tw a h'
      · rw [getElem?_push_size] at h'; cases h'
        have ha : a < nodes.size := hargs a (by simp [Node.args])
        rw [val_prefix E hp a ha]; exact hun
    · intro i' op w a b h'
      simp only at h' ⊢
      rcases cases_id i' (by rw [h']; simp) with ⟨hlt, he⟩ | rfl
      · rw [he] at h'
        have ha : a < nodes.size := Nat.lt_trans (hwf i' _ h' a (by simp [Node.args])) hlt
        have hb : b < nodes.size := Nat.lt_trans (hwf i' _ h' b (by simp [Node.args])) hlt
        rw [val_prefix E hp a ha, val_prefix E hp b hb]; exact hbo i' op w a b h'
      · rw [getElem?_push_size] at h'; cases h'
        have ha : a < nodes.size := hargs a (by simp [Node.args])
        have hb : b < nodes.size := hargs b (by simp [Node.args])
        rw [val_prefix E hp a ha, val_prefix E hp b hb]; exact hun

theorem node_spec {cfg : Cfg} {st st' : St} {i : Nat} {n : Node} (h : Ok (node i) cfg st n st') :
    st' = st ∧ n = st.store.nodes[i]! := by
  unfold node at h
  rw [ok_bind] at h
  obtain ⟨a, st1, h1, h2⟩ := h
  rw [ok_get] at h1; obtain ⟨ha, hs⟩ := h1
  rw [ok_pure] at h2; obtain ⟨hn, hs'⟩ := h2
  rw [hs', hs, hn, ha]; exact ⟨rfl, rfl⟩

theorem getElem!_some {xs : Array Node} {i : Nat} (h : i < xs.size) : xs[i]? = some xs[i]! := by
  simp [h]

theorem immOf_spec {E : Env} {cfg : Cfg} {st st' : St} {i : Nat} {o : Option Nat}
    (hinv : Inv E st.store) (hi : i < st.store.nodes.size) (h : Ok (immOf? i) cfg st o st') :
    st' = st ∧ ∀ n, o = some n → st.store.nodes[i]? = some (Node.imm n) ∧
      val E st.store.nodes i = n := by
  unfold immOf? at h
  rw [ok_bind] at h
  obtain ⟨nd, st1, h1, h2⟩ := h
  obtain ⟨hs1, hnd⟩ := node_spec h1
  rw [hs1] at h2
  split at h2 <;> rw [ok_pure] at h2 <;> obtain ⟨ho, hs⟩ := h2 <;> subst ho
  · next _ n =>
    refine ⟨hs, fun m hm => ?_⟩
    cases hm
    have : st.store.nodes[i]? = some (Node.imm n) := by rw [getElem!_some hi, ← hnd]
    exact ⟨this, by rw [hinv.val_eq this]; rfl⟩
  · exact ⟨hs, fun _ hm => by cases hm⟩

theorem srngOf_spec {E : Env} {cfg : Cfg} {st st' : St} {i : Nat} {r : Rng}
    (hinv : Inv E st.store) (hi : i < st.store.nodes.size) (h : Ok (srngOf i) cfg st r st') :
    st' = st ∧ r.Mem (val E st.store.nodes i) := by
  unfold srngOf at h
  rw [ok_bind] at h
  obtain ⟨a, st1, h1, h2⟩ := h
  rw [ok_get] at h1; obtain ⟨ha, hs⟩ := h1
  rw [ok_pure] at h2; obtain ⟨hr, hs'⟩ := h2
  rw [hs', hs, hr, ha]
  refine ⟨rfl, ?_⟩
  have hs : i < st.store.srng.size := by rw [hinv.size]; exact hi
  have : st.store.srng[i]? = some st.store.srng[i] := by simp [hs]
  simp only [this, Option.getD_some]
  exact hinv.srng i _ this

/-- The facts a path knows about terms of the graph hold. -/
structure PathOK (E : Env) (S : Store) (s : Side) : Prop where
  rng     : ∀ t r, s.rng[t]? = some r → t < S.nodes.size ∧ r.Mem (val E S.nodes t)
  truth   : ∀ t v, s.truth[t]? = some v → t < S.nodes.size ∧ (val E S.nodes t != 0) = v
  rel     : ∀ a p, p ∈ facts s a → a < S.nodes.size ∧ p.2 < S.nodes.size ∧
              relSem p.1 (val E S.nodes a) (val E S.nodes p.2)

theorem PathOK.prefix {E : Env} {S S' : Store} {s : Side} (h : PathOK E S s)
    (hp : Prefix S.nodes S'.nodes) : PathOK E S' s where
  rng t r ht := by
    obtain ⟨h1, h2⟩ := h.rng t r ht
    exact ⟨Nat.lt_of_lt_of_le h1 hp.1, by rw [val_prefix E hp t h1]; exact h2⟩
  truth t v ht := by
    obtain ⟨h1, h2⟩ := h.truth t v ht
    exact ⟨Nat.lt_of_lt_of_le h1 hp.1, by rw [val_prefix E hp t h1]; exact h2⟩
  rel a p hm := by
    obtain ⟨h1, h2, h3⟩ := h.rel a p hm
    exact ⟨Nat.lt_of_lt_of_le h1 hp.1, Nat.lt_of_lt_of_le h2 hp.1,
      by rw [val_prefix E hp a h1, val_prefix E hp p.2 h2]; exact h3⟩

theorem rangeOf_spec {E : Env} {cfg : Cfg} {st st' : St} {s : Side} {t : Nat} {r : Rng}
    (hinv : Inv E st.store) (hp : PathOK E st.store s) (ht : t < st.store.nodes.size)
    (h : Ok (rangeOf s t) cfg st r st') : st' = st ∧ r.Mem (val E st.store.nodes t) := by
  unfold rangeOf at h
  split at h
  · next r' hr =>
    rw [ok_pure] at h; obtain ⟨h1, h2⟩ := h; rw [h1, h2]; exact ⟨rfl, (hp.rng t r' hr).2⟩
  · exact srngOf_spec hinv ht h

theorem mkImm_spec {E : Env} {cfg : Cfg} {st st' : St} {n i : Nat} (hinv : Inv E st.store)
    (h : Ok (mkImm n) cfg st i st') :
    Inv E st'.store ∧ Prefix st.store.nodes st'.store.nodes ∧ i < st'.store.nodes.size ∧
      val E st'.store.nodes i = n ∧ st'.exits = st.exits ∧ st'.next = st.next ∧
      st'.loads = st.loads := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := mk_spec (n := .imm n) (r := Rng.exact n) hinv
    (by simp [Node.args]) (by simp [nodeVal, Rng.exact, Rng.Mem]) (by simp [UnOk]) h
  exact ⟨h1, h2, h1.lt h3, h4, h5⟩

/-! ## Terms of operations -/

/-- Step through one `bind` of a successful run: `ok_step h as a st₁ h₁` splits
`h : Ok (x >>= f) ..` into `h₁ : Ok x .. a st₁` and `h : Ok (f a) ..`. -/
macro "ok_step " h:ident " as " a:ident st:ident h1:ident : tactic =>
  `(tactic| (rw [ok_bind] at $h:ident
             obtain ⟨$a:ident, $st:ident, $h1:ident, $h:ident⟩ := $h:ident
             try simp only [] at $h:ident))

/-- What a step of the walker that makes a term keeps: the graph only grows, keeps its
invariant, and holds the term `t`, of value `v`. -/
structure Made (E : Env) (st st' : St) (t v : Nat) : Prop where
  inv   : Inv E st'.store
  pre   : Prefix st.store.nodes st'.store.nodes
  lt    : t < st'.store.nodes.size
  eqv   : val E st'.store.nodes t = v
  exits : st'.exits = st.exits
  next  : st'.next = st.next

/-- `binRng` holds the result of `op` on `x` and `y` whatever intervals hold them. -/
def RngOk (op : BinOp) (w : W) (x y : Nat) : Prop :=
  ∀ ra rb : Rng, ra.Mem x → rb.Mem y → (binRng op w ra rb).Mem (binNat op w x y)

theorem rngOk_of_lt {op : BinOp} {w : W} {x y : Nat} (hx : x < w.modulus) (hy : y < w.modulus) :
    RngOk op w x y := fun ra rb ha hb => binRng_sound op w ra rb x y ha hb hx hy

/-- For `add`, whatever the operands. -/
theorem rngOk_add (w : W) (x y : Nat) : RngOk .add w x y := by
  intro ra rb ha hb
  unfold Rng.Mem at ha hb
  simp only [binRng]
  split
  · next h =>
    have : x + y < w.modulus := by rw [mask_eq] at h; have := modulus_pos w; omega
    simp only [binNat, Nat.mod_eq_of_lt this, Rng.Mem]; omega
  · unfold Rng.full Rng.Mem
    exact ⟨Nat.zero_le _, (lt_modulus_iff w _).mp (Nat.mod_lt _ (modulus_pos w))⟩

theorem cmp_le_one (op : BinOp) (w : W) (x y : Nat) (h : op.isComparison = true) :
    binNat op w x y ≤ 1 := by
  cases op <;> simp [BinOp.isComparison] at h <;> simp only [binNat] <;> exact toNat_le_one _

theorem Rng.mem_exact_iff {n x : Nat} : (Rng.exact n).Mem x ↔ x = n := by
  simp only [Rng.exact, Rng.Mem]; omega

/-- `binNode` makes a term of `a op b`. -/
theorem binNode_spec {E : Env} {cfg : Cfg} {st st' : St} {s : Side} {op : BinOp} {w : W}
    {a b t : Nat} {r : Rng} (hinv : Inv E st.store) (hp : PathOK E st.store s)
    (ha : a < st.store.nodes.size) (hb : b < st.store.nodes.size)
    (hav : val E st.store.nodes a < w.modulus) (hbv : val E st.store.nodes b < w.modulus)
    (h : Ok (binNode s op w a b) cfg st (t, r) st') :
    Made E st st' t (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) ∧
      r.Mem (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) := by
  have hok : RngOk op w (val E st.store.nodes a) (val E st.store.nodes b) := rngOk_of_lt hav hbv
  unfold binNode at h
  ok_step h as ra st1 h1
  obtain ⟨hs1, hra⟩ := rangeOf_spec hinv hp ha h1
  rw [hs1] at h
  ok_step h as rb st2 h2
  obtain ⟨hs2, hrb⟩ := rangeOf_spec hinv hp hb h2
  rw [hs2] at h
  have hv := hok ra rb hra hrb
  split at h
  · next hc =>
    ok_step h as i st3 h3
    rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
    cases heq; subst hst
    obtain ⟨i1, i2, i3, i4, i5, i6, -⟩ := mkImm_spec hinv h3
    have hlo : (binRng op w ra rb).lo = binNat op w (val E st.store.nodes a) (val E st.store.nodes b) := by
      have := hv; unfold Rng.Mem at this; simp at hc; omega
    exact ⟨⟨i1, i2, i3, by rw [i4, hlo], i5, i6⟩, hv⟩
  · ok_step h as sa st3 h3
    obtain ⟨hs3, hsa⟩ := srngOf_spec hinv ha h3
    rw [hs3] at h
    ok_step h as sb st4 h4
    obtain ⟨hs4, hsb⟩ := srngOf_spec hinv hb h4
    rw [hs4] at h
    ok_step h as t' st5 h5
    obtain ⟨m1, m2, m3, m4, m5, m6, -⟩ := mk_spec (n := .bin op w a b) hinv
      (by simp [Node.args, ha, hb]) (by simpa [nodeVal] using hok sa sb hsa hsb) ⟨hav, hbv⟩ h5
    have hval : val E st5.store.nodes t' =
        binNat op w (val E st.store.nodes a) (val E st.store.nodes b) := by rw [m4]; rfl
    have made : Made E st st5 t' (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) :=
      ⟨m1, m2, m1.lt m3, hval, m5, m6⟩
    have hp5 : PathOK E st5.store s := hp.prefix m2
    -- a constant of the comparison: the path decided it
    have const : ∀ (v : Bool) (i : Nat) st6,
        binNat op w (val E st.store.nodes a) (val E st.store.nodes b) = (if v then 1 else 0) →
        Ok (mkImm (if v then 1 else 0)) cfg st5 i st6 →
        Made E st st6 i (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) ∧
          (Rng.exact (if v then 1 else 0)).Mem
            (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) := by
      intro v i st6 hvv h6
      obtain ⟨i1, i2, i3, i4, i5, i6, -⟩ := mkImm_spec m1 h6
      refine ⟨⟨i1, m2.trans i2, i3, by rw [i4, hvv], by rw [i5, m5], by rw [i6, m6]⟩, ?_⟩
      rw [Rng.mem_exact_iff]; exact hvv
    split at h
    · next hcmp =>
      split at h
      · next v hv' =>
        ok_step h as i st6 h6
        rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
        cases heq; subst hst
        apply const v _ _ _ h6
        obtain ⟨-, htv⟩ := hp5.truth t' v hv'
        have hle := cmp_le_one op w (val E st.store.nodes a) (val E st.store.nodes b) hcmp
        rw [hval] at htv
        cases v <;> simp at htv ⊢ <;> omega
      · split at h
        · next v hv' =>
          ok_step h as i st6 h6
          rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
          cases heq; subst hst
          apply const v _ _ _ h6
          have := decideCmpL_sound (facts s) (val E st.store.nodes) (fun a p hm => (hp.rel a p hm).2.2)
            op w a b v hv'
          rw [this]; cases v <;> rfl
        · rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
          cases heq; subst hst; exact ⟨made, hv⟩
    · rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
      cases heq; subst hst; exact ⟨made, hv⟩

theorem Made.refl {E : Env} {st : St} {t : Nat} (hinv : Inv E st.store) (ht : t < st.store.nodes.size) :
    Made E st st t (Validate.val E st.store.nodes t) := ⟨hinv, Prefix.refl _, ht, rfl, rfl, rfl⟩

theorem Made.trans {E : Env} {st st1 st2 : St} {t1 v1 t v : Nat} (h1 : Made E st st1 t1 v1)
    (h2 : Made E st1 st2 t v) : Made E st st2 t v :=
  ⟨h2.inv, h1.pre.trans h2.pre, h2.lt, h2.eqv, by rw [h2.exits, h1.exits], by rw [h2.next, h1.next]⟩

theorem binOp_eq_of_beq {o o' : BinOp} (h : (o == o') = true) : o = o' := by
  cases o <;> cases o' <;> first | rfl | exact absurd h (by decide)

theorem w_eq_of_beq {o o' : W} (h : (o == o') = true) : o = o' := by
  cases o <;> cases o' <;> first | rfl | exact absurd h (by decide)

theorem binMul_spec {E : Env} {cfg : Cfg} {st st' : St} {s : Side} {op : BinOp} {w : W}
    {a b t : Nat} {r : Rng} (hinv : Inv E st.store) (hp : PathOK E st.store s)
    (ha : a < st.store.nodes.size) (hb : b < st.store.nodes.size)
    (hav : val E st.store.nodes a < w.modulus) (hbv : val E st.store.nodes b < w.modulus)
    (h : Ok (binMul s op w a b) cfg st (t, r) st') :
    Made E st st' t (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) ∧
      r.Mem (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) := by
  unfold binMul at h
  split at h
  · next hop =>
    have hop := binOp_eq_of_beq hop
    subst hop
    ok_step h as nd st1 h1
    obtain ⟨hs1, hnd⟩ := node_spec h1
    rw [hs1] at h
    split at h
    · next _ tw c =>
      have hna : st.store.nodes[a]? = some (Node.un 1 .w1 tw c) := by
        rw [getElem!_some ha, ← hnd]
      have hca : c < a := hinv.wf a _ hna c (by simp [Node.args])
      have hcv : val E st.store.nodes c < W.w1.modulus := hinv.un a 1 .w1 tw c hna
      have hav : val E st.store.nodes a = val E st.store.nodes c := by
        rw [hinv.val_eq hna]; rfl
      ok_step h as z st2 h2
      obtain ⟨z1, z2, z3, z4, z5, z6, -⟩ := mkImm_spec hinv h2
      have hb2 : b < st2.store.nodes.size := Nat.lt_of_lt_of_le hb z2.1
      ok_step h as sb st3 h3
      obtain ⟨hs3, hsb⟩ := srngOf_spec z1 hb2 h3
      rw [hs3] at h
      ok_step h as t' st4 h4
      have hc2 : c < st2.store.nodes.size := Nat.lt_of_lt_of_le (Nat.lt_trans hca ha) z2.1
      have hval : (if val E st2.store.nodes c ≠ 0 then val E st2.store.nodes b else val E st2.store.nodes z) =
          binNat .mul w (val E st.store.nodes a) (val E st.store.nodes b) := by
        rw [z4, val_prefix E z2 c (Nat.lt_trans hca ha), val_prefix E z2 b hb, hav]
        rw [mul_bool w _ _ (by simp [W.modulus, W.bits] at hcv; omega) hbv]
      obtain ⟨m1, m2, m3, m4, m5, m6, -⟩ := mk_spec (n := .sel c b z) z1
        (by simp [Node.args]; exact ⟨hc2, hb2, z3⟩)
        (by
          simp only [nodeVal]
          apply hull_sound
          by_cases hc0 : val E st2.store.nodes c ≠ 0
          · left; simp only [hc0, ne_eq, not_false_eq_true, ↓reduceIte]; exact hsb
          · right; simp only [hc0, ↓reduceIte, Rng.mem_exact_iff]; exact z4)
        (by simp [UnOk]) h4
      ok_step h as rb st5 h5
      obtain ⟨hs5, hrb⟩ := rangeOf_spec m1 ((hp.prefix z2).prefix m2)
        (Nat.lt_of_lt_of_le hb2 m2.1) h5
      rw [hs5] at h
      have hv4 : val E st4.store.nodes t' = binNat .mul w (val E st.store.nodes a) (val E st.store.nodes b) := by
        rw [m4]; simp only [nodeVal]; exact hval
      rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      rw [hst]
      refine ⟨⟨m1, z2.trans m2, m1.lt m3, hv4, by rw [m5, z5], by rw [m6, z6]⟩, ?_⟩
      apply hull_sound
      rw [val_prefix E m2 b hb2, val_prefix E z2 b hb] at hrb
      rw [← hval, z4, val_prefix E z2 c (Nat.lt_trans hca ha), val_prefix E z2 b hb]
      by_cases hc0 : val E st.store.nodes c ≠ 0
      · left; simp only [hc0, ne_eq, not_false_eq_true, ↓reduceIte]; exact hrb
      · right; simp only [hc0, ↓reduceIte, Rng.mem_exact_iff]
    · exact binNode_spec hinv hp ha hb hav hbv h
  · exact binNode_spec hinv hp ha hb hav hbv h

/-- What the recursion of `binAdd` must do: make a term of `a + b`. -/
def AddSpec (E : Env) (cfg : Cfg) (rec : Side → BinOp → W → Nat → Nat → M (Nat × Rng)) : Prop :=
  ∀ {st st' : St} {s : Side} {w : W} {a b t : Nat} {r : Rng}, Inv E st.store →
    PathOK E st.store s → a < st.store.nodes.size → b < st.store.nodes.size →
    val E st.store.nodes a < w.modulus → val E st.store.nodes b < w.modulus →
    Ok (rec s .add w a b) cfg st (t, r) st' →
    Made E st st' t (binNat .add w (val E st.store.nodes a) (val E st.store.nodes b)) ∧
      r.Mem (binNat .add w (val E st.store.nodes a) (val E st.store.nodes b))

theorem binAdd_spec {E : Env} {cfg : Cfg} {rec : Side → BinOp → W → Nat → Nat → M (Nat × Rng)}
    (hrec : AddSpec E cfg rec) {st st' : St} {s : Side} {w : W} {a b t : Nat} {ib : Option Nat}
    {r : Rng} (hinv : Inv E st.store) (hp : PathOK E st.store s)
    (ha : a < st.store.nodes.size) (hb : b < st.store.nodes.size)
    (hav : val E st.store.nodes a < w.modulus) (hbv' : val E st.store.nodes b < w.modulus)
    (hib : ∀ n, ib = some n → st.store.nodes[b]? = some (Node.imm n) ∧ val E st.store.nodes b = n)
    (h : Ok (binAdd rec s w a b ib) cfg st (t, r) st') :
    Made E st st' t (binNat .add w (val E st.store.nodes a) (val E st.store.nodes b)) ∧
      r.Mem (binNat .add w (val E st.store.nodes a) (val E st.store.nodes b)) := by
  have fallback : Ok (binMul s .add w a b) cfg st (t, r) st' →
      Made E st st' t (binNat .add w (val E st.store.nodes a) (val E st.store.nodes b)) ∧
        r.Mem (binNat .add w (val E st.store.nodes a) (val E st.store.nodes b)) :=
    binMul_spec hinv hp ha hb hav hbv'
  unfold binAdd at h
  ok_step h as ra st1 h1
  obtain ⟨hs1, hra⟩ := rangeOf_spec hinv hp ha h1
  rw [hs1] at h
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨hib0, hhi⟩ := hc
    obtain ⟨-, hb0⟩ := hib 0 hib0
    ok_step h as ra' st2 h2
    obtain ⟨hs2, hra'⟩ := rangeOf_spec hinv hp ha h2
    rw [hs2] at h
    rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    rw [hst]
    have hlt : val E st.store.nodes t < w.modulus := by
      rw [lt_modulus_iff]; exact Nat.le_trans hra.2 hhi
    rw [hb0, add_zero w _ hlt]
    exact ⟨Made.refl hinv ha, hra'⟩
  · split at h
    · next c₂ _ =>
      obtain ⟨-, hbv⟩ := hib c₂ rfl
      ok_step h as nd st2 h2
      obtain ⟨hs2, hnd⟩ := node_spec h2
      rw [hs2] at h
      split at h
      · next _ w' x c₁ =>
        have hna : st.store.nodes[a]? = some (Node.bin .add w' x c₁) := by
          rw [getElem!_some ha, ← hnd]
        have hxa : x < a := hinv.wf a _ hna x (by simp [Node.args])
        have hca : c₁ < a := hinv.wf a _ hna c₁ (by simp [Node.args])
        split at h
        · next hw =>
          have hw := w_eq_of_beq hw; subst hw
          ok_step h as oc st3 h3
          obtain ⟨hs3, hoc⟩ := immOf_spec hinv (Nat.lt_trans hca ha) h3
          rw [hs3] at h
          split at h
          · next c₁v =>
            obtain ⟨-, hc₁⟩ := hoc c₁v rfl
            ok_step h as k st4 h4
            obtain ⟨k1, k2, k3, k4, k5, k6, -⟩ := mkImm_spec hinv h4
            have hxv := (hinv.binOk a _ _ x c₁ hna).1
            obtain ⟨r1, r2⟩ := hrec k1 (hp.prefix k2)
              (Nat.lt_of_lt_of_le (Nat.lt_trans hxa ha) k2.1) k3
              (by rw [val_prefix E k2 x (Nat.lt_trans hxa ha)]; exact hxv)
              (by rw [k4]; exact Nat.mod_lt _ (modulus_pos _)) h
            have hv : binNat .add w' (val E st4.store.nodes x) (val E st4.store.nodes k) =
                binNat .add w' (val E st.store.nodes a) (val E st.store.nodes b) := by
              rw [val_prefix E k2 x (Nat.lt_trans hxa ha), k4, hinv.val_eq hna]
              simp only [nodeVal]
              rw [hc₁, hbv, addConst_sound]
            rw [hv] at r1 r2
            exact ⟨⟨r1.inv, k2.trans r1.pre, r1.lt, r1.eqv, by rw [r1.exits, k5],
              by rw [r1.next, k6]⟩, r2⟩
          · exact fallback h
        · exact fallback h
      · exact fallback h
    · next hnone =>
      ok_step h as nd st2 h2
      obtain ⟨hs2, hnd⟩ := node_spec h2
      rw [hs2] at h
      split at h
      · next _ w' x c =>
        have hna : st.store.nodes[a]? = some (Node.bin .add w' x c) := by
          rw [getElem!_some ha, ← hnd]
        have hxa : x < a := hinv.wf a _ hna x (by simp [Node.args])
        have hca : c < a := hinv.wf a _ hna c (by simp [Node.args])
        ok_step h as oc st3 h3
        obtain ⟨hs3, -⟩ := immOf_spec hinv (Nat.lt_trans hca ha) h3
        rw [hs3] at h
        split at h
        · next hc =>
          simp only [Bool.and_eq_true] at hc
          have hw := w_eq_of_beq hc.1; subst hw
          ok_step h as p st4 h4
          obtain ⟨xb, rb⟩ := p
          have hbo := hinv.binOk a _ _ x c hna
          obtain ⟨p1, p2⟩ := hrec hinv hp (Nat.lt_trans hxa ha) hb hbo.1 hbv' h4
          simp only at h
          obtain ⟨q1, q2⟩ := hrec p1.inv (hp.prefix p1.pre) p1.lt
            (Nat.lt_of_lt_of_le (Nat.lt_trans hca ha) p1.pre.1)
            (by rw [p1.eqv]; exact Nat.mod_lt _ (modulus_pos _))
            (by rw [val_prefix E p1.pre c (Nat.lt_trans hca ha)]; exact hbo.2) h
          have hv : binNat .add w' (val E st4.store.nodes xb) (val E st4.store.nodes c) =
              binNat .add w' (val E st.store.nodes a) (val E st.store.nodes b) := by
            rw [p1.eqv, val_prefix E p1.pre c (Nat.lt_trans hca ha), hinv.val_eq hna]
            simp only [nodeVal]
            rw [add_reassoc]
          rw [hv] at q1 q2
          exact ⟨p1.trans q1, q2⟩
        · exact fallback h
      · exact fallback h

theorem binNat_comm (op : BinOp) (w : W) (x y : Nat)
    (h : (op == .add || op == .mul || op == .and || op == .or || op == .xor || op == .eq ||
      op == .ne) = true) : binNat op w y x = binNat op w x y := by
  cases op
  all_goals first
    | exact absurd h (by decide)
    | exact add_comm w y x
    | exact mul_comm w y x
    | exact and_comm w y x
    | exact or_comm w y x
    | exact xor_comm w y x
    | exact eq_comm' w y x
    | exact ne_comm' w y x

/-- `binTF` makes a term of `a op b`: its value is the interpreter's `op` on the operands'
values. Operands of an operation other than `add` are values of its width (the input of
`binT` is well typed); the rewrites of `add` need nothing. -/
theorem binTF_spec {E : Env} {cfg : Cfg} : ∀ (fuel : Nat) {st st' : St} {s : Side} {op : BinOp}
    {w : W} {a b t : Nat} {r : Rng}, Inv E st.store → PathOK E st.store s →
    a < st.store.nodes.size → b < st.store.nodes.size →
    val E st.store.nodes a < w.modulus → val E st.store.nodes b < w.modulus →
    Ok (binTF fuel s op w a b) cfg st (t, r) st' →
    Made E st st' t (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) ∧
      r.Mem (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st st' s op w a b t r hinv hp ha hb hav hbv h
    rw [binTF.eq_1] at h
    exact binNode_spec hinv hp ha hb hav hbv h
  | succ fuel ih =>
    intro st st' s op w a b t r hinv hp ha hb hav hbv h
    rw [binTF.eq_2] at h
    ok_step h as ia st1 h1
    obtain ⟨hs1, hia⟩ := immOf_spec hinv ha h1
    rw [hs1] at h
    ok_step h as ib st2 h2
    obtain ⟨hs2, hib⟩ := immOf_spec hinv hb h2
    rw [hs2] at h
    have rest : Ok (if ((op == .add || op == .mul || op == .and || op == .or || op == .xor ||
          op == .eq || op == .ne) && ia.isSome) = true then binTF fuel s op w b a
        else if (op == .add) = true then binAdd (binTF fuel) s w a b ib else binMul s op w a b)
        cfg st (t, r) st' →
        Made E st st' t (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) ∧
          r.Mem (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) := by
      intro hr
      split at hr
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        rw [← binNat_comm op w _ _ hc.1]
        exact ih hinv hp hb ha hbv hav hr
      · split at hr
        · next hop =>
          have hop := binOp_eq_of_beq hop; subst hop
          exact binAdd_spec (fun hinv hp ha hb hav hbv h => ih hinv hp ha hb hav hbv h)
            hinv hp ha hb hav hbv hib hr
        · next hop =>
          exact binMul_spec hinv hp ha hb hav hbv hr
    split at h
    · next x y heq =>
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨-, hx⟩ := hia x rfl
      obtain ⟨-, hy⟩ := hib y rfl
      ok_step h as i st3 h3
      rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      rw [hst]
      obtain ⟨i1, i2, i3, i4, i5, i6, -⟩ := mkImm_spec hinv h3
      rw [hx, hy]
      exact ⟨⟨i1, i2, i3, i4, i5, i6⟩, Rng.mem_exact_iff.mpr rfl⟩
    · split at h
      · next hab =>
        have hab : a = b := by simpa using hab
        subst hab
        split at h
        · next v hv =>
          ok_step h as i st3 h3
          rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
          simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
          rw [hst]
          obtain ⟨i1, i2, i3, i4, i5, i6, -⟩ := mkImm_spec hinv h3
          rw [selfOp_sound op w _ v hv]
          exact ⟨⟨i1, i2, i3, i4, i5, i6⟩, Rng.mem_exact_iff.mpr rfl⟩
        · exact rest h
      · exact rest h

/-- `binT` makes a term of `a op b` (`binTF_spec`). -/
theorem binT_spec {E : Env} {cfg : Cfg} {st st' : St} {s : Side} {op : BinOp} {w : W}
    {a b t : Nat} {r : Rng} (hinv : Inv E st.store) (hp : PathOK E st.store s)
    (ha : a < st.store.nodes.size) (hb : b < st.store.nodes.size)
    (hav : val E st.store.nodes a < w.modulus) (hbv : val E st.store.nodes b < w.modulus)
    (h : Ok (binT s op w a b) cfg st (t, r) st') :
    Made E st st' t (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) ∧
      r.Mem (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) :=
  binTF_spec termFuel hinv hp ha hb hav hbv h

/-! ## A side of the walker and the state of its run -/

/-- Side `s` of the walker describes the state `σ` of its run: each local it binds holds
the value of its term; with `strict` (the input side), each local it does not bind was
never written. -/
structure SideRel (E : Env) (S : Store) (s : Side) (σ : FlowSem.State) (strict : Bool) : Prop where
  vals : ∀ (x t : Nat), s.vals[x]? = some t → t < S.nodes.size ∧ σ.env[x]? = some (val E S.nodes t)
  unb  : strict = true → ∀ (x : Nat), s.vals[x]? = none → σ.env[x]? = none

theorem SideRel.prefix {E : Env} {S S' : Store} {s : Side} {σ : FlowSem.State} {strict : Bool}
    (h : SideRel E S s σ strict) (hp : Prefix S.nodes S'.nodes) : SideRel E S' s σ strict where
  vals x t hx := by
    obtain ⟨h1, h2⟩ := h.vals x t hx
    exact ⟨Nat.lt_of_lt_of_le h1 hp.1, by rw [val_prefix E hp t h1]; exact h2⟩
  unb := h.unb

theorem treeMap_getElem?_insert {β : Type} (m : Std.TreeMap Nat β) (k a : Nat) (v : β) :
    (m.insert k v)[a]? = if k = a then some v else m[a]? := by
  rw [Std.TreeMap.getElem?_insert]
  by_cases h : k = a
  · subst h; simp
  · simp [h]

theorem SideRel.bind {E : Env} {S : Store} {s : Side} {σ : FlowSem.State} {strict : Bool}
    (h : SideRel E S s σ strict) (d t : Nat) (ht : t < S.nodes.size) :
    SideRel E S (Validate.bind s d t) (σ.set d (val E S.nodes t)) strict where
  vals x t' hx := by
    simp only [Validate.bind, treeMap_getElem?_insert, FlowSem.State.set] at hx ⊢
    by_cases hdx : d = x
    · subst hdx; simp at hx; subst hx; exact ⟨ht, by simp⟩
    · simp only [hdx, ↓reduceIte] at hx ⊢; exact h.vals x t' hx
  unb hs x hx := by
    simp only [Validate.bind, treeMap_getElem?_insert, FlowSem.State.set] at hx ⊢
    by_cases hdx : d = x
    · simp [hdx] at hx
    · simp only [hdx, ↓reduceIte] at hx ⊢; exact h.unb hs x hx

theorem PathOK.bind {E : Env} {S : Store} {s : Side} (h : PathOK E S s) (d t : Nat) :
    PathOK E S (Validate.bind s d t) := ⟨h.rng, h.truth, h.rel⟩

theorem not_ok_throw_bind {α β} {e : String} {f : α → M β} {cfg st b st'} :
    ¬ Ok (throw e >>= f) cfg st b st' := by
  rw [ok_bind]; rintro ⟨a, st1, h1, -⟩; exact not_ok_throw h1

/-- An operand an instruction reads is a term of the value the run reads: `use` rejects a
local the walker has not bound, and a bound one holds its term's value. -/
theorem use_spec {E : Env} {cfg : Cfg} {st st' : St} {side : Nat} {s : Side} {σ : FlowSem.State}
    {strict : Bool} {o : Operand} {t : Nat} (hinv : Inv E st.store)
    (hrel : SideRel E st.store s σ strict) (h : Ok (use side s o) cfg st t st') :
    ∃ v, FlowSem.opnd σ o = some v ∧ Made E st st' t v := by
  unfold use at h
  simp only at h
  cases o with
  | imm w n =>
    simp only [opnd] at h
    obtain ⟨i1, i2, i3, i4, i5, i6, -⟩ := mkImm_spec hinv h
    exact ⟨n, rfl, ⟨i1, i2, i3, i4, i5, i6⟩⟩
  | «local» x =>
    simp only at h
    split at h
    · next hc =>
      simp only [opnd] at h
      rw [Std.TreeMap.contains_eq_isSome_getElem?] at hc
      cases ht' : s.vals.get? x with
      | some t' =>
        rw [ht'] at h; simp only at h
        rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
        rw [Std.TreeMap.get?_eq_getElem?] at ht'
        obtain ⟨h1, h2⟩ := hrel.vals x _ ht'
        exact ⟨_, h2, Made.refl hinv h1⟩
      | none =>
        rw [Std.TreeMap.get?_eq_getElem?] at ht'
        rw [ht'] at hc; cases hc
    · exact absurd h not_ok_throw_bind

/-- `noteRng` records a true interval for a term of the graph. -/
theorem noteRng_spec {E : Env} {cfg : Cfg} {st st' : St} {s s' : Side} {t : Nat} {r : Rng}
    (hinv : Inv E st.store) (hp : PathOK E st.store s) (ht : t < st.store.nodes.size)
    (hr : r.Mem (val E st.store.nodes t)) (h : Ok (noteRng s t r) cfg st s' st') :
    st' = st ∧ s'.vals = s.vals ∧ s'.regs = s.regs ∧ s'.world = s.world ∧ PathOK E st.store s' := by
  unfold noteRng at h
  ok_step h as old st1 h1
  obtain ⟨hs1, hold⟩ := rangeOf_spec hinv hp ht h1
  rw [hs1] at h
  split at h
  · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl, hp⟩
  · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, rfl, rfl, rfl, ⟨?_, hp.truth, hp.rel⟩⟩
    intro t' r' ht'
    simp only [treeMap_getElem?_insert] at ht'
    split at ht'
    · next he => subst he; cases ht'; exact ⟨ht, meet_sound _ _ _ hold hr⟩
    · exact hp.rng t' r' ht'

theorem bindR_spec {E : Env} {cfg : Cfg} {st st' : St} {s s' : Side} {σ : FlowSem.State}
    {strict : Bool} {d t : Nat} {r : Rng} (hinv : Inv E st.store) (hp : PathOK E st.store s)
    (hrel : SideRel E st.store s σ strict) (ht : t < st.store.nodes.size)
    (hr : r.Mem (val E st.store.nodes t)) (h : Ok (bindR s d t r) cfg st s' st') :
    st' = st ∧ PathOK E st.store s' ∧
      SideRel E st.store s' (σ.set d (val E st.store.nodes t)) strict ∧ s'.regs = s.regs := by
  unfold bindR at h
  obtain ⟨h1, h2, h3, -, h5⟩ := noteRng_spec hinv (hp.bind d t) ht hr h
  refine ⟨h1, h5, ?_, h3⟩
  have := hrel.bind d t ht
  exact ⟨fun x t' hx => this.vals x t' (by rw [← h2]; exact hx),
    fun hs x hx => this.unb hs x (by rw [← h2]; exact hx)⟩

/-- `decideCond` settles a condition only as it is: `true` iff its value is not 0. -/
theorem decideCond_spec {E : Env} {cfg : Cfg} {st st' : St} {s : Side} {c : Nat}
    {o : Option Bool} (hinv : Inv E st.store) (hp : PathOK E st.store s)
    (hc : c < st.store.nodes.size) (h : Ok (decideCond s c) cfg st o st') :
    st' = st ∧ ∀ v, o = some v → (val E st.store.nodes c != 0) = v := by
  unfold decideCond at h
  ok_step h as nd st1 h1
  obtain ⟨hs1, hnd⟩ := node_spec h1
  rw [hs1] at h
  have hnc : st.store.nodes[c]? = some nd := by rw [getElem!_some hc, hnd]
  split at h
  · next _ n =>
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, fun v hv => ?_⟩
    cases hv; rw [hinv.val_eq (by rw [getElem!_some hc, ← hnd])]; rfl
  · split at h
    · next t ht =>
      rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, fun v hv => ?_⟩
      cases hv; rw [Std.TreeMap.get?_eq_getElem?] at ht; exact (hp.truth c t ht).2
    · ok_step h as r st2 h2
      obtain ⟨hs2, hr⟩ := rangeOf_spec hinv hp hc h2
      rw [hs2] at h
      unfold Rng.Mem at hr
      split at h
      · next hlo =>
        rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
        refine ⟨rfl, fun v hv => ?_⟩
        cases hv; simp; omega
      · split at h
        · next hhi =>
          rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
          refine ⟨rfl, fun v hv => ?_⟩
          cases hv; simp at hhi ⊢; omega
        · split at h
          · next op w a b _ =>
            rw [ok_pure] at h; obtain ⟨ho, hst⟩ := h; subst ho
            refine ⟨hst, fun v hv => ?_⟩
            have hv' := decideCmpL_sound (facts s) (val E st.store.nodes)
              (fun a p hm => (hp.rel a p hm).2.2) op w a b v hv
            rw [hinv.val_eq hnc]; simp only [nodeVal]; rw [hv']
            cases v <;> rfl
          · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
            exact ⟨rfl, fun v hv => by cases hv⟩

theorem unNat_lt (k : Nat) (fw tw : W) (x : Nat) (hk : k ≠ 1) :
    FlowSem.unNat k fw tw x < tw.modulus := by
  have hm := modulus_pos tw
  rcases k with _ | _ | _ | k
  · simp only [FlowSem.unNat, Interp.notNat]; rw [mask_eq]; omega
  · exact absurd rfl hk
  · simp only [FlowSem.unNat, FlowSem.truncNat]; exact Nat.mod_lt _ hm
  · simp only [FlowSem.unNat, Interp.sextNat]; exact ofInt_lt _ _

theorem trunc_mem {R : Rng} {x : Nat} (tw : W) (h : R.Mem x) :
    (if R.hi ≤ tw.mask then R else Rng.full tw).Mem (x % tw.modulus) := by
  split
  · next hle =>
    have : x < tw.modulus := by rw [lt_modulus_iff]; exact Nat.le_trans h.2 hle
    rw [Nat.mod_eq_of_lt this]; exact h
  · unfold Rng.full Rng.Mem
    exact ⟨Nat.zero_le _, (lt_modulus_iff tw _).mp (Nat.mod_lt _ (modulus_pos tw))⟩

theorem full_mem {tw : W} {x : Nat} (h : x < tw.modulus) : (Rng.full tw).Mem x := by
  unfold Rng.full Rng.Mem; exact ⟨Nat.zero_le _, (lt_modulus_iff tw _).mp h⟩

theorem unFold_eq (k : Nat) (fw tw : W) (n : Nat) :
    (match k with
      | 0 => Interp.notNat tw n
      | 1 => n
      | 2 => truncNat tw n
      | _ => Interp.sextNat fw tw n) = FlowSem.unNat k fw tw n := by
  rcases k with _ | _ | _ | k <;> rfl

/-- `unT` makes a term of a width conversion or a `not`. -/
theorem unT_spec {E : Env} {cfg : Cfg} {st st' : St} {s : Side} {k : Nat} {fw tw : W}
    {a t : Nat} {r : Rng} (hinv : Inv E st.store) (hp : PathOK E st.store s)
    (ha : a < st.store.nodes.size) (hav : val E st.store.nodes a < fw.modulus)
    (h : Ok (unT s k fw tw a) cfg st (t, r) st') :
    Made E st st' t (FlowSem.unNat k fw tw (val E st.store.nodes a)) ∧
      r.Mem (FlowSem.unNat k fw tw (val E st.store.nodes a)) := by
  unfold unT at h
  ok_step h as oa st1 h1
  obtain ⟨hs1, hoa⟩ := immOf_spec hinv ha h1
  rw [hs1] at h
  split at h
  · next n =>
    obtain ⟨-, hn⟩ := hoa n rfl
    ok_step h as i st2 h2
    rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    rw [hst]
    obtain ⟨i1, i2, i3, i4, i5, i6, -⟩ := mkImm_spec hinv h2
    rw [hn]
    rcases k with _ | _ | _ | k <;> simp only at i4 ⊢ <;>
      exact ⟨⟨i1, i2, i3, i4, i5, i6⟩, Rng.mem_exact_iff.mpr rfl⟩
  · ok_step h as ra st2 h2
    obtain ⟨hs2, hra⟩ := rangeOf_spec hinv hp ha h2
    rw [hs2] at h
    have hun : UnOk E st.store.nodes (Node.un k fw tw a) := hav
    split at h
    · ok_step h as sr st3 h3
      obtain ⟨hs3, hsr⟩ := srngOf_spec hinv ha h3
      rw [hs3] at h
      ok_step h as t' st4 h4
      obtain ⟨m1, m2, m3, m4, m5, m6, -⟩ := mk_spec (n := .un 1 fw tw a) hinv
        (by simp [Node.args, ha]) (by simpa [nodeVal, FlowSem.unNat] using hsr) hav h4
      rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      rw [hst]
      exact ⟨⟨m1, m2, m1.lt m3, m4, m5, m6⟩, by simpa [FlowSem.unNat] using hra⟩
    · ok_step h as sr st3 h3
      obtain ⟨hs3, hsr⟩ := srngOf_spec hinv ha h3
      rw [hs3] at h
      ok_step h as t' st4 h4
      have htm := trunc_mem tw hsr
      have htr := trunc_mem tw hra
      obtain ⟨m1, m2, m3, m4, m5, m6, -⟩ := mk_spec (n := .un 2 fw tw a) hinv
        (by simp [Node.args, ha]) (by simpa [nodeVal, FlowSem.unNat, FlowSem.truncNat] using htm)
        hav h4
      rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      rw [hst]
      exact ⟨⟨m1, m2, m1.lt m3, m4, m5, m6⟩, by simpa [FlowSem.unNat, FlowSem.truncNat] using htr⟩
    · next hk1 hk2 =>
      ok_step h as t' st3 h3
      have hlt := unNat_lt k fw tw (val E st.store.nodes a) hk1
      obtain ⟨m1, m2, m3, m4, m5, m6, -⟩ := mk_spec (n := .un k fw tw a) hinv
        (by simp [Node.args, ha]) (by simp only [nodeVal]; exact full_mem hlt) hun h3
      rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      rw [hst]
      exact ⟨⟨m1, m2, m1.lt m3, m4, m5, m6⟩, full_mem hlt⟩

/-! ## Types of the run's values -/

/-- Every local the run wrote holds a value of its declared type. -/
def TyEnv (tm : Std.HashMap LocalId VTy) (σ : FlowSem.State) : Prop :=
  ∀ (x v : Nat), σ.env[x]? = some v → FlowSem.TyVal (tm.get? x) v

theorem opTy_tyVal {tm : Std.HashMap LocalId VTy} {σ : FlowSem.State} {o : Operand} {t : VTy}
    {v : Nat} (hty : TyEnv tm σ) (ho : FlowSem.OpTy tm o t) (hv : FlowSem.opnd σ o = some v) :
    FlowSem.TyVal (some t) v := by
  cases o with
  | imm w n =>
    obtain ⟨rfl, hn⟩ := ho; simp [FlowSem.opnd] at hv; subst hv; exact hn
  | «local» x =>
    simp only [FlowSem.OpTy] at ho; simp only [FlowSem.opnd] at hv
    have := hty x v hv; rw [ho] at this; exact this

theorem opTy_lt {tm : Std.HashMap LocalId VTy} {σ : FlowSem.State} {o : Operand} {w : W}
    {v : Nat} (hty : TyEnv tm σ) (ho : FlowSem.OpTy tm o (.bv w)) (hv : FlowSem.opnd σ o = some v) :
    v < w.modulus := opTy_tyVal hty ho hv

theorem TyEnv.set {tm : Std.HashMap LocalId VTy} {σ : FlowSem.State} {d v : Nat} (hty : TyEnv tm σ)
    (hd : FlowSem.TyVal (tm.get? d) v) : TyEnv tm (σ.set d v) := by
  intro x u hx
  simp only [FlowSem.State.set, treeMap_getElem?_insert] at hx
  by_cases hdx : d = x
  · subst hdx; simp at hx; subst hx; exact hd
  · simp only [hdx, ↓reduceIte] at hx; exact hty x u hx

theorem modulus_le {f t : W} (h : f.bits ≤ t.bits) : f.modulus ≤ t.modulus :=
  Nat.pow_le_pow_right (by decide) h

/-! ## Read-only steps -/

/-- `x` leaves the walker's state as it is. -/
def RO {α : Type} (x : M α) : Prop := ∀ cfg st a st', Ok x cfg st a st' → st' = st

theorem RO.node (i : Nat) : RO (node i) := fun _ _ _ _ h => (node_spec h).1

theorem RO.bind {α β} {x : M α} {f : α → M β} (hx : RO x) (hf : ∀ a, RO (f a)) : RO (x >>= f) := by
  intro cfg st b st' h
  rw [ok_bind] at h; obtain ⟨a, st1, h1, h2⟩ := h
  rw [hf a cfg st1 b st' h2, hx cfg st a st1 h1]

theorem RO.pure {α} (a : α) : RO (pure a : M α) := fun _ _ _ _ h => (ok_pure.mp h).2

theorem RO.throw {α} (e : String) : RO (throw e : M α) := fun _ _ _ _ h => absurd h not_ok_throw

theorem RO.regionOf (s : Side) (r : Nat) : RO (regionOf s r) := by
  unfold Validate.regionOf
  refine RO.bind (RO.node r) (fun nd => ?_)
  split <;> exact RO.pure _

theorem RO.regionPtr (s : Side) (t : Nat) : RO (regionPtr? s t) := by
  unfold regionPtr?
  refine RO.bind (RO.node t) (fun nd => ?_)
  split
  · exact RO.pure _
  · exact RO.regionOf s _
  · exact RO.pure _

theorem RO.forIn {α : Type} {ts : List α} {b : PUnit} {f : α → PUnit → M (ForInStep PUnit)}
    (hf : ∀ t b, RO (f t b)) : RO (forIn ts b f) := by
  induction ts generalizing b with
  | nil => exact RO.pure _
  | cons t ts ih =>
    rw [List.forIn_cons]
    refine RO.bind (hf t b) (fun r => ?_)
    split
    · exact RO.pure _
    · exact ih

theorem RO.noEscape (s : Side) (ts : List Nat) (what : String) : RO (noEscape s ts what) := by
  unfold Validate.noEscape
  refine RO.bind (RO.forIn (fun t b => RO.bind (RO.regionPtr s t) (fun o => ?_))) (fun _ => RO.pure _)
  split
  · exact RO.bind (RO.throw _) (fun _ => RO.pure _)
  · exact RO.pure _

/-! ## One instruction -/

/-- The instructions `exec1` runs that the proof covers: the scalar operations. -/
def ScalarInst : Inst → Prop
  | .bin .. | .not .. | .zext .. | .trunc .. | .sext .. | .mov .. | .select .. => True
  | _ => False

/-- The operands instruction `i` reads are written in `σ`. -/
def OpsDef (σ : FlowSem.State) : Inst → Prop
  | .bin _ _ _ a b => (FlowSem.opnd σ a).isSome ∧ (FlowSem.opnd σ b).isSome
  | .not _ _ a => (FlowSem.opnd σ a).isSome
  | .zext _ _ _ a => (FlowSem.opnd σ a).isSome
  | .trunc _ _ _ a => (FlowSem.opnd σ a).isSome
  | .sext _ _ _ a => (FlowSem.opnd σ a).isSome
  | .mov _ a => (FlowSem.opnd σ a).isSome
  | .select _ _ c a b =>
    (FlowSem.opnd σ c).isSome ∧ (FlowSem.opnd σ a).isSome ∧ (FlowSem.opnd σ b).isSome
  | _ => True

/-- What a step of one side keeps: the graph grew with its invariant, the path's facts hold,
the side describes the run's new state, and that state is well typed. -/
structure Stepped (E : Env) (tm : Std.HashMap LocalId VTy) (st st' : St) (s' : Side)
    (σ' : FlowSem.State) (strict : Bool) : Prop where
  inv   : Inv E st'.store
  pre   : Prefix st.store.nodes st'.store.nodes
  path  : PathOK E st'.store s'
  rel   : SideRel E st'.store s' σ' strict
  ty    : TyEnv tm σ'
  exits : st'.exits = st.exits
  next  : st'.next = st.next

/-- Bind the destination to a term made by the instruction: what `bindR` keeps. -/
theorem stepped_bindR {E : Env} {tm : Std.HashMap LocalId VTy} {cfg : Cfg} {st st1 st2 : St}
    {s s' : Side} {σ : FlowSem.State} {strict : Bool} {d t v : Nat} {r : Rng}
    (hp : PathOK E st.store s) (hrel : SideRel E st.store s σ strict) (hm : Made E st st1 t v)
    (hr : r.Mem v) (hty : TyEnv tm σ) (hd : FlowSem.TyVal (tm.get? d) v)
    (h : Ok (bindR s d t r) cfg st1 s' st2) : Stepped E tm st st2 s' (σ.set d v) strict := by
  obtain ⟨hs, hp', hrel', -⟩ := bindR_spec hm.inv (hp.prefix hm.pre) (hrel.prefix hm.pre) hm.lt
    (by rw [hm.eqv]; exact hr) h
  subst hs
  rw [hm.eqv] at hrel'
  exact ⟨hm.inv, hm.pre, hp', hrel', hty.set hd, hm.exits, hm.next⟩

theorem stepped_bind {E : Env} {tm : Std.HashMap LocalId VTy} {st st1 : St}
    {s : Side} {σ : FlowSem.State} {strict : Bool} {d t v : Nat}
    (hp : PathOK E st.store s) (hrel : SideRel E st.store s σ strict) (hm : Made E st st1 t v)
    (hty : TyEnv tm σ) (hd : FlowSem.TyVal (tm.get? d) v) :
    Stepped E tm st st1 (Validate.bind s d t) (σ.set d v) strict := by
  have := (hrel.prefix hm.pre).bind d t hm.lt
  rw [hm.eqv] at this
  exact ⟨hm.inv, hm.pre, (hp.prefix hm.pre).bind d t, this, hty.set hd, hm.exits, hm.next⟩

theorem Made.prefix_val {E : Env} {st st1 : St} {t v : Nat} (h : Made E st st1 t v)
    {st2 : St} (hp : Prefix st1.store.nodes st2.store.nodes) : val E st2.store.nodes t = v := by
  rw [val_prefix E hp t h.lt, h.eqv]

/-- Two terms made one after the other: the first keeps its value. -/
theorem Made.then {E : Env} {st st1 st2 : St} {t1 v1 t2 v2 : Nat} (h1 : Made E st st1 t1 v1)
    (h2 : Made E st1 st2 t2 v2) : Made E st st2 t1 v1 :=
  ⟨h2.inv, h1.pre.trans h2.pre, Nat.lt_of_lt_of_le h1.lt h2.pre.1, h1.prefix_val h2.pre,
    by rw [h2.exits, h1.exits], by rw [h2.next, h1.next]⟩

/-- Read an operand on top of a made term. -/
theorem use_then {E : Env} {cfg : Cfg} {st st1 st2 : St} {side : Nat} {s : Side}
    {σ : FlowSem.State} {strict : Bool} {o : Operand} {t1 v1 t : Nat}
    (hrel : SideRel E st.store s σ strict) (hm : Made E st st1 t1 v1)
    (h : Ok (use side s o) cfg st1 t st2) :
    ∃ v, FlowSem.opnd σ o = some v ∧ Made E st st2 t v ∧ Made E st st2 t1 v1 := by
  obtain ⟨v, hv, m⟩ := use_spec hm.inv (hrel.prefix hm.pre) h
  exact ⟨v, hv, hm.trans m, hm.then m⟩

theorem exec1_spec {E : Env} {cfg : Cfg} {st st' : St} {side : Nat} {s s' : Side}
    {σ : FlowSem.State} {tm : Std.HashMap LocalId VTy} {results : List VTy} {i : Inst}
    {strict : Bool} (hsc : ScalarInst i) (hinv : Inv E st.store)
    (hp : PathOK E st.store s) (hrel : SideRel E st.store s σ strict) (hty : TyEnv tm σ)
    (hit : FlowSem.InstTy tm results i) (h : Ok (exec1 side i s) cfg st s' st') :
    ∃ σ', (∀ n rest, FlowSem.exec (n + 1) (i :: rest) σ = FlowSem.exec n rest σ') ∧
      Stepped E tm st st' s' σ' strict := by
  have m0 : Made E st st 0 (val E st.store.nodes 0) ∨ True := Or.inr trivial
  clear m0
  unfold exec1 at h
  cases i with
  | bin d op w a b =>
    obtain ⟨hta, htb, htd⟩ := hit
    simp only at h
    ok_step h as ta st1 h1
    obtain ⟨va, hva, ma⟩ := use_spec hinv hrel h1
    ok_step h as tb st2 h2
    obtain ⟨vb, hvb, mb, ma'⟩ := use_then hrel ma h2
    ok_step h as p st3 h3
    obtain ⟨t, r⟩ := p
    have hla := opTy_lt hty hta hva
    have hlb := opTy_lt hty htb hvb
    obtain ⟨mt, hr⟩ := binT_spec mb.inv (hp.prefix mb.pre) ma'.lt mb.lt
      (by rw [ma'.eqv]; exact hla) (by rw [mb.eqv]; exact hlb) h3
    rw [ma'.eqv, mb.eqv] at mt hr
    simp only at h
    ok_step h as s1 st4 h4
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨σ.set d (binNat op w va vb), fun n rest => by simp [FlowSem.exec, hva, hvb], ?_⟩
    refine stepped_bindR hp hrel (mb.trans mt) hr hty ?_ h4
    split at htd
    · next hc =>
      obtain ⟨v', hv'⟩ := htd
      rw [hv']
      exact Nat.lt_of_le_of_lt (cmp_le_one op w va vb hc)
        (Nat.lt_of_lt_of_le (by decide) (two_le_modulus v'))
    · rw [htd]; exact binNat_lt op w va vb hla hlb
  | not d w a =>
    obtain ⟨hta, htd⟩ := hit
    simp only at h
    ok_step h as ta st1 h1
    obtain ⟨va, hva, ma⟩ := use_spec hinv hrel h1
    ok_step h as p st2 h2
    obtain ⟨t, r⟩ := p
    have hla := opTy_lt hty hta hva
    obtain ⟨mt, hr⟩ := unT_spec ma.inv (hp.prefix ma.pre) ma.lt (by rw [ma.eqv]; exact hla) h2
    rw [ma.eqv] at mt hr
    simp only at h
    ok_step h as s1 st3 h3
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨σ.set d (Interp.notNat w va), fun n rest => by simp [FlowSem.exec, hva], ?_⟩
    refine stepped_bindR hp hrel (ma.trans mt) hr hty ?_ h3
    rw [htd]; exact unNat_lt 0 w w va (by decide)
  | zext d f t a =>
    obtain ⟨hta, htd, hle⟩ := hit
    simp only at h
    ok_step h as ta st1 h1
    obtain ⟨va, hva, ma⟩ := use_spec hinv hrel h1
    ok_step h as p st2 h2
    obtain ⟨t', r⟩ := p
    have hla := opTy_lt hty hta hva
    obtain ⟨mt, hr⟩ := unT_spec ma.inv (hp.prefix ma.pre) ma.lt (by rw [ma.eqv]; exact hla) h2
    rw [ma.eqv] at mt hr
    simp only at h
    ok_step h as s1 st3 h3
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨σ.set d va, fun n rest => by simp [FlowSem.exec, hva], ?_⟩
    refine stepped_bindR hp hrel (ma.trans mt) hr hty ?_ h3
    rw [htd]; exact Nat.lt_of_lt_of_le hla (modulus_le hle)
  | trunc d f t a =>
    obtain ⟨hta, htd⟩ := hit
    simp only at h
    ok_step h as ta st1 h1
    obtain ⟨va, hva, ma⟩ := use_spec hinv hrel h1
    ok_step h as p st2 h2
    obtain ⟨t', r⟩ := p
    have hla := opTy_lt hty hta hva
    obtain ⟨mt, hr⟩ := unT_spec ma.inv (hp.prefix ma.pre) ma.lt (by rw [ma.eqv]; exact hla) h2
    rw [ma.eqv] at mt hr
    simp only at h
    ok_step h as s1 st3 h3
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨σ.set d (FlowSem.truncNat t va), fun n rest => by simp [FlowSem.exec, hva], ?_⟩
    refine stepped_bindR hp hrel (ma.trans mt) hr hty ?_ h3
    rw [htd]; exact unNat_lt 2 f t va (by decide)
  | sext d f t a =>
    obtain ⟨hta, htd⟩ := hit
    simp only at h
    ok_step h as ta st1 h1
    obtain ⟨va, hva, ma⟩ := use_spec hinv hrel h1
    ok_step h as p st2 h2
    obtain ⟨t', r⟩ := p
    have hla := opTy_lt hty hta hva
    obtain ⟨mt, hr⟩ := unT_spec ma.inv (hp.prefix ma.pre) ma.lt (by rw [ma.eqv]; exact hla) h2
    rw [ma.eqv] at mt hr
    simp only at h
    ok_step h as s1 st3 h3
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨σ.set d (Interp.sextNat f t va), fun n rest => by simp [FlowSem.exec, hva], ?_⟩
    refine stepped_bindR hp hrel (ma.trans mt) hr hty ?_ h3
    rw [htd]; exact unNat_lt 3 f t va (by decide)
  | mov d a =>
    obtain ⟨ty, hta, htd⟩ := hit
    simp only at h
    ok_step h as ta st1 h1
    obtain ⟨va, hva, ma⟩ := use_spec hinv hrel h1
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨σ.set d va, fun n rest => by simp [FlowSem.exec, hva], ?_⟩
    refine stepped_bind hp hrel ma hty ?_
    rw [htd]; exact opTy_tyVal hty hta hva
  | select d ty c a b =>
    obtain ⟨⟨vw, htc⟩, hta, htb, htd⟩ := hit
    simp only at h
    ok_step h as tc st1 h1
    obtain ⟨vc, hvc, mc1⟩ := use_spec hinv hrel h1
    ok_step h as ta st2 h2
    obtain ⟨va, hva, ma2⟩ := use_spec mc1.inv (hrel.prefix mc1.pre) h2
    ok_step h as tb st3 h3
    obtain ⟨vb, hvb, mb3⟩ := use_spec ma2.inv ((hrel.prefix mc1.pre).prefix ma2.pre) h3
    have mc : Made E st st3 tc vc := (mc1.then ma2).then mb3
    have ma : Made E st st3 ta va := (mc1.trans ma2).then mb3
    have mb : Made E st st3 tb vb := (mc1.trans ma2).trans mb3
    have hres : FlowSem.TyVal (tm.get? d) (if vc ≠ 0 then va else vb) := by
      rw [htd]; split
      · exact opTy_tyVal hty hta hva
      · exact opTy_tyVal hty htb hvb
    have hexec : ∀ n rest, FlowSem.exec (n + 1) (Inst.select d ty c a b :: rest) σ =
        FlowSem.exec n rest (σ.set d (if vc ≠ 0 then va else vb)) := by
      intro n rest; simp [FlowSem.exec, hvc, hva, hvb]
    ok_step h as dc st4 h4
    obtain ⟨hs4, hdc⟩ := decideCond_spec mb.inv (hp.prefix mb.pre) mc.lt h4
    rw [hs4] at h
    rw [mc.eqv] at hdc
    refine ⟨_, hexec, ?_⟩
    split at h
    · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
      have hc : vc ≠ 0 := by have := hdc true rfl; simpa using this
      simp only [hc, ne_eq, not_false_eq_true, ↓reduceIte] at hres ⊢
      exact stepped_bind hp hrel ma hty hres
    · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
      have hc : vc = 0 := by have := hdc false rfl; simpa using this
      simp only [hc, ne_eq, not_true_eq_false, ↓reduceIte] at hres ⊢
      exact stepped_bind hp hrel mb hty hres
    · ok_step h as u st5 h5
      have hs5 := RO.noEscape s [ta, tb] "a select" cfg st3 u st5 h5
      rw [hs5] at h
      split at h
      · next hab =>
        have hab : ta = tb := by simpa using hab
        rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
        have hvab : va = vb := by rw [← ma.eqv, ← mb.eqv, hab]
        have : (if vc ≠ 0 then va else vb) = va := by rw [hvab]; split <;> rfl
        rw [this] at hres ⊢
        exact stepped_bind hp hrel ma hty hres
      · ok_step h as ra st6 h6
        obtain ⟨hs6, hra⟩ := rangeOf_spec mb.inv (hp.prefix mb.pre) ma.lt h6
        rw [hs6] at h
        ok_step h as rb st7 h7
        obtain ⟨hs7, hrb⟩ := rangeOf_spec mb.inv (hp.prefix mb.pre) mb.lt h7
        rw [hs7] at h
        ok_step h as sa st8 h8
        obtain ⟨hs8, hsa⟩ := srngOf_spec mb.inv ma.lt h8
        rw [hs8] at h
        ok_step h as sb st9 h9
        obtain ⟨hs9, hsb⟩ := srngOf_spec mb.inv mb.lt h9
        rw [hs9] at h
        rw [ma.eqv] at hra hsa
        rw [mb.eqv] at hrb hsb
        ok_step h as t' st10 h10
        have hsel : nodeVal E st3.store.nodes (Node.sel tc ta tb) = if vc ≠ 0 then va else vb := by
          simp only [nodeVal, mc.eqv, ma.eqv, mb.eqv]
        obtain ⟨m1, m2, m3, m4, m5, m6, -⟩ := mk_spec (n := .sel tc ta tb) mb.inv
          (by simp [Node.args]; exact ⟨mc.lt, ma.lt, mb.lt⟩)
          (by rw [hsel]; apply hull_sound; split
              · left; exact hsa
              · right; exact hsb)
          (by simp [UnOk]) h10
        have mt : Made E st st10 t' (if vc ≠ 0 then va else vb) :=
          mb.trans ⟨m1, m2, m1.lt m3, by rw [m4, hsel], m5, m6⟩
        ok_step h as s1 st11 h11
        rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
        refine stepped_bindR hp hrel mt ?_ hty hres h11
        apply hull_sound; split
        · left; exact hra
        · right; exact hrb
  | _ => exact absurd hsc (by simp [ScalarInst])

theorem step_spec {cfg : Cfg} {st st' : St} {u : Unit} (h : Ok step cfg st u st') :
    st'.store = st.store ∧ st'.exits = st.exits ∧ st'.next = st.next := by
  unfold step at h
  ok_step h as a st1 h1
  rw [ok_get] at h1; obtain ⟨rfl, rfl⟩ := h1
  ok_step h as c st2 h2
  rw [ok_read] at h2; obtain ⟨rfl, rfl⟩ := h2
  split at h
  · exact absurd h not_ok_throw
  · rw [ok_set] at h; subst h; exact ⟨rfl, rfl, rfl⟩

theorem Stepped.refl {E : Env} {tm : Std.HashMap LocalId VTy} {st : St} {s : Side}
    {σ : FlowSem.State} {strict : Bool} (hinv : Inv E st.store) (hp : PathOK E st.store s)
    (hrel : SideRel E st.store s σ strict) (hty : TyEnv tm σ) : Stepped E tm st st s σ strict :=
  ⟨hinv, Prefix.refl _, hp, hrel, hty, rfl, rfl⟩

theorem Stepped.trans {E : Env} {tm : Std.HashMap LocalId VTy} {st st1 st2 : St} {s1 s2 : Side}
    {σ1 σ2 : FlowSem.State} {strict : Bool} (h1 : Stepped E tm st st1 s1 σ1 strict)
    (h2 : Stepped E tm st1 st2 s2 σ2 strict) : Stepped E tm st st2 s2 σ2 strict :=
  ⟨h2.inv, h1.pre.trans h2.pre, h2.path, h2.rel, h2.ty, by rw [h2.exits, h1.exits],
    by rw [h2.next, h1.next]⟩

/-- A step that leaves the graph alone. -/
theorem Stepped.same {E : Env} {tm : Std.HashMap LocalId VTy} {st st' : St} {s : Side}
    {σ : FlowSem.State} {strict : Bool} (h : Stepped E tm st st s σ strict)
    (hs : st'.store = st.store) (he : st'.exits = st.exits) (hn : st'.next = st.next) :
    Stepped E tm st st' s σ strict := by
  refine ⟨?_, ?_, ?_, ?_, h.ty, he, hn⟩
  · rw [hs]; exact h.inv
  · rw [hs]; exact Prefix.refl _
  · rw [hs]; exact h.path
  · rw [hs]; exact h.rel

/-- A scalar instruction the run gets past reads only written locals. -/
theorem opsDef_of_ne_err {i : Inst} {n : Nat} {rest : List Inst} {σ : FlowSem.State}
    (hsc : ScalarInst i) (h : FlowSem.exec (n + 1) (i :: rest) σ ≠ .err) : OpsDef σ i := by
  cases i <;> simp only [ScalarInst] at hsc <;> simp only [FlowSem.exec] at h <;>
    simp only [OpsDef]
  all_goals (repeat' split at h) <;> simp_all

theorem isLocal_of_scalar {i : Inst} (h : ScalarInst i) : isLocal i = true := by
  cases i <;> first | rfl | exact absurd h (by simp [ScalarInst])

theorem scalar_not_ite {i : Inst} (h : ScalarInst i) {c : Operand} {t e : List Inst} :
    i ≠ .ite c t e := by
  rintro rfl; exact absurd h (by simp [ScalarInst])

theorem scalar_not_brIf {i : Inst} (h : ScalarInst i) {c : Operand} {l : String} :
    i ≠ .brIf c l := by
  rintro rfl; exact absurd h (by simp [ScalarInst])

/-- The straight-line fragment: scalar operations, `ret` and `trap`. -/
def StraightInst (i : Inst) : Prop := ScalarInst i ∨ (∃ vs, i = .ret vs) ∨ (∃ r k, i = .trap r k)

/-- Where `advance` stops on a straight-line list: a return, a trap, or the end. -/
def Stop : Option Inst → List Inst → Prop
  | none, rest => rest = []
  | some i, _ => (∃ vs, i = .ret vs) ∨ (∃ r k, i = .trap r k)

theorem advanceF_spec {E : Env} {cfg : Cfg} {tm : Std.HashMap LocalId VTy} {results : List VTy}
    {strict : Bool} :
    ∀ (fuel : Nat) {st st' : St} {side : Nat} {xs : List Inst} {s s' : Side}
      {oi : Option Inst} {rest : List Inst} {σ : FlowSem.State},
    (∀ i ∈ xs, StraightInst i) → (∀ i ∈ xs, FlowSem.InstTy tm results i) →
    Inv E st.store → PathOK E st.store s → SideRel E st.store s σ strict → TyEnv tm σ →
    Ok (advanceF fuel side xs s) cfg st (oi, rest, s') st' →
    ∃ σ' k, (∀ n, FlowSem.exec (n + k) xs σ = FlowSem.exec n (pushBack oi rest) σ') ∧
      Stepped E tm st st' s' σ' strict ∧ Stop oi rest := by
  intro fuel
  induction fuel with
  | zero =>
    intro st st' side xs s s' oi rest σ _ _ _ _ _ _ h
    rw [advanceF.eq_def] at h; exact absurd h not_ok_throw
  | succ fuel ih =>
    intro st st' side xs s s' oi rest σ hfr hty' hinv hp hrel hty h
    cases xs with
    | nil =>
      rw [advanceF.eq_def] at h
      simp only at h
      rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
      exact ⟨σ, 0, fun n => rfl, Stepped.refl hinv hp hrel hty, rfl⟩
    | cons i xs =>
      rw [advanceF.eq_def] at h
      simp only at h
      ok_step h as u st1 h1
      obtain ⟨hs1, he1, hn1⟩ := step_spec h1
      have hfi := hfr i (List.mem_cons_self ..)
      rcases hfi with hsc | ⟨vs, rfl⟩ | ⟨r, k, rfl⟩
      · -- a scalar instruction: `exec1`, then on
        have hloc : isLocal i = true := isLocal_of_scalar hsc
        split at h
        · next c t e => exact absurd rfl (scalar_not_ite hsc (c := c) (t := t) (e := e))
        · next c l => exact absurd rfl (scalar_not_brIf hsc (c := c) (l := l))
        · simp only [hloc, ↓reduceIte] at h
          ok_step h as s1 st2 h2
          have hinv1 : Inv E st1.store := by rw [hs1]; exact hinv
          have hp1 : PathOK E st1.store s := by rw [hs1]; exact hp
          have hrel1 : SideRel E st1.store s σ strict := by rw [hs1]; exact hrel
          obtain ⟨σ1, hex, hst⟩ := exec1_spec hsc hinv1 hp1 hrel1 hty
            (hty' i (List.mem_cons_self ..)) h2
          obtain ⟨σ', k, hex', hst', hstop⟩ := ih (fun j hj => hfr j (List.mem_cons_of_mem _ hj))
            (fun j hj => hty' j (List.mem_cons_of_mem _ hj)) hst.inv hst.path hst.rel hst.ty h
          refine ⟨σ', k + 1, fun n => ?_, ?_, hstop⟩
          · rw [show n + (k + 1) = (n + k) + 1 by omega, hex, hex']
          · have h0 : Stepped E tm st st1 s σ strict :=
              (Stepped.refl hinv hp hrel hty).same hs1 he1 hn1
            exact (h0.trans hst).trans hst'
      all_goals
        simp only at h
        simp only [isLocal, Bool.false_eq_true, ↓reduceIte] at h
        rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
        simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
        refine ⟨σ, 0, fun n => rfl, (Stepped.refl hinv hp hrel hty).same hs1 he1 hn1, ?_⟩
        simp [Stop]

theorem advance_spec {E : Env} {cfg : Cfg} {tm : Std.HashMap LocalId VTy} {results : List VTy}
    {strict : Bool} {st st' : St} {side : Nat} {xs : List Inst} {s s' : Side}
    {oi : Option Inst} {rest : List Inst} {σ : FlowSem.State}
    (hfr : ∀ i ∈ xs, StraightInst i) (hty' : ∀ i ∈ xs, FlowSem.InstTy tm results i)
    (hinv : Inv E st.store) (hp : PathOK E st.store s)
    (hrel : SideRel E st.store s σ strict) (hty : TyEnv tm σ)
    (h : Ok (advance side xs s) cfg st (oi, rest, s') st') :
    ∃ σ' k, (∀ n, FlowSem.exec (n + k) xs σ = FlowSem.exec n (pushBack oi rest) σ') ∧
      Stepped E tm st st' s' σ' strict ∧ Stop oi rest := by
  unfold advance at h
  ok_step h as c st1 h1
  rw [ok_read] at h1; obtain ⟨rfl, rfl⟩ := h1
  exact advanceF_spec _ hfr hty' hinv hp hrel hty h

/-- An operand list read by an instruction: terms of the values the run reads. -/
theorem mapM_use_spec {E : Env} {cfg : Cfg} {side : Nat} {s : Side} {σ : FlowSem.State}
    {strict : Bool} :
    ∀ (vs : List Operand) {st st' : St} {ts : List Nat}, Inv E st.store →
    SideRel E st.store s σ strict → Ok (vs.mapM (use side s)) cfg st ts st' →
    ∃ vals, vs.mapM (FlowSem.opnd σ) = some vals ∧ Inv E st'.store ∧
      Prefix st.store.nodes st'.store.nodes ∧ ts.map (val E st'.store.nodes) = vals ∧
      (∀ t ∈ ts, t < st'.store.nodes.size) := by
  intro vs
  induction vs with
  | nil =>
    intro st st' ts hinv _ h
    rw [List.mapM_nil, ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, hinv, Prefix.refl _, rfl, by simp⟩
  | cons o vs ih =>
    intro st st' ts hinv hrel h
    rw [List.mapM_cons] at h
    ok_step h as t st1 h1
    obtain ⟨v, hv, m⟩ := use_spec hinv hrel h1
    ok_step h as ts' st2 h2
    obtain ⟨vals, hvals, i2, p2, e2, l2⟩ := ih m.inv (hrel.prefix m.pre) h2
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨v :: vals, by simp [List.mapM_cons, hv, hvals], i2, m.pre.trans p2, ?_, ?_⟩
    · simp [e2, m.prefix_val p2]
    · intro t' ht'
      simp only [List.mem_cons] at ht'
      rcases ht' with rfl | ht'
      · exact Nat.lt_of_lt_of_le m.lt p2.1
      · exact l2 t' ht'

theorem trapReason_eq_of_beq {r r' : TrapReason} (h : (r == r') = true) : r = r' := by
  cases r <;> cases r' <;> first | rfl | exact absurd h (by decide)

/-- How the runs of the two sides of a function end, matched: the same values returned,
the same trap, or both falling off the end. -/
def OutMatch : FlowSem.Out → FlowSem.Out → Prop
  | .ret vs _, .ret vs' _ => vs = vs'
  | .trap r _, .trap r' _ => r = r'
  | .next _, .next _ => True
  | _, _ => False

/-- `walk` on two straight-line lists: whenever the input's run ends (not in an error), the
output's run ends the same way. -/
theorem walk_spec {E : Env} {cfg : Cfg} {tm0 tm1 : Std.HashMap LocalId VTy} {results : List VTy}
    {fuel : Nat} {st st' : St} {xs ys : List Inst} {a b : Side} {res : Option (Side × Side)}
    {σ1 σ2 : FlowSem.State}
    (hfx : ∀ i ∈ xs, StraightInst i) (hfy : ∀ i ∈ ys, StraightInst i)
    (htx : ∀ i ∈ xs, FlowSem.InstTy tm0 results i) (hty : ∀ i ∈ ys, FlowSem.InstTy tm1 results i)
    (hinv : Inv E st.store) (hpa : PathOK E st.store a) (hpb : PathOK E st.store b)
    (hra : SideRel E st.store a σ1 true) (hrb : SideRel E st.store b σ2 false)
    (hta : TyEnv tm0 σ1) (htb : TyEnv tm1 σ2)
    (h : Ok (walk fuel xs ys a b) cfg st res st') :
    ∀ N o, FlowSem.exec N xs σ1 = o → o ≠ .err → ∃ N', OutMatch o (FlowSem.exec N' ys σ2) := by
  intro N o hN ho
  cases fuel with
  | zero => rw [walk.eq_def] at h; exact absurd h not_ok_throw
  | succ fuel =>
  rw [walk.eq_def] at h
  simp only at h
  ok_step h as pa st1 h1
  obtain ⟨ia, xs', a'⟩ := pa
  obtain ⟨σ1', k1, hex1, hs1, hstop1⟩ := advance_spec (side := 0) hfx htx hinv hpa hra hta h1
  simp only at h
  ok_step h as pb st2 h2
  obtain ⟨ib, ys', b'⟩ := pb
  obtain ⟨σ2', k2, hex2, hs2, hstop2⟩ := advance_spec (side := 1) hfy hty
    hs1.inv (hpb.prefix hs1.pre) (hrb.prefix hs1.pre) htb h2
  simp only at h
  -- the input's run from where its side stopped
  have hM : FlowSem.exec N (pushBack ia xs') σ1' = o := by
    rw [← hex1 N, FlowSem.exec_mono N k1 xs σ1 (by rw [hN]; exact ho), hN]
  rcases ia with _ | i <;> rcases ib with _ | j
  · simp only [Stop] at hstop1 hstop2; subst hstop1; subst hstop2
    cases N with
    | zero => simp [FlowSem.exec] at hM; exact absurd hM.symm ho
    | succ N =>
      simp only [pushBack, FlowSem.exec] at hM; subst hM
      exact ⟨1 + k2, by rw [hex2 1]; simp [pushBack, FlowSem.exec, OutMatch]⟩
  · simp only [Stop] at hstop1 hstop2; subst hstop1
    rcases hstop2 with ⟨vs, rfl⟩ | ⟨r, k, rfl⟩ <;> simp only at h <;>
      (ok_step h as d st3 h3; exact absurd h not_ok_throw_bind)
  · simp only [Stop] at hstop1 hstop2; subst hstop2
    rcases hstop1 with ⟨vs, rfl⟩ | ⟨r, k, rfl⟩ <;> simp only [guardSite?] at h <;>
      (ok_step h as d st3 h3; exact absurd h not_ok_throw_bind)
  · simp only [Stop] at hstop1 hstop2
    -- the output's run from where its side stopped
    have hpost : ∀ n, FlowSem.exec (n + 1 + k2) ys σ2 = FlowSem.exec (n + 1) (j :: ys') σ2' :=
      fun n => hex2 (n + 1)
    -- the input's run got past the start of its last instruction
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := by
      cases N with
      | zero => simp [FlowSem.exec] at hM; exact absurd hM.symm ho
      | succ M => exact ⟨M, rfl⟩
    rcases hstop1 with ⟨vs, rfl⟩ | ⟨r, k, rfl⟩ <;> rcases hstop2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ <;>
      simp only [guardSite?] at h
    · -- both return: the same terms, so the same values
      simp only [pushBack, FlowSem.exec] at hM
      cases hv : vs.mapM (FlowSem.opnd σ1') with
      | none => rw [hv] at hM; exact absurd hM.symm ho
      | some vals =>
        rw [hv] at hM; subst hM
        ok_step h as ta st3 h3
        obtain ⟨vals1, hv1, i3, p3, e3, l3⟩ := mapM_use_spec (side := 0) vs hs2.inv
          (hs1.rel.prefix hs2.pre) h3
        rw [hv] at hv1; cases hv1
        ok_step h as u st4 h4
        rw [RO.noEscape a' ta "a return" cfg st3 u st4 h4] at h
        ok_step h as u st5 h5
        rw [RO.noEscape b' ta "a return" cfg st3 u st5 h5] at h
        ok_step h as tb st6 h6
        obtain ⟨vals2, hv2, i6, p6, e6, l6⟩ := mapM_use_spec (side := 1) vs' i3
          ((hs2.rel.prefix p3)) h6
        ok_step h as u st7 h7
        unfold eqTerms at h7
        split at h7
        · next heq =>
          have heq : ta = tb := by simpa using heq
          subst heq
          refine ⟨M + 1 + k2, ?_⟩
          rw [hpost M]
          simp only [FlowSem.exec, hv2, OutMatch]
          rw [← e6, ← e3]
          exact List.map_congr_left (fun t ht => (val_prefix E p6 t (l3 t ht)).symm)
        · exact absurd h7 not_ok_throw
    · ok_step h as d1 st3 h3; ok_step h as d2 st4 h4; exact absurd h not_ok_throw_bind
    · ok_step h as d1 st3 h3; ok_step h as d2 st4 h4; exact absurd h not_ok_throw_bind
    · -- both trap: the same reason
      simp only [pushBack, FlowSem.exec] at hM; subst hM
      split at h
      · next hr =>
        have hr : r = r' := trapReason_eq_of_beq hr
        subst hr
        exact ⟨M + 1 + k2, by rw [hpost M]; simp [FlowSem.exec, OutMatch]⟩
      · exact absurd h not_ok_throw_bind

/-! ## The whole function -/

theorem w_eq_of_beq' {o o' : W} (h : (o == o') = true) : o = o' := by
  cases o <;> cases o' <;> first | rfl | exact absurd h (by decide)

theorem w_beq_self (o : W) : (o == o) = true := by cases o <;> decide

/-- The derived equality test of value types is equality (the signature check of
`checkFunc` compares result types with it). -/
instance : LawfulBEq VTy where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> simp only [BEq.beq, Clever.Flow.instBEqVTy.beq] at h <;>
      first
      | exact absurd h (by decide)
      | rfl
      | exact congrArg VTy.bv (w_eq_of_beq' h)
      | (simp only [Bool.and_eq_true, decide_eq_true_eq] at h
         obtain ⟨h1, h2⟩ := h
         rw [w_eq_of_beq' h1, h2])
  rfl {a} := by
    cases a <;> simp only [BEq.beq, Clever.Flow.instBEqVTy.beq, Bool.and_eq_true, decide_true,
      and_true]
    all_goals exact w_beq_self _

theorem PathOK.empty {E : Env} {S : Store} (w : Nat) : PathOK E S { world := w } where
  rng t r h := by simp at h
  truth t v h := by simp at h
  rel a p h := by simp [facts] at h

theorem rngOfTy_mem {t : Option VTy} {v : Nat} (h : FlowSem.TyVal t v) : (rngOfTy t).Mem v := by
  unfold FlowSem.TyVal at h
  split at h
  · simp only [rngOfTy]; exact full_mem h
  · simp only [rngOfTy, anyRng, Rng.Mem]; constructor <;> omega
  · exact absurd h id

/-- The loop of `checkFunc` that gives each parameter its symbol: the side it makes describes
the run's state with the arguments in the parameters. -/
theorem params_spec {E : Env} {cfg : Cfg} (tm : Std.HashMap LocalId VTy) :
    ∀ (ps : List LocalId) (vs : List Nat) (k0 : Nat) (a0 : Side) (env0 : FlowSem.Env)
      {st st' : St} {a : Side} {k : Nat},
    vs.length = ps.length → (∀ j, j < ps.length → E.arg (k0 + j) = vs.getD j 0) →
    (∀ p ∈ (ps.zip vs), FlowSem.TyVal (tm.get? p.1) p.2) →
    Inv E st.store → PathOK E st.store a0 → SideRel E st.store a0 ⟨env0⟩ true →
    Ok (forIn ps (a0, k0) fun p (s : Side × Nat) => do
        let t ← mk (Node.sym s.2 (bitsOfTy (tm.get? p))) (rngOfTy (tm.get? p))
        pure (ForInStep.yield (Validate.bind s.1 p t, s.2 + 1))) cfg st (a, k) st' →
    Inv E st'.store ∧ Prefix st.store.nodes st'.store.nodes ∧ PathOK E st'.store a ∧
      SideRel E st'.store a ⟨(ps.zip vs).foldl (fun m (p, v) => m.insert p v) env0⟩ true := by
  intro ps
  induction ps with
  | nil =>
    intro vs k0 a0 env0 st st' a k hlen _ _ hinv hp hrel h
    rw [List.forIn_nil, ok_pure] at h; obtain ⟨heq, rfl⟩ := h
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    simp at hlen; subst hlen
    exact ⟨hinv, Prefix.refl _, hp, by simpa using hrel⟩
  | cons p ps ih =>
    intro vs k0 a0 env0 st st' a k hlen hE hty hinv hp hrel h
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.forIn_cons] at h
      ok_step h as r st1 h1
      ok_step h1 as t st2 h2
      rw [ok_pure] at h1; obtain ⟨rfl, rfl⟩ := h1
      simp only at h
      have hv : E.arg k0 = v := by simpa using hE 0 (by simp)
      have htv : FlowSem.TyVal (tm.get? p) v := hty (p, v) (by simp)
      obtain ⟨m1, m2, m3, m4, -, -, -⟩ := mk_spec (n := .sym k0 (bitsOfTy (tm.get? p))) hinv
        (by simp [Node.args]) (by simp only [nodeVal, hv]; exact rngOfTy_mem htv)
        (by simp [UnOk]) h2
      have hrel' := (hrel.prefix m2).bind p t (m1.lt m3)
      rw [m4] at hrel'; simp only [nodeVal, hv] at hrel'
      obtain ⟨i1, i2, i3, i4⟩ := ih vs (k0 + 1) _ (env0.insert p v) hlen
        (fun j hj => by rw [show k0 + 1 + j = k0 + (j + 1) by omega]; simpa using hE (j + 1) (by simp; omega))
        (fun q hq => hty q (by simp [hq]))
        m1 ((hp.prefix m2).bind p t) hrel' h
      exact ⟨i1, m2.trans i2, i3, by simpa using i4⟩

theorem except_throw_bind {α β : Type} (e : String) (f : α → Except String β) :
    ((throw e : Except String α) >>= f) = throw e := rfl

theorem except_throw_ne_ok {α : Type} {e : String} {a : α} : (throw e : Except String α) ≠ .ok a := by
  intro h; cases h

theorem inv_empty (E : Env) : Inv E {} where
  size := rfl
  ix n i h := by simp at h
  wf i n h := by simp at h
  srng i r h := by simp at h
  un i k fw tw a h := by simp at h
  binOk i op w a b h := by simp at h

theorem SideRel.loose {E : Env} {S : Store} {s : Side} {σ : FlowSem.State} {strict : Bool}
    (h : SideRel E S s σ strict) : SideRel E S s σ false := ⟨h.vals, fun h => by cases h⟩

/-- The run's state at a call: each parameter holds its argument, of its type. -/
theorem tyEnv_foldl (tm : Std.HashMap LocalId VTy) :
    ∀ (ps : List (LocalId × Nat)) (env0 : FlowSem.Env), TyEnv tm ⟨env0⟩ →
    (∀ p ∈ ps, FlowSem.TyVal (tm.get? p.1) p.2) →
    TyEnv tm ⟨ps.foldl (fun m (p, v) => m.insert p v) env0⟩ := by
  intro ps
  induction ps with
  | nil => intro env0 h _; exact h
  | cons q ps ih =>
    intro env0 h hq
    simp only [List.foldl_cons]
    apply ih _ _ (fun p hp => hq p (by simp [hp]))
    exact TyEnv.set (σ := ⟨env0⟩) h (hq q (by simp))

theorem allTy_mem {tm : Std.HashMap LocalId VTy} {res : List VTy} :
    ∀ {xs : List Inst}, FlowSem.AllTy tm res xs → ∀ i ∈ xs, FlowSem.InstTy tm res i := by
  intro xs
  induction xs with
  | nil => intro _ i hi; simp at hi
  | cons j xs ih =>
    intro h i hi
    unfold FlowSem.AllTy at h
    simp only [List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact h.1
    · exact ih h.2.1 i hi

/-- **The validator is sound on straight-line functions.** If `checkFunc` accepts `g` as the
optimized form of `f` (no inlining log), both well typed and made of scalar operations,
`ret` and `trap`, then `g` refines `f` in `FlowSem`: whenever `f` returns or traps on some
arguments, `g` returns the same values or traps for the same reason. -/
theorem checkFunc_sound_straight (f g : Func) (h : Hints) (n : Nat) (hmod : h.module = none)
    (hfx : ∀ i ∈ f.body, StraightInst i) (hfy : ∀ i ∈ g.body, StraightInst i)
    (hwf : FlowSem.WellTyped f) (hwg : FlowSem.WellTyped g)
    (hc : checkFunc f g h = .ok n) : FlowSem.Refines f g := by
  intro args fuel r hrun
  unfold checkFunc at hc
  rw [hmod] at hc
  simp only [pure_bind] at hc
  split at hc
  · next hsig =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hsig
    obtain ⟨hps, hres⟩ := hsig
    split at hc
    · next hpty =>
      split at hc
      · next a st heq =>
        -- the run of `f`
        simp only [FlowSem.run] at hrun
        split at hrun
        · cases hrun
        · next hargs =>
          simp only [Bool.not_eq_true', Bool.not_eq_false] at hargs
          have hargs' := hargs
          simp only [FlowSem.argsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
            decide_eq_true_eq] at hargs'
          obtain ⟨hlen, htys⟩ := hargs'
          -- the walker's run: the world, the parameters, the bodies
          let E : Env := { arg := fun k => args.getD k 0 }
          have hok : Ok _ _ {} a st := heq
          ok_step hok as w st1 h1
          obtain ⟨m1, m2, m3, -, -, -, -⟩ := mk_spec (E := E) (n := .op "world" [] []) (inv_empty E)
            (by simp [Node.args]) (by simp [nodeVal, anyRng, Rng.Mem]) (by simp [UnOk]) h1
          ok_step hok as sk st2 h2
          obtain ⟨a0, k0⟩ := sk
          have htm : (#[FlowSem.tyMap f, FlowSem.tyMap g][0]! : Std.HashMap LocalId VTy) =
              FlowSem.tyMap f := rfl
          obtain ⟨p1, p2, p3, p4⟩ := params_spec (E := E) (FlowSem.tyMap f) f.params args 0
            { world := w } {} hlen (fun j _ => by simp [E])
            (fun q hq => htys q hq) m1 (PathOK.empty w) ⟨fun x t hx => by simp at hx,
              fun _ x _ => by simp⟩ h2
          ok_step hok as res st3 h3
          -- the two runs from the same state
          have hty0 : TyEnv (FlowSem.tyMap f)
              ⟨(f.params.zip args).foldl (fun m (p, v) => m.insert p v) {}⟩ :=
            tyEnv_foldl _ _ _ (fun x v hx => by simp at hx) htys
          have hpty' : ∀ p ∈ f.params, (FlowSem.tyMap f).get? p = (FlowSem.tyMap g).get? p := by
            simpa [FlowSem.tyMap] using hpty
          have hty1 : TyEnv (FlowSem.tyMap g)
              ⟨(f.params.zip args).foldl (fun m (p, v) => m.insert p v) {}⟩ :=
            tyEnv_foldl _ _ _ (fun x v hx => by simp at hx)
              (fun q hq => by rw [← hpty' q.1 (List.of_mem_zip hq).1]; exact htys q hq)
          have hwalk := walk_spec (results := f.results) hfx hfy (allTy_mem hwf)
            (by rw [hres]; exact allTy_mem hwg) p1 p3 p3 p4 p4.loose hty0 hty1 h3
          -- `f`'s run ends; so does `g`'s, the same way
          have hgargs : FlowSem.argsOk g args = true := by
            simp only [FlowSem.argsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
              decide_eq_true_eq, ← hps]
            exact ⟨hlen, fun q hq => by rw [← hpty' q.1 (List.of_mem_zip hq).1]; exact htys q hq⟩
          revert hrun
          cases ho : FlowSem.exec fuel f.body
              { env := (f.params.zip args).foldl (fun m (p, v) => m.insert p v) {} } with
          | err => intro hrun; cases hrun
          | br l σ' => intro hrun; cases hrun
          | ret vs σ' =>
            intro hrun; cases hrun
            obtain ⟨N', hm⟩ := hwalk fuel _ ho (by intro h; cases h)
            refine ⟨N', ?_⟩
            simp only [FlowSem.run, hgargs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hps]
            revert hm
            cases FlowSem.exec N' g.body
              { env := (f.params.zip args).foldl (fun m (p, v) => m.insert p v) {} } <;>
              simp [OutMatch] <;> exact fun h => h.symm
          | trap rr σ' =>
            intro hrun; cases hrun
            obtain ⟨N', hm⟩ := hwalk fuel _ ho (by intro h; cases h)
            refine ⟨N', ?_⟩
            simp only [FlowSem.run, hgargs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hps]
            revert hm
            cases FlowSem.exec N' g.body
              { env := (f.params.zip args).foldl (fun m (p, v) => m.insert p v) {} } <;>
              simp [OutMatch] <;> exact fun h => h.symm
          | next σ' =>
            intro hrun
            obtain ⟨N', hm⟩ := hwalk fuel _ ho (by intro h; cases h)
            refine ⟨N', ?_⟩
            simp only [FlowSem.run, hgargs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hps]
            revert hm
            cases FlowSem.exec N' g.body
              { env := (f.params.zip args).foldl (fun m (p, v) => m.insert p v) {} } <;>
              simp [OutMatch]
            simpa [← hres] using hrun
      · cases hc
    · rw [except_throw_bind] at hc; exact absurd hc except_throw_ne_ok
  · rw [except_throw_bind] at hc; exact absurd hc except_throw_ne_ok

/-! ## Joins: the path a run takes -/

/-- Every phi of the graph belongs to a join numbered below `n` (the walker numbers joins
with `fresh`). -/
def Fresh (S : Store) (n : Nat) : Prop :=
  ∀ (i j : Nat) (ins : List Nat), S.nodes[i]? = some (.phi j ins) → j < n

/-- `E` with the run taking path `k` at join `j`. -/
def Env.setPick (E : Env) (j k : Nat) : Env :=
  { E with pick := fun j' => if j' = j then k else E.pick j' }

/-- Choosing the path of a join no phi of the graph belongs to changes no value. -/
theorem val_setPick (E : Env) (nodes : Array Node) (j k : Nat)
    (hf : ∀ (i : Nat) (ins : List Nat), nodes[i]? = some (.phi j ins) → False) :
    ∀ i, val (E.setPick j k) nodes i = val E nodes i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [val, val]
    cases hn : nodes[i]? with
    | none => rfl
    | some n =>
      cases n <;> simp only
      case sym k' b => rfl
      case bin op w a b =>
        split
        · next h => rw [ih _ h.1, ih _ h.2]
        · rfl
      case un k' fw tw a =>
        split
        · next h => rw [ih _ h]
        · rfl
      case sel c a b =>
        split
        · next h => rw [ih _ h.1, ih _ h.2.1, ih _ h.2.2]
        · rfl
      case phi j' ins =>
        have hj : j' ≠ j := fun he => hf i ins (by rw [hn, he])
        have hp : (E.setPick j k).pick j' = E.pick j' := by simp [Env.setPick, hj]
        rw [hp]
        split
        · split
          · next h => rw [ih _ h]
          · rfl
        · rfl

/-- The invariants hold under any environment giving every node the same value. -/
theorem Inv.congr {E E' : Env} {S : Store} (h : Inv E S)
    (he : ∀ i, val E' S.nodes i = val E S.nodes i) : Inv E' S where
  size := h.size
  ix := h.ix
  wf := h.wf
  srng i r hr := by rw [he]; exact h.srng i r hr
  un i k fw tw a hn := by rw [he]; exact h.un i k fw tw a hn
  binOk i op w a b hn := by rw [he, he]; exact h.binOk i op w a b hn

theorem PathOK.congr {E E' : Env} {S : Store} {s : Side} (h : PathOK E S s)
    (he : ∀ i, val E' S.nodes i = val E S.nodes i) : PathOK E' S s where
  rng t r ht := by rw [he]; exact h.rng t r ht
  truth t v ht := by rw [he]; exact h.truth t v ht
  rel a p hm := by rw [he, he]; exact h.rel a p hm

theorem SideRel.congr {E E' : Env} {S : Store} {s : Side} {σ : FlowSem.State} {strict : Bool}
    (h : SideRel E S s σ strict) (he : ∀ i, val E' S.nodes i = val E S.nodes i) :
    SideRel E' S s σ strict where
  vals x t hx := by rw [he]; exact h.vals x t hx
  unb := h.unb

theorem Fresh.setPick {S : Store} {n : Nat} (hf : Fresh S n) (E : Env) (k : Nat) :
    ∀ i, val (E.setPick n k) S.nodes i = val E S.nodes i :=
  val_setPick E S.nodes n k (fun i ins h => Nat.lt_irrefl _ (hf i n ins h))

theorem Fresh.mono {S : Store} {n m : Nat} (hf : Fresh S n) (h : n ≤ m) : Fresh S m :=
  fun i j ins hi => Nat.lt_of_lt_of_le (hf i j ins hi) h

end Clever.Flow.Validate
