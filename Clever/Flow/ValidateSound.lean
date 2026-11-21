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
local macro "ok_step " h:ident " as " a:ident st:ident h1:ident : tactic =>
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

/-! ## What the walker keeps without a run

On the arm of a branch the run does not take, the path's facts are false, so the walker's
terms say nothing about any run; what it must still keep is the graph's invariant, the
numbering of joins, and the types of the terms its locals hold. -/

/-- A step of the walker that kept the graph's invariant and the numbering of its joins. -/
structure Grown (E : Env) (st st' : St) : Prop where
  inv   : Inv E st'.store
  pre   : Prefix st.store.nodes st'.store.nodes
  fresh : Fresh st.store st.next → Fresh st'.store st'.next
  next  : st.next ≤ st'.next

theorem Grown.refl {E : Env} {st : St} (h : Inv E st.store) : Grown E st st :=
  ⟨h, Prefix.refl _, id, Nat.le_refl _⟩

theorem Grown.trans {E : Env} {st st1 st2 : St} (h1 : Grown E st st1) (h2 : Grown E st1 st2) :
    Grown E st st2 :=
  ⟨h2.inv, h1.pre.trans h2.pre, fun hf => h2.fresh (h1.fresh hf), Nat.le_trans h1.next h2.next⟩

/-- A step that leaves the graph alone. -/
theorem Grown.same {E : Env} {st st' : St} (h : Inv E st.store) (hs : st'.store = st.store)
    (hn : st'.next = st.next) : Grown E st st' :=
  ⟨by rw [hs]; exact h, by rw [hs]; exact Prefix.refl _, fun hf => by rw [hs, hn]; exact hf,
    by rw [hn]; exact Nat.le_refl _⟩

/-- `mk` of a node that is no phi of a join to come. -/
theorem mk_grown {E : Env} {n : Node} {r : Rng} {cfg : Cfg} {st st' : St} {i : Nat}
    (hinv : Inv E st.store) (hargs : ∀ a ∈ n.args, a < st.store.nodes.size)
    (hr : r.Mem (nodeVal E st.store.nodes n)) (hun : UnOk E st.store.nodes n)
    (hph : ∀ j ins, n = .phi j ins → j < st.next)
    (h : Ok (mk n r) cfg st i st') :
    Grown E st st' ∧ st'.store.nodes[i]? = some n ∧ val E st'.store.nodes i = nodeVal E st.store.nodes n ∧
      st'.exits = st.exits := by
  obtain ⟨m1, m2, m3, m4, m5, m6, -⟩ := mk_spec hinv hargs hr hun h
  refine ⟨⟨m1, m2, fun hf i' j ins hi => ?_, by rw [m6]; exact Nat.le_refl _⟩, m3, m4, m5⟩
  rw [m6]
  rcases Nat.lt_or_ge i' st.store.nodes.size with hlt | hge
  · rw [m2.2 i' hlt] at hi; exact hf i' j ins hi
  · -- the only new node is `n`
    unfold mk at h
    rw [ok_modifyGet] at h
    obtain ⟨hi', hst⟩ := h
    revert hi
    rcases st with ⟨⟨nodes, ix, srng⟩, exits, next, steps, trail, loads⟩
    simp only at hi' hst hge ⊢
    cases hj : ix.get? n with
    | some j' =>
      simp only [hj] at hst; subst hst
      intro hi; simp [Array.getElem?_eq_none hge] at hi
    | none =>
      simp only [hj] at hst; subst hst
      simp only
      intro hi
      rcases Nat.lt_or_ge i' (nodes.size + 1) with hlt' | hge'
      · have : i' = nodes.size := by omega
        subst this; rw [getElem?_push_size] at hi; cases hi; exact hph j ins rfl
      · simp [Array.getElem?_push, show i' ≠ nodes.size by omega] at hi
        simp [Array.getElem?_eq_none (show nodes.size ≤ i' by omega)] at hi

theorem mkImm_grown {E : Env} {cfg : Cfg} {st st' : St} {n i : Nat} (hinv : Inv E st.store)
    (h : Ok (mkImm n) cfg st i st') :
    Grown E st st' ∧ i < st'.store.nodes.size ∧ val E st'.store.nodes i = n := by
  obtain ⟨g, h1, h2, -⟩ := mk_grown (n := .imm n) (r := Rng.exact n) hinv (by simp [Node.args])
    (by simp [nodeVal, Rng.exact, Rng.Mem]) (by simp [UnOk]) (by simp) h
  exact ⟨g, g.inv.lt h1, h2⟩

theorem RO.srngOf (i : Nat) : RO (srngOf i) := by
  unfold Validate.srngOf; exact RO.bind (fun _ _ _ _ h => (ok_get.mp h).2) (fun _ => RO.pure _)

theorem RO.rangeOf (s : Side) (t : Nat) : RO (rangeOf s t) := by
  unfold Validate.rangeOf; split
  · exact RO.pure _
  · exact RO.srngOf t

theorem RO.immOf (i : Nat) : RO (immOf? i) := by
  unfold immOf?; refine RO.bind (RO.node i) (fun nd => ?_); split <;> exact RO.pure _

theorem binRng_cmp_hi (op : BinOp) (w : W) (a b : Rng) (h : op.isComparison = true) :
    (binRng op w a b).hi ≤ 1 := by
  cases op <;> simp [BinOp.isComparison] at h <;> simp only [binRng] <;>
    first | exact truthRng_hi _ _ | exact Nat.le_refl _

/-- What a term of a `w`-bit operation is without a run: a value of the width (0 or 1 for a
comparison). -/
def BinRes (op : BinOp) (w : W) (v : Nat) : Prop := v < w.modulus ∧ (op.isComparison → v ≤ 1)

theorem binNode_ip {E : Env} {cfg : Cfg} {st st' : St} {s : Side} {op : BinOp} {w : W}
    {a b t : Nat} {r : Rng} (hinv : Inv E st.store)
    (ha : a < st.store.nodes.size) (hb : b < st.store.nodes.size)
    (hav : val E st.store.nodes a < w.modulus) (hbv : val E st.store.nodes b < w.modulus)
    (h : Ok (binNode s op w a b) cfg st (t, r) st') :
    Grown E st st' ∧ t < st'.store.nodes.size ∧ BinRes op w (val E st'.store.nodes t) := by
  have hm := modulus_pos w
  have small : ∀ v : Nat, v ≤ 1 → BinRes op w v := fun v hv =>
    ⟨Nat.lt_of_le_of_lt hv (Nat.lt_of_lt_of_le (by decide) (two_le_modulus w)), fun _ => hv⟩
  unfold binNode at h
  ok_step h as ra st1 h1
  rw [RO.rangeOf s a cfg st ra st1 h1] at h
  ok_step h as rb st2 h2
  rw [RO.rangeOf s b cfg st rb st2 h2] at h
  split at h
  · next hc =>
    ok_step h as i st3 h3
    rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    rw [hst]
    obtain ⟨g, hl, hv⟩ := mkImm_grown hinv h3
    have hle := binRng_hi_le op w ra rb
    simp only [beq_iff_eq] at hc
    refine ⟨g, hl, ?_⟩
    rw [hv]
    refine ⟨by rw [hc, lt_modulus_iff]; exact hle, fun hcmp => ?_⟩
    rw [hc]; exact binRng_cmp_hi op w ra rb hcmp
  · ok_step h as sa st3 h3
    obtain ⟨hs3, hsa⟩ := srngOf_spec hinv ha h3
    rw [hs3] at h
    ok_step h as sb st4 h4
    obtain ⟨hs4, hsb⟩ := srngOf_spec hinv hb h4
    rw [hs4] at h
    ok_step h as t' st5 h5
    obtain ⟨g, m3, m4, -⟩ := mk_grown (n := .bin op w a b) hinv
      (by simp [Node.args, ha, hb]) (by simpa [nodeVal] using binRng_sound op w sa sb _ _ hsa hsb hav hbv)
      ⟨hav, hbv⟩ (by simp) h5
    have hres : BinRes op w (val E st5.store.nodes t') := by
      rw [m4]; exact ⟨binNat_lt op w _ _ hav hbv, fun hc => cmp_le_one op w _ _ hc⟩
    have made : Grown E st st5 ∧ t' < st5.store.nodes.size := ⟨g, g.inv.lt m3⟩
    have const : ∀ (v : Bool) (i : Nat) st6, Ok (mkImm (if v then 1 else 0)) cfg st5 i st6 →
        Grown E st st6 ∧ i < st6.store.nodes.size ∧ BinRes op w (val E st6.store.nodes i) := by
      intro v i st6 h6
      obtain ⟨g6, l6, v6⟩ := mkImm_grown g.inv h6
      exact ⟨g.trans g6, l6, by rw [v6]; exact small _ (by cases v <;> simp)⟩
    split at h
    · split at h
      · ok_step h as i st6 h6
        rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
        simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
        rw [hst]; exact const _ _ _ h6
      · split at h
        · ok_step h as i st6 h6
          rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
          simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
          rw [hst]; exact const _ _ _ h6
        · rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
          simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
          rw [hst]; exact ⟨made.1, made.2, hres⟩
    · rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      rw [hst]; exact ⟨made.1, made.2, hres⟩

theorem binMul_ip {E : Env} {cfg : Cfg} {st st' : St} {s : Side} {op : BinOp} {w : W}
    {a b t : Nat} {r : Rng} (hinv : Inv E st.store)
    (ha : a < st.store.nodes.size) (hb : b < st.store.nodes.size)
    (hav : val E st.store.nodes a < w.modulus) (hbv : val E st.store.nodes b < w.modulus)
    (h : Ok (binMul s op w a b) cfg st (t, r) st') :
    Grown E st st' ∧ t < st'.store.nodes.size ∧ BinRes op w (val E st'.store.nodes t) := by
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
      ok_step h as z st2 h2
      obtain ⟨g2, z3, z4⟩ := mkImm_grown hinv h2
      have hb2 : b < st2.store.nodes.size := Nat.lt_of_lt_of_le hb g2.pre.1
      have hc2 : c < st2.store.nodes.size := Nat.lt_of_lt_of_le (Nat.lt_trans hca ha) g2.pre.1
      ok_step h as sb st3 h3
      obtain ⟨hs3, hsb⟩ := srngOf_spec g2.inv hb2 h3
      rw [hs3] at h
      ok_step h as t' st4 h4
      obtain ⟨g4, m3, m4, -⟩ := mk_grown (n := .sel c b z) g2.inv
        (by simp [Node.args]; exact ⟨hc2, hb2, z3⟩)
        (by
          simp only [nodeVal]
          apply hull_sound
          by_cases hc0 : val E st2.store.nodes c ≠ 0
          · left; simp only [hc0, ne_eq, not_false_eq_true, ↓reduceIte]; exact hsb
          · right; simp only [hc0, ↓reduceIte, Rng.mem_exact_iff]; exact z4)
        (by simp [UnOk]) (by simp) h4
      ok_step h as rb st5 h5
      rw [RO.rangeOf s b cfg st4 rb st5 h5] at h
      rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      rw [hst]
      refine ⟨g2.trans g4, g4.inv.lt m3, ?_, fun hc => absurd hc (by decide)⟩
      rw [m4]; simp only [nodeVal]
      split
      · rw [val_prefix E g2.pre b hb]; exact hbv
      · rw [z4]; exact modulus_pos w
    · exact binNode_ip hinv ha hb hav hbv h
  · exact binNode_ip hinv ha hb hav hbv h

/-- What the recursion of `binAdd` must do without a run. -/
def AddIP (E : Env) (cfg : Cfg) (rec : Side → BinOp → W → Nat → Nat → M (Nat × Rng)) : Prop :=
  ∀ {st st' : St} {s : Side} {w : W} {a b t : Nat} {r : Rng}, Inv E st.store →
    a < st.store.nodes.size → b < st.store.nodes.size →
    val E st.store.nodes a < w.modulus → val E st.store.nodes b < w.modulus →
    Ok (rec s .add w a b) cfg st (t, r) st' →
    Grown E st st' ∧ t < st'.store.nodes.size ∧ BinRes .add w (val E st'.store.nodes t)

theorem binAdd_ip {E : Env} {cfg : Cfg} {rec : Side → BinOp → W → Nat → Nat → M (Nat × Rng)}
    (hrec : AddIP E cfg rec) {st st' : St} {s : Side} {w : W} {a b t : Nat} {ib : Option Nat}
    {r : Rng} (hinv : Inv E st.store)
    (ha : a < st.store.nodes.size) (hb : b < st.store.nodes.size)
    (hav : val E st.store.nodes a < w.modulus) (hbv' : val E st.store.nodes b < w.modulus)
    (hib : ∀ n, ib = some n → st.store.nodes[b]? = some (Node.imm n) ∧ val E st.store.nodes b = n)
    (h : Ok (binAdd rec s w a b ib) cfg st (t, r) st') :
    Grown E st st' ∧ t < st'.store.nodes.size ∧ BinRes .add w (val E st'.store.nodes t) := by
  have fallback : Ok (binMul s .add w a b) cfg st (t, r) st' →
      Grown E st st' ∧ t < st'.store.nodes.size ∧ BinRes .add w (val E st'.store.nodes t) :=
    binMul_ip hinv ha hb hav hbv'
  unfold binAdd at h
  ok_step h as ra st1 h1
  rw [RO.rangeOf s a cfg st ra st1 h1] at h
  split at h
  · ok_step h as ra' st2 h2
    rw [RO.rangeOf s a cfg st ra' st2 h2] at h
    rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    rw [hst]
    exact ⟨Grown.refl hinv, ha, hav, fun hc => absurd hc (by decide)⟩
  · split at h
    · next c₂ _ =>
      ok_step h as nd st2 h2
      obtain ⟨hs2, hnd⟩ := node_spec h2
      rw [hs2] at h
      split at h
      · next _ w' x c₁ =>
        have hna : st.store.nodes[a]? = some (Node.bin .add w' x c₁) := by
          rw [getElem!_some ha, ← hnd]
        have hxa : x < a := hinv.wf a _ hna x (by simp [Node.args])
        split at h
        · next hw =>
          have hw := w_eq_of_beq hw; subst hw
          ok_step h as oc st3 h3
          rw [RO.immOf _ cfg st oc st3 h3] at h
          split at h
          · ok_step h as k st4 h4
            obtain ⟨g4, k3, k4⟩ := mkImm_grown hinv h4
            have hxv := (hinv.binOk a _ _ x c₁ hna).1
            obtain ⟨r1, r2, r3⟩ := hrec g4.inv (Nat.lt_of_lt_of_le (Nat.lt_trans hxa ha) g4.pre.1) k3
              (by rw [val_prefix E g4.pre x (Nat.lt_trans hxa ha)]; exact hxv)
              (by rw [k4]; exact Nat.mod_lt _ (modulus_pos _)) h
            exact ⟨g4.trans r1, r2, r3⟩
          · exact fallback h
        · exact fallback h
      · exact fallback h
    · ok_step h as nd st2 h2
      obtain ⟨hs2, hnd⟩ := node_spec h2
      rw [hs2] at h
      split at h
      · next _ w' x c =>
        have hna : st.store.nodes[a]? = some (Node.bin .add w' x c) := by
          rw [getElem!_some ha, ← hnd]
        have hxa : x < a := hinv.wf a _ hna x (by simp [Node.args])
        have hca : c < a := hinv.wf a _ hna c (by simp [Node.args])
        ok_step h as oc st3 h3
        rw [RO.immOf _ cfg st oc st3 h3] at h
        split at h
        · next hc =>
          simp only [Bool.and_eq_true] at hc
          have hw := w_eq_of_beq hc.1; subst hw
          ok_step h as p st4 h4
          obtain ⟨xb, rb⟩ := p
          have hbo := hinv.binOk a _ _ x c hna
          obtain ⟨p1, p2, p3⟩ := hrec hinv (Nat.lt_trans hxa ha) hb hbo.1 hbv' h4
          simp only at h
          obtain ⟨q1, q2, q3⟩ := hrec p1.inv p2 (Nat.lt_of_lt_of_le (Nat.lt_trans hca ha) p1.pre.1)
            p3.1 (by rw [val_prefix E p1.pre c (Nat.lt_trans hca ha)]; exact hbo.2) h
          exact ⟨p1.trans q1, q2, q3⟩
        · exact fallback h
      · exact fallback h

theorem binTF_ip {E : Env} {cfg : Cfg} : ∀ (fuel : Nat) {st st' : St} {s : Side} {op : BinOp}
    {w : W} {a b t : Nat} {r : Rng}, Inv E st.store →
    a < st.store.nodes.size → b < st.store.nodes.size →
    val E st.store.nodes a < w.modulus → val E st.store.nodes b < w.modulus →
    Ok (binTF fuel s op w a b) cfg st (t, r) st' →
    Grown E st st' ∧ t < st'.store.nodes.size ∧ BinRes op w (val E st'.store.nodes t) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st st' s op w a b t r hinv ha hb hav hbv h
    rw [binTF.eq_1] at h
    exact binNode_ip hinv ha hb hav hbv h
  | succ fuel ih =>
    intro st st' s op w a b t r hinv ha hb hav hbv h
    rw [binTF.eq_2] at h
    ok_step h as ia st1 h1
    obtain ⟨hs1, hia⟩ := immOf_spec hinv ha h1
    rw [hs1] at h
    ok_step h as ib st2 h2
    obtain ⟨hs2, hib⟩ := immOf_spec hinv hb h2
    rw [hs2] at h
    have konst : ∀ (v : Nat) (i : Nat) st3, v = binNat op w (val E st.store.nodes a) (val E st.store.nodes b) →
        Ok (mkImm v) cfg st i st3 →
        Grown E st st3 ∧ i < st3.store.nodes.size ∧ BinRes op w (val E st3.store.nodes i) := by
      intro v i st3 hv h3
      obtain ⟨g, l, e⟩ := mkImm_grown hinv h3
      exact ⟨g, l, by rw [e, hv]; exact ⟨binNat_lt op w _ _ hav hbv, fun hc => cmp_le_one op w _ _ hc⟩⟩
    have rest : Ok (if ((op == .add || op == .mul || op == .and || op == .or || op == .xor ||
          op == .eq || op == .ne) && ia.isSome) = true then binTF fuel s op w b a
        else if (op == .add) = true then binAdd (binTF fuel) s w a b ib else binMul s op w a b)
        cfg st (t, r) st' →
        Grown E st st' ∧ t < st'.store.nodes.size ∧ BinRes op w (val E st'.store.nodes t) := by
      intro hr
      split at hr
      · exact ih hinv hb ha hbv hav hr
      · split at hr
        · next hop =>
          have hop := binOp_eq_of_beq hop; subst hop
          exact binAdd_ip (fun hinv ha hb hav hbv h => ih hinv ha hb hav hbv h)
            hinv ha hb hav hbv hib hr
        · exact binMul_ip hinv ha hb hav hbv hr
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
      exact konst _ _ _ (by rw [hx, hy]) h3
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
          exact konst _ _ _ (selfOp_sound op w _ v hv).symm h3
        · exact rest h
      · exact rest h

theorem binT_ip {E : Env} {cfg : Cfg} {st st' : St} {s : Side} {op : BinOp} {w : W}
    {a b t : Nat} {r : Rng} (hinv : Inv E st.store)
    (ha : a < st.store.nodes.size) (hb : b < st.store.nodes.size)
    (hav : val E st.store.nodes a < w.modulus) (hbv : val E st.store.nodes b < w.modulus)
    (h : Ok (binT s op w a b) cfg st (t, r) st') :
    Grown E st st' ∧ t < st'.store.nodes.size ∧ BinRes op w (val E st'.store.nodes t) :=
  binTF_ip termFuel hinv ha hb hav hbv h

theorem unT_ip {E : Env} {cfg : Cfg} {st st' : St} {s : Side} {k : Nat} {fw tw : W}
    {a t : Nat} {r : Rng} (hinv : Inv E st.store)
    (ha : a < st.store.nodes.size) (hav : val E st.store.nodes a < fw.modulus)
    (h : Ok (unT s k fw tw a) cfg st (t, r) st') :
    Grown E st st' ∧ t < st'.store.nodes.size ∧
      val E st'.store.nodes t = FlowSem.unNat k fw tw (val E st.store.nodes a) := by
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
    obtain ⟨g, l, e⟩ := mkImm_grown hinv h2
    rw [hn]
    rcases k with _ | _ | _ | k <;> simp only at e ⊢ <;> exact ⟨g, l, e⟩
  · ok_step h as ra st2 h2
    rw [RO.rangeOf s a cfg st ra st2 h2] at h
    have hun : UnOk E st.store.nodes (Node.un k fw tw a) := hav
    split at h
    · ok_step h as sr st3 h3
      obtain ⟨hs3, hsr⟩ := srngOf_spec hinv ha h3
      rw [hs3] at h
      ok_step h as t' st4 h4
      obtain ⟨g, m3, m4, -⟩ := mk_grown (n := .un 1 fw tw a) hinv
        (by simp [Node.args, ha]) (by simpa [nodeVal, FlowSem.unNat] using hsr) hav (by simp) h4
      rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      rw [hst]; exact ⟨g, g.inv.lt m3, m4⟩
    · ok_step h as sr st3 h3
      obtain ⟨hs3, hsr⟩ := srngOf_spec hinv ha h3
      rw [hs3] at h
      ok_step h as t' st4 h4
      have htm := trunc_mem tw hsr
      obtain ⟨g, m3, m4, -⟩ := mk_grown (n := .un 2 fw tw a) hinv
        (by simp [Node.args, ha]) (by simpa [nodeVal, FlowSem.unNat, FlowSem.truncNat] using htm)
        hav (by simp) h4
      rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      rw [hst]; exact ⟨g, g.inv.lt m3, m4⟩
    · next hk1 hk2 =>
      ok_step h as t' st3 h3
      have hlt := unNat_lt k fw tw (val E st.store.nodes a) hk1
      obtain ⟨g, m3, m4, -⟩ := mk_grown (n := .un k fw tw a) hinv
        (by simp [Node.args, ha]) (by simp only [nodeVal]; exact full_mem hlt) hun (by simp) h3
      rw [ok_pure] at h; obtain ⟨heq, hst⟩ := h
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      rw [hst]; exact ⟨g, g.inv.lt m3, m4⟩

/-- The types of a side without a run: each local it binds holds a term whose value is of the
local's type. (On a path the run takes this follows from `SideRel` and `TyEnv`.) -/
def TySide (E : Env) (tm : Std.HashMap LocalId VTy) (S : Store) (s : Side) : Prop :=
  ∀ (x t : Nat), s.vals[x]? = some t → t < S.nodes.size ∧ FlowSem.TyVal (tm.get? x) (val E S.nodes t)

theorem TySide.prefix {E : Env} {tm : Std.HashMap LocalId VTy} {S S' : Store} {s : Side}
    (h : TySide E tm S s) (hp : Prefix S.nodes S'.nodes) : TySide E tm S' s := fun x t hx => by
  obtain ⟨h1, h2⟩ := h x t hx
  exact ⟨Nat.lt_of_lt_of_le h1 hp.1, by rw [val_prefix E hp t h1]; exact h2⟩

theorem TySide.bind {E : Env} {tm : Std.HashMap LocalId VTy} {S : Store} {s : Side}
    (h : TySide E tm S s) (d t : Nat) (ht : t < S.nodes.size)
    (hd : FlowSem.TyVal (tm.get? d) (val E S.nodes t)) : TySide E tm S (Validate.bind s d t) := by
  intro x t' hx
  simp only [Validate.bind, treeMap_getElem?_insert] at hx
  by_cases hdx : d = x
  · subst hdx; simp at hx; subst hx; exact ⟨ht, hd⟩
  · simp only [hdx, ↓reduceIte] at hx; exact h x t' hx

theorem TySide.of_rel {E : Env} {tm : Std.HashMap LocalId VTy} {S : Store} {s : Side}
    {σ : FlowSem.State} {strict : Bool} (hr : SideRel E S s σ strict) (ht : TyEnv tm σ) :
    TySide E tm S s := fun x t hx => by
  obtain ⟨h1, h2⟩ := hr.vals x t hx
  exact ⟨h1, ht x _ h2⟩

/-- An operand read without a run: a term of the operand's type. -/
theorem use_ip {E : Env} {cfg : Cfg} {st st' : St} {side : Nat} {s : Side}
    {tm : Std.HashMap LocalId VTy} {o : Operand} {ty : VTy} {t : Nat} (hinv : Inv E st.store)
    (hs : TySide E tm st.store s) (ho : FlowSem.OpTy tm o ty) (h : Ok (use side s o) cfg st t st') :
    Grown E st st' ∧ t < st'.store.nodes.size ∧ FlowSem.TyVal (some ty) (val E st'.store.nodes t) := by
  unfold use at h
  simp only at h
  cases o with
  | imm w n =>
    simp only [opnd] at h
    obtain ⟨g, l, e⟩ := mkImm_grown hinv h
    obtain ⟨rfl, hn⟩ := ho
    exact ⟨g, l, by rw [e]; exact hn⟩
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
        obtain ⟨h1, h2⟩ := hs x _ ht'
        simp only [FlowSem.OpTy] at ho
        rw [ho] at h2
        exact ⟨Grown.refl hinv, h1, h2⟩
      | none =>
        rw [Std.TreeMap.get?_eq_getElem?] at ht'
        rw [ht'] at hc; cases hc
    · exact absurd h not_ok_throw_bind

theorem RO.decideCond (s : Side) (c : Nat) : RO (decideCond s c) := by
  unfold Validate.decideCond
  refine RO.bind (RO.node c) (fun nd => ?_)
  split
  · exact RO.pure _
  · split
    · exact RO.pure _
    · refine RO.bind (RO.rangeOf s c) (fun r => ?_)
      split
      · exact RO.pure _
      · split
        · exact RO.pure _
        · split <;> exact RO.pure _

theorem noteRng_ro {cfg : Cfg} {st st' : St} {s s' : Side} {t : Nat} {r : Rng}
    (h : Ok (noteRng s t r) cfg st s' st') :
    st' = st ∧ s'.vals = s.vals ∧ s'.regs = s.regs ∧ s'.world = s.world := by
  unfold noteRng at h
  ok_step h as old st1 h1
  rw [RO.rangeOf s t cfg st old st1 h1] at h
  split at h <;> (rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩)

theorem bindR_ro {cfg : Cfg} {st st' : St} {s s' : Side} {d t : Nat} {r : Rng}
    (h : Ok (bindR s d t r) cfg st s' st') :
    st' = st ∧ s'.vals = (Validate.bind s d t).vals ∧ s'.regs = s.regs ∧ s'.world = s.world := by
  unfold bindR at h; exact noteRng_ro h

/-- After an instruction: the graph grew with its invariant, the side's locals are typed. -/
theorem stepped_ip {E : Env} {tm : Std.HashMap LocalId VTy} {cfg : Cfg} {st st1 st2 : St}
    {s s' : Side} {d t : Nat} {r : Rng} (hs : TySide E tm st.store s) (hg : Grown E st st1)
    (ht : t < st1.store.nodes.size) (hd : FlowSem.TyVal (tm.get? d) (val E st1.store.nodes t))
    (h : Ok (bindR s d t r) cfg st1 s' st2) :
    Grown E st st2 ∧ TySide E tm st2.store s' ∧ s'.regs = s.regs := by
  obtain ⟨hst, hv, hr, -⟩ := bindR_ro h
  subst hst
  refine ⟨hg, fun x t' hx => ?_, hr⟩
  rw [hv] at hx
  exact (hs.prefix hg.pre).bind d t ht hd x t' hx

theorem exec1_ip {E : Env} {cfg : Cfg} {st st' : St} {side : Nat} {s s' : Side}
    {tm : Std.HashMap LocalId VTy} {results : List VTy} {i : Inst}
    (hsc : ScalarInst i) (hinv : Inv E st.store) (hs : TySide E tm st.store s)
    (hit : FlowSem.InstTy tm results i) (h : Ok (exec1 side i s) cfg st s' st') :
    Grown E st st' ∧ TySide E tm st'.store s' ∧ s'.regs = s.regs := by
  unfold exec1 at h
  cases i with
  | bin d op w a b =>
    obtain ⟨hta, htb, htd⟩ := hit
    simp only at h
    ok_step h as ta st1 h1
    obtain ⟨g1, l1, v1⟩ := use_ip hinv hs hta h1
    ok_step h as tb st2 h2
    obtain ⟨g2, l2, v2⟩ := use_ip g1.inv (hs.prefix g1.pre) htb h2
    ok_step h as p st3 h3
    obtain ⟨t, r⟩ := p
    have hl1 := Nat.lt_of_lt_of_le l1 g2.pre.1
    obtain ⟨g3, l3, v3⟩ := binT_ip g2.inv hl1 l2
      (by rw [val_prefix E g2.pre ta l1]; exact v1) v2 h3
    simp only at h
    ok_step h as s1 st4 h4
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine stepped_ip hs ((g1.trans g2).trans g3) l3 ?_ h4
    split at htd
    · next hc =>
      obtain ⟨v', hv'⟩ := htd
      rw [hv']
      exact Nat.lt_of_le_of_lt (v3.2 hc) (Nat.lt_of_lt_of_le (by decide) (two_le_modulus v'))
    · rw [htd]; exact v3.1
  | not d w a =>
    obtain ⟨hta, htd⟩ := hit
    simp only at h
    ok_step h as ta st1 h1
    obtain ⟨g1, l1, v1⟩ := use_ip hinv hs hta h1
    ok_step h as p st2 h2
    obtain ⟨t, r⟩ := p
    obtain ⟨g2, l2, v2⟩ := unT_ip g1.inv l1 v1 h2
    simp only at h
    ok_step h as s1 st3 h3
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine stepped_ip hs (g1.trans g2) l2 ?_ h3
    rw [htd, v2]; exact unNat_lt 0 w w _ (by decide)
  | zext d f t a =>
    obtain ⟨hta, htd, hle⟩ := hit
    simp only at h
    ok_step h as ta st1 h1
    obtain ⟨g1, l1, v1⟩ := use_ip hinv hs hta h1
    ok_step h as p st2 h2
    obtain ⟨t', r⟩ := p
    obtain ⟨g2, l2, v2⟩ := unT_ip g1.inv l1 v1 h2
    simp only at h
    ok_step h as s1 st3 h3
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine stepped_ip hs (g1.trans g2) l2 ?_ h3
    rw [htd, v2]; exact Nat.lt_of_lt_of_le v1 (modulus_le hle)
  | trunc d f t a =>
    obtain ⟨hta, htd⟩ := hit
    simp only at h
    ok_step h as ta st1 h1
    obtain ⟨g1, l1, v1⟩ := use_ip hinv hs hta h1
    ok_step h as p st2 h2
    obtain ⟨t', r⟩ := p
    obtain ⟨g2, l2, v2⟩ := unT_ip g1.inv l1 v1 h2
    simp only at h
    ok_step h as s1 st3 h3
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine stepped_ip hs (g1.trans g2) l2 ?_ h3
    rw [htd, v2]; exact unNat_lt 2 f t _ (by decide)
  | sext d f t a =>
    obtain ⟨hta, htd⟩ := hit
    simp only at h
    ok_step h as ta st1 h1
    obtain ⟨g1, l1, v1⟩ := use_ip hinv hs hta h1
    ok_step h as p st2 h2
    obtain ⟨t', r⟩ := p
    obtain ⟨g2, l2, v2⟩ := unT_ip g1.inv l1 v1 h2
    simp only at h
    ok_step h as s1 st3 h3
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine stepped_ip hs (g1.trans g2) l2 ?_ h3
    rw [htd, v2]; exact unNat_lt 3 f t _ (by decide)
  | mov d a =>
    obtain ⟨ty, hta, htd⟩ := hit
    simp only at h
    ok_step h as ta st1 h1
    obtain ⟨g1, l1, v1⟩ := use_ip hinv hs hta h1
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨g1, (hs.prefix g1.pre).bind d ta l1 (by rw [htd]; exact v1), rfl⟩
  | select d ty c a b =>
    obtain ⟨⟨vw, htc⟩, hta, htb, htd⟩ := hit
    simp only at h
    ok_step h as tc st1 h1
    obtain ⟨g1, l1, -⟩ := use_ip hinv hs htc h1
    ok_step h as ta st2 h2
    obtain ⟨g2, l2, v2⟩ := use_ip g1.inv (hs.prefix g1.pre) hta h2
    ok_step h as tb st3 h3
    obtain ⟨g3, l3, v3⟩ := use_ip g2.inv ((hs.prefix g1.pre).prefix g2.pre) htb h3
    have g := (g1.trans g2).trans g3
    have lc : tc < st3.store.nodes.size := Nat.lt_of_lt_of_le l1 (g2.pre.trans g3.pre).1
    have la : ta < st3.store.nodes.size := Nat.lt_of_lt_of_le l2 g3.pre.1
    have va : FlowSem.TyVal (some ty) (val E st3.store.nodes ta) := by
      rw [val_prefix E g3.pre ta l2]; exact v2
    have hs3 : TySide E tm st3.store s := hs.prefix g.pre
    have vb : FlowSem.TyVal (some ty) (val E st3.store.nodes tb) := v3
    ok_step h as dc st4 h4
    rw [RO.decideCond s tc cfg st3 dc st4 h4] at h
    split at h
    · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨g, hs3.bind d ta la (by rw [htd]; exact va), rfl⟩
    · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨g, hs3.bind d tb l3 (by rw [htd]; exact vb), rfl⟩
    · ok_step h as u st5 h5
      rw [RO.noEscape s [ta, tb] "a select" cfg st3 u st5 h5] at h
      split at h
      · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨g, hs3.bind d ta la (by rw [htd]; exact va), rfl⟩
      · ok_step h as ra st6 h6
        rw [RO.rangeOf s ta cfg st3 ra st6 h6] at h
        ok_step h as rb st7 h7
        rw [RO.rangeOf s tb cfg st3 rb st7 h7] at h
        ok_step h as sa st8 h8
        obtain ⟨hs8, hsa⟩ := srngOf_spec g.inv la h8
        rw [hs8] at h
        ok_step h as sb st9 h9
        obtain ⟨hs9, hsb⟩ := srngOf_spec g.inv l3 h9
        rw [hs9] at h
        ok_step h as t' st10 h10
        obtain ⟨g10, m3, m4, -⟩ := mk_grown (n := .sel tc ta tb) g.inv
          (by simp [Node.args]; exact ⟨lc, la, l3⟩)
          (by simp only [nodeVal]; apply hull_sound; split
              · left; exact hsa
              · right; exact hsb)
          (by simp [UnOk]) (by simp) h10
        ok_step h as s1 st11 h11
        rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
        refine stepped_ip hs (g.trans g10) (g10.inv.lt m3) ?_ h11
        rw [htd, m4]; simp only [nodeVal]; split
        · exact va
        · exact vb
  | _ => exact absurd hsc (by simp [ScalarInst])

/-! ## Branch conditions as path facts -/

theorem PathOK.addRel {E : Env} {S : Store} {s : Side} (h : PathOK E S s) {r : Rel} {x y : Nat}
    (hx : x < S.nodes.size) (hy : y < S.nodes.size) (hr : relSem r (val E S.nodes x) (val E S.nodes y)) :
    PathOK E S (addRel s r x y) where
  rng := h.rng
  truth := h.truth
  rel a p hm := by
    simp only [facts, Validate.addRel, Std.TreeMap.get?_eq_getElem?, treeMap_getElem?_insert] at hm
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte, Option.getD_some, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact ⟨hx, hy, hr⟩
      · exact h.rel x p (by simpa [facts] using hm)
    · simp only [hxa, ↓reduceIte] at hm; exact h.rel a p (by simpa [facts] using hm)

theorem refineRng_noncmp (op : BinOp) (n : Nat) (truth : Bool) (r : Rng)
    (h : op.isComparison = false) : refineRng op n truth r = r := by
  cases op <;> simp [BinOp.isComparison] at h <;> cases truth <;> rfl

/-- What `assumeCond` keeps: the side's locals, buffers and memory; and, when the condition
has the truth assumed (the path the run takes), the path's facts. -/
theorem assumeCond_spec {E : Env} {cfg : Cfg} {st st' : St} {s s' : Side} {c : Nat} {truth : Bool}
    (hinv : Inv E st.store) (hc : c < st.store.nodes.size)
    (h : Ok (assumeCond s c truth) cfg st s' st') :
    st' = st ∧ s'.vals = s.vals ∧ s'.regs = s.regs ∧ s'.world = s.world ∧
      (PathOK E st.store s → (val E st.store.nodes c != 0) = truth →
        val E st.store.nodes c ≤ 2 ^ 128 → PathOK E st.store s') := by
  unfold assumeCond at h
  simp only at h
  ok_step h as s1 st1 h1
  obtain ⟨hs1, hv1, hr1, hw1⟩ := noteRng_ro h1
  rw [hs1] at h
  -- the facts after the first note
  have hp1 : PathOK E st.store { s with truth := s.truth.insert c truth } →
      (val E st.store.nodes c != 0) = truth → val E st.store.nodes c ≤ 2 ^ 128 →
      PathOK E st.store s1 := fun hp htv hle =>
    (noteRng_spec hinv hp hc (by
      cases truth
      · simp only [Bool.false_eq_true, ↓reduceIte, Rng.Mem]
        simp only [bne_eq_false_iff_eq] at htv; omega
      · simp only [↓reduceIte, Rng.Mem]
        simp only [bne_iff_ne, ne_eq] at htv; omega) h1).2.2.2.2
  have hp0 : PathOK E st.store s → (val E st.store.nodes c != 0) = truth →
      PathOK E st.store { s with truth := s.truth.insert c truth } := fun hp htv =>
    ⟨hp.rng, fun t v ht => by
      simp only [treeMap_getElem?_insert] at ht
      split at ht
      · next he => subst he; cases ht; exact ⟨hc, htv⟩
      · exact hp.truth t v ht, hp.rel⟩
  ok_step h as nd st2 h2
  obtain ⟨hs2, hnd⟩ := node_spec h2
  rw [hs2] at h
  have hnc : st.store.nodes[c]? = some nd := by rw [getElem!_some hc, hnd]
  split at h
  · next op w a b =>
    have ha : a < st.store.nodes.size := Nat.lt_trans (hinv.wf c _ hnc a (by simp [Node.args])) hc
    have hb : b < st.store.nodes.size := Nat.lt_trans (hinv.wf c _ hnc b (by simp [Node.args])) hc
    have hcv : val E st.store.nodes c = binNat op w (val E st.store.nodes a) (val E st.store.nodes b) := by
      rw [hinv.val_eq hnc]; rfl
    -- the comparison's truth, when it is one
    have hcmp : (val E st.store.nodes c != 0) = truth → op.isComparison = true →
        binNat op w (val E st.store.nodes a) (val E st.store.nodes b) = truth.toNat := by
      intro htv hc'
      have hle := cmp_le_one op w (val E st.store.nodes a) (val E st.store.nodes b) hc'
      rw [← hcv] at hle ⊢
      cases truth <;> simp at htv ⊢ <;> omega
    split at h
    · next r flip hcr =>
      have hc' : op.isComparison = true := by
        cases op <;> cases truth <;> simp [cmpRel] at hcr <;> rfl
      have hrel : PathOK E st.store s → (val E st.store.nodes c != 0) = truth →
          if flip then relSem r (val E st.store.nodes b) (val E st.store.nodes a)
          else relSem r (val E st.store.nodes a) (val E st.store.nodes b) := by
        intro _ htv
        have hle := cmp_le_one op w (val E st.store.nodes a) (val E st.store.nodes b) hc'
        apply cmpRel_sound op w _ _ truth r flip hcr
        rw [← hcv] at hle ⊢
        cases truth <;> simp at htv ⊢ <;> omega
      let s2 := if flip = true then addRel s1 r b a else addRel s1 r a b
      have p2 : PathOK E st.store s → (val E st.store.nodes c != 0) = truth →
          val E st.store.nodes c ≤ 2 ^ 128 → PathOK E st.store s2 := by
        intro hp htv hle
        have q := hp1 (hp0 hp htv) htv hle
        have hr := hrel hp htv
        cases flip <;> simp only [s2, Bool.false_eq_true, ↓reduceIte] at hr ⊢
        · exact q.addRel ha hb hr
        · exact q.addRel hb ha hr
      have f2 : s2.vals = s.vals ∧ s2.regs = s.regs ∧ s2.world = s.world := by
        cases flip <;> simp only [s2, Bool.false_eq_true, ↓reduceIte, Validate.addRel] <;>
          exact ⟨hv1, hr1, hw1⟩
      split at h
      · next hre =>
        let s3 := if flip = true then addRel s2 r a b else addRel s2 r b a
        have p3 : PathOK E st.store s → (val E st.store.nodes c != 0) = truth →
            val E st.store.nodes c ≤ 2 ^ 128 → PathOK E st.store s3 := by
          intro hp htv hle
          have q := p2 hp htv hle
          have hr := hrel hp htv
          have hsym : r = .eq ∨ r = .ne := by
            cases r <;> first | (left; rfl) | (right; rfl) | exact absurd hre (by decide)
          cases flip <;> simp only [s3, Bool.false_eq_true, ↓reduceIte] at hr ⊢
          · exact q.addRel hb ha (by rcases hsym with rfl | rfl <;> simp only [relSem] at hr ⊢ <;> omega)
          · exact q.addRel ha hb (by rcases hsym with rfl | rfl <;> simp only [relSem] at hr ⊢ <;> omega)
        have f3 : s3.vals = s.vals ∧ s3.regs = s.regs ∧ s3.world = s.world := by
          cases flip <;> simp only [s3, Bool.false_eq_true, ↓reduceIte, Validate.addRel] <;>
            exact f2
        obtain ⟨e1, e2, e3⟩ := f3
        have hp2 := p3
        ok_step h as ob st3 h3
        obtain ⟨hs3, hob⟩ := immOf_spec hinv hb h3
        rw [hs3] at h
        ok_step h as oa st4 h4
        obtain ⟨hs4, hoa⟩ := immOf_spec hinv ha h4
        rw [hs4] at h
        split at h
        · obtain ⟨-, hbn⟩ := hob _ rfl
          ok_step h as ra st5 h5
          rw [RO.rangeOf _ a cfg st ra st5 h5] at h
          ok_step h as s3 st6 h6
          obtain ⟨hs6, hv6, hr6, hw6⟩ := noteRng_ro h6
          rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
          refine ⟨hs6, by rw [hv6, e1], by rw [hr6, e2], by rw [hw6, e3], fun hp htv hle => ?_⟩
          have hp2' := hp2 hp htv hle
          obtain ⟨-, hra⟩ := rangeOf_spec hinv hp2' ha h5
          refine (noteRng_spec hinv hp2' ha ?_ h6).2.2.2.2
          cases hk : op.isComparison
          · rw [refineRng_noncmp op _ truth ra hk]; exact hra
          · exact refineRng_sound op w _ _ truth ra hra (by rw [← hbn]; exact hcmp htv hk)
        · obtain ⟨-, han⟩ := hoa _ rfl
          split at h
          · next op' hsw =>
            ok_step h as rb st5 h5
            rw [RO.rangeOf _ b cfg st rb st5 h5] at h
            first
              | (ok_step h as s3 st6 h6
                 rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h)
              | (have h6 := h; clear h)
            obtain ⟨hs6, hv6, hr6, hw6⟩ := noteRng_ro h6
            refine ⟨hs6, by rw [hv6, e1], by rw [hr6, e2], by rw [hw6, e3], fun hp htv hle => ?_⟩
            have hp2' := hp2 hp htv hle
            obtain ⟨-, hrb⟩ := rangeOf_spec hinv hp2' hb h5
            refine (noteRng_spec hinv hp2' hb ?_ h6).2.2.2.2
            have hc' : op.isComparison = true := by
              cases op <;> simp [swapCmp] at hsw <;> rfl
            refine refineRng_sound op' w _ _ truth rb hrb ?_
            rw [← refineRng_swap op op' w _ _ hsw, ← han]; exact hcmp htv hc'
          · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
            exact ⟨rfl, e1, e2, e3, hp2⟩
        · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, e1, e2, e3, hp2⟩
      · obtain ⟨e1, e2, e3⟩ := f2
        have hp2 := p2
        ok_step h as ob st3 h3
        obtain ⟨hs3, hob⟩ := immOf_spec hinv hb h3
        rw [hs3] at h
        ok_step h as oa st4 h4
        obtain ⟨hs4, hoa⟩ := immOf_spec hinv ha h4
        rw [hs4] at h
        split at h
        · obtain ⟨-, hbn⟩ := hob _ rfl
          ok_step h as ra st5 h5
          rw [RO.rangeOf _ a cfg st ra st5 h5] at h
          ok_step h as s3 st6 h6
          obtain ⟨hs6, hv6, hr6, hw6⟩ := noteRng_ro h6
          rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
          refine ⟨hs6, by rw [hv6, e1], by rw [hr6, e2], by rw [hw6, e3], fun hp htv hle => ?_⟩
          have hp2' := hp2 hp htv hle
          obtain ⟨-, hra⟩ := rangeOf_spec hinv hp2' ha h5
          refine (noteRng_spec hinv hp2' ha ?_ h6).2.2.2.2
          cases hk : op.isComparison
          · rw [refineRng_noncmp op _ truth ra hk]; exact hra
          · exact refineRng_sound op w _ _ truth ra hra (by rw [← hbn]; exact hcmp htv hk)
        · obtain ⟨-, han⟩ := hoa _ rfl
          split at h
          · next op' hsw =>
            ok_step h as rb st5 h5
            rw [RO.rangeOf _ b cfg st rb st5 h5] at h
            first
              | (ok_step h as s3 st6 h6
                 rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h)
              | (have h6 := h; clear h)
            obtain ⟨hs6, hv6, hr6, hw6⟩ := noteRng_ro h6
            refine ⟨hs6, by rw [hv6, e1], by rw [hr6, e2], by rw [hw6, e3], fun hp htv hle => ?_⟩
            have hp2' := hp2 hp htv hle
            obtain ⟨-, hrb⟩ := rangeOf_spec hinv hp2' hb h5
            refine (noteRng_spec hinv hp2' hb ?_ h6).2.2.2.2
            have hc' : op.isComparison = true := by
              cases op <;> simp [swapCmp] at hsw <;> rfl
            refine refineRng_sound op' w _ _ truth rb hrb ?_
            rw [← refineRng_swap op op' w _ _ hsw, ← han]; exact hcmp htv hc'
          · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
            exact ⟨rfl, e1, e2, e3, hp2⟩
        · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, e1, e2, e3, hp2⟩
    · have e1 := hv1
      have e2 := hr1
      have e3 := hw1
      have hp2 : PathOK E st.store s → (val E st.store.nodes c != 0) = truth →
          val E st.store.nodes c ≤ 2 ^ 128 → PathOK E st.store s1 :=
        fun hp htv hle => hp1 (hp0 hp htv) htv hle
      ok_step h as ob st3 h3
      obtain ⟨hs3, hob⟩ := immOf_spec hinv hb h3
      rw [hs3] at h
      ok_step h as oa st4 h4
      obtain ⟨hs4, hoa⟩ := immOf_spec hinv ha h4
      rw [hs4] at h
      split at h
      · obtain ⟨-, hbn⟩ := hob _ rfl
        ok_step h as ra st5 h5
        rw [RO.rangeOf _ a cfg st ra st5 h5] at h
        ok_step h as s3 st6 h6
        obtain ⟨hs6, hv6, hr6, hw6⟩ := noteRng_ro h6
        rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
        refine ⟨hs6, by rw [hv6, e1], by rw [hr6, e2], by rw [hw6, e3], fun hp htv hle => ?_⟩
        have hp2' := hp2 hp htv hle
        obtain ⟨-, hra⟩ := rangeOf_spec hinv hp2' ha h5
        refine (noteRng_spec hinv hp2' ha ?_ h6).2.2.2.2
        cases hk : op.isComparison
        · rw [refineRng_noncmp op _ truth ra hk]; exact hra
        · exact refineRng_sound op w _ _ truth ra hra (by rw [← hbn]; exact hcmp htv hk)
      · obtain ⟨-, han⟩ := hoa _ rfl
        split at h
        · next op' hsw =>
          ok_step h as rb st5 h5
          rw [RO.rangeOf _ b cfg st rb st5 h5] at h
          first
            | (ok_step h as s3 st6 h6
               rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h)
            | (have h6 := h; clear h)
          obtain ⟨hs6, hv6, hr6, hw6⟩ := noteRng_ro h6
          refine ⟨hs6, by rw [hv6, e1], by rw [hr6, e2], by rw [hw6, e3], fun hp htv hle => ?_⟩
          have hp2' := hp2 hp htv hle
          obtain ⟨-, hrb⟩ := rangeOf_spec hinv hp2' hb h5
          refine (noteRng_spec hinv hp2' hb ?_ h6).2.2.2.2
          have hc' : op.isComparison = true := by
            cases op <;> simp [swapCmp] at hsw <;> rfl
          refine refineRng_sound op' w _ _ truth rb hrb ?_
          rw [← refineRng_swap op op' w _ _ hsw, ← han]; exact hcmp htv hc'
        · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, e1, e2, e3, hp2⟩
      · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, e1, e2, e3, hp2⟩

  · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, hv1, hr1, hw1, fun hp htv hle => hp1 (hp0 hp htv) htv hle⟩

/-! ## Joins -/

theorem treeMap_getElem?_erase {β : Type} (m : Std.TreeMap Nat β) (k a : Nat) :
    (m.erase k)[a]? = if k = a then none else m[a]? := by
  rw [Std.TreeMap.getElem?_erase]
  by_cases h : k = a
  · subst h; simp
  · simp [h]

/-- A loop whose body only computes the next state: its fold. -/
theorem ok_forIn_pure {α σ : Type} {xs : List α} {s0 : σ} {f : α → σ → M (ForInStep σ)}
    (g : α → σ → σ) (hf : ∀ x s cfg st r st', Ok (f x s) cfg st r st' → st' = st ∧ r = .yield (g x s))
    {cfg : Cfg} {st st' : St} {r : σ} (h : Ok (forIn xs s0 f) cfg st r st') :
    st' = st ∧ r = xs.foldl (fun s x => g x s) s0 := by
  induction xs generalizing s0 st with
  | nil => rw [List.forIn_nil, ok_pure] at h; exact ⟨h.2, h.1⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    ok_step h as y st1 h1
    obtain ⟨hs1, rfl⟩ := hf x s0 cfg st y st1 h1
    simp only at h
    obtain ⟨h2, h3⟩ := ih h
    exact ⟨by rw [h2, hs1], h3⟩

/-- One step of the first loop of `joinSide`: keep `x` if every path binds it to one term,
else unbind it. -/
def eraseStep (paths : List Side) (x : LocalId) (s : Side) : Side :=
  let ts := paths.map fun p => p.vals.get? x
  if ((ts.all fun y => y == ts.head!) && ts.head!.isSome) = true then s
  else { s with vals := s.vals.erase x }

/-- After the first loop over `ws` (from the bindings of the first path): every binding is the
first path's, and one of a local of `ws` is every path's. -/
theorem join_erase {paths : List Side} {p0 : Side} {rest : List Side} (hp : paths = p0 :: rest) :
    ∀ (ws done : List LocalId) (s0 : Side),
      (∀ x t, s0.vals[x]? = some t → p0.vals[x]? = some t ∧
        (x ∈ done → ∀ q ∈ paths, q.vals[x]? = some t)) →
      ∀ x t, (ws.foldl (fun s x => eraseStep paths x s) s0).vals[x]? = some t →
        p0.vals[x]? = some t ∧ (x ∈ done ++ ws → ∀ q ∈ paths, q.vals[x]? = some t) := by
  intro ws
  induction ws with
  | nil => intro done s0 h x t hx; simpa using h x t hx
  | cons y ws ih =>
    intro done s0 h x t hx
    simp only [List.foldl_cons] at hx
    have := ih (done ++ [y]) (eraseStep paths y s0) (by
      intro x' t' hx'
      simp only [eraseStep] at hx'
      split at hx'
      · next hc =>
        obtain ⟨h1, h2⟩ := h x' t' hx'
        refine ⟨h1, fun hm q hq => ?_⟩
        simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | rfl
        · exact h2 hm q hq
        · simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
          obtain ⟨hall, -⟩ := hc
          have hq' := hall _ (List.mem_map_of_mem hq)
          subst hp
          simp only [List.map_cons, List.head!, Std.TreeMap.get?_eq_getElem?] at hq'
          rw [hq', h1]
      · simp only [treeMap_getElem?_erase] at hx'
        split at hx'
        · cases hx'
        · next hne =>
          obtain ⟨h1, h2⟩ := h x' t' hx'
          refine ⟨h1, fun hm q hq => ?_⟩
          simp only [List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | hm
          · exact h2 hm q hq
          · exact absurd hm.symm hne) x t hx
    simpa using this

/-- Reading a local every path binds: their terms, in order. -/
theorem mapM_opnd_bound {cfg : Cfg} {side : Nat} {x : LocalId} :
    ∀ (paths : List Side) {st st' : St} {vs : List Nat}, (∀ p ∈ paths, p.vals.contains x = true) →
    Ok (paths.mapM fun p => opnd side p (.local x)) cfg st vs st' →
    st' = st ∧ vs.length = paths.length ∧ ∀ (k : Nat) (p : Side), paths[k]? = some p → p.vals[x]? = vs[k]? := by
  intro paths
  induction paths with
  | nil => intro st st' vs _ h; rw [List.mapM_nil, ok_pure] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | cons p ps ih =>
    intro st st' vs hc h
    rw [List.mapM_cons] at h
    ok_step h as t st1 h1
    have hp := hc p (List.mem_cons_self ..)
    rw [Std.TreeMap.contains_eq_isSome_getElem?] at hp
    unfold opnd at h1
    simp only at h1
    rw [Std.TreeMap.get?_eq_getElem?] at h1
    obtain ⟨tp, htp⟩ := Option.isSome_iff_exists.mp hp
    rw [htp] at h1; simp only at h1
    rw [ok_pure] at h1; obtain ⟨rfl, rfl⟩ := h1
    ok_step h as ts st2 h2
    obtain ⟨hs2, hl2, hk2⟩ := ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)) h2
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨hs2, by simp [hl2], fun k q hq => ?_⟩
    cases k with
    | zero => simp at hq; subst hq; simp [htp]
    | succ k => simp at hq ⊢; exact hk2 k q hq

/-- A type that holds 0: what a local of a typed value has. -/
theorem tyVal_zero {t : Option VTy} {v : Nat} (h : FlowSem.TyVal t v) : FlowSem.TyVal t 0 := by
  unfold FlowSem.TyVal at *; split at h <;> simp_all [modulus_pos]

/-- The value of a local after a join, on the path `p` the run takes. -/
def JoinedAs (E : Env) (S : Store) (p : Side) (s : Side) : Prop :=
  ∀ (x t : Nat), s.vals[x]? = some t → ∃ tk, p.vals[x]? = some tk ∧ t < S.nodes.size ∧
    val E S.nodes t = val E S.nodes tk

theorem JoinedAs.prefix {E : Env} {S S' : Store} {p s : Side} (h : JoinedAs E S p s)
    (hp : Prefix S.nodes S'.nodes) (hpt : ∀ (x tk : Nat), p.vals[x]? = some tk → tk < S.nodes.size) :
    JoinedAs E S' p s := fun x t hx => by
  obtain ⟨tk, h1, h2, h3⟩ := h x t hx
  exact ⟨tk, h1, Nat.lt_of_lt_of_le h2 hp.1, by
    rw [val_prefix E hp t h2, val_prefix E hp tk (hpt x tk h1)]; exact h3⟩

/-- A loop that keeps an invariant at every step keeps it. -/
theorem ok_forIn_inv {α σ : Type} (I : σ → St → Prop) {cfg : Cfg} {f : α → σ → M (ForInStep σ)}
    (hf : ∀ x s st r st', I s st → Ok (f x s) cfg st r st' → ∃ s', r = .yield s' ∧ I s' st') :
    ∀ {xs : List α} {s0 : σ} {st : St} {r : σ} {st' : St}, I s0 st →
    Ok (forIn xs s0 f) cfg st r st' → I r st' := by
  intro xs
  induction xs with
  | nil => intro s0 st r st' h0 h; rw [List.forIn_nil, ok_pure] at h; obtain ⟨rfl, rfl⟩ := h; exact h0
  | cons x xs ih =>
    intro s0 st r st' h0 h
    rw [List.forIn_cons] at h
    ok_step h as y st1 h1
    obtain ⟨s1, rfl, hI⟩ := hf x s0 st y st1 h0 h1
    exact ih hI h

theorem tyOf_spec {cfg : Cfg} {st st' : St} {side : Nat} {x : LocalId} {t : Option VTy}
    (h : Ok (tyOf side x) cfg st t st') : st' = st ∧ t = cfg.ty[side]!.get? x := by
  unfold tyOf at h
  ok_step h as c st1 h1
  rw [ok_read] at h1; obtain ⟨rfl, rfl⟩ := h1
  rw [ok_pure] at h; exact ⟨h.2, h.1⟩

theorem eraseStep_fields (paths : List Side) (x : LocalId) (s : Side) :
    (eraseStep paths x s).rng = s.rng ∧ (eraseStep paths x s).truth = s.truth ∧
      (eraseStep paths x s).rel = s.rel ∧ (eraseStep paths x s).regs = s.regs ∧
      (eraseStep paths x s).world = s.world := by
  unfold eraseStep; simp only; split <;> simp

theorem foldl_eraseStep_fields (paths : List Side) :
    ∀ (ws : List LocalId) (s0 : Side),
      (ws.foldl (fun s x => eraseStep paths x s) s0).rng = s0.rng ∧
      (ws.foldl (fun s x => eraseStep paths x s) s0).truth = s0.truth ∧
      (ws.foldl (fun s x => eraseStep paths x s) s0).rel = s0.rel ∧
      (ws.foldl (fun s x => eraseStep paths x s) s0).regs = s0.regs ∧
      (ws.foldl (fun s x => eraseStep paths x s) s0).world = s0.world := by
  intro ws
  induction ws with
  | nil => intro s0; simp
  | cons y ws ih =>
    intro s0
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (eraseStep paths y s0)
    obtain ⟨e1, e2, e3, e4, e5⟩ := eraseStep_fields paths y s0
    exact ⟨h1.trans e1, h2.trans e2, h3.trans e3, h4.trans e4, h5.trans e5⟩

/-- `joinSide` on the paths of a branch: the graph keeps its invariant, the joined side is
typed, keeps the facts from before the branch, and on the path `p` the run takes (the one
the join's choice names) each local it binds holds the value it has on `p`. -/
theorem joinSide_spec {E : Env} {cfg : Cfg} {st st' : St} {side j : Nat} {base : Side}
    {paths : List Side} {p0 : Side} {rest : List Side} {keys written : List LocalId} {s' : Side}
    {tm : Std.HashMap LocalId VTy} {w : Nat}
    (hp0 : paths = p0 :: rest) (htm : cfg.ty[side]! = tm)
    (hinv : Inv E st.store) (hj : j < st.next) (hfr : Fresh st.store st.next)
    (hty : ∀ q ∈ paths, TySide E tm st.store q) (hregs : p0.regs = ∅)
    (hw : ∀ q ∈ paths, q.world = w)
    (hunw : ∀ x, x ∉ written → ∀ q ∈ paths, q.vals[x]? = p0.vals[x]?)
    (h : Ok (joinSide side j base paths keys written) cfg st s' st') :
    Grown E st st' ∧ TySide E tm st'.store s' ∧ s'.regs = ∅ ∧ s'.world = w ∧
      s'.rng = base.rng ∧ s'.truth = base.truth ∧ s'.rel = base.rel ∧
      ∀ k p, paths[k]? = some p → E.pick j = k → JoinedAs E st'.store p s' := by
  have hfirst : paths.head! = p0 := by rw [hp0]; rfl
  unfold joinSide at h
  simp only at h
  ok_step h as s1 st1 h1
  obtain ⟨hs1, rfl⟩ := ok_forIn_pure (eraseStep paths) (fun x s cfg st r st' hb => by
      split at hb
      · next hc => rw [ok_pure] at hb; obtain ⟨rfl, rfl⟩ := hb; simp only [eraseStep, hc, ↓reduceIte]; trivial
      · next hc =>
        rw [ok_pure] at hb; obtain ⟨rfl, rfl⟩ := hb; simp only [eraseStep, hc]; trivial) h1
  rw [hs1] at h
  have hp0m : p0 ∈ paths := by rw [hp0]; exact List.mem_cons_self ..
  -- after the first loop, every binding is every path's
  have hall1 := join_erase hp0 written []
    { vals := paths.head!.vals, regs := base.regs, world := base.world, rng := base.rng,
      truth := base.truth, rel := base.rel } (by intro x t hx; rw [hfirst] at hx; exact ⟨hx, by simp⟩)
  obtain ⟨f1, f2, f3, -, -⟩ := foldl_eraseStep_fields paths written
    { vals := paths.head!.vals, regs := base.regs, world := base.world, rng := base.rng,
      truth := base.truth, rel := base.rel }
  generalize hS1 : written.foldl (fun s x => eraseStep paths x s)
    { vals := paths.head!.vals, regs := base.regs, world := base.world, rng := base.rng,
      truth := base.truth, rel := base.rel } = S1 at hall1 f1 f2 f3 h
  have hall : ∀ (x t : Nat), S1.vals[x]? = some t → ∀ q ∈ paths, q.vals[x]? = some t := by
    intro x t hx q hq
    obtain ⟨h1, h2⟩ := hall1 x t hx
    by_cases hw' : x ∈ written
    · exact h2 (by simpa using hw') q hq
    · rw [hunw x hw' q hq]; exact h1
  -- the second loop keeps this invariant
  let I : Side → St → Prop := fun sc stc =>
    Inv E stc.store ∧ Prefix st.store.nodes stc.store.nodes ∧ stc.next = st.next ∧
    (Fresh st.store st.next → Fresh stc.store stc.next) ∧ TySide E tm stc.store sc ∧
    sc.rng = base.rng ∧ sc.truth = base.truth ∧ sc.rel = base.rel ∧
    ∀ k p, paths[k]? = some p → E.pick j = k → JoinedAs E stc.store p sc
  have hI0 : I S1 st := by
    refine ⟨hinv, Prefix.refl _, rfl, id, fun x t hx => ?_, f1, f2, f3, fun k p hk _ x t hx => ?_⟩
    · have := (hty p0 hp0m) x t (hall x t hx p0 hp0m)
      exact this
    · have hpm : p ∈ paths := List.mem_of_getElem? hk
      exact ⟨t, hall x t hx p hpm, ((hty p0 hp0m) x t (hall x t hx p0 hp0m)).1, rfl⟩
  ok_step h as s2 st2 h2
  have hI2 : I s2 st2 := ok_forIn_inv I (fun x sc stc r stc' hI hb => by
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := hI
    have htyc : ∀ q ∈ paths, TySide E tm stc.store q := fun q hq => (hty q hq).prefix i2
    try simp only at hb
    split at hb
    · next hc =>
      have hcon : ∀ q ∈ paths, q.vals.contains x = true := by simpa using hc
      ok_step hb as vs stc1 hv
      obtain ⟨hs1', hlen, hvk⟩ := mapM_opnd_bound paths hcon hv
      rw [hs1'] at hb
      -- the path terms are terms of the graph, of `x`'s type
      have hvs : ∀ a ∈ vs, a < stc.store.nodes.size ∧
          FlowSem.TyVal (tm.get? x) (val E stc.store.nodes a) := by
        intro a ha
        obtain ⟨k, hk⟩ := List.getElem?_of_mem ha
        have hkp : k < paths.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hk).1
        obtain ⟨q, hq⟩ : ∃ q, paths[k]? = some q := ⟨paths[k], by simp [hkp]⟩
        have := hvk k q hq; rw [hk] at this
        exact htyc q (List.mem_of_getElem? hq) x a this
      have hv0 : vs[0]? = p0.vals[x]? := by rw [hvk 0 p0 (by rw [hp0]; rfl)]
      split at hb
      · next hall' =>
        rw [ok_pure] at hb; obtain ⟨rfl, rfl⟩ := hb
        have hhd : p0.vals[x]? = some vs.head! := by
          rw [← hv0]; cases vs with
          | nil => simp [hp0] at hlen
          | cons v vs => rfl
        have hhd' := htyc p0 hp0m x _ hhd
        refine ⟨_, rfl, i1, i2, i3, i4, i5.bind x _ hhd'.1 hhd'.2, i6, i7, i8, fun k p hk hpk => ?_⟩
        intro y t hy
        simp only [Validate.bind, treeMap_getElem?_insert] at hy
        by_cases hxy : x = y
        · subst hxy; simp at hy; subst hy
          refine ⟨vs.head!, ?_, hhd'.1, rfl⟩
          rw [hvk k p hk]
          have hkl : k < vs.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hk).1
          have hmem : vs[k] ∈ vs := List.getElem_mem hkl
          simp only [List.all_eq_true, beq_iff_eq] at hall'
          rw [List.getElem?_eq_getElem hkl, hall' _ hmem]
        · simp only [hxy, ↓reduceIte] at hy; exact i9 k p hk hpk y t hy
      · ok_step hb as ty stc2 hty2
        obtain ⟨hs2', rfl⟩ := tyOf_spec hty2
        rw [hs2'] at hb
        rw [htm] at hb
        ok_step hb as t stc3 hmk
        -- the phi's value is that of the input the join's choice names, of `x`'s type
        have hpv : FlowSem.TyVal (tm.get? x) (nodeVal E stc.store.nodes (Node.phi j vs)) := by
          simp only [nodeVal]
          split
          · next a ha => exact (hvs a (List.mem_of_getElem? ha)).2
          · have := hvs (vs[0]'(by rw [hlen, hp0]; simp)) (List.getElem_mem _)
            exact tyVal_zero this.2
        have hargs : ∀ a ∈ (Node.phi j vs).args, a < stc.store.nodes.size := by
          simp only [Node.args]; exact fun a ha => (hvs a ha).1
        obtain ⟨g, m3, m4, -⟩ := mk_grown (n := .phi j vs) i1 hargs
          (rngOfTy_mem hpv) (by simp [UnOk]) (fun j' ins he => by cases he; rw [i3]; exact hj) hmk
        obtain ⟨-, -, -, -, -, m6, -⟩ := mk_spec (n := .phi j vs) i1 hargs
          (rngOfTy_mem hpv) (by simp [UnOk]) hmk
        rw [ok_pure] at hb; obtain ⟨hsc, hst⟩ := hb
        subst hsc; rw [hst]
        have ht := g.inv.lt m3
        refine ⟨_, rfl, g.inv, i2.trans g.pre, by rw [m6, i3], fun hf => g.fresh (i4 hf),
          (i5.prefix g.pre).bind x t ht (by rw [m4]; exact hpv), i6, i7, i8, fun k p hk hpk => ?_⟩
        intro y t' hy
        simp only [Validate.bind, treeMap_getElem?_insert] at hy
        by_cases hxy : x = y
        · subst hxy; simp at hy; subst hy
          have hpx := hvk k p hk
          have hkl : k < vs.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hk).1
          refine ⟨vs[k], by rw [hpx, List.getElem?_eq_getElem hkl], ht, ?_⟩
          rw [m4, val_prefix E g.pre _ (hvs _ (List.getElem_mem hkl)).1]
          simp only [nodeVal, hpk, List.getElem?_eq_getElem hkl]
        · simp only [hxy, ↓reduceIte] at hy
          exact (i9 k p hk hpk).prefix g.pre (fun z tk hz =>
            (htyc p (List.mem_of_getElem? hk) z tk hz).1) y t' hy
    · rw [ok_pure] at hb; obtain ⟨rfl, rfl⟩ := hb
      exact ⟨sc, rfl, i1, i2, i3, i4, i5, i6, i7, i8, i9⟩) hI0 h2
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := hI2
  -- memory: every path has the world `w`
  have hhd : (paths.map (fun x => x.world)).head! = w := by
    rw [hp0]; exact hw p0 hp0m
  have hws : ((paths.map (fun x => x.world)).all fun x => x == (paths.map (fun x => x.world)).head!) = true := by
    rw [List.all_eq_true]
    intro y hy
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
    rw [beq_iff_eq, hw q hq, hhd]
  rw [if_pos hws] at h
  ok_step h as wv st3 h3
  rw [ok_pure] at h3; obtain ⟨rfl, rfl⟩ := h3
  rw [hfirst, hregs] at h
  ok_step h as rg st4 h4
  rw [show (∅ : Std.TreeMap Nat Reg compare).toList = [] from rfl, List.forIn_nil, ok_pure] at h4
  obtain ⟨rfl, rfl⟩ := h4
  rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
  exact ⟨⟨i1, i2, fun hf => i4 hf, by rw [i3]; exact Nat.le_refl _⟩, i5, rfl, hhd,
    i6, i7, i8, i9⟩

/-! ## Branches -/

mutual
/-- An instruction of the fragment with branches: a straight-line one, or a branch of such. -/
def BrI : Inst → Prop
  | .ite _ t e => BrL t ∧ BrL e
  | .bin .. | .not .. | .zext .. | .trunc .. | .sext .. | .mov .. | .select .. => True
  | .ret _ | .trap _ _ => True
  | _ => False

def BrL : List Inst → Prop
  | [] => True
  | i :: rest => BrI i ∧ BrL rest
end

theorem BrL.append : ∀ {xs ys : List Inst}, BrL xs → BrL ys → BrL (xs ++ ys)
  | [], _, _, h => h
  | _ :: _, _, ⟨h1, h2⟩, h => ⟨h1, BrL.append h2 h⟩

theorem allTy_append {tm : Std.HashMap LocalId VTy} {res : List VTy} :
    ∀ {xs ys : List Inst}, FlowSem.AllTy tm res xs → FlowSem.AllTy tm res ys →
      FlowSem.AllTy tm res (xs ++ ys)
  | [], _, _, h => h
  | i :: xs, ys, h1, h2 => by
    unfold FlowSem.AllTy at h1 ⊢
    exact ⟨h1.1, allTy_append h1.2.1 h2, h1.2.2⟩

theorem writesOf_append : ∀ (xs ys : List Inst), writesOf (xs ++ ys) = writesOf xs ++ writesOf ys
  | [], _ => by simp [writesOf]
  | i :: xs, ys => by simp [writesOf, writesOf_append xs ys]

theorem RO.mapM {α β : Type} {f : α → M β} (hf : ∀ a, RO (f a)) : ∀ (xs : List α), RO (xs.mapM f)
  | [] => RO.pure _
  | x :: xs => by
    rw [List.mapM_cons]
    exact RO.bind (hf x) (fun _ => RO.bind (RO.mapM hf xs) (fun _ => RO.pure _))

theorem RO.showTerm : ∀ (d t : Nat), RO (showTerm d t)
  | 0, t => by unfold Validate.showTerm; exact RO.pure _
  | d + 1, t => by
    unfold Validate.showTerm
    refine RO.bind (RO.node t) (fun nd => ?_)
    have ih := RO.showTerm d
    cases nd <;> simp only
    all_goals
      repeat (first
        | exact RO.pure _
        | refine RO.bind (ih _) (fun _ => ?_)
        | refine RO.bind (RO.mapM ih _) (fun _ => ?_))

theorem note_spec {cfg : Cfg} {st st' : St} {msg : String} {u : Unit} (h : Ok (note msg) cfg st u st') :
    st'.store = st.store ∧ st'.next = st.next ∧ st'.exits = st.exits := by
  unfold note at h; rw [ok_modify] at h; subst h; exact ⟨rfl, rfl, rfl⟩

/-- One instruction changes only the local it writes, never the side's buffers or memory. -/
theorem exec1_frame {cfg : Cfg} {st st' : St} {side : Nat} {s s' : Side} {i : Inst}
    (hsc : ScalarInst i) (h : Ok (exec1 side i s) cfg st s' st') :
    (∀ x, x ∉ writesOfI i → s'.vals[x]? = s.vals[x]?) ∧ s'.regs = s.regs ∧ s'.world = s.world := by
  have bnd : ∀ (d t : Nat) (x : Nat), x ∉ [d] → (Validate.bind s d t).vals[x]? = s.vals[x]? := by
    intro d t x hx
    simp only [Validate.bind, treeMap_getElem?_insert]
    have : d ≠ x := fun he => hx (by simp [he])
    simp [this]
  unfold exec1 at h
  cases i with
  | bin d op w a b =>
    simp only at h
    ok_step h as ta st1 h1; ok_step h as tb st2 h2; ok_step h as p st3 h3
    obtain ⟨t, r⟩ := p
    simp only at h
    ok_step h as s1 st4 h4
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, hv, hr, hw⟩ := bindR_ro h4
    exact ⟨fun x hx => by rw [hv]; exact bnd d t x hx, hr, hw⟩
  | not d w a =>
    simp only at h
    ok_step h as ta st1 h1; ok_step h as p st2 h2
    obtain ⟨t, r⟩ := p
    simp only at h
    ok_step h as s1 st3 h3
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, hv, hr, hw⟩ := bindR_ro h3
    exact ⟨fun x hx => by rw [hv]; exact bnd d t x hx, hr, hw⟩
  | zext d f t a =>
    simp only at h
    ok_step h as ta st1 h1; ok_step h as p st2 h2
    obtain ⟨t', r⟩ := p
    simp only at h
    ok_step h as s1 st3 h3
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, hv, hr, hw⟩ := bindR_ro h3
    exact ⟨fun x hx => by rw [hv]; exact bnd d t' x hx, hr, hw⟩
  | trunc d f t a =>
    simp only at h
    ok_step h as ta st1 h1; ok_step h as p st2 h2
    obtain ⟨t', r⟩ := p
    simp only at h
    ok_step h as s1 st3 h3
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, hv, hr, hw⟩ := bindR_ro h3
    exact ⟨fun x hx => by rw [hv]; exact bnd d t' x hx, hr, hw⟩
  | sext d f t a =>
    simp only at h
    ok_step h as ta st1 h1; ok_step h as p st2 h2
    obtain ⟨t', r⟩ := p
    simp only at h
    ok_step h as s1 st3 h3
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, hv, hr, hw⟩ := bindR_ro h3
    exact ⟨fun x hx => by rw [hv]; exact bnd d t' x hx, hr, hw⟩
  | mov d a =>
    simp only at h
    ok_step h as ta st1 h1
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun x hx => bnd d ta x hx, rfl, rfl⟩
  | select d ty c a b =>
    simp only at h
    ok_step h as tc st1 h1; ok_step h as ta st2 h2; ok_step h as tb st3 h3
    ok_step h as dc st4 h4
    split at h
    · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨fun x hx => bnd d ta x hx, rfl, rfl⟩
    · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨fun x hx => bnd d tb x hx, rfl, rfl⟩
    · ok_step h as u st5 h5
      split at h
      · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨fun x hx => bnd d ta x hx, rfl, rfl⟩
      · ok_step h as ra st6 h6; ok_step h as rb st7 h7; ok_step h as sa st8 h8
        ok_step h as sb st9 h9; ok_step h as t st10 h10; ok_step h as s1 st11 h11
        rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨-, hv, hr, hw⟩ := bindR_ro h11
        exact ⟨fun x hx => by rw [hv]; exact bnd d t x hx, hr, hw⟩
  | _ => exact absurd hsc (by simp [ScalarInst])

/-- The graph grew under a side that did not change. -/
theorem Stepped.grow {E : Env} {tm : Std.HashMap LocalId VTy} {st st1 st2 : St} {s : Side}
    {σ : FlowSem.State} {strict : Bool} {t v : Nat} (h : Stepped E tm st st1 s σ strict)
    (hm : Made E st1 st2 t v) : Stepped E tm st st2 s σ strict :=
  ⟨hm.inv, h.pre.trans hm.pre, h.path.prefix hm.pre, h.rel.prefix hm.pre, h.ty,
    by rw [hm.exits, h.exits], by rw [hm.next, h.next]⟩

/-- A step that changed nothing the relation reads. -/
theorem Stepped.keep {E : Env} {tm : Std.HashMap LocalId VTy} {st st1 st2 : St} {s : Side}
    {σ : FlowSem.State} {strict : Bool} (h : Stepped E tm st st1 s σ strict)
    (hs : st2.store = st1.store) (he : st2.exits = st1.exits) (hn : st2.next = st1.next) :
    Stepped E tm st st2 s σ strict :=
  ⟨by rw [hs]; exact h.inv, by rw [hs]; exact h.pre, by rw [hs]; exact h.path,
    by rw [hs]; exact h.rel, h.ty, by rw [he, h.exits], by rw [hn, h.next]⟩

theorem writes_arm {c : Operand} {t e xs : List Inst} {v : Bool} {x : LocalId}
    (h : x ∈ writesOf ((if v = true then t else e) ++ xs)) : x ∈ writesOf (Inst.ite c t e :: xs) := by
  simp only [writesOf, writesOfI, writesOf_append, List.mem_append] at h ⊢
  cases v <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · rcases h with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · rcases h with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h

/-- Where `advance` stops on the fragment with branches: a return, a trap, a branch it cannot
decide, or the end. -/
def StopB : Option Inst → List Inst → Prop
  | none, rest => rest = []
  | some i, _ => (∃ vs, i = .ret vs) ∨ (∃ r k, i = .trap r k) ∨ (∃ c t e, i = .ite c t e)

theorem brI_cases {i : Inst} (h : BrI i) : ScalarInst i ∨ (∃ vs, i = .ret vs) ∨
    (∃ r k, i = .trap r k) ∨ (∃ c t e, i = .ite c t e ∧ BrL t ∧ BrL e) := by
  cases i <;> simp only [BrI] at h
  all_goals first
    | exact Or.inl trivial
    | exact Or.inr (Or.inl ⟨_, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, h.1, h.2⟩))
    | exact absurd h id

theorem reach_step {i : Inst} {rest : List Inst} {σ σ' : FlowSem.State}
    (hex : ∀ n rest, FlowSem.exec (n + 1) (i :: rest) σ = FlowSem.exec n rest σ') (o : FlowSem.Out) :
    FlowSem.Reach (i :: rest) σ o ↔ FlowSem.Reach rest σ' o := by
  constructor
  · rintro ⟨N, hN, ho⟩
    cases N with
    | zero => simp [FlowSem.exec] at hN; exact absurd hN.symm ho
    | succ N => exact ⟨N, by rw [← hex]; exact hN, ho⟩
  · rintro ⟨N, hN, ho⟩; exact ⟨N + 1, by rw [hex]; exact hN, ho⟩

theorem advanceF_br {E : Env} {cfg : Cfg} {tm : Std.HashMap LocalId VTy} {results : List VTy}
    {strict : Bool} (hlin : ∀ k, cfg.linSites.contains k = false) :
    ∀ (fuel : Nat) {st st' : St} {side : Nat} {xs : List Inst} {s s' : Side}
      {oi : Option Inst} {rest : List Inst} {σ : FlowSem.State},
    BrL xs → FlowSem.AllTy tm results xs →
    Inv E st.store → PathOK E st.store s → SideRel E st.store s σ strict → TyEnv tm σ →
    Ok (advanceF fuel side xs s) cfg st (oi, rest, s') st' →
    ∃ σ', (∀ o, FlowSem.Reach xs σ o ↔ FlowSem.Reach (pushBack oi rest) σ' o) ∧
      Stepped E tm st st' s' σ' strict ∧ s'.regs = s.regs ∧ s'.world = s.world ∧ StopB oi rest ∧
      BrL (pushBack oi rest) ∧ FlowSem.AllTy tm results (pushBack oi rest) ∧
      (∀ x, x ∉ writesOf xs → s'.vals[x]? = s.vals[x]?) ∧
      (∀ x, x ∈ writesOf (pushBack oi rest) → x ∈ writesOf xs) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st st' side xs s s' oi rest σ _ _ _ _ _ _ h
    rw [advanceF.eq_def] at h; exact absurd h not_ok_throw
  | succ fuel ih =>
    intro st st' side xs s s' oi rest σ hbr hty' hinv hp hrel hty h
    cases xs with
    | nil =>
      rw [advanceF.eq_def] at h
      simp only at h
      rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
      exact ⟨σ, fun o => Iff.rfl, Stepped.refl hinv hp hrel hty, rfl, rfl, rfl,
        by simp [pushBack, BrL], by simp [pushBack, FlowSem.AllTy], fun _ _ => rfl, fun _ h => h⟩
    | cons i xs =>
      obtain ⟨hbi, hbr'⟩ := hbr
      unfold FlowSem.AllTy at hty'
      obtain ⟨hti, hty'', htyi⟩ := hty'
      rw [advanceF.eq_def] at h
      simp only at h
      ok_step h as u st1 h1
      obtain ⟨hs1, he1, hn1⟩ := step_spec h1
      have h0 : Stepped E tm st st1 s σ strict := (Stepped.refl hinv hp hrel hty).same hs1 he1 hn1
      have stop_here : ∀ (h : Ok (pure (some i, xs, s)) cfg st1 (oi, rest, s') st'),
          (∃ vs, i = .ret vs) ∨ (∃ r k, i = .trap r k) ∨ (∃ c t e, i = .ite c t e) →
          ∃ σ', (∀ o, FlowSem.Reach (i :: xs) σ o ↔ FlowSem.Reach (pushBack oi rest) σ' o) ∧
            Stepped E tm st st' s' σ' strict ∧ s'.regs = s.regs ∧ s'.world = s.world ∧
            StopB oi rest ∧ BrL (pushBack oi rest) ∧ FlowSem.AllTy tm results (pushBack oi rest) ∧
            (∀ x, x ∉ writesOf (i :: xs) → s'.vals[x]? = s.vals[x]?) ∧
            (∀ x, x ∈ writesOf (pushBack oi rest) → x ∈ writesOf (i :: xs)) := by
        intro h hk
        rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
        simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
        refine ⟨σ, fun o => Iff.rfl, h0, rfl, rfl, hk, ⟨hbi, hbr'⟩, ?_, fun _ _ => rfl, fun _ h => h⟩
        unfold FlowSem.AllTy; exact ⟨hti, hty'', htyi⟩
      rcases brI_cases hbi with hsc | ⟨vs, rfl⟩ | ⟨r, k, rfl⟩ | ⟨c, t, e, rfl, hbt, hbe⟩
      · -- a scalar instruction
        have hloc : isLocal i = true := isLocal_of_scalar hsc
        split at h
        · next c t e => exact absurd rfl (scalar_not_ite hsc (c := c) (t := t) (e := e))
        · next c l => exact absurd rfl (scalar_not_brIf hsc (c := c) (l := l))
        · simp only [hloc, ↓reduceIte] at h
          ok_step h as s1 st2 h2
          have hinv1 : Inv E st1.store := by rw [hs1]; exact hinv
          have hp1 : PathOK E st1.store s := by rw [hs1]; exact hp
          have hrel1 : SideRel E st1.store s σ strict := by rw [hs1]; exact hrel
          obtain ⟨σ1, hex, hst⟩ := exec1_spec hsc hinv1 hp1 hrel1 hty hti h2
          obtain ⟨hfr, hreg, hwor⟩ := exec1_frame hsc h2
          obtain ⟨σ', hre, hst', hr', hw', hstop, hb', ht', hfr', hwr'⟩ :=
            ih hbr' hty'' hst.inv hst.path hst.rel hst.ty h
          refine ⟨σ', fun o => (reach_step hex o).trans (hre o), (h0.trans hst).trans hst',
            by rw [hr', hreg], by rw [hw', hwor], hstop, hb', ht', fun x hx => ?_, fun x hx => ?_⟩
          · simp only [writesOf, List.mem_append, not_or] at hx
            rw [hfr' x hx.2, hfr x hx.1]
          · simp only [writesOf, List.mem_append]; exact Or.inr (hwr' x hx)
      · simp only [isLocal, Bool.false_eq_true, ↓reduceIte] at h
        exact stop_here h (Or.inl ⟨vs, rfl⟩)
      · simp only [isLocal, Bool.false_eq_true, ↓reduceIte] at h
        exact stop_here h (Or.inr (Or.inl ⟨r, k, rfl⟩))
      · -- a branch: followed if this side decides it, else a stop
        simp only at h
        split at h
        · split at h
          · next k hk =>
            ok_step h as cf st1' h1'
            rw [ok_read] at h1'; obtain ⟨hcf, hs1'⟩ := h1'
            rw [hcf, hs1', hlin k] at h
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            ok_step h as ct st2 h2
            obtain ⟨vc, hvc, mc⟩ := use_spec h0.inv h0.rel h2
            have h2s : Stepped E tm st st2 s σ strict := h0.grow mc
            ok_step h as dc st3 h3
            obtain ⟨hs3, hdc⟩ := decideCond_spec mc.inv (h0.path.prefix mc.pre) mc.lt h3
            rw [hs3] at h
            rw [mc.eqv] at hdc
            split at h
            · next v =>
              ok_step h as str st4 h4
              rw [RO.showTerm 3 ct cfg st2 str st4 h4] at h
              ok_step h as u st5 h5
              obtain ⟨hs5, hn5, he5⟩ := note_spec h5
              have h5s : Stepped E tm st st5 s σ strict := h2s.keep hs5 he5 hn5
              have hv : (if v = true then t else e) = (if vc ≠ 0 then t else e) := by
                have := hdc v rfl
                cases v <;> simp at this ⊢ <;> simp [this]
              obtain ⟨σ', hre, hst', hr', hw', hstop, hb', ht', hfr', hwr'⟩ :=
                ih (xs := (if v = true then t else e) ++ xs)
                  (BrL.append (by split <;> assumption) hbr')
                  (allTy_append (by split <;> first | exact htyi.1 | exact htyi.2) hty'')
                  h5s.inv h5s.path h5s.rel h5s.ty h
              refine ⟨σ', fun o => (FlowSem.reach_ite hvc).trans (by rw [← hv]; exact hre o),
                h5s.trans hst', hr', hw', hstop, hb', ht', fun x hx => hfr' x (fun hm => hx (writes_arm hm)),
                fun x hx => writes_arm (hwr' x hx)⟩
            · rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
              simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
              refine ⟨σ, fun o => Iff.rfl, h2s, rfl, rfl, Or.inr (Or.inr ⟨c, t, e, rfl⟩), ⟨⟨hbt, hbe⟩, hbr'⟩, ?_,
                fun _ _ => rfl, fun _ h => h⟩
              unfold FlowSem.AllTy; exact ⟨hti, hty'', htyi⟩
          · ok_step h as ct st2 h2
            obtain ⟨vc, hvc, mc⟩ := use_spec h0.inv h0.rel h2
            have h2s : Stepped E tm st st2 s σ strict := h0.grow mc
            ok_step h as dc st3 h3
            obtain ⟨hs3, hdc⟩ := decideCond_spec mc.inv (h0.path.prefix mc.pre) mc.lt h3
            rw [hs3] at h
            rw [mc.eqv] at hdc
            split at h
            · next v =>
              ok_step h as str st4 h4
              rw [RO.showTerm 3 ct cfg st2 str st4 h4] at h
              ok_step h as u st5 h5
              obtain ⟨hs5, hn5, he5⟩ := note_spec h5
              have h5s : Stepped E tm st st5 s σ strict := h2s.keep hs5 he5 hn5
              have hv : (if v = true then t else e) = (if vc ≠ 0 then t else e) := by
                have := hdc v rfl
                cases v <;> simp at this ⊢ <;> simp [this]
              obtain ⟨σ', hre, hst', hr', hw', hstop, hb', ht', hfr', hwr'⟩ :=
                ih (xs := (if v = true then t else e) ++ xs)
                  (BrL.append (by split <;> assumption) hbr')
                  (allTy_append (by split <;> first | exact htyi.1 | exact htyi.2) hty'')
                  h5s.inv h5s.path h5s.rel h5s.ty h
              refine ⟨σ', fun o => (FlowSem.reach_ite hvc).trans (by rw [← hv]; exact hre o),
                h5s.trans hst', hr', hw', hstop, hb', ht', fun x hx => hfr' x (fun hm => hx (writes_arm hm)),
                fun x hx => writes_arm (hwr' x hx)⟩
            · rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
              simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
              refine ⟨σ, fun o => Iff.rfl, h2s, rfl, rfl, Or.inr (Or.inr ⟨c, t, e, rfl⟩), ⟨⟨hbt, hbe⟩, hbr'⟩, ?_,
                fun _ _ => rfl, fun _ h => h⟩
              unfold FlowSem.AllTy; exact ⟨hti, hty'', htyi⟩
        · ok_step h as ct st2 h2
          obtain ⟨vc, hvc, mc⟩ := use_spec h0.inv h0.rel h2
          have h2s : Stepped E tm st st2 s σ strict := h0.grow mc
          ok_step h as dc st3 h3
          obtain ⟨hs3, hdc⟩ := decideCond_spec mc.inv (h0.path.prefix mc.pre) mc.lt h3
          rw [hs3] at h
          rw [mc.eqv] at hdc
          split at h
          · next v =>
            ok_step h as str st4 h4
            rw [RO.showTerm 3 ct cfg st2 str st4 h4] at h
            ok_step h as u st5 h5
            obtain ⟨hs5, hn5, he5⟩ := note_spec h5
            have h5s : Stepped E tm st st5 s σ strict := h2s.keep hs5 he5 hn5
            have hv : (if v = true then t else e) = (if vc ≠ 0 then t else e) := by
              have := hdc v rfl
              cases v <;> simp at this ⊢ <;> simp [this]
            obtain ⟨σ', hre, hst', hr', hw', hstop, hb', ht', hfr', hwr'⟩ :=
              ih (xs := (if v = true then t else e) ++ xs)
                (BrL.append (by split <;> assumption) hbr')
                (allTy_append (by split <;> first | exact htyi.1 | exact htyi.2) hty'')
                h5s.inv h5s.path h5s.rel h5s.ty h
            refine ⟨σ', fun o => (FlowSem.reach_ite hvc).trans (by rw [← hv]; exact hre o),
              h5s.trans hst', hr', hw', hstop, hb', ht', fun x hx => hfr' x (fun hm => hx (writes_arm hm)),
              fun x hx => writes_arm (hwr' x hx)⟩
          · rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
            simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
            refine ⟨σ, fun o => Iff.rfl, h2s, rfl, rfl, Or.inr (Or.inr ⟨c, t, e, rfl⟩), ⟨⟨hbt, hbe⟩, hbr'⟩, ?_,
              fun _ _ => rfl, fun _ h => h⟩
            unfold FlowSem.AllTy; exact ⟨hti, hty'', htyi⟩

theorem advanceF_ip {E : Env} {cfg : Cfg} {tm : Std.HashMap LocalId VTy} {results : List VTy}
    (hlin : ∀ k, cfg.linSites.contains k = false) :
    ∀ (fuel : Nat) {st st' : St} {side : Nat} {xs : List Inst} {s s' : Side}
      {oi : Option Inst} {rest : List Inst},
    BrL xs → FlowSem.AllTy tm results xs → Inv E st.store → TySide E tm st.store s →
    Ok (advanceF fuel side xs s) cfg st (oi, rest, s') st' →
    Grown E st st' ∧ TySide E tm st'.store s' ∧ s'.regs = s.regs ∧ s'.world = s.world ∧
      StopB oi rest ∧ BrL (pushBack oi rest) ∧ FlowSem.AllTy tm results (pushBack oi rest) ∧
      (∀ x, x ∉ writesOf xs → s'.vals[x]? = s.vals[x]?) ∧
      (∀ x, x ∈ writesOf (pushBack oi rest) → x ∈ writesOf xs) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st st' side xs s s' oi rest _ _ _ _ h
    rw [advanceF.eq_def] at h; exact absurd h not_ok_throw
  | succ fuel ih =>
    intro st st' side xs s s' oi rest hbr hty' hinv hs h
    cases xs with
    | nil =>
      rw [advanceF.eq_def] at h
      simp only at h
      rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
      exact ⟨Grown.refl hinv, hs, rfl, rfl, rfl, by simp [pushBack, BrL],
        by simp [pushBack, FlowSem.AllTy], fun _ _ => rfl, fun _ h => h⟩
    | cons i xs =>
      obtain ⟨hbi, hbr'⟩ := hbr
      unfold FlowSem.AllTy at hty'
      obtain ⟨hti, hty'', htyi⟩ := hty'
      rw [advanceF.eq_def] at h
      simp only at h
      ok_step h as u st1 h1
      obtain ⟨hs1, he1, hn1⟩ := step_spec h1
      have g0 : Grown E st st1 := Grown.same hinv hs1 hn1
      have hs0 : TySide E tm st1.store s := by rw [hs1]; exact hs
      have stop_here : ∀ (h : Ok (pure (some i, xs, s)) cfg st1 (oi, rest, s') st'),
          (∃ vs, i = .ret vs) ∨ (∃ r k, i = .trap r k) ∨ (∃ c t e, i = .ite c t e) →
          Grown E st st' ∧ TySide E tm st'.store s' ∧ s'.regs = s.regs ∧ s'.world = s.world ∧
            StopB oi rest ∧ BrL (pushBack oi rest) ∧ FlowSem.AllTy tm results (pushBack oi rest) ∧
            (∀ x, x ∉ writesOf (i :: xs) → s'.vals[x]? = s.vals[x]?) ∧
            (∀ x, x ∈ writesOf (pushBack oi rest) → x ∈ writesOf (i :: xs)) := by
        intro h hk
        rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
        simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
        refine ⟨g0, hs0, rfl, rfl, hk, ⟨hbi, hbr'⟩, ?_, fun _ _ => rfl, fun _ h => h⟩
        unfold FlowSem.AllTy; exact ⟨hti, hty'', htyi⟩
      rcases brI_cases hbi with hsc | ⟨vs, rfl⟩ | ⟨r, k, rfl⟩ | ⟨c, t, e, rfl, hbt, hbe⟩
      · have hloc : isLocal i = true := isLocal_of_scalar hsc
        split at h
        · next c t e => exact absurd rfl (scalar_not_ite hsc (c := c) (t := t) (e := e))
        · next c l => exact absurd rfl (scalar_not_brIf hsc (c := c) (l := l))
        · simp only [hloc, ↓reduceIte] at h
          ok_step h as s1 st2 h2
          obtain ⟨g2, hs2, hr2⟩ := exec1_ip hsc g0.inv hs0 hti h2
          obtain ⟨hfr, -, hwor⟩ := exec1_frame hsc h2
          obtain ⟨g', hs', hr', hw', hstop, hb', ht', hfr', hwr'⟩ := ih hbr' hty'' g2.inv hs2 h
          refine ⟨(g0.trans g2).trans g', hs', by rw [hr', hr2], by rw [hw', hwor], hstop, hb', ht',
            fun x hx => ?_, fun x hx => ?_⟩
          · simp only [writesOf, List.mem_append, not_or] at hx
            rw [hfr' x hx.2, hfr x hx.1]
          · simp only [writesOf, List.mem_append]; exact Or.inr (hwr' x hx)
      · simp only [isLocal, Bool.false_eq_true, ↓reduceIte] at h
        exact stop_here h (Or.inl ⟨vs, rfl⟩)
      · simp only [isLocal, Bool.false_eq_true, ↓reduceIte] at h
        exact stop_here h (Or.inr (Or.inl ⟨r, k, rfl⟩))
      · simp only at h
        obtain ⟨vw, htc⟩ := hti
        split at h
        · split at h
          · next k hk =>
            ok_step h as cf st1' h1'
            rw [ok_read] at h1'; obtain ⟨hcf, hs1'⟩ := h1'
            rw [hcf, hs1', hlin k] at h
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            ok_step h as ct st2 h2
            obtain ⟨g2, l2, -⟩ := use_ip g0.inv hs0 htc h2
            ok_step h as dc st3 h3
            rw [RO.decideCond s ct cfg st2 dc st3 h3] at h
            split at h
            · next v =>
              ok_step h as str st4 h4
              rw [RO.showTerm 3 ct cfg st2 str st4 h4] at h
              ok_step h as u st5 h5
              obtain ⟨hs5, hn5, -⟩ := note_spec h5
              have g5 : Grown E st st5 := (g0.trans g2).trans (Grown.same g2.inv hs5 hn5)
              obtain ⟨g', hs', hr', hw', hstop, hb', ht', hfr', hwr'⟩ :=
                ih (xs := (if v = true then t else e) ++ xs) (BrL.append (by split <;> assumption) hbr')
                  (allTy_append (by split <;> first | exact htyi.1 | exact htyi.2) hty'') g5.inv
                  (hs.prefix g5.pre) h
              exact ⟨g5.trans g', hs', hr', hw', hstop, hb', ht',
                fun x hx => hfr' x (fun hm => hx (writes_arm hm)), fun x hx => writes_arm (hwr' x hx)⟩
            · rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
              simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
              refine ⟨g0.trans g2, hs0.prefix g2.pre, rfl, rfl, Or.inr (Or.inr ⟨c, t, e, rfl⟩),
                ⟨⟨hbt, hbe⟩, hbr'⟩, ?_, fun _ _ => rfl, fun _ h => h⟩
              unfold FlowSem.AllTy; exact ⟨⟨vw, htc⟩, hty'', htyi⟩
          · ok_step h as ct st2 h2
            obtain ⟨g2, l2, -⟩ := use_ip g0.inv hs0 htc h2
            ok_step h as dc st3 h3
            rw [RO.decideCond s ct cfg st2 dc st3 h3] at h
            split at h
            · next v =>
              ok_step h as str st4 h4
              rw [RO.showTerm 3 ct cfg st2 str st4 h4] at h
              ok_step h as u st5 h5
              obtain ⟨hs5, hn5, -⟩ := note_spec h5
              have g5 : Grown E st st5 := (g0.trans g2).trans (Grown.same g2.inv hs5 hn5)
              obtain ⟨g', hs', hr', hw', hstop, hb', ht', hfr', hwr'⟩ :=
                ih (xs := (if v = true then t else e) ++ xs) (BrL.append (by split <;> assumption) hbr')
                  (allTy_append (by split <;> first | exact htyi.1 | exact htyi.2) hty'') g5.inv
                  (hs.prefix g5.pre) h
              exact ⟨g5.trans g', hs', hr', hw', hstop, hb', ht',
                fun x hx => hfr' x (fun hm => hx (writes_arm hm)), fun x hx => writes_arm (hwr' x hx)⟩
            · rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
              simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
              refine ⟨g0.trans g2, hs0.prefix g2.pre, rfl, rfl, Or.inr (Or.inr ⟨c, t, e, rfl⟩),
                ⟨⟨hbt, hbe⟩, hbr'⟩, ?_, fun _ _ => rfl, fun _ h => h⟩
              unfold FlowSem.AllTy; exact ⟨⟨vw, htc⟩, hty'', htyi⟩
        · ok_step h as ct st2 h2
          obtain ⟨g2, l2, -⟩ := use_ip g0.inv hs0 htc h2
          ok_step h as dc st3 h3
          rw [RO.decideCond s ct cfg st2 dc st3 h3] at h
          split at h
          · next v =>
            ok_step h as str st4 h4
            rw [RO.showTerm 3 ct cfg st2 str st4 h4] at h
            ok_step h as u st5 h5
            obtain ⟨hs5, hn5, -⟩ := note_spec h5
            have g5 : Grown E st st5 := (g0.trans g2).trans (Grown.same g2.inv hs5 hn5)
            obtain ⟨g', hs', hr', hw', hstop, hb', ht', hfr', hwr'⟩ :=
              ih (xs := (if v = true then t else e) ++ xs) (BrL.append (by split <;> assumption) hbr')
                (allTy_append (by split <;> first | exact htyi.1 | exact htyi.2) hty'') g5.inv
                (hs.prefix g5.pre) h
            exact ⟨g5.trans g', hs', hr', hw', hstop, hb', ht',
              fun x hx => hfr' x (fun hm => hx (writes_arm hm)), fun x hx => writes_arm (hwr' x hx)⟩
          · rw [ok_pure] at h; obtain ⟨heq, rfl⟩ := h
            simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl⟩ := heq
            refine ⟨g0.trans g2, hs0.prefix g2.pre, rfl, rfl, Or.inr (Or.inr ⟨c, t, e, rfl⟩),
              ⟨⟨hbt, hbe⟩, hbr'⟩, ?_, fun _ _ => rfl, fun _ h => h⟩
            unfold FlowSem.AllTy; exact ⟨⟨vw, htc⟩, hty'', htyi⟩

theorem eraseStep_keep (paths : List Side) (y x : LocalId) (s : Side) (h : y ≠ x) :
    (eraseStep paths y s).vals[x]? = s.vals[x]? := by
  unfold eraseStep; simp only; split
  · rfl
  · simp only [treeMap_getElem?_erase, h, ↓reduceIte]

theorem foldl_eraseStep_keep (paths : List Side) (x : LocalId) :
    ∀ (ws : List LocalId) (s0 : Side), x ∉ ws →
      (ws.foldl (fun s y => eraseStep paths y s) s0).vals[x]? = s0.vals[x]? := by
  intro ws
  induction ws with
  | nil => intro s0 _; rfl
  | cons y ws ih =>
    intro s0 hx
    simp only [List.foldl_cons]
    simp only [List.mem_cons, not_or] at hx
    rw [ih _ hx.2, eraseStep_keep paths y x s0 (fun he => hx.1 he.symm)]

/-- A local no path of a join writes keeps the binding it had (on every path). -/
theorem joinSide_frame {cfg : Cfg} {st st' : St} {side j : Nat} {base : Side}
    {paths : List Side} {p0 : Side} {rest : List Side} {keys written : List LocalId} {s' : Side}
    (hp0 : paths = p0 :: rest)
    (hunw : ∀ x, x ∉ written → ∀ q ∈ paths, q.vals[x]? = p0.vals[x]?)
    (h : Ok (joinSide side j base paths keys written) cfg st s' st') :
    ∀ x, x ∉ written → s'.vals[x]? = p0.vals[x]? := by
  have hfirst : paths.head! = p0 := by rw [hp0]; rfl
  unfold joinSide at h
  simp only at h
  ok_step h as s1 st1 h1
  obtain ⟨hs1, rfl⟩ := ok_forIn_pure (eraseStep paths) (fun x s cfg st r st' hb => by
      split at hb
      · next hc => rw [ok_pure] at hb; obtain ⟨rfl, rfl⟩ := hb; simp only [eraseStep, hc, ↓reduceIte]; trivial
      · next hc =>
        rw [ok_pure] at hb; obtain ⟨rfl, rfl⟩ := hb; simp only [eraseStep, hc]; trivial) h1
  rw [hs1] at h
  have hk1 : ∀ x, x ∉ written → (written.foldl (fun s x => eraseStep paths x s)
      { vals := paths.head!.vals, regs := base.regs, world := base.world, rng := base.rng,
        truth := base.truth, rel := base.rel }).vals[x]? = p0.vals[x]? := by
    intro x hx; rw [foldl_eraseStep_keep paths x _ _ hx, hfirst]
  generalize written.foldl (fun s x => eraseStep paths x s)
    { vals := paths.head!.vals, regs := base.regs, world := base.world, rng := base.rng,
      truth := base.truth, rel := base.rel } = S1 at hk1 h
  ok_step h as s2 st2 h2
  have hk2 : ∀ x, x ∉ written → s2.vals[x]? = p0.vals[x]? :=
    ok_forIn_inv (fun (sc : Side) (_ : St) => ∀ x, x ∉ written → sc.vals[x]? = p0.vals[x]?)
      (fun y sc stc r stc' hI hb => by
        try simp only at hb
        split at hb
        · next hc =>
          have hcon : ∀ q ∈ paths, q.vals.contains y = true := by simpa using hc
          ok_step hb as vs stc1 hv
          obtain ⟨hs1', hlen, hvk⟩ := mapM_opnd_bound paths hcon hv
          rw [hs1'] at hb
          have hv0 : vs[0]? = p0.vals[y]? := by rw [hvk 0 p0 (by rw [hp0]; rfl)]
          split at hb
          · rw [ok_pure] at hb; obtain ⟨rfl, rfl⟩ := hb
            refine ⟨_, rfl, fun x hx => ?_⟩
            simp only [Validate.bind, treeMap_getElem?_insert]
            by_cases hyx : y = x
            · subst hyx; simp only [↓reduceIte]
              rw [← hv0]; cases vs with
              | nil => simp [hp0] at hlen
              | cons v vs => rfl
            · simp only [hyx, ↓reduceIte]; exact hI x hx
          · next hne =>
            -- every path binds `y` alike unless a path writes it
            have hy : y ∈ written := by
              refine Classical.byContradiction fun hyw => ?_
              apply hne
              simp only [List.all_eq_true, beq_iff_eq]
              intro a ha
              obtain ⟨k, hk⟩ := List.getElem?_of_mem ha
              have hkp : k < paths.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hk).1
              obtain ⟨q, hq⟩ : ∃ q, paths[k]? = some q := ⟨paths[k], by simp [hkp]⟩
              have e1 := hvk k q hq
              rw [hk, hunw y hyw q (List.mem_of_getElem? hq), ← hv0] at e1
              cases vs with
              | nil => simp at ha
              | cons v vs => simp at e1 ⊢; exact e1.symm
            ok_step hb as ty stc2 hty2
            ok_step hb as t stc3 hmk
            rw [ok_pure] at hb; obtain ⟨rfl, rfl⟩ := hb
            refine ⟨_, rfl, fun x hx => ?_⟩
            simp only [Validate.bind, treeMap_getElem?_insert]
            have : y ≠ x := fun he => hx (he ▸ hy)
            simp only [this, ↓reduceIte]; exact hI x hx
        · rw [ok_pure] at hb; obtain ⟨rfl, rfl⟩ := hb
          exact ⟨sc, rfl, hI⟩) hk1 h2
  intro x hx
  split at h
  · ok_step h as wv st3 h3
    ok_step h as rg st4 h4
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    exact hk2 x hx
  · ok_step h as wv st3 h3
    ok_step h as rg st4 h4
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    exact hk2 x hx

theorem fresh_spec {cfg : Cfg} {st st' : St} {j : Nat} (h : Ok fresh cfg st j st') :
    j = st.next ∧ st'.store = st.store ∧ st'.next = st.next + 1 := by
  unfold fresh at h; rw [ok_modifyGet] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩

theorem RO.mutWrites (side : Nat) (xs : List Inst) : RO (mutWrites side xs) := by
  unfold Validate.mutWrites
  exact RO.bind (fun _ _ _ _ h => (ok_read.mp h).2) (fun _ => RO.pure _)

theorem RO.eqTerms (what : String) (xs ys : List Nat) : RO (eqTerms what xs ys) := by
  unfold Validate.eqTerms; split
  · exact RO.pure _
  · exact RO.throw _

theorem RO.worldDiff (a b : Side) (what : String) : RO (worldDiff a b what) := by
  unfold Validate.worldDiff; split
  · exact RO.pure _
  · exact RO.bind (RO.showTerm _ _) (fun _ => RO.bind (RO.showTerm _ _) (fun _ => RO.throw _))

theorem mapM_use_ip {E : Env} {cfg : Cfg} {side : Nat} {s : Side} {tm : Std.HashMap LocalId VTy} :
    ∀ (vs : List Operand) (tys : List VTy) {st st' : St} {ts : List Nat}, Inv E st.store →
    TySide E tm st.store s → vs.length = tys.length → (∀ p ∈ vs.zip tys, FlowSem.OpTy tm p.1 p.2) →
    Ok (vs.mapM (use side s)) cfg st ts st' → Grown E st st'
  | [], _, st, st', ts, hinv, _, _, _, h => by
    rw [List.mapM_nil, ok_pure] at h; obtain ⟨rfl, rfl⟩ := h; exact Grown.refl hinv
  | o :: vs, [], _, _, _, _, _, hl, _, _ => by simp at hl
  | o :: vs, ty :: tys, st, st', ts, hinv, hs, hl, hty, h => by
    rw [List.mapM_cons] at h
    ok_step h as t st1 h1
    obtain ⟨g1, -, -⟩ := use_ip hinv hs (hty (o, ty) (by simp)) h1
    ok_step h as ts' st2 h2
    have g2 := mapM_use_ip vs tys g1.inv (hs.prefix g1.pre) (by simpa using hl)
      (fun p hp => hty p (by simp [hp])) h2
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    exact g1.trans g2

/-- What a walk keeps about a side without a run: its locals hold terms of their types, and it
has no buffers and the memory it started with (the fragment has no memory instructions). -/
def SideOk (E : Env) (tm : Std.HashMap LocalId VTy) (S : Store) (w : Nat) (s : Side) : Prop :=
  TySide E tm S s ∧ s.regs = ∅ ∧ s.world = w

theorem SideOk.prefix {E : Env} {tm : Std.HashMap LocalId VTy} {S S' : Store} {w : Nat} {s : Side}
    (h : SideOk E tm S w s) (hp : Prefix S.nodes S'.nodes) : SideOk E tm S' w s :=
  ⟨h.1.prefix hp, h.2.1, h.2.2⟩

/-- `joinPaths` on the paths of a branch, without a run (the paths agree on what they do not
write). -/
theorem joinPaths_ip {E : Env} {cfg : Cfg} {st st' : St} {pre : Side × Side}
    {paths : List (Side × Side)} {kIn kOut wIn wOut : List LocalId} {r : Option (Side × Side)}
    {tm0 tm1 : Std.HashMap LocalId VTy} {w : Nat}
    (htm0 : cfg.ty[0]! = tm0) (htm1 : cfg.ty[1]! = tm1)
    (hinv : Inv E st.store) (hfr : Fresh st.store st.next)
    (hok : ∀ p ∈ paths, SideOk E tm0 st.store w p.1 ∧ SideOk E tm1 st.store w p.2)
    (hun0 : ∀ x, x ∉ wIn → ∀ p ∈ paths, ∀ q ∈ paths, p.1.vals[x]? = q.1.vals[x]?)
    (hun1 : ∀ x, x ∉ wOut → ∀ p ∈ paths, ∀ q ∈ paths, p.2.vals[x]? = q.2.vals[x]?)
    (h : Ok (joinPaths pre paths kIn kOut wIn wOut) cfg st r st') :
    Grown E st st' ∧ Fresh st'.store st'.next ∧ ∀ a b, r = some (a, b) →
      SideOk E tm0 st'.store w a ∧ SideOk E tm1 st'.store w b ∧
      (∀ x, x ∉ wIn → ∀ p ∈ paths, a.vals[x]? = p.1.vals[x]?) ∧
      (∀ x, x ∉ wOut → ∀ p ∈ paths, b.vals[x]? = p.2.vals[x]?) := by
  unfold joinPaths at h
  split at h
  · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨Grown.refl hinv, hfr, fun _ _ h => by cases h⟩
  · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨Grown.refl hinv, hfr, fun a b hab => ?_⟩
    cases hab
    obtain ⟨h1, h2⟩ := hok _ (List.mem_singleton_self _)
    refine ⟨h1, h2, fun x _ p hp => ?_, fun x _ p hp => ?_⟩ <;>
      (rw [List.mem_singleton] at hp; subst hp; rfl)
  · next hne1 hne2 =>
    obtain ⟨p0, rest, hp0⟩ := List.exists_cons_of_ne_nil (fun he => hne1 he)
    have hp0m : p0 ∈ paths := by rw [hp0]; exact List.mem_cons_self ..
    ok_step h as j st1 h1
    obtain ⟨rfl, hs1, hn1⟩ := fresh_spec h1
    have hinv1 : Inv E st1.store := by rw [hs1]; exact hinv
    have hfr1 : Fresh st1.store st1.next := by rw [hs1, hn1]; exact hfr.mono (Nat.le_succ _)
    have hj : st.next < st1.next := by rw [hn1]; exact Nat.lt_succ_self _
    ok_step h as a st2 h2
    obtain ⟨ga, ta, ra, wa, -, -, -, -⟩ := joinSide_spec (h := h2) (p0 := p0.1)
      (rest := rest.map (·.1)) (by rw [hp0]; rfl) htm0 hinv1 hj hfr1
      (fun q hq => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        have := (hok p hp).1.1; rw [hs1]; exact this)
      (hok p0 hp0m).1.2.1
      (fun q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact (hok p hp).1.2.2)
      (fun x hx q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact hun0 x hx p hp p0 hp0m)
    have fa := joinSide_frame (h := h2) (p0 := p0.1) (rest := rest.map (·.1)) (by rw [hp0]; rfl)
      (fun x hx q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact hun0 x hx p hp p0 hp0m)
    ok_step h as b st3 h3
    obtain ⟨gb, tb, rb, wb, -, -, -, -⟩ := joinSide_spec (h := h3) (p0 := p0.2)
      (rest := rest.map (·.2)) (by rw [hp0]; rfl) htm1 ga.inv (Nat.lt_of_lt_of_le hj ga.next)
      (ga.fresh hfr1)
      (fun q hq => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        have := (hok p hp).2.1
        exact this.prefix (by have := ga.pre; rw [hs1] at this; exact this))
      (hok p0 hp0m).2.2.1
      (fun q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact (hok p hp).2.2.2)
      (fun x hx q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact hun1 x hx p hp p0 hp0m)
    have fb := joinSide_frame (h := h3) (p0 := p0.2) (rest := rest.map (·.2)) (by rw [hp0]; rfl)
      (fun x hx q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact hun1 x hx p hp p0 hp0m)
    rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
    have g1 : Grown E st st1 :=
      ⟨hinv1, by rw [hs1]; exact Prefix.refl _, fun _ => hfr1, by rw [hn1]; exact Nat.le_succ _⟩
    refine ⟨(g1.trans ga).trans gb, gb.fresh (ga.fresh hfr1), fun a' b' hab => ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    exact ⟨⟨ta.prefix gb.pre, ra, wa⟩, ⟨tb, rb, wb⟩,
      fun x hx p hp => by rw [fa x hx, hun0 x hx p0 hp0m p hp],
      fun x hx p hp => by rw [fb x hx, hun1 x hx p0 hp0m p hp]⟩

theorem advance_ip {E : Env} {cfg : Cfg} {tm : Std.HashMap LocalId VTy} {results : List VTy}
    (hlin : ∀ k, cfg.linSites.contains k = false) {st st' : St} {side : Nat} {xs : List Inst}
    {s s' : Side} {oi : Option Inst} {rest : List Inst}
    (hbr : BrL xs) (hty : FlowSem.AllTy tm results xs) (hinv : Inv E st.store)
    (hs : TySide E tm st.store s) (h : Ok (advance side xs s) cfg st (oi, rest, s') st') :
    Grown E st st' ∧ TySide E tm st'.store s' ∧ s'.regs = s.regs ∧ s'.world = s.world ∧
      StopB oi rest ∧ BrL (pushBack oi rest) ∧ FlowSem.AllTy tm results (pushBack oi rest) ∧
      (∀ x, x ∉ writesOf xs → s'.vals[x]? = s.vals[x]?) ∧
      (∀ x, x ∈ writesOf (pushBack oi rest) → x ∈ writesOf xs) := by
  unfold advance at h
  ok_step h as c st1 h1
  rw [ok_read] at h1; obtain ⟨rfl, rfl⟩ := h1
  exact advanceF_ip hlin _ hbr hty hinv hs h

theorem walk_ip {E : Env} {cfg : Cfg} {tm0 tm1 : Std.HashMap LocalId VTy} {results : List VTy}
    {w : Nat} (hlin : ∀ k, cfg.linSites.contains k = false) (htm0 : cfg.ty[0]! = tm0)
    (htm1 : cfg.ty[1]! = tm1) :
    ∀ (fuel : Nat) {st st' : St} {xs ys : List Inst} {a b : Side} {res : Option (Side × Side)},
    BrL xs → BrL ys → FlowSem.AllTy tm0 results xs → FlowSem.AllTy tm1 results ys →
    Inv E st.store → Fresh st.store st.next → SideOk E tm0 st.store w a →
    SideOk E tm1 st.store w b → Ok (walk fuel xs ys a b) cfg st res st' →
    Grown E st st' ∧ Fresh st'.store st'.next ∧ ∀ a' b', res = some (a', b') →
      SideOk E tm0 st'.store w a' ∧ SideOk E tm1 st'.store w b' ∧
      (∀ x, x ∉ writesOf xs → a'.vals[x]? = a.vals[x]?) ∧
      (∀ x, x ∉ writesOf ys → b'.vals[x]? = b.vals[x]?) := by
  intro fuel
  induction fuel with
  | zero => intro st st' xs ys a b res _ _ _ _ _ _ _ _ h; rw [walk.eq_def] at h; exact absurd h not_ok_throw
  | succ fuel ih =>
    intro st st' xs ys a b res hbx hby htx hty hinv hfr ha hb h
    rw [walk.eq_def] at h
    simp only at h
    ok_step h as pa st1 h1
    obtain ⟨ia, xs', a1⟩ := pa
    obtain ⟨g1, ta1, ra1, wa1, hst1, hbx1, htx1, fra1, wra1⟩ := advance_ip hlin hbx htx hinv ha.1 h1
    simp only at h
    ok_step h as pb st2 h2
    obtain ⟨ib, ys', b1⟩ := pb
    obtain ⟨g2, tb1, rb1, wb1, hst2, hby1, hty1, frb1, wrb1⟩ := advance_ip hlin hby hty g1.inv
      (hb.1.prefix g1.pre) h2
    simp only at h
    have g12 := g1.trans g2
    have hfr2 := g12.fresh hfr
    have sa1 : SideOk E tm0 st2.store w a1 := ⟨ta1.prefix g2.pre, by rw [ra1]; exact ha.2.1, by rw [wa1]; exact ha.2.2⟩
    have sb1 : SideOk E tm1 st2.store w b1 := ⟨tb1, by rw [rb1]; exact hb.2.1, by rw [wb1]; exact hb.2.2⟩
    -- the throws of the dispatch: no successful run
    have thrown : ∀ {α β : Type} {x : M α} {e : α → String} {k : Unit → M β} {s0 b' st''},
        ¬ Ok (x >>= fun d => throw (e d) >>= k) cfg s0 b' st'' := by
      intro α β x e k s0 b' st'' hh
      ok_step hh as d st3 h3
      exact not_ok_throw_bind hh
    have thrown2 : ∀ {α γ β : Type} {x : M α} {y : M γ} {e : α → γ → String} {k : Unit → M β}
        {s0 b' st''}, ¬ Ok (x >>= fun d1 => y >>= fun d2 => throw (e d1 d2) >>= k) cfg s0 b' st'' := by
      intro α γ β x y e k s0 b' st'' hh
      ok_step hh as d st3 h3
      ok_step hh as d' st4 h4
      exact not_ok_throw_bind hh
    -- a return on both sides: the checks only read; the operands may add constants
    have rets : ∀ (vs vs' : List Operand) (xs'' ys'' : List Inst),
        FlowSem.AllTy tm0 results (Inst.ret vs :: xs'') → FlowSem.AllTy tm1 results (Inst.ret vs' :: ys'') →
        Ok (do
          let ta ← vs.mapM (use 0 a1)
          noEscape a1 ta "a return"
          noEscape b1 ta "a return"
          let tb ← vs'.mapM (use 1 b1)
          eqTerms "returned values" ta tb
          worldDiff a1 b1 "at a return"
          pure none) cfg st2 res st' →
        Grown E st st' ∧ Fresh st'.store st'.next ∧ ∀ a' b', res = some (a', b') →
          SideOk E tm0 st'.store w a' ∧ SideOk E tm1 st'.store w b' ∧
          (∀ x, x ∉ writesOf xs → a'.vals[x]? = a.vals[x]?) ∧
          (∀ x, x ∉ writesOf ys → b'.vals[x]? = b.vals[x]?) := by
      intro vs vs' xs'' ys'' hta htb hh
      unfold FlowSem.AllTy at hta htb
      obtain ⟨⟨hla, hza⟩, -, -⟩ := hta
      obtain ⟨⟨hlb, hzb⟩, -, -⟩ := htb
      ok_step hh as ta st3 h3
      have g3 := mapM_use_ip vs results g12.inv sa1.1 hla hza h3
      ok_step hh as u st4 h4
      rw [RO.noEscape a1 ta "a return" cfg st3 u st4 h4] at hh
      ok_step hh as u st5 h5
      rw [RO.noEscape b1 ta "a return" cfg st3 u st5 h5] at hh
      ok_step hh as tb st6 h6
      have g6 := mapM_use_ip vs' results g3.inv (sb1.1.prefix g3.pre) hlb hzb h6
      ok_step hh as u st7 h7
      rw [RO.eqTerms _ ta tb cfg st6 u st7 h7] at hh
      ok_step hh as u st8 h8
      rw [RO.worldDiff a1 b1 _ cfg st6 u st8 h8] at hh
      rw [ok_pure] at hh; obtain ⟨rfl, rfl⟩ := hh
      exact ⟨g12.trans (g3.trans g6), (g3.trans g6).fresh hfr2, fun _ _ h => by cases h⟩
    cases ia with
    | none =>
      simp only [StopB] at hst1; subst hst1
      cases ib with
      | none =>
        simp only [StopB] at hst2; subst hst2
        simp only at h
        rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨g12, hfr2, fun a' b' hab => by
          simp only [Option.some.injEq, Prod.mk.injEq] at hab; obtain ⟨rfl, rfl⟩ := hab
          exact ⟨sa1, sb1, fra1, frb1⟩⟩
      | some j =>
        rcases hst2 with ⟨vs, rfl⟩ | ⟨r, k, rfl⟩ | ⟨c, t, e, rfl⟩ <;> simp only at h <;>
          exact absurd h thrown
    | some i =>
      rcases hst1 with ⟨vs, rfl⟩ | ⟨r, k, rfl⟩ | ⟨c, t, e, rfl⟩
      · simp only [guardSite?] at h
        cases ib with
        | none => (try simp only at h); exact absurd h thrown
        | some j =>
          rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ <;> (try simp only at h)
          · exact rets vs vs' xs' ys' htx1 hty1 h
          · exact absurd h thrown2
          · exact absurd h thrown2
      · simp only [guardSite?] at h
        cases ib with
        | none => (try simp only at h); exact absurd h thrown
        | some j =>
          rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ <;> (try simp only at h)
          · exact absurd h thrown2
          · split at h
            · split at h
              · rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
                exact ⟨g12, hfr2, fun _ _ h => by cases h⟩
              · exact absurd h not_ok_throw_bind
            · exact absurd h not_ok_throw_bind
          · exact absurd h thrown2
      · simp only at h
        split at h
        · next k hk =>
          ok_step h as cf st3' h3'
          rw [ok_read] at h3'; obtain ⟨hcf, hs3'⟩ := h3'
          rw [hcf, hs3', hlin k] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases ib with
          | none => (try simp only at h); exact absurd h thrown
          | some j =>
            rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ <;> (try simp only at h)
            · exact absurd h thrown2
            · exact absurd h thrown2
            · try simp only at h
              unfold FlowSem.AllTy at htx1 hty1
              obtain ⟨⟨vw, htc⟩, htx', htt, hte⟩ := htx1
              obtain ⟨⟨vw', htc'⟩, hty', htt', hte'⟩ := hty1
              obtain ⟨⟨hbt, hbe⟩, hbx'⟩ := hbx1
              obtain ⟨⟨hbt', hbe'⟩, hby'⟩ := hby1
              ok_step h as ca st3 h3
              obtain ⟨g3, l3, -⟩ := use_ip g12.inv sa1.1 htc h3
              ok_step h as cb st4 h4
              obtain ⟨g4, l4, -⟩ := use_ip g3.inv (sb1.1.prefix g3.pre) htc' h4
              have g34 := g3.trans g4
              have l3' : ca < st4.store.nodes.size := Nat.lt_of_lt_of_le l3 g4.pre.1
              have hfr4 := g34.fresh hfr2
              split at h
              · ok_step h as aT st5 h5
                obtain ⟨hs5, hv5, hr5, hw5, -⟩ := assumeCond_spec g4.inv l3' h5
                rw [hs5] at h
                ok_step h as bt st6 h6
                obtain ⟨hs6, hv6, hr6, hw6, -⟩ := assumeCond_spec g4.inv l3' h6
                rw [hs6] at h
                have sat : SideOk E tm0 st4.store w aT := ⟨fun x t' hx => by rw [hv5] at hx; exact (sa1.1.prefix g34.pre) x t' hx,
                  by rw [hr5]; exact sa1.2.1, by rw [hw5]; exact sa1.2.2⟩
                have sbt : SideOk E tm1 st4.store w bt := ⟨fun x t' hx => by rw [hv6] at hx; exact (sb1.1.prefix g34.pre) x t' hx,
                  by rw [hr6]; exact sb1.2.1, by rw [hw6]; exact sb1.2.2⟩
                ok_step h as pt st7 h7
                obtain ⟨g7, hfr7, hpt⟩ := ih hbt hbt' htt htt' g4.inv hfr4 sat sbt h7
                ok_step h as ae st8 h8
                obtain ⟨hs8, hv8, hr8, hw8, -⟩ := assumeCond_spec g7.inv (Nat.lt_of_lt_of_le l3' g7.pre.1) h8
                rw [hs8] at h
                ok_step h as be st9 h9
                obtain ⟨hs9, hv9, hr9, hw9, -⟩ := assumeCond_spec g7.inv (Nat.lt_of_lt_of_le l3' g7.pre.1) h9
                rw [hs9] at h
                have sae : SideOk E tm0 st7.store w ae := ⟨fun x t' hx => by rw [hv8] at hx; exact (sa1.1.prefix (g34.trans g7).pre) x t' hx,
                  by rw [hr8]; exact sa1.2.1, by rw [hw8]; exact sa1.2.2⟩
                have sbe : SideOk E tm1 st7.store w be := ⟨fun x t' hx => by rw [hv9] at hx; exact (sb1.1.prefix (g34.trans g7).pre) x t' hx,
                  by rw [hr9]; exact sb1.2.1, by rw [hw9]; exact sb1.2.2⟩
                ok_step h as pe st10 h10
                obtain ⟨g10, hfr10, hpe⟩ := ih hbe hbe' hte hte' g7.inv hfr7 sae sbe h10
                ok_step h as kIn st11 h11
                rw [RO.mutWrites 0 _ cfg st10 kIn st11 h11] at h
                ok_step h as kOut st12 h12
                rw [RO.mutWrites 1 _ cfg st10 kOut st12 h12] at h
                ok_step h as jr st13 h13
                -- the paths that fall through, each from the branch's state
                have hpaths : ∀ p ∈ [pt, pe].filterMap id, (SideOk E tm0 st10.store w p.1 ∧ SideOk E tm1 st10.store w p.2) ∧
                    (∀ x, x ∉ writesOf (t ++ e) → p.1.vals[x]? = a1.vals[x]?) ∧
                    (∀ x, x ∉ writesOf (t' ++ e') → p.2.vals[x]? = b1.vals[x]?) := by
                  intro p hp
                  simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id] at hp
                  obtain ⟨q, hq, hqp⟩ := hp
                  rcases hq with rfl | rfl
                  · obtain ⟨sa, sb, fa, fb⟩ := hpt p.1 p.2 hqp
                    refine ⟨⟨sa.prefix g10.pre, sb.prefix g10.pre⟩, fun x hx => ?_, fun x hx => ?_⟩
                    · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fa x hx.1, hv5]
                    · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fb x hx.1, hv6]
                  · obtain ⟨sa, sb, fa, fb⟩ := hpe p.1 p.2 hqp
                    refine ⟨⟨sa, sb⟩, fun x hx => ?_, fun x hx => ?_⟩
                    · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fa x hx.2, hv8]
                    · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fb x hx.2, hv9]
                obtain ⟨g13, hfr13, hjr⟩ := joinPaths_ip htm0 htm1 g10.inv hfr10
                  (fun p hp => (hpaths p hp).1)
                  (fun x hx p hp q hq => by rw [(hpaths p hp).2.1 x hx, (hpaths q hq).2.1 x hx])
                  (fun x hx p hp q hq => by rw [(hpaths p hp).2.2 x hx, (hpaths q hq).2.2 x hx]) h13
                have gall : Grown E st st13 := (((g12.trans g34).trans g7).trans g10).trans g13
                rcases jr with _ | ⟨a2, b2⟩
                · simp only at h
                  rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
                  exact ⟨gall, hfr13, fun _ _ h => by cases h⟩
                · simp only at h
                  obtain ⟨sa2, sb2, fa2, fb2⟩ := hjr a2 b2 rfl
                  obtain ⟨g', hfr', hres⟩ := ih hbx' hby' htx' hty' g13.inv hfr13 sa2 sb2 h
                  refine ⟨gall.trans g', hfr', fun a' b' hab => ?_⟩
                  obtain ⟨sa', sb', fa', fb'⟩ := hres a' b' hab
                  -- some path fell through
                  obtain ⟨p, hp⟩ : ∃ p, p ∈ [pt, pe].filterMap id := by
                    cases hq : [pt, pe].filterMap id with
                    | nil =>
                      unfold joinPaths at h13; rw [hq] at h13; simp only at h13
                      rw [ok_pure] at h13; cases h13.1
                    | cons p ps => exact ⟨p, by simp⟩
                  refine ⟨sa', sb', fun x hx => ?_, fun x hx => ?_⟩
                  · have hx' : x ∉ writesOf (Inst.ite c t e :: xs') := fun hm => hx (wra1 x hm)
                    simp only [writesOf, writesOfI, List.mem_append, not_or] at hx'
                    have hte : x ∉ writesOf (t ++ e) := by rw [writesOf_append, List.mem_append]; exact fun hh => hh.elim hx'.1.1 hx'.1.2
                    rw [fa' x hx'.2, fa2 x hte p hp, (hpaths p hp).2.1 x hte, fra1 x hx]
                  · have hx' : x ∉ writesOf (Inst.ite c' t' e' :: ys') := fun hm => hx (wrb1 x hm)
                    simp only [writesOf, writesOfI, List.mem_append, not_or] at hx'
                    have hte : x ∉ writesOf (t' ++ e') := by rw [writesOf_append, List.mem_append]; exact fun hh => hh.elim hx'.1.1 hx'.1.2
                    rw [fb' x hx'.2, fb2 x hte p hp, (hpaths p hp).2.2 x hte, frb1 x hx]
              · exact absurd h thrown2
        · cases ib with
          | none => (try simp only at h); exact absurd h thrown
          | some j =>
            rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ <;> (try simp only at h)
            · exact absurd h thrown2
            · exact absurd h thrown2
            · try simp only at h
              unfold FlowSem.AllTy at htx1 hty1
              obtain ⟨⟨vw, htc⟩, htx', htt, hte⟩ := htx1
              obtain ⟨⟨vw', htc'⟩, hty', htt', hte'⟩ := hty1
              obtain ⟨⟨hbt, hbe⟩, hbx'⟩ := hbx1
              obtain ⟨⟨hbt', hbe'⟩, hby'⟩ := hby1
              ok_step h as ca st3 h3
              obtain ⟨g3, l3, -⟩ := use_ip g12.inv sa1.1 htc h3
              ok_step h as cb st4 h4
              obtain ⟨g4, l4, -⟩ := use_ip g3.inv (sb1.1.prefix g3.pre) htc' h4
              have g34 := g3.trans g4
              have l3' : ca < st4.store.nodes.size := Nat.lt_of_lt_of_le l3 g4.pre.1
              have hfr4 := g34.fresh hfr2
              split at h
              · ok_step h as aT st5 h5
                obtain ⟨hs5, hv5, hr5, hw5, -⟩ := assumeCond_spec g4.inv l3' h5
                rw [hs5] at h
                ok_step h as bt st6 h6
                obtain ⟨hs6, hv6, hr6, hw6, -⟩ := assumeCond_spec g4.inv l3' h6
                rw [hs6] at h
                have sat : SideOk E tm0 st4.store w aT := ⟨fun x t' hx => by rw [hv5] at hx; exact (sa1.1.prefix g34.pre) x t' hx,
                  by rw [hr5]; exact sa1.2.1, by rw [hw5]; exact sa1.2.2⟩
                have sbt : SideOk E tm1 st4.store w bt := ⟨fun x t' hx => by rw [hv6] at hx; exact (sb1.1.prefix g34.pre) x t' hx,
                  by rw [hr6]; exact sb1.2.1, by rw [hw6]; exact sb1.2.2⟩
                ok_step h as pt st7 h7
                obtain ⟨g7, hfr7, hpt⟩ := ih hbt hbt' htt htt' g4.inv hfr4 sat sbt h7
                ok_step h as ae st8 h8
                obtain ⟨hs8, hv8, hr8, hw8, -⟩ := assumeCond_spec g7.inv (Nat.lt_of_lt_of_le l3' g7.pre.1) h8
                rw [hs8] at h
                ok_step h as be st9 h9
                obtain ⟨hs9, hv9, hr9, hw9, -⟩ := assumeCond_spec g7.inv (Nat.lt_of_lt_of_le l3' g7.pre.1) h9
                rw [hs9] at h
                have sae : SideOk E tm0 st7.store w ae := ⟨fun x t' hx => by rw [hv8] at hx; exact (sa1.1.prefix (g34.trans g7).pre) x t' hx,
                  by rw [hr8]; exact sa1.2.1, by rw [hw8]; exact sa1.2.2⟩
                have sbe : SideOk E tm1 st7.store w be := ⟨fun x t' hx => by rw [hv9] at hx; exact (sb1.1.prefix (g34.trans g7).pre) x t' hx,
                  by rw [hr9]; exact sb1.2.1, by rw [hw9]; exact sb1.2.2⟩
                ok_step h as pe st10 h10
                obtain ⟨g10, hfr10, hpe⟩ := ih hbe hbe' hte hte' g7.inv hfr7 sae sbe h10
                ok_step h as kIn st11 h11
                rw [RO.mutWrites 0 _ cfg st10 kIn st11 h11] at h
                ok_step h as kOut st12 h12
                rw [RO.mutWrites 1 _ cfg st10 kOut st12 h12] at h
                ok_step h as jr st13 h13
                -- the paths that fall through, each from the branch's state
                have hpaths : ∀ p ∈ [pt, pe].filterMap id, (SideOk E tm0 st10.store w p.1 ∧ SideOk E tm1 st10.store w p.2) ∧
                    (∀ x, x ∉ writesOf (t ++ e) → p.1.vals[x]? = a1.vals[x]?) ∧
                    (∀ x, x ∉ writesOf (t' ++ e') → p.2.vals[x]? = b1.vals[x]?) := by
                  intro p hp
                  simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id] at hp
                  obtain ⟨q, hq, hqp⟩ := hp
                  rcases hq with rfl | rfl
                  · obtain ⟨sa, sb, fa, fb⟩ := hpt p.1 p.2 hqp
                    refine ⟨⟨sa.prefix g10.pre, sb.prefix g10.pre⟩, fun x hx => ?_, fun x hx => ?_⟩
                    · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fa x hx.1, hv5]
                    · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fb x hx.1, hv6]
                  · obtain ⟨sa, sb, fa, fb⟩ := hpe p.1 p.2 hqp
                    refine ⟨⟨sa, sb⟩, fun x hx => ?_, fun x hx => ?_⟩
                    · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fa x hx.2, hv8]
                    · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fb x hx.2, hv9]
                obtain ⟨g13, hfr13, hjr⟩ := joinPaths_ip htm0 htm1 g10.inv hfr10
                  (fun p hp => (hpaths p hp).1)
                  (fun x hx p hp q hq => by rw [(hpaths p hp).2.1 x hx, (hpaths q hq).2.1 x hx])
                  (fun x hx p hp q hq => by rw [(hpaths p hp).2.2 x hx, (hpaths q hq).2.2 x hx]) h13
                have gall : Grown E st st13 := (((g12.trans g34).trans g7).trans g10).trans g13
                rcases jr with _ | ⟨a2, b2⟩
                · simp only at h
                  rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
                  exact ⟨gall, hfr13, fun _ _ h => by cases h⟩
                · simp only at h
                  obtain ⟨sa2, sb2, fa2, fb2⟩ := hjr a2 b2 rfl
                  obtain ⟨g', hfr', hres⟩ := ih hbx' hby' htx' hty' g13.inv hfr13 sa2 sb2 h
                  refine ⟨gall.trans g', hfr', fun a' b' hab => ?_⟩
                  obtain ⟨sa', sb', fa', fb'⟩ := hres a' b' hab
                  -- some path fell through
                  obtain ⟨p, hp⟩ : ∃ p, p ∈ [pt, pe].filterMap id := by
                    cases hq : [pt, pe].filterMap id with
                    | nil =>
                      unfold joinPaths at h13; rw [hq] at h13; simp only at h13
                      rw [ok_pure] at h13; cases h13.1
                    | cons p ps => exact ⟨p, by simp⟩
                  refine ⟨sa', sb', fun x hx => ?_, fun x hx => ?_⟩
                  · have hx' : x ∉ writesOf (Inst.ite c t e :: xs') := fun hm => hx (wra1 x hm)
                    simp only [writesOf, writesOfI, List.mem_append, not_or] at hx'
                    have hte : x ∉ writesOf (t ++ e) := by rw [writesOf_append, List.mem_append]; exact fun hh => hh.elim hx'.1.1 hx'.1.2
                    rw [fa' x hx'.2, fa2 x hte p hp, (hpaths p hp).2.1 x hte, fra1 x hx]
                  · have hx' : x ∉ writesOf (Inst.ite c' t' e' :: ys') := fun hm => hx (wrb1 x hm)
                    simp only [writesOf, writesOfI, List.mem_append, not_or] at hx'
                    have hte : x ∉ writesOf (t' ++ e') := by rw [writesOf_append, List.mem_append]; exact fun hh => hh.elim hx'.1.1 hx'.1.2
                    rw [fb' x hx'.2, fb2 x hte p hp, (hpaths p hp).2.2 x hte, frb1 x hx]
              · exact absurd h thrown2

theorem TySide.congr {E E' : Env} {tm : Std.HashMap LocalId VTy} {S : Store} {s : Side}
    (h : TySide E tm S s) (he : ∀ i, val E' S.nodes i = val E S.nodes i) : TySide E' tm S s :=
  fun x t hx => by obtain ⟨h1, h2⟩ := h x t hx; exact ⟨h1, by rw [he]; exact h2⟩

/-- `E'` gives the nodes of `S` the values `E` does. -/
def Agrees (E E' : Env) (S : Store) : Prop := ∀ i, val E' S.nodes i = val E S.nodes i

theorem Agrees.prefix {E E' : Env} {S S' : Store} (h : Agrees E E' S') (hp : Prefix S.nodes S'.nodes) :
    Agrees E E' S := fun i => by
  rcases Nat.lt_or_ge i S.nodes.size with hi | hi
  · rw [← val_prefix E' hp i hi, ← val_prefix E hp i hi]; exact h i
  · -- beyond the graph both are 0
    have hn : S.nodes[i]? = none := Array.getElem?_eq_none hi
    rw [val, val, hn]

theorem Agrees.trans {E E1 E2 : Env} {S : Store} (h1 : Agrees E E1 S) (h2 : Agrees E1 E2 S) :
    Agrees E E2 S := fun i => (h2 i).trans (h1 i)

/-- The input's run of a branch's list: the arm its condition picks, then the rest. -/
theorem reach_ite_split {c : Operand} {t e rest : List Inst} {σ : FlowSem.State} {v : Nat}
    {o : FlowSem.Out} (hc : FlowSem.opnd σ c = some v) (h : FlowSem.Reach (Inst.ite c t e :: rest) σ o) :
    ∃ r, FlowSem.Reach (if v ≠ 0 then t else e) σ r ∧
      ((∃ σ', r = .next σ' ∧ FlowSem.Reach rest σ' o) ∨ (FlowSem.Stops r ∧ r = o)) :=
  FlowSem.reach_append.mp ((FlowSem.reach_ite hc).mp h)

theorem reach_ite_join {c : Operand} {t e rest : List Inst} {σ : FlowSem.State} {v : Nat}
    {o : FlowSem.Out} (hc : FlowSem.opnd σ c = some v) (r : FlowSem.Out)
    (hr : FlowSem.Reach (if v ≠ 0 then t else e) σ r)
    (h : (∃ σ', r = .next σ' ∧ FlowSem.Reach rest σ' o) ∨ (FlowSem.Stops r ∧ r = o)) :
    FlowSem.Reach (Inst.ite c t e :: rest) σ o :=
  (FlowSem.reach_ite hc).mpr (FlowSem.reach_append.mpr ⟨r, hr, h⟩)

theorem outMatch_stops {o o' : FlowSem.Out} (h : OutMatch o o') (hs : FlowSem.Stops o) : FlowSem.Stops o' := by
  cases o <;> cases o' <;> simp_all [OutMatch, FlowSem.Stops]

theorem reach_nil {σ : FlowSem.State} {o : FlowSem.Out} (h : FlowSem.Reach [] σ o) : o = .next σ := by
  obtain ⟨N, hN, ho⟩ := h
  cases N with
  | zero => simp [FlowSem.exec] at hN; exact absurd hN.symm ho
  | succ N => simp [FlowSem.exec] at hN; exact hN.symm

theorem reach_nil' (σ : FlowSem.State) : FlowSem.Reach [] σ (.next σ) := ⟨1, rfl, by simp⟩

theorem reach_ret {vs : List Operand} {rest : List Inst} {σ : FlowSem.State} {o : FlowSem.Out} :
    FlowSem.Reach (Inst.ret vs :: rest) σ o ↔
      ∃ vals, vs.mapM (FlowSem.opnd σ) = some vals ∧ o = .ret vals σ := by
  constructor
  · rintro ⟨N, hN, ho⟩
    cases N with
    | zero => simp [FlowSem.exec] at hN; exact absurd hN.symm ho
    | succ N =>
      simp only [FlowSem.exec] at hN
      cases hv : vs.mapM (FlowSem.opnd σ) with
      | none => rw [hv] at hN; exact absurd hN.symm ho
      | some vals => rw [hv] at hN; exact ⟨vals, rfl, hN.symm⟩
  · rintro ⟨vals, hv, rfl⟩
    exact ⟨1, by simp [FlowSem.exec, hv], by simp⟩

theorem reach_trap {r : TrapReason} {k : Nat} {rest : List Inst} {σ : FlowSem.State} {o : FlowSem.Out} :
    FlowSem.Reach (Inst.trap r k :: rest) σ o ↔ o = .trap r σ := by
  constructor
  · rintro ⟨N, hN, ho⟩
    cases N with
    | zero => simp [FlowSem.exec] at hN; exact absurd hN.symm ho
    | succ N => simp only [FlowSem.exec] at hN; exact hN.symm
  · rintro rfl; exact ⟨1, rfl, by simp⟩

theorem advance_br {E : Env} {cfg : Cfg} {tm : Std.HashMap LocalId VTy} {results : List VTy}
    {strict : Bool} (hlin : ∀ k, cfg.linSites.contains k = false) {st st' : St} {side : Nat}
    {xs : List Inst} {s s' : Side} {oi : Option Inst} {rest : List Inst} {σ : FlowSem.State}
    (hbr : BrL xs) (hty' : FlowSem.AllTy tm results xs) (hinv : Inv E st.store)
    (hp : PathOK E st.store s) (hrel : SideRel E st.store s σ strict) (hty : TyEnv tm σ)
    (h : Ok (advance side xs s) cfg st (oi, rest, s') st') :
    ∃ σ', (∀ o, FlowSem.Reach xs σ o ↔ FlowSem.Reach (pushBack oi rest) σ' o) ∧
      Stepped E tm st st' s' σ' strict ∧ s'.regs = s.regs ∧ s'.world = s.world ∧ StopB oi rest ∧
      BrL (pushBack oi rest) ∧ FlowSem.AllTy tm results (pushBack oi rest) := by
  unfold advance at h
  ok_step h as c st1 h1
  rw [ok_read] at h1; obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨σ', h1, h2, h3, h4, h5, h6, h7, -⟩ := advanceF_br hlin _ hbr hty' hinv hp hrel hty h
  exact ⟨σ', h1, h2, h3, h4, h5, h6, h7⟩

/-- The relation a walk leaves between the two sides and their runs when both fall through. -/
structure After (E : Env) (tm0 tm1 : Std.HashMap LocalId VTy) (S : Store) (w : Nat)
    (a b : Side) (σ1 σ2 : FlowSem.State) (strict : Bool) : Prop where
  pa : PathOK E S a
  pb : PathOK E S b
  ra : SideRel E S a σ1 strict
  rb : SideRel E S b σ2 strict
  ta : TyEnv tm0 σ1
  tb : TyEnv tm1 σ2
  ga : a.regs = ∅
  gb : b.regs = ∅
  wa : a.world = w
  wb : b.world = w

theorem SideRel.of_joined {E : Env} {S : Store} {p s : Side} {σ : FlowSem.State}
    (hj : JoinedAs E S p s) (hp : SideRel E S p σ false) : SideRel E S s σ false where
  vals x t hx := by
    obtain ⟨tk, h1, h2, h3⟩ := hj x t hx
    exact ⟨h2, by rw [h3]; exact (hp.vals x tk h1).2⟩
  unb h := by cases h

theorem PathOK.of_fields {E : Env} {S : Store} {s s' : Side} (h : PathOK E S s)
    (h1 : s'.rng = s.rng) (h2 : s'.truth = s.truth) (h3 : s'.rel = s.rel) : PathOK E S s' where
  rng t r ht := h.rng t r (by rw [← h1]; exact ht)
  truth t v ht := h.truth t v (by rw [← h2]; exact ht)
  rel a p hm := h.rel a p (by simp only [facts] at hm ⊢; rw [← h3]; exact hm)

theorem Agrees.setPick {E : Env} {S : Store} {n : Nat} (hf : Fresh S n) (k : Nat) :
    Agrees E (E.setPick n k) S := hf.setPick E k

theorem Agrees.refl (E : Env) (S : Store) : Agrees E E S := fun _ => rfl

theorem SideRel.of_vals {E : Env} {S : Store} {s s' : Side} {σ : FlowSem.State}
    (h : SideRel E S s σ false) (hv : s'.vals = s.vals) : SideRel E S s' σ false :=
  ⟨fun x t hx => h.vals x t (by rw [← hv]; exact hx), fun h => by cases h⟩

theorem TySide.of_vals {E : Env} {tm : Std.HashMap LocalId VTy} {S : Store} {s s' : Side}
    (h : TySide E tm S s) (hv : s'.vals = s.vals) : TySide E tm S s' :=
  fun x t hx => h x t (by rw [← hv]; exact hx)

/-- The join of a branch on the path the run took (at index `k` of the paths): with the
join's choice set to `k`, the joined sides describe the run. -/
theorem join_live {E1 : Env} {cfg : Cfg} {st st' : St} {a1 b1 : Side}
    {paths : List (Side × Side)} {kIn kOut wIn wOut : List LocalId} {a2 b2 : Side}
    {tm0 tm1 : Std.HashMap LocalId VTy} {w : Nat} {k : Nat} {aL bL : Side} {σ1 σ2 : FlowSem.State}
    (htm0 : cfg.ty[0]! = tm0) (htm1 : cfg.ty[1]! = tm1)
    (hinv : Inv E1 st.store) (hfr : Fresh st.store st.next)
    (hk : paths[k]? = some (aL, bL))
    (hok : ∀ p ∈ paths, SideOk E1 tm0 st.store w p.1 ∧ SideOk E1 tm1 st.store w p.2)
    (hun0 : ∀ x, x ∉ wIn → ∀ p ∈ paths, ∀ q ∈ paths, p.1.vals[x]? = q.1.vals[x]?)
    (hun1 : ∀ x, x ∉ wOut → ∀ p ∈ paths, ∀ q ∈ paths, p.2.vals[x]? = q.2.vals[x]?)
    (hra : SideRel E1 st.store aL σ1 false) (hrb : SideRel E1 st.store bL σ2 false)
    (hta : TyEnv tm0 σ1) (htb : TyEnv tm1 σ2)
    (hpL : PathOK E1 st.store aL) (hpR : PathOK E1 st.store bL)
    (hpa : PathOK E1 st.store a1) (hpb : PathOK E1 st.store b1)
    (h : Ok (joinPaths (a1, b1) paths kIn kOut wIn wOut) cfg st (some (a2, b2)) st') :
    ∃ E2, Agrees E1 E2 st.store ∧ Inv E2 st'.store ∧ Fresh st'.store st'.next ∧
      After E2 tm0 tm1 st'.store w a2 b2 σ1 σ2 false := by
  have hLm : (aL, bL) ∈ paths := List.mem_of_getElem? hk
  unfold joinPaths at h
  split at h
  · rw [ok_pure] at h; cases h.1
  · rw [ok_pure] at h; obtain ⟨hab, rfl⟩ := h
    simp only [Option.some.injEq] at hab
    rename_i p
    have : p = (aL, bL) := by simpa using List.mem_singleton.mp hLm |>.symm
    subst this
    simp only [Prod.mk.injEq] at hab; obtain ⟨rfl, rfl⟩ := hab
    obtain ⟨⟨-, ga, wa⟩, ⟨-, gb, wb⟩⟩ := hok _ hLm
    exact ⟨E1, Agrees.refl _ _, hinv, hfr, ⟨hpL, hpR, hra, hrb, hta, htb, ga, gb, wa, wb⟩⟩
  · next hne1 hne2 =>
    obtain ⟨p0, rest, hp0⟩ := List.exists_cons_of_ne_nil (fun he => hne1 he)
    have hp0m : p0 ∈ paths := by rw [hp0]; exact List.mem_cons_self ..
    ok_step h as j st1 h1
    obtain ⟨rfl, hs1, hn1⟩ := fresh_spec h1
    -- the run took path `k` at this join
    let E2 := E1.setPick st.next k
    have hag : Agrees E1 E2 st.store := Agrees.setPick hfr k
    have hinv2 : Inv E2 st1.store := by rw [hs1]; exact hinv.congr hag
    have hfr1 : Fresh st1.store st1.next := by rw [hs1, hn1]; exact hfr.mono (Nat.le_succ _)
    have hj : st.next < st1.next := by rw [hn1]; exact Nat.lt_succ_self _
    have hok2 : ∀ p ∈ paths, SideOk E2 tm0 st1.store w p.1 ∧ SideOk E2 tm1 st1.store w p.2 := by
      intro p hp; rw [hs1]
      obtain ⟨⟨t1, g1, w1⟩, ⟨t2, g2, w2⟩⟩ := hok p hp
      exact ⟨⟨t1.congr hag, g1, w1⟩, ⟨t2.congr hag, g2, w2⟩⟩
    ok_step h as a st2 h2
    obtain ⟨ga, ta, rega, wora, rnga, trua, rela, jla⟩ := joinSide_spec (h := h2) (p0 := p0.1)
      (rest := rest.map (·.1)) (by rw [hp0]; rfl) htm0 hinv2 hj hfr1
      (fun q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact (hok2 p hp).1.1)
      (hok2 p0 hp0m).1.2.1
      (fun q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact (hok2 p hp).1.2.2)
      (fun x hx q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact hun0 x hx p hp p0 hp0m)
    ok_step h as b st3 h3
    obtain ⟨gb, tb, regb, worb, rngb, trub, relb, jlb⟩ := joinSide_spec (h := h3) (p0 := p0.2)
      (rest := rest.map (·.2)) (by rw [hp0]; rfl) htm1 ga.inv (Nat.lt_of_lt_of_le hj ga.next)
      (ga.fresh hfr1)
      (fun q hq => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        exact (hok2 p hp).2.1.prefix ga.pre)
      (hok2 p0 hp0m).2.2.1
      (fun q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact (hok2 p hp).2.2.2)
      (fun x hx q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact hun1 x hx p hp p0 hp0m)
    rw [ok_pure] at h; obtain ⟨hab, rfl⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at hab; obtain ⟨rfl, rfl⟩ := hab
    have hpick : E2.pick st.next = k := by simp [E2, Env.setPick]
    have hk1 : (paths.map (·.1))[k]? = some aL := by simp [hk]
    have hk2 : (paths.map (·.2))[k]? = some bL := by simp [hk]
    have p01 : Prefix st.store.nodes st1.store.nodes := by rw [hs1]; exact Prefix.refl _
    have p03 : Prefix st.store.nodes _ := (p01.trans ga.pre).trans gb.pre
    have tyL : ∀ (x tk : Nat), aL.vals[x]? = some tk → tk < st2.store.nodes.size := fun x tk hx =>
      ((hok2 _ hLm).1.1.prefix ga.pre x tk hx).1
    refine ⟨E2, hag, gb.inv, gb.fresh (ga.fresh hfr1), ⟨?_, ?_, ?_, ?_, hta, htb, rega, regb, wora, worb⟩⟩
    · exact ((hpa.congr hag).prefix p03).of_fields rnga trua rela
    · exact ((hpb.congr hag).prefix p03).of_fields rngb trub relb
    · exact SideRel.of_joined ((jla k aL hk1 hpick).prefix gb.pre tyL) ((hra.congr hag).prefix p03)
    · exact SideRel.of_joined (jlb k bL hk2 hpick) ((hrb.congr hag).prefix p03)

theorem walk_br {cfg : Cfg} {tm0 tm1 : Std.HashMap LocalId VTy} {results : List VTy} {w : Nat}
    (hlin : ∀ k, cfg.linSites.contains k = false) (htm0 : cfg.ty[0]! = tm0)
    (htm1 : cfg.ty[1]! = tm1) :
    ∀ (fuel : Nat) {E : Env} {st st' : St} {xs ys : List Inst} {a b : Side}
      {res : Option (Side × Side)} {σ1 σ2 : FlowSem.State},
    BrL xs → BrL ys → FlowSem.AllTy tm0 results xs → FlowSem.AllTy tm1 results ys →
    Inv E st.store → Fresh st.store st.next → After E tm0 tm1 st.store w a b σ1 σ2 false →
    Ok (walk fuel xs ys a b) cfg st res st' →
    ∀ o, FlowSem.Reach xs σ1 o → ∃ o', FlowSem.Reach ys σ2 o' ∧ OutMatch o o' ∧
      ∀ σ1', o = .next σ1' → ∃ σ2' a' b' E', o' = .next σ2' ∧ res = some (a', b') ∧
        Agrees E E' st.store ∧ After E' tm0 tm1 st'.store w a' b' σ1' σ2' false := by
  intro fuel
  induction fuel with
  | zero =>
    intro E st st' xs ys a b res σ1 σ2 _ _ _ _ _ _ _ h
    rw [walk.eq_def] at h; exact absurd h not_ok_throw
  | succ fuel ih =>
    intro E st st' xs ys a b res σ1 σ2 hbx hby htx hty hinv hfr hab h o ho
    -- the run-free facts of the whole walk
    obtain ⟨gw, hfrw, -⟩ := walk_ip (E := E) (w := w) hlin htm0 htm1 (fuel + 1) hbx hby htx hty hinv hfr
      ⟨TySide.of_rel hab.ra hab.ta, hab.ga, hab.wa⟩ ⟨TySide.of_rel hab.rb hab.tb, hab.gb, hab.wb⟩ h
    rw [walk.eq_def] at h
    simp only at h
    ok_step h as pa st1 h1
    obtain ⟨ia, xs', a1⟩ := pa
    obtain ⟨σ1', hre1, hs1, hra1, hwa1, hst1, hbx1, htx1⟩ := advance_br hlin hbx htx hinv hab.pa hab.ra hab.ta h1
    simp only at h
    ok_step h as pb st2 h2
    obtain ⟨ib, ys', b1⟩ := pb
    obtain ⟨σ2', hre2, hs2, hrb1, hwb1, hst2, hby1, hty1⟩ := advance_br hlin hby hty hs1.inv
      (hab.pb.prefix hs1.pre) (hab.rb.prefix hs1.pre) hab.tb h2
    simp only at h
    have ho1 := (hre1 o).mp ho
    have thrown : ∀ {α β : Type} {x : M α} {e : α → String} {k : Unit → M β} {s0 b' st''},
        ¬ Ok (x >>= fun d => throw (e d) >>= k) cfg s0 b' st'' := by
      intro α β x e k s0 b' st'' hh
      ok_step hh as d st3 h3
      exact not_ok_throw_bind hh
    have thrown2 : ∀ {α γ β : Type} {x : M α} {y : M γ} {e : α → γ → String} {k : Unit → M β}
        {s0 b' st''}, ¬ Ok (x >>= fun d1 => y >>= fun d2 => throw (e d1 d2) >>= k) cfg s0 b' st'' := by
      intro α γ β x y e k s0 b' st'' hh
      ok_step hh as d st3 h3
      ok_step hh as d' st4 h4
      exact not_ok_throw_bind hh
    have hs12 := hs1.trans (Stepped.refl hs1.inv hs1.path hs1.rel hs1.ty)
    clear hs12
    cases ia with
    | none =>
      simp only [StopB] at hst1; subst hst1
      cases ib with
      | none =>
        simp only [StopB] at hst2; subst hst2
        simp only at h
        rw [ok_pure] at h; obtain ⟨rfl, rfl⟩ := h
        have e1 := reach_nil ho1; subst e1
        refine ⟨.next σ2', (hre2 _).mpr (reach_nil' _), trivial, fun σ1'' he => ?_⟩
        cases he
        refine ⟨σ2', a1, b1, E, rfl, rfl, fun _ => rfl, ?_⟩
        exact ⟨hs1.path.prefix hs2.pre, hs2.path, hs1.rel.prefix hs2.pre, hs2.rel, hs1.ty, hs2.ty,
          by rw [hra1]; exact hab.ga, by rw [hrb1]; exact hab.gb, by rw [hwa1]; exact hab.wa,
          by rw [hwb1]; exact hab.wb⟩
      | some j =>
        rcases hst2 with ⟨vs, rfl⟩ | ⟨r, k, rfl⟩ | ⟨c, t, e, rfl⟩ <;> simp only at h <;>
          exact absurd h thrown
    | some i =>
      rcases hst1 with ⟨vs, rfl⟩ | ⟨r, k, rfl⟩ | ⟨c, t, e, rfl⟩
      · simp only [guardSite?] at h
        cases ib with
        | none => (try simp only at h); exact absurd h thrown
        | some j =>
          rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ <;> (try simp only at h)
          · -- both return: the same terms, so the same values
            obtain ⟨vals, hv, rfl⟩ := reach_ret.mp ho1
            ok_step h as ta st3 h3
            obtain ⟨vals1, hv1, i3, p3, e3, l3⟩ := mapM_use_spec (side := 0) vs hs2.inv
              (hs1.rel.prefix hs2.pre) h3
            rw [hv] at hv1; cases hv1
            ok_step h as u st4 h4
            rw [RO.noEscape a1 ta "a return" cfg st3 u st4 h4] at h
            ok_step h as u st5 h5
            rw [RO.noEscape b1 ta "a return" cfg st3 u st5 h5] at h
            ok_step h as tb st6 h6
            obtain ⟨vals2, hv2, i6, p6, e6, l6⟩ := mapM_use_spec (side := 1) vs' i3
              (hs2.rel.prefix p3) h6
            ok_step h as u st7 h7
            unfold eqTerms at h7
            split at h7
            · next heq =>
              have heq : ta = tb := by simpa using heq
              subst heq
              have hvv : vals = vals2 := by
                rw [← e6, ← e3]
                exact List.map_congr_left (fun t ht => (val_prefix E p6 t (l3 t ht)).symm)
              subst hvv
              refine ⟨.ret vals σ2', (hre2 _).mpr (reach_ret.mpr ⟨vals, hv2, rfl⟩), rfl, fun _ he => ?_⟩
              cases he
            · exact absurd h7 not_ok_throw
          · exact absurd h thrown2
          · exact absurd h thrown2
      · simp only [guardSite?] at h
        cases ib with
        | none => (try simp only at h); exact absurd h thrown
        | some j =>
          rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ <;> (try simp only at h)
          · exact absurd h thrown2
          · -- both trap: the same reason
            have e1 := reach_trap.mp ho1; subst e1
            split at h
            · next hr =>
              have hr : r = r' := trapReason_eq_of_beq hr
              subst hr
              refine ⟨.trap r σ2', (hre2 _).mpr (reach_trap.mpr rfl), rfl, fun _ he => ?_⟩
              cases he
            · exact absurd h not_ok_throw_bind
          · exact absurd h thrown2
      · simp only at h
        split at h
        · next k hk =>
          ok_step h as cf st3' h3'
          rw [ok_read] at h3'; obtain ⟨hcf, hs3'⟩ := h3'
          rw [hcf, hs3', hlin k] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases ib with
          | none => (try simp only at h); exact absurd h thrown
          | some j =>
            rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ <;> (try simp only at h)
            · exact absurd h thrown2
            · exact absurd h thrown2
            · try simp only at h
              unfold FlowSem.AllTy at htx1 hty1
              obtain ⟨⟨vw, htc⟩, htx', htt, hte⟩ := htx1
              obtain ⟨⟨vw', htc'⟩, hty', htt', hte'⟩ := hty1
              obtain ⟨⟨hbt, hbe⟩, hbx'⟩ := hbx1
              obtain ⟨⟨hbt', hbe'⟩, hby'⟩ := hby1
              ok_step h as ca st3 h3
              obtain ⟨vc, hvc, mc⟩ := use_spec hs2.inv (hs1.rel.prefix hs2.pre) h3
              ok_step h as cb st4 h4
              obtain ⟨vc', hvc', mcb⟩ := use_spec mc.inv (hs2.rel.prefix mc.pre) h4
              have p24 : Prefix st2.store.nodes st4.store.nodes := mc.pre.trans mcb.pre
              have p14 : Prefix st1.store.nodes st4.store.nodes := hs2.pre.trans p24
              have p04 : Prefix st.store.nodes st4.store.nodes := hs1.pre.trans p14
              have l3 : ca < st4.store.nodes.size := Nat.lt_of_lt_of_le mc.lt mcb.pre.1
              have vca : val E st4.store.nodes ca = vc := mc.prefix_val mcb.pre
              have hvb : vc ≤ 2 ^ 128 := by
                have := opTy_lt hs1.ty htc hvc
                have : vw.modulus ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) (by cases vw <;> decide)
                omega
              have inv4 : Inv E st4.store := mcb.inv
              have hfr4 : Fresh st4.store st4.next := by
                have g1 := (advance_ip hlin hbx htx hinv (TySide.of_rel hab.ra hab.ta) h1).1
                have g2 := (advance_ip hlin hby hty g1.inv ((TySide.of_rel hab.rb hab.tb).prefix g1.pre) h2).1
                have g3 := (use_ip g2.inv ((TySide.of_rel hs1.rel hs1.ty).prefix g2.pre) htc h3).1
                have g4 := (use_ip g3.inv ((TySide.of_rel hs2.rel hs2.ty).prefix g3.pre) htc' h4).1
                exact (((g1.trans g2).trans g3).trans g4).fresh hfr
              -- the sides at the branch
              have pa4 : PathOK E st4.store a1 := hs1.path.prefix p14
              have pb4 : PathOK E st4.store b1 := hs2.path.prefix p24
              have ra4 : SideRel E st4.store a1 σ1' false := hs1.rel.prefix p14
              have rb4 : SideRel E st4.store b1 σ2' false := hs2.rel.prefix p24
              have sa4 : SideOk E tm0 st4.store w a1 := ⟨TySide.of_rel ra4 hs1.ty, by rw [hra1]; exact hab.ga, by rw [hwa1]; exact hab.wa⟩
              have sb4 : SideOk E tm1 st4.store w b1 := ⟨TySide.of_rel rb4 hs2.ty, by rw [hrb1]; exact hab.gb, by rw [hwb1]; exact hab.wb⟩
              -- the arm the condition picks runs on both sides (the conditions are one term)
              split at h
              · next hcc =>
                have hceq : ca = cb := by simpa using hcc
                have hvv : vc' = vc := by rw [← mcb.eqv, ← hceq, vca]
                ok_step h as aT st5 h5
                obtain ⟨hs5, hv5, hr5, hw5, hp5⟩ := assumeCond_spec inv4 l3 h5
                rw [hs5] at h
                ok_step h as bT st6 h6
                obtain ⟨hs6, hv6, hr6, hw6, hp6⟩ := assumeCond_spec inv4 l3 h6
                rw [hs6] at h
                ok_step h as pt st7 h7
                ok_step h as aE st8 h8
                ok_step h as bE st9 h9
                ok_step h as pe st10 h10
                ok_step h as kIn st11 h11
                rw [RO.mutWrites 0 _ cfg st10 kIn st11 h11] at h
                ok_step h as kOut st12 h12
                rw [RO.mutWrites 1 _ cfg st10 kOut st12 h12] at h
                ok_step h as jr st13 h13
                have saT : SideOk E tm0 st4.store w aT :=
                  ⟨sa4.1.of_vals hv5, by rw [hr5]; exact sa4.2.1, by rw [hw5]; exact sa4.2.2⟩
                have sbT : SideOk E tm1 st4.store w bT :=
                  ⟨sb4.1.of_vals hv6, by rw [hr6]; exact sb4.2.1, by rw [hw6]; exact sb4.2.2⟩
                obtain ⟨r, hr, hcase⟩ := reach_ite_split hvc ho1
                have post : ∀ r', FlowSem.Reach (if vc ≠ 0 then t' else e') σ2' r' → ∀ o',
                    ((∃ σ', r' = .next σ' ∧ FlowSem.Reach ys' σ' o') ∨ (FlowSem.Stops r' ∧ r' = o')) →
                    FlowSem.Reach ys σ2 o' := by
                  intro r' hr' o' hc'
                  exact (hre2 o').mpr (reach_ite_join hvc' r' (by rw [hvv]; exact hr') hc')
                have jr_some : ∀ (p : Side × Side) (q : Option (Side × Side)),
                    p ∈ [pt, pe].filterMap id → jr ≠ none := by
                  intro p q hp hjr
                  subst hjr
                  unfold joinPaths at h13
                  split at h13
                  · next he => rw [he] at hp; simp at hp
                  · rw [ok_pure] at h13; cases h13.1
                  · ok_step h13 as j st14 h14
                    ok_step h13 as a2 st15 h15
                    ok_step h13 as b2 st16 h16
                    rw [ok_pure] at h13; cases h13.1
                by_cases hv0 : vc ≠ 0
                · -- the then arm runs; the else arm does not
                  simp only [hv0, ne_eq, not_false_eq_true, ↓reduceIte] at hr post
                  have aftT : After E tm0 tm1 st4.store w aT bT σ1' σ2' false :=
                    ⟨hp5 pa4 (by rw [vca]; simpa using hv0) (by rw [vca]; exact hvb),
                     hp6 pb4 (by rw [vca]; simpa using hv0) (by rw [vca]; exact hvb),
                     ra4.of_vals hv5, rb4.of_vals hv6, hs1.ty, hs2.ty, saT.2.1, sbT.2.1, saT.2.2, sbT.2.2⟩
                  obtain ⟨r', hr', hm, hnext⟩ := ih hbt hbt' htt htt' inv4 hfr4 aftT h7 r hr
                  rcases hcase with ⟨σ'', rfl, hrest⟩ | ⟨hstop, rfl⟩
                  · obtain ⟨σ2'', aT', bT', E1, rfl, hpt, hag1, aft1⟩ := hnext σ'' rfl
                    subst hpt
                    have inv14 : Inv E1 st4.store := inv4.congr hag1
                    obtain ⟨g7, hfr7, hpt7⟩ := walk_ip (E := E1) (w := w) hlin htm0 htm1 fuel hbt hbt' htt htt'
                      inv14 hfr4 ⟨saT.1.congr hag1, saT.2⟩ ⟨sbT.1.congr hag1, sbT.2⟩ h7
                    obtain ⟨hs8, hv8, hr8, hw8, -⟩ := assumeCond_spec g7.inv (Nat.lt_of_lt_of_le l3 g7.pre.1) h8
                    rw [hs8] at h9
                    obtain ⟨hs9, hv9, hr9, hw9, -⟩ := assumeCond_spec g7.inv (Nat.lt_of_lt_of_le l3 g7.pre.1) h9
                    rw [hs9] at h10
                    obtain ⟨g10, hfr10, hpe10⟩ := walk_ip (E := E1) (w := w) hlin htm0 htm1 fuel hbe hbe' hte hte'
                      g7.inv hfr7
                      ⟨((sa4.1.congr hag1).prefix g7.pre).of_vals hv8, by rw [hr8]; exact sa4.2.1, by rw [hw8]; exact sa4.2.2⟩
                      ⟨((sb4.1.congr hag1).prefix g7.pre).of_vals hv9, by rw [hr9]; exact sb4.2.1, by rw [hw9]; exact sb4.2.2⟩ h10
                    have hpaths : ∀ p ∈ [some (aT', bT'), pe].filterMap id,
                        (SideOk E1 tm0 st10.store w p.1 ∧ SideOk E1 tm1 st10.store w p.2) ∧
                        (∀ x, x ∉ writesOf (t ++ e) → p.1.vals[x]? = a1.vals[x]?) ∧
                        (∀ x, x ∉ writesOf (t' ++ e') → p.2.vals[x]? = b1.vals[x]?) := by
                      intro p hp
                      simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id] at hp
                      obtain ⟨q, hq, hqp⟩ := hp
                      rcases hq with rfl | rfl
                      · cases hqp
                        obtain ⟨sa, sb, fa, fb⟩ := hpt7 aT' bT' rfl
                        refine ⟨⟨sa.prefix g10.pre, sb.prefix g10.pre⟩, fun x hx => ?_, fun x hx => ?_⟩
                        · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fa x hx.1, hv5]
                        · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fb x hx.1, hv6]
                      · obtain ⟨sa, sb, fa, fb⟩ := hpe10 p.1 p.2 hqp
                        refine ⟨⟨sa, sb⟩, fun x hx => ?_, fun x hx => ?_⟩
                        · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fa x hx.2, hv8]
                        · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fb x hx.2, hv9]
                    obtain ⟨g13, -, -⟩ := joinPaths_ip htm0 htm1 g10.inv hfr10 (fun p hp => (hpaths p hp).1)
                      (fun x hx p hp q hq => by rw [(hpaths p hp).2.1 x hx, (hpaths q hq).2.1 x hx])
                      (fun x hx p hp q hq => by rw [(hpaths p hp).2.2 x hx, (hpaths q hq).2.2 x hx]) h13
                    rcases jr with _ | ⟨a2, b2⟩
                    · exact absurd rfl (jr_some (aT', bT') none (by simp))
                    · simp only at h
                      obtain ⟨E2, hag2, inv13, hfr13, aft2⟩ := join_live (k := 0) htm0 htm1 g10.inv hfr10
                        (by simp) (fun p hp => (hpaths p hp).1)
                        (fun x hx p hp q hq => by rw [(hpaths p hp).2.1 x hx, (hpaths q hq).2.1 x hx])
                        (fun x hx p hp q hq => by rw [(hpaths p hp).2.2 x hx, (hpaths q hq).2.2 x hx])
                        (aft1.ra.prefix g10.pre) (aft1.rb.prefix g10.pre) aft1.ta aft1.tb
                        (aft1.pa.prefix g10.pre) (aft1.pb.prefix g10.pre)
                        ((pa4.congr hag1).prefix (g7.pre.trans g10.pre))
                        ((pb4.congr hag1).prefix (g7.pre.trans g10.pre)) h13
                      obtain ⟨o'', hro'', hm'', hn''⟩ := ih hbx' hby' htx' hty' inv13 hfr13 aft2 h o hrest
                      refine ⟨o'', post _ hr' o'' (Or.inl ⟨σ2'', rfl, hro''⟩), hm'', fun σf he => ?_⟩
                      obtain ⟨σ2f, a', b', E', h1', h2', hagE', aftE'⟩ := hn'' σf he
                      have p0_10 : Prefix st.store.nodes st10.store.nodes := p04.trans (g7.pre.trans g10.pre)
                      exact ⟨σ2f, a', b', E', h1', h2',
                        ((hag1.prefix p04).trans (hag2.prefix p0_10)).trans (hagE'.prefix (p0_10.trans g13.pre)),
                        aftE'⟩
                  · refine ⟨r', post r' hr' r' (Or.inr ⟨outMatch_stops hm hstop, rfl⟩), hm, fun σf he => ?_⟩
                    subst he; exact absurd hstop (by simp [FlowSem.Stops])
                · -- the else arm runs; the then arm does not
                  have hv0' : vc = 0 := by simpa using hv0
                  simp only [hv0, ↓reduceIte] at hr post
                  obtain ⟨g7, hfr7, hpt7⟩ := walk_ip (E := E) (w := w) hlin htm0 htm1 fuel hbt hbt' htt htt'
                    inv4 hfr4 saT sbT h7
                  have l7 : ca < st7.store.nodes.size := Nat.lt_of_lt_of_le l3 g7.pre.1
                  have vca7 : val E st7.store.nodes ca = vc := by rw [val_prefix E g7.pre ca l3, vca]
                  obtain ⟨hs8, hv8, hr8, hw8, hp8⟩ := assumeCond_spec g7.inv l7 h8
                  rw [hs8] at h9
                  obtain ⟨hs9, hv9, hr9, hw9, hp9⟩ := assumeCond_spec g7.inv l7 h9
                  rw [hs9] at h10
                  have aftE : After E tm0 tm1 st7.store w aE bE σ1' σ2' false :=
                    ⟨hp8 (pa4.prefix g7.pre) (by rw [vca7, hv0']; decide) (by rw [vca7]; exact hvb),
                     hp9 (pb4.prefix g7.pre) (by rw [vca7, hv0']; decide) (by rw [vca7]; exact hvb),
                     (ra4.prefix g7.pre).of_vals hv8, (rb4.prefix g7.pre).of_vals hv9, hs1.ty, hs2.ty,
                     by rw [hr8]; exact sa4.2.1, by rw [hr9]; exact sb4.2.1, by rw [hw8]; exact sa4.2.2,
                     by rw [hw9]; exact sb4.2.2⟩
                  obtain ⟨r', hr', hm, hnext⟩ := ih hbe hbe' hte hte' g7.inv hfr7 aftE h10 r hr
                  rcases hcase with ⟨σ'', rfl, hrest⟩ | ⟨hstop, rfl⟩
                  · obtain ⟨σ2'', aE', bE', E1, rfl, hpe, hag1, aft1⟩ := hnext σ'' rfl
                    subst hpe
                    have inv17 : Inv E1 st7.store := g7.inv.congr hag1
                    obtain ⟨g10, hfr10, hpe10⟩ := walk_ip (E := E1) (w := w) hlin htm0 htm1 fuel hbe hbe' hte hte'
                      inv17 hfr7
                      ⟨(((sa4.1).prefix g7.pre).congr hag1).of_vals hv8, by rw [hr8]; exact sa4.2.1, by rw [hw8]; exact sa4.2.2⟩
                      ⟨(((sb4.1).prefix g7.pre).congr hag1).of_vals hv9, by rw [hr9]; exact sb4.2.1, by rw [hw9]; exact sb4.2.2⟩ h10
                    have hpaths : ∀ p ∈ [pt, some (aE', bE')].filterMap id,
                        (SideOk E1 tm0 st10.store w p.1 ∧ SideOk E1 tm1 st10.store w p.2) ∧
                        (∀ x, x ∉ writesOf (t ++ e) → p.1.vals[x]? = a1.vals[x]?) ∧
                        (∀ x, x ∉ writesOf (t' ++ e') → p.2.vals[x]? = b1.vals[x]?) := by
                      intro p hp
                      simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id] at hp
                      obtain ⟨q, hq, hqp⟩ := hp
                      rcases hq with rfl | rfl
                      · obtain ⟨sa, sb, fa, fb⟩ := hpt7 p.1 p.2 hqp
                        refine ⟨⟨⟨(sa.1.congr (hag1)).prefix g10.pre, sa.2⟩, ⟨(sb.1.congr hag1).prefix g10.pre, sb.2⟩⟩,
                          fun x hx => ?_, fun x hx => ?_⟩
                        · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fa x hx.1, hv5]
                        · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fb x hx.1, hv6]
                      · cases hqp
                        obtain ⟨sa, sb, fa, fb⟩ := hpe10 aE' bE' rfl
                        refine ⟨⟨sa, sb⟩, fun x hx => ?_, fun x hx => ?_⟩
                        · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fa x hx.2, hv8]
                        · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fb x hx.2, hv9]
                    obtain ⟨g13, -, -⟩ := joinPaths_ip htm0 htm1 g10.inv hfr10 (fun p hp => (hpaths p hp).1)
                      (fun x hx p hp q hq => by rw [(hpaths p hp).2.1 x hx, (hpaths q hq).2.1 x hx])
                      (fun x hx p hp q hq => by rw [(hpaths p hp).2.2 x hx, (hpaths q hq).2.2 x hx]) h13
                    obtain ⟨k, hk⟩ : ∃ k, ([pt, some (aE', bE')].filterMap id)[k]? = some (aE', bE') := by
                      cases pt with
                      | none => exact ⟨0, rfl⟩
                      | some p => exact ⟨1, rfl⟩
                    rcases jr with _ | ⟨a2, b2⟩
                    · exact absurd rfl (jr_some (aE', bE') none (by simp))
                    · simp only at h
                      obtain ⟨E2, hag2, inv13, hfr13, aft2⟩ := join_live (k := k) htm0 htm1 g10.inv hfr10
                        hk (fun p hp => (hpaths p hp).1)
                        (fun x hx p hp q hq => by rw [(hpaths p hp).2.1 x hx, (hpaths q hq).2.1 x hx])
                        (fun x hx p hp q hq => by rw [(hpaths p hp).2.2 x hx, (hpaths q hq).2.2 x hx])
                        aft1.ra aft1.rb aft1.ta aft1.tb aft1.pa aft1.pb
                        (((pa4.prefix g7.pre).congr hag1).prefix g10.pre)
                        (((pb4.prefix g7.pre).congr hag1).prefix g10.pre) h13
                      obtain ⟨o'', hro'', hm'', hn''⟩ := ih hbx' hby' htx' hty' inv13 hfr13 aft2 h o hrest
                      refine ⟨o'', post _ hr' o'' (Or.inl ⟨σ2'', rfl, hro''⟩), hm'', fun σf he => ?_⟩
                      obtain ⟨σ2f, a', b', E', h1', h2', hagE', aftE'⟩ := hn'' σf he
                      have p07 : Prefix st.store.nodes st7.store.nodes := p04.trans g7.pre
                      have p0_10 : Prefix st.store.nodes st10.store.nodes := p07.trans g10.pre
                      exact ⟨σ2f, a', b', E', h1', h2',
                        ((hag1.prefix p07).trans (hag2.prefix p0_10)).trans (hagE'.prefix (p0_10.trans g13.pre)),
                        aftE'⟩
                  · refine ⟨r', post r' hr' r' (Or.inr ⟨outMatch_stops hm hstop, rfl⟩), hm, fun σf he => ?_⟩
                    subst he; exact absurd hstop (by simp [FlowSem.Stops])
              · exact absurd h thrown2
        · cases ib with
          | none => (try simp only at h); exact absurd h thrown
          | some j =>
            rcases hst2 with ⟨vs', rfl⟩ | ⟨r', k', rfl⟩ | ⟨c', t', e', rfl⟩ <;> (try simp only at h)
            · exact absurd h thrown2
            · exact absurd h thrown2
            · try simp only at h
              unfold FlowSem.AllTy at htx1 hty1
              obtain ⟨⟨vw, htc⟩, htx', htt, hte⟩ := htx1
              obtain ⟨⟨vw', htc'⟩, hty', htt', hte'⟩ := hty1
              obtain ⟨⟨hbt, hbe⟩, hbx'⟩ := hbx1
              obtain ⟨⟨hbt', hbe'⟩, hby'⟩ := hby1
              ok_step h as ca st3 h3
              obtain ⟨vc, hvc, mc⟩ := use_spec hs2.inv (hs1.rel.prefix hs2.pre) h3
              ok_step h as cb st4 h4
              obtain ⟨vc', hvc', mcb⟩ := use_spec mc.inv (hs2.rel.prefix mc.pre) h4
              have p24 : Prefix st2.store.nodes st4.store.nodes := mc.pre.trans mcb.pre
              have p14 : Prefix st1.store.nodes st4.store.nodes := hs2.pre.trans p24
              have p04 : Prefix st.store.nodes st4.store.nodes := hs1.pre.trans p14
              have l3 : ca < st4.store.nodes.size := Nat.lt_of_lt_of_le mc.lt mcb.pre.1
              have vca : val E st4.store.nodes ca = vc := mc.prefix_val mcb.pre
              have hvb : vc ≤ 2 ^ 128 := by
                have := opTy_lt hs1.ty htc hvc
                have : vw.modulus ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) (by cases vw <;> decide)
                omega
              have inv4 : Inv E st4.store := mcb.inv
              have hfr4 : Fresh st4.store st4.next := by
                have g1 := (advance_ip hlin hbx htx hinv (TySide.of_rel hab.ra hab.ta) h1).1
                have g2 := (advance_ip hlin hby hty g1.inv ((TySide.of_rel hab.rb hab.tb).prefix g1.pre) h2).1
                have g3 := (use_ip g2.inv ((TySide.of_rel hs1.rel hs1.ty).prefix g2.pre) htc h3).1
                have g4 := (use_ip g3.inv ((TySide.of_rel hs2.rel hs2.ty).prefix g3.pre) htc' h4).1
                exact (((g1.trans g2).trans g3).trans g4).fresh hfr
              -- the sides at the branch
              have pa4 : PathOK E st4.store a1 := hs1.path.prefix p14
              have pb4 : PathOK E st4.store b1 := hs2.path.prefix p24
              have ra4 : SideRel E st4.store a1 σ1' false := hs1.rel.prefix p14
              have rb4 : SideRel E st4.store b1 σ2' false := hs2.rel.prefix p24
              have sa4 : SideOk E tm0 st4.store w a1 := ⟨TySide.of_rel ra4 hs1.ty, by rw [hra1]; exact hab.ga, by rw [hwa1]; exact hab.wa⟩
              have sb4 : SideOk E tm1 st4.store w b1 := ⟨TySide.of_rel rb4 hs2.ty, by rw [hrb1]; exact hab.gb, by rw [hwb1]; exact hab.wb⟩
              -- the arm the condition picks runs on both sides (the conditions are one term)
              split at h
              · next hcc =>
                have hceq : ca = cb := by simpa using hcc
                have hvv : vc' = vc := by rw [← mcb.eqv, ← hceq, vca]
                ok_step h as aT st5 h5
                obtain ⟨hs5, hv5, hr5, hw5, hp5⟩ := assumeCond_spec inv4 l3 h5
                rw [hs5] at h
                ok_step h as bT st6 h6
                obtain ⟨hs6, hv6, hr6, hw6, hp6⟩ := assumeCond_spec inv4 l3 h6
                rw [hs6] at h
                ok_step h as pt st7 h7
                ok_step h as aE st8 h8
                ok_step h as bE st9 h9
                ok_step h as pe st10 h10
                ok_step h as kIn st11 h11
                rw [RO.mutWrites 0 _ cfg st10 kIn st11 h11] at h
                ok_step h as kOut st12 h12
                rw [RO.mutWrites 1 _ cfg st10 kOut st12 h12] at h
                ok_step h as jr st13 h13
                have saT : SideOk E tm0 st4.store w aT :=
                  ⟨sa4.1.of_vals hv5, by rw [hr5]; exact sa4.2.1, by rw [hw5]; exact sa4.2.2⟩
                have sbT : SideOk E tm1 st4.store w bT :=
                  ⟨sb4.1.of_vals hv6, by rw [hr6]; exact sb4.2.1, by rw [hw6]; exact sb4.2.2⟩
                obtain ⟨r, hr, hcase⟩ := reach_ite_split hvc ho1
                have post : ∀ r', FlowSem.Reach (if vc ≠ 0 then t' else e') σ2' r' → ∀ o',
                    ((∃ σ', r' = .next σ' ∧ FlowSem.Reach ys' σ' o') ∨ (FlowSem.Stops r' ∧ r' = o')) →
                    FlowSem.Reach ys σ2 o' := by
                  intro r' hr' o' hc'
                  exact (hre2 o').mpr (reach_ite_join hvc' r' (by rw [hvv]; exact hr') hc')
                have jr_some : ∀ (p : Side × Side) (q : Option (Side × Side)),
                    p ∈ [pt, pe].filterMap id → jr ≠ none := by
                  intro p q hp hjr
                  subst hjr
                  unfold joinPaths at h13
                  split at h13
                  · next he => rw [he] at hp; simp at hp
                  · rw [ok_pure] at h13; cases h13.1
                  · ok_step h13 as j st14 h14
                    ok_step h13 as a2 st15 h15
                    ok_step h13 as b2 st16 h16
                    rw [ok_pure] at h13; cases h13.1
                by_cases hv0 : vc ≠ 0
                · -- the then arm runs; the else arm does not
                  simp only [hv0, ne_eq, not_false_eq_true, ↓reduceIte] at hr post
                  have aftT : After E tm0 tm1 st4.store w aT bT σ1' σ2' false :=
                    ⟨hp5 pa4 (by rw [vca]; simpa using hv0) (by rw [vca]; exact hvb),
                     hp6 pb4 (by rw [vca]; simpa using hv0) (by rw [vca]; exact hvb),
                     ra4.of_vals hv5, rb4.of_vals hv6, hs1.ty, hs2.ty, saT.2.1, sbT.2.1, saT.2.2, sbT.2.2⟩
                  obtain ⟨r', hr', hm, hnext⟩ := ih hbt hbt' htt htt' inv4 hfr4 aftT h7 r hr
                  rcases hcase with ⟨σ'', rfl, hrest⟩ | ⟨hstop, rfl⟩
                  · obtain ⟨σ2'', aT', bT', E1, rfl, hpt, hag1, aft1⟩ := hnext σ'' rfl
                    subst hpt
                    have inv14 : Inv E1 st4.store := inv4.congr hag1
                    obtain ⟨g7, hfr7, hpt7⟩ := walk_ip (E := E1) (w := w) hlin htm0 htm1 fuel hbt hbt' htt htt'
                      inv14 hfr4 ⟨saT.1.congr hag1, saT.2⟩ ⟨sbT.1.congr hag1, sbT.2⟩ h7
                    obtain ⟨hs8, hv8, hr8, hw8, -⟩ := assumeCond_spec g7.inv (Nat.lt_of_lt_of_le l3 g7.pre.1) h8
                    rw [hs8] at h9
                    obtain ⟨hs9, hv9, hr9, hw9, -⟩ := assumeCond_spec g7.inv (Nat.lt_of_lt_of_le l3 g7.pre.1) h9
                    rw [hs9] at h10
                    obtain ⟨g10, hfr10, hpe10⟩ := walk_ip (E := E1) (w := w) hlin htm0 htm1 fuel hbe hbe' hte hte'
                      g7.inv hfr7
                      ⟨((sa4.1.congr hag1).prefix g7.pre).of_vals hv8, by rw [hr8]; exact sa4.2.1, by rw [hw8]; exact sa4.2.2⟩
                      ⟨((sb4.1.congr hag1).prefix g7.pre).of_vals hv9, by rw [hr9]; exact sb4.2.1, by rw [hw9]; exact sb4.2.2⟩ h10
                    have hpaths : ∀ p ∈ [some (aT', bT'), pe].filterMap id,
                        (SideOk E1 tm0 st10.store w p.1 ∧ SideOk E1 tm1 st10.store w p.2) ∧
                        (∀ x, x ∉ writesOf (t ++ e) → p.1.vals[x]? = a1.vals[x]?) ∧
                        (∀ x, x ∉ writesOf (t' ++ e') → p.2.vals[x]? = b1.vals[x]?) := by
                      intro p hp
                      simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id] at hp
                      obtain ⟨q, hq, hqp⟩ := hp
                      rcases hq with rfl | rfl
                      · cases hqp
                        obtain ⟨sa, sb, fa, fb⟩ := hpt7 aT' bT' rfl
                        refine ⟨⟨sa.prefix g10.pre, sb.prefix g10.pre⟩, fun x hx => ?_, fun x hx => ?_⟩
                        · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fa x hx.1, hv5]
                        · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fb x hx.1, hv6]
                      · obtain ⟨sa, sb, fa, fb⟩ := hpe10 p.1 p.2 hqp
                        refine ⟨⟨sa, sb⟩, fun x hx => ?_, fun x hx => ?_⟩
                        · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fa x hx.2, hv8]
                        · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fb x hx.2, hv9]
                    obtain ⟨g13, -, -⟩ := joinPaths_ip htm0 htm1 g10.inv hfr10 (fun p hp => (hpaths p hp).1)
                      (fun x hx p hp q hq => by rw [(hpaths p hp).2.1 x hx, (hpaths q hq).2.1 x hx])
                      (fun x hx p hp q hq => by rw [(hpaths p hp).2.2 x hx, (hpaths q hq).2.2 x hx]) h13
                    rcases jr with _ | ⟨a2, b2⟩
                    · exact absurd rfl (jr_some (aT', bT') none (by simp))
                    · simp only at h
                      obtain ⟨E2, hag2, inv13, hfr13, aft2⟩ := join_live (k := 0) htm0 htm1 g10.inv hfr10
                        (by simp) (fun p hp => (hpaths p hp).1)
                        (fun x hx p hp q hq => by rw [(hpaths p hp).2.1 x hx, (hpaths q hq).2.1 x hx])
                        (fun x hx p hp q hq => by rw [(hpaths p hp).2.2 x hx, (hpaths q hq).2.2 x hx])
                        (aft1.ra.prefix g10.pre) (aft1.rb.prefix g10.pre) aft1.ta aft1.tb
                        (aft1.pa.prefix g10.pre) (aft1.pb.prefix g10.pre)
                        ((pa4.congr hag1).prefix (g7.pre.trans g10.pre))
                        ((pb4.congr hag1).prefix (g7.pre.trans g10.pre)) h13
                      obtain ⟨o'', hro'', hm'', hn''⟩ := ih hbx' hby' htx' hty' inv13 hfr13 aft2 h o hrest
                      refine ⟨o'', post _ hr' o'' (Or.inl ⟨σ2'', rfl, hro''⟩), hm'', fun σf he => ?_⟩
                      obtain ⟨σ2f, a', b', E', h1', h2', hagE', aftE'⟩ := hn'' σf he
                      have p0_10 : Prefix st.store.nodes st10.store.nodes := p04.trans (g7.pre.trans g10.pre)
                      exact ⟨σ2f, a', b', E', h1', h2',
                        ((hag1.prefix p04).trans (hag2.prefix p0_10)).trans (hagE'.prefix (p0_10.trans g13.pre)),
                        aftE'⟩
                  · refine ⟨r', post r' hr' r' (Or.inr ⟨outMatch_stops hm hstop, rfl⟩), hm, fun σf he => ?_⟩
                    subst he; exact absurd hstop (by simp [FlowSem.Stops])
                · -- the else arm runs; the then arm does not
                  have hv0' : vc = 0 := by simpa using hv0
                  simp only [hv0, ↓reduceIte] at hr post
                  obtain ⟨g7, hfr7, hpt7⟩ := walk_ip (E := E) (w := w) hlin htm0 htm1 fuel hbt hbt' htt htt'
                    inv4 hfr4 saT sbT h7
                  have l7 : ca < st7.store.nodes.size := Nat.lt_of_lt_of_le l3 g7.pre.1
                  have vca7 : val E st7.store.nodes ca = vc := by rw [val_prefix E g7.pre ca l3, vca]
                  obtain ⟨hs8, hv8, hr8, hw8, hp8⟩ := assumeCond_spec g7.inv l7 h8
                  rw [hs8] at h9
                  obtain ⟨hs9, hv9, hr9, hw9, hp9⟩ := assumeCond_spec g7.inv l7 h9
                  rw [hs9] at h10
                  have aftE : After E tm0 tm1 st7.store w aE bE σ1' σ2' false :=
                    ⟨hp8 (pa4.prefix g7.pre) (by rw [vca7, hv0']; decide) (by rw [vca7]; exact hvb),
                     hp9 (pb4.prefix g7.pre) (by rw [vca7, hv0']; decide) (by rw [vca7]; exact hvb),
                     (ra4.prefix g7.pre).of_vals hv8, (rb4.prefix g7.pre).of_vals hv9, hs1.ty, hs2.ty,
                     by rw [hr8]; exact sa4.2.1, by rw [hr9]; exact sb4.2.1, by rw [hw8]; exact sa4.2.2,
                     by rw [hw9]; exact sb4.2.2⟩
                  obtain ⟨r', hr', hm, hnext⟩ := ih hbe hbe' hte hte' g7.inv hfr7 aftE h10 r hr
                  rcases hcase with ⟨σ'', rfl, hrest⟩ | ⟨hstop, rfl⟩
                  · obtain ⟨σ2'', aE', bE', E1, rfl, hpe, hag1, aft1⟩ := hnext σ'' rfl
                    subst hpe
                    have inv17 : Inv E1 st7.store := g7.inv.congr hag1
                    obtain ⟨g10, hfr10, hpe10⟩ := walk_ip (E := E1) (w := w) hlin htm0 htm1 fuel hbe hbe' hte hte'
                      inv17 hfr7
                      ⟨(((sa4.1).prefix g7.pre).congr hag1).of_vals hv8, by rw [hr8]; exact sa4.2.1, by rw [hw8]; exact sa4.2.2⟩
                      ⟨(((sb4.1).prefix g7.pre).congr hag1).of_vals hv9, by rw [hr9]; exact sb4.2.1, by rw [hw9]; exact sb4.2.2⟩ h10
                    have hpaths : ∀ p ∈ [pt, some (aE', bE')].filterMap id,
                        (SideOk E1 tm0 st10.store w p.1 ∧ SideOk E1 tm1 st10.store w p.2) ∧
                        (∀ x, x ∉ writesOf (t ++ e) → p.1.vals[x]? = a1.vals[x]?) ∧
                        (∀ x, x ∉ writesOf (t' ++ e') → p.2.vals[x]? = b1.vals[x]?) := by
                      intro p hp
                      simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id] at hp
                      obtain ⟨q, hq, hqp⟩ := hp
                      rcases hq with rfl | rfl
                      · obtain ⟨sa, sb, fa, fb⟩ := hpt7 p.1 p.2 hqp
                        refine ⟨⟨⟨(sa.1.congr (hag1)).prefix g10.pre, sa.2⟩, ⟨(sb.1.congr hag1).prefix g10.pre, sb.2⟩⟩,
                          fun x hx => ?_, fun x hx => ?_⟩
                        · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fa x hx.1, hv5]
                        · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fb x hx.1, hv6]
                      · cases hqp
                        obtain ⟨sa, sb, fa, fb⟩ := hpe10 aE' bE' rfl
                        refine ⟨⟨sa, sb⟩, fun x hx => ?_, fun x hx => ?_⟩
                        · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fa x hx.2, hv8]
                        · rw [writesOf_append, List.mem_append, not_or] at hx; rw [fb x hx.2, hv9]
                    obtain ⟨g13, -, -⟩ := joinPaths_ip htm0 htm1 g10.inv hfr10 (fun p hp => (hpaths p hp).1)
                      (fun x hx p hp q hq => by rw [(hpaths p hp).2.1 x hx, (hpaths q hq).2.1 x hx])
                      (fun x hx p hp q hq => by rw [(hpaths p hp).2.2 x hx, (hpaths q hq).2.2 x hx]) h13
                    obtain ⟨k, hk⟩ : ∃ k, ([pt, some (aE', bE')].filterMap id)[k]? = some (aE', bE') := by
                      cases pt with
                      | none => exact ⟨0, rfl⟩
                      | some p => exact ⟨1, rfl⟩
                    rcases jr with _ | ⟨a2, b2⟩
                    · exact absurd rfl (jr_some (aE', bE') none (by simp))
                    · simp only at h
                      obtain ⟨E2, hag2, inv13, hfr13, aft2⟩ := join_live (k := k) htm0 htm1 g10.inv hfr10
                        hk (fun p hp => (hpaths p hp).1)
                        (fun x hx p hp q hq => by rw [(hpaths p hp).2.1 x hx, (hpaths q hq).2.1 x hx])
                        (fun x hx p hp q hq => by rw [(hpaths p hp).2.2 x hx, (hpaths q hq).2.2 x hx])
                        aft1.ra aft1.rb aft1.ta aft1.tb aft1.pa aft1.pb
                        (((pa4.prefix g7.pre).congr hag1).prefix g10.pre)
                        (((pb4.prefix g7.pre).congr hag1).prefix g10.pre) h13
                      obtain ⟨o'', hro'', hm'', hn''⟩ := ih hbx' hby' htx' hty' inv13 hfr13 aft2 h o hrest
                      refine ⟨o'', post _ hr' o'' (Or.inl ⟨σ2'', rfl, hro''⟩), hm'', fun σf he => ?_⟩
                      obtain ⟨σ2f, a', b', E', h1', h2', hagE', aftE'⟩ := hn'' σf he
                      have p07 : Prefix st.store.nodes st7.store.nodes := p04.trans g7.pre
                      have p0_10 : Prefix st.store.nodes st10.store.nodes := p07.trans g10.pre
                      exact ⟨σ2f, a', b', E', h1', h2',
                        ((hag1.prefix p07).trans (hag2.prefix p0_10)).trans (hagE'.prefix (p0_10.trans g13.pre)),
                        aftE'⟩
                  · refine ⟨r', post r' hr' r' (Or.inr ⟨outMatch_stops hm hstop, rfl⟩), hm, fun σf he => ?_⟩
                    subst he; exact absurd hstop (by simp [FlowSem.Stops])
              · exact absurd h thrown2


/-! ## The whole function, with branches and joins -/

/-- The parameter loop of `checkFunc` adds no phi and keeps the side's buffers and memory. -/
theorem params_ip {E : Env} {cfg : Cfg} (tm : Std.HashMap LocalId VTy) :
    ∀ (ps : List LocalId) (vs : List Nat) (k0 : Nat) (a0 : Side) {st st' : St} {a : Side} {k : Nat},
    vs.length = ps.length → (∀ j, j < ps.length → E.arg (k0 + j) = vs.getD j 0) →
    (∀ p ∈ (ps.zip vs), FlowSem.TyVal (tm.get? p.1) p.2) →
    Inv E st.store →
    Ok (forIn ps (a0, k0) fun p (s : Side × Nat) => do
        let t ← mk (Node.sym s.2 (bitsOfTy (tm.get? p))) (rngOfTy (tm.get? p))
        pure (ForInStep.yield (Validate.bind s.1 p t, s.2 + 1))) cfg st (a, k) st' →
    Grown E st st' ∧ a.regs = a0.regs ∧ a.world = a0.world := by
  intro ps
  induction ps with
  | nil =>
    intro vs k0 a0 st st' a k hlen _ _ hinv h
    rw [List.forIn_nil, ok_pure] at h; obtain ⟨heq, rfl⟩ := h
    simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    exact ⟨Grown.refl hinv, rfl, rfl⟩
  | cons p ps ih =>
    intro vs k0 a0 st st' a k hlen hE hty hinv h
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
      obtain ⟨g, -, -, -⟩ := mk_grown (n := .sym k0 (bitsOfTy (tm.get? p))) hinv
        (by simp [Node.args]) (by simp only [nodeVal, hv]; exact rngOfTy_mem htv)
        (by simp [UnOk]) (by simp) h2
      obtain ⟨g', h2', h3'⟩ := ih vs (k0 + 1) _ hlen
        (fun j hj => by rw [show k0 + 1 + j = k0 + (j + 1) by omega]; simpa using hE (j + 1) (by simp; omega))
        (fun q hq => hty q (by simp [hq])) g.inv h
      exact ⟨g.trans g', h2', h3'⟩

/-- **The validator is sound on branches and joins.** When `checkFunc f g` accepts a pair of
well-typed functions made of scalar instructions, `ret`, `trap` and nested `ite` of these
(`BrL`), with no inlining (`h.module = none`) and no trap sites removed by the linear engine
(`h.linSites = []`), `g` refines `f`: every run of `f` that returns or traps is matched by a
run of `g` with the same result. -/
theorem checkFunc_sound (f g : Func) (h : Hints) (n : Nat) (hmod : h.module = none)
    (hlins : h.linSites = []) (hfx : BrL f.body) (hfy : BrL g.body)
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
          obtain ⟨p1, p2, p3, p4⟩ := params_spec (E := E) (FlowSem.tyMap f) f.params args 0
            { world := w } {} hlen (fun j _ => by simp [E])
            (fun q hq => htys q hq) m1 (PathOK.empty w) ⟨fun x t hx => by simp at hx,
              fun _ x _ => by simp⟩ h2
          obtain ⟨gw, -, -, -⟩ := mk_grown (E := E) (n := .op "world" [] []) (inv_empty E)
            (by simp [Node.args]) (by simp [nodeVal, anyRng, Rng.Mem]) (by simp [UnOk])
            (by intro j ins h; cases h) h1
          obtain ⟨gp, hreg, hwld⟩ := params_ip (E := E) (FlowSem.tyMap f) f.params args 0
            { world := w } hlen (fun j _ => by simp [E]) (fun q hq => htys q hq) m1 h2
          have hfr : Fresh st2.store st2.next :=
            gp.fresh (gw.fresh (fun i j ins hi => by simp at hi))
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
          have hab : After E (FlowSem.tyMap f) (FlowSem.tyMap g) st2.store w a0 a0
              ⟨(f.params.zip args).foldl (fun m (p, v) => m.insert p v) {}⟩
              ⟨(f.params.zip args).foldl (fun m (p, v) => m.insert p v) {}⟩ false :=
            ⟨p3, p3, p4.loose, p4.loose, hty0, hty1, hreg, hreg, hwld, hwld⟩
          have hwalk := walk_br (results := f.results) (tm0 := FlowSem.tyMap f) (tm1 := FlowSem.tyMap g)
            (fun k => by simp [hlins]) rfl rfl
            _ hfx hfy hwf (by rw [hres]; exact hwg) p1 hfr hab h3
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
            obtain ⟨o', ⟨N', hN', hne⟩, hm, -⟩ := hwalk _ ⟨fuel, ho, by intro h; cases h⟩
            refine ⟨N', ?_⟩
            simp only [FlowSem.run, hgargs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hps, hN']
            revert hm
            cases o' <;> simp [OutMatch] <;> exact fun h => h.symm
          | trap rr σ' =>
            intro hrun; cases hrun
            obtain ⟨o', ⟨N', hN', hne⟩, hm, -⟩ := hwalk _ ⟨fuel, ho, by intro h; cases h⟩
            refine ⟨N', ?_⟩
            simp only [FlowSem.run, hgargs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hps, hN']
            revert hm
            cases o' <;> simp [OutMatch] <;> exact fun h => h.symm
          | next σ' =>
            intro hrun
            obtain ⟨o', ⟨N', hN', hne⟩, hm, -⟩ := hwalk _ ⟨fuel, ho, by intro h; cases h⟩
            refine ⟨N', ?_⟩
            simp only [FlowSem.run, hgargs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hps, hN']
            revert hm
            cases o' <;> simp [OutMatch]
            simpa [← hres] using hrun
      · cases hc
    · rw [except_throw_bind] at hc; exact absurd hc except_throw_ne_ok
  · rw [except_throw_bind] at hc; exact absurd hc except_throw_ne_ok

end Clever.Flow.Validate
