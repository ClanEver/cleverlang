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

/-- The values of the function's inputs. -/
structure Env where
  arg : Nat → Nat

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
  | _ => 0
termination_by i

/-- The value of node `n` from the values of its operands. -/
def nodeVal (E : Env) (nodes : Array Node) : Node → Nat
  | .imm n => n
  | .sym k _ => E.arg k
  | .bin op w a b => binNat op w (val E nodes a) (val E nodes b)
  | .un k fw tw a => FlowSem.unNat k fw tw (val E nodes a)
  | .sel c a b => if val E nodes c ≠ 0 then val E nodes a else val E nodes b
  | _ => 0

theorem val_eq (E : Env) (nodes : Array Node) (i : Nat) (n : Node) (h : nodes[i]? = some n)
    (hw : ∀ a ∈ n.args, a < i) : val E nodes i = nodeVal E nodes n := by
  rw [val]; rw [h]
  cases n <;> simp_all [Node.args, nodeVal]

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

theorem Inv.lt {E : Env} {S : Store} (h : Inv E S) {i : Nat} {n : Node} (hn : S.nodes[i]? = some n) : i < S.nodes.size := by
  rcases Nat.lt_or_ge i S.nodes.size with hi | hi
  · exact hi
  · simp [Array.getElem?_eq_none hi] at hn

theorem Inv.val_eq {E : Env} {S : Store} (h : Inv E S) {i : Nat} {n : Node} (hn : S.nodes[i]? = some n) :
    val E S.nodes i = nodeVal E S.nodes n :=
  Validate.val_eq E S.nodes i n hn (h.wf i n hn)

theorem nodeVal_prefix (E : Env) {nodes nodes' : Array Node} (hp : Prefix nodes nodes')
    (n : Node) (hn : ∀ a ∈ n.args, a < nodes.size) : nodeVal E nodes' n = nodeVal E nodes n := by
  cases n <;> simp only [nodeVal, Node.args, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq] at hn ⊢
  all_goals first
    | rfl
    | (rw [val_prefix E hp _ hn.1, val_prefix E hp _ hn.2])
    | (rw [val_prefix E hp _ hn])
    | (rw [val_prefix E hp _ hn.1, val_prefix E hp _ hn.2.1, val_prefix E hp _ hn.2.2])

/-- The operand of a width conversion is of its source width (what `Inv.un` keeps). -/
def UnOk (E : Env) (nodes : Array Node) : Node → Prop
  | .un _ fw _ a => val E nodes a < fw.modulus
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
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hp, getElem?_push_size _ _, hv, rfl, rfl, rfl⟩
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
    (hok : RngOk op w (val E st.store.nodes a) (val E st.store.nodes b))
    (h : Ok (binNode s op w a b) cfg st (t, r) st') :
    Made E st st' t (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) ∧
      r.Mem (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) := by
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
      (by simp [Node.args, ha, hb]) (by simpa [nodeVal] using hok sa sb hsa hsb) (by simp [UnOk]) h5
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
    (hok : RngOk op w (val E st.store.nodes a) (val E st.store.nodes b))
    (hmul : op = .mul → val E st.store.nodes b < w.modulus)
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
        rw [mul_bool w _ _ (by simp [W.modulus, W.bits] at hcv; omega) (hmul rfl)]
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
    · exact binNode_spec hinv hp ha hb hok h
  · exact binNode_spec hinv hp ha hb hok h

/-- What the recursion of `binAdd` must do: make a term of `a + b`. -/
def AddSpec (E : Env) (cfg : Cfg) (rec : Side → BinOp → W → Nat → Nat → M (Nat × Rng)) : Prop :=
  ∀ {st st' : St} {s : Side} {w : W} {a b t : Nat} {r : Rng}, Inv E st.store →
    PathOK E st.store s → a < st.store.nodes.size → b < st.store.nodes.size →
    Ok (rec s .add w a b) cfg st (t, r) st' →
    Made E st st' t (binNat .add w (val E st.store.nodes a) (val E st.store.nodes b)) ∧
      r.Mem (binNat .add w (val E st.store.nodes a) (val E st.store.nodes b))

theorem binAdd_spec {E : Env} {cfg : Cfg} {rec : Side → BinOp → W → Nat → Nat → M (Nat × Rng)}
    (hrec : AddSpec E cfg rec) {st st' : St} {s : Side} {w : W} {a b t : Nat} {ib : Option Nat}
    {r : Rng} (hinv : Inv E st.store) (hp : PathOK E st.store s)
    (ha : a < st.store.nodes.size) (hb : b < st.store.nodes.size)
    (hib : ∀ n, ib = some n → st.store.nodes[b]? = some (Node.imm n) ∧ val E st.store.nodes b = n)
    (h : Ok (binAdd rec s w a b ib) cfg st (t, r) st') :
    Made E st st' t (binNat .add w (val E st.store.nodes a) (val E st.store.nodes b)) ∧
      r.Mem (binNat .add w (val E st.store.nodes a) (val E st.store.nodes b)) := by
  have fallback : Ok (binMul s .add w a b) cfg st (t, r) st' →
      Made E st st' t (binNat .add w (val E st.store.nodes a) (val E st.store.nodes b)) ∧
        r.Mem (binNat .add w (val E st.store.nodes a) (val E st.store.nodes b)) :=
    binMul_spec hinv hp ha hb (rngOk_add _ _ _) (fun h => by cases h)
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
            obtain ⟨r1, r2⟩ := hrec k1 (hp.prefix k2)
              (Nat.lt_of_lt_of_le (Nat.lt_trans hxa ha) k2.1) k3 h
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
          obtain ⟨p1, p2⟩ := hrec hinv hp (Nat.lt_trans hxa ha) hb h4
          simp only at h
          obtain ⟨q1, q2⟩ := hrec p1.inv (hp.prefix p1.pre) p1.lt
            (Nat.lt_of_lt_of_le (Nat.lt_trans hca ha) p1.pre.1) h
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
    (op ≠ .add → val E st.store.nodes a < w.modulus ∧ val E st.store.nodes b < w.modulus) →
    Ok (binTF fuel s op w a b) cfg st (t, r) st' →
    Made E st st' t (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) ∧
      r.Mem (binNat op w (val E st.store.nodes a) (val E st.store.nodes b)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st st' s op w a b t r hinv hp ha hb hbd h
    rw [binTF.eq_1] at h
    refine binNode_spec hinv hp ha hb ?_ h
    by_cases hop : op = .add
    · subst hop; exact rngOk_add _ _ _
    · exact rngOk_of_lt (hbd hop).1 (hbd hop).2
  | succ fuel ih =>
    intro st st' s op w a b t r hinv hp ha hb hbd h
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
        have hbd' : op ≠ .add → val E st.store.nodes b < w.modulus ∧
            val E st.store.nodes a < w.modulus := fun hop => ⟨(hbd hop).2, (hbd hop).1⟩
        rw [← binNat_comm op w _ _ hc.1]
        exact ih hinv hp hb ha hbd' hr
      · split at hr
        · next hop =>
          have hop := binOp_eq_of_beq hop; subst hop
          exact binAdd_spec (fun hinv hp ha hb h => ih hinv hp ha hb (fun hn => absurd rfl hn) h)
            hinv hp ha hb hib hr
        · next hop =>
          have hne : op ≠ .add := fun he => hop (by rw [he]; rfl)
          exact binMul_spec hinv hp ha hb (rngOk_of_lt (hbd hne).1 (hbd hne).2)
            (fun _ => (hbd hne).2) hr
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
  binTF_spec termFuel hinv hp ha hb (fun _ => ⟨hav, hbv⟩) h

end Clever.Flow.Validate
