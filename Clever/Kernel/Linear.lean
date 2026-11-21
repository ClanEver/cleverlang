import Clever.Kernel.Term
import Clever.Kernel.Rules
import Clever.Flow.Linear.Cert
import Clever.Flow.Linear.CertProofs
import Clever.Flow.Linear.Fact
import Clever.Flow.Linear.Search

/-!
# Clever.Kernel.Linear — verified linear integer arithmetic over `BitVec` / `Tm`

Reuses Clever's proven linear certificate checker (`Clever.Flow.Linear.Cert` and
`Clever.Flow.Linear.CertProofs.check_sound`) to discharge word-level linear arithmetic laws
(checked/wrapping addition, subtraction, multiplication by constants, division/modulo/shifts
by constants, zero-extension, truncation, bit extraction, comparisons, `assert` traps,
`ite`, `&&`, `||`, `!`) inside `Clever.Kernel` without SAT bit-blasting.

## Soundness architecture

`negBranches claim` turns `den A claim ≠ some true` (i.e. either `ok A claim = false` or
`val A claim = false`) into a finite list of conjunctive linear branches. Each branch carries:
* `atoms : List AtomDef` — how each integer atom evaluates under any `A : Env`, and
* `hyps : List Clever.Flow.Linear.Fact` — dense linear inequalities `Σ cₖ · xₖ ≤ d` that are
  provably satisfied by `evalAtoms atoms A` whenever `A` falls in that branch.

A `LinearCert` supplies one `Clever.Flow.Linear.Cert` per branch; `checkLinear` runs the
verified `Clever.Flow.Linear.check` on every branch. `checkLinear_sound` composes
`negBranches_complete` with `Clever.Flow.Linear.check_sound` to prove `Valid claim`.

`proveLinear?` is the untrusted certificate producer using `Clever.Flow.Linear.Search`.
Zero `sorry`; standard Lean axioms only (`checkLinear_sound`).
-/

namespace Clever.Kernel

open Clever.Flow.Linear (Atom Fact evalRow addRow scaleRow Cert)

/-! ## Dense linear expressions over numbered atoms -/

/-- `Σ coeffs[k] · xₖ + const` over `Int`. -/
structure LExpr where
  coeffs : List Int := []
  const  : Int := 0
  deriving Repr, BEq, Inhabited

def LExpr.eval (ν : Atom → Int) (e : LExpr) : Int :=
  evalRow ν 0 e.coeffs + e.const

def LExpr.ofInt (c : Int) : LExpr := { coeffs := [], const := c }

def LExpr.atom (k : Nat) : LExpr := { coeffs := List.replicate k 0 ++ [1], const := 0 }

def LExpr.add (a b : LExpr) : LExpr :=
  { coeffs := addRow a.coeffs b.coeffs, const := a.const + b.const }

def LExpr.scale (c : Int) (a : LExpr) : LExpr :=
  { coeffs := scaleRow c a.coeffs, const := c * a.const }

def LExpr.sub (a b : LExpr) : LExpr := a.add (b.scale (-1))

/-- `a ≤ b` as a dense `Fact`. -/
def LExpr.le (a b : LExpr) : Fact :=
  let d := a.sub b
  { coeffs := d.coeffs, bound := -d.const }

/-- `a < b` (over `Int`, `a + 1 ≤ b`) as a dense `Fact`. -/
def LExpr.lt (a b : LExpr) : Fact :=
  let d := a.sub b
  { coeffs := d.coeffs, bound := -d.const - 1 }

/-- `a = b` as two inequalities `a ≤ b` and `b ≤ a`. -/
def LExpr.eqFacts (a b : LExpr) : List Fact := [LExpr.le a b, LExpr.le b a]

private theorem evalRow_replicate_zero (ν : Atom → Int) :
    ∀ (k n : Nat), evalRow ν k (List.replicate n 0 ++ [1]) = ν (k + n)
  | k, 0 => by simp [evalRow]
  | k, n + 1 => by
    simp only [List.replicate_succ, List.cons_append, evalRow, Int.zero_mul, Int.zero_add,
      evalRow_replicate_zero ν (k + 1) n]
    rw [show k + 1 + n = k + (n + 1) by omega]

theorem LExpr.eval_ofInt (ν : Atom → Int) (c : Int) : (LExpr.ofInt c).eval ν = c := by
  simp [LExpr.eval, LExpr.ofInt, evalRow]

theorem LExpr.eval_atom (ν : Atom → Int) (k : Nat) : (LExpr.atom k).eval ν = ν k := by
  simp [LExpr.eval, LExpr.atom, evalRow_replicate_zero]

theorem LExpr.eval_add (ν : Atom → Int) (a b : LExpr) :
    (a.add b).eval ν = a.eval ν + b.eval ν := by
  simp only [LExpr.eval, LExpr.add, Clever.Flow.Linear.evalRow_addRow]
  omega

theorem LExpr.eval_scale (ν : Atom → Int) (c : Int) (a : LExpr) :
    (a.scale c).eval ν = c * a.eval ν := by
  simp only [LExpr.eval, LExpr.scale, Clever.Flow.Linear.evalRow_scaleRow, Int.mul_add]

theorem LExpr.eval_sub (ν : Atom → Int) (a b : LExpr) :
    (a.sub b).eval ν = a.eval ν - b.eval ν := by
  simp only [LExpr.sub, LExpr.eval_add, LExpr.eval_scale]
  omega

theorem LExpr.le_holds (ν : Atom → Int) (a b : LExpr) :
    (LExpr.le a b).holds ν ↔ a.eval ν ≤ b.eval ν := by
  simp only [Fact.holds, LExpr.le]
  have h := LExpr.eval_sub ν a b
  simp only [LExpr.eval] at h ⊢
  omega

theorem LExpr.lt_holds (ν : Atom → Int) (a b : LExpr) :
    (LExpr.lt a b).holds ν ↔ a.eval ν < b.eval ν := by
  simp only [Fact.holds, LExpr.lt]
  have h := LExpr.eval_sub ν a b
  simp only [LExpr.eval] at h ⊢
  omega

/-! ## Atoms and branch state -/

/-- Exact integer meaning of each atom under an assignment `A : Env`. -/
inductive AtomDef where
  /-- Unsigned value of a `w`-bit term: `(val A t).toNat`. -/
  | tm (w : Nat) (t : Tm (.bv w))
  /-- Carry bit of `a + b` at width `w`: `((val A a).toNat + (val A b).toNat) / 2^w ∈ {0, 1}`. -/
  | addCarry (w : Nat) (a b : Tm (.bv w))
  /-- Borrow bit of `a - b` at width `w`: `1` if `a < b` else `0`. -/
  | subBorrow (w : Nat) (a b : Tm (.bv w))
  /-- Wrap quotient of `k * a` at width `w`: `(k * (val A a).toNat) / 2^w`. -/
  | mulQuot (w k : Nat) (a : Tm (.bv w))
  /-- Quotient of `a / k` (for `k > 0`): `(val A a).toNat / k`. -/
  | divQuot (w : Nat) (a : Tm (.bv w)) (k : Nat)
  /-- Remainder of `a % k` (for `k > 0`): `(val A a).toNat % k`. -/
  | remAtom (w : Nat) (a : Tm (.bv w)) (k : Nat)
  /-- Quotient for truncating `w`-bit `a` to `v` bits (`v < w`): `(val A a).toNat / 2^v`. -/
  | truncQuot (w v : Nat) (a : Tm (.bv w))
  /-- Remainder for truncating `w`-bit `a` to `v` bits: `(val A a).toNat % 2^v`. -/
  | truncRem (w v : Nat) (a : Tm (.bv w))
  deriving Repr

def AtomDef.eval (A : Env) : AtomDef → Int
  | .tm _ t => ((val A t).toNat : Int)
  | .addCarry w a b => ((((val A a).toNat + (val A b).toNat) / 2 ^ w : Nat) : Int)
  | .subBorrow _ a b => if (val A a).toNat < (val A b).toNat then 1 else 0
  | .mulQuot w k a => (((k * (val A a).toNat) / 2 ^ w : Nat) : Int)
  | .divQuot _ a k => (((val A a).toNat / k : Nat) : Int)
  | .remAtom _ a k => (((val A a).toNat % k : Nat) : Int)
  | .truncQuot _ v a => (((val A a).toNat / 2 ^ v : Nat) : Int)
  | .truncRem _ v a => (((val A a).toNat % 2 ^ v : Nat) : Int)

def evalAtoms (atoms : List AtomDef) (A : Env) (k : Atom) : Int :=
  match atoms[k]? with
  | some d => d.eval A
  | none => 0

/-- A conjunctive branch: atom definitions and linear inequalities guaranteed to hold on it. -/
structure Branch where
  atoms : List AtomDef := []
  hyps  : List Fact := []
  deriving Repr, Inhabited

/-- Every coefficient list in `cs` only references atoms `< n`. -/
def rowBounded (n : Nat) (cs : List Int) : Prop := cs.length ≤ n

theorem rowBounded_mono {n m : Nat} (h : n ≤ m) {cs : List Int} (hb : rowBounded n cs) :
    rowBounded m cs := Nat.le_trans hb h

theorem rowBounded_addRow {n : Nat} :
    ∀ {xs ys : List Int}, rowBounded n xs → rowBounded n ys → rowBounded n (addRow xs ys)
  | [], _, _, hy => hy
  | _ :: _, [], hx, _ => hx
  | _ :: xs, _ :: ys, hx, hy => by
    cases n with
    | zero => simp [rowBounded] at hx
    | succ n =>
      simp only [rowBounded, List.length_cons, Nat.succ_le_succ_iff] at hx hy ⊢
      simp only [addRow, List.length_cons, Nat.succ_le_succ_iff]
      exact rowBounded_addRow hx hy

theorem rowBounded_scaleRow {n : Nat} {c : Int} {xs : List Int} (hx : rowBounded n xs) :
    rowBounded n (scaleRow c xs) := by
  simpa [rowBounded, scaleRow] using hx

def LExpr.bounded (n : Nat) (e : LExpr) : Prop := rowBounded n e.coeffs
def factBounded (n : Nat) (f : Fact) : Prop := rowBounded n f.coeffs
def Branch.wf (b : Branch) : Prop := ∀ f ∈ b.hyps, factBounded b.atoms.length f

theorem evalRow_prefix (atoms extra : List AtomDef) (A : Env) :
    ∀ (k : Nat) (cs : List Int), k + cs.length ≤ atoms.length →
      evalRow (evalAtoms (atoms ++ extra) A) k cs = evalRow (evalAtoms atoms A) k cs
  | _, [], _ => rfl
  | k, c :: cs, h => by
    have hk : k < atoms.length := by simp at h; omega
    have hcs : (k + 1) + cs.length ≤ atoms.length := by simp at h; omega
    simp only [evalRow, evalRow_prefix atoms extra A (k + 1) cs hcs]
    simp only [evalAtoms, List.getElem?_append_left hk]

theorem LExpr.eval_prefix (atoms extra : List AtomDef) (A : Env) (e : LExpr)
    (hb : e.bounded atoms.length) :
    e.eval (evalAtoms (atoms ++ extra) A) = e.eval (evalAtoms atoms A) := by
  simp only [LExpr.eval]
  rw [evalRow_prefix atoms extra A 0 e.coeffs (by simpa [LExpr.bounded, rowBounded] using hb)]

theorem fact_holds_prefix (atoms extra : List AtomDef) (A : Env) (f : Fact)
    (hb : factBounded atoms.length f) :
    f.holds (evalAtoms (atoms ++ extra) A) ↔ f.holds (evalAtoms atoms A) := by
  simp only [Fact.holds]
  rw [evalRow_prefix atoms extra A 0 f.coeffs (by simpa [factBounded, rowBounded] using hb)]

theorem LExpr.bounded_ofInt (n : Nat) (c : Int) : (LExpr.ofInt c).bounded n := by
  simp [LExpr.bounded, LExpr.ofInt, rowBounded]

theorem LExpr.bounded_atom {n k : Nat} (hk : k < n) : (LExpr.atom k).bounded n := by
  simp [LExpr.bounded, LExpr.atom, rowBounded]; omega

theorem LExpr.bounded_add {n : Nat} {a b : LExpr} (ha : a.bounded n) (hb : b.bounded n) :
    (a.add b).bounded n := rowBounded_addRow ha hb

theorem LExpr.bounded_scale {n : Nat} {c : Int} {a : LExpr} (ha : a.bounded n) :
    (a.scale c).bounded n := rowBounded_scaleRow ha

theorem LExpr.bounded_sub {n : Nat} {a b : LExpr} (ha : a.bounded n) (hb : b.bounded n) :
    (a.sub b).bounded n := LExpr.bounded_add ha (LExpr.bounded_scale hb)

theorem LExpr.bounded_le {n : Nat} {a b : LExpr} (ha : a.bounded n) (hb : b.bounded n) :
    factBounded n (LExpr.le a b) := LExpr.bounded_sub ha hb

theorem LExpr.bounded_lt {n : Nat} {a b : LExpr} (ha : a.bounded n) (hb : b.bounded n) :
    factBounded n (LExpr.lt a b) := LExpr.bounded_sub ha hb

/-- Branch validity under `A`: every hypothesis in `b.hyps` holds for `evalAtoms b.atoms A`. -/
def Branch.sat (b : Branch) (A : Env) : Prop :=
  ∀ f ∈ b.hyps, f.holds (evalAtoms b.atoms A)

/-- Append a new atom `d` to branch `b`, returning its index and the updated branch. -/
def Branch.addAtom (b : Branch) (d : AtomDef) : Nat × Branch :=
  (b.atoms.length, { b with atoms := b.atoms ++ [d] })

/-- Append a linear hypothesis `f` to branch `b`. -/
def Branch.addHyp (b : Branch) (f : Fact) : Branch :=
  { b with hyps := b.hyps ++ [f] }

def Branch.addHyps (b : Branch) (fs : List Fact) : Branch :=
  { b with hyps := b.hyps ++ fs }

theorem Branch.addAtom_spec (b : Branch) (d : AtomDef) (A : Env)
    (hwf : b.wf) (hsat : b.sat A) :
    let (k, b') := b.addAtom d
    k = b.atoms.length ∧
    b'.atoms = b.atoms ++ [d] ∧
    b'.wf ∧
    b'.sat A ∧
    evalAtoms b'.atoms A k = d.eval A := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro f hf
    exact rowBounded_mono (by simp only [List.length_append, List.length_singleton]; omega) (hwf f hf)
  · intro f hf
    exact (fact_holds_prefix b.atoms [d] A f (hwf f hf)).2 (hsat f hf)
  · simp [evalAtoms]

theorem Branch.addHyps_spec (b : Branch) (fs : List Fact) (A : Env)
    (hwf : b.wf) (hsat : b.sat A)
    (hf_wf : ∀ f ∈ fs, factBounded b.atoms.length f)
    (hf_sat : ∀ f ∈ fs, f.holds (evalAtoms b.atoms A)) :
    (b.addHyps fs).wf ∧ (b.addHyps fs).sat A := by
  constructor
  · intro f hf
    simp only [Branch.addHyps, List.mem_append] at hf
    rcases hf with hf | hf
    · exact hwf f hf
    · exact hf_wf f hf
  · intro f hf
    simp only [Branch.addHyps, List.mem_append] at hf
    rcases hf with hf | hf
    · exact hsat f hf
    · exact hf_sat f hf

def AtomDef.beq : AtomDef → AtomDef → Bool
  | .tm w1 t1, .tm w2 t2 => if h : w1 = w2 then (h ▸ t1) == t2 else false
  | _, _ => false

theorem AtomDef.beq_tm_true {w : Nat} {t : Tm (.bv w)} :
    ∀ {d : AtomDef}, d.beq (.tm w t) = true → d = .tm w t
  | .tm w1 t1, h => by
    simp only [AtomDef.beq] at h
    split at h
    · rename_i hw; subst hw
      simp only [beq_iff_eq] at h; subst h; rfl
    · cases h
  | .addCarry .., h | .subBorrow .., h | .mulQuot .., h | .divQuot .., h
  | .remAtom .., h | .truncQuot .., h | .truncRem .., h => by simp [AtomDef.beq] at h

/-- Add an opaque `w`-bit term atom `t` (reusing its index if already interned), together
with its range `[0, 2^w - 1]` when newly added. -/
def Branch.addTmAtom (b : Branch) (w : Nat) (t : Tm (.bv w)) : LExpr × Branch :=
  match b.atoms.findIdx? (fun d => d.beq (.tm w t)) with
  | some k => (LExpr.atom k, b)
  | none =>
    let (k, b1) := b.addAtom (.tm w t)
    let e := LExpr.atom k
    let b2 := b1.addHyps [LExpr.le (LExpr.ofInt 0) e, LExpr.le e (LExpr.ofInt ((2 ^ w : Nat) - 1))]
    (e, b2)

theorem Branch.addTmAtom_spec (b : Branch) (w : Nat) (t : Tm (.bv w)) (A : Env)
    (hwf : b.wf) (hsat : b.sat A) :
    let (e, b') := b.addTmAtom w t
    (∃ extra, b'.atoms = b.atoms ++ extra) ∧
    b'.wf ∧
    b'.sat A ∧
    e.bounded b'.atoms.length ∧
    e.eval (evalAtoms b'.atoms A) = ((val A t).toNat : Int) := by
  unfold Branch.addTmAtom
  cases hk : b.atoms.findIdx? (fun d => d.beq (.tm w t)) with
  | some k =>
    have hlt : k < b.atoms.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hk).1
    have hpred := (List.findIdx?_eq_some_iff_getElem.mp hk).2.1
    have hget : b.atoms[k]? = some (.tm w t) := by
      rw [List.getElem?_eq_getElem hlt]
      exact congrArg some (AtomDef.beq_tm_true hpred)
    refine ⟨⟨[], by simp⟩, hwf, hsat, LExpr.bounded_atom hlt, ?_⟩
    simp [LExpr.eval_atom, evalAtoms, hget, AtomDef.eval]
  | none =>
    simp only [Branch.addAtom]
    have hw1 : ({ atoms := b.atoms ++ [AtomDef.tm w t], hyps := b.hyps } : Branch).wf :=
      fun f hf => rowBounded_mono (by simp only [List.length_append, List.length_singleton]; omega) (hwf f hf)
    have hs1 : ({ atoms := b.atoms ++ [AtomDef.tm w t], hyps := b.hyps } : Branch).sat A :=
      fun f hf => (fact_holds_prefix b.atoms [AtomDef.tm w t] A f (hwf f hf)).2 (hsat f hf)
    have hk_lt : b.atoms.length < (b.atoms ++ [AtomDef.tm w t]).length := by simp
    have hb_e : (LExpr.atom b.atoms.length).bounded (b.atoms ++ [AtomDef.tm w t]).length :=
      LExpr.bounded_atom hk_lt
    have hv : (LExpr.atom b.atoms.length).eval (evalAtoms (b.atoms ++ [AtomDef.tm w t]) A) =
        ((val A t).toNat : Int) := by
      simp [LExpr.eval_atom, evalAtoms, AtomDef.eval]
    have hlt := (val A t).isLt
    let fs := [LExpr.le (LExpr.ofInt 0) (LExpr.atom b.atoms.length),
      LExpr.le (LExpr.atom b.atoms.length) (LExpr.ofInt ((2 ^ w : Nat) - 1))]
    have hhyps := Branch.addHyps_spec { atoms := b.atoms ++ [AtomDef.tm w t], hyps := b.hyps } fs A hw1 hs1 (by
      intro f hf; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact LExpr.bounded_le (LExpr.bounded_ofInt _ _) hb_e
      · exact LExpr.bounded_le hb_e (LExpr.bounded_ofInt _ _)) (by
      intro f hf; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · rw [LExpr.le_holds, LExpr.eval_ofInt, hv]; omega
      · rw [LExpr.le_holds, LExpr.eval_ofInt, hv]; omega)
    exact ⟨⟨[AtomDef.tm w t], rfl⟩, hhyps.1, hhyps.2, hb_e, hv⟩

/-! ## Extracting linear expressions from `Tm (.bv w)` -/

/-- Check whether `n` is `2^k - 1` (a low-bit mask), returning `some (2^k)` if so. -/
def maskModulus? (n : Nat) : Option Nat :=
  let m := n + 1
  if m > 0 && (m &&& (m - 1)) == 0 then some m else none

/-- Helper: add a division-with-remainder relation `ea = d * eq + er, 0 ≤ eq, 0 ≤ er ≤ d - 1`
where `d > 0`, returning `(eq, er, b')`. -/
def addDivRem (b : Branch) (ea : LExpr) (d : Nat) (qDef rDef : AtomDef) : LExpr × LExpr × Branch :=
  let (kq, b1) := b.addAtom qDef
  let (kr, b2) := b1.addAtom rDef
  let eq := LExpr.atom kq
  let er := LExpr.atom kr
  let b3 := b2.addHyps (
    LExpr.eqFacts ea ((eq.scale (d : Int)).add er) ++
    [LExpr.le (LExpr.ofInt 0) eq,
     LExpr.le (LExpr.ofInt 0) er,
     LExpr.le er (LExpr.ofInt ((d : Int) - 1))])
  (eq, er, b3)

theorem addDivRem_spec (A : Env) (b : Branch) (ea : LExpr) (n d : Nat) (hd : 0 < d)
    (qDef rDef : AtomDef)
    (hwf : b.wf) (hsat : b.sat A)
    (hea_b : ea.bounded b.atoms.length)
    (hea_v : ea.eval (evalAtoms b.atoms A) = (n : Int))
    (hq_def : qDef.eval A = ((n / d : Nat) : Int))
    (hr_def : rDef.eval A = ((n % d : Nat) : Int)) :
    (addDivRem b ea d qDef rDef).2.2.atoms = b.atoms ++ [qDef, rDef] ∧
    (addDivRem b ea d qDef rDef).2.2.wf ∧
    (addDivRem b ea d qDef rDef).2.2.sat A ∧
    (addDivRem b ea d qDef rDef).1.bounded (addDivRem b ea d qDef rDef).2.2.atoms.length ∧
    (addDivRem b ea d qDef rDef).2.1.bounded (addDivRem b ea d qDef rDef).2.2.atoms.length ∧
    (addDivRem b ea d qDef rDef).1.eval (evalAtoms (addDivRem b ea d qDef rDef).2.2.atoms A) = ((n / d : Nat) : Int) ∧
    (addDivRem b ea d qDef rDef).2.1.eval (evalAtoms (addDivRem b ea d qDef rDef).2.2.atoms A) = ((n % d : Nat) : Int) := by
  simp only [addDivRem, Branch.addAtom, Branch.addHyps]
  have hw1 : ({ atoms := b.atoms ++ [qDef], hyps := b.hyps } : Branch).wf :=
    fun f hf => rowBounded_mono (by simp only [List.length_append, List.length_singleton]; omega) (hwf f hf)
  have hs1 : ({ atoms := b.atoms ++ [qDef], hyps := b.hyps } : Branch).sat A :=
    fun f hf => (fact_holds_prefix b.atoms [qDef] A f (hwf f hf)).2 (hsat f hf)
  have hw2 : ({ atoms := b.atoms ++ [qDef] ++ [rDef], hyps := b.hyps } : Branch).wf :=
    fun f hf => rowBounded_mono (by simp only [List.length_append, List.length_singleton]; omega) (hw1 f hf)
  have hs2 : ({ atoms := b.atoms ++ [qDef] ++ [rDef], hyps := b.hyps } : Branch).sat A :=
    fun f hf => (fact_holds_prefix (b.atoms ++ [qDef]) [rDef] A f (hw1 f hf)).2 (hs1 f hf)
  have hcat : b.atoms ++ [qDef] ++ [rDef] = b.atoms ++ [qDef, rDef] := by simp [List.append_assoc]
  have hlen : (b.atoms ++ [qDef] ++ [rDef]).length = b.atoms.length + 2 := by simp
  have hea_b' : ea.bounded (b.atoms ++ [qDef] ++ [rDef]).length :=
    rowBounded_mono (by omega) hea_b
  have heq_b : (LExpr.atom b.atoms.length).bounded (b.atoms ++ [qDef] ++ [rDef]).length :=
    LExpr.bounded_atom (by omega)
  have her_b : (LExpr.atom (b.atoms ++ [qDef]).length).bounded (b.atoms ++ [qDef] ++ [rDef]).length :=
    LExpr.bounded_atom (by simp)
  have hea_v' : ea.eval (evalAtoms (b.atoms ++ [qDef] ++ [rDef]) A) = (n : Int) := by
    rw [hcat, LExpr.eval_prefix b.atoms [qDef, rDef] A ea hea_b, hea_v]
  have hq_v : (LExpr.atom b.atoms.length).eval (evalAtoms (b.atoms ++ [qDef] ++ [rDef]) A) =
      ((n / d : Nat) : Int) := by
    rw [LExpr.eval_atom, hcat, evalAtoms, List.getElem?_append_right (Nat.le_refl _)]
    simp [hq_def]
  have hr_v : (LExpr.atom (b.atoms ++ [qDef]).length).eval (evalAtoms (b.atoms ++ [qDef] ++ [rDef]) A) =
      ((n % d : Nat) : Int) := by
    rw [LExpr.eval_atom, evalAtoms, List.getElem?_append_right (Nat.le_refl _)]
    simp [hr_def]
  have hdiv := Nat.div_add_mod n d
  have hmod_lt := Nat.mod_lt n hd
  have hmul : (d : Int) * ((n / d : Nat) : Int) = ((d * (n / d) : Nat) : Int) := by
    simp [Int.natCast_mul]
  let fs := LExpr.eqFacts ea (((LExpr.atom b.atoms.length).scale (d : Int)).add (LExpr.atom (b.atoms ++ [qDef]).length)) ++
    [LExpr.le (LExpr.ofInt 0) (LExpr.atom b.atoms.length),
     LExpr.le (LExpr.ofInt 0) (LExpr.atom (b.atoms ++ [qDef]).length),
     LExpr.le (LExpr.atom (b.atoms ++ [qDef]).length) (LExpr.ofInt ((d : Int) - 1))]
  have hhyps := Branch.addHyps_spec { atoms := b.atoms ++ [qDef] ++ [rDef], hyps := b.hyps } fs A hw2 hs2
    (by
      intro f hf
      simp only [fs, LExpr.eqFacts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with (rfl | rfl) | (rfl | rfl | rfl)
      · exact LExpr.bounded_le hea_b' (LExpr.bounded_add (LExpr.bounded_scale heq_b) her_b)
      · exact LExpr.bounded_le (LExpr.bounded_add (LExpr.bounded_scale heq_b) her_b) hea_b'
      · exact LExpr.bounded_le (LExpr.bounded_ofInt _ _) heq_b
      · exact LExpr.bounded_le (LExpr.bounded_ofInt _ _) her_b
      · exact LExpr.bounded_le her_b (LExpr.bounded_ofInt _ _))
    (by
      intro f hf
      simp only [fs, LExpr.eqFacts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with (rfl | rfl) | (rfl | rfl | rfl)
      · rw [LExpr.le_holds, LExpr.eval_add, LExpr.eval_scale, hea_v', hq_v, hr_v, hmul]; omega
      · rw [LExpr.le_holds, LExpr.eval_add, LExpr.eval_scale, hea_v', hq_v, hr_v, hmul]; omega
      · rw [LExpr.le_holds, LExpr.eval_ofInt, hq_v]; exact Int.natCast_nonneg _
      · rw [LExpr.le_holds, LExpr.eval_ofInt, hr_v]; exact Int.natCast_nonneg _
      · rw [LExpr.le_holds, LExpr.eval_ofInt, hr_v]; omega)
  exact ⟨hcat, hhyps.1, hhyps.2, heq_b, her_b, hq_v, hr_v⟩

/-- Helper: add a constant multiplication modulo `2^w`: `res = km * ea - 2^w * eq`. -/
def addMulConst (b : Branch) (ea : LExpr) (w km : Nat) (x : Tm (.bv w)) : LExpr × Branch :=
  let (kq, b1) := b.addAtom (.mulQuot w km x)
  let eq := LExpr.atom kq
  let M : Int := (2 ^ w : Nat)
  let res := (ea.scale (km : Int)).sub (eq.scale M)
  let b2 := b1.addHyps [
    LExpr.le (LExpr.ofInt 0) eq,
    LExpr.le (LExpr.ofInt 0) res,
    LExpr.le res (LExpr.ofInt (M - 1))]
  (res, b2)

theorem addMulConst_spec (A : Env) (b : Branch) (ea : LExpr) (w km : Nat) (x : Tm (.bv w))
    (hwf : b.wf) (hsat : b.sat A)
    (hea_b : ea.bounded b.atoms.length)
    (hea_v : ea.eval (evalAtoms b.atoms A) = ((val A x).toNat : Int)) :
    (addMulConst b ea w km x).2.atoms = b.atoms ++ [AtomDef.mulQuot w km x] ∧
    (addMulConst b ea w km x).2.wf ∧
    (addMulConst b ea w km x).2.sat A ∧
    (addMulConst b ea w km x).1.bounded (addMulConst b ea w km x).2.atoms.length ∧
    (addMulConst b ea w km x).1.eval (evalAtoms (addMulConst b ea w km x).2.atoms A) =
      ((km * (val A x).toNat % 2 ^ w : Nat) : Int) := by
  simp only [addMulConst, Branch.addAtom, Branch.addHyps]
  have hw1 : ({ atoms := b.atoms ++ [AtomDef.mulQuot w km x], hyps := b.hyps } : Branch).wf :=
    fun f hf => rowBounded_mono (by simp only [List.length_append, List.length_singleton]; omega) (hwf f hf)
  have hs1 : ({ atoms := b.atoms ++ [AtomDef.mulQuot w km x], hyps := b.hyps } : Branch).sat A :=
    fun f hf => (fact_holds_prefix b.atoms [AtomDef.mulQuot w km x] A f (hwf f hf)).2 (hsat f hf)
  have hlen : (b.atoms ++ [AtomDef.mulQuot w km x]).length = b.atoms.length + 1 := by simp
  have hea_b' : ea.bounded (b.atoms ++ [AtomDef.mulQuot w km x]).length :=
    rowBounded_mono (by omega) hea_b
  have heq_b : (LExpr.atom b.atoms.length).bounded (b.atoms ++ [AtomDef.mulQuot w km x]).length :=
    LExpr.bounded_atom (by omega)
  let res := (ea.scale (km : Int)).sub ((LExpr.atom b.atoms.length).scale ((2 ^ w : Nat) : Int))
  have hres_b : res.bounded (b.atoms ++ [AtomDef.mulQuot w km x]).length :=
    LExpr.bounded_sub (LExpr.bounded_scale hea_b') (LExpr.bounded_scale heq_b)
  have hea_v' : ea.eval (evalAtoms (b.atoms ++ [AtomDef.mulQuot w km x]) A) = ((val A x).toNat : Int) := by
    rw [LExpr.eval_prefix b.atoms [AtomDef.mulQuot w km x] A ea hea_b, hea_v]
  have heq_v : (LExpr.atom b.atoms.length).eval (evalAtoms (b.atoms ++ [AtomDef.mulQuot w km x]) A) =
      ((km * (val A x).toNat / 2 ^ w : Nat) : Int) := by
    rw [LExpr.eval_atom, evalAtoms, List.getElem?_append_right (Nat.le_refl _)]
    simp [AtomDef.eval]
  have hdiv := Nat.div_add_mod (km * (val A x).toNat) (2 ^ w)
  have hmod_lt := Nat.mod_lt (km * (val A x).toNat) (Nat.two_pow_pos w)
  have hres_v : res.eval (evalAtoms (b.atoms ++ [AtomDef.mulQuot w km x]) A) =
      ((km * (val A x).toNat % 2 ^ w : Nat) : Int) := by
    simp only [res, LExpr.eval_sub, LExpr.eval_scale, hea_v', heq_v]
    have h1 : (km : Int) * ((val A x).toNat : Int) = ((km * (val A x).toNat : Nat) : Int) := by
      simp [Int.natCast_mul]
    have h2 : ((2 ^ w : Nat) : Int) * ((km * (val A x).toNat / 2 ^ w : Nat) : Int) =
        (((2 ^ w) * (km * (val A x).toNat / 2 ^ w) : Nat) : Int) := by
      simp [Int.natCast_mul]
    rw [h1, h2]; omega
  let fs := [LExpr.le (LExpr.ofInt 0) (LExpr.atom b.atoms.length),
    LExpr.le (LExpr.ofInt 0) res,
    LExpr.le res (LExpr.ofInt (((2 ^ w : Nat) : Int) - 1))]
  have hhyps := Branch.addHyps_spec { atoms := b.atoms ++ [AtomDef.mulQuot w km x], hyps := b.hyps } fs A hw1 hs1
    (by
      intro f hf; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact LExpr.bounded_le (LExpr.bounded_ofInt _ _) heq_b
      · exact LExpr.bounded_le (LExpr.bounded_ofInt _ _) hres_b
      · exact LExpr.bounded_le hres_b (LExpr.bounded_ofInt _ _))
    (by
      intro f hf; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · rw [LExpr.le_holds, LExpr.eval_ofInt, heq_v]; exact Int.natCast_nonneg _
      · rw [LExpr.le_holds, LExpr.eval_ofInt, hres_v]; exact Int.natCast_nonneg _
      · rw [LExpr.le_holds, LExpr.eval_ofInt, hres_v]; omega)
  exact ⟨trivial, hhyps.1, hhyps.2, hres_b, hres_v⟩

/-- Helper: add wrapping addition `res = ea + eb - 2^w * carry`. -/
def addWrapAdd (b : Branch) (ea eb : LExpr) (w : Nat) (a b' : Tm (.bv w)) : LExpr × Branch :=
  let (kc, b1) := b.addAtom (.addCarry w a b')
  let ec := LExpr.atom kc
  let M : Int := (2 ^ w : Nat)
  let res := (ea.add eb).sub (ec.scale M)
  let b2 := b1.addHyps [
    LExpr.le (LExpr.ofInt 0) ec,
    LExpr.le ec (LExpr.ofInt 1),
    LExpr.le (LExpr.ofInt 0) res,
    LExpr.le res (LExpr.ofInt (M - 1))]
  (res, b2)

theorem addWrapAdd_spec (A : Env) (b : Branch) (ea eb : LExpr) (w : Nat) (a b' : Tm (.bv w))
    (hwf : b.wf) (hsat : b.sat A)
    (hea_b : ea.bounded b.atoms.length) (heb_b : eb.bounded b.atoms.length)
    (hea_v : ea.eval (evalAtoms b.atoms A) = ((val A a).toNat : Int))
    (heb_v : eb.eval (evalAtoms b.atoms A) = ((val A b').toNat : Int)) :
    (addWrapAdd b ea eb w a b').2.atoms = b.atoms ++ [AtomDef.addCarry w a b'] ∧
    (addWrapAdd b ea eb w a b').2.wf ∧
    (addWrapAdd b ea eb w a b').2.sat A ∧
    (addWrapAdd b ea eb w a b').1.bounded (addWrapAdd b ea eb w a b').2.atoms.length ∧
    (addWrapAdd b ea eb w a b').1.eval (evalAtoms (addWrapAdd b ea eb w a b').2.atoms A) =
      (((val A a + val A b').toNat : Nat) : Int) := by
  simp only [addWrapAdd, Branch.addAtom, Branch.addHyps]
  have hw1 : ({ atoms := b.atoms ++ [AtomDef.addCarry w a b'], hyps := b.hyps } : Branch).wf :=
    fun f hf => rowBounded_mono (by simp only [List.length_append, List.length_singleton]; omega) (hwf f hf)
  have hs1 : ({ atoms := b.atoms ++ [AtomDef.addCarry w a b'], hyps := b.hyps } : Branch).sat A :=
    fun f hf => (fact_holds_prefix b.atoms [AtomDef.addCarry w a b'] A f (hwf f hf)).2 (hsat f hf)
  have hlen : (b.atoms ++ [AtomDef.addCarry w a b']).length = b.atoms.length + 1 := by simp
  have hea_b' : ea.bounded (b.atoms ++ [AtomDef.addCarry w a b']).length := rowBounded_mono (by omega) hea_b
  have heb_b' : eb.bounded (b.atoms ++ [AtomDef.addCarry w a b']).length := rowBounded_mono (by omega) heb_b
  have hec_b : (LExpr.atom b.atoms.length).bounded (b.atoms ++ [AtomDef.addCarry w a b']).length :=
    LExpr.bounded_atom (by omega)
  let res := (ea.add eb).sub ((LExpr.atom b.atoms.length).scale ((2 ^ w : Nat) : Int))
  have hres_b : res.bounded (b.atoms ++ [AtomDef.addCarry w a b']).length :=
    LExpr.bounded_sub (LExpr.bounded_add hea_b' heb_b') (LExpr.bounded_scale hec_b)
  have hea_v' : ea.eval (evalAtoms (b.atoms ++ [AtomDef.addCarry w a b']) A) = ((val A a).toNat : Int) := by
    rw [LExpr.eval_prefix b.atoms [AtomDef.addCarry w a b'] A ea hea_b, hea_v]
  have heb_v' : eb.eval (evalAtoms (b.atoms ++ [AtomDef.addCarry w a b']) A) = ((val A b').toNat : Int) := by
    rw [LExpr.eval_prefix b.atoms [AtomDef.addCarry w a b'] A eb heb_b, heb_v]
  have hec_v : (LExpr.atom b.atoms.length).eval (evalAtoms (b.atoms ++ [AtomDef.addCarry w a b']) A) =
      ((((val A a).toNat + (val A b').toNat) / 2 ^ w : Nat) : Int) := by
    rw [LExpr.eval_atom, evalAtoms, List.getElem?_append_right (Nat.le_refl _)]
    simp [AtomDef.eval]
  have hlt_a := (val A a).isLt
  have hlt_b := (val A b').isLt
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  have hdiv := Nat.div_add_mod ((val A a).toNat + (val A b').toNat) (2 ^ w)
  have hmod_lt := Nat.mod_lt ((val A a).toNat + (val A b').toNat) hpos
  have hmul : ((2 ^ w : Nat) : Int) * ((((val A a).toNat + (val A b').toNat) / 2 ^ w : Nat) : Int) =
      (((2 ^ w) * (((val A a).toNat + (val A b').toNat) / 2 ^ w) : Nat) : Int) := by
    simp [Int.natCast_mul]
  have hres_v : res.eval (evalAtoms (b.atoms ++ [AtomDef.addCarry w a b']) A) =
      (((val A a + val A b').toNat : Nat) : Int) := by
    simp only [res, LExpr.eval_sub, LExpr.eval_add, LExpr.eval_scale, hea_v', heb_v', hec_v, hmul, BitVec.toNat_add]
    omega
  have hsum_lt := (val A a + val A b').isLt
  let fs := [LExpr.le (LExpr.ofInt 0) (LExpr.atom b.atoms.length),
    LExpr.le (LExpr.atom b.atoms.length) (LExpr.ofInt 1),
    LExpr.le (LExpr.ofInt 0) res,
    LExpr.le res (LExpr.ofInt (((2 ^ w : Nat) : Int) - 1))]
  have hhyps := Branch.addHyps_spec { atoms := b.atoms ++ [AtomDef.addCarry w a b'], hyps := b.hyps } fs A hw1 hs1
    (by
      intro f hf; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact LExpr.bounded_le (LExpr.bounded_ofInt _ _) hec_b
      · exact LExpr.bounded_le hec_b (LExpr.bounded_ofInt _ _)
      · exact LExpr.bounded_le (LExpr.bounded_ofInt _ _) hres_b
      · exact LExpr.bounded_le hres_b (LExpr.bounded_ofInt _ _))
    (by
      intro f hf; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · rw [LExpr.le_holds, LExpr.eval_ofInt, hec_v]; exact Int.natCast_nonneg _
      · rw [LExpr.le_holds, LExpr.eval_ofInt, hec_v]
        have hlt2 : ((val A a).toNat + (val A b').toNat) / 2 ^ w < 2 :=
          (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
        omega
      · rw [LExpr.le_holds, LExpr.eval_ofInt, hres_v]; exact Int.natCast_nonneg _
      · rw [LExpr.le_holds, LExpr.eval_ofInt, hres_v]; omega)
  exact ⟨trivial, hhyps.1, hhyps.2, hres_b, hres_v⟩

/-- Helper: add wrapping subtraction `res = ea - eb + 2^w * borrow`. -/
def addWrapSub (b : Branch) (ea eb : LExpr) (w : Nat) (a b' : Tm (.bv w)) : LExpr × Branch :=
  let (kb, b1) := b.addAtom (.subBorrow w a b')
  let ebw := LExpr.atom kb
  let M : Int := (2 ^ w : Nat)
  let res := (ea.sub eb).add (ebw.scale M)
  let b2 := b1.addHyps [
    LExpr.le (LExpr.ofInt 0) ebw,
    LExpr.le ebw (LExpr.ofInt 1),
    LExpr.le (LExpr.ofInt 0) res,
    LExpr.le res (LExpr.ofInt (M - 1))]
  (res, b2)

theorem addWrapSub_spec (A : Env) (b : Branch) (ea eb : LExpr) (w : Nat) (a b' : Tm (.bv w))
    (hwf : b.wf) (hsat : b.sat A)
    (hea_b : ea.bounded b.atoms.length) (heb_b : eb.bounded b.atoms.length)
    (hea_v : ea.eval (evalAtoms b.atoms A) = ((val A a).toNat : Int))
    (heb_v : eb.eval (evalAtoms b.atoms A) = ((val A b').toNat : Int)) :
    (addWrapSub b ea eb w a b').2.atoms = b.atoms ++ [AtomDef.subBorrow w a b'] ∧
    (addWrapSub b ea eb w a b').2.wf ∧
    (addWrapSub b ea eb w a b').2.sat A ∧
    (addWrapSub b ea eb w a b').1.bounded (addWrapSub b ea eb w a b').2.atoms.length ∧
    (addWrapSub b ea eb w a b').1.eval (evalAtoms (addWrapSub b ea eb w a b').2.atoms A) =
      (((val A a - val A b').toNat : Nat) : Int) := by
  simp only [addWrapSub, Branch.addAtom, Branch.addHyps]
  have hw1 : ({ atoms := b.atoms ++ [AtomDef.subBorrow w a b'], hyps := b.hyps } : Branch).wf :=
    fun f hf => rowBounded_mono (by simp only [List.length_append, List.length_singleton]; omega) (hwf f hf)
  have hs1 : ({ atoms := b.atoms ++ [AtomDef.subBorrow w a b'], hyps := b.hyps } : Branch).sat A :=
    fun f hf => (fact_holds_prefix b.atoms [AtomDef.subBorrow w a b'] A f (hwf f hf)).2 (hsat f hf)
  have hlen : (b.atoms ++ [AtomDef.subBorrow w a b']).length = b.atoms.length + 1 := by simp
  have hea_b' : ea.bounded (b.atoms ++ [AtomDef.subBorrow w a b']).length := rowBounded_mono (by omega) hea_b
  have heb_b' : eb.bounded (b.atoms ++ [AtomDef.subBorrow w a b']).length := rowBounded_mono (by omega) heb_b
  have hebw_b : (LExpr.atom b.atoms.length).bounded (b.atoms ++ [AtomDef.subBorrow w a b']).length :=
    LExpr.bounded_atom (by omega)
  let res := (ea.sub eb).add ((LExpr.atom b.atoms.length).scale ((2 ^ w : Nat) : Int))
  have hres_b : res.bounded (b.atoms ++ [AtomDef.subBorrow w a b']).length :=
    LExpr.bounded_add (LExpr.bounded_sub hea_b' heb_b') (LExpr.bounded_scale hebw_b)
  have hea_v' : ea.eval (evalAtoms (b.atoms ++ [AtomDef.subBorrow w a b']) A) = ((val A a).toNat : Int) := by
    rw [LExpr.eval_prefix b.atoms [AtomDef.subBorrow w a b'] A ea hea_b, hea_v]
  have heb_v' : eb.eval (evalAtoms (b.atoms ++ [AtomDef.subBorrow w a b']) A) = ((val A b').toNat : Int) := by
    rw [LExpr.eval_prefix b.atoms [AtomDef.subBorrow w a b'] A eb heb_b, heb_v]
  have hebw_v : (LExpr.atom b.atoms.length).eval (evalAtoms (b.atoms ++ [AtomDef.subBorrow w a b']) A) =
      (if (val A a).toNat < (val A b').toNat then 1 else 0) := by
    rw [LExpr.eval_atom, evalAtoms, List.getElem?_append_right (Nat.le_refl _)]
    simp [AtomDef.eval]
  have hlt_a := (val A a).isLt
  have hlt_b := (val A b').isLt
  have hres_v : res.eval (evalAtoms (b.atoms ++ [AtomDef.subBorrow w a b']) A) =
      (((val A a - val A b').toNat : Nat) : Int) := by
    simp only [res, LExpr.eval_add, LExpr.eval_sub, LExpr.eval_scale, hea_v', heb_v', hebw_v, BitVec.toNat_sub]
    split
    · rename_i hlt
      have hmod : (2 ^ w - (val A b').toNat + (val A a).toNat) % 2 ^ w =
          2 ^ w - (val A b').toNat + (val A a).toNat := Nat.mod_eq_of_lt (by omega)
      rw [hmod]; omega
    · rename_i hge
      have hmod : (2 ^ w - (val A b').toNat + (val A a).toNat) % 2 ^ w =
          (val A a).toNat - (val A b').toNat := by
        have : 2 ^ w - (val A b').toNat + (val A a).toNat =
            ((val A a).toNat - (val A b').toNat) + 2 ^ w := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; omega
  have hsub_lt := (val A a - val A b').isLt
  let fs := [LExpr.le (LExpr.ofInt 0) (LExpr.atom b.atoms.length),
    LExpr.le (LExpr.atom b.atoms.length) (LExpr.ofInt 1),
    LExpr.le (LExpr.ofInt 0) res,
    LExpr.le res (LExpr.ofInt (((2 ^ w : Nat) : Int) - 1))]
  have hhyps := Branch.addHyps_spec { atoms := b.atoms ++ [AtomDef.subBorrow w a b'], hyps := b.hyps } fs A hw1 hs1
    (by
      intro f hf; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact LExpr.bounded_le (LExpr.bounded_ofInt _ _) hebw_b
      · exact LExpr.bounded_le hebw_b (LExpr.bounded_ofInt _ _)
      · exact LExpr.bounded_le (LExpr.bounded_ofInt _ _) hres_b
      · exact LExpr.bounded_le hres_b (LExpr.bounded_ofInt _ _))
    (by
      intro f hf; simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · rw [LExpr.le_holds, LExpr.eval_ofInt, hebw_v]; split <;> omega
      · rw [LExpr.le_holds, LExpr.eval_ofInt, hebw_v]; split <;> omega
      · rw [LExpr.le_holds, LExpr.eval_ofInt, hres_v]; exact Int.natCast_nonneg _
      · rw [LExpr.le_holds, LExpr.eval_ofInt, hres_v]; omega)
  exact ⟨trivial, hhyps.1, hhyps.2, hres_b, hres_v⟩

/-- Extract a linear expression (with exact integer value equal to `(val A t).toNat`) and
any auxiliary atoms/range constraints added to `b`. -/
def linWord (b : Branch) : Tm (.bv w) → LExpr × Branch
  | .lit w n => (LExpr.ofInt ((n % 2 ^ w : Nat) : Int), b)
  | .cast (w := u) v a =>
    if u ≤ v then
      linWord b a
    else
      let (ea, b1) := linWord b a
      let (_, er, b2) := addDivRem b1 ea (2 ^ v) (.truncQuot u v a) (.truncRem u v a)
      (er, b2)
  | .bin op a b' =>
    match op with
    | .add =>
      let (ea, b1) := linWord b a
      let (eb, b2) := linWord b1 b'
      addWrapAdd b2 ea eb w a b'
    | .sub =>
      let (ea, b1) := linWord b a
      let (eb, b2) := linWord b1 b'
      addWrapSub b2 ea eb w a b'
    | .mul =>
      match a, b' with
      | .lit _ k, x =>
        let (ea, b1) := linWord b x
        addMulConst b1 ea w (k % 2 ^ w) x
      | x, .lit _ k =>
        let (ea, b1) := linWord b x
        addMulConst b1 ea w (k % 2 ^ w) x
      | x, y => b.addTmAtom w (.bin .mul x y)
    | .udiv =>
      match b' with
      | .lit _ k =>
        let km := k % 2 ^ w
        if km == 0 then
          (LExpr.ofInt 0, b)
        else
          let (ea, b1) := linWord b a
          let (eq, _, b2) := addDivRem b1 ea km (.divQuot w a km) (.remAtom w a km)
          (eq, b2)
      | y => b.addTmAtom w (.bin .udiv a y)
    | .urem =>
      match b' with
      | .lit _ k =>
        let km := k % 2 ^ w
        if km == 0 then
          linWord b a
        else
          let (ea, b1) := linWord b a
          let (_, er, b2) := addDivRem b1 ea km (.divQuot w a km) (.remAtom w a km)
          (er, b2)
      | y => b.addTmAtom w (.bin .urem a y)
    | .lshr =>
      match b' with
      | .lit _ s =>
        let sm := s % 2 ^ w
        if sm < w then
          let (ea, b1) := linWord b a
          let d := 2 ^ sm
          let (eq, _, b2) := addDivRem b1 ea d (.divQuot w a d) (.remAtom w a d)
          (eq, b2)
        else
          (LExpr.ofInt 0, b)
      | y => b.addTmAtom w (.bin .lshr a y)
    | .shl =>
      match b' with
      | .lit _ s =>
        let sm := s % 2 ^ w
        if sm < w then
          let (ea, b1) := linWord b a
          addMulConst b1 ea w (2 ^ sm) a
        else
          (LExpr.ofInt 0, b)
      | y => b.addTmAtom w (.bin .shl a y)
    | .and => b.addTmAtom w (.bin .and a b')
    | .or => b.addTmAtom w (.bin .or a b')
    | .xor => b.addTmAtom w (.bin .xor a b')
  | .assert _ a => linWord b a
  | .seq _ a => linWord b a
  | .var i v => b.addTmAtom v (.var i v)
  | .not a => b.addTmAtom w (.not a)
  | .extract lo len a => b.addTmAtom len (.extract lo len a)
  | .ite c a d => b.addTmAtom w (.ite c a d)

theorem linWord_spec {w : Nat} (A : Env) :
    ∀ (t : Tm (.bv w)) (b : Branch), b.wf → b.sat A →
      let (e, b') := linWord b t
      (∃ extra, b'.atoms = b.atoms ++ extra) ∧
      b'.wf ∧
      b'.sat A ∧
      e.bounded b'.atoms.length ∧
      e.eval (evalAtoms b'.atoms A) = ((val A t).toNat : Int)
  | .lit w n, b, hwf, hsat => by
    simp only [linWord]
    refine ⟨⟨[], by simp⟩, hwf, hsat, LExpr.bounded_ofInt _ _, ?_⟩
    simp [LExpr.eval_ofInt, val, BitVec.toNat_ofNat]
  | .assert _ a, b, hwf, hsat => by
    simpa [linWord, val] using linWord_spec A a b hwf hsat
  | .seq _ a, b, hwf, hsat => by
    simpa [linWord, val] using linWord_spec A a b hwf hsat
  | .cast (w := u) v a, b, hwf, hsat => by
    simp only [linWord]
    split
    · rename_i huv
      have ha := linWord_spec A a b hwf hsat
      rcases ha with ⟨hp, hw1, hs1, hb1, hv1⟩
      refine ⟨hp, hw1, hs1, hb1, ?_⟩
      rw [hv1]; simp only [val, BitVec.toNat_setWidth]
      have hlt : (val A a).toNat < 2 ^ u := (val A a).isLt
      have hpow : 2 ^ u ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) huv
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow)]
    · have ha := linWord_spec A a b hwf hsat
      rcases ha with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
      have hd := addDivRem_spec A (linWord b a).2 (linWord b a).1 (val A a).toNat (2 ^ v)
        (Nat.two_pow_pos v) (.truncQuot u v a) (.truncRem u v a) hw1 hs1 hb1 hv1 rfl rfl
      rcases hd with ⟨he2, hw2, hs2, _, hrb, _, hrv⟩
      refine ⟨⟨e1 ++ [AtomDef.truncQuot u v a, AtomDef.truncRem u v a],
        by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hrb, ?_⟩
      simpa [val, BitVec.toNat_setWidth] using hrv
  | .bin op a b', b, hwf, hsat => by
    cases op with
    | add =>
      simp only [linWord]
      have ha := linWord_spec A a b hwf hsat
      rcases ha with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
      have hb_res := linWord_spec A b' (linWord b a).2 hw1 hs1
      rcases hb_res with ⟨⟨e2, he2⟩, hw2, hs2, hb2, hv2⟩
      have hlen : (linWord b a).2.atoms.length ≤ (linWord (linWord b a).2 b').2.atoms.length := by
        rw [he2, List.length_append]; omega
      have hea_b : (linWord b a).1.bounded (linWord (linWord b a).2 b').2.atoms.length :=
        rowBounded_mono hlen hb1
      have hea_v : (linWord b a).1.eval (evalAtoms (linWord (linWord b a).2 b').2.atoms A) =
          ((val A a).toNat : Int) := by
        rw [he2, LExpr.eval_prefix (linWord b a).2.atoms e2 A (linWord b a).1 hb1, hv1]
      have hw := addWrapAdd_spec A (linWord (linWord b a).2 b').2 (linWord b a).1
        (linWord (linWord b a).2 b').1 w a b' hw2 hs2 hea_b hb2 hea_v hv2
      rcases hw with ⟨he3, hw3, hs3, hrb, hrv⟩
      exact ⟨⟨e1 ++ e2 ++ [AtomDef.addCarry w a b'],
        by rw [he3, he2, he1]; simp [List.append_assoc]⟩, hw3, hs3, hrb, hrv⟩
    | sub =>
      simp only [linWord]
      have ha := linWord_spec A a b hwf hsat
      rcases ha with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
      have hb_res := linWord_spec A b' (linWord b a).2 hw1 hs1
      rcases hb_res with ⟨⟨e2, he2⟩, hw2, hs2, hb2, hv2⟩
      have hlen : (linWord b a).2.atoms.length ≤ (linWord (linWord b a).2 b').2.atoms.length := by
        rw [he2, List.length_append]; omega
      have hea_b : (linWord b a).1.bounded (linWord (linWord b a).2 b').2.atoms.length :=
        rowBounded_mono hlen hb1
      have hea_v : (linWord b a).1.eval (evalAtoms (linWord (linWord b a).2 b').2.atoms A) =
          ((val A a).toNat : Int) := by
        rw [he2, LExpr.eval_prefix (linWord b a).2.atoms e2 A (linWord b a).1 hb1, hv1]
      have hw := addWrapSub_spec A (linWord (linWord b a).2 b').2 (linWord b a).1
        (linWord (linWord b a).2 b').1 w a b' hw2 hs2 hea_b hb2 hea_v hv2
      rcases hw with ⟨he3, hw3, hs3, hrb, hrv⟩
      exact ⟨⟨e1 ++ e2 ++ [AtomDef.subBorrow w a b'],
        by rw [he3, he2, he1]; simp [List.append_assoc]⟩, hw3, hs3, hrb, hrv⟩
    | mul =>
      by_cases hl : ∃ k, a = .lit w k
      · obtain ⟨k, rfl⟩ := hl
        simp only [linWord]
        have hx := linWord_spec A b' b hwf hsat
        rcases hx with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
        have hm := addMulConst_spec A (linWord b b').2 (linWord b b').1 w (k % 2 ^ w) b' hw1 hs1 hb1 hv1
        rcases hm with ⟨he2, hw2, hs2, hrb, hrv⟩
        refine ⟨⟨e1 ++ [AtomDef.mulQuot w (k % 2 ^ w) b'],
          by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hrb, ?_⟩
        simpa [val, BOp.eval, BitVec.toNat_mul, BitVec.toNat_ofNat] using hrv
      · by_cases hr : ∃ k, b' = .lit w k
        · obtain ⟨k, rfl⟩ := hr
          have hlin : linWord b (.bin .mul a (.lit w k)) =
              addMulConst (linWord b a).2 (linWord b a).1 w (k % 2 ^ w) a := by
            cases a <;> first | exact absurd ⟨_, rfl⟩ hl | simp [linWord]
          rw [hlin]
          have hx := linWord_spec A a b hwf hsat
          rcases hx with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
          have hm := addMulConst_spec A (linWord b a).2 (linWord b a).1 w (k % 2 ^ w) a hw1 hs1 hb1 hv1
          rcases hmc : addMulConst (linWord b a).2 (linWord b a).1 w (k % 2 ^ w) a with ⟨res, b2⟩
          rw [hmc] at hm
          rcases hm with ⟨he2, hw2, hs2, hrb, hrv⟩
          refine ⟨⟨e1 ++ [AtomDef.mulQuot w (k % 2 ^ w) a],
            by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hrb, ?_⟩
          simpa [val, BOp.eval, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_comm] using hrv
        · have hlin : linWord b (.bin .mul a b') = b.addTmAtom w (.bin .mul a b') := by
            cases a <;> cases b' <;> first | exact absurd ⟨_, rfl⟩ hl | exact absurd ⟨_, rfl⟩ hr | simp [linWord]
          rw [hlin]
          exact Branch.addTmAtom_spec b w (.bin .mul a b') A hwf hsat
    | udiv =>
      cases b' with
      | lit _ k =>
        simp only [linWord]
        split
        · rename_i h0
          simp only [beq_iff_eq] at h0
          refine ⟨⟨[], by simp⟩, hwf, hsat, LExpr.bounded_ofInt _ _, ?_⟩
          simp [LExpr.eval_ofInt, val, BOp.eval, BitVec.toNat_udiv, BitVec.toNat_ofNat, h0]
        · rename_i hne
          simp only [beq_iff_eq] at hne
          have ha := linWord_spec A a b hwf hsat
          rcases ha with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
          have hd := addDivRem_spec A (linWord b a).2 (linWord b a).1 (val A a).toNat (k % 2 ^ w)
            (Nat.pos_of_ne_zero hne) (.divQuot w a (k % 2 ^ w)) (.remAtom w a (k % 2 ^ w))
            hw1 hs1 hb1 hv1 rfl rfl
          rcases hd with ⟨he2, hw2, hs2, hqb, _, hqv, _⟩
          refine ⟨⟨e1 ++ [AtomDef.divQuot w a (k % 2 ^ w), AtomDef.remAtom w a (k % 2 ^ w)],
            by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hqb, ?_⟩
          simpa [val, BOp.eval, BitVec.toNat_udiv, BitVec.toNat_ofNat] using hqv
      | _ => simpa [linWord] using Branch.addTmAtom_spec b w _ A hwf hsat
    | urem =>
      cases b' with
      | lit _ k =>
        simp only [linWord]
        split
        · rename_i h0
          simp only [beq_iff_eq] at h0
          have ha := linWord_spec A a b hwf hsat
          rcases ha with ⟨hp, hw1, hs1, hb1, hv1⟩
          refine ⟨hp, hw1, hs1, hb1, ?_⟩
          simp [hv1, val, BOp.eval, BitVec.toNat_umod, BitVec.toNat_ofNat, h0]
        · rename_i hne
          simp only [beq_iff_eq] at hne
          have ha := linWord_spec A a b hwf hsat
          rcases ha with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
          have hd := addDivRem_spec A (linWord b a).2 (linWord b a).1 (val A a).toNat (k % 2 ^ w)
            (Nat.pos_of_ne_zero hne) (.divQuot w a (k % 2 ^ w)) (.remAtom w a (k % 2 ^ w))
            hw1 hs1 hb1 hv1 rfl rfl
          rcases hd with ⟨he2, hw2, hs2, _, hrb, _, hrv⟩
          refine ⟨⟨e1 ++ [AtomDef.divQuot w a (k % 2 ^ w), AtomDef.remAtom w a (k % 2 ^ w)],
            by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hrb, ?_⟩
          simpa [val, BOp.eval, BitVec.toNat_umod, BitVec.toNat_ofNat] using hrv
      | _ => simpa [linWord] using Branch.addTmAtom_spec b w _ A hwf hsat
    | lshr =>
      cases b' with
      | lit _ s =>
        simp only [linWord]
        split
        · have ha := linWord_spec A a b hwf hsat
          rcases ha with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
          let d := 2 ^ (s % 2 ^ w)
          have hd := addDivRem_spec A (linWord b a).2 (linWord b a).1 (val A a).toNat d
            (Nat.two_pow_pos _) (.divQuot w a d) (.remAtom w a d) hw1 hs1 hb1 hv1 rfl rfl
          rcases hd with ⟨he2, hw2, hs2, hqb, _, hqv, _⟩
          refine ⟨⟨e1 ++ [AtomDef.divQuot w a d, AtomDef.remAtom w a d],
            by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hqb, ?_⟩
          simpa [val, BOp.eval, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
            Nat.shiftRight_eq_div_pow, d] using hqv
        · rename_i hge
          refine ⟨⟨[], by simp⟩, hwf, hsat, LExpr.bounded_ofInt _ _, ?_⟩
          have hlt := (val A a).isLt
          have hpow : 2 ^ w ≤ 2 ^ (s % 2 ^ w) := Nat.pow_le_pow_right (by omega) (by omega)
          have hzero : (val A a).toNat >>> (s % 2 ^ w) = 0 := by
            rw [Nat.shiftRight_eq_div_pow]
            exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow)
          simp [LExpr.eval_ofInt, val, BOp.eval, hzero]
      | _ => simpa [linWord] using Branch.addTmAtom_spec b w _ A hwf hsat
    | shl =>
      cases b' with
      | lit _ s =>
        simp only [linWord]
        split
        · have ha := linWord_spec A a b hwf hsat
          rcases ha with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
          have hm := addMulConst_spec A (linWord b a).2 (linWord b a).1 w (2 ^ (s % 2 ^ w)) a hw1 hs1 hb1 hv1
          rcases hm with ⟨he2, hw2, hs2, hrb, hrv⟩
          refine ⟨⟨e1 ++ [AtomDef.mulQuot w (2 ^ (s % 2 ^ w)) a],
            by rw [he2, he1, List.append_assoc]⟩, hw2, hs2, hrb, ?_⟩
          simpa [val, BOp.eval, BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
            Nat.shiftLeft_eq, Nat.mul_comm] using hrv
        · rename_i hge
          refine ⟨⟨[], by simp⟩, hwf, hsat, LExpr.bounded_ofInt _ _, ?_⟩
          have hpow : 2 ^ w ∣ 2 ^ (s % 2 ^ w) := Nat.pow_dvd_pow 2 (by omega)
          obtain ⟨q, hq⟩ := hpow
          have hzero : (val A a).toNat <<< (s % 2 ^ w) % 2 ^ w = 0 := by
            rw [Nat.shiftLeft_eq, hq, ← Nat.mul_assoc, Nat.mul_comm (val A a).toNat (2 ^ w),
              Nat.mul_assoc, Nat.mul_mod_right]
          simp [LExpr.eval_ofInt, val, BOp.eval, hzero]
      | _ => simpa [linWord] using Branch.addTmAtom_spec b w _ A hwf hsat
    | and | or | xor => simpa [linWord] using Branch.addTmAtom_spec b w _ A hwf hsat
  | .var .., b, hwf, hsat => by simpa [linWord] using Branch.addTmAtom_spec b _ _ A hwf hsat
  | .not .., b, hwf, hsat => by simpa [linWord] using Branch.addTmAtom_spec b _ _ A hwf hsat
  | .extract .., b, hwf, hsat => by simpa [linWord] using Branch.addTmAtom_spec b _ _ A hwf hsat
  | .ite .., b, hwf, hsat => by simpa [linWord] using Branch.addTmAtom_spec b _ _ A hwf hsat

/-! ## Extracting branches for `val A t = want` and `ok A t = false` -/

/-- Branches extending `b` that cover every assignment with `val A t = want`. -/
def valBranches (b : Branch) (want : Bool) : Tm .bool → List Branch
  | .blit v => if v == want then [b] else []
  | .bnot a => valBranches b (!want) a
  | .band a c =>
    if want then
      (valBranches b true a).flatMap fun b' => valBranches b' true c
    else
      valBranches b false a ++ valBranches b false c
  | .bor a c =>
    if want then
      valBranches b true a ++ valBranches b true c
    else
      (valBranches b false a).flatMap fun b' => valBranches b' false c
  | .beq a c =>
    if want then
      (valBranches b true a).flatMap (fun b' => valBranches b' true c) ++
      (valBranches b false a).flatMap (fun b' => valBranches b' false c)
    else
      (valBranches b true a).flatMap (fun b' => valBranches b' false c) ++
      (valBranches b false a).flatMap (fun b' => valBranches b' true c)
  | .ite c a d =>
    (valBranches b true c).flatMap (fun b' => valBranches b' want a) ++
    (valBranches b false c).flatMap (fun b' => valBranches b' want d)
  | .assert _ a => valBranches b want a
  | .seq _ a => valBranches b want a
  | .cmp op a c =>
    let (ea, b1) := linWord b a
    let (ec, b2) := linWord b1 c
    match op, want with
    | .ult, true => [b2.addHyp (LExpr.lt ea ec)]
    | .ult, false => [b2.addHyp (LExpr.le ec ea)]
    | .ule, true => [b2.addHyp (LExpr.le ea ec)]
    | .ule, false => [b2.addHyp (LExpr.lt ec ea)]
    | .eq, true => [b2.addHyps (LExpr.eqFacts ea ec)]
    | .eq, false => [b2.addHyp (LExpr.lt ea ec), b2.addHyp (LExpr.lt ec ea)]

theorem valBranches_complete (A : Env) :
    ∀ (t : Tm .bool) (b : Branch) (want : Bool),
      b.wf → b.sat A → val A t = want →
      ∃ b' ∈ valBranches b want t, b'.wf ∧ b'.sat A
  | .blit v, b, want, hwf, hsat, hv => by
    simp only [val] at hv; subst hv
    exact ⟨b, by simp [valBranches], hwf, hsat⟩
  | .bnot a, b, want, hwf, hsat, hv => by
    simp only [val] at hv
    simpa [valBranches] using valBranches_complete A a b (!want) hwf hsat (by cases h : val A a <;> cases want <;> simp_all)
  | .band a c, b, want, hwf, hsat, hv => by
    simp only [val] at hv
    cases want with
    | true =>
      simp only [Bool.and_eq_true] at hv
      obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A a b true hwf hsat hv.1
      obtain ⟨b2, hb2, hw2, hs2⟩ := valBranches_complete A c b1 true hw1 hs1 hv.2
      exact ⟨b2, by simp only [valBranches, ite_true, List.mem_flatMap]; exact ⟨b1, hb1, hb2⟩, hw2, hs2⟩
    | false =>
      simp only [Bool.and_eq_false_iff] at hv
      rcases hv with ha | hc
      · obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A a b false hwf hsat ha
        exact ⟨b1, by simp [valBranches, hb1], hw1, hs1⟩
      · obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A c b false hwf hsat hc
        exact ⟨b1, by simp [valBranches, hb1], hw1, hs1⟩
  | .bor a c, b, want, hwf, hsat, hv => by
    simp only [val] at hv
    cases want with
    | true =>
      simp only [Bool.or_eq_true] at hv
      rcases hv with ha | hc
      · obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A a b true hwf hsat ha
        exact ⟨b1, by simp [valBranches, hb1], hw1, hs1⟩
      · obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A c b true hwf hsat hc
        exact ⟨b1, by simp [valBranches, hb1], hw1, hs1⟩
    | false =>
      simp only [Bool.or_eq_false_iff] at hv
      obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A a b false hwf hsat hv.1
      obtain ⟨b2, hb2, hw2, hs2⟩ := valBranches_complete A c b1 false hw1 hs1 hv.2
      exact ⟨b2, by simp only [valBranches, Bool.false_eq_true, ite_false, List.mem_flatMap]; exact ⟨b1, hb1, hb2⟩, hw2, hs2⟩
  | .beq a c, b, want, hwf, hsat, hv => by
    simp only [val] at hv
    cases want with
    | true =>
      simp only [beq_iff_eq] at hv
      cases hval : val A a with
      | true =>
        obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A a b true hwf hsat hval
        obtain ⟨b2, hb2, hw2, hs2⟩ := valBranches_complete A c b1 true hw1 hs1 (by rw [← hv, hval])
        exact ⟨b2, by simp only [valBranches, ite_true, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨b1, hb1, hb2⟩, hw2, hs2⟩
      | false =>
        obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A a b false hwf hsat hval
        obtain ⟨b2, hb2, hw2, hs2⟩ := valBranches_complete A c b1 false hw1 hs1 (by rw [← hv, hval])
        exact ⟨b2, by simp only [valBranches, ite_true, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨b1, hb1, hb2⟩, hw2, hs2⟩
    | false =>
      cases hval : val A a with
      | true =>
        have hvc : val A c = false := by cases h : val A c <;> simp_all
        obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A a b true hwf hsat hval
        obtain ⟨b2, hb2, hw2, hs2⟩ := valBranches_complete A c b1 false hw1 hs1 hvc
        exact ⟨b2, by simp only [valBranches, Bool.false_eq_true, ite_false, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨b1, hb1, hb2⟩, hw2, hs2⟩
      | false =>
        have hvc : val A c = true := by cases h : val A c <;> simp_all
        obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A a b false hwf hsat hval
        obtain ⟨b2, hb2, hw2, hs2⟩ := valBranches_complete A c b1 true hw1 hs1 hvc
        exact ⟨b2, by simp only [valBranches, Bool.false_eq_true, ite_false, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨b1, hb1, hb2⟩, hw2, hs2⟩
  | .ite c a d, b, want, hwf, hsat, hv => by
    simp only [val] at hv
    cases hc : val A c with
    | true =>
      simp only [hc, ite_true] at hv
      obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A c b true hwf hsat hc
      obtain ⟨b2, hb2, hw2, hs2⟩ := valBranches_complete A a b1 want hw1 hs1 hv
      exact ⟨b2, by simp only [valBranches, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨b1, hb1, hb2⟩, hw2, hs2⟩
    | false =>
      simp only [hc, Bool.false_eq_true, ite_false] at hv
      obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A c b false hwf hsat hc
      obtain ⟨b2, hb2, hw2, hs2⟩ := valBranches_complete A d b1 want hw1 hs1 hv
      exact ⟨b2, by simp only [valBranches, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨b1, hb1, hb2⟩, hw2, hs2⟩
  | .assert _ a, b, want, hwf, hsat, hv => by simpa [valBranches] using valBranches_complete A a b want hwf hsat hv
  | .seq _ a, b, want, hwf, hsat, hv => by simpa [valBranches] using valBranches_complete A a b want hwf hsat hv
  | .cmp op a c, b, want, hwf, hsat, hv => by
    have ha := linWord_spec A a b hwf hsat
    rcases ha with ⟨⟨e1, he1⟩, hw1, hs1, hb1, hv1⟩
    let ea := (linWord b a).1
    let b1 := (linWord b a).2
    have hc := linWord_spec A c b1 hw1 hs1
    rcases hc with ⟨⟨e2, he2⟩, hw2, hs2, hb2, hv2⟩
    let ec := (linWord b1 c).1
    let b2 := (linWord b1 c).2
    have hlen : b1.atoms.length ≤ b2.atoms.length := by rw [he2, List.length_append]; omega
    have hea_b : ea.bounded b2.atoms.length := rowBounded_mono hlen hb1
    have hea_v : ea.eval (evalAtoms b2.atoms A) = ((val A a).toNat : Int) := by
      rw [he2, LExpr.eval_prefix b1.atoms e2 A ea hb1, hv1]
    simp only [val, COp.eval] at hv
    cases op with
    | ult =>
      cases want with
      | true =>
        have hlt : (val A a).toNat < (val A c).toNat := by simpa [BitVec.ult] using hv
        have hh := Branch.addHyps_spec b2 [LExpr.lt ea ec] A hw2 hs2
          (fun f hf => by simp at hf; subst hf; exact LExpr.bounded_lt hea_b hb2)
          (fun f hf => by simp at hf; subst hf; rw [LExpr.lt_holds, hea_v, hv2]; omega)
        exact ⟨b2.addHyp (LExpr.lt ea ec), by simp [valBranches, ea, ec, b1, b2], hh.1, hh.2⟩
      | false =>
        have hge : (val A c).toNat ≤ (val A a).toNat := by
          simp [BitVec.ult] at hv; omega
        have hh := Branch.addHyps_spec b2 [LExpr.le ec ea] A hw2 hs2
          (fun f hf => by simp at hf; subst hf; exact LExpr.bounded_le hb2 hea_b)
          (fun f hf => by simp at hf; subst hf; rw [LExpr.le_holds, hea_v, hv2]; omega)
        exact ⟨b2.addHyp (LExpr.le ec ea), by simp [valBranches, ea, ec, b1, b2], hh.1, hh.2⟩
    | ule =>
      cases want with
      | true =>
        have hle : (val A a).toNat ≤ (val A c).toNat := by simpa [BitVec.ule] using hv
        have hh := Branch.addHyps_spec b2 [LExpr.le ea ec] A hw2 hs2
          (fun f hf => by simp at hf; subst hf; exact LExpr.bounded_le hea_b hb2)
          (fun f hf => by simp at hf; subst hf; rw [LExpr.le_holds, hea_v, hv2]; omega)
        exact ⟨b2.addHyp (LExpr.le ea ec), by simp [valBranches, ea, ec, b1, b2], hh.1, hh.2⟩
      | false =>
        have hgt : (val A c).toNat < (val A a).toNat := by
          simp [BitVec.ule] at hv; omega
        have hh := Branch.addHyps_spec b2 [LExpr.lt ec ea] A hw2 hs2
          (fun f hf => by simp at hf; subst hf; exact LExpr.bounded_lt hb2 hea_b)
          (fun f hf => by simp at hf; subst hf; rw [LExpr.lt_holds, hea_v, hv2]; omega)
        exact ⟨b2.addHyp (LExpr.lt ec ea), by simp [valBranches, ea, ec, b1, b2], hh.1, hh.2⟩
    | eq =>
      cases want with
      | true =>
        have heq : (val A a).toNat = (val A c).toNat := by
          simp only [beq_iff_eq] at hv; exact congrArg BitVec.toNat hv
        have hh := Branch.addHyps_spec b2 (LExpr.eqFacts ea ec) A hw2 hs2
          (fun f hf => by
            simp only [LExpr.eqFacts, List.mem_cons, List.not_mem_nil, or_false] at hf
            rcases hf with rfl | rfl
            · exact LExpr.bounded_le hea_b hb2
            · exact LExpr.bounded_le hb2 hea_b)
          (fun f hf => by
            simp only [LExpr.eqFacts, List.mem_cons, List.not_mem_nil, or_false] at hf
            rcases hf with rfl | rfl
            · rw [LExpr.le_holds, hea_v, hv2]; omega
            · rw [LExpr.le_holds, hea_v, hv2]; omega)
        exact ⟨b2.addHyps (LExpr.eqFacts ea ec), by simp [valBranches, ea, ec, b1, b2], hh.1, hh.2⟩
      | false =>
        have hne : (val A a).toNat ≠ (val A c).toNat := by
          intro heq
          have : val A a = val A c := BitVec.eq_of_toNat_eq heq
          simp [this] at hv
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hh := Branch.addHyps_spec b2 [LExpr.lt ea ec] A hw2 hs2
            (fun f hf => by simp at hf; subst hf; exact LExpr.bounded_lt hea_b hb2)
            (fun f hf => by simp at hf; subst hf; rw [LExpr.lt_holds, hea_v, hv2]; omega)
          exact ⟨b2.addHyp (LExpr.lt ea ec), by simp [valBranches, ea, ec, b1, b2], hh.1, hh.2⟩
        · have hh := Branch.addHyps_spec b2 [LExpr.lt ec ea] A hw2 hs2
            (fun f hf => by simp at hf; subst hf; exact LExpr.bounded_lt hb2 hea_b)
            (fun f hf => by simp at hf; subst hf; rw [LExpr.lt_holds, hea_v, hv2]; omega)
          exact ⟨b2.addHyp (LExpr.lt ec ea), by simp [valBranches, ea, ec, b1, b2], hh.1, hh.2⟩

/-- Branches extending `b` that cover every assignment with `ok A t = false` (a trap). -/
def trapBranches (b : Branch) : Tm ty → List Branch
  | .var .. | .lit .. | .blit _ => []
  | .bin _ a c | .cmp _ a c | .beq a c | .seq a c =>
    trapBranches b a ++ trapBranches b c
  | .not a | .cast _ a | .extract _ _ a | .bnot a =>
    trapBranches b a
  | .band a c =>
    trapBranches b a ++ (valBranches b true a).flatMap fun b' => trapBranches b' c
  | .bor a c =>
    trapBranches b a ++ (valBranches b false a).flatMap fun b' => trapBranches b' c
  | .ite c a d =>
    trapBranches b c ++
    (valBranches b true c).flatMap (fun b' => trapBranches b' a) ++
    (valBranches b false c).flatMap (fun b' => trapBranches b' d)
  | .assert c a =>
    trapBranches b c ++ valBranches b false c ++ trapBranches b a

theorem trapBranches_complete (A : Env) :
    ∀ {ty : Ty} (t : Tm ty) (b : Branch),
      b.wf → b.sat A → ok A t = false →
      ∃ b' ∈ trapBranches b t, b'.wf ∧ b'.sat A := by
  intro ty t
  induction t with
  | var | lit | blit => intro b _ _ h; simp [ok] at h
  | not a ih | cast _ a ih | extract _ _ a ih | bnot a ih =>
    intro b hwf hsat h; exact ih b hwf hsat h
  | bin _ a c iha ihc | cmp _ a c iha ihc | beq a c iha ihc | seq a c iha ihc =>
    intro b hwf hsat h
    simp only [ok, Bool.and_eq_false_iff] at h
    rcases h with ha | hc
    · obtain ⟨b', hb', hw', hs'⟩ := iha b hwf hsat ha
      exact ⟨b', by simp [trapBranches, hb'], hw', hs'⟩
    · obtain ⟨b', hb', hw', hs'⟩ := ihc b hwf hsat hc
      exact ⟨b', by simp [trapBranches, hb'], hw', hs'⟩
  | band a c iha ihc =>
    intro b hwf hsat h
    simp only [ok, Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    rcases h with ha | ⟨hva, hc⟩
    · obtain ⟨b', hb', hw', hs'⟩ := iha b hwf hsat ha
      exact ⟨b', by simp [trapBranches, hb'], hw', hs'⟩
    · obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A a b true hwf hsat hva
      obtain ⟨b2, hb2, hw2, hs2⟩ := ihc b1 hw1 hs1 hc
      exact ⟨b2, by simp only [trapBranches, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨b1, hb1, hb2⟩, hw2, hs2⟩
  | bor a c iha ihc =>
    intro b hwf hsat h
    simp only [ok, Bool.and_eq_false_iff, Bool.or_eq_false_iff] at h
    rcases h with ha | ⟨hva, hc⟩
    · obtain ⟨b', hb', hw', hs'⟩ := iha b hwf hsat ha
      exact ⟨b', by simp [trapBranches, hb'], hw', hs'⟩
    · obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A a b false hwf hsat hva
      obtain ⟨b2, hb2, hw2, hs2⟩ := ihc b1 hw1 hs1 hc
      exact ⟨b2, by simp only [trapBranches, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨b1, hb1, hb2⟩, hw2, hs2⟩
  | ite c a d ihc iha ihd =>
    intro b hwf hsat h
    simp only [ok, Bool.and_eq_false_iff] at h
    rcases h with hc | hbr
    · obtain ⟨b', hb', hw', hs'⟩ := ihc b hwf hsat hc
      exact ⟨b', by simp [trapBranches, hb'], hw', hs'⟩
    · cases hvc : val A c with
      | true =>
        simp only [hvc, ite_true] at hbr
        obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A c b true hwf hsat hvc
        obtain ⟨b2, hb2, hw2, hs2⟩ := iha b1 hw1 hs1 hbr
        exact ⟨b2, by simp only [trapBranches, List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inr ⟨b1, hb1, hb2⟩), hw2, hs2⟩
      | false =>
        simp only [hvc, Bool.false_eq_true, ite_false] at hbr
        obtain ⟨b1, hb1, hw1, hs1⟩ := valBranches_complete A c b false hwf hsat hvc
        obtain ⟨b2, hb2, hw2, hs2⟩ := ihd b1 hw1 hs1 hbr
        exact ⟨b2, by simp only [trapBranches, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨b1, hb1, hb2⟩, hw2, hs2⟩
  | assert c a ihc iha =>
    intro b hwf hsat h
    simp only [ok, Bool.and_eq_false_iff] at h
    rcases h with (hc | hvc) | ha
    · obtain ⟨b', hb', hw', hs'⟩ := ihc b hwf hsat hc
      exact ⟨b', by simp [trapBranches, hb'], hw', hs'⟩
    · obtain ⟨b', hb', hw', hs'⟩ := valBranches_complete A c b false hwf hsat hvc
      exact ⟨b', by simp [trapBranches, hb'], hw', hs'⟩
    · obtain ⟨b', hb', hw', hs'⟩ := iha b hwf hsat ha
      exact ⟨b', by simp [trapBranches, hb'], hw', hs'⟩

/-- Every assignment that refutes `claim` (either traps or evaluates to `false`) satisfies
at least one branch of `negBranches claim`. -/
def negBranches (claim : Tm .bool) : List Branch :=
  trapBranches {} claim ++ valBranches {} false claim

theorem negBranches_complete (claim : Tm .bool) (A : Env)
    (hne : den A claim ≠ some true) :
    ∃ b ∈ negBranches claim, b.sat A := by
  have hwf0 : ({} : Branch).wf := fun _ h => by cases h
  have hsat0 : ({} : Branch).sat A := fun _ h => by cases h
  rw [den_eq] at hne
  cases hok : ok A claim with
  | false =>
    obtain ⟨b, hb, _, hs⟩ := trapBranches_complete A claim {} hwf0 hsat0 hok
    exact ⟨b, by simp [negBranches, hb], hs⟩
  | true =>
    cases hval : val A claim with
    | true => simp [hok, hval] at hne
    | false =>
      obtain ⟨b, hb, _, hs⟩ := valBranches_complete A claim {} false hwf0 hsat0 hval
      exact ⟨b, by simp [negBranches, hb], hs⟩

/-! ## The verified certificate checker and soundness theorem -/

/-- A linear arithmetic proof certificate: one `Clever.Flow.Linear.Cert` per negated branch. -/
abbrev LinearCert := List Cert

def checkBranches : List Branch → List Cert → Bool
  | [], [] => true
  | b :: bs, c :: cs => Clever.Flow.Linear.check b.hyps c && checkBranches bs cs
  | _, _ => false

theorem checkBranches_sound :
    ∀ (bs : List Branch) (cs : List Cert),
      checkBranches bs cs = true →
      ∀ b ∈ bs, ∃ c, Clever.Flow.Linear.check b.hyps c = true
  | [], [], _, _, h => by cases h
  | b :: bs, c :: cs, hc, b', hb' => by
    simp only [checkBranches, Bool.and_eq_true] at hc
    simp only [List.mem_cons] at hb'
    rcases hb' with rfl | hb'
    · exact ⟨c, hc.1⟩
    · exact checkBranches_sound bs cs hc.2 b' hb'
  | [], _ :: _, hc, _, _ => by cases hc
  | _ :: _, [], hc, _, _ => by cases hc

/-- Check a linear arithmetic refutation certificate for `claim`. -/
def checkLinear (claim : Tm .bool) (cert : LinearCert) : Bool :=
  checkBranches (negBranches claim) cert

/-- Soundness of `checkLinear`: an accepted certificate proves `Valid claim`. -/
theorem checkLinear_sound (claim : Tm .bool) (cert : LinearCert)
    (h : checkLinear claim cert = true) : Valid claim := by
  intro A
  exact Classical.byContradiction fun hne => by
    obtain ⟨b, hb, hsat⟩ := negBranches_complete claim A hne
    obtain ⟨c, hc⟩ := checkBranches_sound (negBranches claim) cert h b hb
    exact Clever.Flow.Linear.check_sound b.hyps c (evalAtoms b.atoms A) hc hsat

/-! ## Untrusted certificate producer (uses `Clever.Flow.Linear.Search`) -/

/-- Convert a dense `Fact` into a sparse `LFact` for `Linear.Search`. -/
private def factToLFact (f : Fact) : Clever.Flow.Linear.LFact :=
  let rec go (k : Nat) : List Int → List (Nat × Int)
    | [] => []
    | c :: cs => if c == 0 then go (k + 1) cs else (k, c) :: go (k + 1) cs
  ⟨{ terms := go 0 f.coeffs, const := -f.bound }⟩

/-- Untrusted Fourier–Motzkin search that eliminates non-quotient/carry atoms before
integer-scaled quotient/carry/borrow atoms so GCD tightening fires on `2^w · c` and `d · q`. -/
private def AtomDef.isDivisorAtom : AtomDef → Bool
  | .addCarry .. | .subBorrow .. | .mulQuot .. | .divQuot .. | .truncQuot .. => true
  | .tm .. | .remAtom .. | .truncRem .. => false

private partial def searchOrdered (atoms : List AtomDef) (hyps : Array Clever.Flow.Linear.LFact)
    (lim : Clever.Flow.Linear.Limits := {}) : Clever.Flow.Linear.Outcome := Id.run do
  let mut rows : Array Clever.Flow.Linear.Row := #[]
  let mut active : Array Nat := #[]
  let mut seen : Std.HashSet Clever.Flow.Linear.Lin := {}
  for h : k in [0:hyps.size] do
    let (rs, i) := Clever.Flow.Linear.pushRow rows { lin := hyps[k].lin, d := .hyp k }
    rows := rs
    let l := rows[i]!.lin
    if Clever.Flow.Linear.isContra l then return .refuted rows i
    if Clever.Flow.Linear.isTrivial l || seen.contains l then continue
    seen := seen.insert l
    active := active.push i
  for _ in [0:lim.elim] do
    let mut counts : Std.HashMap Nat (Nat × Nat) := {}
    for i in active do
      for (x, c) in rows[i]!.lin.terms do
        let (p, n) := counts.getD x (0, 0)
        counts := counts.insert x (if c > 0 then (p + 1, n) else (p, n + 1))
    if counts.isEmpty then return .unknown false
    -- Prioritize eliminating regular atoms (tier 0) before carry/borrow/quotient atoms (tier 1)
    let best := counts.fold (fun (acc : Option (Nat × Nat × Nat)) x (p, n) =>
      let tier := match atoms[x]? with
        | some d => if d.isDivisorAtom then 1 else 0
        | none => 0
      let cost := p * n
      match acc with
      | none => some (x, tier, cost)
      | some (y, yt, cy) =>
        if tier < yt || (tier == yt && (cost < cy || (cost == cy && x < y))) then
          some (x, tier, cost)
        else acc) none
    let some (x, _, _) := best | return .unknown false
    let mut next : Array Nat := #[]
    let mut pos : Array Nat := #[]
    let mut neg : Array Nat := #[]
    for i in active do
      let c := rows[i]!.lin.coeff x
      if c > 0 then pos := pos.push i
      else if c < 0 then neg := neg.push i
      else next := next.push i
    for p in pos do
      for n in neg do
        let cp := rows[p]!.lin.coeff x
        let cn := -(rows[n]!.lin.coeff x)
        let g : Int := Nat.gcd cp.natAbs cn.natAbs
        let a := cn / g
        let b := cp / g
        let lin := rows[p]!.lin.scale a + rows[n]!.lin.scale b
        let (rs, i) := Clever.Flow.Linear.pushRow rows { lin, d := .comb a p b n }
        rows := rs
        let l := rows[i]!.lin
        if Clever.Flow.Linear.isContra l then return .refuted rows i
        if rows.size > lim.rows then return .unknown true
        if Clever.Flow.Linear.isTrivial l || seen.contains l then continue
        seen := seen.insert l
        next := next.push i
    active := next
    if active.isEmpty then return .unknown false
  return .unknown true

/-- Search for a verified `LinearCert` refuting `claim`, or `none` if any branch is not refuted. -/
def proveLinear? (claim : Tm .bool) (lim : Clever.Flow.Linear.Limits := {}) : Option LinearCert := do
  let bs := negBranches claim
  let certs ← bs.mapM fun b =>
    let lfacts := (b.hyps.map factToLFact).toArray
    let tryOutcome (out : Clever.Flow.Linear.Outcome) : Option Cert :=
      match out with
      | .refuted rows last =>
        let cert := Clever.Flow.Linear.extractCert rows last
        if Clever.Flow.Linear.check b.hyps cert then some cert else none
      | .unknown _ => none
    match tryOutcome (Clever.Flow.Linear.search lfacts lim) with
    | some cert => some cert
    | none => tryOutcome (searchOrdered b.atoms lfacts lim)
  if checkLinear claim certs then some certs else none

end Clever.Kernel
