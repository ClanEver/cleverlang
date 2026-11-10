/-!
# Clever.Flow.Linear.Cert — refutation certificates and their checker (SPEC-v2 §1.6)

A **fact** is `Σ cₖ·xₖ ≤ d` over integer-valued atoms `x₀, x₁, …`; it is stored densely, as
the coefficient list `[c₀, c₁, …]` (missing trailing coefficients are 0) and the bound `d`.

A **certificate** refutes a list of facts `H`: it is a list of steps, each producing a row
(a fact) from the input or from earlier rows:

* `hyp k`: fact `k` of `H`;
* `comb a s b t`: `a·row(s) + b·row(t)`, with integers `a, b ≥ 0`;
* `tighten s g`: if the integer `g > 0` divides every coefficient of `row(s)`, divide the
  coefficients by `g` and replace the bound `d` by `⌊d / g⌋` (valid over the integers).

The certificate is accepted iff every step is valid and the last row has all coefficients
zero and a negative bound (`0 ≤ d < 0`). `check` uses exact `Int` arithmetic and nothing
else; `CertProofs.check_sound` proves that an accepted certificate means that no integer
assignment satisfies all of `H`. The search that produces certificates (`Linear/Search`) is
not trusted.
-/

namespace Clever.Flow.Linear

/-- An atom is numbered; `ν : Atom → Int` interprets the atoms. -/
abbrev Atom := Nat

/-- `Σ coeffs[k]·x_k ≤ bound`. -/
structure Fact where
  coeffs : List Int
  bound  : Int
  deriving Repr, BEq, Inhabited, DecidableEq

/-- `Σ cs[i]·ν(k + i)`. -/
def evalRow (ν : Atom → Int) (k : Nat) : List Int → Int
  | [] => 0
  | c :: cs => c * ν k + evalRow ν (k + 1) cs

def Fact.holds (f : Fact) (ν : Atom → Int) : Prop := evalRow ν 0 f.coeffs ≤ f.bound

/-- Pointwise sum of two coefficient lists (the shorter one padded with zeros). -/
def addRow : List Int → List Int → List Int
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x + y) :: addRow xs ys

def scaleRow (a : Int) (cs : List Int) : List Int := cs.map (a * ·)

/-- `a·f + b·g`. -/
def Fact.comb (a : Int) (f : Fact) (b : Int) (g : Fact) : Fact :=
  { coeffs := addRow (scaleRow a f.coeffs) (scaleRow b g.coeffs), bound := a * f.bound + b * g.bound }

/-- `f` with coefficients and bound divided by `g` (the bound rounded down). -/
def Fact.divide (f : Fact) (g : Int) : Fact :=
  { coeffs := f.coeffs.map (· / g), bound := f.bound / g }

/-- One certificate step. -/
inductive Step where
  | hyp (k : Nat)
  | comb (a : Int) (s : Nat) (b : Int) (t : Nat)
  | tighten (s : Nat) (g : Int)
  deriving Repr, BEq, Inhabited

abbrev Cert := List Step

/-- The row a step produces from the hypotheses and the rows so far, or `none` if the step
is invalid. -/
def Step.apply (H : List Fact) (rows : List Fact) : Step → Option Fact
  | .hyp k => H[k]?
  | .comb a s b t =>
    if 0 ≤ a ∧ 0 ≤ b then
      match rows[s]?, rows[t]? with
      | some f, some g => some (Fact.comb a f b g)
      | _, _ => none
    else none
  | .tighten s g =>
    match rows[s]? with
    | some f => if 0 < g ∧ f.coeffs.all (fun c => c % g == 0) then some (f.divide g) else none
    | none => none

/-- Run the steps, appending each produced row. -/
def run (H : List Fact) : List Fact → Cert → Option (List Fact)
  | rows, [] => some rows
  | rows, st :: sts =>
    match st.apply H rows with
    | some r => run H (rows ++ [r]) sts
    | none => none

/-- A row that says `0 ≤ d` with `d < 0`. -/
def Fact.isContradiction (f : Fact) : Bool := f.coeffs.all (· == 0) && f.bound < 0

/-- Accept `c` as a refutation of `H`. -/
def check (H : List Fact) (c : Cert) : Bool :=
  match run H [] c with
  | some rows => match rows.getLast? with
    | some r => r.isContradiction
    | none => false
  | none => false

end Clever.Flow.Linear
