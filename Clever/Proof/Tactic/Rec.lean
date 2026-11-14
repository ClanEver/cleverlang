import Clever.Kernel.Rec.Sound
import Clever.Kernel.Rec.FromCore
import Clever.Kernel.Script

/-!
# Clever.Proof.Tactic.Rec — proof scripts for laws over data (SPEC-v3 §9.3 K1, K2)

The untrusted half of the data kernel (`Clever/Kernel/Rec/`): it turns a script into a proof
object that `Rec.checkLaw` checks. Nothing here is trusted: a wrong match, abstraction or
instance makes the kernel refuse the proof, never accept it.

The tactics:

* `induction x` (`induction x generalizing y, z`) — structural induction on a parameter of an
  enum type: one goal per variant, the variant's fields new variables (`x.0`, `x.1`, ..), and
  the claim at each field of the enum itself as the lemma `ih`;
* `cases x` — the same without induction hypotheses; on a `Bool` parameter, both values;
* `simp`, `simp [L, ..]` — the simplifier (below), which must close the goal;
* `rfl` — `s == s`;
* `decide` — a claim without variables, by evaluation;
* `intro` — `h` implies `c`: `h` becomes a hypothesis.

## The simplifier

`simp` repeats, until the goal closes or nothing applies:

1. close: the goal is `true`, a hypothesis, `s == s` with `s` shown to evaluate, or the
   hypotheses contradict each other;
2. normalize (`Tm.norm`), treating calls already shown to evaluate as values;
3. rewrite with a hypothesis: an equation left to right, a Boolean fact to its value;
4. instantiate a lemma (the induction hypotheses and the laws named in `[..]`) where its left
   side matches, and keep the instance as a hypothesis;
5. unfold a call whose argument is shown to evaluate, when the function is not recursive or
   the unfolded body's first test is decided;
6. hand a goal over words and Booleans (its evaluating calls taken as unknown words) to the
   SAT solver, whose certificate the word kernel checks;
7. split a top-level implication or conjunction, then any undecided `if`.

A term is **shown to evaluate** when it is well typed and has no call, trap or payload read
(`simpleDef`), when it occurs in an evaluated position of a hypothesis or of a lemma instance
(`defSub`), or when its calls are (generalization, `gen`).
-/

namespace Clever.Proof.Tactic.Rec

open Clever.Kernel.Rec

abbrev EM := ExceptT String IO

/-! ## Terms -/

partial def occurs (s : Tm) (t : Tm) : Bool :=
  t == s ||
    match t with
    | .op1 _ a | .call _ a => occurs s a
    | .op2 _ a b => occurs s a || occurs s b
    | .ite c a b => occurs s c || occurs s a || occurs s b
    | _ => false

/-- Replace every occurrence of `s` by `r`. -/
partial def replaceT (s r : Tm) (t : Tm) : Tm :=
  if t == s then r else
  match t with
  | .op1 o a => .op1 o (replaceT s r a)
  | .op2 o a b => .op2 o (replaceT s r a) (replaceT s r b)
  | .ite c a b => .ite (replaceT s r c) (replaceT s r a) (replaceT s r b)
  | .call f a => .call f (replaceT s r a)
  | t => t

/-- The outermost call subterms. -/
partial def maxCalls (t : Tm) : List Tm :=
  match t with
  | .call .. => [t]
  | .op1 _ a => maxCalls a
  | .op2 _ a b => (maxCalls a ++ maxCalls b).eraseDups
  | .ite c a b => (maxCalls c ++ maxCalls a ++ maxCalls b).eraseDups
  | _ => []

/-- Every call subterm, inner ones first. -/
partial def allCalls (t : Tm) : List Tm :=
  match t with
  | .call _ a => (allCalls a ++ [t]).eraseDups
  | .op1 _ a => allCalls a
  | .op2 _ a b => (allCalls a ++ allCalls b).eraseDups
  | .ite c a b => (allCalls c ++ allCalls a ++ allCalls b).eraseDups
  | _ => []

/-- Every subterm, the term itself first. -/
partial def subterms (t : Tm) : List Tm :=
  t :: match t with
    | .op1 _ a | .call _ a => subterms a
    | .op2 _ a b => subterms a ++ subterms b
    | .ite c a b => subterms c ++ subterms a ++ subterms b
    | _ => []

/-- The conditions of the `if`s of a term that are not literals, outer ones first. -/
partial def iteConds (t : Tm) : List Tm :=
  match t with
  | .ite c a b =>
    (match c with
     | .lit _ => []
     | _ => [c]) ++ iteConds c ++ iteConds a ++ iteConds b
  | .op1 _ a | .call _ a => iteConds a
  | .op2 _ a b => iteConds a ++ iteConds b
  | _ => []

/-- First-order matching: pattern variables (`isPat`) of `pat` are bound to subterms of `t`. -/
partial def mtch (isPat : Nat → Bool) (pat t : Tm) (σ : Array (Option Tm)) :
    Option (Array (Option Tm)) :=
  match pat, t with
  | .var i, _ =>
    if isPat i then
      match σ[i]? with
      | some (some u) => if u == t then some σ else none
      | some none => some (σ.set! i (some t))
      | none => none
    else if t == .var i then some σ else none
  | .lit v, .lit v' => if v == v' then some σ else none
  | .trap T, .trap T' => if T == T' then some σ else none
  | .op1 o a, .op1 o' a' => if o == o' then mtch isPat a a' σ else none
  | .op2 o a b, .op2 o' a' b' => if o == o' then (mtch isPat a a' σ).bind (mtch isPat b b') else none
  | .ite c a b, .ite c' a' b' =>
    ((mtch isPat c c' σ).bind (mtch isPat a a')).bind (mtch isPat b b')
  | .call f a, .call f' a' => if f == f' then mtch isPat a a' σ else none
  | _, _ => none

/-! ## Contexts and goals -/

structure Cx where
  S : Sig
  fnNames : List String
  /-- Functions that can reach themselves through calls. -/
  recFns : List Nat
  /-- The solver: a certificate the word kernel accepts for a claim over words, if it finds
  one (`Clever/Proof/Tactic/BV.lean`). -/
  bv : Clever.Kernel.Tm .bool → IO (Option String) := fun _ => pure none
  /-- The statements of the laws (the claims a mutual induction may name). -/
  stmts : List (String × FromCore.RLaw) := []

/-- The functions a term calls. -/
partial def callees (t : Tm) : List Nat :=
  match t with
  | .call f a => (f :: callees a).eraseDups
  | .op1 _ a => callees a
  | .op2 _ a b => (callees a ++ callees b).eraseDups
  | .ite c a b => (callees c ++ callees a ++ callees b).eraseDups
  | _ => []

def mkCx (S : Sig) (fnNames : List String)
    (bv : Clever.Kernel.Tm .bool → IO (Option String) := fun _ => pure none) : Cx := Id.run do
  let direct : Array (List Nat) := (S.fns.map fun fn => callees fn.body).toArray
  let mut recs : List Nat := []
  for f in List.range S.fns.length do
    -- reachability from f
    let mut seen : List Nat := []
    let mut todo : List Nat := direct[f]!
    let mut fuel := S.fns.length * S.fns.length + 1
    while !todo.isEmpty && fuel > 0 do
      fuel := fuel - 1
      match todo with
      | [] => pure ()
      | g :: rest =>
        todo := rest
        if !seen.contains g then
          seen := g :: seen
          todo := todo ++ direct[g]!
    if seen.contains f then recs := f :: recs
  return { S, fnNames, recFns := recs, bv }

structure G where
  lemmas : List (String × Law)
  tys : List Ty
  names : List String
  hyps : List Tm
  claim : Tm
  /-- The script's expression arguments, translated over the law's parameters. -/
  exprs : List (String × Tm) := []

/-! ## Printing -/

def valStr : Val → String
  | .bool b => toString b
  | .bv w x => s!"{x.toNat}u{w}"
  | .unit => "()"
  | .pair a b => s!"({valStr a}, {valStr b})"
  | .tag _ k v => s!"#{k}({valStr v})"

partial def render (cx : Cx) (names : List String) : Tm → String
  | .var i => (names[i]?).getD s!"x{i}"
  | .lit v => valStr v
  | .trap _ => "trap"
  | .op1 o a =>
    let s := render cx names a
    match o with
    | .not => s!"~{s}"
    | .bnot => s!"!{s}"
    | .cast v => s!"cast{v}({s})"
    | .extract lo len => s!"bits[{lo},{len}]({s})"
    | .fst => s!"{s}.0"
    | .snd => s!"{s}.1"
    | .tag _ k => s!"#{k}({s})"
    | .isTag k => s!"({s} is #{k})"
    | .untag k => s!"{s}.as#{k}"
  | .op2 o a b =>
    let x := render cx names a; let y := render cx names b
    match o with
    | .bin op => s!"({x} {op.sym} {y})"
    | .cmp op => s!"({x} {op.sym} {y})"
    | .eq => s!"({x} == {y})"
    | .pair => s!"({x}, {y})"
  | .ite c a b => s!"(if {render cx names c} then {render cx names a} else {render cx names b})"
  | .call f a => s!"{(cx.fnNames[f]?).getD s!"f{f}"}({render cx names a})"

def G.show (cx : Cx) (g : G) : String :=
  let hs := g.hyps.map fun h => s!"  have {render cx g.names h}\n"
  s!"{String.join hs}  show {render cx g.names g.claim}"

/-! ## Showing that a term evaluates -/

def firstSome {α β} (xs : List α) (f : α → Option β) : Option β :=
  xs.foldl (fun acc x => match acc with | some r => some r | none => f x) none

def freshFor (ts : List Tm) (g : G) : Nat :=
  ts.foldl (fun m t => max m t.varBound) g.tys.length + 1

/-- The substitution a lemma is instantiated with: its rigid variables stay. -/
def lemmaIsPat (L : Law) (i : Nat) : Bool := i < L.tys.length && !L.rigid.contains i

mutual

/-- A proof of `s == s` ("`s` evaluates") in goal `g`. -/
partial def defP (cx : Cx) (g : G) (s : Tm) (depth : Nat := 6) : Option Proof :=
  if s.simple && (wt cx.S g.tys s).isSome then some .simpleDef else
  if depth == 0 then none else
  -- an evaluated position of a hypothesis
  let viaHyp := firstSome g.hyps.zipIdx fun (h, i) =>
    if occurs s h then
      let y := freshFor [h] g
      let P := replaceT s (.var y) h
      if P.strictIn y then some (Proof.defSub P y (.hyp i)) else none
    else none
  match viaHyp with
  | some p => some p
  | none =>
  -- an evaluated position of a lemma instance
  let viaLemma := firstSome g.lemmas.zipIdx fun ((_, L), k) =>
    if !L.hyps.isEmpty then none else
    firstSome (subterms L.claim) fun u =>
      match u with
      | .call .. =>
        match mtch (lemmaIsPat L) u.norm s (Array.replicate L.tys.length none) with
        | some σ0 =>
          match instP cx g k L σ0 (depth - 1) with
          | some (inst, pinst) =>
            let instN := inst.norm
            let pN := if instN == inst then pinst else Proof.norm inst pinst
            let y := freshFor [instN] g
            let P := replaceT s (.var y) instN
            if P.strictIn y then some (Proof.defSub P y pN) else none
          | none => none
        | none => none
      | _ => none
  match viaLemma with
  | some p => some p
  | none =>
  -- its calls evaluate: generalize them
  match s with
  | .call .. => none
  | _ => genClose cx g (Tm.defined s) depth

/-- Close `target` (a claim that needs only that its calls evaluate: `s == s`, or "is a
Boolean") by generalizing its outermost calls, larger ones first. -/
partial def genClose (cx : Cx) (g : G) (target : Tm) (depth : Nat) : Option Proof :=
  let cs := (maxCalls target).toArray.qsort (fun a b => a.size > b.size) |>.toList
  match cs with
  | [] =>
    -- no call left: the target itself must be a simple fact
    match target with
    | .op2 .eq t t' => if t == t' && t.simple && (wt cx.S g.tys t).isSome then some .simpleDef else none
    | .ite b (.lit (.bool true)) (.lit (.bool true)) =>
      if b.simple && wt cx.S g.tys b == some .bool then some .simpleDef else none
    | _ => none
  | c :: _ =>
    match defP cx g c (depth - 1), wt cx.S g.tys c with
    | some pd, some T =>
      let z := g.tys.length
      let P := replaceT c (.var z) target
      let g' : G := { g with tys := g.tys ++ [T], names := g.names ++ [s!"_{z}"] }
      (genClose cx g' P depth).map fun p => Proof.gen P T c pd p
    | _, _ => none

/-- Lemma `k` at the matched substitution: the instance and its proof. -/
partial def instP (cx : Cx) (g : G) (k : Nat) (L : Law) (σ0 : Array (Option Tm)) (depth : Nat) :
    Option (Tm × Proof) := do
  if !L.hyps.isEmpty then none
  let (σ, pds) ← instArgs cx g L σ0 depth
  pure (L.claim.subst σ, .inst k σ pds [])

/-- The arguments of a lemma at the matched substitution, each shown to evaluate. -/
partial def instArgs (cx : Cx) (g : G) (L : Law) (σ0 : Array (Option Tm)) (depth : Nat) :
    Option (List Tm × List Proof) := do
  let mut σ : List Tm := []
  for i in List.range L.tys.length do
    if L.rigid.contains i then σ := σ ++ [.var i]
    else
      match σ0[i]? with
      | some (some t) => σ := σ ++ [t]
      -- a variable the pattern does not mention: itself, when the goal has it at this type
      | _ => σ := σ ++ [.var i]
  let mut pds : List Proof := []
  for (s, T) in σ.zip L.tys do
    if wt cx.S g.tys s != some T then none
    pds := pds ++ [← defP cx g s depth]
  pure (σ, pds)

end

/-- A proof that `b` evaluates to a Boolean. -/
def boolP (cx : Cx) (g : G) (b : Tm) : Option Proof :=
  if b.simple && wt cx.S g.tys b == some .bool then some .simpleDef else
  -- a hypothesis: it holds, so it is a Boolean
  match g.hyps.idxOf? b with
  | some i =>
    let y := freshFor [b] g
    some (.rwBool false true (.ite (.var y) .tt .tt) y b (.hyp i) (.norm .tt (.eval 0)))
  | none =>
    match g.hyps.idxOf? b.bnot with
    | some i =>
      let y := freshFor [b] g
      some (.rwBool false false (.ite (.var y) .tt .tt) y b (.hyp i) (.norm .tt (.eval 0)))
    | none => genClose cx g b.isBool 6

/-! ## Normalizing around calls that evaluate -/

mutual
/-- The claim with its evaluating outermost calls abstracted: `(P, ss, pds)` with
`claim = P.subst (vars ++ ss)`. -/
partial def definedCalls (cx : Cx) (g : G) (t : Tm) : List (Tm × Proof) :=
  match t with
  | .call _ a =>
    match defP cx g t with
    | some pd => [(t, pd)]
    | none => definedCalls cx g a
  -- the payload of a constructor tested or read, and the component a projection drops: once
  -- they are values, `norm` decides the test or the projection
  | .op1 o (.op1 (.tag d j) x) =>
    match o with
    | .isTag _ | .untag _ => valParts cx g x
    | _ => definedCalls cx g (.op1 (.tag d j) x)
  | .op1 .fst (.op2 .pair x y) | .op1 .snd (.op2 .pair y x) =>
    definedCalls cx g x ++ valParts cx g y
  | .op1 _ a => definedCalls cx g a
  | .op2 _ a b => definedCalls cx g a ++ definedCalls cx g b
  | .ite c a b => definedCalls cx g c ++ definedCalls cx g a ++ definedCalls cx g b
  | _ => []

/-- The parts of a constructor or tuple term that are not values, each shown to evaluate
(abstracting them makes the term a value), or else the calls inside them. -/
partial def valParts (cx : Cx) (g : G) (t : Tm) : List (Tm × Proof) :=
  if t.isVal then [] else
  match t with
  | .op2 .pair a b => valParts cx g a ++ valParts cx g b
  | .op1 (.tag _ _) a => valParts cx g a
  | _ =>
    match defP cx g t with
    | some pd => [(t, pd)]
    | none => definedCalls cx g t
end

/-- The calls shown to evaluate that have no call in their argument. -/
partial def innerDefinedCalls (cx : Cx) (g : G) (t : Tm) : List (Tm × Proof) :=
  match t with
  | .call _ a =>
    let inner := innerDefinedCalls cx g a
    if (allCalls a).isEmpty then
      match defP cx g t with
      | some pd => [(t, pd)]
      | none => []
    else inner
  | .op1 _ a => innerDefinedCalls cx g a
  | .op2 _ a b => innerDefinedCalls cx g a ++ innerDefinedCalls cx g b
  | .ite c a b => innerDefinedCalls cx g c ++ innerDefinedCalls cx g a ++ innerDefinedCalls cx g b
  | _ => []

def abstractDefined (cx : Cx) (g : G) (c : Tm) (inner : Bool := false) :
    Tm × List Tm × List Proof := Id.run do
  -- the outermost calls shown to evaluate (inside a call that is not, those of its argument),
  -- or with `inner` the innermost ones (so that the arguments of the others are normalized)
  let found := if inner then innerDefinedCalls cx g c else definedCalls cx g c
  let cs := found.toArray.qsort (fun a b => a.1.size > b.1.size) |>.toList
  let mut P := c
  let mut ss : List Tm := []
  let mut pds : List Proof := []
  for (s, pd) in cs do
    if !ss.contains s && occurs s P then
      P := replaceT s (.var (g.tys.length + ss.length)) P
      ss := ss ++ [s]
      pds := pds ++ [pd]
  return (P, ss, pds)

def idSubst (g : G) (ss : List Tm) : List Tm := (List.range g.tys.length).map Tm.var ++ ss

/-- `c` normalized, treating its evaluating calls as values. -/
def gnormOf (cx : Cx) (g : G) (c : Tm) (inner : Bool := false) : Tm × Tm × List Tm × List Proof :=
  let (P, ss, pds) := abstractDefined cx g c inner
  (P.norm.subst (idSubst g ss), P, ss, pds)

def eqSides : Tm → Option (Tm × Tm)
  | .op2 .eq a b => some (a, b)
  | .op2 (.cmp .eq) a b => some (a, b)
  | _ => none

def isLit : Tm → Bool
  | .lit _ => true
  | _ => false

/-! ## Words: bit-blasting -/

/-- Close a goal that is, once its evaluating calls are replaced by variables, a claim over
words and Booleans: the hypotheses of that form become premises (`mp`), the calls are
generalized (`gen`), and the solver's certificate closes the rest (`bv`). -/
def bvClose (cx : Cx) (g : G) : IO (Option Proof) := do
  let cs0 := (g.hyps ++ [g.claim]).flatMap (definedCalls cx g)
  let cs := (cs0.map (·.1)).eraseDups.toArray.qsort (fun a b => a.size > b.size) |>.toList
  -- the calls of a word or Boolean type
  let cs := cs.filter fun s => match wt cx.S g.tys s with
    | some (.bv _) | some .bool => true
    | _ => false
  let n := g.tys.length
  let abs (t : Tm) : Tm := (cs.zipIdx).foldl (fun acc (s, j) => replaceT s (.var (n + j)) acc) t
  let Γ' := g.tys ++ cs.filterMap fun s => wt cx.S g.tys s
  let isWord (t : Tm) : Bool := match toWord Γ' (abs t) with
    | some ⟨.bool, _⟩ => true
    | _ => false
  let hsel := g.hyps.zipIdx.filter fun (h, _) => isWord h
  let F := hsel.foldr (fun (h, _) acc => Tm.imp h acc) g.claim
  match toWord Γ' (abs F) with
  | some ⟨.bool, t⟩ =>
    let some cert ← cx.bv t | return none
    -- generalize the calls, outermost first; each is shown to evaluate in the goal so far
    let rec gens (j : Nat) (P : Tm) (gj : G) : List Tm → Option Proof
      | [] => some (.bv cert)
      | s :: rest =>
        let P' := replaceT s (.var (n + j)) P
        match defP cx gj s, wt cx.S gj.tys s with
        | some pd, some T =>
          (gens (j + 1) P' { gj with tys := gj.tys ++ [T], names := gj.names ++ [s!"_{n + j}"] } rest).map
            fun p => Proof.gen P' T s pd p
        | _, _ => none
    let some pF := gens 0 F g cs | return none
    return some (hsel.foldl (fun p (h, i) => Proof.mp h p (.hyp i)) pF)
  | _ => return none

/-! ## The simplifier -/

partial def simp (cx : Cx) (lemmas : List String) (g : G) (fuel : Nat := 200)
    (withHyps : Bool := true) : EM Proof := do
  if fuel == 0 then throw s!"simp: no progress after 200 steps\n{g.show cx}"
  let c := g.claim
  let step (g' : G) : EM Proof := simp cx lemmas g' (fuel - 1) withHyps
  -- a lemma with hypotheses (a measure's induction hypothesis): each hypothesis at the
  -- instance must be proven by `simp` here, without such lemmas
  let instH (k : Nat) (L : Law) (σ0 : Array (Option Tm)) : EM (Option (Tm × Proof)) := do
    if L.hyps.isEmpty then return instP cx g k L σ0 6
    if !withHyps then return none
    let some (σ, pds) := instArgs cx g L σ0 6 | return none
    let mut phs : List Proof := []
    for h in L.hyps.map (Tm.subst σ) do
      let r : Option Proof ← tryCatch (some <$> simp cx lemmas { g with claim := h } 40 false)
        (fun _ => pure none)
      match r with
      | some p => phs := phs ++ [p]
      | none => return none
    return some (L.claim.subst σ, .inst k σ pds phs)
  -- 1. close
  if c == .tt then return .eval 0
  if let some i := g.hyps.idxOf? c then return .hyp i
  if let some i := g.hyps.idxOf? .ff then return .absurd (.hyp i)
  for (h, i) in g.hyps.zipIdx do
    if let some j := g.hyps.idxOf? h.bnot then
      -- `h` and `!h`: false
      let y := freshFor [h] g
      return .absurd (.norm (Tm.bnot .tt) (.rwBool true true (Tm.bnot (.var y)) y h (.hyp i) (.hyp j)))
  if let .op2 .eq a b := c then
    if a == b then
      if let some p := defP cx g a then return p
  -- 2. normalize: as it is, then with the calls that evaluate as values (outermost, then
  -- innermost, so that the arguments of calls are simplified too)
  if c.norm != c then
    return .norm c.norm (← step { g with claim := c.norm })
  for inner in [false, true] do
    let (c', P, ss, pds) := gnormOf cx g c inner
    if c' != c then
      return .gnorm P ss pds (← step { g with claim := c' })
  -- 3. rewrite with hypotheses
  for (h, i) in g.hyps.zipIdx do
    if let some (l, r) := eqSides h then
      if !isLit l && l != r && occurs l c && !occurs l r then
        if let .op2 .eq _ _ := h then
          let y := freshFor [c] g
          let P := replaceT l (.var y) c
          return .rw false P y l r (.hyp i) (← step { g with claim := P.subst1 y r })
    if !isLit h && h != c && occurs h c then
      let y := freshFor [c] g
      let P := replaceT h (.var y) c
      return .rwBool false true P y h (.hyp i) (← step { g with claim := P.subst1 y .tt })
    if let .op1 .bnot b := h then
      if !isLit b && occurs b c then
        let y := freshFor [c] g
        let P := replaceT b (.var y) c
        return .rwBool false false P y b (.hyp i) (← step { g with claim := P.subst1 y .ff })
  -- 4. instantiate lemmas
  for ((name, L), k) in g.lemmas.zipIdx do
    -- the induction hypotheses, the laws named, and the facts (not equations) of derived
    -- instances (`Eq.reflexive<E>`)
    let isEq := (eqSides L.claim).isSome
    if (name == "ih" || lemmas.contains name || (name.contains '<' && !isEq)) &&
        (L.hyps.isEmpty || name == "ih") then
      let pat := (match eqSides L.claim with
        | some (l, _) => l
        | none => L.claim).norm
      -- an induction hypothesis is also matched at its calls (`f(x) *% 2 == ..` at `f(y)`)
      let pats := pat :: (if name == "ih" then (allCalls L.claim.norm).filter (· != pat) else [])
      for pat in pats do
      if let .var _ := pat then continue
      for u in subterms c do
        if let some σ0 := mtch (lemmaIsPat L) pat u (Array.replicate L.tys.length none) then
          if let some (inst, pinst) ← instH k L σ0 then
            -- the instance in normal form, as the goal is
            let instN := inst.norm
            let pN := if instN == inst then pinst else Proof.norm inst pinst
            if instN == c then return pN
            if !g.hyps.contains instN && instN != .tt then
              return .cut instN pN (← step { g with hyps := g.hyps ++ [instN] })
  -- 5. unfold
  for u in (allCalls c).reverse ++ allCalls c do
    if let .call f a := u then
      if let some fn := cx.S.fns[f]? then
        if let some pd := defP cx g a then
          let body := fn.body.subst [a]
          let (nb, _, _, _) := gnormOf cx g body
          let decided := match nb with
            | .ite .. => false
            | _ => true
          -- in a measure induction, a recursive call at variables is unfolded: the calls of
          -- its body are at smaller measures, where the hypothesis applies
          let atVars := (allCalls a).isEmpty && a.isVal &&
            g.lemmas.any fun (n, L) => n == "ih" && !L.hyps.isEmpty
          if !cx.recFns.contains f || decided || atVars then
            let y := freshFor [c] g
            let P := replaceT u (.var y) c
            return .unfold false P y f a pd (← step { g with claim := P.subst1 y body })
  -- 6. words: the solver; or hypotheses over words that contradict each other
  if let some p ← bvClose cx g then return p
  if !g.hyps.isEmpty then
    if let some p ← bvClose cx { g with claim := .ff } then return .absurd p
  -- 6b. unfold a recursive call whose first test is decided (a list of known shape: its
  -- next test, on the index or the length, is split below)
  for u in (allCalls c).reverse do
    if let .call f a := u then
      if let some fn := cx.S.fns[f]? then
        if let some pd := defP cx g a then
          let body := fn.body.subst [a]
          let (nb, _, _, _) := gnormOf cx g body
          let headDecided := match nb, body with
            | .ite c' .., .ite c0 .. => c' != c0 && c' != c0.norm
            | _, _ => false
          if cx.recFns.contains f && headDecided then
            let y := freshFor [c] g
            let P := replaceT u (.var y) c
            return .unfold false P y f a pd (← step { g with claim := P.subst1 y body })
  -- 7. split the claim
  match c with
  | .ite h c₀ (.lit (.bool true)) =>
    if let some pd := boolP cx g h then
      return .intro pd (← step { g with hyps := g.hyps ++ [h], claim := c₀ })
  | .ite a _ (.lit (.bool false)) =>
    -- a conjunction: the first part, then the rest with it as a hypothesis
    let pa ← step { g with claim := a }
    return .cut a pa (← step { g with hyps := g.hyps ++ [a] })
  | _ => pure ()
  for b in iteConds c do
    if !g.hyps.contains b && !g.hyps.contains b.bnot then
      if let some pd := boolP cx g b then
        let pt ← step { g with hyps := g.hyps ++ [b] }
        let pf ← step { g with hyps := g.hyps ++ [b.bnot] }
        return .cases b pd pt pf
  throw s!"simp cannot close the goal\n{g.show cx}"

/-! ## Induction and case analysis -/

def inductP (cx : Cx) (g : G) (x : Nat) (gen : List Nat) (withIH : Bool)
    (k : G → EM Proof) : EM Proof := do
  unless g.hyps.isEmpty do throw "induction: the goal has hypotheses (use it before `intro`)"
  let some (.data d) := g.tys[x]? | throw "induction: the parameter is not of an enum type"
  let some cs := cx.S.datas[d]? | throw "induction: unknown datatype"
  let Gs := x :: gen
  let xn := (g.names[x]?).getD s!"x{x}"
  let mut ps : List Proof := []
  for (T, kk) in cs.zipIdx do
    let fields := spine T
    let Γ' := g.tys ++ fields
    let ihs := if withIH then ihLaws Γ' Gs g.claim x d g.tys.length T else []
    let g' : G := {
      lemmas := g.lemmas ++ ihs.map fun L => ("ih", L)
      tys := Γ'
      names := g.names ++ (List.range fields.length).map fun j => s!"{xn}.{j}"
      hyps := []
      claim := caseClaim g.claim x d kk g.tys.length T }
    -- the kernel adds the induction hypotheses whether the script uses them or not
    let p ← k { g' with lemmas := g.lemmas ++ (ihLaws Γ' Gs g.claim x d g.tys.length T).map fun L =>
                  ((if withIH then "ih" else "_"), L) }
    ps := ps ++ [p]
  return .induct x Gs ps

/-! ## Running a script -/

def paramIdx (g : G) (n : String) : EM Nat :=
  match g.names.idxOf? n with
  | some i => pure i
  | none => throw s!"`{n}` is not a variable of the goal ({", ".intercalate g.names})"

/-- Well-founded induction on the `w`-bit measure `m`, generalizing `G`: the case has the
measure's value as a new variable `z`, the hypothesis `m == z`, and the lemma `ih`: the claim
wherever the measure is below `z`. -/
def measureP (cx : Cx) (g : G) (m : Tm) (gen : List Nat) (k : G → EM Proof) : EM Proof := do
  unless g.hyps.isEmpty do throw "induction: the goal has hypotheses (use it before `intro`)"
  let some (.bv w) := wt cx.S g.tys m | throw "induction: the measure is not a word"
  let some pd := defP cx g m | throw "induction: cannot show that the measure evaluates"
  let z := g.tys.length
  let L := measureLaw g.tys gen g.claim m w
  let p ← k { g with lemmas := g.lemmas ++ [("ih", L)], tys := g.tys ++ [.bv w],
                     names := g.names ++ ["measure"], hyps := [.eq m (.var z)] }
  return .measure m w gen pd p

/-- Mutual induction on `x` with the family `fam` (its first member the goal's). -/
def minductFam (cx : Cx) (g : G) (x : Nat) (gen : List Nat) (fam : List (Nat × Tm))
    (k : G → EM Proof) : EM Proof := do
  let Gs := x :: gen
  let xn := (g.names[x]?).getD s!"x{x}"
  let mut ps : List Proof := []
  for q in fam do
    let some cs := cx.S.datas[q.1]? | throw "induction: unknown datatype"
    for (T, kk) in cs.zipIdx do
      let fields := spine T
      let Γ' := g.tys.set x (.data q.1) ++ fields
      let ihs := mihLaws fam Γ' Gs x g.tys.length T
      ps := ps ++ [← k {
        lemmas := g.lemmas ++ ihs.map fun L => ("ih", L)
        tys := Γ'
        names := g.names ++ (List.range fields.length).map fun j => s!"{xn}.{j}"
        hyps := []
        claim := q.2.subst1 x (.op1 (.tag q.1 kk) (spineTm g.tys.length T))
        exprs := g.exprs }]
  return .minduct x Gs fam ps

/-- Mutual induction on `x`: the goal's claim and, for each law named, its claim for another
enum (its parameters matched by name with the goal's, the one of an enum type left over
becoming `x`); the cases are those of `mcases`, with every member's claim at the fields of a
member type as `ih`. -/
def minductP (cx : Cx) (g : G) (x : Nat) (gen : List Nat) (withs : List String)
    (k : G → EM Proof) : EM Proof := do
  unless g.hyps.isEmpty do throw "induction: the goal has hypotheses (use it before `intro`)"
  let some (.data d) := g.tys[x]? | throw "induction: the parameter is not of an enum type"
  let mut fam : List (Nat × Tm) := [(d, g.claim)]
  for ln in withs do
    let some rl := cx.stmts.lookup ln | throw s!"induction: `{ln}` is not a law the data kernel translated"
    let mut σ : List Tm := []
    let mut dj : Option Nat := none
    for (pn, T) in rl.params do
      match g.names.idxOf? pn with
      | some i =>
        if i != x && g.tys[i]? == some T then σ := σ ++ [.var i]
        else match T with
          | .data d' => if dj.isNone then dj := some d'; σ := σ ++ [.var x] else throw s!"induction: `{ln}` has two parameters of enum types not in the goal"
          | _ => throw s!"induction: parameter `{pn}` of `{ln}` does not match the goal's"
      | none =>
        match T with
        | .data d' =>
          if dj.isNone then dj := some d'; σ := σ ++ [.var x]
          else throw s!"induction: `{ln}` has two parameters of enum types not in the goal"
        | _ => throw s!"induction: parameter `{pn}` of `{ln}` is not a parameter of the goal"
    let some d' := dj | throw s!"induction: `{ln}` has no parameter of another enum type"
    fam := fam ++ [(d', rl.law.claim.subst σ)]
  minductFam cx g x gen fam k

/-- A lemma by name: its position in the goal's lemmas. -/
def lemmaIdx (g : G) (n : String) : EM (Nat × Law) :=
  match (g.lemmas.zipIdx.reverse.find? (·.1.1 == n)) with
  | some ((_, L), k) => pure (k, L)
  | none => throw s!"`{n}` is not a law proven before this one (over data, a lemma must be proven by the data kernel or translated by it)"

/-- Law `n` at the script's argument expressions, or (`args = none`) matched against `target`:
the instance and its proof. Hypotheses of the lemma are proven by `simp`. -/
def lemmaInst (cx : Cx) (g : G) (n : String) (args : Option (List String)) (target : Option Tm) :
    EM (Tm × Proof) := do
  let (k, L) ← lemmaIdx g n
  let σ0 ← match args with
    | some as =>
      let ts ← as.mapM fun a => match g.exprs.lookup a with
        | some t => pure t
        | none => throw s!"`{a}`: the data kernel could not translate this expression"
      if ts.length != (L.tys.length - L.rigid.length) then
        throw s!"`{n}` takes {L.tys.length} arguments"
      pure ((ts.map some).toArray)
    | none =>
      let some t := target | throw s!"`{n}` needs arguments here"
      let pats := [(L.claim, t), (L.claim.norm, t.norm)]
      match firstSome pats fun (pat, u) => mtch (lemmaIsPat L) pat u (Array.replicate L.tys.length none) with
      | some σ0 => pure σ0
      | none => throw s!"`{n}` does not match the goal\n{g.show cx}"
  let some (σ, pds) := instArgs cx g L σ0 6
    | throw s!"`{n}`: cannot show that its arguments evaluate (or they have the wrong types)"
  let mut phs : List Proof := []
  for h in L.hyps.map (Tm.subst σ) do
    phs := phs ++ [← simp cx [] { g with claim := h } 40 false]
  return (L.claim.subst σ, .inst k σ pds phs)

/-- Close a goal that is `true` or `s == s` after normalizing, if it is. -/
def closeTrivial (cx : Cx) (g : G) : Option Proof :=
  if g.claim == .tt then some (.eval 0)
  else if g.claim.norm == .tt then some (.norm .tt (.eval 0))
  else match g.claim with
    | .op2 .eq a b => if a == b then defP cx g a else none
    | _ => none

partial def run (cx : Cx) (ts : List Clever.Kernel.Tactic) (g : G) : EM Proof := do
  match ts with
  | [] => throw s!"the script ends with an open goal\n{g.show cx}"
  | t :: rest =>
    match t with
    | .induction spec =>
      if spec.startsWith "decreasing " then
        let e := (spec.drop 11).toString
        let some m := g.exprs.lookup e | throw s!"induction: the data kernel could not translate the measure `{e}`"
        -- every variable is generalized but those a lemma fixes
        let fixed := g.lemmas.flatMap (·.2.rigid)
        let Gs := (List.range g.tys.length).filter (!fixed.contains ·)
        return ← measureP cx g m Gs (run cx rest)
      let ws := (spec.replace "," " ").splitOn " " |>.filter (· != "")
      match ws with
      | x :: more =>
        let gen ← match more with
          | "generalizing" :: ys => (ys.takeWhile (· != "with")).mapM (paramIdx g)
          | _ => pure []
        let withs := (more.dropWhile (· != "with")).drop 1
        let xi ← paramIdx g x
        match g.tys[xi]? with
        | some (.bv _) =>
          unless withs.isEmpty do throw "induction: `with` is for enums"
          measureP cx g (.var xi) (xi :: gen) (run cx rest)
        | _ =>
          if withs.isEmpty then inductP cx g xi gen true (run cx rest)
          else minductP cx g xi gen withs (run cx rest)
      | [] => throw "`induction` needs a parameter name"
    | .cases e =>
      match g.names.idxOf? e with
      | some x =>
        match g.tys[x]? with
        | some (.data _) => inductP cx g x [] false (run cx rest)
        | some .bool =>
          let b : Tm := .var x
          let pt ← run cx rest { g with hyps := g.hyps ++ [b] }
          let pf ← run cx rest { g with hyps := g.hyps ++ [b.bnot] }
          pure (.cases b .simpleDef pt pf)
        | _ => throw s!"cases: `{e}` is neither of an enum type nor a Bool"
      | none =>
        let some b := g.exprs.lookup e
          | throw s!"cases: `{e}` is not a parameter, and the data kernel could not translate it"
        match wt cx.S g.tys b with
        | some .bool =>
          let some pd := boolP cx g b | throw s!"cases: cannot show that `{e}` evaluates"
          let pt ← run cx rest { g with hyps := g.hyps ++ [b] }
          let pf ← run cx rest { g with hyps := g.hyps ++ [b.bnot] }
          pure (.cases b pd pt pf)
        | some (.data d) =>
          let some pd := defP cx g b | throw s!"cases: cannot show that `{e}` evaluates"
          let some cs := cx.S.datas[d]? | throw "cases: unknown datatype"
          let mut ps : List Proof := []
          for (T, kk) in cs.zipIdx do
            let fields := spine T
            ps := ps ++ [← run cx rest { g with
              tys := g.tys ++ fields
              names := g.names ++ (List.range fields.length).map fun j => s!"_{e}.{j}"
              hyps := g.hyps ++ [.eq b (.op1 (.tag d kk) (spineTm g.tys.length T))] }]
          pure (.ecases b pd ps)
        | _ => throw s!"cases: `{e}` is neither a Bool nor of an enum type"
    | .simp ls => simp cx ls g
    | .rfl =>
      match g.claim with
      | .op2 .eq a b =>
        if a == b then
          match defP cx g a with
          | some p => pure p
          | none => throw s!"rfl: cannot show that the term evaluates\n{g.show cx}"
        else throw s!"rfl: the sides differ\n{g.show cx}"
      | _ => throw s!"rfl: the goal is not an equation\n{g.show cx}"
    | .decide =>
      if g.claim.varBound == 0 then pure (.eval 10000)
      else throw "decide: the claim has variables (laws over data are decided only when closed)"
    | .intro =>
      match g.claim with
      | .ite h c₀ (.lit (.bool true)) =>
        match boolP cx g h with
        | some pd => pure (.intro pd (← run cx rest { g with hyps := g.hyps ++ [h], claim := c₀ }))
        | none => throw s!"intro: cannot show that the hypothesis is a Boolean\n{g.show cx}"
      | _ => throw s!"intro: the goal is not an implication\n{g.show cx}"
    | .exact n args =>
      unless rest.isEmpty do throw "`exact` closes the goal: nothing may follow it"
      let (inst, p) ← lemmaInst cx g n args (some g.claim)
      if inst == g.claim then pure p
      else if inst.norm == g.claim.norm then pure (.norm inst p)
      else throw s!"exact: `{n}` is not the goal\n{g.show cx}"
    | .use n args =>
      let (inst, p) ← lemmaInst cx g n (some args) none
      pure (.cut inst p (← run cx rest { g with hyps := g.hyps ++ [inst] }))
    | .rewrite ls =>
      let mut g := g
      let mut wraps : List (Proof → Proof) := []
      for n in ls do
        let (_, L) ← lemmaIdx g n
        let .op2 .eq l _ := L.claim
          | throw s!"rewrite: `{n}` is not an equation the data kernel can rewrite with (`==` of words, Booleans or tuples)"
        -- every instance of the left side in the goal, again in what the rewriting produced
        -- (a few rounds: an equation that reproduces its left side does not loop)
        let insts0 := (subterms g.claim).filter fun u =>
          (mtch (lemmaIsPat L) l u (Array.replicate L.tys.length none)).isSome
        if insts0.isEmpty then throw s!"rewrite: no instance of the left side of `{n}`\n{g.show cx}"
        for _ in List.range 8 do
        let insts := (subterms g.claim).filter fun u =>
          (mtch (lemmaIsPat L) l u (Array.replicate L.tys.length none)).isSome
        if insts.isEmpty then break
        for u in insts.eraseDups do
          if !occurs u g.claim then continue
          let some σ0 := mtch (lemmaIsPat L) l u (Array.replicate L.tys.length none) | continue
          let (inst, pinst) ← lemmaInst cx g n none (some u) <|> (do
            let (k, L) ← lemmaIdx g n
            let some (σ, pds) := instArgs cx g L σ0 6
              | throw s!"rewrite: cannot show that the arguments of `{n}` evaluate"
            pure (L.claim.subst σ, Proof.inst k σ pds []))
          let .op2 .eq lσ rσ := inst | throw "rewrite: internal error"
          if lσ != u then continue
          let y := freshFor [g.claim] g
          let P := replaceT u (.var y) g.claim
          wraps := wraps ++ [fun pb => Proof.rw false P y lσ rσ pinst pb]
          g := { g with claim := P.subst1 y rσ }
      let pb ← match rest, closeTrivial cx g with
        | [], some p => pure p
        | [], none => throw s!"the script ends with an open goal\n{g.show cx}"
        | _, _ => run cx rest g
      pure (wraps.foldr (fun w p => w p) pb)
    | t => throw s!"`{t.render}` is not available for laws over data yet"

/-! ## Proofs nobody wrote -/

/-- "`f` evaluates at every argument": the lemma `simp` needs before it can unfold a call
whose argument contains a call of `f`. -/
def totalLaw (f : Nat) (fn : Fn) : Law :=
  { tys := spine fn.arg, claim := Tm.defined (.call f (spineTm 0 fn.arg)) }

/-- Try `simp`, then `induction x; simp` on each variable of an enum type. -/
def autoProve (cx : Cx) (lemmas : List (String × Law)) (L : Law) (names : List String)
    (fuel : Nat := 80) : IO (Option Proof) := do
  let g : G := { lemmas, tys := L.tys, names, hyps := L.hyps, claim := L.claim }
  if let .ok p ← (simp cx [] g fuel).run then return some p
  for (T, x) in L.tys.zipIdx do
    if let .data _ := T then
      if let .ok p ← (inductP cx g x [] true (fun g' => simp cx [] g' fuel)).run then return some p
  return none

/-- The totality lemmas the kernel accepts, for the functions of the signature (callees
first; two rounds, so that a function may use the totality of one translated after it). -/
def autoTotals (cx : Cx) : IO (List (String × Law)) := do
  -- no solver here: totality is structural
  let cx := { cx with bv := fun _ => pure none }
  let mut out : List (String × Law) := []
  let mut done : List Nat := []
  for _ in [0, 1] do
    for (fn, f) in (cx.S.fns.zipIdx).reverse do
      if done.contains f then continue
      let L := totalLaw f fn
      let names := (List.range L.tys.length).map fun i => s!"a{i}"
      if let some p ← autoProve cx out L names then
        if checkLaw cx.S (out.map (·.2)) L p then
          out := out ++ [((cx.fnNames[f]?).getD s!"f{f}" ++ ".total", L)]
          done := f :: done
  -- functions of one enum argument that call each other through another enum (a tree and a
  -- forest): mutual induction, with the totality of one function of each other enum
  for (fn, f) in (cx.S.fns.zipIdx).reverse do
    if done.contains f then continue
    let .data d := fn.arg | continue
    let mut fam : List (Nat × Tm) := [(d, (totalLaw f fn).claim)]
    for (fn', f') in cx.S.fns.zipIdx do
      if let .data d' := fn'.arg then
        if f' != f && !fam.any (·.1 == d') then fam := fam ++ [(d', (totalLaw f' fn').claim)]
    if fam.length < 2 then continue
    let L := totalLaw f fn
    let g : G := { lemmas := out, tys := L.tys, names := ["a0"], hyps := [], claim := L.claim }
    if let .ok p ← (minductFam cx g 0 [] fam (fun g' => simp cx [] g' 80)).run then
      if checkLaw cx.S (out.map (·.2)) L p then
        out := out ++ [((cx.fnNames[f]?).getD s!"f{f}" ++ ".total", L)]
        done := f :: done
  return out

/-- Run a script on a translated law, with the laws proven before as lemmas. -/
def prove (cx : Cx) (lemmas : List (String × Law)) (l : FromCore.RLaw)
    (ts : List Clever.Kernel.Tactic) (exprs : List (String × Tm) := []) : EM Proof :=
  run cx ts { lemmas, tys := l.law.tys, names := l.params.map (·.1), hyps := l.law.hyps,
              claim := l.law.claim, exprs }

end Clever.Proof.Tactic.Rec
