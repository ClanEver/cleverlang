import Clever.Flow.Linear.Search
import Clever.Flow.Linear.Invariant
import Clever.Flow.Interp

/-!
# Clever.Flow.Linear.Query — the linear fact engine (SPEC-v2 §1.2–1.5)

One forward walk over a function's Flow. The state at a program point is a **disjunction
of paths** (at most 8), each a list of facts that hold on that path, and a map from locals
to linear forms over atoms (`Lin`, shared by the paths). A write never invalidates a fact:
facts are about atoms, and a write gives the local a new form (§1.2's versions).

* Exact arithmetic (§1.3) maps the result to a linear form; an operation the engine cannot
  prove exact gives a fresh **term** atom, hash-consed on the operation and its operands'
  forms, so equal expressions are one atom (value numbering, P2). Loads and call results
  are fresh atoms. Atoms carry their range axiom. The axioms of a definition (`lshr`,
  `udiv`, `urem`, `and`, `or`, `mulhiU` by a constant, carries) are written over the
  operands' forms, and a form may be exact only on the current paths (`7 - p` under
  `p <= 7`). So they belong to the atom, and reach every query, only when every operand
  form lies in its range by the atom ranges alone; otherwise they are facts of the current
  paths (`setTerm`). Why the first case is sound: on a path that never computes the term,
  the atom is unconstrained except by these axioms, and for every value of in-range
  operands some value of the atom satisfies them (SPEC-v2 §1.3).
* Comparisons record their operands; a branch, a passed guard, a `brIf` or an `assume`
  adds the comparison (or its negation) to every path.
* An `ite` whose arms write slots is joined by splitting: each written slot gets a fresh
  join atom, equal to the arm's value on that arm's paths (§1.4). An arm that cannot fall
  through drops out. Past 8 paths the paths are weakened to the facts common to all of them
  (sound; later queries say *join* when they fail). Blocks join their exits the same way.
* A loop head gets a fresh atom per slot the body writes. Facts from before the loop stay
  (they are about atoms the loop cannot change); invariants come from the templates of
  §1.5, kept only if initiation and consecution are proven (Houdini, at most 4 rounds).
* A guard `ite c [trap] []` is removed when every path, with `c` added, is refuted by a
  checked certificate (§1.6).

The walk over Flow's structure is tested, not proven (§1.11). Each fact rule is a lemma of
`Linear/Lemmas.lean`; each refutation is checked by the proven `Cert.check`.
-/

namespace Clever.Flow.Linear

/-- What an atom stands for; used to say why a check was kept (§1.9). -/
inductive AKind where
  | param (name : String)
  | load | call | wrap | nonlinear | opaque | phi | head | bool
  /-- A term with definition axioms (`lshr`, `udiv`, `urem`, `and`, `or`, `mulhiU` and
  carries by constants): linear facts relate it to its operands. -/
  | derived
  deriving BEq, Inhabited, Repr

/-- Taint bits: what a value depends on. -/
def tLoad : UInt8 := 1
def tCall : UInt8 := 2
def tNonlin : UInt8 := 4
def tWrap : UInt8 := 8
def tOpaque : UInt8 := 16

def AKind.taint : AKind → UInt8
  | .load => tLoad | .call => tCall | .nonlinear => tNonlin | .wrap => tWrap
  | .opaque => tOpaque | _ => 0

structure TermKey where
  op   : String
  w    : Nat
  args : List Lin
  deriving BEq, Hashable

/-- Is `l` the label of a measure probe (`Lower` names them `ghost$measure<k>`)? -/
def isMeasureProbe (l : String) : Bool := (l.splitOn "ghost$measure").length > 1

/-- A program point: a disjunction of paths (`[]`: unreachable) and the form of each local. -/
structure S where
  paths  : List (List LFact) := [[]]
  cur    : Std.HashMap LocalId Lin := {}
  /-- Some join on the way here dropped facts (more than 8 paths). -/
  joined : Bool := false
  deriving Inhabited

/-- Why a guard stayed (SPEC-v2 §1.9) and, for `missing`, a suggested `requires`. -/
structure Kept where
  why  : String
  hint : String := ""
  deriving Repr, Inhabited

structure Env where
  widths  : Array Nat := #[]
  kinds   : Array AKind := #[]
  taints  : Array UInt8 := #[]
  axioms  : Array (List LFact) := #[]
  terms   : Std.HashMap TermKey Nat := {}
  /-- Definition axioms added to paths (`addAxioms`): a slice takes them without counting
  them against its cap, as the atom's own axioms were. -/
  axFacts : Std.HashSet LFact := {}
  /-- `y ↦ xs`: the atoms `xs` whose definition axioms mention `y`. -/
  axUsers : Std.HashMap Nat (List Nat) := {}
  cmpOf   : Std.HashMap Nat (BinOp × Lin × Lin) := {}
  pendAdd : Std.HashMap Nat (Lin × Lin) := {}
  exits   : Std.HashMap String (List S) := {}
  queries : Nat := 0
  budgetHit : Bool := false
  /-- Removed guards: site, reason, number of facts in the certificate. -/
  removed : Array (Nat × TrapReason × Nat) := #[]
  kept    : Std.HashMap Nat Kept := {}
  errors  : Array String := #[]
  trace   : Array String := #[]
  /-- Measure probes (SPEC-v2 §5.3), by block label: whether every query of the probe
  succeeded, and the largest certificate. -/
  probes  : Std.HashMap String (Bool × Nat) := {}
  deriving Inhabited

structure Ctx where
  locals : Std.HashMap LocalId Local
  checkElisions : Bool := false
  maxQueries : Nat := 2000
  maxPaths : Nat := 8
  sliceFacts : Nat := 96
  scanFacts : Nat := 1024
  /-- Inside a ghost block (a `requires` clause, SPEC-v2 §1.3): its guards passed in the
  checking wrapper, so they are only read, never removed or reported. -/
  ghost : Bool := false
  /-- A Houdini round that will be repeated (§1.5): only the facts matter, so guards are
  passed without a query. -/
  dry : Bool := false
  /-- Sites whose queries are traced into `Env.trace` (debugging). -/
  traceSites : List Nat := []
  /-- Inside the measure probe with this label (SPEC-v2 §5.3). -/
  probe : Option String := none

abbrev WM := ReaderT Ctx (StateM Env)

/-! ## Atoms -/

def newAtom (w : Nat) (k : AKind) (ax : Nat → List LFact := fun _ => []) (taint : UInt8 := 0) :
    WM Nat := do
  let e ← get
  let x := e.widths.size
  let axs := ax x
  let users := (axs.flatMap LFact.atoms).eraseDups.foldl (fun m y =>
    if y == x then m else m.insert y (x :: m.getD y [])) e.axUsers
  set { e with widths := e.widths.push w, kinds := e.kinds.push k,
               taints := e.taints.push (taint ||| k.taint), axioms := e.axioms.push axs,
               axUsers := users }
  pure x

def taintOf (l : Lin) : WM UInt8 := do
  let e ← get
  pure (l.atoms.foldl (fun t x => t ||| (e.taints[x]?.getD 0)) 0)

/-- The atom for `op(args)` at width `w`: the same atom for the same operation on equal
forms (hash-consing). -/
def termAtom (op : String) (w : Nat) (args : List Lin) (k : AKind)
    (ax : Nat → List LFact := fun _ => []) : WM Nat := do
  let key : TermKey := { op, w, args }
  if let some x := (← get).terms.get? key then return x
  let t ← args.foldlM (fun t a => do pure (t ||| (← taintOf a))) 0
  let x ← newAtom w k ax t
  modify fun e => { e with terms := e.terms.insert key x }
  pure x

def widthOf (id : LocalId) : WM (Option Nat) := do
  match (((← read).locals.get? id).map (·.ty) : Option VTy) with
  | some (.bv w) => pure (some w.bits)
  | _ => pure none

def isSlot (id : LocalId) : WM Bool := do
  pure (((← read).locals.get? id).any fun l => l.mutable && l.ty matches .bv _)

def opLin (s : S) (o : Operand) : Option Lin := match o with
  | .imm _ n => some (Lin.ofInt n)
  | .local id => s.cur.get? id

/-- The form of operand `o`, or a fresh atom when the engine knows nothing about it. -/
def opLinOr (s : S) (o : Operand) (w : Nat) : WM Lin := do
  match opLin s o with
  | some l => pure l
  | none => pure (Lin.atom (← newAtom w .opaque))

def maxOf (w : Nat) : Int := (2 ^ w : Nat) - 1

def rangeAxioms (e : Env) (x : Nat) : List LFact :=
  [LFact.le (Lin.ofInt 0) (Lin.atom x), LFact.le (Lin.atom x) (Lin.ofInt (maxOf (e.widths[x]?.getD 64)))]

/-- Upper and lower bound of a form from the atoms' ranges alone. -/
def bounds (e : Env) (l : Lin) : Int × Int :=
  l.terms.foldl (fun (lo, hi) (x, c) =>
    let m := maxOf (e.widths[x]?.getD 64)
    if c > 0 then (lo, hi + c * m) else (lo + c * m, hi)) (l.const, l.const)

/-! ## Queries -/

/-- The facts of `path` connected to the atoms of `goal` (nearest first, at most `cap`,
plus up to `cap` path definition axioms), the definition axioms of their atoms, and range
axioms; and how many path facts it took. -/
def slice (path : List LFact) (goal : List LFact) (cap : Nat) : WM (Array LFact × Nat) := do
  let ctx ← read
  let e ← get
  let window := (path.take ctx.scanFacts).toArray
  let mut atoms : Std.HashSet Nat := {}
  let mut taken : Array Bool := Array.replicate window.size false
  let mut chosen : Array LFact := #[]
  -- the strongest bound seen for each linear part: a weaker copy adds nothing
  let mut best : Std.HashMap (List (Nat × Int)) Int := {}
  let mut axs : Array LFact := #[]
  let mut pending : Array Nat := (goal.flatMap LFact.atoms).toArray
  let mut changed := true
  let mut rounds := 0
  while changed && rounds < 6 do
    changed := false
    rounds := rounds + 1
    -- new atoms bring their definition axioms (and the atoms those mention)
    while !pending.isEmpty do
      let x := pending.back!
      pending := pending.pop
      if atoms.contains x then continue
      atoms := atoms.insert x
      for a in e.axioms[x]?.getD [] do
        axs := axs.push a
        for y in a.atoms do
          unless atoms.contains y do pending := pending.push y
      -- atoms defined from `x` (their axioms relate them to `x`)
      if axs.size < cap then
        for u in e.axUsers.getD x [] do
          unless atoms.contains u do pending := pending.push u
    for h : i in [0:window.size] do
      if chosen.size ≥ cap && axs.size ≥ cap then break
      if taken[i]! then continue
      let f := window[i]
      if f.atoms.any atoms.contains then
        let ax := e.axFacts.contains f
        if (if ax then axs.size ≥ cap else chosen.size ≥ cap) then continue
        taken := taken.set! i true
        -- `lin ≤ 0`: a larger constant is a stronger fact
        if let some k := best.get? f.lin.terms then
          if k ≥ f.lin.const then continue
        best := best.insert f.lin.terms f.lin.const
        if ax then axs := axs.push f else chosen := chosen.push f
        changed := true
        for y in f.atoms do
          unless atoms.contains y do pending := pending.push y
    if !pending.isEmpty then changed := true
  let ranges := atoms.toList.flatMap (rangeAxioms e)
  pure (goal.toArray ++ chosen ++ axs ++ ranges.toArray, chosen.size)

/-- Is `hyps` (a slice) refuted? `some n`: by a checked certificate using `n` facts. -/
def refuteSlice (hyps : Array LFact) : WM (Option Nat) := do
  match refute hyps with
  | .inl (.ok r) => pure (r.map (·.2))
  | .inl (.error msg) =>
    modify fun e => { e with errors := e.errors.push msg }
    pure none
  | .inr budget =>
    if budget then modify fun e => { e with budgetHit := true }
    pure none

/-- One query (§1.4): is `goal` contradictory on every path of `s`? An exactness query
(`exact`) whose slices hold no path fact is not run: the ranges were already tried, and it
would only spend the budget. -/
def query (s : S) (goal : List LFact) (exact : Bool := false) : WM (Option Nat) := do
  if s.paths.isEmpty then return some 0
  let ctx ← read
  let small := ctx.sliceFacts / 3
  let mut slices : Array (Array LFact × Nat × List LFact) := #[]
  let mut any := false
  for p in s.paths do
    let (h, n) ← slice p goal small
    slices := slices.push (h, n, p)
    any := any || n > 0
  if exact && !any then return none
  let e ← get
  if e.queries ≥ ctx.maxQueries then
    set { e with budgetHit := true }
    return none
  set { e with queries := e.queries + 1 }
  let mut n := 0
  for (h, used, p) in slices do
    -- a small slice first (fast, and Fourier–Motzkin stays small); the full one if the
    -- small one was cut off and did not suffice
    match ← refuteSlice h with
    | some k => n := max n k
    | none =>
      if used < small then return none
      let mut done := false
      for cap in [ctx.sliceFacts / 2, ctx.sliceFacts] do
        let (h', used') ← slice p goal cap
        if let some k ← refuteSlice h' then
          n := max n k
          done := true
          break
        if used' < cap then break
      unless done do return none
  pure (some n)

def implies (s : S) (f : LFact) (exact : Bool := false) : WM Bool := do
  if f.trivial then return true
  pure (← query s [f.neg] exact).isSome

/-- `l ≤ m` on every path (exactness, §1.3): by the ranges, or by a query. -/
def provedLe (s : S) (l : Lin) (m : Int) : WM Bool := do
  let (_, hi) := bounds (← get) l
  if hi ≤ m then return true
  implies s (LFact.le l (Lin.ofInt m)) (exact := true)

def provedNonneg (s : S) (l : Lin) : WM Bool := do
  let (lo, _) := bounds (← get) l
  if lo ≥ 0 then return true
  implies s (LFact.le (Lin.ofInt 0) l) (exact := true)

/-! ## Facts of conditions -/

def condFacts (s : S) (c : Operand) (truth : Bool) : WM (Option (List LFact)) := do
  match c with
  | .imm _ n => pure (some (if (n != 0) == truth then [] else [⟨Lin.ofInt 1⟩]))
  | .local _ =>
    let some l := opLin s c | return none
    let some x := l.isAtom? | return none
    match (← get).cmpOf.get? x with
    | some (op, a, b) => pure (cmpFacts op a b truth)
    | none =>
      -- a boolean known only as an atom: `x ≠ 0` / `x = 0`
      if (← get).widths[x]? == some 1 then
        pure (some [if truth then LFact.le (Lin.ofInt 1) l else LFact.le l (Lin.ofInt 0)])
      else pure none

def addFacts (s : S) (fs : List LFact) : S :=
  if fs.isEmpty then s else { s with paths := s.paths.map (fs ++ ·) }

/-- `x = l` as two facts. -/
def eqFacts (x : Lin) (l : Lin) : List LFact := [LFact.le x l, LFact.le l x]

/-! ## Joins -/

/-- The facts common to all paths. -/
def common (paths : List (List LFact)) : List LFact :=
  match paths with
  | [] => []
  | p :: rest =>
    let sets : List (Std.HashSet LFact) := rest.map fun q => q.foldl (·.insert ·) {}
    p.filter fun f => sets.all (·.contains f)

def weaken (s : S) (maxPaths : Nat) : S :=
  if s.paths.length ≤ maxPaths then s
  else { s with paths := [common s.paths], joined := true }

/-- Join states at a control-flow merge; `slots` are the locals that may differ. -/
def join (states : List S) (slots : List LocalId) : WM S := do
  let live := states.filter (!·.paths.isEmpty)
  match live with
  | [] => pure { (states.headD {}) with paths := [] }
  | [x] => pure x
  | first :: _ =>
    let mut cur := first.cur
    let mut per : List (List (List LFact)) := live.map (·.paths)
    for x in slots.eraseDups do
      let vals := live.map (·.cur.get? x)
      let same := match vals with
        | some v :: rest => rest.all (· == some v)
        | _ => false
      if same then
        if let some (some v) := vals.head? then cur := cur.insert x v
        continue
      let some w ← widthOf x | continue
      -- a join of values inherits what they depend on (for the report of §1.9)
      let t ← vals.foldlM (fun t v? => do match v? with
        | some v => pure (t ||| (← taintOf v))
        | none => pure t) (0 : UInt8)
      let φ ← newAtom w .phi (taint := t)
      per := (per.zip vals).map fun (ps, v?) => match v? with
        | some v => ps.map (eqFacts (Lin.atom φ) v ++ ·)
        | none => ps
      cur := cur.insert x (Lin.atom φ)
    pure (weaken { paths := per.flatten, cur, joined := live.any (·.joined) } (← read).maxPaths)

/-! ## The walk -/

/-- Record that `d` holds form `l` (an exact result). A compound form gets its range as a
fact, since no atom carries it. -/
def define (s : S) (d : LocalId) (l : Lin) (w : Nat) : WM S := do
  let s := { s with cur := s.cur.insert d l }
  if l.isAtom?.isSome || l.isConst?.isSome then return s
  let (lo, hi) := bounds (← get) l
  let mut fs := []
  if hi > maxOf w then fs := LFact.le l (Lin.ofInt (maxOf w)) :: fs
  if lo < 0 then fs := LFact.le (Lin.ofInt 0) l :: fs
  pure (addFacts s fs)

def fresh (s : S) (d : LocalId) (k : AKind) (ax : Nat → List LFact := fun _ => []) : WM S := do
  let some w ← widthOf d | return { s with cur := s.cur.erase d }
  let x ← newAtom w k ax
  pure { s with cur := s.cur.insert d (Lin.atom x) }

/-- Definition axioms that hold on the current paths only: added to them like any fact. -/
def addAxioms (s : S) (fs : List LFact) : WM S := do
  modify fun e => { e with axFacts := fs.foldl (·.insert ·) e.axFacts }
  pure (addFacts s fs)

/-- Does form `l` lie in `[0, 2^w)` by the atom ranges alone, so on every path? -/
def inRange (e : Env) (l : Lin) (w : Nat) : Bool :=
  let (lo, hi) := bounds e l
  lo ≥ 0 && hi ≤ maxOf w

/-- `d := op(args)` as a term atom with definition axioms `ax`. They are the atom's own
(added to every query that meets it) only when every operand form is in range on every
path; otherwise only the current paths get them, since a form like `7 - p` is exact here
but may be negative on another path, and the axioms would then prove `p <= 7` there. A
hash-consed atom met again gets path axioms again on its new paths. -/
def setTerm (s : S) (d : LocalId) (op : String) (w : Nat) (args : List Lin) (k : AKind)
    (ax : Nat → List LFact := fun _ => []) : WM S := do
  let e ← get
  if args.all (inRange e · w) then
    let x ← termAtom op w args k ax
    pure { s with cur := s.cur.insert d (Lin.atom x) }
  else
    let x ← termAtom op w args k
    addAxioms { s with cur := s.cur.insert d (Lin.atom x) } (ax x)

/-- `sd, cd := addCarry/subBorrow(..)` with carry atom `co` and sum axioms `ax`: the sum
atom's own when every operand is in range on every path, else facts of the current paths
(as in `setTerm`). -/
def carryDef (s : S) (sd cd : LocalId) (co w : Nat) (ops : List (Lin × Nat))
    (ax : Nat → List LFact) : WM S := do
  let e ← get
  if ops.all fun (l, v) => inRange e l v then
    let sx ← newAtom w .derived ax
    pure { s with cur := (s.cur.insert sd (Lin.atom sx)).insert cd (Lin.atom co) }
  else
    let sx ← newAtom w .derived
    addAxioms { s with cur := (s.cur.insert sd (Lin.atom sx)).insert cd (Lin.atom co) } (ax sx)

/-- Bounds of a form on one path: atom ranges, tightened by the path's single-atom facts
(`c·x + k ≤ 0`) among its nearest `scanFacts`. -/
def pathBounds (e : Env) (p : List LFact) (l : Lin) : Int × Int := Id.run do
  let mut b : Std.HashMap Nat (Int × Int) := {}
  for x in l.atoms do b := b.insert x (0, maxOf (e.widths[x]?.getD 64))
  for f in p.take 1024 do
    match f.lin.terms with
    | [(x, c)] =>
      if let some (lo, hi) := b.get? x then
        let k := f.lin.const
        -- c·x ≤ -k
        if c > 0 then b := b.insert x (lo, min hi ((-k) / c))
        -- c < 0: (-c)·x ≥ k, so x ≥ ⌈k / -c⌉
        else if c < 0 then b := b.insert x (max lo (-((-k) / (-c))), hi)
    | _ => pure ()
  return l.terms.foldl (fun (lo, hi) (x, c) =>
    let (xl, xh) := b.getD x (0, 0)
    if c > 0 then (lo + c * xl, hi + c * xh) else (lo + c * xh, hi + c * xl)) (l.const, l.const)

/-- `d := op_w a b` for a non-comparison. -/
def binDef (s : S) (d : LocalId) (op : BinOp) (w : W) (a b : Operand) : WM S := do
  let wb := w.bits
  let la ← opLinOr s a wb
  let lb ← opLinOr s b wb
  let m := maxOf wb
  let pow (k : Nat) : Int := (2 ^ k : Nat)
  let wrapTerm (name : String) (args : List Lin) : WM S := setTerm s d name wb args .wrap
  match op with
  | .add =>
    let sum := la + lb
    if ← provedLe s sum m then define s d sum wb
    else
      let x ← termAtom "add" wb [la, lb] .wrap
      modify fun e => { e with pendAdd := e.pendAdd.insert x (la, lb) }
      pure { s with cur := s.cur.insert d (Lin.atom x) }
  | .sub =>
    let diff := la - lb
    if ← provedNonneg s diff then define s d diff wb else wrapTerm "sub" [la, lb]
  | .mul =>
    match la.isConst?, lb.isConst? with
    | some k, _ | _, some k =>
      let other := if la.isConst?.isSome then lb else la
      let prod := other.scale k
      if ← provedLe s prod m then define s d prod wb else wrapTerm "mul" [la, lb]
    | none, none => setTerm s d "mul" wb [la, lb] .nonlinear
  | .shl =>
    match lb.isConst? with
    | some k =>
      if k < wb then
        let prod := la.scale (pow k.toNat)
        if ← provedLe s prod m then define s d prod wb else wrapTerm "shl" [la, lb]
      else define s d (Lin.ofInt 0) wb
    | none =>
      let s ← setTerm s d "shl" wb [la, lb] .opaque
      -- a constant shifted by a bounded amount: on each path where the amount lies in
      -- [lo, hi] with hi < w and k·2^hi < 2^w, `k·2^lo ≤ d ≤ k·2^hi` (Lemmas.shl_bounds)
      match la.isConst?, (s.cur.get? d) with
      | some k, some ld =>
        if k ≤ 0 then return s
        let e ← get
        let paths := s.paths.map fun p =>
          let (lo, hi) := pathBounds e p lb
          if lo ≥ 0 && hi < wb && k * pow hi.toNat ≤ m then
            LFact.le ld (Lin.ofInt (k * pow hi.toNat)) ::
              LFact.le (Lin.ofInt (k * pow lo.toNat)) ld :: p
          else p
        pure { s with paths }
      | _, _ => pure s
  | .lshr =>
    match lb.isConst? with
    | some k =>
      if k < wb then
        let p := pow k.toNat
        -- 2^k d ≤ a ≤ 2^k d + 2^k - 1
        setTerm s d "lshr" wb [la, lb] .derived fun x =>
          [LFact.le ((Lin.atom x).scale p) la, LFact.le la (((Lin.atom x).scale p).addConst (p - 1))]
      else define s d (Lin.ofInt 0) wb
    | none => setTerm s d "lshr" wb [la, lb] .opaque
  | .udiv =>
    match lb.isConst? with
    | some k =>
      if k > 0 then
        setTerm s d "udiv" wb [la, lb] .derived fun x =>
          [LFact.le ((Lin.atom x).scale k) la, LFact.le la (((Lin.atom x).scale k).addConst (k - 1))]
      else setTerm s d "udiv" wb [la, lb] .opaque
    | none => setTerm s d "udiv" wb [la, lb] .opaque
  | .urem =>
    match lb.isConst? with
    | some k =>
      if k > 0 then
        setTerm s d "urem" wb [la, lb] .derived fun x =>
          [LFact.le (Lin.atom x) (Lin.ofInt (k - 1)), LFact.le (Lin.atom x) la]
      else setTerm s d "urem" wb [la, lb] .opaque
    | none => setTerm s d "urem" wb [la, lb] .opaque
  | .and => setTerm s d "and" wb [la, lb] .derived fun x =>
      [LFact.le (Lin.atom x) la, LFact.le (Lin.atom x) lb]
  | .or => setTerm s d "or" wb [la, lb] .derived fun x =>
      [LFact.le la (Lin.atom x), LFact.le lb (Lin.atom x)]
  | .mulhiU =>
    match la.isConst?, lb.isConst? with
    | some k, _ | _, some k =>
      let other := if la.isConst?.isSome then lb else la
      let p := pow wb
      -- 2^w h ≤ k a ≤ 2^w h + 2^w - 1
      setTerm s d "mulhi" wb [la, lb] .derived fun x =>
        [LFact.le ((Lin.atom x).scale p) (other.scale k),
         LFact.le (other.scale k) (((Lin.atom x).scale p).addConst (p - 1))]
    | none, none => setTerm s d "mulhi" wb [la, lb] .nonlinear
  | _ => setTerm s d (op.mnemonic) wb [la, lb] .opaque

/-- Condition `c` is known to be `truth`: its facts, and the exactness of a checked `add`
(`d := a + b` wrapping and `d ≥ a` known: `d = a + b`, `Lemmas.add_exact_of_ge`). -/
def knowCond (s : S) (c : Operand) (truth : Bool) : WM S := do
  let some fs ← condFacts s c truth | return s
  let mut s := addFacts s fs
  if let some l := opLin s c then
    if let some x := l.isAtom? then
      if let some (op, p, q) := (← get).cmpOf.get? x then
        let ge : Option (Lin × Lin) := match op, truth with
          | .ult, false | .uge, true => some (p, q)
          | .ugt, false | .ule, true => some (q, p)
          | _, _ => none
        if let some (big, small) := ge then
          if let some dx := big.isAtom? then
            if let some (a, b) := (← get).pendAdd.get? dx then
              if small == a || small == b then s := addFacts s (eqFacts big (a + b))
  pure s

def passGuard (s : S) (c : Operand) (trapWhen : Bool) : WM S := knowCond s c (!trapWhen)

/-- Why a guard on `c` stayed (§1.9). -/
def keptWhy (s : S) (c : Operand) (trapWhen : Bool) (budget : Bool) : WM Kept := do
  let some fs ← condFacts s c trapWhen | return { why := "nonlinear" }
  let atoms := (fs.flatMap LFact.atoms).eraseDups
  let e ← get
  let t := atoms.foldl (fun t x => t ||| (e.taints[x]?.getD 0)) 0
  if t &&& tLoad != 0 then return { why := "memory" }
  if budget then return { why := "budget" }
  if t &&& tNonlin != 0 then return { why := "nonlinear" }
  if t &&& tWrap != 0 then return { why := "wrap" }
  if t &&& (tCall ||| tOpaque) != 0 then return { why := "opaque" }
  if s.joined then return { why := "join" }
  -- over the parameters only: the negated trap condition is a precondition that suffices
  let names : List (Option String) := atoms.map fun x => match (e.kinds[x]? : Option AKind) with
    | some (.param n) => some n
    | _ => none
  if !atoms.isEmpty && names.all Option.isSome then
    let nm (x : Nat) : String := match (e.kinds[x]? : Option AKind) with
      | some (.param n) => n
      | _ => s!"a{x}"
    let conds := (fs.map LFact.neg).map fun f =>
      -- `lin ≤ 0`, printed as `positive part <= negative part`
      let pos : Lin := { terms := f.lin.terms.filter (·.2 > 0) }
      let neg : Lin := ({ terms := f.lin.terms.filter (·.2 < 0) } : Lin).scale (-1)
      let k := f.lin.const
      let lhs := if k > 0 then pos.addConst k else pos
      let rhs := if k < 0 then neg.addConst (-k) else neg
      s!"{lhs.toString nm} <= {rhs.toString nm}"
    return { why := "missing", hint := s!"requires {" || ".intercalate conds}" }
  return { why := "missing" }

mutual

partial def walk (xs : List Inst) (s : S) : WM (List Inst × S) := do
  let mut out : Array Inst := #[]
  let mut s := s
  for i in xs do
    if s.paths.isEmpty then
      out := out.push i
      continue
    let (is, s') ← step i s
    out := out ++ is.toArray
    s := s'
  pure (out.toList, s)

partial def step (i : Inst) (s : S) : WM (List Inst × S) := do
  match i with
  | .bin d op w a b =>
    if op.isComparison then
      let la ← opLinOr s a w.bits
      let lb ← opLinOr s b w.bits
      let x ← newAtom 1 .bool
      modify fun e => { e with cmpOf := e.cmpOf.insert x (op, la, lb) }
      pure ([i], { s with cur := s.cur.insert d (Lin.atom x) })
    else pure ([i], ← binDef s d op w a b)
  | .not d w a =>
    if w == .w1 then
      if let some l := opLin s a then
        if let some x := l.isAtom? then
          if let some (op, p, q) := (← get).cmpOf.get? x then
            let neg? : Option BinOp := match op with
              | .eq => some .ne | .ne => some .eq | .ult => some .uge | .uge => some .ult
              | .ule => some .ugt | .ugt => some .ule | _ => none
            if let some nop := neg? then
              let y ← newAtom 1 .bool
              modify fun e => { e with cmpOf := e.cmpOf.insert y (nop, p, q) }
              return ([i], { s with cur := s.cur.insert d (Lin.atom y) })
    let la ← opLinOr s a w.bits
    pure ([i], ← setTerm s d "not" w.bits [la] .opaque)
  | .zext d fw _ a => pure ([i], ← define s d (← opLinOr s a fw.bits) fw.bits)
  | .sext d fw tw a =>
    let la ← opLinOr s a fw.bits
    pure ([i], ← setTerm s d "sext" tw.bits [la] .opaque)
  | .trunc d fw tw a =>
    let la ← opLinOr s a fw.bits
    if ← provedLe s la (maxOf tw.bits) then pure ([i], ← define s d la tw.bits)
    else pure ([i], ← setTerm s d "trunc" tw.bits [la] .wrap)
  | .mov d a =>
    match ← widthOf d with
    | some w => pure ([i], { s with cur := s.cur.insert d (← opLinOr s a w) })
    | none => pure ([i], s)
  | .select d _ c a b =>
    match ← widthOf d with
    | some w =>
      let lc ← opLinOr s c 1
      let la ← opLinOr s a w
      let lb ← opLinOr s b w
      pure ([i], ← setTerm s d "select" w [lc, la, lb] .opaque)
    | none => pure ([i], s)
  | .load d .. | .vload d .. => pure ([i], ← fresh s d .load)
  | .alloca d .. | .dataAddr d .. | .addr d .. => pure ([i], { s with cur := s.cur.erase d })
  | .call _ ds .. =>
    let s ← ds.foldlM (fun s d => fresh s d .call) s
    pure ([i], s)
  | .prim ds p args =>
    match p, ds, args with
    | .scalar (.addCarry w), [sd, cd], [a, b, ci] =>
      let la ← opLinOr s a w.bits
      let lb ← opLinOr s b w.bits
      let lc ← opLinOr s ci 1
      let co ← newAtom 1 .derived
      -- s + 2^w co = a + b + ci
      let ax (x : Nat) :=
        eqFacts ((Lin.atom x) + (Lin.atom co).scale ((2 ^ w.bits : Nat) : Int)) (la + lb + lc)
      pure ([i], ← carryDef s sd cd co w.bits [(la, w.bits), (lb, w.bits), (lc, 1)] ax)
    | .scalar (.subBorrow w), [sd, bd], [a, b, bi] =>
      let la ← opLinOr s a w.bits
      let lb ← opLinOr s b w.bits
      let lc ← opLinOr s bi 1
      let bo ← newAtom 1 .derived
      -- s - 2^w bo = a - b - bi
      let ax (x : Nat) :=
        eqFacts ((Lin.atom x) - (Lin.atom bo).scale ((2 ^ w.bits : Nat) : Int)) (la - lb - lc)
      pure ([i], ← carryDef s sd bd bo w.bits [(la, w.bits), (lb, w.bits), (lc, 1)] ax)
    | _, _, _ =>
      -- a result with a bound from the primitive's semantics (`Prim.resultMax`) gets it as
      -- the atom's axiom
      let s ← ds.zipIdx.foldlM (fun s (d, k) => match p.resultMax k with
        | some m => fresh s d .opaque fun x => [LFact.le (Lin.atom x) (Lin.ofInt (m : Int))]
        | none => fresh s d .opaque) s
      pure ([i], s)
  | .assume c o =>
    match (← read).probe with
    | some l =>
      if o == measureProbe then
        -- SPEC-v2 §5.3: prove `c` (the measure decreased) on every path; a fact for nothing
        unless (← read).dry do
          let ok ← match ← condFacts s c false with
            | some fs => query s fs
            | none => pure none
          modify fun e =>
            let (ok0, n0) := (e.probes.get? l).getD (true, 0)
            { e with probes := e.probes.insert l (ok0 && ok.isSome, max n0 (ok.getD 0)) }
        pure ([i], s)
      else pure ([i], ← knowCond s c true)
    | none => pure ([i], ← knowCond s c true)
  | .ite c [.trap r k] [] => guard i c true r k s
  | .ite c [] [.trap r k] => guard i c false r k s
  | .ite c t e =>
    let st0 := match ← condFacts s c true with
      | some fs => addFacts s fs
      | none => s
    let se0 := match ← condFacts s c false with
      | some fs => addFacts s fs
      | none => s
    let (t', st) ← walk t st0
    let (e', se) ← walk e se0
    let ws ← (writesOf t ++ writesOf e).filterM isSlot
    let s' ← if ws.isEmpty && !st.paths.isEmpty && !se.paths.isEmpty then pure s
      else join [st, se] ws
    pure ([.ite c t' e'], s')
  | .block l b =>
    if isMeasureProbe l then
      -- SPEC-v2 §5.3: the probe's own facts (its ghost guards, its condition) are about the
      -- next iteration's head, so none of them leaves the block
      let (b', _) ← withReader (fun c => { c with ghost := true, probe := some l }) (walk b s)
      modify fun e => { e with exits := e.exits.erase l }
      return ([.block l b'], s)
    modify fun e => { e with exits := e.exits.erase l }
    let g := (l.splitOn "ghost$").length > 1
    let (b', se) ← withReader (fun c => { c with ghost := c.ghost || g }) (walk b s)
    let ex := ((← get).exits.get? l).getD []
    modify fun e => { e with exits := e.exits.erase l }
    let ws ← (writesOf b).filterM isSlot
    let s' ← if ex.isEmpty then pure se else join (se :: ex) ws
    pure ([.block l b'], s')
  | .loop l b => loopStep l b s
  | .br l =>
    modify fun e => { e with exits := e.exits.insert l (s :: (e.exits.get? l).getD []) }
    pure ([i], { s with paths := [] })
  | .brIf c l =>
    let taken := match ← condFacts s c true with
      | some fs => addFacts s fs
      | none => s
    modify fun e => { e with exits := e.exits.insert l (taken :: (e.exits.get? l).getD []) }
    let fall := match ← condFacts s c false with
      | some fs => addFacts s fs
      | none => s
    pure ([i], fall)
  | .ret _ | .trap .. => pure ([i], { s with paths := [] })
  | _ =>
    -- anything else that writes a local (a construct added later) gives it a fresh atom
    let s ← (writesOf [i]).foldlM (fun s d => fresh s d .opaque) s
    pure ([i], s)

/-- A guard: `trap r` when `c` is `trapWhen`. -/
partial def guard (i : Inst) (c : Operand) (trapWhen : Bool) (r : TrapReason) (k : Nat) (s : S) :
    WM (List Inst × S) := do
  if (← read).ghost || (← read).dry then return ([i], ← passGuard s c trapWhen)
  match ← condFacts s c trapWhen with
  | none =>
    modify fun e => { e with kept := e.kept.insert k { why := "nonlinear" } }
    pure ([i], s)
  | some fs =>
    modify fun e => { e with budgetHit := false }
    if (← read).traceSites.contains k then
      let e ← get
      let nm (x : Nat) : String := match (e.kinds[x]? : Option AKind) with
        | some (.param n) => n
        | some k => s!"{(repr k).pretty}{x}"
        | none => s!"?{x}"
      for p in s.paths do
        let (h, n) ← slice p fs (← read).sliceFacts
        let msg := s!"site {k}: path with {p.length} facts, slice {n}:\n" ++
          "\n".intercalate (h.toList.map fun f => "  " ++ f.lin.toString nm ++ " <= 0")
        modify fun e => { e with trace := e.trace.push msg }
    match ← query s fs with
    | some n =>
      modify fun e => { e with removed := e.removed.push (k, r, n), kept := e.kept.erase k }
      let out : List Inst :=
        if (← read).checkElisions then
          let a := Inst.assume (.imm .w1 0) s!"elided: site {k}"
          [if trapWhen then .ite c [a] [] else .ite c [] [a]]
        else []
      pure (out, addFacts s (((← condFacts s c (!trapWhen)).getD [])))
    | none =>
      let budget := (← get).budgetHit
      let kp ← keptWhy s c trapWhen budget
      modify fun e => { e with kept := e.kept.insert k kp }
      pure ([i], ← passGuard s c trapWhen)

/-- A loop (§1.5): head atoms, candidate invariants, Houdini. -/
partial def loopStep (l : String) (b : List Inst) (s : S) : WM (List Inst × S) := do
  let ws := ((← (writesOf b).filterM isSlot)).eraseDups
  let mut heads : List (LocalId × Nat) := []
  let mut curH := s.cur
  for x in ws do
    let some w ← widthOf x | continue
    let t ← match s.cur.get? x with
      | some v => taintOf v
      | none => pure 0
    let h ← newAtom w .head (taint := t)
    heads := heads ++ [(x, h)]
    curH := curH.insert x (Lin.atom h)
  let entryOf (x : LocalId) : Option Lin := s.cur.get? x
  let headOf (x : LocalId) : Option Nat := (heads.find? (·.1 == x)).map (·.2)
  -- T1: entry facts about the entry atom of a written slot, restated at the head
  let mut cands : List LFact := []
  let entryAtoms : List (Nat × Nat) := heads.filterMap fun (x, h) =>
    (entryOf x).bind fun e => e.isAtom?.map (·, h)
  if !entryAtoms.isEmpty then
    let com := common s.paths
    let t1 := com.filter fun f => f.atoms.any fun a => entryAtoms.any (·.1 == a)
    cands := cands ++ (t1.take 16).map fun f =>
      f.subst fun a => (entryAtoms.find? (·.1 == a)).map fun (_, h) => Lin.atom h
  -- T2: counters
  let nested := writesInLoops b
  let defs := addDefs b
  let counter := forHead? b
  for (x, h) in heads do
    if nested.contains x then continue
    let some ex := entryOf x | continue
    let some k := incrStep? defs x b | continue
    let hx := Lin.atom h
    cands := cands ++ [LFact.le ex hx]
    if let some (i, hiOp) := counter then
      if i == x then
        -- the counter does not pass its bound
        if let some hl := opLin s hiOp then
          if !(hl.atoms.any fun a => heads.any (·.2 == a)) then cands := cands ++ [LFact.le hx hl]
      else if let (some hi, some ei) := (headOf i, entryOf i) then
        let some (lo, hiN) := incrCount defs x k b | continue
        let steps := (Lin.atom hi - ei).scale k
        if hiN ≤ 1 then cands := cands ++ [LFact.le hx (ex + steps)]
        -- at most `hiN` increments a pass (a body that handles several elements a pass, each
        -- bumping the counter at most once): `x ≤ entry + hiN k (i - entry_i)`
        else if hiN ≤ 8 then cands := cands ++ [LFact.le hx (ex + steps.scale hiN)]
        if lo ≥ 1 then cands := cands ++ [LFact.le (ex + steps) hx]
  -- initiation
  let σe : Nat → Option Lin := fun a => (heads.find? (·.2 == a)).bind fun (x, _) => entryOf x
  cands ← cands.eraseDups.filterM fun f => implies s (f.subst σe)
  -- Houdini. The first round is a real walk; if a candidate fails, later rounds are dry
  -- (guards passed without queries) and the stable set gets one more, real, walk.
  let mut round := 0
  let snapshot ← get
  let outerDry := (← read).dry
  repeat
    let sH : S := { s with cur := curH, paths := s.paths.map (cands ++ ·) }
    modify fun e => { e with exits := e.exits.erase l }
    let dry := outerDry || round > 0
    let (b', sEnd) ← withReader (fun c => { c with dry }) (walk b sH)
    let backs := ((← get).exits.get? l).getD []
    modify fun e => { e with exits := e.exits.erase l }
    let mut failed : List LFact := []
    for f in cands do
      for be in backs do
        let σ : Nat → Option Lin := fun a =>
          (heads.find? (·.2 == a)).bind fun (x, _) => be.cur.get? x
        unless ← implies be (f.subst σ) do
          failed := f :: failed
          break
    if failed.isEmpty then
      if dry == outerDry then
        return ([.loop l b'], sEnd)
      -- the candidates are stable: the real walk, from the state before the loop
      let q := (← get).queries
      set { snapshot with queries := q }
      modify fun e => { e with exits := e.exits.erase l }
      let (b', sEnd) ← walk b { s with cur := curH, paths := s.paths.map (cands ++ ·) }
      modify fun e => { e with exits := e.exits.erase l }
      return ([.loop l b'], sEnd)
    round := round + 1
    -- start over from the state before the loop (log, exits, kept reasons)
    let q := (← get).queries
    set { snapshot with queries := q }
    cands := if round ≥ 4 then [] else cands.filter (!failed.contains ·)
  return ([.loop l b], s)

end

/-! ## Measure checks (SPEC-v2 §5.3)

Lower gives a `while` whose condition and measure are pure a *probe* before its back edge:
a ghost block that evaluates the condition and the measure again on the state at the back
edge (their guards as assumptions: a guard that would fail traps at the next head, before
the measure check) and ends in `assume (m' < cur)` with origin `measureProbe`. The walk
queries that comparison instead of assuming it. When it holds on every path of every walk
of the probe, the next iteration's measure check cannot fire: nothing runs between the
probe and the head but `br`, the condition and the measure are pure, so `m` at the head is
`m'`, and the check compares it with `prev = cur`. The check is then removed here. -/

/-- The trap guards of reason `measure` in `xs`, outside nested loops, removed (or, with
`checkElisions`, turned into `assume false`). Returns their sites. -/
partial def dropMeasure (ce : Bool) (xs : List Inst) : List Inst × List Nat := Id.run do
  let mut out : Array Inst := #[]
  let mut ks : List Nat := []
  for i in xs do
    match i with
    | .ite c [.trap .measure k] [] =>
      ks := ks ++ [k]
      if ce then out := out.push (.ite c [.assume (.imm .w1 0) s!"elided: site {k}"] [])
    | .ite c t e =>
      let (t', kt) := dropMeasure ce t
      let (e', ke) := dropMeasure ce e
      ks := ks ++ kt ++ ke
      out := out.push (.ite c t' e')
    | .block l b =>
      let (b', kb) := dropMeasure ce b
      ks := ks ++ kb
      out := out.push (.block l b')
    | i => out := out.push i
  return (out.toList, ks)

/-- Branches to `l` anywhere in `xs`. -/
partial def branchesTo (l : String) (xs : List Inst) : Nat := xs.foldl (fun n i => n + match i with
  | .br l' | .brIf _ l' => if l' == l then 1 else 0
  | .block _ b | .loop _ b => branchesTo l b
  | .ite _ t e => branchesTo l t + branchesTo l e
  | _ => 0) 0

/-- Remove the measure check of every loop whose probe was proven. The probe must be the
last instruction before the loop's only back edge. Returns `(site, certificate size)`. -/
partial def measurePass (probes : Std.HashMap String (Bool × Nat)) (ce : Bool)
    (xs : List Inst) : List Inst × List (Nat × Nat) := Id.run do
  let mut out : Array Inst := #[]
  let mut done : List (Nat × Nat) := []
  for i in xs do
    match i with
    | .loop l b =>
      let (b, d) := measurePass probes ce b
      done := done ++ d
      let proven : Option Nat := match b.reverse with
        | .br l' :: .block pl _ :: _ =>
          if l' == l && isMeasureProbe pl && branchesTo l b == 1 then
            match probes.get? pl with
            | some (true, n) => some n
            | _ => none
          else none
        | _ => none
      match proven with
      | some n =>
        let (b', ks) := dropMeasure ce b
        done := done ++ ks.map (·, n)
        out := out.push (.loop l b')
      | none => out := out.push (.loop l b)
    | .block l b =>
      let (b, d) := measurePass probes ce b
      done := done ++ d
      out := out.push (.block l b)
    | .ite c t e =>
      let (t, dt) := measurePass probes ce t
      let (e, de) := measurePass probes ce e
      done := done ++ dt ++ de
      out := out.push (.ite c t e)
    | i => out := out.push i
  return (out.toList, done)

/-- Result of the engine on one function. -/
structure Result where
  func    : Func
  queries : Nat := 0
  removed : List (Nat × TrapReason × Nat)
  kept    : List (Nat × Kept)
  errors  : List String
  trace   : List String := []

/-- Run the engine over `f`. -/
def runFunc (f : Func) (checkElisions : Bool := false) (traceSites : List Nat := []) :
    Result := Id.run do
  let locals : Std.HashMap LocalId Local := f.locals.foldl (fun m l => m.insert l.id l) {}
  let ctx : Ctx := { locals, checkElisions, traceSites }
  let act : WM (List Inst) := do
    let mut s : S := {}
    for p in f.params do
      match ((locals.get? p).map (·.ty) : Option VTy) with
      | some (.bv w) =>
        let name := ((locals.get? p).map (·.name)).getD s!"p{p}"
        let x ← newAtom w.bits (.param name)
        s := { s with cur := s.cur.insert p (Lin.atom x) }
      | _ => pure ()
    pure (← walk f.body s).1
  let (body, e) := (act.run ctx).run {}
  let (body, measured) := measurePass e.probes checkElisions body
  let removed := e.removed.toList ++ measured.map fun (k, n) => (k, TrapReason.measure, n)
  let kept := measured.foldl (fun m (k, _) => m.erase k) e.kept
  return { func := { f with body }, queries := e.queries, removed
           kept := kept.toList, errors := e.errors.toList, trace := e.trace.toList }

end Clever.Flow.Linear
