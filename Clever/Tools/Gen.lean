import Clever.Core.Walk

/-!
# Clever.Tools.Gen — inputs for the law tools (SPEC-v1 §11.1)

`clever test`, `clever spec-mutate` and `clever equiv` all run code on the same kind of
inputs:

1. **Edge values.** For an integer of width `w`: `0, 1, 2, 2^w-1, 2^w-2, 2^(w-1),
   2^(w-1) ± 1`, plus `c-1, c, c+1` for every integer literal and scalar constant `c` of the
   file that fits. First every combination of edge values across the parameters, capped at
   256 (sampled beyond that).
2. **Random values** from a seeded xorshift generator: each integer is an edge value with
   probability 1/4, a value below 16 with probability 1/8, and uniform otherwise. Arrays and
   records are filled per element; a slice gets a length in 0..64.

Everything is a pure function of the seed, so a reported seed reproduces a run exactly.
Counterexamples are shrunk per scalar: 0 first, then halving; slices are also shortened.

Owner: tooling.
-/

namespace Clever.Tools

open Clever.Core (Ty Value Width RecordEnv)

/-- xorshift64* (Vigna). The state is never zero. -/
structure Rng where
  s : UInt64
  deriving Inhabited

namespace Rng

/-- A generator for `seed` (one splitmix64 step, so that small seeds differ in every bit). -/
def ofSeed (seed : Nat) : Rng :=
  let z : UInt64 := seed.toUInt64 + 0x9E3779B97F4A7C15
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  let z := z ^^^ (z >>> 31)
  ⟨if z == 0 then 0x9E3779B97F4A7C15 else z⟩

def next (r : Rng) : UInt64 × Rng :=
  let x := r.s
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  let x := x ^^^ (x <<< 17)
  (x * 0x2545F4914F6CDD1D, ⟨x⟩)

end Rng

abbrev GenM := StateM Rng

def rand64 : GenM Nat := do
  let (x, r) := (← get).next
  set r
  pure x.toNat

/-- A value below `n` (`n > 0`); the modulo bias is irrelevant here. -/
def randBelow (n : Nat) : GenM Nat := do
  pure ((← rand64) % (if n == 0 then 1 else n))

/-- A uniform value of `bits` bits. -/
def randBits (bits : Nat) : GenM Nat := do
  let mut acc := 0
  for _ in [0:(bits + 63) / 64] do
    acc := (acc <<< 64) + (← rand64)
  pure (acc % (1 <<< bits))

/-- What the generator knows about a program: its record layouts and its edge values. -/
structure GenEnv where
  env  : RecordEnv
  /-- Interesting numbers of the file (`Program.interestingNats`), capped. -/
  nats : List Nat

def GenEnv.ofProgram (p : Core.Program) : GenEnv :=
  { env := p.recordEnv, nats := p.interestingNats.take 96 }

/-- Edge values of width `w`, the most telling first. -/
def GenEnv.edges (g : GenEnv) (w : Width) : Array Nat :=
  let m := w.modulus
  let base := [0, 1, m - 1, 2, m - 2, m / 2, m / 2 - 1, m / 2 + 1]
  let lits := g.nats.flatMap fun c => (if c > 0 then [c - 1] else []) ++ [c, c + 1]
  ((base ++ lits).filter (· < m)).eraseDups.toArray

/-- Float edge values (SPEC-v3 §5.7): ±0, ±1, ±∞, a NaN, the extreme normals and subnormals. -/
def floatEdges (w : Width) : Array Nat :=
  if w == .w32 then
    #[0, 0x80000000, 0x3f800000, 0xbf800000, 0x7f800000, 0xff800000, 0x7fc00000, 0x7f7fffff,
      0x00800000, 0x007fffff, 1, 0x80000001]
  else
    #[0, 0x8000000000000000, 0x3ff0000000000000, 0xbff0000000000000, 0x7ff0000000000000,
      0xfff0000000000000, 0x7ff8000000000000, 0x7fefffffffffffff, 0x0010000000000000,
      0x000fffffffffffff, 1, 0x8000000000000001]

/-- Can the tools make a value of this type? (`Vec` and tuples never are parameters.) A sum
type (SPEC-v3 §1: an enum, `Option`, `Result`) can when every variant's fields can; a
recursive one (`seen`) is not generated. -/
partial def GenEnv.canGenIn (g : GenEnv) (seen : List String) : Ty → Bool
  | .bool | .uint _ | .sint _ | .float _ _ | .unit => true
  | .array e _ | .slice e => g.canGenIn seen e
  | .record r => match g.env.find? r with
    | some d => !seen.contains r && d.fields.all (g.canGenIn (r :: seen) ·.ty)
    | none => false
  | t@(.adt n _) => match g.env.enumDef? t with
    | some d => !seen.contains n &&
        d.variants.all fun v => v.fields.all (g.canGenIn (n :: seen) ·.ty)
    | none => false
  | .vec .. | .tuple _ | .tvar _ => false
  -- heap values are not generated (laws over them are not implemented yet, SPEC-v3 §2)
  | .buf _ | .str | .rawPtr => false

def GenEnv.canGen (g : GenEnv) (t : Ty) : Bool := g.canGenIn [] t

/-- A random value of type `t`. -/
partial def GenEnv.random (g : GenEnv) : Ty → GenM Value
  | .bool => do pure (.bool ((← randBelow 2) == 1))
  | .uint w => do
    let k ← randBelow 8
    if k < 2 then
      let es := g.edges w
      pure (.uint w es[(← randBelow es.size)]!)
    else if k == 2 then pure (.uint w ((← randBelow 16) % w.modulus))
    else pure (.uint w (← randBits w.bits))
  | .sint w => do
    -- the same bit patterns: the edges include MIN, MIN+1, -2, -1, 0, 1, 2, MAX
    match ← g.random (.uint w) with
    | .uint _ n => pure (.sint w n)
    | v => pure v
  | .float w _ => do
    -- the special values half of the time, else any bit pattern
    let es := floatEdges w
    if (← randBelow 2) == 0 then pure (.float w es[(← randBelow es.size)]!)
    else pure (.float w (← randBits w.bits))
  | .unit => pure .unit
  | .array e n => do
    let mut xs := #[]
    for _ in [0:n] do xs := xs.push (← g.random e)
    pure (.array e xs.toList)
  | .slice e => do
    let n ← randBelow 65
    let mut xs := #[]
    for _ in [0:n] do xs := xs.push (← g.random e)
    pure (.slice e xs.toList)
  | .record r => do
    let fs := ((g.env.find? r).map (·.fields)).getD []
    let mut xs := #[]
    for f in fs do xs := xs.push (← g.random f.ty)
    pure (.record r xs.toList)
  | t@(.adt ..) => do
    match g.env.enumDef? t with
    | some d =>
      if d.variants.isEmpty then return .unit
      let v := d.variants[(← randBelow d.variants.length)]!
      let mut xs := #[]
      for f in v.fields do xs := xs.push (← g.random f.ty)
      pure (.variant t v.name xs.toList)
    | none => pure .unit
  | .vec .. | .tuple _ | .tvar _ => pure .unit
  | .buf e => pure (.buf e [])
  | .str => pure (.str [])
  | .rawPtr => pure (.uint .w64 0)

/-- Edge candidates of type `t`: every edge value of a scalar; for an aggregate the three
uniform fills `0`, `1`, `max`; for a slice also the empty one. -/
partial def GenEnv.edgeCands (g : GenEnv) : Ty → Array Value
  | .bool => #[.bool false, .bool true]
  | .uint w => (g.edges w).map (.uint w ·)
  | .sint w => (g.edges w).map (.sint w ·)
  | .float w _ => (floatEdges w).map (.float w ·)
  | .unit => #[.unit]
  | .array e n => ((g.edgeCands e).extract 0 3).map fun v => .array e (List.replicate n v)
  | .slice e =>
    let cs := (g.edgeCands e).extract 0 3
    #[.slice e []] ++ cs.map (fun v => .slice e [v]) ++ cs.map (fun v => .slice e (List.replicate 64 v))
  | .record r =>
    let fs := ((g.env.find? r).map (·.fields)).getD []
    let cs := fs.map fun f => g.edgeCands f.ty
    (Array.range 3).map fun i => .record r (cs.map fun c => c[i % (max c.size 1)]!)
  -- a sum type: each variant once, its fields at their first edge candidate
  | t@(.adt ..) => match g.env.enumDef? t with
    | some d => d.variants.toArray.filterMap fun v =>
        let cs := v.fields.map fun f => (g.edgeCands f.ty)[0]?
        if cs.all (·.isSome) then some (.variant t v.name (cs.filterMap id)) else none
    | none => #[]
  | .vec .. | .tuple _ | .buf _ | .tvar _ | .str | .rawPtr => #[]

/-- The edge phase: every combination of candidates when there are at most `cap`, else `cap`
sampled combinations. -/
def GenEnv.edgeInputs (g : GenEnv) (tys : List Ty) (cap : Nat := 256) : GenM (List (List Value)) := do
  let cands := tys.map g.edgeCands
  if cands.any (·.isEmpty) then return []
  let total := cands.foldl (fun n c => n * c.size) 1
  if total ≤ cap then
    -- mixed-radix enumeration, the first parameter varying slowest
    pure <| (List.range total).map fun k =>
      (cands.foldr (fun c (acc : List Value × Nat) =>
        (c[acc.2 % c.size]! :: acc.1, acc.2 / c.size)) ([], k)).1
  else
    let mut out := #[]
    for _ in [0:cap] do
      let mut row := #[]
      for c in cands do row := row.push c[(← randBelow c.size)]!
      out := out.push row.toList
    pure out.toList

/-- All inputs of a run: the edge phase, then `n` random inputs. -/
def GenEnv.inputs (g : GenEnv) (tys : List Ty) (n : Nat) (seed : Nat) : List (List Value) :=
  (do
    let edge ← g.edgeInputs tys
    let mut out := edge.toArray
    for _ in [0:n] do
      let mut row := #[]
      for t in tys do row := row.push (← g.random t)
      out := out.push row.toList
    pure out.toList : GenM _).run' (Rng.ofSeed seed)

/-! ## Shrinking -/

/-- The scalars of a value, in order. -/
partial def leaves : Value → List Nat
  | .bool b => [if b then 1 else 0]
  | .uint _ n | .sint _ n | .float _ n => [n]
  | .unit => []
  | .array _ xs | .slice _ xs | .tuple xs | .record _ xs | .variant _ _ xs | .buf _ xs => xs.flatMap leaves
  | .str _ => []

/-- Replace the scalars of a value, in order; returns the unused rest. -/
partial def rebuild : Value → List Nat → Value × List Nat
  | .bool b, ns => (.bool (ns.headD (if b then 1 else 0) != 0), ns.drop 1)
  | .uint w n, ns => (.uint w (ns.headD n), ns.drop 1)
  | .sint w n, ns => (.sint w (ns.headD n), ns.drop 1)
  | .float w n, ns => (.float w (ns.headD n), ns.drop 1)
  | .unit, ns => (.unit, ns)
  | .array e xs, ns => let (ys, r) := go xs ns; (.array e ys, r)
  | .slice e xs, ns => let (ys, r) := go xs ns; (.slice e ys, r)
  | .buf e xs, ns => let (ys, r) := go xs ns; (.buf e ys, r)
  | v@(.str _), ns => (v, ns)
  | .tuple xs, ns => let (ys, r) := go xs ns; (.tuple ys, r)
  | .record n xs, ns => let (ys, r) := go xs ns; (.record n ys, r)
  | .variant t v xs, ns => let (ys, r) := go xs ns; (.variant t v ys, r)
where
  go : List Value → List Nat → List Value × List Nat
    | [], ns => ([], ns)
    | x :: xs, ns =>
      let (y, r) := rebuild x ns
      let (ys, r) := go xs r
      (y :: ys, r)

private def setLeaves (args : List Value) (ns : List Nat) : List Value :=
  (args.foldl (fun (acc : List Value × List Nat) a =>
    let (v, r) := rebuild a acc.2
    (acc.1 ++ [v], r)) ([], ns)).1

/-- Shorten the slices among `args` while `bad` still holds: empty first, then halving. -/
private partial def shrinkSlices (bad : List Value → Bool) (args : List Value) : List Value :=
  (List.range args.length).foldl (fun args i =>
    match args[i]! with
    | .slice e xs =>
      let withLen (k : Nat) := args.set i (.slice e (xs.take k))
      let rec go (k : Nat) (fuel : Nat) : Nat :=
        if fuel == 0 || k == 0 then k
        else if bad (withLen (k / 2)) then go (k / 2) (fuel - 1) else k
      if xs.isEmpty then args
      else if bad (withLen 0) then withLen 0
      else withLen (go xs.length 8)
    | _ => args) args

/-- Shrink a failing input (SPEC-v1 §11.1): per scalar, 0 first, then halving, as long as
`bad` still holds. Bounded, and the result always satisfies `bad` if the input does. -/
partial def shrink (bad : List Value → Bool) (args : List Value) : List Value := Id.run do
  let mut args := shrinkSlices bad args
  for _ in [0:3] do
    let before := args
    let mut ns := (args.flatMap leaves).toArray
    -- very long inputs (big arrays) are shrunk only in their first scalars
    for i in [0:min ns.size 96] do
      if ns[i]! == 0 then continue
      let try0 := setLeaves args (ns.set! i 0).toList
      if bad try0 then
        ns := ns.set! i 0
        args := try0
      else
        let mut v := ns[i]!
        for _ in [0:130] do
          if v == 0 then break
          let cand := setLeaves args (ns.set! i (v / 2)).toList
          if bad cand then
            v := v / 2
            ns := ns.set! i v
            args := cand
          else break
    if args == before then break
  return args

end Clever.Tools
