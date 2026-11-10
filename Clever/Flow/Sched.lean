import Clever.Flow.SchedCheck

/-!
# Clever.Flow.Sched — list scheduling of straight-line regions (SPEC-v2 §6.1)

Runs on the C path after `Optimize` and before `Legalize`. Inside every region (a maximal
run of items: straight-line instructions, guards and units, see `SchedCheck`) it reorders
the items, top down, highest first, where an item's priority is its height: the longest
latency path from it to the end of the region (`mul`/`mulhiU`/`mulhiS` 3, `load`/`vload` 4,
a unit its internal critical path, everything else 1). Ties go to the item whose data
component was scheduled least recently, then to input order; that interleaves independent
chains of equal height. Nothing else changes, and every scheduled function is checked by
the independent validator `SchedCheck.checkFunc` before it is used.

Dependencies are built from the table of `SchedCheck.depends` with the usual reductions
(last writer, reads since the last write, the chain of guards and calls, barriers, calls
against memory accesses since the last call); every pair the table orders is ordered by the
transitive closure of these edges, and the validator re-checks the pairs themselves.
-/

namespace Clever.Flow.Sched

/-- Regions larger than this are left as they are (SPEC-v2 §6.1). -/
def maxRegion : Nat := 20000

/-- What the pass did to one function. -/
structure FuncLog where
  func     : String
  /-- Regions whose order changed, and the items in them. -/
  regions  : Nat := 0
  items    : Nat := 0
  /-- Regions over `maxRegion` items, left unchanged. -/
  skipped  : Nat := 0
  deriving Repr, Inhabited

def latencyOf (i : Inst) (unitLat : Nat) : Nat :=
  match i with
  | .bin _ .mul .. | .bin _ .mulhiU .. | .bin _ .mulhiS .. => 3
  | .load .. | .vload .. => 4
  | .block .. => max 1 unitLat
  | _ => 1

private def rootKey : Root → Option String
  | .alloca id => some s!"a{id}"
  | .param id => some s!"p{id}"
  | .data s => some s!"d{s}"
  | .unknown => none

private partial def find (parent : Array Nat) (x : Nat) : Nat :=
  let p := parent[x]!
  if p == x then x else find parent p

/-- The scheduled order of one region (a permutation of `0..n`) and its critical path. -/
def scheduleRegion (env : Env) (items : Array Inst) (lats : Array Nat) : Array Nat × Nat :=
  Id.run do
  let n := items.size
  let infos := items.map (info env)
  let mut succs : Array (Array Nat) := Array.replicate n #[]
  let mut npreds : Array Nat := Array.replicate n 0
  let mut parent : Array Nat := Array.range n
  -- state for the reduced dependency edges
  let mut lastWrite : Std.HashMap LocalId Nat := {}
  let mut readsSince : Std.HashMap LocalId (Array Nat) := {}
  let mut lastTrapper : Option Nat := none
  let mut lastBarrier : Option Nat := none
  let mut sinceBarrier : Array Nat := #[]
  let mut lastCall : Option Nat := none
  let mut memSinceCall : Array Nat := #[]
  let mut memByRoot : Std.HashMap String (Array (Nat × Access)) := {}
  let mut memUnknown : Array (Nat × Access) := #[]
  let mut memAll : Array (Nat × Access) := #[]
  for b in [0:n] do
    let ib := infos[b]!
    let mut preds : Array Nat := #[]
    let mut dataPreds : Array Nat := #[]
    -- data
    for r in ib.reads do
      if let some a := lastWrite.get? r then dataPreds := dataPreds.push a
    for w in ib.writes do
      if let some a := lastWrite.get? w then dataPreds := dataPreds.push a
      dataPreds := dataPreds ++ readsSince.getD w #[]
    -- trap order
    if ib.ordered then if let some a := lastTrapper then preds := preds.push a
    -- barriers
    if ib.barrier then
      preds := preds ++ sinceBarrier
      if let some a := lastBarrier then preds := preds.push a
    else if let some a := lastBarrier then preds := preds.push a
    -- calls against memory
    if ib.call then
      preds := preds ++ memSinceCall
      if let some a := lastCall then preds := preds.push a
    if !ib.mem.isEmpty then if let some a := lastCall then preds := preds.push a
    -- memory
    for x in ib.mem do
      let cands := match rootKey x.root with
        | none => memAll
        | some k => memByRoot.getD k #[] ++ memUnknown
      for (a, y) in cands do
        if a != b && (x.write || y.write) && env.mayOverlap x y then preds := preds.push a
    -- record the edges
    for a in dataPreds do
      if a != b then
        let ra := find parent a
        let rb := find parent b
        if ra != rb then parent := parent.set! ra rb
    for a in preds ++ dataPreds do
      if a != b then
        succs := succs.modify a (·.push b)
        npreds := npreds.modify b (· + 1)
    -- update the state
    for w in ib.writes do
      lastWrite := lastWrite.insert w b
      readsSince := readsSince.insert w #[]
    for r in ib.reads do
      readsSince := readsSince.insert r ((readsSince.getD r #[]).push b)
    if ib.trapper then lastTrapper := some b
    if ib.barrier then
      lastBarrier := some b
      sinceBarrier := #[]
    else sinceBarrier := sinceBarrier.push b
    if ib.call then
      lastCall := some b
      memSinceCall := #[]
    if !ib.mem.isEmpty then
      memSinceCall := memSinceCall.push b
      for x in ib.mem do
        memAll := memAll.push (b, x)
        match rootKey x.root with
        | none => memUnknown := memUnknown.push (b, x)
        | some k => memByRoot := memByRoot.insert k ((memByRoot.getD k #[]).push (b, x))
  -- heights, bottom up
  let mut height : Array Nat := Array.replicate n 0
  for k in [0:n] do
    let i := n - 1 - k
    let below := succs[i]!.foldl (fun m s => max m height[s]!) 0
    height := height.set! i (lats[i]! + below)
  let crit := height.foldl max 0
  let comp := (Array.range n).map (find parent)
  -- list scheduling, top down
  let mut lastTime : Array Int := Array.replicate n (-1)
  let mut ready : Array Nat := (Array.range n).filter (npreds[·]! == 0)
  let mut order : Array Nat := Array.mkEmpty n
  let mut time : Int := 0
  while !ready.isEmpty do
    let mut best := 0
    for k in [1:ready.size] do
      let x := ready[k]!
      let y := ready[best]!
      let hx := height[x]!
      let hy := height[y]!
      let tx := lastTime[comp[x]!]!
      let ty := lastTime[comp[y]!]!
      if hx > hy || (hx == hy && (tx < ty || (tx == ty && x < y))) then best := k
    let x := ready[best]!
    ready := ready.swapAt! best ready.back! |>.2 |>.pop
    order := order.push x
    lastTime := lastTime.set! comp[x]! time
    time := time + 1
    for s in succs[x]! do
      npreds := npreds.modify s (· - 1)
      if npreds[s]! == 0 then ready := ready.push s
  -- a dependency cycle cannot happen (edges go forward); keep the input order if it did
  if order.size != n then return (Array.range n, crit)
  return (order, crit)

mutual
/-- Schedule every region of `xs`; returns the new list and its critical path. -/
partial def schedList (env : Env) (xs : List Inst) : StateM FuncLog (List Inst × Nat) := do
  let mut out : Array Inst := #[]
  let mut crit := 0
  for s in segments xs do
    match s with
    | .other i =>
      let (i, c) ← schedOther env i
      out := out.push i
      crit := crit + c
    | .region items =>
      -- units first: their bodies are regions of their own
      let mut items' : Array Inst := #[]
      let mut lats : Array Nat := #[]
      for i in items do
        match i with
        | .block l b =>
          let (b, c) ← schedList env b
          items' := items'.push (.block l b)
          lats := lats.push (latencyOf i c)
        | _ =>
          items' := items'.push i
          lats := lats.push (latencyOf i 0)
      if items'.size > maxRegion then
        modify fun g => { g with skipped := g.skipped + 1 }
        out := out ++ items'
        crit := crit + items'.size
      else
        let (order, c) := scheduleRegion env items' lats
        if order != Array.range items'.size then
          modify fun g => { g with regions := g.regions + 1, items := g.items + items'.size }
        out := out ++ order.map (items'[·]!)
        crit := crit + c
  return (out.toList, crit)

partial def schedOther (env : Env) (i : Inst) : StateM FuncLog (Inst × Nat) := do
  match i with
  | .block l b => let (b, c) ← schedList env b; return (.block l b, c)
  | .loop l b => let (b, c) ← schedList env b; return (.loop l b, c)
  | .ite c t e =>
    let (t, ct) ← schedList env t
    let (e, ce) ← schedList env e
    return (.ite c t e, 1 + max ct ce)
  | _ => return (i, 1)
end

/-- Schedule one function. -/
def schedFunc (m : Module) (f : Func) : Func × FuncLog :=
  let ((body, _), log) := (schedList (envOf m f) f.body).run { func := f.name }
  ({ f with body }, log)

/-- Schedule every function of `m` and validate each against its input (§6.2); a rejection
is an internal compiler error. -/
def run (m : Module) : Except String (Module × List FuncLog) := do
  let mut fs : Array Func := #[]
  let mut logs : Array FuncLog := #[]
  for f in m.funcs do
    let (g, log) := schedFunc m f
    if log.regions > 0 then checkFunc m f g
    fs := fs.push g
    logs := logs.push log
  return ({ m with funcs := fs.toList }, logs.toList)

end Clever.Flow.Sched
