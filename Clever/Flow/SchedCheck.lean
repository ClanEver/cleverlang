import Clever.Flow.IR
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Clever.Flow.SchedCheck — the dependency table of SPEC-v2 §6.1 and its validator (§6.2)

The scheduler (`Flow/Sched.lean`) reorders the **items** of each **region** of a function.
This file defines what an item and a region are, what each item reads, writes and may do
(`Info`), when two items depend on each other (`depends`, the table of §6.1), and the
translation validator `checkFunc`: given a function body before and after scheduling, it
accepts iff every region of the output is a permutation of the corresponding input region
(units matched by label, their bodies validated as regions of their own) in which every pair
of items that depends on each other keeps its input order.

The validator uses nothing from the scheduler. It is deliberately simple: for each pair of
input items whose order the output inverts it evaluates `depends` directly (no transitive
shortcuts), so its cost is O(n²) integer comparisons plus one `depends` per inverted pair.

What the table relies on, and why it holds for Flow out of `Optimize`:
- A temp (`mutable = false`) is written by one instruction and read only where that write
  dominates (IR invariant, `Legalize.validate` checks the single write); parameters are never
  written. So inside one region (straight-line, no loop) every read of such a local sees one
  value, and two addresses built from the same such locals are the same address.
- Every pointer parameter is `restrict` (SPEC-v1 §3.4) and an `alloca` is fresh memory, so
  accesses through different such roots never overlap. Data segments are never written.
-/

namespace Clever.Flow.Sched

/-- Where a pointer points: an `alloca` (by the local holding it), a pointer parameter, a
data segment, or anything else. -/
inductive Root where
  | alloca (id : LocalId)
  | param (id : LocalId)
  | data (seg : String)
  | unknown
  deriving BEq, Repr, Inhabited

/-- Per-function facts the dependency table needs. -/
structure Env where
  /-- The root of each pointer local whose value is fixed (written once, or a parameter). -/
  roots  : Std.HashMap LocalId Root := {}
  /-- Locals that hold one value wherever they are read: parameters and temps. -/
  stable : Std.HashSet LocalId := {}
  /-- Functions of the module marked `hw` (calls to them are barriers, §0.3 rule 6). -/
  hwFuncs : Std.HashSet String := {}

/-- One memory access of an item: `size` bytes (unknown for `copyBytes`/`fillBytes`) at
`base + index·scale + off`. -/
structure Access where
  write : Bool
  root  : Root
  base  : Operand
  index : Option (Operand × Nat)
  off   : Nat
  size  : Option Nat
  deriving Repr, Inhabited

/-- What an item does, as far as ordering is concerned. -/
structure Info where
  reads   : Array LocalId := #[]
  writes  : Array LocalId := #[]
  mem     : Array Access := #[]
  /-- A guard or a call (or a unit containing one): it may trap. -/
  trapper : Bool := false
  /-- Must stay after a `trapper` before it: a guard, a call, a store-like instruction or an
  operation with a backend precondition. -/
  ordered : Bool := false
  call    : Bool := false
  /-- A call to an `extern` or `hw` function, or an `assume`: nothing moves across it. -/
  barrier : Bool := false
  deriving Repr, Inhabited

def Info.union (a b : Info) : Info :=
  { reads := a.reads ++ b.reads, writes := a.writes ++ b.writes, mem := a.mem ++ b.mem,
    trapper := a.trapper || b.trapper, ordered := a.ordered || b.ordered,
    call := a.call || b.call, barrier := a.barrier || b.barrier }

/-! ## Items, guards and units -/

/-- A guard: `ite c [trap] []` or `ite c [] [trap]`. -/
def isGuard : Inst → Bool
  | .ite _ [.trap ..] [] => true
  | .ite _ [] [.trap ..] => true
  | _ => false

/-- Labels a list of instructions may branch to without leaving the unit: the blocks it
contains (a unit's own label is added by the caller). `none` if the list contains a `loop`,
`ret`, `par`, `alloca` or a branch to a label bound outside. -/
partial def unitOk (bound : List String) : List Inst → Bool
  | [] => true
  | i :: rest =>
    let ok := match i with
      | .loop .. | .ret _ | .par .. | .alloca .. => false
      | .br l | .brIf _ l => bound.contains l
      | .block l b => unitOk (l :: bound) b
      | .ite _ t e => unitOk bound t && unitOk bound e
      | _ => true
    ok && unitOk bound rest

/-- A unit: a `block` whose body contains no `loop`, `ret`, `par` or `alloca`, and branches
only to labels bound inside it (its own, or a nested block's): an inlined call. -/
def isUnit : Inst → Bool
  | .block l b => unitOk [l] b
  | _ => false

/-- Items are what a region holds (§6.1): straight-line instructions, guards and units. -/
def isItem (i : Inst) : Bool :=
  match i with
  | .bin .. | .not .. | .zext .. | .trunc .. | .sext .. | .select .. | .mov ..
  | .prim .. | .addr .. | .dataAddr .. | .load .. | .store .. | .vload .. | .vstore ..
  | .memcpy .. | .memset .. | .copyBytes .. | .fillBytes .. | .assume .. | .call .. => true
  | .ite .. => isGuard i
  | .block .. => isUnit i
  | _ => false

/-! ## What an item reads, writes and may do -/

def opLocals : Operand → Array LocalId
  | .local id => #[id]
  | .imm .. => #[]

def addrLocals (a : Addr) : Array LocalId :=
  opLocals a.base ++ (a.index.map opLocals).getD #[]

def Env.rootOf (env : Env) : Operand → Root
  | .local id => env.roots.getD id .unknown
  | .imm .. => .unknown

def Env.access (env : Env) (write : Bool) (a : Addr) (size : Option Nat) : Access :=
  { write, root := env.rootOf a.base, base := a.base, index := a.index.map (·, a.scale),
    off := a.offset, size }

/-- Binary operations with a backend precondition (§6.1): division and remainder, shifts by
a non-constant amount, and shifts by an out-of-range constant (`n ≥ w.bits`). -/
def precondBin : BinOp → W → Operand → Bool
  | .udiv, _, _ | .urem, _, _ | .sdiv, _, _ | .srem, _, _ => true
  | .shl, _, .local _ | .lshr, _, .local _ | .ashr, _, .local _ => true
  | .shl, w, .imm _ n | .lshr, w, .imm _ n | .ashr, w, .imm _ n => n ≥ w.bits
  | _, _, _ => false

/-- `Info` of one instruction, units and nested lists included (a container is the union of
its contents plus what its own fields read). -/
partial def info (env : Env) (i : Inst) : Info :=
  match i with
  | .bin d op w a b =>
    { reads := opLocals a ++ opLocals b, writes := #[d], ordered := precondBin op w b }
  | .not d _ a | .zext d _ _ a | .trunc d _ _ a | .sext d _ _ a | .mov d a =>
    { reads := opLocals a, writes := #[d] }
  | .select d _ c a b => { reads := opLocals c ++ opLocals a ++ opLocals b, writes := #[d] }
  | .prim ds _ args => { reads := args.toArray.flatMap opLocals, writes := ds.toArray }
  -- pointer arithmetic out of its object is undefined in C even when unused: an address
  -- stays after the guards before it (its bounds check), like a load
  | .addr d a => { reads := addrLocals a, writes := #[d], ordered := true }
  | .dataAddr d _ => { writes := #[d] }
  | .alloca d _ _ => { writes := #[d], barrier := true }
  | .load d w a =>
    { reads := addrLocals a, writes := #[d], mem := #[env.access false a (some w.bytes)],
      ordered := true }
  | .vload d lane n a =>
    { reads := addrLocals a, writes := #[d], mem := #[env.access false a (some (lane.bytes * n))],
      ordered := true }
  | .store w a v =>
    { reads := addrLocals a ++ opLocals v, mem := #[env.access true a (some w.bytes)],
      ordered := true }
  | .vstore lane n a v =>
    { reads := addrLocals a ++ opLocals v, mem := #[env.access true a (some (lane.bytes * n))],
      ordered := true }
  | .memcpy d s n =>
    { reads := addrLocals d ++ addrLocals s,
      mem := #[env.access true d (some n), env.access false s (some n)], ordered := true }
  | .memset d _ n =>
    { reads := addrLocals d, mem := #[env.access true d (some n)], ordered := true }
  | .copyBytes d s n =>
    { reads := addrLocals d ++ addrLocals s ++ opLocals n,
      mem := #[env.access true d none, env.access false s none], ordered := true }
  | .fillBytes d b n =>
    { reads := addrLocals d ++ opLocals b ++ opLocals n,
      mem := #[env.access true d none], ordered := true }
  | .assume c _ => { reads := opLocals c, barrier := true }
  | .call k ds callee args =>
    { reads := args.toArray.flatMap opLocals, writes := ds.toArray, trapper := true,
      ordered := true, call := true, barrier := k == .extern || env.hwFuncs.contains callee }
  | .par .. => { barrier := true, trapper := true, ordered := true, call := true }
  -- heap allocation and release (SPEC-v3 §2.4): the accounting is ordered state
  | .halloc d n _ => { reads := opLocals n, writes := #[d], barrier := true, trapper := true,
                       ordered := true }
  | .hfree p => { reads := opLocals p, barrier := true, ordered := true }
  | .hrealloc d p n => { reads := (p.map opLocals).getD #[] ++ opLocals n, writes := #[d], barrier := true,
                         trapper := true, ordered := true }
  | .trap .. => { trapper := true, ordered := true }
  | .ite c t e =>
    let inner := (t ++ e).foldl (fun (acc : Info) j => acc.union (info env j)) {}
    { inner with reads := opLocals c ++ inner.reads }
  | .brIf c _ => { reads := opLocals c }
  | .ret vs => { reads := vs.toArray.flatMap opLocals, barrier := true }
  | .block _ b | .loop _ b => b.foldl (fun (acc : Info) j => acc.union (info env j)) {}
  | .br _ => {}

/-! ## The dependency table -/

private def intersects (a b : Array LocalId) : Bool :=
  a.any fun x => b.contains x

def Root.distinct : Root → Root → Bool
  | .alloca a, .alloca b => a != b
  | .param a, .param b => a != b
  | .alloca _, .param _ | .param _, .alloca _ => true
  | _, _ => false

/-- An operand whose value is the same at every read inside a region. -/
def Env.stableOp (env : Env) : Operand → Bool
  | .local id => env.stable.contains id
  | .imm .. => true

/-- The address as `base + nonconst + const` when its value is fixed: `nonconst` is the
index local and its scale (absent for a constant index). -/
def Env.splitAddr (env : Env) (a : Access) : Option (Operand × Option (LocalId × Nat) × Nat) :=
  if !env.stableOp a.base then none else
  match a.index with
  | none => some (a.base, none, a.off)
  | some (.imm _ v, s) => some (a.base, none, v * s + a.off)
  | some (.local id, s) => if env.stable.contains id then some (a.base, some (id, s), a.off) else none

/-- §6.1: two accesses do not overlap when their roots are distinct `restrict` parameters or
`alloca`s, when one of them is a data segment (never written; the caller asks only when one
of the two writes), or when they are at the same base and non-constant part with disjoint
constant byte ranges. -/
def Env.mayOverlap (env : Env) (a b : Access) : Bool :=
  if a.root.distinct b.root then false
  else if a.root matches .data _ then false
  else if b.root matches .data _ then false
  else
    match env.splitAddr a, env.splitAddr b, a.size, b.size with
    | some (ba, na, ca), some (bb, nb, cb), some sa, some sb =>
      if ba == bb && na == nb && ca + sa ≤ 2 ^ 64 && cb + sb ≤ 2 ^ 64 then
        !(ca + sa ≤ cb || cb + sb ≤ ca)
      else true
    | _, _, _, _ => true

/-- `B` (later in the input) must stay after `A`: the table of SPEC-v2 §6.1. -/
def depends (env : Env) (a b : Info) : Bool :=
  -- data
  intersects b.reads a.writes || intersects b.writes a.writes || intersects b.writes a.reads ||
  -- barrier
  a.barrier || b.barrier ||
  -- trap order and guarded operations (symmetric trap-store ordering: neither hoist a store
  -- above a trap nor hoist a trap above a preceding store)
  (a.trapper && b.ordered) || (b.trapper && a.mem.any (·.write)) ||
  -- calls against memory
  (a.call && !b.mem.isEmpty) || (b.call && !a.mem.isEmpty) ||
  -- memory
  a.mem.any (fun x => b.mem.any fun y => (x.write || y.write) && env.mayOverlap x y)

/-! ## Function environment -/

private partial def countWrites (env : Env) (m : Std.HashMap LocalId Nat) :
    List Inst → Std.HashMap LocalId Nat
  | [] => m
  | i :: rest =>
    let m := match i with
      | .block _ b | .loop _ b => countWrites env m b
      | .ite _ t e => countWrites env (countWrites env m t) e
      | _ => (info env i).writes.foldl (fun m d => m.insert d (m.getD d 0 + 1)) m
    countWrites env m rest

private partial def defsOf (acc : Std.HashMap LocalId Inst) : List Inst → Std.HashMap LocalId Inst
  | [] => acc
  | i :: rest =>
    let acc := match i with
      | .alloca d .. | .dataAddr d _ | .addr d _ | .mov d _ => acc.insert d i
      | .block _ b | .loop _ b => defsOf acc b
      | .ite _ t e => defsOf (defsOf acc t) e
      | _ => acc
    defsOf acc rest

/-- The environment of `f` in module `m`. -/
def envOf (m : Module) (f : Func) : Env := Id.run do
  let hwFuncs := m.funcs.foldl (fun s g => if g.hw.isSome then s.insert g.name else s) {}
  let base : Env := { hwFuncs }
  let writes := countWrites base {} f.body
  let mut stable : Std.HashSet LocalId := {}
  for p in f.params do stable := stable.insert p
  for l in f.locals do
    if !l.mutable && writes.getD l.id 0 ≤ 1 && !f.params.contains l.id then
      stable := stable.insert l.id
  let defs := defsOf {} f.body
  let mut roots : Std.HashMap LocalId Root := {}
  for p in f.params do
    if (f.findLocal? p).any (·.ty == .ptr) then roots := roots.insert p (.param p)
  -- resolve chains `addr`/`mov` of a fixed pointer, a few levels deep
  for _ in [0:8] do
    for (d, i) in defs.toList do
      if stable.contains d && !roots.contains d then
        match i with
        | .alloca .. => roots := roots.insert d (.alloca d)
        | .dataAddr _ s => roots := roots.insert d (.data s)
        | .addr _ { base := .local s, .. } | .mov _ (.local s) =>
          if let some r := roots.get? s then roots := roots.insert d r
        | _ => pure ()
  pure { roots, stable, hwFuncs }

/-! ## The validator (§6.2) -/

/-- A list of instructions cut into regions (maximal runs of items) and the instructions
that end them. -/
inductive Seg where
  | region (items : Array Inst)
  | other (i : Inst)
  deriving Inhabited

def segments (xs : List Inst) : Array Seg := Id.run do
  let mut out : Array Seg := #[]
  let mut cur : Array Inst := #[]
  for i in xs do
    if isItem i then cur := cur.push i
    else
      unless cur.isEmpty do out := out.push (.region cur)
      cur := #[]
      out := out.push (.other i)
  unless cur.isEmpty do out := out.push (.region cur)
  return out

/-- A cheap key for matching input and output items: equal items have equal keys. -/
def itemKey : Inst → String
  | .block l _ => "U" ++ l
  | .bin d .. | .not d .. | .zext d .. | .trunc d .. | .sext d .. | .select d .. | .mov d ..
  | .addr d .. | .dataAddr d .. | .load d .. | .vload d .. => s!"d{d}"
  | .prim ds .. | .call _ ds .. => s!"p{ds}"
  | .store _ a _ | .vstore _ _ a _ | .memset a .. | .fillBytes a .. =>
    s!"s{repr a.base}/{a.offset}"
  | .memcpy a .. | .copyBytes a .. => s!"c{repr a.base}/{a.offset}"
  | .ite (.local c) .. => s!"g{c}"
  | .assume (.local c) _ => s!"a{c}"
  | _ => "?"

private def fail (fn msg : String) : Except String α :=
  throw s!"internal compiler error: the scheduler's output for `{fn}` was rejected by the validator: {msg}"

mutual
/-- Validate one function body (`inp` before scheduling, `out` after). -/
partial def checkList (env : Env) (fn : String) (inp out : List Inst) : Except String Unit := do
  let si := segments inp
  let so := segments out
  unless si.size == so.size do fail fn "the regions differ"
  for (a, b) in si.zip so do
    match a, b with
    | .region xs, .region ys => checkRegion env fn xs ys
    | .other x, .other y => checkOther env fn x y
    | _, _ => fail fn "the regions differ"

/-- Two instructions that end regions: same instruction, bodies validated. -/
partial def checkOther (env : Env) (fn : String) (x y : Inst) : Except String Unit := do
  match x, y with
  | .block l b, .block l' b' =>
    unless l == l' do fail fn s!"block {l} became {l'}"
    checkList env fn b b'
  | .loop l b, .loop l' b' =>
    unless l == l' do fail fn s!"loop {l} became {l'}"
    checkList env fn b b'
  | .ite c t e, .ite c' t' e' =>
    unless c == c' do fail fn "an `ite` condition changed"
    checkList env fn t t'
    checkList env fn e e'
  | _, _ => unless x == y do fail fn s!"an instruction that ends a region changed"

/-- One region: a permutation of the input (units matched by label and validated inside)
that keeps the input order of every dependent pair. -/
partial def checkRegion (env : Env) (fn : String) (xs ys : Array Inst) : Except String Unit := do
  unless xs.size == ys.size do fail fn s!"a region of {xs.size} items has {ys.size} after scheduling"
  if xs == ys then return
  -- match each output item with the first unused equal input item
  let mut byKey : Std.HashMap String (Array Nat) := {}
  for h : k in [0:xs.size] do
    let key := itemKey xs[k]
    byKey := byKey.insert key ((byKey.getD key #[]).push k)
  let mut used : Array Bool := Array.replicate xs.size false
  let mut pos : Array Nat := Array.replicate xs.size 0
  for h : j in [0:ys.size] do
    let y := ys[j]
    let cands := byKey.getD (itemKey y) #[]
    let mut found : Option Nat := none
    for k in cands do
      if found.isNone && !used[k]! then
        let x := xs[k]!
        let same := match x, y with
          | .block l _, .block l' _ => l == l'
          | _, _ => x == y
        if same then found := some k
    match found with
    | none => fail fn s!"item {j} of a region is not in its input (added or duplicated)"
    | some k =>
      used := used.set! k true
      pos := pos.set! k j
      if let (.block _ b, .block _ b') := (xs[k]!, y) then checkList env fn b b'
  -- every inverted pair must be independent
  let infos := xs.map (info env)
  for hb : b in [0:xs.size] do
    for a in [0:b] do
      if pos[a]! > pos[b]! && depends env infos[a]! infos[b]! then
        fail fn s!"items {a} and {b} of a region depend on each other but were swapped"
end

/-- Validate a scheduled function against the original. -/
def checkFunc (m : Module) (before after : Func) : Except String Unit :=
  checkList (envOf m before) before.name before.body after.body

end Clever.Flow.Sched
