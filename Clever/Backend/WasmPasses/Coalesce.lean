import Std.Data.TreeMap
import Clever.Backend.WasmSem

/-!
# Clever.Backend.WasmPasses.Coalesce — local coalescing of the direct emitter

Step 3 of `Clever/Backend/WasmDirect.lean`; proved in `Clever/Backend/WasmProofs/Coalesce.lean`.
-/

namespace Clever.Backend.WasmDirect

open Clever.Backend.Wasm

/-! ## Local coalescing -/

/-- How often each local is mentioned (`get`, `set`, `tee`), anywhere in the code. -/
def useCounts : List Instr → Std.TreeMap Nat Nat → Std.TreeMap Nat Nat
  | [], m => m
  | i :: is, m =>
    let m := match i with
      | .get x | .set x | .tee x => m.insert x (m.getD x 0 + 1)
      | .block b | .loop b => useCounts b m
      | .ite t e => useCounts e (useCounts t m)
      | _ => m
    useCounts is m

/-- Per local mentioned at the top level of a list: first position, last position, count,
and whether the first mention writes it. -/
structure Range where
  first : Nat
  last : Nat
  count : Nat
  writeFirst : Bool

def topRanges : Nat → List Instr → Std.TreeMap Nat Range → Std.TreeMap Nat Range
  | _, [], m => m
  | pos, i :: is, m =>
    let m := match i.local? with
      | some x =>
        match m.get? x with
        | some r => m.insert x { r with last := pos, count := r.count + 1 }
        | none => m.insert x { first := pos, last := pos, count := 1,
                               writeFirst := (i.writes?).isSome }
      | none => m
    topRanges (pos + 1) is m

/-- Greedy interval colouring: `ends` holds, per colour, the last position of its current
interval. Returns the colour of `[first, last]`. -/
def colour (ends : List Nat) (first last : Nat) : Nat × List Nat :=
  match ends.findIdx? (· < first) with
  | some c => (c, ends.set c last)
  | none => (ends.length, ends ++ [last])

/-- The coalescing assignment: local ↦ `(type, depth, colour)` for the list-local ones. -/
abbrev Assign := Std.TreeMap Nat (VT × Nat × Nat)

def colourList (ty : Nat → VT) (nParams : Nat) (counts : Std.TreeMap Nat Nat) (depth : Nat)
    (body : List Instr) (a : Assign) : Assign :=
  let rs := topRanges 0 body {}
  let cands := rs.toList.filter fun (x, r) =>
    x ≥ nParams && r.writeFirst && counts.getD x 0 == r.count
  let sorted := cands.mergeSort fun (_, r1) (_, r2) => r1.first ≤ r2.first
  let (a, _) := sorted.foldl (fun (a, ends) (x, r) =>
    let t := ty x
    let es := ends.getD t.bits []
    let (c, es') := colour es r.first r.last
    (a.insert x (t, depth, c), ends.insert t.bits es'))
    (a, (({} : Std.TreeMap Nat (List Nat))))
  a

mutual
def assignL (ty : Nat → VT) (nParams : Nat) (counts : Std.TreeMap Nat Nat) (depth : Nat) :
    List Instr → Assign → Assign
  | [], a => a
  | i :: is, a => assignL ty nParams counts depth is (assignI ty nParams counts depth i a)

def assignI (ty : Nat → VT) (nParams : Nat) (counts : Std.TreeMap Nat Nat) (depth : Nat) :
    Instr → Assign → Assign
  | .block b, a | .loop b, a =>
    assignL ty nParams counts (depth + 1) b (colourList ty nParams counts (depth + 1) b a)
  | .ite t e, a =>
    let a := assignL ty nParams counts (depth + 1) t (colourList ty nParams counts (depth + 1) t a)
    assignL ty nParams counts (depth + 1) e (colourList ty nParams counts (depth + 1) e a)
  | _, a => a
end

def renameI (ρ : Std.TreeMap Nat Nat) (x : Nat) : Nat := ρ.getD x x

mutual
/-- Rename the locals of an instruction by `f`. -/
def renI (f : Nat → Nat) : Instr → Instr
  | .get x => .get (f x)
  | .set x => .set (f x)
  | .tee x => .tee (f x)
  | .block b => .block (renL f b)
  | .loop b => .loop (renL f b)
  | .ite t e => .ite (renL f t) (renL f e)
  | i => i

/-- Rename the locals of code by `f`. -/
def renL (f : Nat → Nat) : List Instr → List Instr
  | [] => []
  | i :: is => renI f i :: renL f is
end

/-! ### The checker

The colouring above only proposes a renaming `ρ`; `chkL` decides whether to use it. It is a
forward analysis of **slot ownership**: `(s, x) ∈ o` says that slot `s` of the renamed code
holds the value local `x` has in the original code. A write of `x` makes `ρ x` owned by `x`;
a read of `x` is accepted only if `ρ x` is owned by `x`. Entering a nested list keeps only
the owners no other local overwrites inside it (`entryOwn`), branches must leave every owner
their target expects (`subOwn`), and after a nested list the owners that hold on every way
out of it remain (`meetOwn`); what a branch to a `block` must leave is the meet of what
the branches to it leave (`blockTarget`). At entry the parameters own their slots. If the analysis
accepts, the renamed function computes what the original does
(`Clever/Backend/WasmProofs/Coalesce.lean`, `coalesce_fref`); otherwise `coalesce` keeps
the function as it is. -/

/-- Owners of slots, the first pair of a slot counts. -/
abbrev Own := List (Nat × Nat)

def ownOf : Own → Nat → Option Nat
  | [], _ => none
  | (s', y) :: o, s => if s' = s then some y else ownOf o s

/-- Keep the pairs whose slot satisfies `p`. -/
def keepKeys (p : Nat → Bool) (o : Own) : Own := o.filter (fun e => p e.1)

def ownSet (o : Own) (s x : Nat) : Own := (s, x) :: keepKeys (fun k => k != s) o

/-- The owner of every slot of `o` (the first pair of a slot counts, as for `ownOf`), to look
owners up in `O(log n)` instead of `ownOf`'s `O(n)`. -/
def ownMap (o : Own) : Std.TreeMap Nat Nat := o.foldr (fun e m => m.insert e.1 e.2) {}

/-- Every owner of `t` is an owner in `cur`. -/
def subOwn (t cur : Own) : Bool :=
  let mt := ownMap t
  let mc := ownMap cur
  t.all (fun e => mc[e.1]? == mt[e.1]?)

/-- The owners `a` and `b` share. (Through `ownMap`: with `ownOf` this was quadratic in the
number of slots, and the meets at block exits dominated the compile time of a function
with a thousand coalesced locals.) -/
def meetOwn (a b : Own) : Own :=
  let ma := ownMap a
  let mb := ownMap b
  keepKeys (fun s => (ma[s]?).isSome && ma[s]? == mb[s]?) a

/-- Per slot, the local the code writes to it: `some y` when only `y` does, `none` when
several do. Added to `m`. -/
def writers (ρ : Nat → Nat) : List Instr → Std.TreeMap Nat (Option Nat) → Std.TreeMap Nat (Option Nat)
  | [], m => m
  | i :: is, m =>
    let m := match i with
      | .set z | .tee z =>
        match m.get? (ρ z) with
        | none => m.insert (ρ z) (some z)
        | some (some y) => if y == z then m else m.insert (ρ z) none
        | some none => m
      | .block b | .loop b => writers ρ b m
      | .ite t e => writers ρ e (writers ρ t m)
      | _ => m
    writers ρ is m


/-- The owners that survive every write of `body`: no local other than the owner writes
their slot there. (Any sublist of `o` is sound, `entryOwn_le`; this one is the largest that
a loop's branches back to its start can be expected to keep.) -/
def entryOwn (ρ : Nat → Nat) (o : Own) (body : List Instr) : Own :=
  let w := writers ρ body {}
  let om := ownMap o
  keepKeys (fun s => match om.get? s, w.get? s with
    | some _, none => true
    | some y, some (some z) => y == z
    | _, _ => false) o

/-- The code has no branch to the label at relative depth `d`. -/
def noBr : Nat → List Instr → Bool
  | _, [] => true
  | d, i :: is =>
    (match i with
      | .br d' | .brIf d' => d' != d
      | .block b | .loop b => noBr (d + 1) b
      | .ite t e => noBr (d + 1) t && noBr (d + 1) e
      | _ => true) && noBr d is

/-! ### Block targets

What a branch to a `block` must leave is the checker's choice: it verifies the choice at
every branch (`subOwn`), and after the block only what both the choice and the fallthrough
ownership agree on remains (`meetOwn`), so any choice is sound. The entry ownership is a
poor one: a block that sets a result and exits by `br` (an inlined helper's `return`)
would lose the result. `blockTarget` chooses the meet of the ownerships at the branches to
the block, computed by `simL`: the analysis of `chkL` (same steps, same choices for nested
blocks), without failing, collecting per enclosing label the meet of the ownerships at the
branches to it. Not trusted: `chkL` checks the result. -/

/-- Per enclosing label (innermost first), the meet of the ownerships at the branches to it
so far; `none` before the first. -/
abbrev BrMeet := List (Option Own)

def meetOpt : Option Own → Option Own → Option Own
  | none, b => b
  | a, none => a
  | some a, some b => some (meetOwn a b)

def mergeBr : BrMeet → BrMeet → BrMeet
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => meetOpt x y :: mergeBr a b

/-- A branch to depth `d` with ownership `o`. -/
def brAt : Nat → Own → BrMeet
  | 0, o => [some o]
  | d + 1, o => none :: brAt d o

mutual
def simI (ρ : Nat → Nat) (o : Own) : Instr → Own × BrMeet
  | .set x | .tee x => (ownSet o (ρ x) x, [])
  | .br d | .brIf d => (o, brAt d o)
  | .block b =>
    let (oend, B) := simL ρ (entryOwn ρ o b) [] b
    ((match B.headD none with
      | some t => meetOwn t oend
      | none => oend), B.tail)
  | .loop b =>
    let (oend, B) := simL ρ (entryOwn ρ o b) [] b
    (oend, B.tail)
  | .ite t e =>
    let oe := entryOwn ρ (entryOwn ρ o t) e
    let (ot, Bt) := simL ρ oe [] t
    let (oe', Be) := simL ρ oe [] e
    let B := mergeBr Bt Be
    ((if (B.headD none).isNone then meetOwn ot oe' else meetOwn oe (meetOwn ot oe')), B.tail)
  | _ => (o, [])

def simL (ρ : Nat → Nat) (o : Own) (B : BrMeet) : List Instr → Own × BrMeet
  | [] => (o, B)
  | i :: is =>
    let (o', B') := simI ρ o i
    simL ρ o' (mergeBr B B') is
end

/-- What branches to a block entered with ownership `oe` must leave. -/
def blockTarget (ρ : Nat → Nat) (oe : Own) (b : List Instr) : Own :=
  ((simL ρ oe [] b).2.headD none).getD oe

mutual
/-- The ownership after one instruction, or `none` if the renaming may be wrong there. `L`
holds, per enclosing label, the owners a branch to it must leave. -/
def chkI (ρ : Nat → Nat) (L : List Own) (o : Own) : Instr → Option Own
  | .get x => if ownOf o (ρ x) = some x then some o else none
  | .set x => some (ownSet o (ρ x) x)
  | .tee x => some (ownSet o (ρ x) x)
  | .br d => if subOwn (L.getD d []) o then some o else none
  | .brIf d => if subOwn (L.getD d []) o then some o else none
  | .block b =>
    let oe := entryOwn ρ o b
    let t := blockTarget ρ oe b
    match chkL ρ (t :: L) oe b with
    | some oend => some (if noBr 0 b then oend else meetOwn t oend)
    | none => none
  | .loop b =>
    let oe := entryOwn ρ o b
    chkL ρ (oe :: L) oe b
  | .ite t e =>
    let oe := entryOwn ρ (entryOwn ρ o t) e
    match chkL ρ (oe :: L) oe t, chkL ρ (oe :: L) oe e with
    | some ot, some oe' =>
      some (if noBr 0 t && noBr 0 e then meetOwn ot oe' else meetOwn oe (meetOwn ot oe'))
    | _, _ => none
  | _ => some o

def chkL (ρ : Nat → Nat) (L : List Own) : Own → List Instr → Option Own
  | o, [] => some o
  | o, i :: is =>
    match chkI ρ L o i with
    | some o' => chkL ρ L o' is
    | none => none
end

/-- Coalesce the declared locals of a function: returns the new declared-local types and
the renamed body (or the function unchanged when the checker `chkL` rejects the renaming). -/
def coalesce (params : List VT) (locals : List VT) (body : List Instr) :
    List VT × List Instr :=
  let nParams := params.length
  let all := (params ++ locals).toArray
  let ty (x : Nat) : VT := all.getD x .i32
  let counts := useCounts body {}
  let a := assignL ty nParams counts 0 body (colourList ty nParams counts 0 body {})
  -- declared locals that stay: mentioned, and not list-local
  let keep := (List.range locals.length).filterMap fun k =>
    let x := nParams + k
    if counts.getD x 0 > 0 && !a.contains x then some x else none
  let ρ0 : Std.TreeMap Nat Nat := (keep.zipIdx.map fun (x, k) => (x, nParams + k)).foldl
    (fun m (x, y) => m.insert x y) {}
  -- the pool: one slot per (type, depth, colour) in use
  let pool := (a.toList.map (·.2)).foldl (fun acc s => if acc.contains s then acc else acc ++ [s]) []
  let base := nParams + keep.length
  let ρ := a.toList.foldl (fun m (x, s) => m.insert x (base + (pool.idxOf s))) ρ0
  let tys := keep.map ty ++ pool.map (·.1)
  let f := renameI ρ
  let own0 : Own := (List.range nParams).map fun p => (p, p)
  if (chkL f [[]] own0 body).isSome then (tys, renL f body) else (locals, body)

end Clever.Backend.WasmDirect
