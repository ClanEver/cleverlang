/-!
# Clever.Flow.LegalizeLimb — the wide-integer rewrites, written once

A value of the split width (`bv 128` on wasm, `bv 64` on wgsl) is a pair `(lo, hi)` of limbs.
The algorithms that compute on such pairs are written here over an abstract set of limb
operations, `LimbOps m α β`:

* `Clever/Flow/Legalize.lean` instantiates them with `m = LM`, `α = β = Operand`: every
  operation emits one Flow instruction into a fresh temp. That is the code the compiler runs.
* `Clever/Flow/LegalizeProofs.lean` instantiates the *same definitions* with `m = Id`,
  `α = BitVec 64`, `β = BitVec 32`, every operation being the bitvector operation the
  reference interpreter gives that instruction, and proves each rewrite equal to the 128-bit
  operation it replaces.

So the lemmas are about these definitions, not about a copy of them. What they do not cover
is listed in `docs/guides/PROOF_STATUS.md` (the instruction plumbing of the `LM` instance, rotates,
division, the wgsl-only 4-limb high product).

Nothing here may inspect a limb: the only observation is `same`, which may answer `false`
for equal limbs (it is used to share the two cross products of a square).
-/

namespace Clever.Flow.Legalize

/-- The limb operations a pair rewrite may use. `α` is a limb, `β` a comparison result. -/
structure LimbOps (m : Type → Type) (α β : Type) where
  /-- Limb width in bits (even). -/
  bits : Nat
  /-- The limb constant `n mod 2^bits`. -/
  const : Nat → α
  /-- `true` only if the two limbs are the same value. -/
  same : α → α → Bool
  add : α → α → m α
  sub : α → α → m α
  mul : α → α → m α
  and : α → α → m α
  or : α → α → m α
  /-- `a << n`, `0` when `n ≥ bits`. -/
  shl : α → α → m α
  /-- `a >> n`, `0` when `n ≥ bits`. -/
  lshr : α → α → m α
  eq : α → α → m β
  ne : α → α → m β
  ult : α → α → m β
  ule : α → α → m β
  /-- Boolean and / or of two comparison results. -/
  band : β → β → m β
  bor : β → β → m β
  /-- A comparison result as the limb `0` or `1`. -/
  ofBool : β → m α
  /-- `if c then t else e` on pairs. -/
  ite2 : β → m (α × α) → m (α × α) → m (α × α)

/-- The six unsigned comparisons. -/
inductive Cmp where
  | eq | ne | ult | ule | ugt | uge
  deriving BEq, Repr, Inhabited

namespace Limb

variable {m : Type → Type} [Monad m] {α β : Type}

/-- High limb of the two-limb product `a * b`: all four partial-product halves summed
separately (the `--no-opt` expansion, whose output must not change). -/
def mulhiSum (o : LimbOps m α β) (a b : α) : m α := do
  let h := o.bits / 2
  let mk := o.const (2 ^ h - 1)
  let sh := o.const h
  let al ← o.and a mk
  let ah ← o.lshr a sh
  let bl ← o.and b mk
  let bh ← o.lshr b sh
  let ll ← o.mul al bl
  let lh ← o.mul al bh
  let hl ← o.mul ah bl
  let hh ← o.mul ah bh
  let llh ← o.lshr ll sh
  let lhl ← o.and lh mk
  let hll ← o.and hl mk
  let mid0 ← o.add llh lhl
  let mid ← o.add mid0 hll
  let lhh ← o.lshr lh sh
  let hlh ← o.lshr hl sh
  let midh ← o.lshr mid sh
  let r0 ← o.add hh lhh
  let r1 ← o.add r0 hlh
  o.add r1 midh

/-- High limb of the two-limb product, from four multiplies on half limbs
`a = ah·2^h + al`, `b = bh·2^h + bl` (three for a square, where `al·bh = ah·bl`). The middle
column is accumulated in two steps that cannot overflow a limb, each at most
`(2^h-1)^2 + (2^h-1) < 2^bits`:
`t = ah·bl + (al·bl >> h)`, `u = al·bh + (t & (2^h-1))`, `hi = ah·bh + (t >> h) + (u >> h)`.
Three masks/shifts fewer than `mulhiSum`. -/
def mulhiShort (o : LimbOps m α β) (a b : α) : m α := do
  let h := o.bits / 2
  let mk := o.const (2 ^ h - 1)
  let sh := o.const h
  let sq := o.same a b
  let al ← o.and a mk
  let ah ← o.lshr a sh
  let bl ← if sq then pure al else o.and b mk
  let bh ← if sq then pure ah else o.lshr b sh
  let ll ← o.mul al bl
  let lh ← o.mul al bh
  let hl ← if sq then pure lh else o.mul ah bl
  let hh ← o.mul ah bh
  let llh ← o.lshr ll sh
  let t ← o.add hl llh
  let tl ← o.and t mk
  let th ← o.lshr t sh
  let u ← o.add lh tl
  let uh ← o.lshr u sh
  let r ← o.add hh th
  o.add r uh

/-- `a + b` on pairs: the carry out of the low limbs is `lo < a.lo`. -/
def pairAdd (o : LimbOps m α β) (a b : α × α) : m (α × α) := do
  let lo ← o.add a.1 b.1
  let c ← o.ult lo a.1
  let cz ← o.ofBool c
  let h ← o.add a.2 b.2
  let hi ← o.add h cz
  pure (lo, hi)

/-- `a - b` on pairs: the borrow out of the low limbs is `a.lo < b.lo`. -/
def pairSub (o : LimbOps m α β) (a b : α × α) : m (α × α) := do
  let lo ← o.sub a.1 b.1
  let bw ← o.ult a.1 b.1
  let bz ← o.ofBool bw
  let h ← o.sub a.2 b.2
  let hi ← o.sub h bz
  pure (lo, hi)

/-- Low two limbs of `a * b` on pairs; `mulhi` is the high limb of a limb product. -/
def pairMul (o : LimbOps m α β) (mulhi : α → α → m α) (a b : α × α) : m (α × α) := do
  let lo ← o.mul a.1 b.1
  let h ← mulhi a.1 b.1
  let x ← o.mul a.1 b.2
  let y ← o.mul a.2 b.1
  let s ← o.add h x
  let hi ← o.add s y
  pure (lo, hi)

/-- `a < b` (or `a ≤ b` when `orEq`) on pairs, lexicographic from the high limb. -/
def pairLess (o : LimbOps m α β) (orEq : Bool) (a b : α × α) : m β := do
  let hl ← o.ult a.2 b.2
  let he ← o.eq a.2 b.2
  let ll ← if orEq then o.ule a.1 b.1 else o.ult a.1 b.1
  o.bor hl (← o.band he ll)

/-- A comparison of two pairs. -/
def pairCmp (o : LimbOps m α β) (op : Cmp) (a b : α × α) : m β := do
  match op with
  | .eq => do o.band (← o.eq a.1 b.1) (← o.eq a.2 b.2)
  | .ne => do o.bor (← o.ne a.1 b.1) (← o.ne a.2 b.2)
  | .ult => pairLess o false a b
  | .ule => pairLess o true a b
  | .ugt => pairLess o false b a
  | .uge => pairLess o true b a

/-- `a << n` (`left`) or `a >> n` on a pair, for a limb `n < 2·bits` (the shift
precondition; `n` is the low limb of the amount). Three cases: `n = 0`, `n < bits`,
`n ≥ bits`; the first is separate because the middle one shifts by `bits - n`. -/
def pairShift (o : LimbOps m α β) (left : Bool) (a : α × α) (n : α) : m (α × α) := do
  let z ← o.eq n (o.const 0)
  o.ite2 z (pure a) do
    let small ← o.ult n (o.const o.bits)
    o.ite2 small
      (do
        let s ← o.sub (o.const o.bits) n
        if left then
          let h1 ← o.shl a.2 n
          let h2 ← o.lshr a.1 s
          let hi ← o.or h1 h2
          let lo ← o.shl a.1 n
          pure (lo, hi)
        else
          let l1 ← o.lshr a.1 n
          let l2 ← o.shl a.2 s
          let lo ← o.or l1 l2
          let hi ← o.lshr a.2 n
          pure (lo, hi))
      (do
        let s ← o.sub n (o.const o.bits)
        if left then
          let hi ← o.shl a.1 s
          pure (o.const 0, hi)
        else
          let lo ← o.lshr a.2 s
          pure (lo, o.const 0))

end Limb

end Clever.Flow.Legalize
