/-!
# Clever.Hash.Fast — a fast 128-bit content hash for build caches

Owner: `packages` (build system). The incremental build (`Clever/Pkg/Build.lean`,
`Clever/Flow/Cache.lean`) hashes megabytes of text per build: every split C unit, every
optimized Flow function. `Proof.Sha256` is a pure-Lean SHA-256, exact but slow on that volume,
so bulk content is hashed here and only the short records that combine these digests (and
the published package content hashes, `Pkg.contentHash`) go through SHA-256.

The hash is two independent 64-bit lanes (multiply / rotate / xor-shift on little-endian
8-byte words, a murmur-style finalizer each), printed as 32 hex digits. It is not a
cryptographic hash: it guards a *local* cache against accidental collisions (probability about
`n² / 2^129` for `n` entries), and every cache read is re-validated where that is cheap (the
Flow cache decodes and re-checks each entry, `Flow/Cache.lean`).
-/

namespace Clever.Hash.Fast

@[inline] def rotl (x : UInt64) (r : UInt64) : UInt64 := (x <<< r) ||| (x >>> (64 - r))

@[inline] def fmix (h : UInt64) : UInt64 :=
  let h := h ^^^ (h >>> 33)
  let h := h * 0xff51afd7ed558ccd
  let h := h ^^^ (h >>> 33)
  let h := h * 0xc4ceb9fe1a85ec53
  h ^^^ (h >>> 33)

@[inline] def word (b : ByteArray) (o : Nat) : UInt64 :=
  b[o]!.toUInt64 ||| (b[o+1]!.toUInt64 <<< 8) ||| (b[o+2]!.toUInt64 <<< 16) |||
  (b[o+3]!.toUInt64 <<< 24) ||| (b[o+4]!.toUInt64 <<< 32) ||| (b[o+5]!.toUInt64 <<< 40) |||
  (b[o+6]!.toUInt64 <<< 48) ||| (b[o+7]!.toUInt64 <<< 56)

/-- The two 64-bit lanes of the hash of `b` (murmur3-x64-128 style mixing). -/
def lanes (b : ByteArray) (seed : UInt64 := 0) : UInt64 × UInt64 := Id.run do
  let c1 : UInt64 := 0x87c37b91114253d5
  let c2 : UInt64 := 0x4cf5ad432745937f
  let mut h1 : UInt64 := seed ^^^ 0x9E3779B97F4A7C15
  let mut h2 : UInt64 := seed + 0xC2B2AE3D27D4EB4F
  let n := b.size / 16
  for i in [0:n] do
    let o := i * 16
    let k1 := rotl (word b o * c1) 31 * c2
    h1 := h1 ^^^ k1
    h1 := (rotl h1 27 + h2) * 5 + 0x52dce729
    let k2 := rotl (word b (o + 8) * c2) 33 * c1
    h2 := h2 ^^^ k2
    h2 := (rotl h2 31 + h1) * 5 + 0x38495ab5
  -- the tail: up to 15 bytes, folded byte by byte into both lanes
  let mut t1 : UInt64 := 0
  let mut t2 : UInt64 := 0
  for j in [n * 16:b.size] do
    let v := b[j]!.toUInt64
    let k := j - n * 16
    if k < 8 then t1 := t1 ||| (v <<< (8 * k).toUInt64)
    else t2 := t2 ||| (v <<< (8 * (k - 8)).toUInt64)
  h1 := h1 ^^^ (rotl (t1 * c1) 31 * c2)
  h2 := h2 ^^^ (rotl (t2 * c2) 33 * c1)
  h1 := h1 ^^^ b.size.toUInt64
  h2 := h2 ^^^ b.size.toUInt64
  h1 := h1 + h2
  h2 := h2 + h1
  h1 := fmix h1
  h2 := fmix h2
  h1 := h1 + h2
  h2 := h2 + h1
  return (h1, h2)

def hex64 (x : UInt64) : String := Id.run do
  let ds := "0123456789abcdef".toList.toArray
  let mut s := ""
  for i in [0:16] do
    let sh := (60 - 4 * i).toUInt64
    s := s.push ds[((x >>> sh) &&& 0xf).toNat]!
  return s

/-- 32 hex digits. -/
def hexBytes (b : ByteArray) : String :=
  let (a, c) := lanes b
  hex64 a ++ hex64 c

def hexStr (s : String) : String := hexBytes s.toUTF8

/-- The first 8 hex digits of `hexStr s`: short stable suffixes for symbol names. -/
def short8 (s : String) : String := ((hexStr s).take 8).toString

end Clever.Hash.Fast
