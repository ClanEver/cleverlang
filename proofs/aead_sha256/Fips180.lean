/-
  FIPS 180-4 (Secure Hash Standard, August 2015), SHA-256, written from the standard.

  This file is independent of the Clever model of `lib/crypto/sha256.clvr`: it does not
  mention a single definition of it (it lives in `namespace Sha256` only so that the
  proof modules can refer to it as `FIPS.*`). Reviewers compare it with the standard:

    §3.2      ROTR, SHR
    §4.1.2    Ch, Maj, Σ0, Σ1, σ0, σ1   (equations 4.2 - 4.7)
    §4.2.2    the 64 constants K
    §5.1.1    padding
    §5.2.1    parsing the padded message into 512-bit blocks of sixteen 32-bit words
    §5.3.3    the initial hash value H(0)
    §6.2.2    the hash computation (message schedule, eight working variables, 64 rounds)
    §6.2.2    the digest H0(N) || H1(N) || ... || H7(N)

  Words are big-endian (§3.1: "the most significant byte ... stored in the left-most
  byte position"). Addition is modulo 2^32 (`UInt32.add`). The message is a list of
  bytes; its bit length ℓ = 8 * length must be below 2^64 (§5.1.1; `fipsPad` writes ℓ as
  a 64-bit big-endian number).
-/

namespace Sha256
namespace FIPS

/-! ## §3.2 Operations on words (w = 32) -/

/-- ROTR^n(x) = (x >> n) ∨ (x << (w - n)), for 0 ≤ n < w. -/
def ROTR (n : UInt32) (x : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- SHR^n(x) = x >> n. -/
def SHR (n : UInt32) (x : UInt32) : UInt32 := x >>> n

/-! ## §4.1.2 SHA-256 functions -/

/-- (4.2) Ch(x, y, z) = (x ∧ y) ⊕ (¬x ∧ z) -/
def Ch (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (~~~x &&& z)

/-- (4.3) Maj(x, y, z) = (x ∧ y) ⊕ (x ∧ z) ⊕ (y ∧ z) -/
def Maj (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- (4.4) Σ0(x) = ROTR^2(x) ⊕ ROTR^13(x) ⊕ ROTR^22(x) -/
def Sigma0 (x : UInt32) : UInt32 := ROTR 2 x ^^^ ROTR 13 x ^^^ ROTR 22 x

/-- (4.5) Σ1(x) = ROTR^6(x) ⊕ ROTR^11(x) ⊕ ROTR^25(x) -/
def Sigma1 (x : UInt32) : UInt32 := ROTR 6 x ^^^ ROTR 11 x ^^^ ROTR 25 x

/-- (4.6) σ0(x) = ROTR^7(x) ⊕ ROTR^18(x) ⊕ SHR^3(x) -/
def sigma0 (x : UInt32) : UInt32 := ROTR 7 x ^^^ ROTR 18 x ^^^ SHR 3 x

/-- (4.7) σ1(x) = ROTR^17(x) ⊕ ROTR^19(x) ⊕ SHR^10(x) -/
def sigma1 (x : UInt32) : UInt32 := ROTR 17 x ^^^ ROTR 19 x ^^^ SHR 10 x

/-! ## §4.2.2 SHA-256 constants -/

/-- K0 .. K63: the first 32 bits of the fractional parts of the cube roots of the first
64 primes, as printed in §4.2.2 (left to right, top to bottom). -/
def K : Vector UInt32 64 := #v[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-! ## §5.3.3 SHA-256 initial hash value -/

/-- H(0): the first 32 bits of the fractional parts of the square roots of the first 8 primes. -/
def H0 : Vector UInt32 8 := #v[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-! ## §5.2.1 Parsing: a 512-bit block as sixteen big-endian 32-bit words -/

/-- A 512-bit message block, as 64 bytes. -/
abbrev Block := Vector UInt8 64

/-- The 32-bit word whose big-endian bytes are b0 b1 b2 b3 (b0 the most significant). -/
def word32 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  (b0.toUInt32 <<< 24) ||| (b1.toUInt32 <<< 16) ||| (b2.toUInt32 <<< 8) ||| b3.toUInt32

/-- M_j of the block: the j-th 32-bit word, bytes 4j .. 4j+3 (0 ≤ j ≤ 15). -/
def M (blk : Block) (j : Nat) : UInt32 :=
  word32 blk[4 * j]! blk[4 * j + 1]! blk[4 * j + 2]! blk[4 * j + 3]!

/-! ## §6.2.2 SHA-256 hash computation -/

/-- Step 1, the message schedule:
  W_t = M_t                                                   for 0 ≤ t ≤ 15,
  W_t = σ1(W_{t-2}) + W_{t-7} + σ0(W_{t-15}) + W_{t-16}         for 16 ≤ t ≤ 63. -/
def W (blk : Block) (t : Nat) : UInt32 :=
  if _h : t < 16 then M blk t
  else sigma1 (W blk (t - 2)) + W blk (t - 7) + sigma0 (W blk (t - 15)) + W blk (t - 16)
termination_by t
decreasing_by all_goals omega

/-- The eight working variables a, b, c, d, e, f, g, h. -/
structure Vars where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

/-- Step 3, round t:
  T1 = h + Σ1(e) + Ch(e, f, g) + K_t + W_t
  T2 = Σ0(a) + Maj(a, b, c)
  h = g; g = f; f = e; e = d + T1; d = c; c = b; b = a; a = T1 + T2 -/
def round (blk : Block) (v : Vars) (t : Nat) : Vars :=
  let T1 := v.h + Sigma1 v.e + Ch v.e v.f v.g + K[t]! + W blk t
  let T2 := Sigma0 v.a + Maj v.a v.b v.c
  { h := v.g, g := v.f, f := v.e, e := v.d + T1, d := v.c, c := v.b, b := v.a, a := T1 + T2 }

/-- One block: steps 2 - 4 of §6.2.2. `H` is H(i-1); the result is H(i). -/
def fipsCompress (H : Vector UInt32 8) (blk : Block) : Vector UInt32 8 :=
  -- step 2: initialize the working variables with H(i-1)
  let v0 : Vars := ⟨H[0], H[1], H[2], H[3], H[4], H[5], H[6], H[7]⟩
  -- step 3: for t = 0 to 63
  let v := (List.range 64).foldl (round blk) v0
  -- step 4: H_j(i) = (working variable j) + H_j(i-1)
  #v[v.a + H[0], v.b + H[1], v.c + H[2], v.d + H[3], v.e + H[4], v.f + H[5], v.g + H[6], v.h + H[7]]

/-! ## §5.1.1 Padding -/

/-- The 64-bit block equal to ℓ, big-endian (8 bytes, most significant first). -/
def be64 (l : UInt64) : List UInt8 :=
  (List.range 8).map fun j => (l >>> (8 * (7 - j)).toUInt64).toUInt8

/-- The number of zero bytes after the byte 0x80. In bits the standard appends "1" and k zero
bits, k the smallest non-negative solution of ℓ + 1 + k ≡ 448 (mod 512); for a whole number of
bytes ℓ = 8 * len that is the byte 0x80 = 1000_0000b followed by `padZeros len` zero bytes, the
smallest z ≥ 0 with len + 1 + z ≡ 56 (mod 64) (`padZeros_spec` below). -/
def padZeros (len : Nat) : Nat := (119 - len % 64) % 64

/-- §5.1.1: msg || 1 || 0^k || ℓ (ℓ = 8 * length as a 64-bit big-endian number). -/
def fipsPad (msg : List UInt8) : List UInt8 :=
  msg ++ [0x80] ++ List.replicate (padZeros msg.length) 0 ++ be64 (UInt64.ofNat (8 * msg.length))

/-- §5.2.1: the padded message as N = length / 64 blocks of 64 bytes, block i being bytes
64i .. 64i + 63. -/
def parse (m : List UInt8) : List Block :=
  (List.range (m.length / 64)).map fun i => Vector.ofFn fun (j : Fin 64) => m.getD (64 * i + j.val) 0

/-- The digest H0(N) || ... || H7(N), each word big-endian: byte 4i + k is byte k
(most significant first) of H_i. -/
def digest (H : Vector UInt32 8) : Vector UInt8 32 :=
  Vector.ofFn fun (j : Fin 32) =>
    (H[j.val / 4]'(by omega) >>> (8 * (3 - j.val % 4)).toUInt32).toUInt8

/-- SHA-256 of a message (FIPS 180-4 §6.2): pad, parse, H(i) = compress(H(i-1), M(i)) from
H(0) over the N blocks, and output H(N). Meaningful for 8 * msg.length < 2^64. -/
def fipsSha256 (msg : List UInt8) : Vector UInt8 32 :=
  digest ((parse (fipsPad msg)).foldl fipsCompress H0)

/-! ## Sanity facts about the padding -/

theorem padZeros_spec (len : Nat) :
    (len + 1 + padZeros len) % 64 = 56 ∧ ∀ z, z < padZeros len → (len + 1 + z) % 64 ≠ 56 := by
  unfold padZeros
  have := Nat.mod_lt len (by decide : 64 > 0)
  constructor
  · omega
  · intro z hz; omega

theorem be64_length (l : UInt64) : (be64 l).length = 8 := by
  simp [be64]

theorem fipsPad_length (msg : List UInt8) :
    (fipsPad msg).length = msg.length + 1 + padZeros msg.length + 8 := by
  simp [fipsPad, be64_length]; omega

theorem fipsPad_length_mod (msg : List UInt8) : (fipsPad msg).length % 64 = 0 := by
  rw [fipsPad_length]
  have := (padZeros_spec msg.length).1
  omega

/-! ## Known-answer checks (FIPS 180-4 examples / NIST CSRC SHA-256 examples)

Evaluated by the compiler at build time (`#guard`); they are tests of the specification, not
theorems. -/

def hex (v : Vector UInt8 32) : String :=
  String.join (v.toList.map fun b =>
    let d := fun (n : Nat) => if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
    String.ofList [d (b.toNat / 16), d (b.toNat % 16)])

-- "abc" (one block)
#guard hex (fipsSha256 "abc".toUTF8.toList) ==
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
-- the empty message
#guard hex (fipsSha256 []) ==
  "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
-- 448 bits: the padding needs a second block
#guard hex (fipsSha256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8.toList) ==
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
-- 896 bits: two blocks
#guard hex (fipsSha256 ("abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno" ++
    "ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu").toUTF8.toList) ==
  "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"
-- n bytes 'a' around the block boundaries (expected values: `shasum -a 256`)
#guard hex (fipsSha256 (List.replicate 55 97)) ==
  "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318"
#guard hex (fipsSha256 (List.replicate 56 97)) ==
  "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a"
#guard hex (fipsSha256 (List.replicate 63 97)) ==
  "7d3e74a05d7db15bce4ad9ec0658ea98e3f06eeecf16b4c6fff2da457ddc2f34"
#guard hex (fipsSha256 (List.replicate 64 97)) ==
  "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb"
#guard hex (fipsSha256 (List.replicate 119 97)) ==
  "31eba51c313a5c08226adf18d4a359cfdfd8d2e816b13f4af952f7ea6584dcfb"
#guard hex (fipsSha256 (List.replicate 200 97)) ==
  "c2a908d98f5df987ade41b5fce213067efbcc21ef2240212a41e54b5e7c28ae5"

end FIPS
end Sha256
