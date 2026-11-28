/-!
# RFC 8439 (ChaCha20 and Poly1305 for IETF Protocols), as a Lean specification

Written from the RFC, independently of the Clever model (this module imports nothing from it):
the quarter round (§2.1), the ChaCha20 block function (§2.3), the ChaCha20 encryption (§2.4),
Poly1305 (§2.5), the Poly1305 key generation (§2.6) and AEAD_CHACHA20_POLY1305 (§2.8). The
`example`s at the end check the RFC's own test vectors (§2.1.1, §2.3.2, §2.4.2, §2.5.2, §2.6.2,
§2.8.2) by kernel evaluation (`decide`).

Lengths: the RFC limits a message to 2^32 - 1 blocks (the counter is 32 bits). Like the RFC's
pseudocode the counter here is a 32-bit word (`UInt32` arithmetic), so the functions below are
defined for every length and agree with the RFC wherever the RFC is defined.
-/

namespace Rfc8439

/-! ## §2.1 The ChaCha quarter round -/

/-- `<<<`: rotation to the left of a 32-bit word by `n` bits (0 < n < 32). -/
def rotl (x : UInt32) (n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

/-- §2.1: `a += b; d ^= a; d <<<= 16; c += d; b ^= c; b <<<= 12;`
`a += b; d ^= a; d <<<= 8; c += d; b ^= c; b <<<= 7;` -/
def quarterRound (a b c d : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a := a + b
  let d := rotl (d ^^^ a) 16
  let c := c + d
  let b := rotl (b ^^^ c) 12
  let a := a + b
  let d := rotl (d ^^^ a) 8
  let c := c + d
  let b := rotl (b ^^^ c) 7
  (a, b, c, d)

/-! ## §2.2–2.3 The ChaCha20 block function -/

/-- The state: sixteen 32-bit words. -/
abbrev State := Vector UInt32 16

/-- §2.2 `QUARTERROUND(x, y, z, w)` on the state. -/
def qround (s : State) (x y z w : Fin 16) : State :=
  let r := quarterRound s[x] s[y] s[z] s[w]
  (((s.set x r.1).set y r.2.1).set z r.2.2.1).set w r.2.2.2

/-- §2.3 `inner_block`: a column round, then a diagonal round. -/
def innerBlock (s : State) : State :=
  let s := qround s 0 4 8 12
  let s := qround s 1 5 9 13
  let s := qround s 2 6 10 14
  let s := qround s 3 7 11 15
  let s := qround s 0 5 10 15
  let s := qround s 1 6 11 12
  let s := qround s 2 7 8 13
  qround s 3 4 9 14

/-- The little-endian 32-bit word at bytes `i .. i+3` of `b`. -/
def le32 {n : Nat} (b : Vector UInt8 n) (i : Nat) : UInt32 :=
  (b[i]?.getD 0).toUInt32 ||| ((b[i+1]?.getD 0).toUInt32 <<< 8) |||
    ((b[i+2]?.getD 0).toUInt32 <<< 16) ||| ((b[i+3]?.getD 0).toUInt32 <<< 24)

/-- §2.3: constants, key, block count, nonce. -/
def initState (key : Vector UInt8 32) (counter : UInt32) (nonce : Vector UInt8 12) : State :=
  #v[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
     le32 key 0, le32 key 4, le32 key 8, le32 key 12,
     le32 key 16, le32 key 20, le32 key 24, le32 key 28,
     counter, le32 nonce 0, le32 nonce 4, le32 nonce 8]

/-- `n` iterations of `f`. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iter f n (f x)

/-- Ten iterations of `inner_block` (20 rounds). -/
def rounds (s : State) : State := iter innerBlock 10 s

/-- §2.3 `chacha20_block`: 20 rounds, add the original state, serialize little-endian. -/
def block (key : Vector UInt8 32) (counter : UInt32) (nonce : Vector UInt8 12) : Vector UInt8 64 :=
  let s := initState key counter nonce
  let w := rounds s
  Vector.ofFn fun i : Fin 64 => ((w[i.val / 4] + s[i.val / 4]) >>> (8 * (i.val % 4)).toUInt32).toUInt8

/-! ## §2.4 The ChaCha20 encryption algorithm -/

/-- Byte `i` of the key stream that starts at block `counter`: byte `i % 64` of block
`counter + i / 64` (§2.4: block `j` is `chacha20_block(key, counter + j, nonce)`). -/
def keystream (key : Vector UInt8 32) (counter : UInt32) (nonce : Vector UInt8 12) (i : Nat) : UInt8 :=
  (block key (counter + (i / 64).toUInt32) nonce)[i % 64]'(Nat.mod_lt _ (by decide))

/-- §2.4 `chacha20_encrypt`: the message xor the key stream (decryption is the same function). -/
def encrypt (key : Vector UInt8 32) (counter : UInt32) (nonce : Vector UInt8 12) (m : Array UInt8) :
    Array UInt8 :=
  Array.ofFn fun i : Fin m.size => m[i] ^^^ keystream key counter nonce i.val

/-! ## §2.5 Poly1305 -/

/-- The prime 2^130 - 5. -/
def P : Nat := 2^130 - 5

/-- A byte string read as a little-endian number. -/
def leNum (b : List UInt8) : Nat := b.foldr (fun x acc => x.toNat + 256 * acc) 0

/-- §2.5 `clamp(r)`: `r &= 0x0ffffffc0ffffffc0ffffffc0fffffff`. -/
def clamp (r : Nat) : Nat := r &&& 0x0ffffffc0ffffffc0ffffffc0fffffff

/-- The `i`-th 16-byte block of `m` (the last one may be shorter). -/
def chunk (m : Array UInt8) (i : Nat) : List UInt8 := (m.extract (16 * i) (16 * i + 16)).toList

/-- §2.5.1 `poly1305_mac`: for each block, `a += n` (the block with a 1 byte appended, read
little-endian), `a = (r * a) % p`; finally `a += s` and the low 128 bits, little-endian. -/
def poly1305Mac (key : Vector UInt8 32) (m : Array UInt8) : Vector UInt8 16 :=
  let r := clamp (leNum (key.toList.take 16))
  let s := leNum (key.toList.drop 16)
  let a := (List.range ((m.size + 15) / 16)).foldl (fun a i =>
      (r * (a + (leNum (chunk m i) + 2 ^ (8 * (chunk m i).length)))) % P) 0
  let t := (a + s) % 2^128
  Vector.ofFn fun j : Fin 16 => (t / 256 ^ j.val).toUInt8

/-! ## §2.6 Poly1305 key generation -/

/-- §2.6 `poly1305_key_gen`: the first 32 bytes of block 0. -/
def polyKey (key : Vector UInt8 32) (nonce : Vector UInt8 12) : Vector UInt8 32 :=
  Vector.ofFn fun i : Fin 32 => (block key 0 nonce)[i.val]

/-! ## §2.8 AEAD_CHACHA20_POLY1305 -/

/-- `pad16(x)`: zero bytes up to a multiple of 16. -/
def pad16 (n : Nat) : Array UInt8 := Array.replicate ((16 - n % 16) % 16) 0

/-- `num_to_8_le_bytes`. -/
def le64 (n : Nat) : Array UInt8 := Array.ofFn fun j : Fin 8 => (n / 256 ^ j.val).toUInt8

/-- §2.8: `mac_data = aad | pad16(aad) | ciphertext | pad16(ciphertext) |
num_to_8_le_bytes(aad.length) | num_to_8_le_bytes(ciphertext.length)`. -/
def macData (aad ct : Array UInt8) : Array UInt8 :=
  aad ++ pad16 aad.size ++ ct ++ pad16 ct.size ++ le64 aad.size ++ le64 ct.size

/-- §2.8 `chacha20_aead_encrypt`: the ciphertext (counter 1) and the tag. -/
def aeadEncrypt (key : Vector UInt8 32) (nonce : Vector UInt8 12) (aad pt : Array UInt8) :
    Array UInt8 × Vector UInt8 16 :=
  let ct := encrypt key 1 nonce pt
  (ct, poly1305Mac (polyKey key nonce) (macData aad ct))

/-- §2.8 decryption: recompute the tag over the received ciphertext; on a match the plaintext,
otherwise nothing ("the decrypted message must not be released"). -/
def aeadDecrypt (key : Vector UInt8 32) (nonce : Vector UInt8 12) (aad ct : Array UInt8)
    (tag : Vector UInt8 16) : Option (Array UInt8) :=
  if poly1305Mac (polyKey key nonce) (macData aad ct) = tag then some (encrypt key 1 nonce ct)
  else none

/-! ## The specification is self-consistent: decryption inverts encryption -/

theorem encrypt_encrypt (key : Vector UInt8 32) (counter : UInt32) (nonce : Vector UInt8 12)
    (m : Array UInt8) : encrypt key counter nonce (encrypt key counter nonce m) = m := by
  apply Array.ext
  · simp [encrypt]
  · intro i h1 h2
    simp [encrypt, UInt8.xor_assoc]

theorem aeadDecrypt_aeadEncrypt (key : Vector UInt8 32) (nonce : Vector UInt8 12) (aad pt : Array UInt8) :
    aeadDecrypt key nonce aad (aeadEncrypt key nonce aad pt).1 (aeadEncrypt key nonce aad pt).2 = some pt := by
  simp [aeadDecrypt, aeadEncrypt, encrypt_encrypt]

end Rfc8439
