import AeadCommon

/-! # Facts for the `seal` proof: block folds over pieces of the ciphertext, the tag copy -/

namespace ChaChaPoly
namespace AE
open P1305 CC Bytes
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

theorem polyFold_congr (R a : Nat) (m m' : Array UInt8) (n : Nat) (h : ∀ j, j < n → blk m j = blk m' j) :
    polyFold R a m n = polyFold R a m' n := by
  unfold polyFold; apply P1305.foldNat_congr; intro j b _ hj; rw [h j (by omega)]

theorem polyFold_append (R a : Nat) (C D : Array UInt8) (n m : Nat) (h : ∀ j, j < m → blk D j = blk C (n + j)) :
    polyFold R (polyFold R a C n) D m = polyFold R a C (n + m) := by
  unfold polyFold
  rw [foldNat_add, Nat.zero_add, foldNat_shift n]
  apply P1305.foldNat_congr; intro j b _ hj; rw [h j (by omega)]

/-- The blocks of a piece of `C` that starts at a multiple of 16. -/
theorem blk_piece (D C : Array UInt8) (base i : Nat) (hb : base % 16 = 0)
    (h : ∀ k, k < 16 → D.getD (16 * i + k) 0 = C.getD (base + 16 * i + k) 0) :
    blk D i = blk C (base / 16 + i) := by
  unfold blk; apply leN_congr; intro k hk
  rw [h k hk]; congr 1; omega

/-- The digits of `leN`. -/
theorem leN_digit (a : Array UInt8) (off n j : Nat) (hj : j < n) :
    leN a off n / 256 ^ j % 256 = (a.getD (off + j) 0).toNat := by
  induction n generalizing off j with
  | zero => omega
  | succ n ih =>
    simp only [leN]
    have hb := (a.getD off 0).toNat_lt
    rcases j with _ | j
    · simp
    · rw [Nat.pow_succ, Nat.mul_comm (256 ^ j) 256, ← Nat.div_div_eq_div_mul,
        show ((a.getD off 0).toNat + 256 * leN a (off + 1) n) / 256 = leN a (off + 1) n by omega,
        ih (off + 1) j (by omega), show off + 1 + j = off + (j + 1) by omega]

/-- Copying a tag through two 64-bit loads and stores leaves it unchanged. -/
theorem tag_copy (t v : Vector UInt8 16) :
    toVec 16 (storeLe64 (toVec 16 (storeLe64 t.toArray 0 (loadLe64 v.toArray 0))).toArray 8 (loadLe64 v.toArray 8)) = v := by
  rw [store128, loadLe64_toNat, loadLe64_toNat]
  apply Vector.ext
  intro j hj
  rw [Vector.getElem_ofFn]
  have e : leN v.toArray 0 8 + 2 ^ 64 * leN v.toArray 8 8 = leN v.toArray 0 16 := by
    have := leN_add v.toArray 0 8 8; simpa using this.symm
  rw [e]
  apply UInt8.toNat_inj.mp
  rw [Nat.toUInt8_eq, UInt8.toNat_ofNat', leN_digit _ _ _ _ hj]
  simp [Array.getD_eq_getD_getElem?, hj]

/-- The tail of `seal` and of `open`: the length block, the tag, and its copy to the output. -/
theorem tag_part (KS : Vector UInt8 256) (key : Vector UInt8 32) (nonce : Vector UInt8 12)
    (hk32 : ∀ k, k < 32 → KS.toArray.getD k 0 = (Rfc8439.polyKey key nonce).toArray.getD k 0)
    (aad C : Array UInt8) (n : Nat) (hn : C.size = n) (haad : aad.size < 2^64) (hC : C.size < 2^64)
    (h : UInt64 × UInt64 × UInt64) (tag0 : Vector UInt8 16)
    (hh : Acc h (polyFold ((loadLe64 KS.toArray 0 &&& 0x0ffffffc0fffffff).toNat + 2^64 * (loadLe64 KS.toArray 8 &&& 0x0ffffffc0ffffffc).toNat)
      (polyFold ((loadLe64 KS.toArray 0 &&& 0x0ffffffc0fffffff).toNat + 2^64 * (loadLe64 KS.toArray 8 &&& 0x0ffffffc0ffffffc).toNat)
        0 aad (nb aad.size)) C (nb C.size))) :
    toVec 16 (storeLe64 (toVec 16 (storeLe64 tag0.toArray 0 (loadLe64 (writePolyTag (Vector.replicate 16 0)
      (polyBlock h.1 h.2.1 h.2.2 (loadLe64 KS.toArray 0 &&& 0x0ffffffc0fffffff) (loadLe64 KS.toArray 8 &&& 0x0ffffffc0ffffffc)
        ((loadLe64 KS.toArray 8 &&& (0x0ffffffc0ffffffc : UInt64)) + ((loadLe64 KS.toArray 8 &&& (0x0ffffffc0ffffffc : UInt64)) >>> (2 : UInt64)))
        (UInt64.ofNat aad.size) (UInt64.ofNat n)).1
      (polyBlock h.1 h.2.1 h.2.2 (loadLe64 KS.toArray 0 &&& 0x0ffffffc0fffffff) (loadLe64 KS.toArray 8 &&& 0x0ffffffc0ffffffc)
        ((loadLe64 KS.toArray 8 &&& (0x0ffffffc0ffffffc : UInt64)) + ((loadLe64 KS.toArray 8 &&& (0x0ffffffc0ffffffc : UInt64)) >>> (2 : UInt64)))
        (UInt64.ofNat aad.size) (UInt64.ofNat n)).2.1
      (polyBlock h.1 h.2.1 h.2.2 (loadLe64 KS.toArray 0 &&& 0x0ffffffc0fffffff) (loadLe64 KS.toArray 8 &&& 0x0ffffffc0ffffffc)
        ((loadLe64 KS.toArray 8 &&& (0x0ffffffc0ffffffc : UInt64)) + ((loadLe64 KS.toArray 8 &&& (0x0ffffffc0ffffffc : UInt64)) >>> (2 : UInt64)))
        (UInt64.ofNat aad.size) (UInt64.ofNat n)).2.2
      (loadLe64 KS.toArray 16) (loadLe64 KS.toArray 24)).toArray 0))).toArray 8
      (loadLe64 (writePolyTag (Vector.replicate 16 0)
      (polyBlock h.1 h.2.1 h.2.2 (loadLe64 KS.toArray 0 &&& 0x0ffffffc0fffffff) (loadLe64 KS.toArray 8 &&& 0x0ffffffc0ffffffc)
        ((loadLe64 KS.toArray 8 &&& (0x0ffffffc0ffffffc : UInt64)) + ((loadLe64 KS.toArray 8 &&& (0x0ffffffc0ffffffc : UInt64)) >>> (2 : UInt64)))
        (UInt64.ofNat aad.size) (UInt64.ofNat n)).1
      (polyBlock h.1 h.2.1 h.2.2 (loadLe64 KS.toArray 0 &&& 0x0ffffffc0fffffff) (loadLe64 KS.toArray 8 &&& 0x0ffffffc0ffffffc)
        ((loadLe64 KS.toArray 8 &&& (0x0ffffffc0ffffffc : UInt64)) + ((loadLe64 KS.toArray 8 &&& (0x0ffffffc0ffffffc : UInt64)) >>> (2 : UInt64)))
        (UInt64.ofNat aad.size) (UInt64.ofNat n)).2.1
      (polyBlock h.1 h.2.1 h.2.2 (loadLe64 KS.toArray 0 &&& 0x0ffffffc0fffffff) (loadLe64 KS.toArray 8 &&& 0x0ffffffc0ffffffc)
        ((loadLe64 KS.toArray 8 &&& (0x0ffffffc0ffffffc : UInt64)) + ((loadLe64 KS.toArray 8 &&& (0x0ffffffc0ffffffc : UInt64)) >>> (2 : UInt64)))
        (UInt64.ofNat aad.size) (UInt64.ofNat n)).2.2
      (loadLe64 KS.toArray 16) (loadLe64 KS.toArray 24)).toArray 8)) =
    Rfc8439.poly1305Mac (Rfc8439.polyKey key nonce) (Rfc8439.macData aad C) := by
  subst hn
  rw [mac_eq KS.toArray (Rfc8439.polyKey key nonce) hk32 aad C haad hC h (Vector.replicate 16 0) hh, tag_copy]

end AE
end ChaChaPoly

namespace ChaChaPoly
namespace AE
open P1305 CC Bytes
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

/-- One Poly1305 pass over a whole chunk `D` (of `16 m` bytes) whose bytes are `C`'s from `16 n` on:
the fold over `C` advances by `m` blocks. -/
theorem poly_chunk (r0 r1 : UInt64) (R : Nat) (hR : r0.toNat + 2^64 * r1.toNat = R) (hcl : Clamped r0 r1)
    (a0 : Nat) (C D : Array UInt8) (h : UInt64 × UInt64 × UInt64) (n m : Nat) (hD : D.size = 16 * m)
    (hDs : D.size < 2^64)
    (hacc : Acc h (polyFold R a0 C n))
    (hb : ∀ k, k < 16 * m → D.getD k 0 = C.getD (16 * n + k) 0) :
    Acc (polyFull h.1 h.2.1 h.2.2 r0 r1 (r1 + (r1 >>> 2)) D) (polyFold R a0 C (n + m)) := by
  have hpf := polyFull_spec h _ r0 r1 D hacc hcl hDs
  rw [hR, hD, show 16 * m / 16 = m by omega, polyFold_append R _ C D n m (fun i hi => by
    rw [blk_piece D C (16 * n) i (by omega) (fun k hk => by rw [hb _ (by omega), Nat.add_assoc])]
    rw [show 16 * n / 16 + i = n + i by omega])] at hpf
  exact hpf

end AE
end ChaChaPoly
