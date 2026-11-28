import AeadCommon

/-! # `chacha20poly1305_open` against RFC 8439 §2.8 -/

namespace ChaChaPoly
namespace AE
open P1305 CC Bytes
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

/-- **`chacha20poly1305_open` is RFC 8439's AEAD decryption.** For every input with the
precondition (`pt.len == ct.len`, `ct.len <= (2^32 - 1) * 64`): if the received tag is the
Poly1305 tag of `macData aad ct` under the one-time key, the result is `(true, ChaCha20(ct))`
(counter 1); otherwise `(false, pt)` with the output buffer untouched. -/
theorem open_spec (pt0 : Array UInt8) (tag : Vector UInt8 16) (key : Vector UInt8 32) (nonce : Vector UInt8 12) (aad ct : Array UInt8)
    (hsz : pt0.size = ct.size) (hct : ct.size ≤ 4294967295 * 64) (haad : aad.size < 2^64) :
    chacha20poly1305_open pt0 tag key nonce aad ct =
      .ok (if Rfc8439.poly1305Mac (Rfc8439.polyKey key nonce) (Rfc8439.macData aad ct) = tag
        then (true, Rfc8439.encrypt key 1 nonce ct) else (false, pt0)) := by
  have hct' : ct.size < 2^64 := by omega
  unfold chacha20poly1305_open
  have c1 : (UInt64.ofNat pt0.size == UInt64.ofNat ct.size) = true := by rw [hsz]; exact beq_self_eq_true _
  have c2 : decide (UInt64.ofNat ct.size ≤ 4294967295 * 64) = true := by
    rw [decide_eq_true_iff, UInt64.le_iff_toNat_le, ofNat_toNat64 _ hct']; simp; omega
  simp only [chkReq, forIn_r64, Range64.forIn_eq, c1, c2, ite_true, except_ok_bind]
  have hk32 := ks_polyKey key nonce (chacha2s (Vector.replicate 256 0) (chachaState key nonce))
    (fun k hk => chacha2s_spec _ _ k (by omega))
  generalize chacha2s (Vector.replicate 256 0) (chachaState key nonce) = KS at *
  obtain ⟨A, hA, hAacc⟩ := polyPadded_spec ((0 : UInt64), (0 : UInt64), (0 : UInt64)) 0
    (loadLe64 KS.toArray 0 &&& 0x0ffffffc0fffffff) (loadLe64 KS.toArray 8 &&& 0x0ffffffc0ffffffc) aad
    ⟨by decide, rfl⟩ (clamped _ _) haad
  simp only at hA
  rw [hA, except_ok_bind]
  obtain ⟨C, hC, hCacc⟩ := polyPadded_spec A _
    (loadLe64 KS.toArray 0 &&& 0x0ffffffc0fffffff) (loadLe64 KS.toArray 8 &&& 0x0ffffffc0ffffffc) ct
    hAacc (clamped _ _) hct'
  rw [hC, except_ok_bind]
  rw [mac_eq KS.toArray (Rfc8439.polyKey key nonce) hk32 aad ct haad hct' C (Vector.replicate 16 0) hCacc, tag_diff]
  generalize Rfc8439.poly1305Mac (Rfc8439.polyKey key nonce) (Rfc8439.macData aad ct) = T
  by_cases hT : T = tag
  · subst hT
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, ite_true]
    have hB : (UInt64.ofNat ct.size / 256 * 256).toNat = ct.size / 256 * 256 := by
      rw [UInt64.toNat_mul, UInt64.toNat_div, ofNat_toNat64 _ hct']; simp; omega
    have hsz1 : (asub pt0 0 (ct.size / 256 * 256)).size = ct.size / 256 * 256 := size_asub _ _ _ (by omega)
    have hsz2 : (asub ct 0 (ct.size / 256 * 256)).size = ct.size / 256 * 256 := size_asub _ _ _ (by omega)
    rw [hB, chkRange_ok _ _ _ (by omega), except_ok_bind, chkRange_ok _ _ _ (by omega), except_ok_bind, hsz1, hsz2]
    simp only [chkTrue, beq_self_eq_true, ite_true, except_ok_bind, UInt64.toNat_zero, Nat.sub_zero,
      ofNat_toNat64 _ (show ct.size / 256 * 256 / 256 < 2^64 by omega)]
    generalize hst : chachaState key nonce = st
    rw [loopNat_except_ok (fun j b => asplice b 0 (asplice (asub b 0 (ct.size / 256 * 256)) ((UInt64.ofNat j).toNat * 256)
      (getOk (chacha4 (toVec 256 (asub (asub b 0 (ct.size / 256 * 256)) ((UInt64.ofNat j).toNat * 256) 256))
        (toVec 256 (asub (asub ct 0 (ct.size / 256 * 256)) ((UInt64.ofNat j).toNat * 256) 256)) st
        (1 + 4 * (UInt64.ofNat j).toUInt32))).toArray))]
    rotate_left
    · intro j b _ _
      obtain ⟨o, ho, -⟩ := chacha4_spec (toVec 256 (asub (asub b 0 (ct.size / 256 * 256)) ((UInt64.ofNat j).toNat * 256) 256))
        (toVec 256 (asub (asub ct 0 (ct.size / 256 * 256)) ((UInt64.ofNat j).toNat * 256) 256)) st (1 + 4 * (UInt64.ofNat j).toUInt32)
      rw [bind_ok _ o ho]; rfl
    rw [except_ok_bind]
    -- the 256-byte chunks
    have hinv := foldNat_induct0 (fun j (b : Array UInt8) => b.size = ct.size ∧
        ∀ k, k < 256 * j → b.getD k 0 = ct.getD k 0 ^^^ ksByte st 1 k) (fun j b => asplice b 0 (asplice (asub b 0 (ct.size / 256 * 256)) ((UInt64.ofNat j).toNat * 256)
      (getOk (chacha4 (toVec 256 (asub (asub b 0 (ct.size / 256 * 256)) ((UInt64.ofNat j).toNat * 256) 256))
        (toVec 256 (asub (asub ct 0 (ct.size / 256 * 256)) ((UInt64.ofNat j).toNat * 256) 256)) st
        (1 + 4 * (UInt64.ofNat j).toUInt32))).toArray)) (ct.size / 256 * 256 / 256) pt0 ⟨hsz, by intro k hk; omega⟩ (by
        intro j b hj ⟨hbs, hbk⟩
        obtain ⟨o, ho, hob⟩ := chacha4_spec (toVec 256 (asub (asub b 0 (ct.size / 256 * 256)) ((UInt64.ofNat j).toNat * 256) 256))
          (toVec 256 (asub (asub ct 0 (ct.size / 256 * 256)) ((UInt64.ofNat j).toNat * 256) 256)) st (1 + 4 * (UInt64.ofNat j).toUInt32)
        rw [getOk_ok _ o ho]
        rw [ofNat_toNat64 _ (by omega)] at hob ⊢
        refine ⟨by rw [size_write_chunk, hbs], ?_⟩
        intro k hk
        rw [write_chunk b o.toArray 0 (ct.size / 256 * 256) j 256 k (by simp) (by omega) (by omega)]
        by_cases hk2 : 0 + j * 256 ≤ k ∧ k < 0 + j * 256 + 256
        · rw [ite_cond_eq_true _ _ (by simp; omega), hob _ (by omega),
            read_chunk ct 0 (ct.size / 256 * 256) j 256 _ (by omega) (by omega) (by omega),
            ctr_chunk _ (by omega), ksByte_shift _ _ _ _ (by omega),
            show 0 + j * 256 + (k - (0 + j * 256)) = k by omega, show 256 * j + (k - (0 + j * 256)) = k by omega]
        · rw [ite_cond_eq_false _ _ (by simp; omega)]
          exact hbk k (by omega))
    generalize (foldNat 0 (ct.size / 256 * 256 / 256) pt0 fun j b => asplice b 0 (asplice (asub b 0 (ct.size / 256 * 256)) ((UInt64.ofNat j).toNat * 256)
      (getOk (chacha4 (toVec 256 (asub (asub b 0 (ct.size / 256 * 256)) ((UInt64.ofNat j).toNat * 256) 256))
        (toVec 256 (asub (asub ct 0 (ct.size / 256 * 256)) ((UInt64.ofNat j).toNat * 256) 256)) st
        (1 + 4 * (UInt64.ofNat j).toUInt32))).toArray)) = S at hinv ⊢
    obtain ⟨hSs, hSb⟩ := hinv
    rw [subC_ok _ _ (by rw [hB, ofNat_toNat64 _ hct']; omega), except_ok_bind]
    have hT : (UInt64.ofNat ct.size - UInt64.ofNat ct.size / 256 * 256).toNat = ct.size - ct.size / 256 * 256 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hB, ofNat_toNat64 _ hct']; omega), hB, ofNat_toNat64 _ hct']
    by_cases ht : ct.size % 256 = 0
    · have : (UInt64.ofNat ct.size - UInt64.ofNat ct.size / 256 * 256 != 0) = false := by
        rw [bne_eq_false_iff_eq, ← UInt64.toNat_inj, hT]; simp; omega
      rw [this]
      simp only [Bool.false_eq_true, ite_false]
      congr 2
      exact eq_encrypt key nonce 1 ct S hSs (fun k hk => by rw [hst]; exact hSb k (by omega))
    · have : (UInt64.ofNat ct.size - UInt64.ofNat ct.size / 256 * 256 != 0) = true := by
        rw [bne_iff_ne, ne_eq, ← UInt64.toNat_inj, hT]; simp; omega
      rw [this]
      simp only [ite_true]
      have hc : (UInt64.ofNat ct.size / 256 * 256 / 64).toUInt32 = (ct.size / 256 * 256 / 64).toUInt32 := by
        apply UInt32.toNat_inj.mp
        rw [UInt64.toNat_toUInt32, UInt64.toNat_div, hB, Nat.toUInt32_eq, UInt32.toNat_ofNat']; simp
      rw [hc]
      obtain ⟨K2, hK2, hK2b⟩ := chacha4Ks_spec KS st (1 + (ct.size / 256 * 256 / 64).toUInt32)
      rw [hK2, except_ok_bind, hT, chkRange_ok _ _ _ (by omega), except_ok_bind, chkRange_ok _ _ _ (by omega), except_ok_bind]
      obtain ⟨X, hX, hXs, hXb⟩ := xorPart_spec (asub S (ct.size / 256 * 256) (ct.size - ct.size / 256 * 256))
        (asub ct (ct.size / 256 * 256) (ct.size - ct.size / 256 * 256)) K2 0
        (by rw [size_asub _ _ _ (by omega), size_asub _ _ _ (by omega)])
        (by rw [size_asub _ _ _ (by omega)]; simp; omega)
      rw [hX, except_ok_bind]
      rw [size_asub _ _ _ (by omega)] at hXs hXb
      congr 2
      apply eq_encrypt key nonce 1 ct _ (by rw [size_asplice, hSs])
      intro k hk
      rw [hst, getD_asplice]
      by_cases hk2 : k < ct.size / 256 * 256
      · rw [ite_cond_eq_false _ _ (by simp; omega)]; exact hSb k (by omega)
      · rw [ite_cond_eq_true _ _ (by simp; omega), hXb _ (by omega), getD_asub, ite_cond_eq_true _ _ (by simp; omega),
          UInt64.toNat_zero, Nat.zero_add, hK2b _ (by omega), ksByte_shift _ _ _ _ (by omega),
          show ct.size / 256 * 256 + (k - ct.size / 256 * 256) = k by omega]
  · simp only [ne_eq, Ne.symm hT, not_false_eq_true, decide_true, ite_true, hT, ite_false]
    rfl

/-- The same, in terms of `Rfc8439.aeadDecrypt`. -/
theorem open_eq_aeadDecrypt (pt0 : Array UInt8) (tag : Vector UInt8 16) (key : Vector UInt8 32)
    (nonce : Vector UInt8 12) (aad ct : Array UInt8)
    (hsz : pt0.size = ct.size) (hct : ct.size ≤ 4294967295 * 64) (haad : aad.size < 2^64) :
    chacha20poly1305_open pt0 tag key nonce aad ct =
      .ok (match Rfc8439.aeadDecrypt key nonce aad ct tag with
        | some pt => (true, pt)
        | none => (false, pt0)) := by
  rw [open_spec pt0 tag key nonce aad ct hsz hct haad, Rfc8439.aeadDecrypt]
  split <;> rfl

end AE
end ChaChaPoly
