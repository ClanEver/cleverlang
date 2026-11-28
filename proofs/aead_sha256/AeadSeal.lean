import AeadSealLemmas

/-!
# `chacha20poly1305_seal` against RFC 8439 §2.8

The production `seal` takes one of two key-stream paths (two scalar blocks for at most 64 bytes,
otherwise four vector blocks), writes the first `min(n, 192)` bytes, and for longer messages runs
576-byte chunks (`chacha9p`: nine blocks, Poly1305 of the previous chunk interleaved, one chunk
behind through `cb`), then 256-byte chunks (`chacha4` + Poly1305), then the tail (`chacha4Ks` +
`xorPart` + zero-padded Poly1305). `seal_spec` follows every path: the loop invariants say which
prefix of the output is final and how many 16-byte blocks of the final ciphertext the Poly1305
accumulator has absorbed.
-/

namespace ChaChaPoly
namespace AE
open P1305 CC Bytes
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

theorem arr_eq_of_getD (a b : Array UInt8) (hs : a.size = b.size) (h : ∀ k, k < a.size → a.getD k 0 = b.getD k 0) :
    a = b := by
  apply Array.ext hs
  intro i h1 h2
  have := h i h1
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2,
    Option.getD_some] at this
  exact this

def yieldOf {β : Type} [Inhabited β] (r : Except Trap (ForInStep β)) : β :=
  match r with
  | .ok (.yield x) => x
  | _ => default

theorem loopNat_except_ok' {β : Type} [Inhabited β] (f : Nat → β → Except Trap (ForInStep β)) (n i : Nat) (b : β)
    (h : ∀ j s, i ≤ j → j < i + n → ∃ x, f j s = .ok (.yield x)) :
    loopNat i n b f = .ok (foldNat i n b (fun j s => yieldOf (f j s))) := by
  apply loopNat_except_ok
  intro j s h1 h2
  obtain ⟨x, hx⟩ := h j s h1 h2
  rw [hx]; rfl

theorem ctr9 (j : Nat) (hj : j < 2^64) :
    (4 : UInt32) + 9 * (UInt64.ofNat j).toUInt32 = 1 + ((192 + 576 * j) / 64).toUInt32 := by
  rw [toUInt32_ofNat64 _ hj, show (192 + 576 * j) / 64 = 3 + 9 * j by omega, Nat.toUInt32_eq, Nat.toUInt32_eq,
    UInt32.ofNat_add, UInt32.ofNat_mul, ← UInt32.add_assoc]
  rfl

theorem ite_cases {X Y : Type} (c : Prop) [Decidable c] (f : X → Except Trap Y) (A B : X)
    (rhs : Except Trap Y) (P : X → Prop) (hA : c → P A) (hB : ¬ c → P B)
    (hf : ∀ x, P x → f x = rhs) : (if c then f A else f B) = rhs := by
  split
  · exact hf A (hA (by assumption))
  · exact hf B (hB (by assumption))

theorem ctr4 (big j : Nat) (B64 : UInt64) (hB : B64.toNat = big) (hj : j < 2^64) (h64 : big % 64 = 0) :
    (4 : UInt32) + (B64 / 64).toUInt32 + 4 * (UInt64.ofNat j).toUInt32 = 1 + ((192 + big + 256 * j) / 64).toUInt32 := by
  have e : (B64 / 64).toUInt32 = (big / 64).toUInt32 := by
    apply UInt32.toNat_inj.mp
    rw [UInt64.toNat_toUInt32, UInt64.toNat_div, hB, Nat.toUInt32_eq, UInt32.toNat_ofNat']; simp
  rw [e, toUInt32_ofNat64 _ hj, show (192 + big + 256 * j) / 64 = 3 + big / 64 + 4 * j by omega,
    Nat.toUInt32_eq, Nat.toUInt32_eq, Nat.toUInt32_eq, UInt32.ofNat_add, UInt32.ofNat_add, UInt32.ofNat_mul,
    ← UInt32.add_assoc, ← UInt32.add_assoc]
  rfl

theorem addC_ok (a b : UInt64) (h : a.toNat + b.toNat < 2^64) : U64.addC a b = .ok (a + b) := by
  simp only [U64.addC, BitVec.uaddOverflow, UInt64.toNat_toBitVec]
  rw [ite_cond_eq_false _ _ (by simp; omega)]

theorem ite_bind_cases {X Y : Type} (c : Prop) [Decidable c] (A : X) (B : Except Trap X) (f : X → Except Trap Y)
    (rhs : Except Trap Y) (P : X → Prop) (hA : c → P A) (hB : ¬ c → ∃ b, B = .ok b ∧ P b)
    (hf : ∀ x, P x → f x = rhs) : (if c then f A else B >>= f) = rhs := by
  split
  · exact hf A (hA (by assumption))
  · obtain ⟨b, hb, hP⟩ := hB (by assumption)
    rw [hb]; exact hf b hP

set_option maxHeartbeats 20000000 in
/-- **`chacha20poly1305_seal` is RFC 8439's AEAD encryption**, for every key, nonce, aad and
plaintext below 2^64 bytes (with the precondition `ct.len == pt.len`): the output buffer becomes
the ChaCha20 ciphertext (counter 1) and the tag the Poly1305 tag of `macData aad ct` under the
one-time key. It never traps. -/
theorem seal_spec (ct0 : Array UInt8) (tag0 : Vector UInt8 16) (key : Vector UInt8 32) (nonce : Vector UInt8 12) (aad pt : Array UInt8)
    (hsz : ct0.size = pt.size) (hpt : pt.size < 2^64) (haad : aad.size < 2^64) :
    chacha20poly1305_seal ct0 tag0 key nonce aad pt = .ok (Rfc8439.aeadEncrypt key nonce aad pt) := by
  unfold chacha20poly1305_seal
  have c1 : (UInt64.ofNat ct0.size == UInt64.ofNat pt.size) = true := by rw [hsz]; exact beq_self_eq_true _
  simp only [chkReq, c1, ite_true, except_ok_bind]
  generalize hst : chachaState key nonce = st
  generalize hA : chacha2s (Vector.replicate 256 0) st = A
  refine ite_bind_cases _ A (chacha4Ks (Vector.replicate 256 0) st 0) _ _
    (fun KS => (∀ k, k < 128 → KS.toArray.getD k 0 = ksByte st 0 k) ∧
      (pt.size > 64 → ∀ k, k < 256 → KS.toArray.getD k 0 = ksByte st 0 k)) ?_ ?_ ?_
  · intro hc
    refine ⟨fun k hk => by rw [← hA]; exact chacha2s_spec _ _ k hk, fun h => ?_⟩
    simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le, ofNat_toNat64 _ hpt] at hc
    simp at hc; omega
  · intro _
    obtain ⟨K2, hK2, hK2b⟩ := chacha4Ks_spec (Vector.replicate 256 0) st 0
    exact ⟨K2, hK2, fun k _ => hK2b k (by omega), fun _ => hK2b⟩
  intro KS ⟨hKS1, hKS2⟩
  have hk32 := ks_polyKey key nonce KS (fun k hk => by rw [hst]; exact hKS1 k (by omega))
  -- the ciphertext: C[k] = pt[k] xor key stream from block 1
  have hCsz : (Rfc8439.encrypt key 1 nonce pt).size = pt.size := by simp [Rfc8439.encrypt]
  have hC : ∀ k, (Rfc8439.encrypt key 1 nonce pt).getD k 0 =
      if k < pt.size then pt.getD k 0 ^^^ ksByte st 1 k else 0 := by
    intro k
    split
    · rename_i hk
      rw [← hst, ksByte_eq]
      simp [Rfc8439.encrypt, Array.getD_eq_getD_getElem?, hk]
    · rename_i hk
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [hCsz]; omega)]; rfl
  unfold Rfc8439.aeadEncrypt
  generalize Rfc8439.encrypt key 1 nonce pt = C at hCsz hC ⊢
  -- Poly1305 over the aad
  obtain ⟨A, hA, hAacc⟩ := polyPadded_spec ((0 : UInt64), (0 : UInt64), (0 : UInt64)) 0
    (loadLe64 KS.toArray 0 &&& 0x0ffffffc0fffffff) (loadLe64 KS.toArray 8 &&& 0x0ffffffc0ffffffc) aad
    ⟨by decide, rfl⟩ (clamped _ _) haad
  simp only at hA
  rw [hA, except_ok_bind]
  -- the first min(n, 192) bytes, from blocks 1..3
  have hhead : (if decide (UInt64.ofNat pt.size < 192) = true then UInt64.ofNat pt.size else 192).toNat =
      min pt.size 192 := by
    split
    · rename_i h; simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, ofNat_toNat64 _ hpt, UInt64.reduceToNat] at h
      rw [ofNat_toNat64 _ hpt]; omega
    · rename_i h; simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, ofNat_toNat64 _ hpt, UInt64.reduceToNat] at h
      simp only [UInt64.reduceToNat]; omega
  rw [hhead, chkRange_ok _ _ _ (by omega), except_ok_bind, chkRange_ok _ _ _ (by omega), except_ok_bind]
  obtain ⟨X, hX, hXs, hXb⟩ := xorPart_spec (asub ct0 0 (min pt.size 192)) (asub pt 0 (min pt.size 192)) KS 64
    (by rw [size_asub _ _ _ (by omega), size_asub _ _ _ (by omega)])
    (by rw [size_asub _ _ _ (by omega)]; simp; omega)
  rw [hX, except_ok_bind]
  rw [size_asub _ _ _ (by omega)] at hXs hXb
  have hct1 : (asplice ct0 0 X).size = pt.size := by rw [size_asplice, hsz]
  have hct1b : ∀ k, k < min pt.size 192 → (asplice ct0 0 X).getD k 0 = C.getD k 0 := by
    intro k hk
    rw [getD_asplice, ite_cond_eq_true _ _ (by simp; omega), hXb _ (by omega), getD_asub,
      ite_cond_eq_true _ _ (by simp; omega), hC, ite_cond_eq_true _ _ (by simp; omega)]
    simp only [UInt64.reduceToNat, Nat.zero_add, Nat.sub_zero]
    rw [show (64 + k) = 64 + k from rfl]
    by_cases h64 : pt.size ≤ 64
    · rw [hKS1 _ (by omega), ← ksByte_shift st 0 64 k (by decide)]; rfl
    · rw [hKS2 (by omega) _ (by omega), ← ksByte_shift st 0 64 k (by decide)]; rfl
  generalize asplice ct0 0 X = ct1 at hct1 hct1b ⊢
  -- R, the clamped r as a number; a, the accumulator after the aad
  generalize hR : (loadLe64 KS.toArray 0 &&& 0x0ffffffc0fffffff).toNat + 2^64 * (loadLe64 KS.toArray 8 &&& 0x0ffffffc0ffffffc).toNat = R at hAacc
  by_cases hbig : pt.size ≤ 192
  · -- short messages: everything is the head
    have hgt : decide (UInt64.ofNat pt.size > 192) = false := by
      simp only [decide_eq_false_iff_not, GT.gt, UInt64.lt_iff_toNat_lt, ofNat_toNat64 _ hpt, UInt64.reduceToNat]; omega
    rw [hgt]
    simp only [Bool.false_eq_true, ite_false]
    have e1 : ct1 = C := arr_eq_of_getD _ _ (by rw [hct1, hCsz]) (fun k hk => hct1b k (by omega))
    subst e1
    obtain ⟨H, hH, hHacc⟩ := polyPadded_spec A _
      (loadLe64 KS.toArray 0 &&& 0x0ffffffc0fffffff) (loadLe64 KS.toArray 8 &&& 0x0ffffffc0ffffffc) ct1
      hAacc (clamped _ _) (by omega)
    rw [hH, except_ok_bind]
    rw [tag_part KS key nonce hk32 aad ct1 pt.size hct1 haad (by omega) H tag0 (by rw [hR] at hHacc ⊢; exact hHacc)]
    rfl
  · have hgt : decide (UInt64.ofNat pt.size > 192) = true := by
      simp only [decide_eq_true_eq, GT.gt, UInt64.lt_iff_toNat_lt, ofNat_toNat64 _ hpt, UInt64.reduceToNat]; omega
    rw [hgt]
    simp only [ite_true]
    rw [chkRange_ok _ _ _ (by omega), except_ok_bind,
      subC_ok _ _ (by rw [ofNat_toNat64 _ hpt]; simp; omega), except_ok_bind]
    have hr64 : (UInt64.ofNat pt.size - 192).toNat = pt.size - 192 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, ofNat_toNat64 _ hpt]; simp; omega),
        ofNat_toNat64 _ hpt]; rfl
    generalize UInt64.ofNat pt.size - 192 = r64 at hr64 ⊢
    have hB64 : (r64 / 576 * 576).toNat = (pt.size - 192) / 576 * 576 := by
      rw [UInt64.toNat_mul, UInt64.toNat_div, hr64]; simp; omega
    generalize r64 / 576 * 576 = B64 at hB64 ⊢
    generalize hbig : (pt.size - 192) / 576 * 576 = big at hB64
    rw [hB64, chkRange_ok _ _ _ (by omega), except_ok_bind, chkRange_ok _ _ _ (by omega), except_ok_bind,
      size_asub _ _ _ (by omega), size_asub _ _ _ (by omega)]
    simp only [chkTrue, beq_self_eq_true, ite_true, except_ok_bind, forIn_r64, Range64.forIn_eq,
      UInt64.toNat_zero, Nat.sub_zero, ofNat_toNat64 _ (show big / 576 < 2^64 by omega)]
    -- Poly1305 over the first 192 bytes of the ciphertext
    have h192 := polyFull_spec A _ (loadLe64 KS.toArray 0 &&& 0x0ffffffc0fffffff)
      (loadLe64 KS.toArray 8 &&& 0x0ffffffc0ffffffc) (asub ct1 0 192) hAacc (clamped _ _)
      (by rw [size_asub _ _ _ (by omega)]; omega)
    rw [hR, size_asub _ _ _ (by omega), polyFold_congr R _ _ C _ (fun j hj => by
      unfold blk; apply leN_congr; intro k hk
      rw [getD_asub, ite_cond_eq_true _ _ (by simp; omega), Nat.zero_add, hct1b _ (by omega)])] at h192
    -- the 576-byte chunks: ciphertext, and Poly1305 one chunk behind (cb)
    rw [loopNat_except_ok' _ _ _ _ (fun j b _ _ => by
      obtain ⟨o, ho, -⟩ := chacha9p_spec (toVec 576 (asub (asub b.1 192 big) ((UInt64.ofNat j).toNat * 576) 576)) b.2.2.2.2 (toVec 576 (asub (asub pt 192 big) ((UInt64.ofNat j).toNat * 576) 576)) st (4 + 9 * (UInt64.ofNat j).toUInt32) (UInt64.ofNat j == 0) b.2.1 b.2.2.1 b.2.2.2.1 (loadLe64 KS.toArray 0 &&& (1152921487695413247 : UInt64)) (loadLe64 KS.toArray 8 &&& (1152921487695413244 : UInt64)) ((loadLe64 KS.toArray 8 &&& (1152921487695413244 : UInt64)) + (loadLe64 KS.toArray 8 &&& (1152921487695413244 : UInt64)) >>> (2 : UInt64))
      exact ⟨_, by rw [bind_ok _ _ ho]; rfl⟩)]
    rw [except_ok_bind]
    generalize hS : foldNat 0 (big / 576) _ _ = S
    have hinv : S.1.size = pt.size ∧ (∀ k, k < 192 + 576 * (big / 576) → S.1.getD k 0 = C.getD k 0) ∧
        Acc (S.2.1, S.2.2.1, S.2.2.2.1) (polyFold R (polyFold R 0 aad (nb aad.size)) C (12 + 36 * (big / 576 - 1))) ∧
        (1 ≤ big / 576 → ∀ k, k < 576 → S.2.2.2.2.toArray.getD k 0 = C.getD (192 + 576 * (big / 576 - 1) + k) 0) := by
      rw [← hS]
      refine foldNat_induct0 (fun j (b : Array UInt8 × UInt64 × UInt64 × UInt64 × Vector UInt8 576) =>
        b.1.size = pt.size ∧ (∀ k, k < 192 + 576 * j → b.1.getD k 0 = C.getD k 0) ∧
        Acc (b.2.1, b.2.2.1, b.2.2.2.1) (polyFold R (polyFold R 0 aad (nb aad.size)) C (12 + 36 * (j - 1))) ∧
        (1 ≤ j → ∀ k, k < 576 → b.2.2.2.2.toArray.getD k 0 = C.getD (192 + 576 * (j - 1) + k) 0))
        _ _ _ ⟨hct1, fun k hk => hct1b k (by omega), by simp only [prod3_eta, Nat.zero_sub, Nat.mul_zero, Nat.add_zero]; exact h192, fun h => by omega⟩ ?_
      intro j b hj ⟨hbs, hbk, hbacc, hbcb⟩
      obtain ⟨o, ho, hob⟩ := chacha9p_spec (toVec 576 (asub (asub b.1 192 big) ((UInt64.ofNat j).toNat * 576) 576)) b.2.2.2.2 (toVec 576 (asub (asub pt 192 big) ((UInt64.ofNat j).toNat * 576) 576)) st (4 + 9 * (UInt64.ofNat j).toUInt32) (UInt64.ofNat j == 0) b.2.1 b.2.2.1 b.2.2.2.1 (loadLe64 KS.toArray 0 &&& (1152921487695413247 : UInt64)) (loadLe64 KS.toArray 8 &&& (1152921487695413244 : UInt64)) ((loadLe64 KS.toArray 8 &&& (1152921487695413244 : UInt64)) + (loadLe64 KS.toArray 8 &&& (1152921487695413244 : UInt64)) >>> (2 : UInt64))
      rw [ho, except_ok_bind]
      simp only [yieldOf, except_pure_ok]
      rw [ofNat_toNat64 _ (by omega)] at hob ⊢
      refine ⟨by rw [size_write_chunk, hbs], ?_, ?_, ?_⟩
      · intro k hk
        rw [write_chunk b.1 o.toArray 192 big j 576 k (by simp) (by omega) (by omega)]
        by_cases hk2 : 192 + j * 576 ≤ k ∧ k < 192 + j * 576 + 576
        · rw [ite_cond_eq_true _ _ (by simp; omega), hob _ (by omega),
            read_chunk pt 192 big j 576 _ (by omega) (by omega) (by omega), hC, ite_cond_eq_true _ _ (by simp; omega),
            ctr9 _ (by omega), ksByte_shift _ _ _ _ (by omega),
            show 192 + j * 576 + (k - (192 + j * 576)) = k by omega, show 192 + 576 * j + (k - (192 + j * 576)) = k by omega]
        · rw [ite_cond_eq_false _ _ (by simp; omega)]
          exact hbk k (by omega)
      · rcases Nat.eq_zero_or_pos j with hj0 | hj0
        · subst hj0
          simp only [show (UInt64.ofNat 0 == 0) = true from rfl, ite_true]
          exact hbacc
        · have hne : (UInt64.ofNat j == 0) = false := by
            rw [beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj, ofNat_toNat64 _ (by omega)]; simp; omega
          simp only [hne, Bool.false_eq_true, ite_false, prod3_eta]
          rw [show 12 + 36 * (j + 1 - 1) = (12 + 36 * (j - 1)) + 36 by omega]
          exact poly_chunk (loadLe64 KS.toArray 0 &&& (1152921487695413247 : UInt64)) (loadLe64 KS.toArray 8 &&& (1152921487695413244 : UInt64)) R hR (clamped _ _) _ C b.2.2.2.2.toArray (b.2.1, b.2.2.1, b.2.2.2.1)
            (12 + 36 * (j - 1)) 36 (by simp) (by simp) hbacc (fun k hk => by
              rw [hbcb (by omega) k (by omega), show 192 + 576 * (j - 1) + k = 16 * (12 + 36 * (j - 1)) + k by omega])
      · intro _ k hk
        rw [show 192 + 576 * (j + 1 - 1) + k = 192 + j * 576 + k by omega,
          hob _ hk, read_chunk pt 192 big j 576 _ hk (by omega) (by omega), hC, ite_cond_eq_true _ _ (by simp; omega),
          ctr9 _ (by omega), ksByte_shift _ _ _ _ (by omega), show 192 + 576 * j + k = 192 + j * 576 + k by omega]
    obtain ⟨hSs, hSb, hSacc, hScb⟩ := hinv
    generalize hIA : (S.1, (polyFull S.2.1 S.2.2.1 S.2.2.2.1 (loadLe64 KS.toArray 0 &&& (1152921487695413247 : UInt64)) (loadLe64 KS.toArray 8 &&& (1152921487695413244 : UInt64)) ((loadLe64 KS.toArray 8 &&& (1152921487695413244 : UInt64)) + (loadLe64 KS.toArray 8 &&& (1152921487695413244 : UInt64)) >>> (2 : UInt64)) S.2.2.2.2.toArray).1,
      (polyFull S.2.1 S.2.2.1 S.2.2.2.1 (loadLe64 KS.toArray 0 &&& (1152921487695413247 : UInt64)) (loadLe64 KS.toArray 8 &&& (1152921487695413244 : UInt64)) ((loadLe64 KS.toArray 8 &&& (1152921487695413244 : UInt64)) + (loadLe64 KS.toArray 8 &&& (1152921487695413244 : UInt64)) >>> (2 : UInt64)) S.2.2.2.2.toArray).2.1,
      (polyFull S.2.1 S.2.2.1 S.2.2.2.1 (loadLe64 KS.toArray 0 &&& (1152921487695413247 : UInt64)) (loadLe64 KS.toArray 8 &&& (1152921487695413244 : UInt64)) ((loadLe64 KS.toArray 8 &&& (1152921487695413244 : UInt64)) + (loadLe64 KS.toArray 8 &&& (1152921487695413244 : UInt64)) >>> (2 : UInt64)) S.2.2.2.2.toArray).2.2) = IA
    generalize hIB : (S.1, S.2.1, S.2.2.1, S.2.2.2.1) = IB
    have hbig576 : big % 576 = 0 := by omega
    split
    focus
      rename_i hc
      have hq : 1 ≤ big / 576 := by
        simp only [decide_eq_true_eq, GT.gt, UInt64.lt_iff_toNat_lt, hB64, UInt64.reduceToNat] at hc; omega
      have hP : IA.1 = S.1 ∧ Acc (IA.2.1, IA.2.2.1, IA.2.2.2)
          (polyFold R (polyFold R 0 aad (nb aad.size)) C (12 + big / 16)) := by
        rw [← hIA]
        refine ⟨rfl, ?_⟩
        simp only [prod3_eta]
        rw [show 12 + big / 16 = (12 + 36 * (big / 576 - 1)) + 36 by omega]
        exact poly_chunk (loadLe64 KS.toArray 0 &&& (1152921487695413247 : UInt64)) (loadLe64 KS.toArray 8 &&& (1152921487695413244 : UInt64)) R hR (clamped _ _) _ C S.2.2.2.2.toArray (S.2.1, S.2.2.1, S.2.2.2.1)
          (12 + 36 * (big / 576 - 1)) 36 (by simp) (by simp) hSacc (fun k hk => by
            rw [hScb hq k (by omega), show 192 + 576 * (big / 576 - 1) + k = 16 * (12 + 36 * (big / 576 - 1)) + k by omega])
      clear hIA hIB hc
      revert hP; generalize IA = I; intro hP
    rotate_left
    focus
      rename_i hc
      have hq : big = 0 := by
        simp only [decide_eq_true_eq, GT.gt, UInt64.lt_iff_toNat_lt, hB64, UInt64.reduceToNat] at hc; omega
      have hP : IB.1 = S.1 ∧ Acc (IB.2.1, IB.2.2.1, IB.2.2.2)
          (polyFold R (polyFold R 0 aad (nb aad.size)) C (12 + big / 16)) := by
        rw [← hIB]
        refine ⟨rfl, ?_⟩
        rw [hq]; simpa [hq] using hSacc
      clear hIA hIB hc
      revert hP; generalize IB = I; intro hP
    rotate_left
    all_goals
      obtain ⟨hI1, hIacc⟩ := hP
      rw [subC_ok _ _ (by rw [hB64, hr64]; omega), except_ok_bind]
      have hrem : (r64 - B64).toNat = pt.size - 192 - big := by
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hB64, hr64]; omega), hB64, hr64]
      generalize r64 - B64 = M64 at hrem ⊢
      have hmid : (M64 / 256 * 256).toNat = ((pt.size - 192 - big) / 256 * 256) := by
        rw [UInt64.toNat_mul, UInt64.toNat_div, hrem]; simp; omega
      have h192B : (192 + B64).toNat = 192 + big := by rw [UInt64.toNat_add, hB64]; simp; omega
      rw [h192B, hmid, chkRange_ok _ _ _ (by omega), except_ok_bind, chkRange_ok _ _ _ (by omega), except_ok_bind,
        size_asub _ _ _ (by omega), size_asub _ _ _ (by omega)]
      simp only [beq_self_eq_true, ite_true, except_ok_bind, ofNat_toNat64 _ (show ((pt.size - 192 - big) / 256 * 256) / 256 < 2^64 by omega)]
      rw [loopNat_except_ok' _ _ _ _ (fun j b _ _ => by
        obtain ⟨o, ho, -⟩ := chacha4_spec (toVec 256 (asub (asub b.1 (192 + big) ((pt.size - 192 - big) / 256 * 256)) ((UInt64.ofNat j).toNat * 256) 256)) (toVec 256 (asub (asub pt (192 + big) ((pt.size - 192 - big) / 256 * 256)) ((UInt64.ofNat j).toNat * 256) 256)) st (4 + (B64 / 64).toUInt32 + 4 * (UInt64.ofNat j).toUInt32)
        exact ⟨_, by rw [bind_ok _ _ ho]; rfl⟩)]
      rw [except_ok_bind]
      generalize hT : foldNat 0 (((pt.size - 192 - big) / 256 * 256) / 256) _ _ = T
      have hTinv : T.1.size = pt.size ∧ (∀ k, k < 192 + big + 256 * (((pt.size - 192 - big) / 256 * 256) / 256) → T.1.getD k 0 = C.getD k 0) ∧
          Acc (T.2.1, T.2.2.1, T.2.2.2) (polyFold R (polyFold R 0 aad (nb aad.size)) C (12 + big / 16 + 16 * (((pt.size - 192 - big) / 256 * 256) / 256))) := by
        rw [← hT]
        refine foldNat_induct0 (fun j (b : Array UInt8 × UInt64 × UInt64 × UInt64) =>
          b.1.size = pt.size ∧ (∀ k, k < 192 + big + 256 * j → b.1.getD k 0 = C.getD k 0) ∧
          Acc (b.2.1, b.2.2.1, b.2.2.2) (polyFold R (polyFold R 0 aad (nb aad.size)) C (12 + big / 16 + 16 * j)))
          _ _ _ ⟨by rw [hI1, hSs], fun k hk => by rw [hI1]; exact hSb k (by omega), by simpa using hIacc⟩ ?_
        intro j b hj ⟨hbs, hbk, hbacc⟩
        obtain ⟨o, ho, hob⟩ := chacha4_spec (toVec 256 (asub (asub b.1 (192 + big) ((pt.size - 192 - big) / 256 * 256)) ((UInt64.ofNat j).toNat * 256) 256)) (toVec 256 (asub (asub pt (192 + big) ((pt.size - 192 - big) / 256 * 256)) ((UInt64.ofNat j).toNat * 256) 256)) st (4 + (B64 / 64).toUInt32 + 4 * (UInt64.ofNat j).toUInt32)
        rw [ho, except_ok_bind]
        simp only [yieldOf, except_pure_ok]
        rw [ofNat_toNat64 _ (by omega)] at hob ⊢
        refine ⟨by rw [size_write_chunk, hbs], ?_, ?_⟩
        · intro k hk
          rw [write_chunk b.1 o.toArray (192 + big) ((pt.size - 192 - big) / 256 * 256) j 256 k (by simp) (by omega) (by omega)]
          by_cases hk2 : 192 + big + j * 256 ≤ k ∧ k < 192 + big + j * 256 + 256
          · rw [ite_cond_eq_true _ _ (by simp; omega), hob _ (by omega),
              read_chunk pt (192 + big) ((pt.size - 192 - big) / 256 * 256) j 256 _ (by omega) (by omega) (by omega), hC,
              ite_cond_eq_true _ _ (by simp; omega), ctr4 big j B64 hB64 (by omega) (by omega),
              ksByte_shift _ _ _ _ (by omega),
              show 192 + big + j * 256 + (k - (192 + big + j * 256)) = k by omega,
              show 192 + big + 256 * j + (k - (192 + big + j * 256)) = k by omega]
          · rw [ite_cond_eq_false _ _ (by simp; omega)]
            exact hbk k (by omega)
        · rw [show 12 + big / 16 + 16 * (j + 1) = (12 + big / 16 + 16 * j) + 16 by omega]
          exact poly_chunk (loadLe64 KS.toArray 0 &&& (1152921487695413247 : UInt64)) (loadLe64 KS.toArray 8 &&& (1152921487695413244 : UInt64)) R hR (clamped _ _) _ C o.toArray (b.2.1, b.2.2.1, b.2.2.2)
            (12 + big / 16 + 16 * j) 16 (by simp) (by simp) hbacc (fun k hk => by
              rw [hob _ hk, read_chunk pt (192 + big) ((pt.size - 192 - big) / 256 * 256) j 256 _ hk (by omega) (by omega), hC,
                ite_cond_eq_true _ _ (by simp; omega), ctr4 big j B64 hB64 (by omega) (by omega),
                ksByte_shift _ _ _ _ (by omega),
                show 192 + big + j * 256 + k = 16 * (12 + big / 16 + 16 * j) + k by omega,
                show 192 + big + 256 * j + k = 16 * (12 + big / 16 + 16 * j) + k by omega])
      obtain ⟨hTs, hTb, hTacc⟩ := hTinv
      rw [subC_ok _ _ (by rw [hmid, hrem]; omega), except_ok_bind]
      have htail : (M64 - M64 / 256 * 256).toNat = pt.size - 192 - big - ((pt.size - 192 - big) / 256 * 256) := by
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hmid, hrem]; omega), hmid, hrem]
      generalize hoff : 192 + big + ((pt.size - 192 - big) / 256 * 256) = off
      have hoff16 : off % 16 = 0 := by omega
      by_cases ht : pt.size - 192 - big - ((pt.size - 192 - big) / 256 * 256) = 0
      · -- no tail: the ciphertext is complete
        have hno : decide (M64 - M64 / 256 * 256 > 0) = false := by
          simp only [decide_eq_false_iff_not, GT.gt, UInt64.lt_iff_toNat_lt, htail, UInt64.reduceToNat]; omega
        rw [hno]
        simp only [Bool.false_eq_true, ite_false]
        have e1 : T.1 = C := arr_eq_of_getD _ _ (by rw [hTs, hCsz]) (fun k hk => hTb k (by omega))
        have hacc' : Acc (T.2.1, T.2.2.1, T.2.2.2) (polyFold R (polyFold R 0 aad (nb aad.size)) C (nb C.size)) := by
          rw [hCsz, show nb pt.size = 12 + big / 16 + 16 * (((pt.size - 192 - big) / 256 * 256) / 256) by unfold nb; omega]; exact hTacc
        have := tag_part KS key nonce hk32 aad C pt.size hCsz haad (by omega) (T.2.1, T.2.2.1, T.2.2.2) tag0
          (by rw [hR]; exact hacc')
        simp only at this
        rw [this, e1]; rfl
      · have hyes : decide (M64 - M64 / 256 * 256 > 0) = true := by
          simp only [decide_eq_true_eq, GT.gt, UInt64.lt_iff_toNat_lt, htail, UInt64.reduceToNat]; omega
        rw [hyes]
        simp only [ite_true]
        have hc2 : (4 : UInt32) + (B64 / 64).toUInt32 + (M64 / 256 * 256 / 64).toUInt32 = 1 + (off / 64).toUInt32 := by
          have e1 : (B64 / 64).toUInt32 = (big / 64).toUInt32 := by
            apply UInt32.toNat_inj.mp
            rw [UInt64.toNat_toUInt32, UInt64.toNat_div, hB64, Nat.toUInt32_eq, UInt32.toNat_ofNat']; simp
          have e2 : (M64 / 256 * 256 / 64).toUInt32 = (((pt.size - 192 - big) / 256 * 256) / 64).toUInt32 := by
            apply UInt32.toNat_inj.mp
            rw [UInt64.toNat_toUInt32, UInt64.toNat_div, hmid, Nat.toUInt32_eq, UInt32.toNat_ofNat']; simp
          rw [e1, e2, ← hoff, show (192 + big + ((pt.size - 192 - big) / 256 * 256)) / 64 = 3 + big / 64 + ((pt.size - 192 - big) / 256 * 256) / 64 by omega,
            Nat.toUInt32_eq, Nat.toUInt32_eq, Nat.toUInt32_eq, UInt32.ofNat_add, UInt32.ofNat_add, ← UInt32.add_assoc,
            ← UInt32.add_assoc]
          rfl
        rw [hc2]
        obtain ⟨K2, hK2, hK2b⟩ := chacha4Ks_spec KS st (1 + (off / 64).toUInt32)
        have hadd : U64.addC (192 + B64) (M64 / 256 * 256) = .ok (192 + B64 + M64 / 256 * 256) :=
          addC_ok _ _ (by rw [h192B, hmid]; omega)
        have hoffN : (192 + B64 + M64 / 256 * 256).toNat = off := by
          rw [UInt64.toNat_add, h192B, hmid, ← hoff]; omega
        rw [hK2, except_ok_bind, hadd, except_ok_bind, hoffN, htail, chkRange_ok _ _ _ (by omega), except_ok_bind,
          except_ok_bind, hoffN, chkRange_ok _ _ _ (by omega), except_ok_bind]
        obtain ⟨X, hX, hXs, hXb⟩ := xorPart_spec (asub T.1 off (pt.size - 192 - big - ((pt.size - 192 - big) / 256 * 256)))
          (asub pt off (pt.size - 192 - big - ((pt.size - 192 - big) / 256 * 256))) K2 0
          (by rw [size_asub _ _ _ (by omega), size_asub _ _ _ (by omega)])
          (by rw [size_asub _ _ _ (by omega)]; simp; omega)
        rw [hX, except_ok_bind, except_ok_bind, hoffN, chkRange_ok _ _ _ (by rw [size_asplice]; omega),
          except_ok_bind]
        rw [size_asub _ _ _ (by omega)] at hXs hXb
        -- the final ciphertext
        have hfin : asplice T.1 off X = C := by
          apply arr_eq_of_getD _ _ (by rw [size_asplice, hTs, hCsz])
          intro k hk
          rw [size_asplice] at hk
          rw [getD_asplice]
          by_cases hk2 : k < off
          · rw [ite_cond_eq_false _ _ (by simp; omega)]; exact hTb k (by omega)
          · rw [ite_cond_eq_true _ _ (by simp; omega), hXb _ (by omega), getD_asub, ite_cond_eq_true _ _ (by simp; omega),
              UInt64.toNat_zero, Nat.zero_add, hK2b _ (by omega), ksByte_shift _ _ _ _ (by omega), hC,
              ite_cond_eq_true _ _ (by simp; omega), show off + (k - off) = k by omega]
        rw [hfin]
        obtain ⟨H, hH, hHacc⟩ := polyPadded_spec (T.2.1, T.2.2.1, T.2.2.2) _ (loadLe64 KS.toArray 0 &&& (1152921487695413247 : UInt64)) (loadLe64 KS.toArray 8 &&& (1152921487695413244 : UInt64))
          (asub C off (pt.size - 192 - big - ((pt.size - 192 - big) / 256 * 256))) hTacc (clamped _ _) (by rw [size_asub _ _ _ (by omega)]; omega)
        simp only at hH
        rw [hH, except_ok_bind]
        rw [hR, size_asub _ _ _ (by omega), polyFold_append R _ C _ _ _ (fun i hi => by
          rw [blk_piece _ C off i hoff16 (fun k hk => by
            rw [getD_asub]
            by_cases hk3 : 16 * i + k < pt.size - 192 - big - ((pt.size - 192 - big) / 256 * 256)
            · rw [ite_cond_eq_true _ _ (by simp; omega)]; congr 1; omega
            · rw [ite_cond_eq_false _ _ (by simp; omega), hC, ite_cond_eq_false _ _ (by simp; omega)])]
          congr 1; omega)] at hHacc
        have hacc' : Acc H (polyFold R (polyFold R 0 aad (nb aad.size)) C (nb C.size)) := by
          rw [hCsz, show nb pt.size = 12 + big / 16 + 16 * (((pt.size - 192 - big) / 256 * 256) / 256) + (pt.size - 192 - big - ((pt.size - 192 - big) / 256 * 256) + 15) / 16 by
            unfold nb; omega]
          exact hHacc
        rw [tag_part KS key nonce hk32 aad C pt.size hCsz haad (by omega) H tag0 (by rw [hR]; exact hacc')]
        rfl

end AE
end ChaChaPoly
