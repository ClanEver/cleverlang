/-
  The one-shot export `sha256` of the production SHA-256 (`lib/crypto/sha256.clvr`, model
  `out/aead_sha256/Sha256.lean`) computes FIPS 180-4 SHA-256 (`Fips180.lean`):

    sha256_eq_fips        msg.size < 2^61 → sha256 out msg = .ok (FIPS.fipsSha256 msg.toList)
    sha256_overflow       2^61 ≤ msg.size < 2^64 → sha256 out msg = .error .overflow

  The proof covers the whole-block loop (`chunksExact`, a `for` in the `Except` monad), the
  padding `pad` (copy of the tail, the 0x80 byte, the trapping `total * 8`, `storeBe64`),
  `finish` (one or two final blocks) and `writeDigest`. The compression function is the
  hardware path `sha256CompressHw`, equal to the FIPS one by `compressHw_eq_fips`
  (Sha256Compress.lean; the intrinsics as their reference bodies, see there). No kernel law
  of the model is used.
-/
import Sha256
import Fips180
import Sha256Compress

set_option linter.unusedSimpArgs false

namespace Sha256

theorem ite_t {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by
  simp [h]

theorem ite_f {α : Sort _} {c : Prop} [Decidable c] (h : ¬c) (a b : α) : (if c then a else b) = b := by
  simp [h]

theorem loopNat_except_yield {β ε : Type} (i n : Nat) (b : β) (F : Nat → β → β) :
    loopNat (m := Except ε) i n b (fun j s => pure (ForInStep.yield (F j s))) = .ok (foldNat i n b F) := by
  induction n generalizing i b with
  | zero => rfl
  | succ n ih => exact ih (i + 1) (F i b)

theorem storeBe64_getD (a : Array UInt8) (off p : Nat) (x : UInt64) :
    (storeBe64 a off x).getD p 0 =
      if off ≤ p ∧ p < off + 8 ∧ p < a.size then (x >>> (8 * (7 - (p - off))).toUInt64).toUInt8
      else a.getD p 0 := by
  unfold storeBe64
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
  by_cases hp : off ≤ p ∧ p < off + 8
  · obtain ⟨k, rfl⟩ : ∃ k, p = off + k := ⟨p - off, by omega⟩
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    by_cases hs : off + k < a.size
    · rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp only [Nat.add_zero] at hs) <;> simp [hs]
    · have : a[off + k]? = none := by simp [hs]
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp only [Nat.add_zero] at hs this) <;> simp [hs, this]
  · have e : ∀ k, k < 8 → (off + k = p) = False := fun k hk => by simp only [eq_iff_iff, iff_false]; omega
    simp only [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide),
      e 5 (by decide), e 6 (by decide), e 7 (by decide), ite_false]
    rw [ite_f (by omega)]

theorem be64_getD (x : UInt64) (k : Nat) (hk : k < 8) :
    (FIPS.be64 x).getD k 0 = (x >>> (8 * (7 - k)).toUInt64).toUInt8 := by
  simp [FIPS.be64, List.getD_eq_getElem?_getD, hk]

theorem fipsPad_getD (l : List UInt8) (p : Nat) :
    (FIPS.fipsPad l).getD p 0 =
      if p < l.length then l.getD p 0
      else if p = l.length then 0x80
      else if p < l.length + 1 + FIPS.padZeros l.length then 0
      else if p < l.length + 1 + FIPS.padZeros l.length + 8 then
        (UInt64.ofNat (8 * l.length) >>> (8 * (7 - (p - (l.length + 1 + FIPS.padZeros l.length)))).toUInt64).toUInt8
      else 0 := by
  unfold FIPS.fipsPad
  generalize FIPS.padZeros l.length = z
  by_cases h1 : p < l.length
  · rw [ite_t h1]
    simp only [List.getD_eq_getElem?_getD, List.append_assoc]
    rw [List.getElem?_append_left h1]
  rw [ite_f h1]
  have e1 : ∀ r : List UInt8, (l ++ r).getD p 0 = r.getD (p - l.length) 0 := by
    intro r
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega)]
  simp only [List.append_assoc, e1]
  by_cases h2 : p = l.length
  · subst h2; simp
  rw [ite_f h2]
  obtain ⟨q, rfl⟩ : ∃ q, p = l.length + 1 + q := ⟨p - l.length - 1, by omega⟩
  have e2 : l.length + 1 + q - l.length = q + 1 := by omega
  rw [e2]
  simp only [List.cons_append, List.nil_append, List.getD_cons_succ]
  by_cases h3 : q < z
  · rw [ite_t (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega : q < (List.replicate z (0 : UInt8)).length), h3]
  rw [ite_f (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k, q = z + k := ⟨q - z, by omega⟩
  have e3 : (List.replicate z (0 : UInt8) ++ FIPS.be64 (UInt64.ofNat (8 * l.length))).getD (z + k) 0 =
      (FIPS.be64 (UInt64.ofNat (8 * l.length))).getD k 0 := by
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp)]
    simp
  rw [e3]
  have e4 : l.length + 1 + (z + k) - (l.length + 1 + z) = k := by omega
  rw [e4]
  by_cases h4 : k < 8
  · rw [ite_t (by omega), be64_getD _ _ h4]
  · rw [ite_f (by omega)]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by rw [FIPS.be64_length]; omega)]
    rfl

/-- Byte `j` of the model's 128-byte final buffer, in closed form. -/
def lastByte (tail : Array UInt8) (bits : UInt64) (j : Nat) : UInt8 :=
  if j < tail.size then tail.getD j 0
  else if j = tail.size then 0x80
  else if (if tail.size < 56 then 56 else 120) ≤ j ∧ j < (if tail.size < 56 then 56 else 120) + 8 then
    (bits >>> (8 * (7 - (j - (if tail.size < 56 then 56 else 120)))).toUInt64).toUInt8
  else 0

theorem pad_ok (tail : Array UInt8) (total : UInt64) (ht : tail.size < 64) (hb : total.toNat < 2 ^ 61) :
    pad (Vector.replicate 128 0) tail total =
      .ok ((if tail.size < 56 then 1 else 2), Vector.ofFn fun (j : Fin 128) => lastByte tail (total * 8) j.val) := by
  have hn : (UInt64.ofNat tail.size % 64).toNat = tail.size := by
    simp only [UInt64.toNat_mod, UInt64.toNat_ofNat', UInt64.reduceToNat]; omega
  have hm : BitVec.umulOverflow total.toBitVec (8 : UInt64).toBitVec = false := by
    simp only [BitVec.umulOverflow, UInt64.toNat_toBitVec, UInt64.reduceToNat]
    simp; omega
  unfold pad
  simp only [hn, chkRange, chkTrue, asub, Array.size_extract, U64.mulC, hm]
  have e1 : min tail.size (Vector.replicate 128 (0 : UInt8)).toArray.size = tail.size := by
    simp only [Vector.size_toArray]; omega
  have e3 : decide (UInt64.ofNat tail.size % 64 < 56) = decide (tail.size < 56) := by
    rw [decide_eq_decide, UInt64.lt_iff_toNat_lt, hn]; rfl
  simp only [Nat.zero_add, Nat.sub_zero, Nat.zero_le, Nat.le_refl, and_self, ite_true, e1, Nat.min_self,
    beq_self_eq_true, Bool.false_eq_true, ite_false, e3, except_ok_bind, except_pure_ok]
  have hd : (default : UInt8) = 0 := rfl
  -- the buffer after the copy and the 0x80 byte
  have hl : ∀ j, (vset (vsplice (Vector.replicate 128 (0 : UInt8)) 0 (tail.extract 0 tail.size)) tail.size 128).toArray.getD j 0 =
      if j < 128 then (if j < tail.size then tail.getD j 0 else if j = tail.size then 0x80 else 0) else 0 := by
    intro j
    simp only [Array.getD_eq_getD_getElem?, Vector.getElem?_toArray]
    by_cases hj : j < 128
    · simp only [hj, ite_true, vset, vsplice, show tail.size < 128 by omega, dite_true, Vector.getElem?_eq_getElem hj,
        Vector.getElem_set, Vector.getElem_ofFn, Option.getD_some, Array.size_extract, Nat.min_self, Nat.sub_zero,
        Nat.zero_le, true_and, Nat.zero_add, Vector.getElem_replicate, hd]
      by_cases h1 : tail.size = j
      · simp [h1]
      · simp only [h1, ite_false, Ne.symm h1]
        by_cases h2 : j < tail.size
        · simp [h2, Array.getElem?_extract]
        · simp [h2]
    · simp [hj]
  by_cases hs : tail.size < 56
  · simp only [hs, decide_true, ite_true, Except.ok.injEq, Prod.mk.injEq, true_and]
    apply Vector.ext
    intro j hj
    unfold toVec
    rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
    show (storeBe64 _ 56 (total * 8)).getD j 0 = lastByte tail (total * 8) j
    rw [storeBe64_getD, hl]
    unfold lastByte
    simp only [hs, ite_true, Vector.size_toArray, hj, and_true]
    clear e1 e3 hn hm hl
    repeat' split
    all_goals first | omega | rfl
  · simp only [hs, decide_false, Bool.false_eq_true, ite_false, Except.ok.injEq, Prod.mk.injEq, true_and]
    apply Vector.ext
    intro j hj
    unfold toVec
    rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
    show (storeBe64 _ 120 (total * 8)).getD j 0 = lastByte tail (total * 8) j
    rw [storeBe64_getD, hl]
    unfold lastByte
    simp only [hs, ite_false, Vector.size_toArray, hj, ite_true, and_true]
    clear e1 e3 hn hm hl
    repeat' split
    all_goals first | omega | rfl

theorem storeBe32_getD (a : Array UInt8) (off p : Nat) (x : UInt32) :
    (storeBe32 a off x).getD p 0 =
      if off ≤ p ∧ p < off + 4 ∧ p < a.size then (x >>> (8 * (3 - (p - off))).toUInt32).toUInt8
      else a.getD p 0 := by
  unfold storeBe32
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
  by_cases hp : off ≤ p ∧ p < off + 4
  · obtain ⟨k, rfl⟩ : ∃ k, p = off + k := ⟨p - off, by omega⟩
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    by_cases hs : off + k < a.size
    · rcases hk with rfl | rfl | rfl | rfl <;> (try simp only [Nat.add_zero] at hs) <;> simp [hs]
    · have : a[off + k]? = none := by simp [hs]
      rcases hk with rfl | rfl | rfl | rfl <;> (try simp only [Nat.add_zero] at hs this) <;> simp [hs, this]
  · have e : ∀ k, k < 4 → (off + k = p) = False := fun k hk => by simp only [eq_iff_iff, iff_false]; omega
    simp only [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), ite_false]
    rw [ite_f (by omega)]

theorem toVec_getD (n : Nat) (a : Array UInt8) (p : Nat) :
    (toVec n a).toArray.getD p 0 = if p < n then a.getD p 0 else 0 := by
  unfold toVec
  simp only [Array.getD_eq_getD_getElem?, Vector.getElem?_toArray]
  by_cases h : p < n
  · simp [h, Vector.getElem?_eq_getElem h, Array.getD_eq_getD_getElem?]; rfl
  · simp [h]

theorem writeDigest_eq (out : Vector UInt8 32) (st : Vector UInt32 8) :
    writeDigest out st = FIPS.digest st := by
  have hf : ∀ {β : Type} (r : Range64) (b : β) (f : UInt64 → β → Id (ForInStep β)),
      forIn r b f = r.forIn b f := fun _ _ _ => rfl
  unfold writeDigest
  simp only [hf, Range64.forIn_eq, Id.run, UInt64.reduceToNat, Nat.sub_zero, loopNat_yield, pure_bind]
  have inv : ∀ k, k ≤ 8 → ∀ p, (foldNat 0 k out fun i o =>
      toVec 32 (storeBe32 o.toArray (4 * UInt64.ofNat i).toNat (idxU st (UInt64.ofNat i).toNat))).toArray.getD p 0 =
      if p < 4 * k then (if h : p < 32 then (FIPS.digest st)[p] else 0) else out.toArray.getD p 0 := by
    intro k
    induction k with
    | zero => intro _ p; simp [foldNat_zero]
    | succ k ih =>
      intro hk p
      rw [foldNat_add, Nat.zero_add, foldNat_succ, foldNat_zero]
      have e1 : (4 * UInt64.ofNat k).toNat = 4 * k := by
        simp only [UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.reduceToNat]; omega
      have e2 : (UInt64.ofNat k).toNat = k := by simp only [UInt64.toNat_ofNat']; omega
      rw [e1, e2, toVec_getD, storeBe32_getD, ih (by omega), Vector.size_toArray]
      by_cases h1 : 4 * k ≤ p ∧ p < 4 * k + 4
      · have hp : p < 32 := by omega
        rw [ite_t hp, ite_t ⟨h1.1, h1.2, hp⟩, ite_t (by omega), dite_eq_left_of_eq_true (eq_true hp)]
        unfold FIPS.digest
        rw [Vector.getElem_ofFn]
        have e3 : p / 4 = k := by omega
        have e4 : p % 4 = p - 4 * k := by omega
        simp only [e3, e4, idxU, show k < 8 by omega, dite_true]
      · by_cases hp : p < 32
        · rw [ite_t hp, ite_f (by omega)]
          by_cases h2 : p < 4 * k
          · rw [ite_t h2, ite_t (by omega)]
          · rw [ite_f h2, ite_f (by omega)]
        · rw [ite_f hp]
          have : out[p]? = none := Vector.getElem?_eq_none (by omega)
          simp [hp, Array.getD_eq_getD_getElem?, Vector.getElem?_toArray, this]
  apply Vector.ext
  intro p hp
  have := inv 8 (Nat.le_refl 8) p
  rw [ite_t (by omega), dite_eq_left_of_eq_true (eq_true hp)] at this
  rw [← this]
  simp only [Array.getD_eq_getD_getElem?, Vector.getElem?_toArray, Vector.getElem?_eq_getElem hp, Option.getD_some]
  rfl


theorem finish_ok (st : Vector UInt32 8) (tail : Array UInt8) (total : UInt64) (ht : tail.size < 64)
    (hb : total.toNat < 2 ^ 61) :
    finish st tail total = .ok (
      if tail.size < 56 then
        sha256CompressHw st (toVec 64 (asub (Vector.ofFn fun (j : Fin 128) => lastByte tail (total * 8) j.val).toArray 0 64))
      else
        sha256CompressHw
          (sha256CompressHw st (toVec 64 (asub (Vector.ofFn fun (j : Fin 128) => lastByte tail (total * 8) j.val).toArray 0 64)))
          (toVec 64 (asub (Vector.ofFn fun (j : Fin 128) => lastByte tail (total * 8) j.val).toArray 64 64))) := by
  unfold finish
  simp only [pad_ok _ _ ht hb, except_ok_bind]
  by_cases hs : tail.size < 56
  · simp [hs]
  · simp [hs]

/-- Block i of a padded message, as `FIPS.parse` cuts it. -/
def blockAt (P : List UInt8) (i : Nat) : FIPS.Block :=
  Vector.ofFn fun (j : Fin 64) => P.getD (64 * i + j.val) 0

theorem parse_eq (P : List UInt8) : FIPS.parse P = (List.range (P.length / 64)).map (blockAt P) := rfl

theorem array_getD_toList (a : Array UInt8) (p : Nat) : a.toList.getD p 0 = a.getD p 0 := by
  simp only [List.getD_eq_getElem?_getD, Array.getElem?_toList, Array.getD_eq_getD_getElem?]

theorem toVec_asub_getElem (a : Array UInt8) (off j : Nat) (hj : j < 64) :
    (toVec 64 (asub a off 64))[j] = a.getD (off + j) 0 := by
  unfold toVec asub
  rw [Vector.getElem_ofFn]
  show (a.extract off (off + 64)).getD j 0 = a.getD (off + j) 0
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  by_cases h : off + j < a.size
  · rw [ite_t (by omega)]
  · rw [Array.getElem?_eq_none (by omega)]
    by_cases h2 : j < min (off + 64) a.size - off
    · rw [ite_t h2]
    · rw [ite_f h2]

/-- The whole blocks of the padded message are the message's. -/
theorem blockAt_msg (msg : Array UInt8) (i : Nat) (hi : i < msg.size / 64) :
    blockAt (FIPS.fipsPad msg.toList) i = toVec 64 (asub msg (i * 64) 64) := by
  apply Vector.ext
  intro j hj
  rw [toVec_asub_getElem _ _ _ hj]
  unfold blockAt
  rw [Vector.getElem_ofFn]
  show (FIPS.fipsPad msg.toList).getD (64 * i + j) 0 = _
  rw [fipsPad_getD, Array.length_toList, ite_t (by omega), array_getD_toList, Nat.mul_comm]

theorem asub_getD (a : Array UInt8) (off n j : Nat) (h : off + n ≤ a.size) :
    (asub a off n).getD j 0 = if j < n then a.getD (off + j) 0 else 0 := by
  unfold asub
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  by_cases hj : j < n
  · rw [ite_t (by omega), ite_t hj]
  · rw [ite_f (by omega), ite_f hj]; rfl

theorem byte_congr (A : UInt64) (x y : Nat) (h : x = y) :
    (A >>> (8 * (7 - x)).toUInt64).toUInt8 = (A >>> (8 * (7 - y)).toUInt64).toUInt8 := by
  rw [h]

/-- The model's final buffer is the tail of the FIPS padded message, byte by byte. -/
theorem lastByte_eq (msg : Array UInt8) (hs : msg.size < 2 ^ 61) (j : Nat) (hj : j < 128) :
    lastByte (asub msg (msg.size - msg.size % 64) (msg.size % 64)) (UInt64.ofNat msg.size * 8) j =
      (FIPS.fipsPad msg.toList).getD (msg.size - msg.size % 64 + j) 0 := by
  have hts : (asub msg (msg.size - msg.size % 64) (msg.size % 64)).size = msg.size % 64 := by
    simp only [asub, Array.size_extract]; omega
  have hbits : UInt64.ofNat msg.size * 8 = UInt64.ofNat (8 * msg.size) := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.reduceToNat]
    omega
  unfold lastByte
  rw [hts, asub_getD _ _ _ _ (by omega), fipsPad_getD, Array.length_toList, hbits, array_getD_toList]
  unfold FIPS.padZeros
  have hn := Nat.mod_lt msg.size (by decide : 64 > 0)
  generalize UInt64.ofNat (8 * msg.size) = B
  by_cases h56 : msg.size % 64 < 56
  · simp only [h56, ite_true]
    repeat' split
    all_goals first | omega | exact byte_congr _ _ _ (by omega) | rfl
  · simp only [h56, ite_false]
    repeat' split
    all_goals first | omega | exact byte_congr _ _ _ (by omega) | rfl

theorem sha256_eq_fips (out : Vector UInt8 32) (msg : Array UInt8) (hs : msg.size < 2 ^ 61) :
    sha256 out msg = .ok (FIPS.fipsSha256 msg.toList) := by
  have hf : ∀ {β : Type} (r : Range64) (b : β) (f : UInt64 → β → Except Trap (ForInStep β)),
      forIn r b f = r.forIn b f := fun _ _ _ => rfl
  have hT : (UInt64.ofNat msg.size).toNat = msg.size := by simp only [UInt64.toNat_ofNat']; omega
  have hN : (UInt64.ofNat msg.size % 64).toNat = msg.size % 64 := by
    simp only [UInt64.toNat_mod, hT, UInt64.reduceToNat]
  have hlt : ¬ (UInt64.ofNat msg.size < UInt64.ofNat msg.size % 64) := by
    rw [UInt64.lt_iff_toNat_lt, hT, hN]; omega
  have hS : (UInt64.ofNat msg.size - UInt64.ofNat msg.size % 64).toNat = msg.size - msg.size % 64 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hT, hN]; omega), hT, hN]
  have hB : (UInt64.ofNat (msg.size / 64)).toNat = msg.size / 64 := by simp only [UInt64.toNat_ofNat']; omega
  have htail : (asub msg (msg.size - msg.size % 64) (msg.size % 64)).size = msg.size % 64 := by
    simp only [asub, Array.size_extract]; omega
  unfold sha256
  simp only [hf, Range64.forIn_eq, UInt64.reduceToNat, Nat.sub_zero, hB, loopNat_except_yield, except_ok_bind,
    U64.subC, hlt, ite_false, hS, hN, chkRange, Nat.le_refl, Nat.sub_le, and_true, ite_true]
  rw [finish_ok _ _ _ (by rw [htail]; omega) (by rw [hT]; omega)]
  rw [ite_t ⟨trivial, by omega⟩, except_ok_bind, except_ok_bind, except_pure_ok, htail, writeDigest_eq]
  unfold FIPS.fipsSha256
  congr 2
  -- the final buffer is the tail of the padded message
  generalize hP : FIPS.fipsPad msg.toList = P
  obtain ⟨Lv, hLv⟩ : ∃ Lv, (Vector.ofFn fun (j : Fin 128) =>
      lastByte (asub msg (msg.size - msg.size % 64) (msg.size % 64)) (UInt64.ofNat msg.size * 8) j.val) = Lv :=
    ⟨_, rfl⟩
  have hL : ∀ j (hj : j < 128), Lv[j] = P.getD (msg.size - msg.size % 64 + j) 0 := by
    intro j hj
    rw [← hLv, Vector.getElem_ofFn, ← hP]
    exact lastByte_eq msg hs j hj
  rw [hLv]
  have hlast : ∀ k, k < 2 → toVec 64 (asub Lv.toArray (64 * k) 64) = blockAt P (msg.size / 64 + k) := by
    intro k hk
    apply Vector.ext
    intro j hj
    rw [toVec_asub_getElem _ _ _ hj]
    unfold blockAt
    rw [Vector.getElem_ofFn]
    show Lv.toArray.getD (64 * k + j) 0 = P.getD (64 * (msg.size / 64 + k) + j) 0
    simp only [Array.getD_eq_getD_getElem?, Vector.getElem?_toArray, Vector.getElem?_eq_getElem (by omega : 64 * k + j < 128),
      Option.getD_some]
    rw [hL _ (by omega)]
    congr 1
    omega
  have hfirst : (foldNat 0 (msg.size / 64) IV fun j s =>
      sha256CompressHw s (toVec 64 (asub msg ((UInt64.ofNat j).toNat * 64) 64))) =
      ((List.range (msg.size / 64)).map (blockAt P)).foldl FIPS.fipsCompress FIPS.H0 := by
    rw [List.foldl_map, ← IV_eq]
    exact foldNat_eq_foldl _ (fun b t => FIPS.fipsCompress b (blockAt P t)) id (msg.size / 64) IV
      (fun t b ht => by
        have e : (UInt64.ofNat t).toNat = t := by simp only [UInt64.toNat_ofNat']; omega
        simp only [id, compressHw_eq_fips, e, ← hP, blockAt_msg msg t ht])
  have hlen : P.length / 64 = msg.size / 64 + (if msg.size % 64 < 56 then 1 else 2) := by
    rw [← hP, FIPS.fipsPad_length, Array.length_toList]
    unfold FIPS.padZeros
    split <;> omega
  rw [parse_eq, hlen, List.range_add, List.map_append, List.foldl_append, ← hfirst]
  by_cases h56 : msg.size % 64 < 56
  · simp only [h56, ite_true, show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, List.foldl_cons,
      List.foldl_nil, compressHw_eq_fips, Nat.add_zero]
    have h0 := hlast 0 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    rw [h0]
  · simp only [h56, ite_false, show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil, List.foldl_cons,
      List.foldl_nil, compressHw_eq_fips, Nat.add_zero]
    have h0 := hlast 0 (by decide)
    have h1 := hlast 1 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at h0 h1
    rw [h0, h1]

theorem pad_overflow (last : Vector UInt8 128) (tail : Array UInt8) (total : UInt64) (ht : tail.size < 64)
    (hb : 2 ^ 61 ≤ total.toNat) : pad last tail total = .error .overflow := by
  have hn : (UInt64.ofNat tail.size % 64).toNat = tail.size := by
    simp only [UInt64.toNat_mod, UInt64.toNat_ofNat', UInt64.reduceToNat]; omega
  have hm : BitVec.umulOverflow total.toBitVec (8 : UInt64).toBitVec = true := by
    simp only [BitVec.umulOverflow, UInt64.toNat_toBitVec, UInt64.reduceToNat]
    simp; omega
  have e1 : min tail.size last.toArray.size = tail.size := by
    simp only [Vector.size_toArray]; omega
  unfold pad
  simp only [hn, chkRange, chkTrue, asub, Array.size_extract, U64.mulC, hm, Nat.zero_add, Nat.sub_zero,
    Nat.zero_le, Nat.le_refl, and_self, ite_true, e1, Nat.min_self, beq_self_eq_true, except_ok_bind,
    except_error_bind]

theorem finish_overflow (st : Vector UInt32 8) (tail : Array UInt8) (total : UInt64) (ht : tail.size < 64)
    (hb : 2 ^ 61 ≤ total.toNat) : finish st tail total = .error .overflow := by
  unfold finish
  simp only [pad_overflow _ _ _ ht hb, except_error_bind]

/-- A message of 2^61 bytes or more (its bit length does not fit the 64-bit length field) traps
`overflow`, as the source documents. -/
theorem sha256_overflow (out : Vector UInt8 32) (msg : Array UInt8) (h1 : 2 ^ 61 ≤ msg.size)
    (h2 : msg.size < 2 ^ 64) : sha256 out msg = .error .overflow := by
  have hf : ∀ {β : Type} (r : Range64) (b : β) (f : UInt64 → β → Except Trap (ForInStep β)),
      forIn r b f = r.forIn b f := fun _ _ _ => rfl
  have hT : (UInt64.ofNat msg.size).toNat = msg.size := by simp only [UInt64.toNat_ofNat']; omega
  have hN : (UInt64.ofNat msg.size % 64).toNat = msg.size % 64 := by
    simp only [UInt64.toNat_mod, hT, UInt64.reduceToNat]
  have hlt : ¬ (UInt64.ofNat msg.size < UInt64.ofNat msg.size % 64) := by
    rw [UInt64.lt_iff_toNat_lt, hT, hN]; omega
  have hS : (UInt64.ofNat msg.size - UInt64.ofNat msg.size % 64).toNat = msg.size - msg.size % 64 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hT, hN]; omega), hT, hN]
  have htail : (asub msg (msg.size - msg.size % 64) (msg.size % 64)).size = msg.size % 64 := by
    simp only [asub, Array.size_extract]; omega
  unfold sha256
  simp only [hf, Range64.forIn_eq, UInt64.reduceToNat, Nat.sub_zero, loopNat_except_yield, except_ok_bind,
    U64.subC, hlt, ite_false, hS, hN, chkRange, Nat.le_refl, Nat.sub_le, and_true, ite_true]
  rw [ite_t ⟨trivial, by omega⟩, except_ok_bind,
    finish_overflow _ _ _ (by rw [htail]; omega) (by rw [hT]; omega), except_error_bind]

end Sha256
