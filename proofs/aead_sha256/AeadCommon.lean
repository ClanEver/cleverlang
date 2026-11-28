import PolyMac
import ChaCha20

/-!
# Shared facts for the AEAD proofs

The production state `chachaState` is RFC 8439's initial state (`chachaState_eq`), so the key
stream of the ChaCha20 kernels is RFC 8439's (`ksByte_eq`); the first 32 bytes of block 0 are the
Poly1305 key (`ks_polyKey`); the constant-time tag comparison `diff != 0` holds exactly when the
tags differ (`tag_diff`); and the byte-level facts about reading a chunk of a slice and writing
it back (`read_chunk`, `write_chunk`) that the chunk loops of `seal` and `open` use.

`ChaCha20` provides the five ChaCha20 kernel theorems (`chacha2s_spec`, `chacha4Ks_spec`,
`chacha4_spec`, `chacha9p_spec`, `xorPart_spec`).
-/

namespace ChaChaPoly
namespace AE
open P1305 CC Bytes
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

theorem loadLe32_le32 {n : Nat} (v : Vector UInt8 n) (off : Nat) : loadLe32 v.toArray off = Rfc8439.le32 v off := by
  simp only [loadLe32, Rfc8439.le32, Array.getD_eq_getD_getElem?, Vector.getElem?_toArray, UInt32.shiftLeft_zero, Nat.add_zero]

theorem block_eq_blockOf (key : Vector UInt8 32) (ctr : UInt32) (nonce : Vector UInt8 12) :
    Rfc8439.block key ctr nonce = blockOf (Rfc8439.initState key 0 nonce) ctr := rfl

/-- `chachaState` builds RFC 8439's initial state with block counter 0. -/
theorem chachaState_eq (key : Vector UInt8 32) (nonce : Vector UInt8 12) :
    chachaState key nonce = Rfc8439.initState key 0 nonce := by
  unfold chachaState
  simp only [Id.run, forIn_r64, Range64.forIn_eq, loopNat_yield, UInt64.reduceToNat, Nat.reduceSub,
    foldNat_succ, foldNat_zero]
  apply Vector.ext
  intro i hi
  simp only [Rfc8439.initState, ← loadLe32_le32]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨
    i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [vset] <;> rfl

/-- The production key stream is RFC 8439's. -/
theorem ksByte_eq (key : Vector UInt8 32) (nonce : Vector UInt8 12) (c : UInt32) (k : Nat) :
    ksByte (chachaState key nonce) c k = Rfc8439.keystream key c nonce k := by
  rw [chachaState_eq]; rfl

theorem ksByte_shift (st : Vector UInt32 16) (c : UInt32) (m k : Nat) (hm : m % 64 = 0) :
    ksByte st (c + (m / 64).toUInt32) k = ksByte st c (m + k) := by
  unfold ksByte
  have e1 : c + (m / 64).toUInt32 + (k / 64).toUInt32 = c + ((m + k) / 64).toUInt32 := by
    rw [show (m + k) / 64 = m / 64 + k / 64 by omega, Nat.toUInt32_eq, Nat.toUInt32_eq, Nat.toUInt32_eq,
      UInt32.ofNat_add, UInt32.add_assoc]
  simp only [e1, show (m + k) % 64 = k % 64 by omega]

/-- The one-time Poly1305 key: the first 32 bytes of block 0. -/
theorem ks_polyKey (key : Vector UInt8 32) (nonce : Vector UInt8 12)
    (ks : Vector UInt8 256) (hks : ∀ k, k < 32 → ks.toArray.getD k 0 = ksByte (chachaState key nonce) 0 k) :
    ∀ k, k < 32 → ks.toArray.getD k 0 = (Rfc8439.polyKey key nonce).toArray.getD k 0 := by
  intro k hk
  rw [hks k hk, ksByte_eq]
  simp [Rfc8439.keystream, Rfc8439.polyKey, Array.getD_eq_getD_getElem?, hk, show k / 64 = 0 by omega,
    show k % 64 = k by omega]

/-- `leN` determines the bytes. -/
theorem leN_inj (a b : Array UInt8) (oa ob n : Nat) (h : leN a oa n = leN b ob n) :
    ∀ k, k < n → a.getD (oa + k) 0 = b.getD (ob + k) 0 := by
  induction n generalizing oa ob with
  | zero => intro k hk; omega
  | succ n ih =>
    simp only [leN] at h
    have ha := (a.getD oa 0).toNat_lt
    have hb := (b.getD ob 0).toNat_lt
    have h0 : (a.getD oa 0).toNat = (b.getD ob 0).toNat := by omega
    have h1 : leN a (oa + 1) n = leN b (ob + 1) n := by omega
    intro k hk
    rcases k with _ | k
    · exact UInt8.toNat_inj.mp h0
    · have := ih (oa + 1) (ob + 1) h1 k (by omega)
      rwa [show oa + 1 + k = oa + (k + 1) by omega, show ob + 1 + k = ob + (k + 1) by omega] at this

/-- The constant-time tag comparison: `diff != 0` exactly when the tags differ. -/
theorem tag_diff (u v : Vector UInt8 16) :
    ((loadLe64 u.toArray 0 ^^^ loadLe64 v.toArray 0 ||| loadLe64 u.toArray 8 ^^^ loadLe64 v.toArray 8) != 0) =
      decide (u ≠ v) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_iff, ne_eq, ne_eq, not_congr]
  rw [← UInt64.toBitVec_inj, UInt64.toBitVec_or, UInt64.toBitVec_xor, UInt64.toBitVec_xor, UInt64.toBitVec_zero,
    BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff, UInt64.toBitVec_inj, UInt64.toBitVec_inj]
  constructor
  · intro ⟨h0, h8⟩
    have e0 := leN_inj u.toArray v.toArray 0 0 8 (by rw [← loadLe64_toNat, ← loadLe64_toNat, h0])
    have e8 := leN_inj u.toArray v.toArray 8 8 8 (by rw [← loadLe64_toNat, ← loadLe64_toNat, h8])
    apply Vector.ext
    intro k hk
    have : u.toArray.getD k 0 = v.toArray.getD k 0 := by
      by_cases h : k < 8
      · have := e0 k h; simp only [Nat.zero_add] at this; exact this
      · have := e8 (k - 8) (by omega); rwa [show 8 + (k - 8) = k by omega] at this
    simpa [Array.getD_eq_getD_getElem?, hk] using this
  · intro h; subst h; exact ⟨rfl, rfl⟩

def getOk {α : Type} [Inhabited α] (e : Except Trap α) : α := match e with | .ok a => a | .error _ => default

theorem bind_ok {α β : Type} [Inhabited α] (e : Except Trap α) (o : α) (h : e = .ok o) (f : α → Except Trap β) :
    (e >>= f) = f (getOk e) := by subst h; rfl

theorem read_chunk (Y : Array UInt8) (off len j C k : Nat) (hk : k < C) (hj : j * C + C ≤ len) (hl : off + len ≤ Y.size) :
    (toVec C (asub (asub Y off len) (j * C) C)).toArray.getD k 0 = Y.getD (off + j * C + k) 0 := by
  rw [getD_toVec_asub _ _ _ _ hk, getD_asub, ite_cond_eq_true _ _ (by simp; omega)]
  exact congrArg (fun i => Array.getD Y i 0) (by omega)

theorem write_chunk (X o : Array UInt8) (off len j C k : Nat) (ho : o.size = C) (hj : j * C + C ≤ len)
    (hl : off + len ≤ X.size) :
    (asplice X off (asplice (asub X off len) (j * C) o)).getD k 0 =
      if off + j * C ≤ k ∧ k < off + j * C + C then o.getD (k - (off + j * C)) 0 else X.getD k 0 := by
  rw [getD_asplice, size_asplice, size_asub _ _ _ hl]
  by_cases hk : off ≤ k ∧ k < off + len
  · rw [ite_cond_eq_true _ _ (by simp; omega), getD_asplice, size_asub _ _ _ hl, ho]
    by_cases h2 : off + j * C ≤ k ∧ k < off + j * C + C
    · rw [ite_cond_eq_true _ _ (by simp; omega), ite_cond_eq_true _ _ (by simp; omega)]
      exact congrArg (fun i => Array.getD o i 0) (by omega)
    · rw [ite_cond_eq_false _ _ (by simp; omega), ite_cond_eq_false _ _ (by simp; omega), getD_asub,
        ite_cond_eq_true _ _ (by simp; omega)]
      exact congrArg (fun i => Array.getD X i 0) (by omega)
  · rw [ite_cond_eq_false _ _ (by simp; omega), ite_cond_eq_false _ _ (by simp; omega)]

theorem size_write_chunk (X o : Array UInt8) (off len j C : Nat) :
    (asplice X off (asplice (asub X off len) (j * C) o)).size = X.size := size_asplice _ _ _

theorem chkRange_ok (off n len : Nat) (h : off + n ≤ len) : chkRange off n len = .ok () := by
  simp only [chkRange]; rw [ite_cond_eq_true _ _ (by simp; omega)]

theorem getOk_ok {α : Type} [Inhabited α] (e : Except Trap α) (o : α) (h : e = .ok o) : getOk e = o := by
  subst h; rfl

theorem toUInt32_ofNat64 (j : Nat) (hj : j < 2^64) : (UInt64.ofNat j).toUInt32 = j.toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [UInt64.toNat_toUInt32, ofNat_toNat64 _ hj, Nat.toUInt32_eq, UInt32.toNat_ofNat']

theorem subC_ok (a b : UInt64) (h : b.toNat ≤ a.toNat) : U64.subC a b = .ok (a - b) := by
  simp only [U64.subC, UInt64.lt_iff_toNat_lt]; rw [ite_cond_eq_false _ _ (by simp; omega)]

theorem ctr_chunk (j : Nat) (hj : j < 2^64) : (1 : UInt32) + 4 * (UInt64.ofNat j).toUInt32 = 1 + (256 * j / 64).toUInt32 := by
  rw [toUInt32_ofNat64 _ hj, show 256 * j / 64 = 4 * j by omega, Nat.toUInt32_eq, Nat.toUInt32_eq, UInt32.ofNat_mul]
  rfl

theorem eq_encrypt (key : Vector UInt8 32) (nonce : Vector UInt8 12) (c : UInt32) (m R : Array UInt8)
    (hsz : R.size = m.size)
    (hb : ∀ k, k < m.size → R.getD k 0 = m.getD k 0 ^^^ ksByte (chachaState key nonce) c k) :
    R = Rfc8439.encrypt key c nonce m := by
  apply Array.ext
  · simp [Rfc8439.encrypt, hsz]
  · intro i h1 h2
    have := hb i (by omega)
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem (show i < m.size by omega),
      Option.getD_some] at this
    rw [this, ksByte_eq]
    simp [Rfc8439.encrypt]

end AE
end ChaChaPoly
