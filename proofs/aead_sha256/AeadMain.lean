import AeadOpen
import AeadSeal

/-!
# AEAD_CHACHA20_POLY1305: the production `seal` and `open` round-trip, reject forgeries, never trap

From `seal_spec` and `open_spec` (both: the model of the production code equals RFC 8439 §2.8)
and the specification's own `aeadDecrypt_aeadEncrypt`.
-/

namespace ChaChaPoly
namespace AE
set_option linter.deprecated false

/-- **Round trip.** For every key, nonce, aad and plaintext of at most (2^32 - 1) * 64 bytes:
`seal` returns the RFC ciphertext and tag, and `open` on them returns `true` and the plaintext. -/
theorem seal_open (key : Vector UInt8 32) (nonce : Vector UInt8 12) (aad pt : Array UInt8)
    (ct0 pt0 : Array UInt8) (tag0 : Vector UInt8 16)
    (hct0 : ct0.size = pt.size) (hpt0 : pt0.size = pt.size) (hpt : pt.size ≤ 4294967295 * 64)
    (haad : aad.size < 2^64) :
    ∃ ct tag, chacha20poly1305_seal ct0 tag0 key nonce aad pt = .ok (ct, tag) ∧
      (ct, tag) = Rfc8439.aeadEncrypt key nonce aad pt ∧
      chacha20poly1305_open pt0 tag key nonce aad ct = .ok (true, pt) := by
  refine ⟨_, _, seal_spec ct0 tag0 key nonce aad pt hct0 (by omega) haad, rfl, ?_⟩
  have hsz : (Rfc8439.encrypt key 1 nonce pt).size = pt.size := by simp [Rfc8439.encrypt]
  rw [open_eq_aeadDecrypt pt0 _ key nonce aad _ (by rw [hsz, hpt0]) (by rw [hsz]; exact hpt) haad]
  have hdec := Rfc8439.aeadDecrypt_aeadEncrypt key nonce aad pt
  simp only [Rfc8439.aeadEncrypt] at hdec
  rw [hdec]

/-- **Forgeries are rejected.** If the received tag is not the Poly1305 tag of the received
aad and ciphertext (a tampered ciphertext, aad or tag), `open` returns `false` and leaves the
output buffer as it was. -/
theorem open_rejects (key : Vector UInt8 32) (nonce : Vector UInt8 12) (aad ct pt0 : Array UInt8)
    (tag : Vector UInt8 16) (hsz : pt0.size = ct.size) (hct : ct.size ≤ 4294967295 * 64) (haad : aad.size < 2^64)
    (hbad : Rfc8439.poly1305Mac (Rfc8439.polyKey key nonce) (Rfc8439.macData aad ct) ≠ tag) :
    chacha20poly1305_open pt0 tag key nonce aad ct = .ok (false, pt0) := by
  rw [open_spec pt0 tag key nonce aad ct hsz hct haad, if_neg hbad]

/-- **`open` accepts exactly the valid tag.** -/
theorem open_accepts_iff (key : Vector UInt8 32) (nonce : Vector UInt8 12) (aad ct pt0 : Array UInt8)
    (tag : Vector UInt8 16) (hsz : pt0.size = ct.size) (hct : ct.size ≤ 4294967295 * 64) (haad : aad.size < 2^64) :
    (∃ pt, chacha20poly1305_open pt0 tag key nonce aad ct = .ok (true, pt)) ↔
      Rfc8439.poly1305Mac (Rfc8439.polyKey key nonce) (Rfc8439.macData aad ct) = tag := by
  rw [open_spec pt0 tag key nonce aad ct hsz hct haad]
  constructor
  · intro ⟨pt, h⟩
    by_cases hne : Rfc8439.poly1305Mac (Rfc8439.polyKey key nonce) (Rfc8439.macData aad ct) = tag
    · exact hne
    · rw [if_neg hne] at h
      cases h
  · intro h
    exact ⟨_, by rw [if_pos h]⟩

/-- **No traps.** `seal` (any length below 2^64) and `open` (within its precondition) always return `.ok`. -/
theorem no_trap (key : Vector UInt8 32) (nonce : Vector UInt8 12) (aad pt ct0 : Array UInt8)
    (tag0 tag : Vector UInt8 16) (hct0 : ct0.size = pt.size) (hpt : pt.size < 2^64) (haad : aad.size < 2^64) :
    (∃ r, chacha20poly1305_seal ct0 tag0 key nonce aad pt = .ok r) ∧
    (pt.size ≤ 4294967295 * 64 → ∃ r, chacha20poly1305_open ct0 tag key nonce aad pt = .ok r) :=
  ⟨⟨_, seal_spec ct0 tag0 key nonce aad pt hct0 hpt haad⟩,
   fun h => ⟨_, open_spec ct0 tag key nonce aad pt hct0 h haad⟩⟩

end AE
end ChaChaPoly
