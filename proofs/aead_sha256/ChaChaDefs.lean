import Rfc8439
import ChaChaPoly

/-!
# The key stream of a ChaCha20 input state

`blockOf st ctr` is the RFC 8439 block function (`Rfc8439.rounds`, feed-forward, little-endian
serialization) applied to the 16-word input `st` with word 12, the block counter, set to `ctr`.
`ksByte st ctr k` is byte `k` of the key stream that starts at block `ctr`. The production code
builds `st` with `chachaState`; `chachaState_eq` and `block_eq_blockOf` tie both to the RFC.
-/

namespace ChaChaPoly
namespace CC
open Rfc8439

/-- The ChaCha20 block of the input words `st`, with word 12 (the block counter) set to `ctr`. -/
def blockOf (st : Vector UInt32 16) (ctr : UInt32) : Vector UInt8 64 :=
  let s := st.set 12 ctr
  let w := rounds s
  Vector.ofFn fun i : Fin 64 => ((w[i.val / 4] + s[i.val / 4]) >>> (8 * (i.val % 4)).toUInt32).toUInt8

/-- Byte `k` of the key stream that starts at block `ctr`: byte `k % 64` of block `ctr + k / 64`. -/
def ksByte (st : Vector UInt32 16) (ctr : UInt32) (k : Nat) : UInt8 :=
  (blockOf st (ctr + (k / 64).toUInt32))[k % 64]'(Nat.mod_lt _ (by decide))

end CC
end ChaChaPoly
