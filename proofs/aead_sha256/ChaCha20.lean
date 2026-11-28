import ChaChaXor
import ChaCha4
import ChaCha2s
import ChaCha9p

/-!
# ChaCha20 in `lib/crypto/chacha20poly1305.clvr` is RFC 8439's key stream

The five functions that produce key-stream bytes, about the unmodified model:

* `ChaChaPoly.CC.chacha4Ks_spec`: `chacha4Ks` writes bytes `0 .. 255` of the key stream from block `ctr`.
* `ChaChaPoly.CC.chacha4_spec`: `chacha4` writes `inp` xor those bytes.
* `ChaChaPoly.CC.chacha2s_spec`: `chacha2s` writes bytes `0 .. 127` of the key stream from block 0.
* `ChaChaPoly.CC.chacha9p_spec`: `chacha9p` writes `inp` xor bytes `0 .. 575` from block `ctr` to both outputs
  and returns `polyFull` of the old `cb` (or the accumulator unchanged if `skip`).
* `ChaChaPoly.CC.xorPart_spec`: `xorPart` xors `inp` with a window of a key-stream buffer.

`ksByte st ctr k` (module `ChaChaDefs`) is byte `k % 64` of `Rfc8439.rounds` + feed-forward of `st` with
word 12 set to `ctr + k / 64`.
-/
