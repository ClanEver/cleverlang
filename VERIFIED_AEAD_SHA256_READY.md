# Verified ChaCha20-Poly1305 (RFC 8439) and SHA-256 (FIPS 180-4) — status and receipts

Branch `feat/verified-chacha-poly-sha256` (from `main` @ `01b3f6b4`). All proofs are in
`proofs/aead_sha256/` (core Lean 4.34.0, no Mathlib). They are about the models that `clever lean`
emits for the **unmodified** production sources `lib/crypto/chacha20poly1305.clvr` and
`lib/crypto/sha256.clvr`, and `proofs/aead_sha256/check.sh` regenerates those models on every
run. No `.clvr` source, compiler, runtime, test or tool file was changed:
`git diff 01b3f6b4 -- lib Clever runtime tests tools Main.lean lakefile.toml` is empty. So the
generated C, wasm and JS are byte-identical to the branch base.

## Headline results

| Claim | Theorem | Status |
|---|---|---|
| **`chacha20poly1305_seal` is RFC 8439 §2.8 AEAD encryption** (every key, nonce, aad; plaintext below 2^64 bytes; never traps) | `ChaChaPoly.AE.seal_spec` | proven |
| **`chacha20poly1305_open` is RFC 8439 §2.8 decryption**: `(true, ChaCha20(ct))` iff the tag is right, else `(false, pt)` with the buffer untouched | `ChaChaPoly.AE.open_spec`, `open_eq_aeadDecrypt` | proven (within `open`'s precondition `ct.len ≤ (2^32−1)·64`) |
| **AEAD round trip**: `open (seal pt) = (true, pt)` | `ChaChaPoly.AE.seal_open` | proven (pt ≤ (2^32−1)·64 bytes) |
| Forgeries rejected; `open` accepts exactly the valid tag | `open_rejects`, `open_accepts_iff` | proven |
| No traps (`seal` always, `open` within its precondition) | `no_trap` | proven |
| Constant-time tag compare `diff != 0` ⇔ tags differ | `AE.tag_diff` | proven (functional; timing see boundaries) |
| Production Poly1305 tag = `Rfc8439.poly1305Mac (polyKey) (macData aad ct)` | `P1305.mac_eq` | proven |
| One Poly1305 block: `h ← (h + m + 2^128)·r mod (2^130−5)`, `h2 ≤ 4`, no 64/128-bit wrap | `P1305.polyBlock_spec` | proven, all h with h2 ≤ 4, all clamped r |
| Clamp: the two 64-bit masks are RFC 8439's 128-bit clamp | `P1305.clamp_eq`, `clamped` | proven |
| Final reduction + `s` mod 2^128, little-endian | `P1305.writePolyTag_spec` | proven |
| p = 2^130 − 5 is prime | `P1305Prime.prime_p1305` | proven (Pratt certificate, 25 nodes, kernel-checked) |
| Every ChaCha20 kernel is the RFC block function (scalar ×2, vector ×4, 9-block interleaved, xor) | `CC.chacha2s_spec`, `chacha4Ks_spec`, `chacha4_spec`, `chacha9p_spec`, `xorPart_spec` | proven, all inputs |
| **`sha256` (one-shot export) is FIPS 180-4 SHA-256** | `Sha256.sha256_eq_fips` | proven, every message below 2^61 bytes |
| `sha256` traps `overflow` exactly from 2^61 bytes on | `Sha256.sha256_overflow` | proven (2^61 ≤ len < 2^64) |
| `sha256CompressHw` (the path the exports use), `compress`, `specCompress` all = FIPS compression | `compressHw_eq_fips`, `compress_eq_fips`, `specCompress_eq_fips` | proven (hw intrinsics as their reference bodies, see boundaries) |
| `K`, `IV` are FIPS 180-4 §4.2.2 / §5.3.3 | `Sha256.K_eq`, `IV_eq` | proven (`rfl`) |
| The specifications reproduce RFC 8439's own test vectors | `Rfc8439.Vectors.block_2_3_2`, `poly1305_2_5_2`, `aeadEncrypt_2_8_2`, `aeadDecrypt_2_8_2` | proven by kernel evaluation (`decide +kernel`) |

The main statements, verbatim (namespace `ChaChaPoly.AE` and `Sha256`):

```lean
theorem seal_spec (ct0 : Array UInt8) (tag0 : Vector UInt8 16) (key : Vector UInt8 32) (nonce : Vector UInt8 12) (aad pt : Array UInt8)
    (hsz : ct0.size = pt.size) (hpt : pt.size < 2^64) (haad : aad.size < 2^64) :
    chacha20poly1305_seal ct0 tag0 key nonce aad pt = .ok (Rfc8439.aeadEncrypt key nonce aad pt)

theorem open_spec (pt0 : Array UInt8) (tag : Vector UInt8 16) (key : Vector UInt8 32) (nonce : Vector UInt8 12) (aad ct : Array UInt8)
    (hsz : pt0.size = ct.size) (hct : ct.size ≤ 4294967295 * 64) (haad : aad.size < 2^64) :
    chacha20poly1305_open pt0 tag key nonce aad ct =
      .ok (if Rfc8439.poly1305Mac (Rfc8439.polyKey key nonce) (Rfc8439.macData aad ct) = tag
        then (true, Rfc8439.encrypt key 1 nonce ct) else (false, pt0))

theorem seal_open (key : Vector UInt8 32) (nonce : Vector UInt8 12) (aad pt : Array UInt8)
    (ct0 pt0 : Array UInt8) (tag0 : Vector UInt8 16)
    (hct0 : ct0.size = pt.size) (hpt0 : pt0.size = pt.size) (hpt : pt.size ≤ 4294967295 * 64)
    (haad : aad.size < 2^64) :
    ∃ ct tag, chacha20poly1305_seal ct0 tag0 key nonce aad pt = .ok (ct, tag) ∧
      (ct, tag) = Rfc8439.aeadEncrypt key nonce aad pt ∧
      chacha20poly1305_open pt0 tag key nonce aad ct = .ok (true, pt)

theorem sha256_eq_fips (out : Vector UInt8 32) (msg : Array UInt8) (hs : msg.size < 2 ^ 61) :
    sha256 out msg = .ok (FIPS.fipsSha256 msg.toList)
```

On the left of each statement is the model of the exported production function (bytes in, bytes
out, `Except Trap`), so each statement also shows that the function does not trap. On the right
are the specifications `Rfc8439.*` (`proofs/aead_sha256/Rfc8439.lean`) and `Sha256.FIPS.*`
(`proofs/aead_sha256/Fips180.lean`). Both are written from the standards and import nothing from
the model.

## The specifications

* **`Rfc8439.lean`**:
  * §2.1 `quarterRound`, with `rotl x n = (x <<< n) ||| (x >>> (32 − n))`.
  * §2.2 `qround`, and §2.3 `innerBlock` (column round, then diagonal round).
  * §2.3 `initState` (constants, key words little-endian, counter, nonce words) and `rounds` (10 × `innerBlock`).
  * §2.3 `block` (feed-forward, little-endian serialization).
  * §2.4 `keystream` / `encrypt`: byte i is xored with byte i % 64 of block counter + i/64. The counter is a 32-bit word, as in the RFC's pseudocode.
  * §2.5.1 `poly1305Mac`: clamp, 16-byte chunks with the 1-byte pad bit, `a = r·(a + n) mod p`, `(a + s) mod 2^128`, little-endian.
  * §2.6 `polyKey`, the first 32 bytes of block 0.
  * §2.8 `macData = aad ‖ pad16 ‖ ct ‖ pad16 ‖ le64 |aad| ‖ le64 |ct|`, `aeadEncrypt` (counter 1), and `aeadDecrypt`, which returns `none` on a tag mismatch.

  `aeadDecrypt_aeadEncrypt` proves the specification self-consistent. `Rfc8439Vectors.lean` checks the RFC's §2.3.2 block, §2.5.2 Poly1305 tag, and §2.8.2 ciphertext + tag + decryption in the kernel.
* **`Fips180.lean`**:
  * ROTR/SHR (§3.2), and Ch, Maj, Σ0, Σ1, σ0, σ1 (§4.1.2).
  * K (§4.2.2) and H(0) (§5.3.3) written out as hex.
  * The schedule W as the textbook recursion, and 64 rounds over the `Vars` record (§6.2.2).
  * Padding (§5.1.1), with `padZeros_spec`: the least number of zero bytes such that len + 1 + z ≡ 56 (mod 64).
  * Parsing into blocks (§5.2.1), the big-endian digest, and `fipsSha256`.

  Ten known-answer `#guard`s pass at build time: "abc", "", the 448- and 896-bit NIST examples, and 55, 56, 63, 64, 119 and 200 bytes of 'a'.

## Layer 1 — Poly1305 mod 2^130 − 5 (`Poly1305`, `PolyMac`, `Prime1305Cert`)

The accumulator is three 64-bit limbs, `val3 h = h0 + 2^64 h1 + 2^128 h2`. `r = r0 + 2^64 r1` is
clamped, and `s1 = r1 + (r1 >> 2)`, i.e. r1 pre-scaled by 5/4.

| # | Item | Theorem | Statement |
|---|---|---|---|
| 1 | Clamp | `clamp_eq`, `clamped` | `Rfc8439.clamp (leN ks 0 16) = (lo &&& 0x0ffffffc0fffffff) + 2^64 (hi &&& 0x0ffffffc0ffffffc)`; clamped limbs are < 2^60 and r1 ≡ 0 (mod 4) |
| 2 | Block step | `polyBlock_spec` | for h2 ≤ 4: result h2 ≤ 4 and `val3 out ≡ (val3 h + m + 2^128)·r (mod p)`. The proof is the exact identity `A·R = X + p·(a1 r1/4 + 2^64 a2 r1/4)` with the fold `2^130 ≡ 5`; every 64/128-bit intermediate is bounded, so nothing wraps |
| 3 | Whole blocks | `polyFull_spec` | the loop is the fold of the step over `blk m i = leN m (16i) 16` for i < len/16 |
| 4 | Padded tail | `polyPadded_spec` | as 3 for i < ⌈len/16⌉; the copy loop makes the last block the zero-padded tail |
| 5 | Tag | `writePolyTag_spec` | for f2 ≤ 4: the 16 little-endian bytes of `(val3 f mod p + k) mod 2^128`; the conditional subtraction of p is correct because `val3 f < 5·2^128 < 2p` |
| 6 | MAC over macData | `rfc_acc`, `mac_eq` | RFC 8439's accumulator over `macData aad ct` is the fold over the padded aad blocks, then the padded ct blocks, then the length block (`aad.len + 2^64 ct.len`). With 2 and 5 the production tag is `Rfc8439.poly1305Mac` |
| 7 | Prime | `prime_p1305` | `Prime (2^130 − 5)`: 25 Lucas certificates, re-checked by the kernel, generated by `pratt1305.py` (which reuses `proofs/curve25519/pratt.py`) |

## Layer 2 — ChaCha20 and the AEAD (`ChaCha*`, `Aead*`)

1. **Lanes.** `rot8` (a byte shuffle) rotates every lane of every vector left by 8
   (`ChaChaLanes.rot8_lane`; the in-file law `rot8_is_rotl` covers lane 2 of one vector only).
   `qr` and `qr2` are `Rfc8439.quarterRound` lane-wise (`qr_lane`, `qr2_lane_of`), and `qrs2` is
   two scalar quarter rounds (`qrs2_of`). `innerBlock_eq` expands `Rfc8439.innerBlock` into its eight quarter rounds.
2. **Kernels.** In every case the round loop simulates `Rfc8439.innerBlock` per lane, and the
   feed-forward and stores give `blockOf st c`, the RFC block of the input words with word 12 = c.
   * `chacha2s_spec`: blocks 0 and 1 in scalar registers.
   * `chacha4Ks_spec` / `chacha4_spec`: four blocks as vertical `Vec<U32,4>` lanes; the transposing `put4Ks`/`put4` stores are proven separately.
   * `chacha9p_spec`: two 4-way batches plus one scalar block, with 36 Poly1305 blocks of the previous chunk interleaved. The interleaved accumulator equals `polyFull … cb` exactly, or is unchanged when `skip`.
   * `xorPart_spec`: 16-byte vector chunks, then a scalar tail.
3. **Glue.**
   * `chachaState_eq`: the production state is `Rfc8439.initState key 0 nonce`.
   * `ksByte_eq`: the kernels' key stream is `Rfc8439.keystream`.
   * `ks_polyKey`: block 0 provides `Rfc8439.polyKey`.
   * `tag_diff`: the constant-time comparison `diff != 0` is `decide (tag ≠ expected)`.
   * `read_chunk` / `write_chunk`: a `sub`/`chunksExact` view and its `asplice` write-back.
4. **`open_spec`.** One Poly1305 pass over aad and ct, then the tag check. On a match, the decryption is
   `ct.len/256` chunks of `chacha4` (counter 1 + 4i) followed by `chacha4Ks` + `xorPart` on the
   tail. Invariant: the output prefix `[0, 256 j)` is `ct ⊕ keystream(1)`.
5. **`seal_spec`.** One proof covers both key-stream paths (`chacha2s` for at most 64 bytes, `chacha4Ks`
   otherwise) by proving the shared continuation once (`ite_bind_cases`). The steps are:
   * the head `min(n,192)` bytes, from key-stream bytes 64 on;
   * for n > 192, Poly1305 over the head;
   * the 576-byte loop. Invariant: the prefix `[0, 192 + 576 j)` is final, the accumulator has absorbed `12 + 36·(j−1)` blocks of the final ciphertext, and `cb` holds chunk j − 1;
   * both `big > 0` branches, through one script;
   * the 256-byte loop. Invariant: prefix `[0, 192 + big + 256 j)`, and `12 + big/16 + 16 j` blocks absorbed;
   * the tail (`chacha4Ks`, `xorPart`, zero-padded `polyPadded`) or no tail;
   * the length block and the tag (`tag_part`), and the tag copy to the output (`tag_copy`).

## Layer 3 — SHA-256 (`Fips180`, `Sha256Compress`, `Sha256Main`)

| # | Item | Theorem |
|---|---|---|
| 1 | Constants | `K_eq : K = FIPS.K`, `IV_eq : IV = FIPS.H0` |
| 2 | Specification-style compression | `specCompress_eq_fips : specCompress st blk = FIPS.fipsCompress st blk` (all st, blk) |
| 3 | Portable compression (16-word rolling window, renaming) | `compress_eq_specCompress`, `compress_eq_fips` |
| 4 | Hardware-intrinsic compression (the path the exports use) | `compressHw_eq_specCompress`, `compressHw_eq_fips`. The intrinsics are taken as their reference bodies, see boundaries |
| 5 | One-shot hash | `sha256_eq_fips` (len < 2^61), `sha256_overflow` (2^61 ≤ len < 2^64 ⇒ `.error .overflow`); pieces `pad_ok`, `finish_ok`, `lastByte_eq`, `blockAt_msg`, `writeDigest_eq` |

The in-file Lean proofs of `compress_spec` and `compressHw_spec` depend on the `kernel.*` axioms
of the `proof by bv` laws (`schedule_spec`, `bigSigma0_spec`, …). `Sha256Compress` re-proves
these facts in Lean instead: Σ/σ by `rfl`, Ch/Maj bit by bit, the schedule by commutativity. As a
result none of the theorems here depends on a `kernel.*` axiom.

## Receipts

`SKIP_BUILD=1 proofs/aead_sha256/check.sh` (clever built from this branch, `Build completed
successfully`), verbatim, apart from the per-law hash prefixes:

```
== 1. models (clever lean)
  Functions: 67, laws: 3, unproved laws (by sorry): none
  Functions: 80, laws: 9, unproved laws (by sorry): none
== 2. clever prove (fresh cache)
proven (clever kernel)  poly_fold  [sha256:632941bfd1fe…; bv]
proven (clever kernel)  clamp_s1  [sha256:392dc0bfc889…; bv]
proven         rot8_is_rotl  [sha256:1f2647a95834…; axioms: propext, Quot.sound]
3 laws; Lean 4.34.0 ran
wrote out/aead_sha256/chacha20poly1305.proofs.json
proven (clever kernel)  ch_spec  [sha256:fa26edf28c75…; bv]
proven (clever kernel)  maj_spec  [sha256:267ba75aff3b…; bv]
proven (clever kernel)  bigSigma0_spec  [sha256:6ec81beed802…; bv]
proven (clever kernel)  bigSigma1_spec  [sha256:31a255528718…; bv]
proven (clever kernel)  smallSigma0_spec  [sha256:3cc57df8095f…; bv]
proven (clever kernel)  smallSigma1_spec  [sha256:cc0a391f5e29…; bv]
proven (clever kernel)  schedule_spec  [sha256:c1f12b14d4f7…; bv]
proven         round.ensures.0  [sha256:0344f46f26d6…; axioms: propext, Classical.choice, Quot.sound]
proven         compress_spec  [sha256:f25b0ccaae46…; axioms: propext, Classical.choice, Quot.sound, Model.kernel.schedule_spec]; uses schedule_spec (clever kernel)
proven         compressHw_spec  [sha256:1146ee3b6f1e…; axioms: propext, Classical.choice, Quot.sound, Model.kernel.bigSigma0_spec, Model.kernel.bigSigma1_spec, Model.kernel.schedule_spec, Model.kernel.smallSigma0_spec, Model.kernel.smallSigma1_spec]; uses bigSigma0_spec, bigSigma1_spec, schedule_spec, smallSigma0_spec, smallSigma1_spec (clever kernel)
10 laws; Lean 4.34.0 ran
wrote out/aead_sha256/sha256.proofs.json
== 3. compile models and proofs (lake env lean)
  Prime1305Cert: 1 s
  Rfc8439: 0 s
  Rfc8439Vectors: 74 s
  PolyTac: 1 s
  Bytes: 1 s
  Poly1305: 2 s
  Fips180: 5 s
  Sha256Compress: 21 s
  Sha256Main: 2 s
  ChaChaDefs: 0 s
  ChaChaLanes: 2 s
  ChaChaStore: 1 s
  ChaChaXor: 0 s
  ChaCha4: 4 s
  ChaCha2s: 14 s
  ChaCha9pLemmas: 1 s
  ChaCha9p: 12 s
  ChaCha20: 1 s
  PolyMac: 1 s
  AeadCommon: 5 s
  AeadOpen: 1 s
  AeadSealLemmas: 1 s
  AeadSeal: 176 s
  AeadMain: 2 s
== 4. axiom audit
  311 theorems, axioms ⊆ {propext, Classical.choice, Quot.sound}
== 5. source grep
  no sorry / axiom / native_decide / bv_decide
OK (386 s)
```

Axiom audit (`out/aead_sha256/axioms.txt`, one `#print axioms` per theorem of every module):
* 288 theorems depend on exactly `[propext, Classical.choice, Quot.sound]` or a subset of it.
* 23 theorems depend on no axioms.
* None mentions `sorryAx`, `Lean.ofReduceBool` or a `kernel.*` law.

The headline theorems:

```
'P1305Prime.prime_p1305' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rfc8439.aeadDecrypt_aeadEncrypt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Rfc8439.Vectors.block_2_3_2' depends on axioms: [propext, Quot.sound]
'ChaChaPoly.P1305.polyBlock_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChaChaPoly.P1305.mac_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChaChaPoly.CC.xorPart_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChaChaPoly.CC.chacha4Ks_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChaChaPoly.CC.chacha4_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChaChaPoly.CC.chacha2s_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChaChaPoly.CC.chacha9p_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChaChaPoly.AE.open_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChaChaPoly.AE.seal_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChaChaPoly.AE.seal_open' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChaChaPoly.AE.open_rejects' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChaChaPoly.AE.open_accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ChaChaPoly.AE.no_trap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sha256.specCompress_eq_fips' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sha256.compressHw_eq_fips' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sha256.sha256_eq_fips' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Some big numbers are evaluated by the Lean kernel (`decide`, `decide +kernel`; GMP-backed `Nat`),
not by compiled code: the Pratt certificate's modular exponentiations and the RFC vectors' 20-round
blocks and Poly1305.

Differential tests, run with the compiler built from this branch:

| Check | Result |
|---|---|
| `SKIP_BUILD=1 tests/run.sh chacha20poly1305 sha256` | `lib/crypto/chacha20poly1305.clvr` check 2/2, interp 20/20, C/wasm/JS 66/66 each; `lib/crypto/sha256.clvr` check 2/2, interp 154/154, C/wasm/JS 414/414 each; `sha256Rounds4` / `sha256Sched4`: 10000 records, hw = no-hw = x86 = model |
| `SKIP_BUILD=1 tests/run.sh --targets lean chacha20poly1305 sha256` (the vectors on the Lean model the theorems are about) | chacha20poly1305 lean 8/8, sha256 lean 8/8 |
| — both runs, other sections | 37/39 sections pass. The 2 failures are the same as on the Curve25519 branch: wasm `--direct` SIMD lowering (`tests/wasm_direct`; `tests/sec/check_tbl16.py`: "wasm --direct (SIMD): no i8x16.swizzle"). They are unrelated to these files and independent of this branch, which touches nothing but `proofs/` and this report |
| `clever secrets` on both files | constant-time `Secret<T>` report, exit 0 |
| `clever c … --require-noabort` on both files | exit 0 |
| `clever c … --tv=strict` on both files | exit 0 |

## Boundaries (what is *not* proven, stated exactly)

1. **The model.** The theorems are about the Lean model `clever lean` emits. That the model agrees
   with the C, wasm and JS the compiler generates is the compiler's own obligation (its proofs,
   translation validation, the differential tests above), not shown here. The same boundary holds for the Curve25519 proofs.
2. **SHA-256 hardware instructions.** `sha256CompressHw` is proven with the intrinsics
   `sha256Rounds4` / `sha256Sched4` as their reference bodies, which is how the model, the
   interpreter and the no-hw C build define them. That the Arm SHA256H/H2/SU0/SU1 instructions
   compute those bodies is assumed (SPEC-v1 §8.4). It is tested: 10000 records each, hw = no-hw = x86 = model, as reported by `tests/run.sh`.
3. **Lengths.**
   * `seal_spec` needs `pt.len < 2^64` and `aad.len < 2^64`, so that `UInt64.ofNat` of the sizes is exact.
   * `open_spec` needs its own precondition, `ct.len ≤ (2^32−1)·64`. Otherwise the model traps `contract`, as the source's `requires` says.
   * Both need `pt.len == ct.len`, the `requires` of both exports.
   * The block counter is 32 bits and wraps in both the production code and the specification. For a seal of more than (2^32−1)·64 bytes, `seal_spec` still holds (it equals `Rfc8439.aeadEncrypt` with a wrapped counter), but RFC 8439 itself forbids such messages.
   * `sha256_eq_fips` needs `len < 2^61`; `sha256_overflow` covers `2^61 ≤ len < 2^64`.
4. **SHA-256 exports not covered.**
   * The streaming API (`sha256_init`, `sha256_update`, `sha256_final`) has no theorem.
   * The test-only exports `sha256_portable` and `sha256_spec` have no export-level theorem. Their compression functions are proven equal to FIPS (rows 2–3 above), but their framing code is not: `sha256_portable` has its own block loop around `pad`, and `sha256_spec` inlines its own padding.
5. **Poly1305 on arbitrary messages.** The production code only ever MACs `macData`, whose blocks are
   all 16 bytes after zero-padding. The theorems relate it to `Rfc8439.poly1305Mac` on `macData`
   (`mac_eq`). General Poly1305 with a short last block and its 0x01 pad byte is specified
   (`Rfc8439.poly1305Mac`, checked on §2.5.2) but is not a production code path, so no production theorem covers it.
6. **Timing.** The tag comparison is proven to be the right predicate (`tag_diff`). That it, and
   everything else, runs in constant time is not a Lean theorem. `clever secrets` checks the `Secret<T>` discipline (no secret-dependent branch, index or trap) and lists what it assumes: data-independent multiply, shift and vector timing; speculation and cache state are not claimed.
7. **Specifications.** `Rfc8439.lean` and `Fips180.lean` are hand-written from the standards and
   are the trusted statement of "correct". They are checked against the RFC's own vectors (kernel)
   and NIST/`shasum` known answers (`#guard`), and their small definitions are meant to be read next to the standard.
8. **Trusted base.** The Lean 4.34.0 kernel (including GMP-accelerated `Nat`), `propext`,
   `Classical.choice`, `Quot.sound`. `proofs/curve25519/Prime25519.lean` (the generic
   Lucas–Pocklington theorem) is compiled and audited as part of the Curve25519 proofs. Primality of 2^130 − 5 is proven for completeness; the correctness theorems do not depend on it.
9. **Proof engineering.**
   * `AeadSeal.seal_spec` is a single large proof. It needs `maxHeartbeats 20000000`, finite, and takes about 3 minutes.
   * `ChaCha2s` and `ChaCha9p` use `maxHeartbeats` 4000000 and 2000000.
   * No `sorry`, `axiom`, `native_decide` or `bv_decide` anywhere (`check.sh` step 5).
