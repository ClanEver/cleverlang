# Cryptography tests

Known-answer tests for the primitives in `lib/crypto/`. `tests/run.sh` runs them with the
rest of the differential suite: for `lib/crypto/NAME.clv` the calls in
`tests/crypto/NAME.expect` run on every target (interpreter, C, wasm, wasm-direct, Lean
model) and the calls in `tests/crypto/NAME.native.expect`, which are too many or too long
for the interpreter, on C and both wasm routes only.

Expected values never come from Clever (SPEC-v1 §1.2 rule 5). Each `NAME_ref.py` holds the
published vectors, an independent Python model of the primitive, and writes the `.expect`
files; it refuses to write them unless the model reproduces every published vector.
`tests/run.sh` fails when a committed `.expect` file differs from what the script prints.

| File | Source |
|---|---|
| `vectors/x25519_test.json`, `vectors/ed25519_test.json` | Project Wycheproof, `testvectors_v1/`, github.com/C2SP/wycheproof at commit d5f724a21e449bbf8f142e032a6bf86884f2851c (Apache-2.0), unmodified |
| `x25519_ref.py` | RFC 7748 §5.2 (two function vectors, the iteration after 1 and 1000 steps) and §6.1 (the Diffie-Hellman example); the model is the RFC's pseudocode |
| `vectors/rfc8032_ed25519.json` | RFC 8032 §7.1, the five Ed25519 vectors, extracted from https://www.rfc-editor.org/rfc/rfc8032.txt |
| `pasta_ref.py` | Python integers modulo the two Pasta primes: multiply, square, add and subtract on edge values and seeded random values (no published vectors exist for bare field arithmetic) |
| `vesta_ref.py` | The Vesta curve in affine coordinates on Python integers (chord-and-tangent, double-and-add), independent of the GLV, Booth and bucket structure under test; points lifted from small x |
| `tests/vectors/nist-sha/` | NIST CAVP, the byte-oriented SHA-256 and SHA-512 response files (`shabytetestvectors.zip`: ShortMsg, LongMsg, Monte), unmodified; the LongMsg files gzipped |
| `sha256_ref.py`, `sha512_ref.py` | Both through `sha2_model.py`: every ShortMsg vector and four LongMsg ones (checked against hashlib), block-boundary lengths through the one-shot, specification-style and portable exports, and streaming sequences whose context bytes come from a FIPS 180-4 model checked against hashlib. `sha2_kat.py` runs the complete NIST files, every length up to three blocks and the 100,000-hash Monte Carlo test on C (also under ASan and UBSan; on arm64 also with the SHA instructions and with `-DCLEVER_NO_HW`, SPEC-v1 §8.4) and wasm |
| `ed25519_ref.py` | The RFC 8032 and Wycheproof vectors above; FIPS 180-4 SHA-512 examples and Python's `hashlib`; the model is the reference code of RFC 8032 §6. It also prints the constant tables of `lib/crypto/ed25519.clv` (`consts`) |
| `keccak_ref.py` | Python's `hashlib` (OpenSSL) for SHA3-256/512 and SHAKE128/256, including the NIST example digests of "" and "abc"; the permutation and the sponge states between block calls come from a model that follows FIPS 202 §3.2 and is checked against `hashlib` |
| `vectors/mlkem768_acvp.json` | NIST ACVP, github.com/usnistgov/ACVP-Server `gen-val/json-files/ML-KEM-keyGen-FIPS203` and `ML-KEM-encapDecap-FIPS203` at commit 15c0f3deeefbfa8cb6cd32a99e1ca3b738c66bf0: the five ML-KEM-768 test groups (25 key generations, 25 encapsulations, 10 decapsulations with valid and modified ciphertexts, 10 + 10 key checks), prompt and expected results joined by `tcId`, values unmodified |
| `mlkem768_ref.py` | FIPS 203 Algorithms 5-18 as a textbook Python model (exact modular arithmetic, `pow` for the roots, `hashlib` for the hashes); it must reproduce all 80 ACVP vectors before it writes anything. `mlkem768.expect` runs one vector of each kind on every target, `mlkem768.native.expect` all of them plus model-generated round trips with all-zero and all-ones randomness and one-bit ciphertext changes (implicit rejection) |
| `blake2b_ref.py` | RFC 7693: Appendix A (BLAKE2b-512 of "abc") and Appendix E (the self-test's 32-byte hash of 48 keyed and unkeyed digests); the model is the RFC's pseudocode (§3), cross-checked with Python's `hashlib.blake2b` on every call. `lib/crypto/blake2b.clv` builds its digests in growable `Bytes` (SPEC-v3 §2); the self-test collects all 48 in one buffer |
| `montfield_ref.py` | Python integers modulo eleven published primes (secp256k1, P-256, 2^255 - 19, P-224, Pasta's p, BLS12-381's r and p, P-384, Ed448's p, 2^512 - 569, P-521), N = 4 to 9 limbs: every operation of `MontField` (add, sub, mul, square, negation, both inversions, square roots by an independent Tonelli-Shanks, Legendre symbols, exponentiation, the encoding round trip) on edge and seeded random values; the primes are checked by Miller-Rabin |
| `vectors/ecdsa_secp256k1_sha256_p1363_test.json`, `vectors/ecdsa_secp256r1_sha256_p1363_test.json`, `vectors/ecdsa_secp384r1_sha384_p1363_test.json`, `vectors/ecdh_secp256r1_ecpoint_test.json`, `vectors/ecdh_secp384r1_ecpoint_test.json` | Project Wycheproof, `testvectors_v1/`, same commit as above, unmodified |
| `vectors/rfc8032_ed448.json`, `vectors/ed448_test.json`, `vectors/x448_test.json` | RFC 8032 §7.4, the nine Ed448 vectors (one with a context), extracted from https://www.rfc-editor.org/rfc/rfc8032.txt; Project Wycheproof `testvectors_v1/`, same commit as above, unmodified |
| `ecdsa_ref.py` | The Wycheproof ECDSA (P1363 signatures) and ECDH (SEC 1 point encodings) vectors above for secp256k1, P-256 and P-384, with SEC 2 / FIPS 186-4 curve parameters; the model is textbook affine arithmetic (SEC 1 §2.3.4 decoding, §4.1.4 verification) and must agree with every Wycheproof verdict; `acceptable` ECDH cases (compressed points) are answered by the model. Signatures of the wrong size (Wycheproof `SignatureSize`, all invalid) cannot be passed and are not called |
| `bls12381_ref.py` | The BLS12-381 parameters and generators of draft-irtf-cfrg-pairing-friendly-curves-11 §4.2.1 (checked on their curves and of order r) and one published pairing value, zkcrypto/bls12_381's `Gt::generator` (src/pairings.rs at commit 24f6b89ce9060303f0986ab0f22db423104927cf, = e(G1, G2), copied into the script unmodified). The model shares nothing with the tower under test: Fp12 = Fp[X] / (X^12 - 2 X^6 + 2), G2 untwisted into E(Fp12), the textbook Miller loop in affine coordinates and the final exponent 3 (p^12 - 1) / r as one power; it asserts bilinearity, e^r = 1, non-degeneracy and the published value. Scalar multiples of both generators, pairings of multiples (`bls_pairing`, `bls_pair` from encodings) and rejected encodings |
| `ed448_ref.py` | The RFC 8032 and Wycheproof Ed448 vectors above and `hashlib`'s SHAKE256; the model is RFC 8032 §6's reference code transcribed for Ed448 (§5.2), with the §5.2.3 decoder and the cofactored §5.2.7 check, and must agree with every verdict (and derive each RFC public key from its secret) before it writes anything. Signatures that are not 114 bytes and keys that are not 57 cannot be passed and are not called (Wycheproof marks them invalid); `ed448_mulb` ([k] B) on edge and random scalars |
| `x448_ref.py` | RFC 7748 §5.2 (the X448 function vectors, the iteration after 1 and 1000 steps) and §6.2 (the Diffie-Hellman example), every Wycheproof X448 and X25519 case with a key of the right size, and edge u-coordinates; the model is RFC 7748 §5's pseudocode. Runs the generic ladder (`lib/crypto/montcurve.clv`) for X448 and, as a second instance, X25519 |

`lib/crypto/safegcd.clv` defines only `module Safegcd` and has no exports, so
`tests/crypto/safegcd.expect` holds no calls. Its instances are tested by
`tests/cases/gen_safegcd` (three moduli, both inversions, against Python's `pow`, model in
`tests/models/expects/generics.py`) and through `x25519.clv` and `vesta.clv`. The same holds for the
curve kit's modules (SPEC-v3 §16): `weierstrass.clv`, `towers.clv`, `edwards.clv` and
`montcurve.clv` are tested through their instances in `ecdsa.clv`, `bls12381.clv`,
`ed448.clv` and `x448.clv`, and their `.expect` files say so.

Wycheproof's Ed25519 set has 210 cases. Twelve have a signature that is not 64 bytes long
and cannot be passed to an export that takes `&Array<U8, 64>`; the other 198 run. The 29
cases it marks `acceptable` (public keys of small or mixed order) are valid under RFC 8032
§5.1.7, which is what `ed25519_verify` implements, so they are expected to verify.
