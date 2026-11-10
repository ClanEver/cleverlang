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
