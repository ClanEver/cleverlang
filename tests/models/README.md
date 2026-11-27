# Reference models

Independent Python models of what Clever programs compute. Expected outputs (`.expect` files)
are generated from these, never from the compiler's own output.

- `expects/`: one module per feature owner, read by `tools/gen_case_expects.py`, for
  `tests/cases/*.clvr`.
- `crypto/`: models of `lib/crypto/` (`NAME_ref.py expect` prints `tests/crypto/NAME.expect`).
- `*_ref.py`: models of the programs in `examples/`; `floatmodel.py` and `mathref.py` are the
  IEEE 754 and `lib/std/math` references the other models use.

Recorded vectors (NIST, Wycheproof, ACVP, RFCs, Poseidon2) are in `tests/vectors/`.
