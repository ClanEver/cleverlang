#!/usr/bin/env python3
"""Python reference for Poseidon2 (Goldilocks, width 12): Plonky3's instance
(`default_goldilocks_poseidon2_12`, p3-goldilocks 0.8.0), with the constants of
tests/vectors/poseidon2_constants.json.

Initial external linear layer, 4 initial external rounds, 22 internal rounds, 4 terminal
external rounds (the round structure of the Poseidon2 paper, eprint 2023/323). `check`
compares it with the outputs Plonky3 itself produced (tests/vectors/poseidon2_perm_vectors.txt);
`expect` and `expect-lazy` print the expected outputs of examples/poseidon2.clvr and
examples/poseidon2_lazy.clvr.

  python3 tests/models/poseidon2_ref.py perm N          # N chained perms from [0..11], 12 lines
  python3 tests/models/poseidon2_ref.py check           # compare with tests/vectors/poseidon2_perm_vectors.txt
"""
import json
import os
import sys

ROOT = next(p for p in __import__("pathlib").Path(__file__).resolve().parents
            if (p / "lakefile.toml").exists()).as_posix()
P = 2**64 - 2**32 + 1
C = json.load(open(os.path.join(ROOT, "tests", "vectors", "poseidon2_constants.json")))
INT = [x % P for x in C["INTERNAL_CONSTANTS"]]
DIAG = [x % P for x in C["MATRIX_DIAG"]]
INI = [x % P for x in C["INITIAL_EXTERNAL_CONSTANTS"]]
TER = [x % P for x in C["TERMINAL_EXTERNAL_CONSTANTS"]]


def exp7(x):
    return pow(x, 7, P)


def mat4(x):
    t01 = (x[0] + x[1]) % P
    t23 = (x[2] + x[3]) % P
    t0123 = (t01 + t23) % P
    t01123 = (t0123 + x[1]) % P
    t01233 = (t0123 + x[3]) % P
    y3 = (t01233 + 2 * x[0]) % P
    y1 = (t01123 + 2 * x[2]) % P
    y0 = (t01123 + t01) % P
    y2 = (t01233 + t23) % P
    return [y0, y1, y2, y3]


def ext_linear(s):
    s = mat4(s[0:4]) + mat4(s[4:8]) + mat4(s[8:12])
    sums = [(s[k] + s[k + 4] + s[k + 8]) % P for k in range(4)]
    return [(s[i] + sums[i % 4]) % P for i in range(12)]


def int_linear(s):
    acc = sum(s) % P
    return [(s[i] * DIAG[i] + acc) % P for i in range(12)]


def ext_round(s, rc):
    return ext_linear([exp7((s[i] + rc[i]) % P) for i in range(12)])


def int_round(s, rc):
    s = list(s)
    s[0] = exp7((s[0] + rc) % P)
    return int_linear(s)


def permute(s):
    s = ext_linear(list(s))
    for r in range(4):
        s = ext_round(s, INI[12 * r:12 * r + 12])
    for r in range(22):
        s = int_round(s, INT[r])
    for r in range(4):
        s = ext_round(s, TER[12 * r:12 * r + 12])
    return s


def chain(n, s=None):
    s = list(range(12)) if s is None else list(s)
    for _ in range(n):
        s = permute(s)
    return s


def read_vectors():
    out = {}
    for line in open(os.path.join(ROOT, "tests", "vectors", "poseidon2_perm_vectors.txt")):
        line = line.strip()
        if not line.startswith("perm"):
            continue
        head, vals = line.split(":", 1)
        out[int(head.split()[1])] = [int(v) for v in vals.split()]
    return out


def expect():
    """examples/poseidon2.expect: small calls that also run in the interpreter."""
    out = []

    def call(head, val):
        out.append(">>> " + head)
        out.append(val)

    for n, i in [(0, 0), (0, 11)] + [(1, i) for i in range(12)] + [(2, 5), (3, 11)]:
        call(f"perm_chain_out {n} {i}", str(chain(n)[i]))
    call("perm_chain_out 1 12", "trap: index out of bounds")
    call("perm_chain_out 0 4294967295", "trap: index out of bounds")
    for n in [0, 1, 2]:
        x = 0
        for v in chain(n):
            x ^= v
        call(f"perm_chain_xor {n}", str(x))
        call(f"perm_chain_xor_fast {n}", str(x))
    for n, i in [(0, 3), (1, 0), (1, 11), (2, 7)]:
        call(f"perm_chain_out_fast {n} {i}", str(chain(n)[i]))
    call("perm_chain_out_fast 1 12", "trap: index out of bounds")
    for seed, i in [(0, 0), (5, 3), (P - 1, 0), (P - 1, 11), (2**64 - 1, 7)]:
        x = seed % P
        call(f"perm_seed_out {seed} {i}", str(permute([(x + j) % P for j in range(12)])[i]))
    s = "[" + ",".join(str(i) for i in range(12)) + "]"
    call(f"permuted {s}", "[" + ", ".join(str(v) for v in chain(1)) + "]")
    print("\n".join(out))


def expect_lazy():
    """examples/poseidon2_lazy.expect: every output element and the xor, for 0, 1 and 3
    chained permutations."""
    out = []
    for n in (0, 1, 3):
        s = chain(n)
        for i in range(12):
            out += [f">>> perm_chain_out_fast {n} {i}", str(s[i])]
        x = 0
        for v in s:
            x ^= v
        out += [f">>> perm_chain_xor_fast {n}", str(x)]
    print("\n".join(out))


def main(argv):
    if argv == ["expect"]:
        expect()
        return 0
    if argv == ["expect-lazy"]:
        expect_lazy()
        return 0
    if len(argv) >= 2 and argv[0] == "perm":
        for v in chain(int(argv[1])):
            print(v)
        return 0
    if argv and argv[0] == "check":
        bad = 0
        for n, want in sorted(read_vectors().items()):
            got = chain(n)
            ok = got == want
            bad += not ok
            print(f"perm {n}: {'ok' if ok else 'MISMATCH'}")
        return 1 if bad else 0
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
