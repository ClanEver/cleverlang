#!/usr/bin/env python3
"""Expected values for lib/crypto/pasta.clvr (SPEC-v1 §1.2 rule 5: never from Clever).

The model is Python integer arithmetic modulo the two Pasta primes. The exports take and
return canonical integers as four little-endian 64-bit limbs; Montgomery form is internal.
Cases: 0, 1, 2, m-1, m-2, values near 2^254, 2^128 +- 1, limbs of all ones below m, and
seeded random values; every pair for add, sub and mul, every value for sq. `fp_consts` and
`fq_consts` return the constants the compiler computes with `const fun`s (SPEC-v2 §3.5):
-m^-1 mod 2^64 and R^2 mod m (R = 2^256), here from Python's `pow`.

  python3 tests/models/crypto/pasta_ref.py expect   # tests/crypto/pasta.expect (all targets)
  python3 tests/models/crypto/pasta_ref.py native   # tests/crypto/pasta.native.expect (C, wasm)
"""
import random
import sys

FIELDS = {
    "fp": 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001,
    "fq": 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001,
}
ZERO = "[0,0,0,0]"


def limbs(x):
    return [(x >> (64 * i)) & (2**64 - 1) for i in range(4)]


def arr(x):
    return "[" + ",".join(str(v) for v in limbs(x)) + "]"


def show(x):
    return "[" + ", ".join(str(v) for v in limbs(x)) + "]"


def edge(m):
    return [0, 1, 2, m - 1, m - 2, m // 2, (m + 1) // 2, 2**254 - 1, 2**254, 2**128 - 1, 2**128,
            2**128 + 1, 2**64 - 1, 2**192 - 1, m - 2**128]


def consts(name, m):
    pinv = -pow(m, -1, 2**64) % 2**64
    r2 = pow(2, 512, m)
    return f">>> {name}_consts\n[{pinv}, " + ", ".join(str(v) for v in limbs(r2)) + "]"


def cases(name, m, values):
    out = [consts(name, m)]
    for a in values:
        out.append(f">>> {name}_sq {ZERO} {arr(a)}\n()\nout = {show(a * a % m)}")
    for a in values:
        for b in values:
            out.append(f">>> {name}_mul {ZERO} {arr(a)} {arr(b)}\n()\nout = {show(a * b % m)}")
            out.append(f">>> {name}_add {ZERO} {arr(a)} {arr(b)}\n()\nout = {show((a + b) % m)}")
            out.append(f">>> {name}_sub {ZERO} {arr(a)} {arr(b)}\n()\nout = {show((a - b) % m)}")
    return out


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "expect"
    lines = []
    for name, m in FIELDS.items():
        if mode == "expect":
            vals = [0, 1, m - 1, 2**254 - 1, 2**128 + 1]
        else:
            rng = random.Random(f"pasta-{name}")
            vals = edge(m) + [rng.randrange(m) for _ in range(25)]
        lines += cases(name, m, vals)
    print("\n".join(lines))


main()
