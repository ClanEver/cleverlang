#!/usr/bin/env python3
"""Expected outputs of examples/mont.clvr, from Python big integers.

`montN(r, a, b)` must set r = a * b * R^-1 mod p with R = 2^(64 N); `add4` / `sub4` are the
modular sum and difference. The inputs are reduced (< p), as the functions require. The
constants of the source (P4, INV4, P6, INV6) are checked against the same definitions.

  python3 tests/models/mont_ref.py            # print examples/mont.expect
  python3 tests/models/mont_ref.py bench N    # one `fn args` line per random multiplication (benchmarks)
"""
import random
import re
import sys
import os

ROOT = next(p for p in __import__("pathlib").Path(__file__).resolve().parents
            if (p / "lakefile.toml").exists()).as_posix()
R_FR = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001
P_FQ = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
M64 = (1 << 64) - 1


def limbs(x, n):
    return [(x >> (64 * i)) & M64 for i in range(n)]


def show(ls):
    return "[" + ",".join(str(v) for v in ls) + "]"


def render(ls):
    return "[" + ", ".join(str(v) for v in ls) + "]"


def check_constants():
    src = open(os.path.join(ROOT, "examples", "mont.clvr")).read()
    for name, p, n in (("4", R_FR, 4), ("6", P_FQ, 6)):
        m = re.search(r"const P%s: Array<U64, %d> =\s*\[([^\]]*)\]" % (name, n), src)
        got = [int(x.strip(), 16) for x in m.group(1).split(",")]
        assert got == limbs(p, n), f"P{name} in examples/mont.clvr is not the modulus"
        inv = int(re.search(r"const INV%s: U64 = (0x[0-9a-f]+)" % name, src).group(1), 16)
        assert inv == (-pow(p, -1, 1 << 64)) % (1 << 64), f"INV{name} is not -p^-1 mod 2^64"


def inputs(p, seed):
    rng = random.Random(seed)
    xs = [0, 1, 2, p - 1, p - 2, (p - 1) // 2, (1 << 64) - 1, 1 << 64, (1 << 128) + 5]
    pairs = [(a, b) for a in xs[:6] for b in xs[:6]]
    pairs += [(rng.randrange(p), rng.randrange(p)) for _ in range(24)]
    pairs += [(xs[6], xs[7]), (xs[8], xs[8]), (p - 1, xs[8])]
    return pairs


def main(argv):
    check_constants()
    out = []
    for fn, p, n in (("mont4", R_FR, 4), ("mont6", P_FQ, 6)):
        rinv = pow(1 << (64 * n), -1, p)
        for a, b in inputs(p, n):
            out.append(f">>> {fn} {show([0] * n)} {show(limbs(a, n))} {show(limbs(b, n))}")
            out.append("()")
            out.append(f"r = {render(limbs(a * b * rinv % p, n))}")
    for fn, op in (("add4", lambda a, b: (a + b) % R_FR), ("sub4", lambda a, b: (a - b) % R_FR)):
        for a, b in inputs(R_FR, 40)[:48]:
            out.append(f">>> {fn} {show([0] * 4)} {show(limbs(a, 4))} {show(limbs(b, 4))}")
            out.append("()")
            out.append(f"r = {render(limbs(op(a, b), 4))}")
    sys.stdout.write("\n".join(out) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
