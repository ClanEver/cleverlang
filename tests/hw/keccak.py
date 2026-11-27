#!/usr/bin/env python3
"""The Keccak intrinsics with and without the SHA-3 instructions against the model (SPEC-v1 §8.4).

The prelude intrinsics keccakP1600 and keccakP1600x2 (Clever/Prelude/hw.clvr; their
hardware arms in Clever/Prim/Hw.lean use EOR3, RAX1, XAR and BCAX under
__ARM_FEATURE_SHA3) are exported by tests/hw/keccak_kernel.clvr, whose C is built twice:

  hw     clang -O2 for a CPU with the extensions (on arm64: -march=armv8.2-a+sha2+sha3);
         the build log (-DCLEVER_HW_REPORT) must name the instructions for both
  no-hw  the same with -DCLEVER_NO_HW: the reference bodies (the scalar FIPS 202 round)

Both run on N seeded pairs of random states (edge states first: all zero, all ones, one
top bit, alternating), through keccakP1600x2 pair by pair and through keccakP1600 state by
state, and must agree with each other and with the independent Python model of FIPS 202
§3.2 in tests/models/crypto/keccak_ref.py. The interpreter (the reference semantics) must agree
on the first INTERP pairs.

  python3 tests/hw/keccak.py [-n 10000] [--interp 10] [--seed 0x5eed]

Exit 1 on any mismatch.
"""
import argparse
import os
import platform
import random
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
OUT = os.path.join(ROOT, "out", "hw")
CLEVER = os.path.join(ROOT, ".lake", "build", "bin", "clever")
ARM64 = platform.machine() in ("arm64", "aarch64")
HW_ARCH = ["-march=armv8.2-a+sha2+sha3"] if ARM64 else []
sys.path.insert(0, os.path.join(ROOT, "tests", "models", "crypto"))
from keccak_ref import _keccak_f as keccak_f  # noqa: E402  (the model, without memoization)

M64 = (1 << 64) - 1

DRIVER = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
void keccak_x1(uint8_t *s);
void keccak_x2(uint8_t *s0, uint8_t *s1);
/* driver x1|x2 IN OUT: IN holds pairs of 200-byte states; OUT gets them permuted */
int main(int argc, char **argv) {
  if (argc != 4) return 2;
  int two = !strcmp(argv[1], "x2");
  argv++;
  FILE *f = fopen(argv[1], "rb");
  if (!f) return 2;
  fseek(f, 0, SEEK_END);
  long n = ftell(f);
  fseek(f, 0, SEEK_SET);
  uint8_t *b = malloc((size_t)n + 1);
  if (fread(b, 1, (size_t)n, f) != (size_t)n) return 2;
  fclose(f);
  for (long k = 0; k + 400 <= n; k += 400) {
    if (two) keccak_x2(b + k, b + k + 200);
    else { keccak_x1(b + k); keccak_x1(b + k + 200); }
  }
  f = fopen(argv[2], "wb");
  if (!f || fwrite(b, 1, (size_t)n, f) != (size_t)n) return 2;
  fclose(f);
  return 0;
}
"""


def sh(cmd):
    p = subprocess.run(cmd, capture_output=True, text=True)
    return p.returncode, p.stdout, p.stderr


def pack(st):
    return b"".join(x.to_bytes(8, "little") for x in st)


def unpack(b):
    return [int.from_bytes(b[i:i + 8], "little") for i in range(0, 200, 8)]


def states(rng, n):
    edge = [[0] * 25, [M64] * 25, [1 << 63] * 25, [M64 if i % 2 else 0 for i in range(25)],
            [0x0123456789ABCDEF * (i + 1) & M64 for i in range(25)]]
    out = list(edge)
    while len(out) < n:
        out.append([rng.getrandbits(64) for _ in range(25)])
    return out[:n]


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("-n", type=int, default=10000, help="pairs of states")
    ap.add_argument("--interp", type=int, default=10, help="pairs the interpreter checks")
    ap.add_argument("--seed", type=lambda s: int(s, 0), default=0x5EED)
    o = ap.parse_args(argv)
    os.makedirs(OUT, exist_ok=True)
    cfile = os.path.join(OUT, "keccak.c")
    code, _, err = sh([CLEVER, "c", os.path.join(HERE, "keccak_kernel.clvr"), "-o", cfile])
    if code != 0:
        print(f"clever c failed: {err}")
        return 1
    drv = os.path.join(OUT, "keccak_driver.c")
    open(drv, "w").write(DRIVER)
    cc = os.environ.get("CC", "clang")
    exes = {}
    for label, flags, arm in (("hw", HW_ARCH, "instructions" if ARM64 else None),
                              ("no-hw", [*HW_ARCH, "-DCLEVER_NO_HW"], "reference body")):
        exe = os.path.join(OUT, "keccak_" + label)
        code, _, err = sh([cc, "-std=c11", "-O2", *flags, "-DCLEVER_HW_REPORT", "-Wno-everything",
                           "-W#pragma-messages", drv, cfile, "-o", exe])
        if code != 0:
            print(f"{label}: clang failed:\n{err}")
            return 1
        took = {k: v.strip() for k, v in re.findall(r"clever hw: (\w+): ([a-z ]+)", err)}
        if sorted(took) != ["keccakP1600", "keccakP1600x2"] or \
                (arm is not None and any(v != arm for v in took.values())):
            print(f"{label}: the build log names {took}, expected both Keccak intrinsics on the {arm} arm")
            return 1
        print(f"  build {label:<6} {' '.join(flags) or '(default flags)'}: " +
              ", ".join(f"{k} {v}" for k, v in sorted(took.items())))
        exes[label] = exe
    if not ARM64:
        print(f"  note: {platform.machine()} has no SHA-3 arm; both builds use the reference body")
    rng = random.Random(o.seed)
    sts = states(rng, 2 * o.n)
    inp = os.path.join(OUT, "keccak_x2.in")
    open(inp, "wb").write(b"".join(pack(s) for s in sts))
    want = b"".join(pack(keccak_f(s)) for s in sts)
    problems = []
    for fn in ("x2", "x1"):
        outs = {}
        for label, exe in exes.items():
            outp = os.path.join(OUT, f"keccak_{fn}.{label}.out")
            code, _, se = sh([exe, fn, inp, outp])
            outs[label] = open(outp, "rb").read() if code == 0 else None
        for label, got in outs.items():
            if got != want:
                k = next((i for i in range(len(sts)) if got is None or
                          got[200 * i:200 * i + 200] != want[200 * i:200 * i + 200]), None)
                problems.append(f"{fn} {label} differs from the model at state {k}")
        if outs["hw"] != outs["no-hw"]:
            problems.append(f"{fn}: the two builds differ")
    # the interpreter on the first pairs
    for k in range(min(o.interp, o.n)):
        s0, s1 = sts[2 * k], sts[2 * k + 1]
        code, so, _ = sh([CLEVER, "run", os.path.join(HERE, "keccak_kernel.clvr"), "keccak_x2",
                          "[" + ",".join(map(str, s0)) + "]", "[" + ",".join(map(str, s1)) + "]"])
        got = [[int(x) for x in m.split(",")] for m in re.findall(r"s[01] = \[([^\]]*)\]", so)]
        if code != 0 or got != [keccak_f(s0), keccak_f(s1)]:
            problems.append(f"the interpreter differs from the model on pair {k}")
            break
    print(f"  keccakP1600, keccakP1600x2  {'ok' if not problems else 'FAIL'}  {o.n} pairs of states, "
          f"hw = no-hw = model; interpreter on {o.interp}" + "".join("\n      " + p for p in problems))
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
