#!/usr/bin/env python3
"""tests/par/run.sh: the sizes to hash, and the expected output of tests/par/driver.c for
them, from Python's hashlib (never from Clever).

  python3 tests/par/check.py sizes      # "n seed n seed ..." for the driver
  python3 tests/par/check.py expect     # the lines the driver must print
"""
import hashlib
import random
import sys


def sizes():
    """50 seeded sizes from 0 to 2^20 bytes, with the edges."""
    rng = random.Random(0x9A7)
    ns = [0, 1, 63, 64, 65, 127, 128, 4096, 1 << 20, (1 << 20) - 1]
    while len(ns) < 50:
        ns.append(rng.randrange(1 << rng.randrange(7, 21)))
    return [(n, rng.getrandbits(32)) for n in ns]


def leaves(n, s):
    return bytes(((k * 2654435761 + s) >> 13) & 255 for k in range(n))


def fnv(b):
    h = 0xcbf29ce484222325
    for x in b:
        h = ((h ^ x) * 0x100000001b3) & (2**64 - 1)
    return h


if __name__ == "__main__":
    if sys.argv[1:] == ["sizes"]:
        print(" ".join(f"{n} {s}" for n, s in sizes()))
    elif sys.argv[1:] == ["expect"]:
        for n, s in sizes():
            m = leaves(n, s)
            d = b"".join(hashlib.sha256(m[64 * i:64 * i + 64]).digest() for i in range(n // 64))
            print(f"{n} {fnv(d):016x}")
    else:
        sys.exit("usage: check.py sizes|expect")
