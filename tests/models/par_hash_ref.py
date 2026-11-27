#!/usr/bin/env python3
"""Expected outputs of examples/par_hash.clvr from Python's hashlib (never from Clever).

  python3 tests/models/par_hash_ref.py > examples/par_hash.expect
  python3 tests/models/par_hash_ref.py leaves N SEED   # the leaves tests/par/run.sh hashes, as hex
"""
import hashlib
import random
import sys


def arr(b, sep=","):
    return "[" + sep.join(str(x) for x in b) + "]"


def leaves(n, seed):
    """n bytes of leaves, the same bytes tests/par/driver.c generates (xorshift64*)."""
    x = seed * 2 + 1
    out = bytearray()
    for _ in range(n):
        x ^= x >> 12
        x ^= (x << 25) & (2**64 - 1)
        x ^= x >> 27
        out.append(((x * 0x2545F4914F6CDD1D) & (2**64 - 1)) >> 56)
    return bytes(out)


def digests(msg):
    return b"".join(hashlib.sha256(msg[64 * i:64 * i + 64]).digest() for i in range(len(msg) // 64))


def expect():
    rng = random.Random(0x9A12)
    lines = []

    def call(out_len, msg):
        lines.append(f">>> hashLeaves {arr(bytes(out_len))} {arr(msg)}")
        if out_len // 32 != len(msg) // 64:
            lines.append("trap: index out of bounds")
        else:
            d = digests(msg)
            lines.extend(["()", f"out = {arr(d + bytes(out_len - len(d)), ', ')}"])

    for nleaves, extra in ((0, 0), (1, 0), (2, 0), (3, 17), (8, 0), (0, 63)):
        msg = bytes(rng.getrandbits(8) for _ in range(64 * nleaves + extra))
        call(32 * nleaves, msg)
    call(32 * 2, bytes(64 * 3))   # one digest too few: the counts differ
    call(32 * 2 + 31, bytes(64 * 2))  # a short trailing digest chunk is not counted
    return "\n".join(lines)


if __name__ == "__main__":
    if sys.argv[1:2] == ["leaves"]:
        print(leaves(int(sys.argv[2]), int(sys.argv[3])).hex())
    else:
        print(expect())
