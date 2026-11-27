#!/usr/bin/env python3
"""Expected outputs of examples/goldilocks_contracts.clvr, from a Python model of the
Goldilocks field (p = 2^64 - 2^32 + 1) with the contracts of SPEC-v1 §6: a call whose
`requires` is false traps `precondition failed`; `ensures` has no run-time effect.

  python3 tests/models/contracts_ref.py     # print examples/goldilocks_contracts.expect
"""
import random
import sys

P = 2**64 - 2**32 + 1
M64 = 2**64 - 1


class Trap(Exception):
    pass


def need(c):
    if not c:
        raise Trap("precondition failed")


def add(a, b):
    need(a < P)
    need(b < P)
    return (a + b) % P


def sub(a, b):
    need(a < P)
    need(b < P)
    return (a - b) % P


def canon(x):
    return x - P if x >= P else x


def add_sub(a, b, c):
    need(a < P)
    need(b < P)
    need(c < P)
    return sub(add(a, b), c)


def sum4(a, b, c, d):
    for v in (a, b, c, d):
        need(v < P)
    return add(add(a, b), add(c, d))


def sum_first(xs, n):
    need(n <= len(xs))
    acc = 0
    for i in range(n):
        acc = add(acc, canon(xs[i]))
    return acc


def show(v):
    return "[" + ",".join(map(str, v)) + "]" if isinstance(v, list) else str(v)


def main():
    rng = random.Random(0x60D1)
    edge = [0, 1, P - 1, P, P + 1, M64, 2**32, 2**63]
    out = []

    def call(name, f, args):
        out.append(">>> " + " ".join([name] + [show(a) for a in args]))
        try:
            out.append(str(f(*args)))
        except Trap as t:
            out.append(f"trap: {t}")

    for a in edge[:5]:
        for b in edge[:4]:
            call("addSub", add_sub, [a, b, 7])
    for _ in range(12):
        call("addSub", add_sub, [rng.randrange(P), rng.randrange(P), rng.randrange(P)])
    call("addSub", add_sub, [1, 2, P])
    for _ in range(12):
        call("sum4", sum4, [rng.randrange(P) for _ in range(4)])
    call("sum4", sum4, [P - 1, P - 1, P - 1, P - 1])
    call("sum4", sum4, [0, 0, 0, P])
    for a in edge:
        for b in edge[:5]:
            call("addAny", lambda x, y: add(canon(x), canon(y)), [a, b])
    xs = [rng.getrandbits(64) for _ in range(6)] + [P - 1, M64]
    for n in (0, 1, 5, 8, 9, M64):
        call("sumFirst", sum_first, [xs, n])
    call("sumFirst", sum_first, [[], 0])
    sys.stdout.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
