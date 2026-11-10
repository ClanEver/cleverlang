"""Expected outputs of the `poly` cases of SPEC-v3 §3 (tests/cases/poly_*.clv). Loaded by
tools/gen_case_expects.py, which calls `register`.

Each model follows the Clever source operation by operation, in Clever's evaluation order
(arguments left to right, then the measure check, then the call), and raises `Trap` where
the program traps. Recursion with `decreases` is modelled by `rec_check` below, which is
SPEC-v3 §3.7 written out: the callee's measure on the new arguments must be
lexicographically below the caller's measure on its own parameters. Nothing here is
derived from `clever run`.
"""

import sys

M8, M16, M32, M64 = (2**w - 1 for w in (8, 16, 32, 64))
REC = "recursion measure did not decrease"


def register(m):
    Trap = m.Trap
    add, sub, mul, rem, div = m.add, m.sub, m.mul, m.rem, m.div
    wadd, wsub = m.wadd, m.wsub
    CASE = m.CASE
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 50000))

    def rec_check(new, old):
        """Lexicographic `new < old` over tuples, else the `recMeasure` trap."""
        if not tuple(new) < tuple(old):
            raise Trap(REC)

    # ------------------------------------------------------------- poly_rec_measure

    def gcd(a, b):
        if b == 0:
            return a
        a2, b2 = b, rem(a, b)
        rec_check([b2], [b])
        return gcd(a2, b2)

    def fact(n):
        if n == 0:
            return 1
        n2 = sub(64, n, 1)
        rec_check([n2], [n])
        return mul(64, n, fact(n2))

    def sum_to(n):
        if n == 0:
            return 0
        n2 = sub(32, n, 1)
        rec_check([n2], [n])
        return add(64, n, sum_to(n2))

    def is_even(n):
        if n == 0:
            return True
        n2 = sub(32, n, 1)
        rec_check([n2], [n])
        return is_odd(n2)

    def is_odd(n):
        if n == 0:
            return False
        n2 = sub(32, n, 1)
        rec_check([n2], [n])
        return is_even(n2)

    def ack(mm, n):
        if mm == 0:
            return add(64, n, 1)
        if n == 0:
            a = sub(64, mm, 1)
            rec_check([a, 1], [mm, n])
            return ack(a, 1)
        a = sub(64, mm, 1)
        b = sub(64, n, 1)
        rec_check([mm, b], [mm, n])
        inner = ack(mm, b)
        rec_check([a, inner], [mm, n])
        return ack(a, inner)

    def down(n, step):
        if n < step or (step == 0 and n == 0):
            return n
        n2 = sub(64, n, step)
        rec_check([n2], [n])
        return add(64, 1, down(n2, step))

    def climb(n, k):
        if k == n:
            return k
        k2 = wadd(8, k, 2)
        rec_check([wsub(8, n, k2)], [wsub(8, n, k)])
        return climb(n, k2)

    def bits(x):
        if x == 0:
            return 0
        h = div(x, 2)
        rec_check([h], [x])
        return add(32, 1, bits(h))

    def count(n):
        # iterative: the recursion is `count(n - 1) + 1` with a measure that always
        # decreases, so the result is n (no overflow below 2^64)
        return n

    CASE["poly_rec_measure"] = [
        ("gcd", gcd, [[12, 18], [18, 12], [0, 0], [7, 0], [0, 7], [M64, M64 - 1],
                      [1071, 462], [2**63, 2**62 + 2**61]]),
        ("fact", fact, [[0], [1], [5], [20], [21]]),
        ("sumTo", sum_to, [[0], [1], [100], [5000]]),
        ("isEven", is_even, [[0], [7], [1000], [3001]]),
        ("isOdd", is_odd, [[0], [7], [1000]]),
        ("ack", ack, [[0, 0], [1, 2], [2, 3], [3, 3], [0, M64]]),
        ("down", down, [[10, 3], [9, 3], [5, 0], [0, 0], [M64, 2**62], [3, 5]]),
        ("climb", climb, [[10, 2], [9, 2], [0, 0], [M8, 1], [7, 7]]),
        ("bits", bits, [[0], [1], [255], [256], [M64]]),
        ("count", count, [[0], [1], [10000]]),
    ]
