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

    register_generic(m)
    register_generic_rec(m)
    register_generic_adt(m)


def register_generic(m):
    """poly_generic_fun: generic functions are ordinary functions of their instances; the
    models below are written per instance, from the source."""
    Trap, CASE = m.Trap, m.CASE
    OOB = m.OOB
    M8, M16, M32, M64 = (2**w - 1 for w in (8, 16, 32, 64))

    def choose(c, a, b):
        return a if c else b

    def rotate(xs):
        return [xs[1], xs[2], xs[3], xs[0]]

    def at(xs, i):
        if i >= len(xs):
            raise Trap(OOB)
        return xs[i]

    def swapped(a, b, i, j):
        xs = [a, b, (a + 1) % 2**16, (b + 1) % 2**16]
        t = at(xs, i)
        at(xs, j)                      # the read of xs[j] (place before value)
        xs[i] = xs[j]
        xs[j] = t
        return xs

    def points(x, y, c):
        p = choose(c, (x, y), (y, x))
        return ("Point",) + p

    def nested(x):
        row = [(x + k) % 2**64 for k in range(4)]
        return rotate([row, rotate(row), rotate(rotate(row)), rotate(rotate(rotate(row)))])

    CASE["poly_generic_fun"] = [
        ("chooseU64", choose, [[True, 1, 2], [False, 1, 2], [False, 0, M64]]),
        ("chooseBool", choose, [[True, True, False], [False, True, False]]),
        ("chooseI8", choose, [[True, 1, -3], [False, 1, -3], [False, 127, -128]]),
        ("pairMixed", lambda c, a, b, x, y: choose(not c, x, y),
         [[True, 1, 2, 3, 4], [False, 1, 2, 3, 2**128 - 1]]),
        ("thirdOf", lambda a, b, c: c, [[1, True, 7], [M8, False, M16]]),
        ("firstOf", lambda a, b: a, [[5, 6], [M32, 0]]),
        ("rotated", lambda a, b, c, d: rotate([a, b, c, d]), [[1, 2, 3, 4], [M64, 0, 1, 2]]),
        ("swapped", swapped, [[1, 2, 0, 3], [1, 2, 2, 2], [M16, 2, 1, 2], [1, 2, 0, 4],
                              [1, 2, 4, 0], [1, 2, M64, 0]]),
        ("points", points, [[3, 4, False], [3, 4, True], [M32, 0, True]]),
        ("nested", nested, [[10], [M64 - 1]]),
        ("literals", lambda c: choose(c, 7, 9), [[True], [False]]),
        ("literalArray", lambda c: rotate([1, 2, 3, 1 if c else 0]), [[True], [False]]),
    ]


def register_generic_rec(m):
    """poly_generic_rec: recursive generic functions, per instance, with the measure checks of
    SPEC-v3 §3.7 written out (`rec_check`)."""
    Trap, CASE = m.Trap, m.CASE
    M8, M16, M32, M64 = (2**w - 1 for w in (8, 16, 32, 64))

    def rec_check(new, old):
        if not tuple(new) < tuple(old):
            raise Trap(REC)

    def nth(xs, i, k):
        while k != 0:
            k2 = k - 1                      # k > 0: no overflow
            rec_check([k2], [k])
            i, k = (i + 1) % 2**64, k2
        return xs[i % 8]

    def nth_u32(a, i, k):
        return nth([(a + j) % 2**32 for j in range(8)], i, k)

    def nth_bool(i, k):
        return nth([True, False, False, True, True, True, False, True], i, k)

    def pp(a, b, n, mm):
        # ping(a, b, n, m) / pong(b, a, n, m), iteratively; the result is always `b`
        state = ("ping", n, mm)
        while True:
            f, n, mm = state
            if f == "ping":
                if n == 0:
                    return b
                n2 = m.sub(32, n, 1)
                m2 = (mm + 3) % 2**32
                rec_check([n2, m2], [n, mm])
                state = ("pong", n2, m2)
            else:
                if mm == 0:
                    return b
                m2 = m.sub(32, mm, 1)
                rec_check([n, m2], [n, mm])
                state = ("ping" if mm % 2 == 0 else "pong", n, m2)

    def filled(v, w):
        xs = [w] * 6
        i = 2
        while True:
            if i >= 6:
                return xs
            xs[i] = v
            i2 = m.add(64, i, 1)
            rec_check([(6 - i2) % 2**64], [(6 - i) % 2**64])
            i = i2

    def stuck(x, n):
        if n == 0:
            return x
        rec_check([n], [n])

    CASE["poly_generic_rec"] = [
        ("nthU32", nth_u32, [[10, 3, 20], [0, 0, 0], [M32, 7, 1], [5, M64, 2], [1, 2, 10000]]),
        ("nthBool", nth_bool, [[1, 6], [0, 0], [3, 13]]),
        ("pp", pp, [[1, 2, 3, 2], [1, 2, 0, 0], [1, 2, 5, M32], [9, M16, 40, 7]]),
        ("filledU8", filled, [[7, 1], [0, M8]]),
        ("stuckU64", stuck, [[5, 0], [5, 1], [M64, M8]]),
    ]


def register_generic_adt(m):
    """poly_generic_adt: generic functions over `T?` (None is Python's None)."""
    CASE = m.CASE
    M32 = 2**32 - 1

    def find(x):
        return x * 2 if x < 10 else None

    def find_pair(x):
        return ("Pair", x, x + 1) if x < 10 else None

    def or_else(x, d):
        return d if x is None else x

    def first_some(a, b):
        return a if a is not None else b

    def last_found(a, b, c, d):
        acc = None
        for v in (find(a), find(b), find(c), find(d)):   # measure 4 -% i: 4, 3, 2, 1, 0
            acc = v if v is not None else acc
        return or_else(acc, 99)

    CASE["poly_generic_adt"] = [
        ("orElseU32", lambda x, d: or_else(find(x), d), [[3, 9], [30, 9], [9, M32]]),
        ("orElsePair", lambda x: or_else(find_pair(x), ("Pair", 0, 0)), [[4], [40]]),
        ("firstOf", lambda x, y: or_else(first_some(find(x), find(y)), 77), [[20, 3], [20, 30], [1, 2]]),
        ("counted", lambda x, y, z: sum(1 for v in (find(x), find(y), find(z)) if v is not None),
         [[1, 2, 3], [11, 2, 30], [10, 11, 12]]),
        ("lastFound", last_found, [[1, 2, 30, 40], [10, 20, 30, 40], [1, 20, 3, 40], [0, 0, 0, 9]]),
    ]
