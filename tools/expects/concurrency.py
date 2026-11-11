"""Expected outputs of the `concurrency` cases of SPEC-v3 §10 (tests/cases/conc_*.clv).
Loaded by tools/gen_case_expects.py, which calls `register`.

Each model follows the Clever source operation by operation, in Clever's evaluation order,
and raises `Trap` where the program traps. A parallel `let` is modelled as what §10.4 says
it means: its components evaluated left to right. Nothing here is derived from `clever run`.
"""


def register(m):
    Trap, Out, Tup = m.Trap, m.Out, m.Tup
    add, mul, div, rem = m.add, m.mul, m.div, m.rem
    CASE = m.CASE

    # ------------------------------------------------------------------ conc_parlet

    def sq(x):
        return mul(64, x, x)

    def sum4(a):
        return add(64, add(64, add(64, a[0], a[1]), a[2]), a[3])

    def mix(p, k):
        return add(64, mul(64, p[0], k), p[1])

    def fib(n):
        a, b = 0, 1
        for _ in range(n):
            t = add(64, a, b)
            a, b = b, t
        return a

    def two(a, b):
        x, y = sq(a), sq(b)
        return add(64, x, y)

    def aggr(a):
        t = [a, add(64, a, 1), add(64, a, 2), add(64, a, 3)]
        p = (a, 7)
        s = sum4(t)
        row = [t[1]] * 4
        sq(a)
        mm = mix(p, 3)
        return add(64, add(64, s, row[3]), mm)

    def recs(a, b):
        p = (a, b)
        q = (add(64, b, 1), a)
        return add(64, add(64, add(64, mul(64, p[0], 100), mul(64, p[1], 10)), q[0]), q[1])

    def tup(a, b):
        p, q = add(64, a, 1), b > a
        return mul(64, p, 2) if q else p

    def order(a, b, c):
        x = div(a, b)
        y = mul(32, a, a)
        z = add(8, c, 1)
        return add(64, add(64, x, y), z)

    def loopy(acc, n):
        acc = list(acc)
        for i in range(n):
            f = fib(add(64, acc[0], i))
            g = sq(acc[1])
            acc[0] = rem(f, 50)
            acc[1] = rem(g, 1000)
        return Out(add(64, acc[0], acc[1]), ("acc", acc))

    M32 = 2**32 - 1
    CASE["conc_parlet"] = [
        ("two", two, [[3, 4], [0, 0], [2**32 - 1, 1], [2**32, 1], [1, 2**32]]),
        ("aggr", aggr, [[5], [0], [2**64 - 4], [2**32]]),
        ("recs", recs, [[1, 2], [0, 2**64 - 1], [2**60, 0]]),
        ("tup", tup, [[7, 8], [8, 7], [2**64 - 1, 0], [2**63, 2**64 - 1]]),
        ("order", order, [[10, 3, 4], [10, 0, 255], [2**16, 1, 0], [2**16, 0, 0],
                          [5, 2, 255], [M32, M32, 1]]),
        ("loopy", loopy, [[[3, 4], 5], [[0, 0], 0], [[10, 999], 3], [[90, 2**33], 1]]),
    ]

    # ------------------------------------------------------------------ conc_tasks
    # §10.3: without actors and channels every schedule gives the sequential result.

    def twice(x):
        y = sq(x)
        return add(64, y, y)

    def both(a, b):
        x = sq(a)
        y = twice(b)
        return add(64, x, y)

    def fill(n):
        left = [add(64, n, i) for i in range(4)]
        right = [mul(64, n, i) for i in range(4)]
        return add(64, add(64, add(64, left[0], left[3]), right[1]), right[3])

    def shared(a):
        t = [a, add(64, a, 1), add(64, a, 2), add(64, a, 3)]
        return add(64, add(64, t[0], t[1]), mul(64, t[2], t[3]))

    def fan(n):
        total = 0
        for i in range(n):
            total = add(64, total, add(64, sq(i), 1))
        return total

    def nested(n):
        acc = 0
        for i in range(n):
            a = both(i, add(64, i, 1))
            odd = rem(i, 2) == 1
            skip = twice(i)
            v = a if odd else add(64, a, skip)
            acc = add(64, acc, v)
        return acc

    def boom(a):
        x = sq(a)
        y = add(64, a, 1)
        return add(64, x, y)

    def unawaited(a):
        o0 = twice(a)
        o1 = sq(a)
        return add(64, o0, o1)

    big = 2**32
    CASE["conc_tasks"] = [
        ("pair", both, [[3, 4], [0, 0], [big - 1, 5], [big, 1], [1, 3037000500]]),
        ("pairSync", both, [[3, 4], [0, 0], [big - 1, 5], [big, 1], [1, 3037000500]]),
        ("fill", fill, [[5], [0], [2**64 - 4], [2**62]]),
        ("shared", shared, [[1], [0], [big], [2**64 - 4]]),
        ("fan", fan, [[0], [1], [5], [20]]),
        ("nested", nested, [[0], [1], [4], [9]]),
        ("boom", boom, [[7], [big - 1], [big], [2**64 - 1]]),
        ("unawaited", unawaited, [[3], [big - 1], [big]]),
        ("heapRead", lambda n: add(64, n, 1), [[0], [5], [300]]),
    ]

    # ------------------------------------------------------------------ conc_actors

    def count(a, b):
        n = add(64, add(64, add(64, 0, a), b), 1)
        return add(64, mul(64, n, 1000), 3)

    def count_trap(a, b):
        # the three increments commute; an overflow happens in whichever comes last
        return count(a, b)

    def pipe(n):
        s = 0
        last = 0
        for i in range(n):
            v = mul(64, i, i)
            if v < last:
                s = add(64, s, 1000000)
            last = v
            s = add(64, s, v)
        return s

    def stuck(a):
        raise Trap("deadlock")

    CASE["conc_actors"] = [
        ("count", count_trap, [[1, 2], [0, 0], [5, 7], [2**64 - 2, 1], [2**64 - 1, 1]]),
        ("pipeline", pipe, [[0], [1], [5], [40]]),
        ("stuck", stuck, [[1]]),
    ]
