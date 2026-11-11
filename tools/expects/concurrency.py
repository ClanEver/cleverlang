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
