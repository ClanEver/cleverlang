"""Expected outputs of the `sched` cases of SPEC-v2 §6.3 (`lanes for`). Loaded by
tools/gen_case_expects.py, which calls `register`.

`lanes for` means exactly the sequential `for` loop, so each model is that loop, operation
by operation, raising `Trap` where the program traps. Nothing here is derived from
`clever run`.
"""

M64 = 2**64 - 1


def register(m):
    Out = m.Out
    add, wadd, wmul = m.add, m.wadd, m.wmul
    CASE = m.CASE

    # ------------------------------------------------------------------ lanes_basic

    def one(x):
        acc = [x]
        for l in range(0, 1):
            acc[l] = wadd(64, wmul(64, acc[l], 3), l)
        return acc[0]

    def two(a, b, n):
        acc = [a, b]
        for _ in range(n):
            for l in range(2):
                acc[l] = wadd(64, wmul(64, acc[l], acc[l]), l + 1)
        return acc[0] ^ acc[1]

    def four(xs):
        acc = [1, 1, 1, 1]
        mm = len(xs)
        for j in range(mm // 4):
            for l in range(4):
                acc[l] = wmul(64, acc[l], xs[4 * j + l] | 1)
        for i in range(mm // 4 * 4, mm):
            acc[0] = wmul(64, acc[0], xs[i] | 1)
        return wadd(64, wadd(64, wadd(64, acc[0], wmul(64, 3, acc[1])), wmul(64, 5, acc[2])),
                    wmul(64, 7, acc[3]))

    def sixteen(out, x):
        out = list(out)
        for l in range(2, 18):
            out[l] = wadd(64, wmul(64, x, l), out[l - 1])
        return Out(None, ("out", out))

    xs9 = [3, 5, 8, 13, 21, 34, 55, 89, 144]
    CASE["lanes_basic"] = [
        ("one", one, [[0], [5], [M64]]),
        ("two", two, [[3, 7, 0], [3, 7, 1], [3, 7, 10], [M64, 2**63, 5]]),
        ("four", four, [[[]], [[2]], [xs9[:4]], [xs9[:8]], [xs9], [[M64] * 7]]),
        ("sixteen", sixteen, [[list(range(20)), 0], [list(range(20)), 3], [[M64] * 20, M64]]),
    ]

    # ------------------------------------------------------------------ lanes_dep

    def prefix(a, b, c, d):
        s = [a, b, c, d]
        for l in range(1, 4):
            s[l] = wadd(64, s[l], s[l - 1])
        return s

    def shared(x):
        t = x
        for l in range(8):
            t = wadd(64, wmul(64, t, 31), l)
        return t

    def trap_lane(xs, k):
        xs = list(xs)
        for l in range(4):
            xs[l] = add(64, xs[l], k if l == 2 else 1)
        return Out(wadd(64, wadd(64, wadd(64, xs[0], xs[1]), xs[2]), xs[3]), ("xs", xs))

    def branchy(x):
        t = 0
        for l in range(3):
            if (x >> l) & 1 == 1:
                t = wadd(64, t, l + 1)
            else:
                t = wmul(64, t, 2)
        return t

    CASE["lanes_dep"] = [
        ("prefix", prefix, [[1, 2, 3, 4], [M64, 1, 0, 0], [0, 0, 0, 0]]),
        ("shared", shared, [[0], [1], [M64]]),
        ("trapLane", trap_lane, [[[1, 2, 3, 4], 10], [[1, 2, 3, 4], M64 - 3], [[1, 2, 3, 4], M64 - 2],
                                 [[M64, 0, 0, 0], 0], [[0, 0, 0, M64], 0]]),
        ("branchy", branchy, [[0], [1], [2], [5], [7]]),
    ]
