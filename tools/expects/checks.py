"""Expected outputs of the `checks` cases of SPEC-v2 §1 (tests/cases/chk_*.clv): programs
whose guards the linear fact engine removes, and off-by-one twins whose guards stay. The
models follow the source operation by operation and trap where it traps; removing a check
must never change an outcome, so these are the same with and without the optimizer.
Loaded by tools/gen_case_expects.py, which calls `register`. Nothing here comes from
`clever run`.
"""

M64 = 2**64 - 1
PRE = "precondition failed"


def register(m):
    Trap = m.Trap
    OOB, OVF = m.OOB, m.OVF
    add, mul, wadd = m.add, m.mul, m.wadd
    CASE = m.CASE

    def at(s, i):
        if i >= len(s):
            raise Trap(OOB)
        return s[i]

    def view(s, off, n):
        if off > len(s) or n > len(s) - off:
            raise Trap(OOB)
        return s[off:off + n]

    def require(c):
        if not c:
            raise Trap(PRE)

    # ---------------------------------------------------------------- chk_scale
    def scale_with(s, pend, m, width):
        require(pend <= len(s))
        require(mul(64, 13, m) <= len(s) - pend)
        acc = 0
        for i in range(m):
            r = view(s, add(64, pend, mul(64, 13, i)), width)
            acc = wadd(64, acc, wadd(64, r[0], r[width - 1]))
        return acc

    def upto_with(s, m, strict):
        require(m < len(s) if strict else m <= len(s))
        t = 0
        for i in range(add(64, m, 1)):
            t = wadd(64, t, at(s, i))
        return t

    S40 = [3 * i + 1 for i in range(40)]
    S5 = [7, 11, 13, 17, 19]
    CASE["chk_scale"] = [
        ("scale", lambda s, p, n: scale_with(s, p, n, 13), [
            [S40, 0, 3], [S40, 1, 3], [S40, 0, 0], [S40, 40, 0], [S40, 41, 0],
            [S40, 2, 3], [S40, 0, M64], [[], 0, 0]]),
        ("over", lambda s, p, n: scale_with(s, p, n, 14), [
            [S40, 0, 3], [S40, 1, 3], [S40, 0, 2], [S40, 0, 0]]),
        ("upto", lambda s, n: upto_with(s, n, True), [
            [S5, 0], [S5, 4], [S5, 5], [S5, M64], [[], 0]]),
        ("uptoOver", lambda s, n: upto_with(s, n, False), [
            [S5, 0], [S5, 4], [S5, 5], [[], 0]]),
    ]

    # ---------------------------------------------------------------- chk_paths
    A16 = [100 + i for i in range(16)]

    def paths(a, cs, off):
        k = 0
        for j, c in enumerate(cs):
            if c:
                k = add(64, k, 1 << j)
        return at(a, add(64, k, off))

    def after_arm(a, n):
        t = 1 if n < 16 else 0
        return wadd(64, at(a, n), t)

    def after_loop(a, n, m):
        t = 0
        for _ in range(m):
            if n < 16:
                t = add(64, t, 1)
        return wadd(64, at(a, n), t)

    def reassigned(a, x, y):
        if x < 8:
            return at(a, y)
        return 0

    T, F = True, False
    CASE["chk_paths"] = [
        ("paths8", lambda a, *cs: paths(a, cs, 8), [
            [A16, T, T, T], [A16, F, T, F], [A16, F, F, F]]),
        ("paths16", lambda a, *cs: paths(a, cs, 1), [
            [A16, T, F, T, T], [A16, T, T, T, F], [A16, T, T, T, T]]),
        ("afterArm", after_arm, [[A16, 3], [A16, 15], [A16, 16], [A16, M64]]),
        ("afterLoop", after_loop, [[A16, 3, 2], [A16, 16, 0], [A16, 16, 5], [A16, 15, 5]]),
        ("reassigned", reassigned, [[A16, 3, 5], [A16, 3, 16], [A16, 9, 99]]),
    ]

    # ---------------------------------------------------------------- chk_loops
    A8 = [10, 20, 30, 40, 50, 60, 70, 80]

    def evens(a, n, step, steps_per_iter):
        require(n <= 4)
        t = 0
        j = 0
        for _ in range(n):
            t = wadd(64, t, at(a, j))
            for _ in range(steps_per_iter):
                j = add(64, j, step)
        return t

    def halves(a, x, n):
        if x >= 8:
            return 0
        k, t = x, 0
        for _ in range(n):
            t = wadd(64, t, at(a, k))
            k //= 2
        return t

    def grows(a, x, n):
        if x >= 8:
            return 0
        k, t = x, 0
        for _ in range(n):
            t = wadd(64, t, at(a, k))
            k = add(64, k, 1)
        return t

    def wrapped(a, x):
        require(wadd(64, x, 1) <= 8)
        return at(a, x)

    CASE["chk_loops"] = [
        ("even", lambda a, n: evens(a, n, 2, 1), [[A8, 0], [A8, 3], [A8, 4], [A8, 5]]),
        ("twice4", lambda a, n: evens(a, n, 2, 2), [[A16, 4], [A16, 2], [A16, 5]]),
        ("halves", halves, [[A8, 7, 5], [A8, 0, 3], [A8, 8, 1], [A8, M64, 2]]),
        ("grows", grows, [[A8, 5, 3], [A8, 5, 4], [A8, 0, 8], [A8, 7, 0]]),
        ("wrapped", wrapped, [[A8, 3], [A8, 7], [A8, 8], [A8, M64]]),
    ]
