"""Expected outputs of the layout cases of SPEC-v3 §6.13 (tests/cases/layout_hints.clvr,
musttail_cycle.clvr) and of tests/cases/shared_locked_alias.clvr. Loaded by
tools/gen_case_expects.py, which calls `register`.

A hint is its argument and `@musttail` calls are calls, so each model is the program with
them left out. Nothing here is derived from `clever run`.
"""

M64 = 2**64 - 1
M128 = 2**128 - 1
GOLD = 0x9E3779B97F4A7C15


def register(m):
    Trap = m.Trap
    add, sub, wadd, wsub, wmul = m.add, m.sub, m.wadd, m.wsub, m.wmul
    CASE = m.CASE

    # -------------------------------------------------------------- layout_hints

    def slow(x):
        return (x * 31 + 7) & M64

    def mix(x, k):
        return ((x ^ k) * GOLD) & M64

    def branch(x):
        if x < 100:
            return mix(x, 5)
        if x == 1000:
            return 1
        if x > 5000:
            return 2
        return slow(x)

    def ops(a, b):
        r = 64
        r += 1 if a < b and b < 50 else 0
        r += 2 if a < b and b == 7 else 0
        r += 4 if a == 0 or b == 0 else 0
        r += 8 if a != b else 0
        r += 16 if a > b else 0
        r += 32 if a == 3 else 0
        r += 128 if a == b else 0
        return r

    def both(a):
        return 3 if a == 0 else 0

    def flag(n):
        found, r = False, 0
        for i in range(n):
            if found:
                r += 100
            if i == 3:
                found = True
            if found:
                r += 1
        return r

    def get(a, i):
        return a[i] if i < 8 else 99

    def at(a, i):
        return 1 if i == 42 else m.idx(a, i)

    def sum_to(n):
        i = s = 0
        while i < n:
            s = wadd(64, s, mix(i, n))
            if s == 0:
                break
            i += 1
        return s

    def opt(x):
        return add(64, x, 1) if x > 9 else 3

    def contract(x):
        if not x < 10:
            raise Trap("precondition failed")
        return x * 2

    A = [3, 1, 4, 1, 5, 9, 2, 6]
    CASE["layout_hints"] = [
        ("branch", branch, [[0], [99], [100], [1000], [5000], [5001], [M64]]),
        ("ops", ops, [[0, 0], [1, 7], [3, 7], [3, 49], [3, 50], [7, 3], [0, 9], [9, 0], [8, 8]]),
        ("both", both, [[0], [1]]),
        ("flag", flag, [[0], [3], [4], [5], [20]]),
        ("get", get, [[A, 0], [A, 7], [A, 8], [A, M64]]),
        ("at", at, [[A, 5], [A, 42], [A, 8], [A, M64]]),
        ("sumTo", sum_to, [[0], [1], [2], [100]]),
        ("opt", opt, [[0], [9], [10], [M64 - 1], [M64]]),
        ("pick", lambda c, a, b: a if c else b, [[True, 5, 6], [False, 5, 6]]),
        ("bit", lambda a: a % 2 == 1, [[0], [1], [M64]]),
        ("contract", contract, [[0], [9], [10]]),
        ("lower", lambda x, hi: min(x, hi), [[3, 5], [5, 3], [M64, 0]]),
        ("sec", lambda c, a, b: a if c else b, [[True, 7, 8], [False, 7, 8]]),
    ]

    # ------------------------------------------------------------ musttail_cycle

    def parity(n):
        acc, even = 1, True
        while n:
            acc = wadd(64, acc, n) if even else acc ^ n
            even = not even
            n -= 1
        return wmul(64, acc, 2) if even else wadd(64, wmul(64, acc, 2), 1)

    def machine(a, b, c, d, fuel):
        code = [a, b, c, d, 3, 0, 0, 0]
        acc, steps, pc = 1, 0, 0
        while True:
            # step
            if fuel == 0:
                pc = 1000
                break
            fuel -= 1
            op = code[pc % 8]
            if op not in (1, 2, 3):
                break
            if fuel == 0:
                pc = 1000 + op
                break
            if op == 1:
                acc, steps, pc = wadd(64, acc, pc), steps + 1, pc + 1
            elif op == 2:
                acc, steps, pc = wmul(64, acc ^ 0x5555, 3), steps + 1, pc + 1
            else:
                pc = 0
            fuel -= 1
        return (acc * 1000003 + steps * 10007 + pc) & M64

    def fill_sum(n):
        a = [0] * 4
        fill = True
        while n:
            if fill:
                a[n % 4] = wadd(64, a[n % 4], n)
            else:
                a[0] ^= n
            fill = not fill
            n -= 1
        return (a[0] + a[1] * 3 + a[2] * 5 + a[3] * 7) & M64

    def swaps(n):
        x, y = [1, 2], [3, 4]
        a, b = x, y
        while n:
            a[0] = wadd(64, a[0], n)
            b[1] ^= a[0]
            a, b = b, a
            n -= 1
        r = (a[0] * 100 + b[0]) & M64
        return (r * 31 + x[0] + x[1] * 7 + y[0] * 11 + y[1] * 13) & M64

    def three(n):
        s = 1
        while True:
            # a3
            if n < 3:
                return s & M64
            s, n = (s + n) & M128, n - 1
            # b3
            if n < 2:
                raise Trap("precondition failed")
            s, n = (s * 3) & M128, n - 1
            # c3
            if n == 50:
                return s & M64
            n, s = sub(64, n, 1), s ^ 0xFF

    def stuck(n):
        k, is_down = 3, True
        while True:
            if is_down:
                if n == 0:
                    return k
                n -= 1
            else:
                if n == 5:
                    raise Trap("recursion measure did not decrease")
                if n == 0:
                    return k + 1
                n -= 1
            is_down = not is_down

    CASE["musttail_cycle"] = [
        ("parity", parity, [[0], [1], [2], [7], [100], [101]]),
        ("machine", machine, [[1, 2, 1, 2, 20], [1, 2, 1, 2, 21], [1, 1, 0, 0, 50], [2, 2, 2, 2, 77],
                              [3, 0, 0, 0, 9], [3, 0, 0, 0, 10], [7, 0, 0, 0, 5], [1, 2, 0, 0, 0],
                              [1, 2, 1, 2, 1]]),
        ("fillSum", fill_sum, [[0], [1], [2], [9], [50]]),
        ("swaps", swaps, [[0], [1], [2], [5], [100]]),
        ("three", three, [[0], [2], [3], [10], [52], [100]]),
        ("stuck", stuck, [[0], [1], [2], [4], [5], [6], [7]]),
    ]

    # ------------------------------------------------------- shared_locked_alias

    def twice(a, b, k):
        # a and b are [n, length of the log]
        t = 0
        for i in range(k):
            t = wadd(64, wmul(64, t, 31), a[0])
            b[0], b[1] = wadd(64, b[0], i + 1), b[1] + 1
        x = a[0]
        b[0], b[1] = wadd(64, b[0], 5), b[1] + 1
        return (wsub(64, a[0], x) * 1000003 + t + a[1]) & M64

    def same(s, k):
        c = [s, 0]
        return twice(c, c, k)

    def distinct(s, k):
        return twice([s, 0], [wadd(64, s, 1), 0], k)

    CASE["shared_locked_alias"] = [
        ("same", same, [[0, 0], [7, 7], [M64, 3], [1, 40]]),
        ("distinct", distinct, [[0, 0], [7, 7], [M64, 3]]),
    ]
