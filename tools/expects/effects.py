"""Expected outputs of the `effects` cases of SPEC-v3 §4 (tests/cases/eff_*.clv). Loaded by
tools/gen_case_expects.py, which calls `register`.

Each model follows the Clever source operation by operation, in Clever's evaluation order,
and raises `Trap` where the program traps. Nothing here is derived from `clever run`.
"""

M64 = 2**64 - 1


class Return(Exception):
    def __init__(self, v):
        self.v = v


def register(m):
    Trap, Out, OOB = m.Trap, m.Out, m.OOB
    add, sub, mul, div, rem, wadd = m.add, m.sub, m.mul, m.div, m.rem, m.wadd
    CASE = m.CASE

    # ------------------------------------------------------------------ eff_partial

    def sq(x):
        return mul(64, x, x)

    def collatz(n):
        x, k = n, 0
        while x != 1:
            if rem(x, 2) == 0:
                x = div(x, 2)
            else:
                x = add(64, mul(64, 3, x), 1)
            k = add(64, k, 1)
        return k

    def isqrt_up(lim):
        i = 0
        while True:
            if sq(i) >= lim:
                break
            i = add(64, i, 1)
        return i

    def drain(a, budget):
        a = list(a)
        left, i = budget, 0
        while True:
            if i == 4:
                return Out(left, ("a", a))
            if a[i] > left:
                a[i] = sub(64, a[i], left)
                return Out(0, ("a", a))
            left = sub(64, left, a[i])
            a[i] = 0
            i = add(64, i, 1)

    CASE["eff_partial"] = [
        ("steps", collatz, [[1], [2], [27], [97], [871], [2**32 + 1]]),
        # 0 never reaches 1: it diverges, so it is not called
        ("root", isqrt_up, [[0], [1], [2], [27], [1000000], [1000001]]),
        ("drain", drain, [[[5, 6, 7, 8], 12], [[5, 6, 7, 8], 26], [[5, 6, 7, 8], 100],
                          [[0, 0, 0, 0], 0], [[1, 2, 3, 4], 3]]),
        ("plain", lambda x: wadd(64, sq(x), 1), [[3], [2**32 - 1], [2**32]]),
    ]

    # ------------------------------------------------------------------ eff_infer

    def spin(n):
        x = n
        while x != 0:
            x >>= 1
        return x

    CASE["eff_infer"] = [
        ("e1", lambda x: wadd(64, add(64, x, 1), 1), [[0], [M64 - 1], [M64]]),
        ("e2", spin, [[0], [12345], [M64]]),
        ("e3", lambda n: n % 2 == 1, [[0], [1], [10], [77]]),
    ]

    # ------------------------------------------------------------------ eff_stf
    # The capability is its model in model mode: a `Ledger` record of four balances.

    def l_get(bal, k):
        return bal[k] if k < 4 else 0

    def l_set(bal, k, v):
        if k < 4:
            bal = list(bal)
            bal[k] = v
        return bal

    def transfer_m(bal, f, t, amount):
        """(ok, balances after)"""
        if f >= 4 or t >= 4 or f == t:
            return False, bal
        fb, tb = l_get(bal, f), l_get(bal, t)
        nt = wadd(64, tb, amount)
        if fb < amount or nt < tb:
            return False, bal
        bal = l_set(bal, f, sub(64, fb, amount))
        bal = l_set(bal, t, nt)
        return True, bal

    def transfer(s, f, t, amount):
        ok, bal = transfer_m(list(s[1]), f, t, amount)
        return Out(ok, ("s", ("Ledger", bal)))

    def two_transfers(s, a, b, x, y):
        bal, n = list(s[1]), 0
        ok, bal = transfer_m(bal, a, b, x)
        if ok:
            n = add(64, n, 1)
        ok, bal = transfer_m(bal, b, a, y)
        if ok:
            n = add(64, n, 1)
        return Out(n, ("s", ("Ledger", bal)))

    L = lambda *b: ("Ledger", list(b))  # noqa: E731
    CASE["eff_stf"] = [
        ("transfer", transfer, [
            [L(10, 20, 30, 40), 0, 2, 5],
            [L(10, 20, 30, 40), 0, 2, 10],      # the whole balance
            [L(10, 20, 30, 40), 0, 2, 11],      # insufficient: unchanged
            [L(10, 20, 30, 40), 1, 1, 1],       # to itself: refused
            [L(10, 20, 30, 40), 4, 1, 1],       # no such account
            [L(10, 20, 30, 40), 3, M64, 1],
            [L(M64, 5, 0, 0), 0, 1, M64 - 5],   # the receiver reaches 2^64 - 1
            [L(M64, 6, 0, 0), 0, 1, M64 - 5],   # the receiver would wrap: refused
            [L(0, 0, 0, 0), 2, 3, 0],
        ]),
        ("twoTransfers", two_transfers, [
            [L(10, 20, 30, 40), 0, 3, 7, 2],
            [L(10, 20, 30, 40), 0, 3, 11, 50],
            [L(1, 2, 3, 4), 2, 2, 1, 1],
        ]),
    ]

    # ------------------------------------------------------------------ eff_caps

    def events(out, clock, n):
        last, count, total = out[1], out[2], out[3]
        rs, nxt = list(clock[1]), clock[2]

        def now():
            nonlocal nxt
            if nxt >= 4:
                return rs[3]
            r = rs[nxt]
            nxt = add(64, nxt, 1)
            return r

        def append(v):
            nonlocal last, count, total
            last, count, total = v, add(64, count, 1), wadd(64, total, v)

        start = now()
        for i in range(n):
            t = now()
            append(add(64, mul(64, t, 16), rem(i, 16)))
        stop = now()
        return Out(sub(64, stop, start), ("out", ("Log", last, count, total)),
                   ("clock", ("Readings", rs, nxt)))

    LOG0 = ("Log", 0, 0, 0)
    CASE["eff_caps"] = [
        ("events", events, [
            [LOG0, ("Readings", [100, 105, 107, 120], 0), 2],
            [LOG0, ("Readings", [100, 105, 107, 120], 0), 0],
            [LOG0, ("Readings", [100, 105, 107, 120], 0), 5],   # the clock stands still
            [("Log", 9, 3, 50), ("Readings", [1, 2, 3, 4], 2), 1],
            [LOG0, ("Readings", [1, 2, 3, 0], 0), 2],           # time runs back: overflow
            [LOG0, ("Readings", [0, M64, 0, 0], 0), 1],         # t * 16 overflows
        ]),
        ("seen", lambda out: out[2], [[LOG0], [("Log", 1, 7, 2)]]),
    ]

    # ------------------------------------------------------------------ eff_extern_models

    def popcount(x):
        return bin(x).count("1")

    CASE["eff_extern_models"] = [
        ("weight", lambda x, y: add(64, popcount(x), popcount(y)),
         [[0, 0], [1, 3], [M64, M64], [0x8000000000000001, 0xF0]]),
        ("total", lambda a: wadd(64, wadd(64, wadd(64, a[0], a[1]), a[2]), a[3]) ^ popcount(a[0]),
         [[[1, 2, 3, 4]], [[M64, 1, 0, 0]], [[0xFF, 0, 0, 0]]]),
    ]
