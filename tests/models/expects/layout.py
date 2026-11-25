"""Expected outputs of tests/cases/shared_locked_alias.clv (SPEC-v3 §10.12, SPEC-v1 §3.4). Loaded
by tools/gen_case_expects.py, which calls `register`. Nothing here is derived from `clever run`.
"""

M64 = 2**64 - 1


def register(m):
    wadd, wsub, wmul = m.wadd, m.wsub, m.wmul
    CASE = m.CASE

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
