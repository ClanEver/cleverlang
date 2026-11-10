"""Expected outputs of the `views` cases of SPEC-v2 §4: range views of one root, the
read-first rule, and record views of slices. Loaded by tools/gen_case_expects.py, which
calls `register`.

Like the other models, each function mirrors the Clever source operation by operation, in
Clever's evaluation order (arguments left to right, each view's bounds check in its
position, then the overlap checks of the call in argument order), and raises `Trap` where
the program traps. Nothing here is derived from `clever run`.
"""

M8, M16, M32, M64 = (2**w - 1 for w in (8, 16, 32, 64))
OVL = "overlapping borrows"


def register(m):
    Trap, Out = m.Trap, m.Out
    OOB = m.OOB
    add, wadd = m.add, m.wadd
    CASE = m.CASE

    # ------------------------------------------------------------------ helpers

    def view(s, off, n):
        """Bounds check of `X.sub(off, n)`; returns the range (start, n) in X."""
        if off > len(s) or n > len(s) - off:
            raise Trap(OOB)
        return (off, n)

    def disjoint(r1, r2):
        (a1, n1), (a2, n2) = r1, r2
        if not (n1 == 0 or n2 == 0 or a1 + n1 <= a2 or a2 + n2 <= a1):
            raise Trap(OVL)

    def at(s, i):
        if i >= len(s):
            raise Trap(OOB)
        return s[i]

    def put(s, i, v):
        if i >= len(s):
            raise Trap(OOB)
        s[i] = v

    # dst and src are lists of indices into the buffer `s` (views share memory)
    def add_into(s, dst, src):
        t = 0
        for i in range(len(dst)):
            x = wadd(64, s[dst[i]], s[at(src, i)])
            s[dst[i]] = x
            t = wadd(64, t, s[at(src, i)])
        return t

    def swap_all(s, a, b):
        for i in range(len(a)):
            t = s[a[i]]
            s[a[i]] = s[at(b, i)]
            s[b[i]] = t

    def idx(r):
        return list(range(r[0], r[0] + r[1]))

    # ------------------------------------------------------------------ view_alias

    def mut_ref(s, a1, n1, a2, n2):
        s = list(s)
        r1 = view(s, a1, n1)
        r2 = view(s, a2, n2)
        disjoint(r1, r2)
        t = add_into(s, idx(r1), idx(r2))
        return Out(t, ("s", s))

    def mut_mut(s, a1, n1, a2, n2):
        s = list(s)
        r1 = view(s, a1, n1)
        r2 = view(s, a2, n2)
        disjoint(r1, r2)
        swap_all(s, idx(r1), idx(r2))
        return Out(None, ("s", s))

    def halves(s, h):
        return mut_mut(s, 0, h, h, h)

    def nested(s, a, b, c, n):
        s = list(s)
        outer = view(s, a, 6)
        inner = view([0] * 6, b, n)
        r1 = (outer[0] + inner[0], n)
        r2 = view(s, c, n)
        disjoint(r1, r2)
        swap_all(s, idx(r1), idx(r2))
        return Out(None, ("s", s))

    def three(s, a, b, c, n):
        s = list(s)
        ra, rb, rc = view(s, a, n), view(s, b, n), view(s, c, n)
        disjoint(ra, rb)
        disjoint(ra, rc)
        t = 0
        for i in range(n):
            s[a + i] = wadd(64, s[b + i], s[c + i])
            t = wadd(64, t, s[a + i])
        return Out(t, ("s", s))

    def array_halves(x):
        buf = [x, wadd(64, x, 1), wadd(64, x, 2), wadd(64, x, 3), 10, 20, 30, 40]
        swap_all(buf, [0, 1, 2, 3], [4, 5, 6, 7])
        t = add_into(buf, [0, 1], [6, 7])
        return wadd(64, wadd(64, wadd(64, buf[0], buf[1]), buf[4]), t)

    def order(s, ix, k1, k2, n):
        s = list(s)
        r1 = view(s, at(ix, k1), n)
        r2 = view(s, add(64, at(ix, k2), 1), n)
        disjoint(r1, r2)
        swap_all(s, idx(r1), idx(r2))
        return Out(None, ("s", s))

    def copy_lens(s, dst, n1, src, n2):
        s = list(s)
        r1 = view(s, dst, n1)
        r2 = view(s, src, n2)
        disjoint(r1, r2)
        if n1 != n2:
            raise Trap(OOB)
        s[dst:dst + n1] = s[src:src + n2]
        return Out(None, ("s", s))

    def copy_bytes(b, dst, src, n):
        r = copy_lens(b, dst, n, src, n)
        return Out(None, ("b", r.muts[0][1]))

    S10 = list(range(1, 11))
    S8 = [5, 6, 7, 8, 9, 10, 11, 12]
    CASE["view_alias"] = [
        ("mutRef", mut_ref, [
            [S10, 0, 4, 4, 4],          # adjacent
            [S10, 6, 4, 0, 4],          # adjacent, second first
            [S10, 0, 2, 8, 2],          # far apart
            [S10, 0, 0, 0, 4],          # one empty, at the same start
            [S10, 3, 4, 3, 0],          # the other empty, inside
            [S10, 0, 4, 3, 4],          # overlap by one element
            [S10, 3, 4, 0, 4],          # overlap by one element, other side
            [S10, 2, 4, 2, 4],          # identical
            [S10, 0, 10, 4, 2],         # one inside the other
            [S10, 4, 2, 0, 10],         # the other inside the one
            [S10, 0, 4, 8, 4],          # second out of bounds: bounds before overlap
            [S10, 11, 0, 0, 4],         # first out of bounds
            [S10, 0, 4, M64, 1],        # offset 2^64-1
            [S10, 0, 4, 4, M64],        # length 2^64-1
            [S10, 0, 4, 4, 2],          # src shorter than dst: index trap in the callee
            [[], 0, 0, 0, 0],
        ]),
        ("mutMut", mut_mut, [
            [S10, 0, 3, 7, 3], [S10, 7, 3, 0, 3], [S10, 0, 5, 5, 5], [S10, 0, 5, 4, 5],
            [S10, 4, 5, 0, 5], [S10, 1, 1, 1, 1], [S10, 9, 1, 9, 1], [S10, 9, 0, 9, 0],
            [S10, 10, 0, 0, 10], [S10, 5, 5, 5, 0],
        ]),
        ("halves", halves, [[S10, 5], [S10, 0], [S10, 3], [S10, 6], [S10, M64]]),
        ("nested", nested, [
            [S10, 2, 1, 6, 2],          # [3, 5) and [6, 8): disjoint
            [S10, 2, 1, 5, 2],          # [3, 5) and [5, 7): adjacent
            [S10, 2, 1, 4, 2],          # [3, 5) and [4, 6): overlap
            [S10, 2, 3, 0, 3],          # [5, 8) and [0, 3)
            [S10, 2, 3, 3, 3],          # [5, 8) and [3, 6): overlap
            [S10, 2, 5, 0, 2],          # inner out of bounds of the outer view
            [S10, 5, 0, 0, 1],          # outer out of bounds
            [S10, 4, 6, 0, 0],          # empty inner view at the end
        ]),
        ("three", three, [
            [S10, 0, 3, 6, 3],          # all disjoint
            [S10, 0, 3, 3, 3],          # the two `&` views identical: not checked
            [S10, 0, 2, 3, 3],          # (a, b) overlap
            [S10, 3, 0, 1, 3],          # (a, c) overlap, b disjoint
            [S10, 0, 3, 0, 3],          # (a, b) overlap and (a, c) overlap: first pair
            [S10, 0, 1, 8, 3],          # c out of bounds and (a, b) overlap: bounds first
        ]),
        ("arrayHalves", array_halves, [[0], [M64]]),
        ("order", order, [
            [S10, [0, 4, 2], 0, 1, 5],  # [0, 5) and [5, 10)
            [S10, [0, 4, 2], 0, 2, 4],  # [0, 4) and [3, 7): overlap
            [S10, [0, 4, 2], 2, 3, 4],  # index trap in the second argument
            [S10, [0, 4, 2], 3, 0, 4],  # index trap in the first argument
            [S10, [0, M64], 0, 1, 4],   # overflow in the second argument, before the overlap
            [S10, [9, M64], 0, 1, 4],   # first view out of bounds, before that overflow
        ]),
        ("copyWithin", lambda s, d, src, n: copy_lens(s, d, n, src, n), [
            [S8, 0, 4, 4], [S8, 4, 0, 4], [S8, 2, 1, 1], [S8, 0, 1, 2], [S8, 1, 0, 2],
            [S8, 3, 3, 1], [S8, 3, 3, 0], [S8, 6, 0, 3], [S8, 0, 0, 0],
        ]),
        ("copyLens", copy_lens, [
            [S8, 0, 2, 4, 2], [S8, 0, 2, 4, 3], [S8, 0, 3, 2, 2], [S8, 0, 3, 3, 3],
            [S8, 0, 0, 0, 1],
        ]),
        ("copyBytes", copy_bytes, [
            [[1, 2, 3, 4, 5, 6], 0, 3, 3], [[1, 2, 3, 4, 5, 6], 1, 0, 3],
            [[1, 2, 3, 4, 5, 6], 5, 0, 1], [[1, 2, 3, 4, 5, 6], 5, 0, 2],
        ]),
    ]

    # ------------------------------------------------------------------ view_readfirst

    def ld4(s, off):
        return [at(s, add(64, off, k)) for k in range(4)]

    def st4(s, off, v):
        for i in range(4):
            put(s, add(64, off, i), v[i])

    def move_rot(s, off, off2):
        s = list(s)
        v = ld4(s, off2)
        st4(s, off, v[1:] + v[:1])
        return Out(None, ("s", s))

    def inc_at(s, i, j):
        s = list(s)
        v = add(64, at(s, j), 1)
        put(s, i, v)
        return Out(None, ("s", s))

    def set_sum(s, i):
        s = list(s)
        t = 0
        for x in s:
            t = wadd(64, t, x)
        put(s, i, t)
        return Out(None, ("s", s))

    def arr(x):
        a = [x, wadd(64, x, 1), wadd(64, x, 2)]
        a[0] = wadd(64, a[2], a[1])
        return a[0]

    B8 = [10, 11, 12, 13, 14, 15, 16, 17]
    CASE["view_readfirst"] = [
        ("moveRot", move_rot, [
            [B8, 0, 0],                 # off == off2
            [B8, 2, 0],                 # overlapping ranges
            [B8, 0, 4],                 # disjoint
            [B8, 4, 2],
            [B8, 5, 0],                 # store out of bounds after the read
            [B8, 0, 5],                 # read out of bounds
        ]),
        ("incAt", inc_at, [[B8, 3, 3], [B8, 0, 7], [B8, 8, 0], [[M64], 0, 0]]),
        ("setSum", set_sum, [[B8, 0], [[1, 2, 3], 2], [[1, 2, 3], 3]]),
        ("arr", arr, [[5], [M64]]),
    ]
