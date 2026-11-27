#!/usr/bin/env python3
"""Expected values for lib/crypto/vesta.clvr (SPEC-v1 §1.2 rule 5: never from Clever).

The model is the Vesta curve y^2 = x^3 + 5 over GF(q) in affine coordinates on Python
integers (textbook chord-and-tangent addition, double-and-add), independent of the GLV,
Booth and bucket structure of the code under test. Points are lifted from small x by a
Tonelli-Shanks square root. Cases: single terms with scalars 0, 1, 2, p - 1 and 2^254 + k,
repeated points (the bucket tree then doubles), a point and its negation (they cancel),
an all-zero result, seeded random MSMs at several window widths, one point repeated
2 .. 16 times (odd and even numbers of additions per tree level), small scalars that make
equal and opposite points meet in the running sum over the buckets, the identity (0, 0)
as a base, and the same sums through the fixed-base API (vesta_prepare + vesta_msm_fixed),
where a point and its multiple 2^c P can meet in one bucket from different windows.

  python3 tests/models/crypto/vesta_ref.py expect   # tests/crypto/vesta.expect (all targets)
  python3 tests/models/crypto/vesta_ref.py native   # tests/crypto/vesta.native.expect (C, wasm)
"""
import random
import sys

Q = 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001  # base field
P = 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001  # group order


def sqrt(a):
    if a == 0:
        return 0
    assert pow(a, (Q - 1) // 2, Q) == 1
    s, t = 0, Q - 1
    while t % 2 == 0:
        s, t = s + 1, t // 2
    z = 2
    while pow(z, (Q - 1) // 2, Q) != Q - 1:
        z += 1
    m, c, r, u = s, pow(z, t, Q), pow(a, (t + 1) // 2, Q), pow(a, t, Q)
    while u != 1:
        i, uu = 0, u
        while uu != 1:
            uu, i = uu * uu % Q, i + 1
        b = pow(c, 1 << (m - i - 1), Q)
        m, c, r, u = i, b * b % Q, r * b % Q, u * b * b % Q
    return r


def lift(x):
    while pow((x**3 + 5) % Q, (Q - 1) // 2, Q) != 1:
        x += 1
    y = sqrt((x**3 + 5) % Q)
    assert (y * y - x**3 - 5) % Q == 0
    return (x, y)


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a[0] == b[0]:
        if (a[1] + b[1]) % Q == 0:
            return None
        lam = 3 * a[0] * a[0] * pow(2 * a[1], -1, Q) % Q
    else:
        lam = (b[1] - a[1]) * pow(b[0] - a[0], -1, Q) % Q
    x = (lam * lam - a[0] - b[0]) % Q
    return (x, (lam * (a[0] - x) - a[1]) % Q)


def mul(k, pt):
    r = None
    for bit in bin(k % P)[2:]:
        r = add(r, r)
        if bit == "1":
            r = add(r, pt)
    return r


def limbs(x):
    return [(x >> (64 * i)) & (2**64 - 1) for i in range(4)]


def scratch_len(n, c):
    nb, w = 1 << (c - 1), 127 // c + 1
    t = 1 if 2 * n >= 8192 or n < 16 else min(w, n >> 3, 8192 // (2 * n))
    return (22 * n + 2 * (t * nb + 1) + 47 * n * t + 13
            + 9 * min(w, (n + 1) // 2) * min(2 * n, nb) + 10 * (n + 1))


def case(points, scalars, c, check=True):
    n = len(points)
    total = None
    for pt, k in zip(points, scalars):
        total = add(total, mul(k, pt))
    bases = [v for pt in points for v in (limbs(pt[0]) + limbs(pt[1]) if pt else [0] * 8)]
    sc = [v for k in scalars for v in limbs(k)]
    assert not check or (n <= 16 and scratch_len(n, c) <= 4096)
    call = (f">>> vesta_msm_canon [0,0,0,0,0,0,0,0] [{','.join(map(str, bases))}] "
            f"[{','.join(map(str, sc))}] {n} {c}")
    if total is None:
        return f"{call}\ntrue\nout = [0, 0, 0, 0, 0, 0, 0, 0]"
    out = limbs(total[0]) + limbs(total[1])
    return f"{call}\nfalse\nout = [{', '.join(map(str, out))}]"


def fixed_len(n, c):
    nb, w = 1 << (c - 1), 127 // c + 1
    table = 12 * n * w
    scratch = (6 * n + 2 * nb + 2 + 17 * (2 * n * w) + 13 * (n * w + 1)
               + 9 * min(2 * n * w, nb) + 19 * min(nb, 64) + 16 * n + 4)
    return table, scratch


def case_fixed(points, scalars, c):
    """The same sum through vesta_prepare + vesta_msm_fixed (vesta_msm_fixed_canon)."""
    n = len(points)
    table, scratch = fixed_len(n, c)
    assert n <= 8 and table <= 1024 and scratch <= 5120, (n, c, table, scratch)
    text = case(points, scalars, c, check=False)
    return text.replace(">>> vesta_msm_canon ", ">>> vesta_msm_fixed_canon ", 1)


def case_fixed_par(points, scalars, c, tp):
    """The same sum through vesta_prepare + vesta_msm_fixed_par (vesta_msm_fixed_par_canon)."""
    n = len(points)
    per = (n + tp - 1) // tp
    table, _ = fixed_len(n, c)
    _, piece = fixed_len(per, c)
    assert n <= 8 and table <= 1024 and tp * (12 + piece) <= 6144 and fixed_len(n, c)[1] <= 6144
    text = case(points, scalars, c, check=False)
    first, rest = text.split("\n", 1)
    return first.replace(">>> vesta_msm_canon ", ">>> vesta_msm_fixed_par_canon ", 1) + f" {tp}\n" + rest


def par_len(n, c, tp, wp):
    return tp * wp * (12 + scratch_len((n + tp - 1) // tp, c))


def case_par(points, scalars, c, tp, wp):
    """The same sum through vesta_msm_par (vesta_msm_par_canon): tp term parts, wp window
    ranges."""
    assert len(points) <= 16 and 1 <= wp <= 127 // c + 1 and par_len(len(points), c, tp, wp) <= 6144
    text = case(points, scalars, c, check=False)
    first, rest = text.split("\n", 1)
    return first.replace(">>> vesta_msm_canon ", ">>> vesta_msm_par_canon ", 1) + f" {tp} {wp}\n" + rest


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "expect"
    g = [lift(x) for x in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12)]
    neg = (g[0][0], Q - g[0][1])
    lines = []
    if mode == "expect":
        for k in (0, 1, 2, P - 1, 2**254 + 12345):
            lines.append(case([g[0]], [k], 4))
        lines.append(case([g[0], g[0], g[0]], [5, 5, 7], 3))          # one bucket, doubling
        lines.append(case([g[0], neg], [9, 9], 4))                     # cancels
        lines.append(case(g[:4], [3, P - 3, 2**200 + 1, 1], 5))
        lines.append(case_fixed(g[:3], [3, P - 3, 2**200 + 1], 9))
        # several threads: term parts and window ranges, including empty parts (tp > n)
        lines.append(case_par(g[:4], [3, P - 3, 2**200 + 1, 1], 5, 2, 2))
        lines.append(case_par([g[0], neg], [9, 9], 4, 2, 1))
        lines.append(case_fixed_par(g[:3], [3, P - 3, 2**200 + 1], 5, 2))
        # the variable-time inversion (fqInvVar) on its own, canonical in and out
        rng = random.Random("vesta-inv")
        for a in [0, 1, 2, 3, Q - 1, Q - 2, 1 << 200, (1 << 254) - 1, 3 << 120, 5 ** 100 % Q] + \
                 [rng.randrange(Q) for _ in range(6)]:
            r = pow(a, -1, Q) if a else 0
            lines.append(f">>> vesta_fq_inv_var [0,0,0,0] [{','.join(map(str, limbs(a)))}]\n()\n"
                         f"out = [{', '.join(map(str, limbs(r)))}]")
    else:
        rng = random.Random("vesta-msm")
        for n, c in ((5, 2), (8, 3), (12, 4), (12, 6), (12, 9)):
            for _ in range(3):
                pts = [rng.choice(g) for _ in range(n)]
                lines.append(case(pts, [rng.randrange(P) for _ in range(n)], c))
        lines.append(case(g[:8], [P - 1] * 8, 5))
        lines.append(case([g[1]] * 12, [rng.randrange(P) for _ in range(12)], 4))
        # one point and one scalar n times: every window has two buckets of n points, so the
        # tree levels have odd and even numbers of additions (partial lane groups)
        for n in (2, 3, 5, 7, 9, 13, 16):
            lines.append(case([g[2]] * n, [rng.randrange(P)] * n, 4))
        # P and -P alternating in one bucket: equal and opposite points meet in the tree
        neg3 = (g[3][0], Q - g[3][1])
        k = rng.randrange(P)
        lines.append(case([g[3], neg3, g[3], g[3], neg3, g[3], g[3]], [k] * 7, 3))
        # scalars below 2^(c-1) put each point alone in bucket k of the lowest window, so the
        # running sum over the buckets (from the largest down) meets chosen points:
        p, q = g[4], g[5]
        mp, m2p = (p[0], Q - p[1]), mul(P - 2, p)
        lines.append(case([p, mp, q], [7, 5, 2], 4))       # running + bucket = identity
        lines.append(case([p, p, q], [7, 5, 2], 4))        # running + bucket = 2 running
        lines.append(case([p, m2p, q], [7, 6, 1], 4))      # partial sum + running = identity
        lines.append(case([p, m2p, mp, p], [7, 6, 4, 3], 4))   # both, then more buckets
        lines.append(case([p, mp], [1, 1], 2))             # one bucket, cancels
        # the identity as a base, written (0, 0)
        lines.append(case([None], [5], 4))
        lines.append(case([p, None, q], [3, 9, 2**200 + 7], 5))
        # fixed bases (vesta_prepare + vesta_msm_fixed): every window's multiples share one
        # bucket set
        for k in (0, 1, 2, P - 1, 2**254 + 12345):
            lines.append(case_fixed([g[0]], [k], 9))
        for n, c in ((2, 5), (3, 6), (2, 7), (2, 9), (2, 10)):
            for _ in range(2):
                pts = [rng.choice(g) for _ in range(n)]
                lines.append(case_fixed(pts, [rng.randrange(P) for _ in range(n)], c))
        lines.append(case_fixed([p, p, q], [P - 1] * 3, 6))            # equal points meet
        lines.append(case_fixed([p, mp], [k, k], 6))                  # opposite: identity
        lines.append(case_fixed([p, None], [7, 9], 6))                # identity base
        lines.append(case_fixed([None], [7], 6))
        # 2^c P and P with scalars 3 and 3 * 2^c: the same table point (window 0 of the
        # first, window 1 of the second) twice in bucket 3, then its negation
        p32 = mul(32, p)
        lines.append(case_fixed([p32, p], [3, 3 * 32], 5))
        lines.append(case_fixed([(p32[0], Q - p32[1]), p], [3, 3 * 32], 5))
        lines.append(case_fixed([p32, p, q], [3, 3 * 32, 0], 5))       # and a zero scalar
        # several threads (vesta_msm_par): term parts x window ranges, parts beyond n empty,
        # one window per range, a range of all windows, results that cancel across parts
        for n, c, tp, wp in ((12, 4, 3, 2), (5, 2, 2, 8), (5, 3, 8, 3), (16, 5, 4, 2),
                             (16, 4, 1, 2), (9, 6, 3, 1), (1, 6, 2, 10)):
            pts = [rng.choice(g) for _ in range(n)]
            lines.append(case_par(pts, [rng.randrange(P) for _ in range(n)], c, tp, wp))
        lines.append(case_par([p, mp, p, mp], [k, k, 5, 5], 4, 2, 3))     # parts cancel
        lines.append(case_par([p, None, q, mp], [3, 9, 2**200 + 7, 3], 5, 4, 2))
        for n, c, tp in ((3, 5, 2), (2, 5, 2), (2, 7, 2), (3, 5, 3), (2, 4, 2), (2, 8, 2)):
            pts = [rng.choice(g) for _ in range(n)]
            lines.append(case_fixed_par(pts, [rng.randrange(P) for _ in range(n)], c, tp))
        lines.append(case_fixed_par([p, mp], [k, k], 5, 2))          # the parts cancel
        lines.append(case_fixed_par([p, None, q], [7, 9, 2], 5, 3))  # an identity base alone
        # 16 terms: the bucket trees of two windows at a time
        for c in (3, 4, 5):
            pts = [rng.choice(g) for _ in range(16)]
            lines.append(case(pts, [rng.randrange(P) for _ in range(16)], c))
        # the same with 16 terms (two groups of four buckets per window at c = 4)
        lines.append(case([p, mp, p, p, m2p, q, mp, p, g[6], g[7], g[8], g[9], p, mp, q, q],
                          [8, 7, 6, 5, 4, 3, 2, 1, 8, 1, 7, 2, 3, 3, 6, 6], 4))
    print("\n".join(lines))


main()
