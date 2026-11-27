"""Expected outputs of the `gpu` cases of SPEC-v3 §5 (tests/cases/gpu_*.clvr beyond the
Metal kickoff's, which live in metal.py). Loaded by tools/gen_case_expects.py, which calls
`register`.

A `par(gpu) for` means the sequential chunk loop, so each model is a plain Python loop,
operation by operation in Clever's evaluation order, raising `Trap` where the program
traps. Nothing here is derived from `clever run` or from a GPU run; tests/metal/run.sh
compares the GPU with these and with the interpreter.
"""

M8, M16, M32, M64 = (2**w - 1 for w in (8, 16, 32, 64))


def register(m):
    Trap, Out = m.Trap, m.Out
    OOB = m.OOB
    mul, wadd, wmul, rem = m.mul, m.wadd, m.wmul, m.rem
    CASE = m.CASE

    # ---- gpu_dp4a: c + the dot product of the four signed bytes of a and b, wrapping
    def sbytes(x):
        return [((x >> (8 * k)) & 0xFF) - (0x100 if (x >> (8 * k)) & 0x80 else 0) for k in range(4)]

    def dp4a(a, b, c):
        s = c + sum(p * q for p, q in zip(sbytes(a), sbytes(b)))
        s &= 0xFFFFFFFF
        return s - (1 << 32) if s >> 31 else s

    rng4 = __import__("random").Random(0xD94A)
    da = [0, 0xFFFFFFFF, 0x80808080, 0x7F7F7F7F, 0x7F80FF01] + [rng4.getrandbits(32) for _ in range(60)]
    db = [0, 0xFFFFFFFF, 0x80808080, 0x80808080, 0x01FF8002] + [rng4.getrandbits(32) for _ in range(60)]
    dc = [0, 2**31 - 1, -2**31, 5, 5] + [rng4.randrange(-2**31, 2**31) for _ in range(60)]
    lst = lambda vs: "[" + ",".join(map(str, vs)) + "]"  # noqa: E731
    CASE["gpu_dp4a"] = [
        ("dp4aK", lambda o, a, b, c: Out(None, ("out", [dp4a(x, y, z) for x, y, z in zip(da, db, dc)])),
         [[lst([0] * len(da)), lst(da), lst(db), lst(dc)]]),
    ]

    def idx(a, i):
        if i >= len(a):
            raise Trap(OOB)
        return a[i]

    def count(*cs):
        if any(c != cs[0] for c in cs):
            raise Trap(OOB)
        return cs[0]

    # ------------------------------------------------------------------ gpu_elements

    TABLE = [3, 1, 4, 1, 5, 9, 2, 6]

    def mix(i, o, a, k):
        # out = a[i] *% k ^ i.truncU32()   (`*%` binds tighter than `^`)
        return wmul(32, idx(a, i), k) ^ (i & M32)

    def run(out, a, k):
        out = list(out)
        for i in range(len(out)):
            out[i] = mix(i, out[i], a, k)
        return Out(None, ("out", out))

    def mix_one(a, i, k, seed):
        return mix(i, seed, a, k)

    def affine(out, c, seed):
        out = list(out)
        ca, cb = c[1], c[2]
        local = [seed, wadd(64, seed, 1), wmul(64, seed, 3), seed ^ 0xFF]
        for i in range(len(out)):
            v = wmul(64, ca, out[i])
            v = wadd(64, v, cb)
            v = wadd(64, v, local[i % 4])
            out[i] = wadd(64, v, TABLE[i % 8])
        return Out(None, ("out", out))

    def sums(out, x, y):
        out = list(out)
        n = count(len(out), len(x))
        for i in range(n):
            out[i] = wadd(64, x[i], idx(y, i))
        return Out(None, ("out", out))

    def pick(out, t):
        out = list(out)
        for i in range(len(out)):
            out[i] = t[out[i] % 5] ^ (i & M16 & 0xFF)
        return Out(None, ("out", out))

    def wide(out, w):
        out = list(out)
        for i in range(len(out) // 64):
            for j in range(64):
                out[64 * i + j] = wadd(32, out[64 * i + j] ^ idx(w, j), i & M32)
        return Out(None, ("out", out))

    def triples(out, a, b):
        out = list(out)
        for i in range(len(out) // 3):
            c = 3 * i
            out[c] = wadd(8, out[c], idx(a, i))
            out[c + 1] = out[c + 1] ^ b[1]
            out[c + 2] = wadd(8, wadd(8, b[0], b[2]), out[c + 2])
        return Out(None, ("out", out))

    def gather(out, t):
        out = list(out)
        for i in range(len(out)):
            out[i] = idx(t, out[i])
        return Out(None, ("out", out))

    def scale_all(out, k):
        out = list(out)
        for i in range(len(out)):
            out[i] = mul(32, out[i], k)
        return Out(None, ("out", out))

    def shift_signed(out, d):
        out = list(out)
        for i in range(len(out)):
            j = rem(i, len(d))
            v = (out[i] + d[j]) % 2**64
            out[i] = v - 2**64 if v >= 2**63 else v
        return Out(None, ("out", out))

    def cpu_elems(out, k):
        return Out(None, ("out", [wadd(64, wmul(64, x, k), i) for i, x in enumerate(out)]))

    A100 = [(i * 2654435761) & M32 for i in range(100)]
    U1000 = [(i * 0x9E3779B97F4A7C15) & M64 for i in range(1000)]
    W64 = [(i * 40503 + 7) & M32 for i in range(64)]
    S3 = [(i * 37 + 11) & M8 for i in range(3 * 77)]

    CASE["gpu_elements"] = [
        ("run", run, [[[0, 0, 0], [1, 2, 3], 5], [[7] * 100, A100, 0x9E3779B9], [[], [], 1],
                      [[0] * 4, [1, 2, 3], 2], [[0] * 33, A100[:33], M32]]),
        ("mixOne", mix_one, [[[1, 2, 3], 2, 5, 9], [A100, 99, 3, 0], [[1, 2], 2, 1, 1]]),
        ("affine", affine, [[[1, 2, 3, 4, 5, 6, 7, 8, 9], ("Affine", 3, 4), 10],
                            [U1000, ("Affine", M64, 0x1234), M64], [[], ("Affine", 1, 1), 1]]),
        ("sums", sums, [[[0] * 5, [1, 2, 3, 4, 5], [10, 20, 30, 40, 50]],
                        [[0] * 1000, U1000, U1000[::-1]], [[0] * 3, [1, 2, 3], [1, 2]],
                        [[0] * 3, [1, 2], [1, 2, 3]], [[], [], []]]),
        ("pick", pick, [[[0, 1, 2, 3, 4, 5, 6, 300, 999], [10, 20, 30, 40, 50]],
                        [[M16] * 70, [M16, 1, 2, 3, 0x8000]], [[], [1, 2, 3, 4, 5]]]),
        ("wide", wide, [[[(i * 3) & M32 for i in range(192)], W64], [[M32] * 64, W64],
                        [[1] * 130, W64], [[0] * 128, W64[:63]], [[], []]]),
        ("triples", triples, [[S3, S3[:77], [1, 2, 3]], [[255] * 9, [1, 2, 255], [255, 128, 1]],
                              [[0] * 8, [1, 2], [0, 0, 0]], [[0] * 6, [1], [1, 1, 1]]]),
        ("gather", gather, [[[0, 1, 2, 3], [10, 11, 12, 13]], [[3] * 50, [5, 6, 7, 8]],
                            [[0] * 40 + [9] + [1] * 40, [5, 6, 7]], [[], []]]),
        ("scaleAll", scale_all, [[[1, 2, 3], 7], [list(range(100)), 0x1000000],
                                 [[1] * 64 + [0x10000] + [1] * 64, 0x10000], [[], 2]]),
        ("shiftSigned", shift_signed, [[[1, -2, 3, -4, 5], [-1, 1]],
                                       [[-2**63, 2**63 - 1, 0], [-1, 1, 5]],
                                       [[1, 2], []], [[], []]]),
        ("cpuElems", cpu_elems, [[[1, 2, 3], 5], [U1000, M64], [[], 3]]),
    ]

    # ------------------------------------------------------------------ gpu_poseidon2

    import importlib.util
    import os
    here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    spec = importlib.util.spec_from_file_location("poseidon2_ref", os.path.join(here, "poseidon2_ref.py"))
    p2 = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(p2)
    P = p2.P

    def perm_states(states, rounds=1):
        out = list(states)
        for i in range(len(out) // 12):
            s = out[12 * i:12 * i + 12]
            for _ in range(rounds):
                s = p2.permute(s)
            out[12 * i:12 * i + 12] = s
        return out

    def perm_batch(states):
        return Out(None, ("states", perm_states(states)))

    def perm_chain_batch(states, rounds):
        return Out(None, ("states", perm_states(states, rounds)))

    # canonical states: the first is [0..11], then pseudo-random ones and edge values
    ST = list(range(12)) + [(i * 0x9E3779B97F4A7C15 + 12345) % P for i in range(12 * 40)]
    EDGE = [P - 1] * 12 + [0] * 12 + [P - 1 - i for i in range(12)]
    p2_inputs = [[ST[:12]], [ST], [EDGE], [ST[:12 * 3 + 5]], [[]], [ST[:7]]]

    CASE["gpu_poseidon2"] = [
        ("permBatch", perm_batch, p2_inputs),
        ("permBatchFast", perm_batch, p2_inputs),
        ("permBatchCpu", perm_batch, p2_inputs),
        ("permBatchSeq", perm_batch, p2_inputs),
        ("permChainBatch", perm_chain_batch, [[ST[:12 * 5], 3], [EDGE, 2], [ST[:12], 0], [[], 4]]),
        ("permChainBatchCpu", perm_chain_batch, [[ST[:12 * 5], 3], [EDGE, 2], [ST[:12], 0], [[], 4]]),
    ]

    # ------------------------------------------------------------------ gpu_msm

    # textbook Vesta (y^2 = x^3 + 5 over GF(q)) in affine coordinates, as in
    # tests/models/crypto/vesta_ref.py (which runs its generator on import, so it is not loaded)
    class vr:
        Q = 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001

        @staticmethod
        def sqrt(a):
            Q = vr.Q
            s, t = 0, Q - 1
            while t % 2 == 0:
                s, t = s + 1, t // 2
            z = 2
            while pow(z, (Q - 1) // 2, Q) != Q - 1:
                z += 1
            mm, c, r, u = s, pow(z, t, Q), pow(a, (t + 1) // 2, Q), pow(a, t, Q)
            while u != 1:
                i, uu = 0, u
                while uu != 1:
                    uu, i = uu * uu % Q, i + 1
                b = pow(c, 1 << (mm - i - 1), Q)
                mm, c, r, u = i, b * b % Q, r * b % Q, u * b * b % Q
            return r

        @staticmethod
        def lift(x):
            Q = vr.Q
            while pow((x**3 + 5) % Q, (Q - 1) // 2, Q) != 1:
                x += 1
            y = vr.sqrt((x**3 + 5) % Q)
            assert (y * y - x**3 - 5) % Q == 0
            return (x, y)

        @staticmethod
        def add(a, b):
            Q = vr.Q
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

    Q = vr.Q
    R = 2**256 % Q
    RINV = pow(2**256, -1, Q)
    ONE = R

    def limbs(x):
        return [(x >> (64 * i)) & M64 for i in range(4)]

    def unlimbs(ws):
        return sum(w << (64 * i) for i, w in enumerate(ws))

    def mmul(a, b):
        return a * b * RINV % Q

    def fq_mul_batch(out, a, b):
        out = list(out)
        n = count(len(out) // 4, len(a) // 4, len(b) // 4)
        for i in range(n):
            out[4 * i:4 * i + 4] = limbs(mmul(unlimbs(a[4 * i:4 * i + 4]), unlimbs(b[4 * i:4 * i + 4])))
        return Out(None, ("out", out))

    def fq_mul_chain_batch(xs, y, n):
        xs = list(xs)
        yv = unlimbs(y)
        for i in range(len(xs) // 4):
            a = unlimbs(xs[4 * i:4 * i + 4])
            for _ in range(n):
                a = mmul(a, yv)
            xs[4 * i:4 * i + 4] = limbs(a)
        return Out(None, ("xs", xs))

    # Jacobian arithmetic of lib/crypto/vesta.clvr on Montgomery representatives
    def jdbl(p):
        x, y, z = p
        a = mmul(x, x)
        b = mmul(y, y)
        c = mmul(b, b)
        xb = (x + b) % Q
        d = 2 * ((mmul(xb, xb) - a - c) % Q) % Q
        e = 3 * a % Q
        f = mmul(e, e)
        x3 = (f - 2 * d) % Q
        y3 = (mmul(e, (d - x3) % Q) - 8 * c) % Q
        z3 = 2 * mmul(y, z) % Q
        return (x3, y3, z3)

    def jadd_affine(p, x2, y2):
        x1, y1, z1 = p
        if z1 == 0:
            return (x2, y2, ONE)
        z1z1 = mmul(z1, z1)
        u2 = mmul(x2, z1z1)
        s2 = mmul(y2, mmul(z1, z1z1))
        h = (u2 - x1) % Q
        r = 2 * ((s2 - y1) % Q) % Q
        if h == 0:
            return jdbl(p) if r == 0 else (0, 0, 0)
        hh = mmul(h, h)
        i = 4 * hh % Q
        j = mmul(h, i)
        v = mmul(x1, i)
        x3 = (mmul(r, r) - j - 2 * v) % Q
        y3 = (mmul(r, (v - x3) % Q) - 2 * mmul(y1, j)) % Q
        zh = (z1 + h) % Q
        z3 = (mmul(zh, zh) - z1z1 - hh) % Q
        return (x3, y3, z3)

    def affine_of(p):
        """The affine point of a Jacobian triple of Montgomery representatives, or None."""
        x, y, z = (c * RINV % Q for c in p)
        if z == 0:
            return None
        zi = pow(z, -1, Q)
        return (x * zi * zi % Q, y * zi * zi * zi % Q)

    def bucket(k, pts, idx, off):
        p = (0, 0, 0)
        want = None
        for j in range(idx_(off, k), idx_(off, k + 1)):
            e = idx_(idx, j)
            e = m.mul(64, 8, e)
            w = [idx_(pts, e + t) for t in range(8)]
            x2, y2 = unlimbs(w[:4]), unlimbs(w[4:])
            p = jadd_affine(p, x2, y2)
            want = vr.add(want, (x2 * RINV % Q, y2 * RINV % Q))
        # the independent check: the Jacobian sum is the textbook affine sum
        assert affine_of(p) == want, (k, p, want)
        return limbs(p[0]) + limbs(p[1]) + limbs(p[2])

    def idx_(a, i):
        if i >= len(a):
            raise Trap(OOB)
        return a[i]

    def bucket_sums(out, pts, idx, off):
        out = list(out)
        for k in range(len(out) // 12):
            out[12 * k:12 * k + 12] = bucket(k, pts, idx, off)
        return Out(None, ("out", out))

    def bucket_one(pts, idx, off, k):
        return bucket(k, pts, idx, off)

    rnd = __import__("random").Random(5)
    FE = [rnd.randrange(Q) for _ in range(40)] + [Q - 1, 0, 1, R, Q - 2, 2**254]
    FA = [w for x in FE[:23] for w in limbs(x)]
    FB = [w for x in FE[23:46] for w in limbs(x)]
    fq_in = [[[0] * 4, [1, 0, 0, 0], [1, 0, 0, 0]], [[0] * len(FA), FA, FB],
             [[0] * 8, FA[:8], FB[:12]], [[], [], []], [[0] * 4, limbs(Q - 1), limbs(Q - 1)]]
    PTS = [vr.lift(x) for x in (2, 7, 11, 19)]
    PTS = PTS + [(PTS[3][0], (Q - PTS[3][1]) % Q)] + [vr.lift(x) for x in (23, 29, 31)]
    PT = [w for (x, y) in PTS for w in limbs(x * R % Q) + limbs(y * R % Q)]
    LISTS = [[], [0], [1, 2], [0, 0], [3, 4], [3, 4, 1], [0, 1, 2, 3, 5, 6, 7]]
    IDX = [i for l in LISTS for i in l]
    OFF = [0]
    for l in LISTS:
        OFF.append(OFF[-1] + len(l))
    NB = len(LISTS)
    bucket_in = [[[0] * (12 * NB), PT, IDX, OFF], [[0] * 12, PT, [0], [0, 1]],
                 [[0] * 24, PT, [1, 99], [0, 1, 2]], [[0] * 36, PT, IDX, OFF[:3]],
                 [[], PT, IDX, OFF], [[0] * 24, PT, [5, 5, 5, 5], [0, 4, 6]]]

    CASE["gpu_msm"] = [
        ("fqMulBatch", fq_mul_batch, fq_in),
        ("fqMulBatchCpu", fq_mul_batch, fq_in),
        ("fqMulChainBatch", fq_mul_chain_batch, [[FA, limbs(FE[30]), 5], [FA[:4], limbs(R), 3],
                                                 [FA[:8], limbs(0), 2], [[], limbs(1), 9]]),
        ("fqMulChainBatchCpu", fq_mul_chain_batch, [[FA, limbs(FE[30]), 5], [FA[:4], limbs(R), 3]]),
        ("bucketSums", bucket_sums, bucket_in),
        ("bucketSumsCpu", bucket_sums, bucket_in),
        ("bucketSumsSeq", bucket_sums, bucket_in),
        ("bucketOne", bucket_one, [[PT, IDX, OFF, 6], [PT, IDX, OFF, 0], [PT, IDX, OFF, 7]]),
    ]

    # ------------------------------------------------------------------ gpu_reduce

    def tree(vals, grain, empty, combine):
        """SPEC-v3 §5.4 as written: grains folded in index order, then adjacent pairs
        level by level with an odd last value carried; empty() for no values."""
        rs = []
        for lo in range(0, len(vals), grain):
            acc = empty
            for v in vals[lo:lo + grain]:
                acc = combine(acc, v)
            rs.append(acc)
        if not rs:
            return empty
        while len(rs) > 1:
            nxt = [combine(rs[j], rs[j + 1]) for j in range(0, len(rs) - 1, 2)]
            if len(rs) % 2:
                nxt.append(rs[-1])
            rs = nxt
        return rs[0]

    def mk(grain, empty, combine, f=lambda i, x: x):
        return lambda xs: tree([f(i, x) for i, x in enumerate(xs)], grain, empty, combine)

    lin = lambda a, b: wadd(64, wmul(64, a, 3), b)
    stats_c = lambda a, b: (a[0] + b[0] & M64, a[1] + b[1] & M64, max(a[2], b[2]), a[3] != b[3])

    def stats(xs, k):
        vals = []
        for x in xs:
            y = wmul(32, x, k)
            vals.append((1, y, y, (y & 1) == 1))
        return m.Tup(tree(vals, 8, (0, 0, 0, False), stats_c))

    def div_red(xs, d):
        vals = []
        for i, x in enumerate(xs):
            vals.append(m.div(x, idx(d, i)))
        return tree(vals, 4, 0, lambda a, b: wadd(64, a, b))

    R64 = [(i * 0x9E3779B97F4A7C15 + 7) & M64 for i in range(3000)]
    R32 = [(i * 2654435761 + 3) & M32 for i in range(3000)]
    u64_in = [[[]], [[5]], [[1, 2]], [[1, 2, 3, 4, 5]], [R64[:1023]], [R64[:1024]],
              [R64[:1025]], [R64[:2049]], [R64]]
    u32_in = [[[]], [[9]], [R32[:7]], [R32[:33]], [R32[:1000]], [R32]]

    CASE["gpu_reduce"] = [
        ("maxGpu", mk(1024, 0, max), u64_in),
        ("maxCpu", mk(1024, 0, max), u64_in),
        ("minGpu1", mk(1, M32, min), u32_in),
        ("xorGpu2", mk(2, 0, lambda a, b: a ^ b, lambda i, x: x ^ (i & M32)), u32_in),
        ("sumGpu", mk(1024, 0, lambda a, b: wadd(64, a, b), lambda i, x: wmul(64, x, x)), u64_in),
        ("sumCpu4", mk(4, 0, lambda a, b: wadd(64, a, b), lambda i, x: wmul(64, x, x)), u64_in),
        ("linGpu1", mk(1, 0, lin), u64_in),
        ("linGpu2", mk(2, 0, lin), u64_in),
        ("linGpu", mk(1024, 0, lin), u64_in),
        ("linCpu2", mk(2, 0, lin), u64_in),
        ("statsGpu", stats, [[[], 3], [[1, 2, 3], 3], [R32[:100], 7], [R32, M32]]),
        ("divGpu", div_red, [[[10, 20, 30], [1, 2, 3]], [[5] * 9, [1] * 8 + [0]],
                             [[5] * 9, [1] * 8], [[], []]]),
    ]
