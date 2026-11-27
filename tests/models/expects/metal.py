"""Expected outputs of the `par(gpu) for` cases (SPEC-v1 §10.5): tests/cases/gpu_*.clvr.
Loaded by tools/gen_case_expects.py, which calls `register`.

A `par(gpu) for` means the sequential chunk loop, so each model is a plain Python loop over
the chunks, operation by operation in Clever's evaluation order, raising `Trap` where the
program traps. Nothing here is derived from `clever run` or from a GPU run;
tests/metal/run.sh compares the GPU with these and with the interpreter.
"""

M8, M16, M32, M64, M128 = (2**w - 1 for w in (8, 16, 32, 64, 128))
P = 0xFFFF_FFFF_0000_0001


def register(m):
    Trap, Out = m.Trap, m.Out
    OVF, DIV0, OOB, SHIFT = m.OVF, m.DIV0, m.OOB, m.SHIFT
    add, sub, mul, wadd, wsub, wmul, div, rem = m.add, m.sub, m.mul, m.wadd, m.wsub, m.wmul, m.div, m.rem
    CASE = m.CASE
    PRE = "precondition failed"

    def chunks(s, n):
        return [s[i * n:(i + 1) * n] for i in range(len(s) // n)]

    def count(*cs):
        if any(c != cs[0] for c in cs):
            raise Trap(OOB)
        return cs[0]

    def fmul(a, b):
        """The canonical Goldilocks product of the source (inputs below 2^64)."""
        lo, hi = (a * b) & M64, (a * b) >> 64
        hi_hi, hi_lo = hi >> 32, hi & M32
        t0 = (lo - hi_hi) & M64
        if lo < hi_hi:
            t0 = (t0 - M32) & M64
        t1 = (hi_lo * M32) & M64
        r = (t0 + t1) & M64
        if r < t1:
            r = (r + M32) & M64
        return r - P if r >= P else r

    # ------------------------------------------------------------------ gpu_basic

    def squares(buf):
        return Out(None, ("buf", [fmul(x, x) for x in buf]))

    def pairs(out, a, k):
        out = list(out)
        n = count(len(out), len(a) // 2)
        for i in range(n):
            out[i] = wadd(64, fmul(a[2 * i], a[2 * i + 1]), wmul(64, i, k))
        return Out(None, ("out", out))

    def mix(out, a, b):
        out = list(out)
        n = count(len(out) // 2, len(a) // 2, len(b) // 3)
        for i in range(n):
            x, y = a[2 * i:2 * i + 2], b[3 * i:3 * i + 3]
            out[2 * i] = add(32, mul(32, x[0], 3), y[0])
            out[2 * i + 1] = ((x[1] << 8) & M32) | (y[1] ^ y[2])
        return Out(None, ("out", out))

    def captures(out, f, a, b, c, d):
        out = list(out)
        e = add(64, d // 3, 1)
        for i in range(len(out)):
            base = add(64, add(64, add(64, a, b << 8), c << 24), e)
            out[i] = wadd(64, base, i) if f else wsub(64, base, i)
        return Out(None, ("out", out))

    def local_source(seed):
        t = [0] * 6
        for i in range(3):
            t[2 * i] = wadd(64, seed, i)
            t[2 * i + 1] = fmul(seed, add(64, i, 2))
        acc = 0
        for x in t:
            acc ^= x
        return acc

    def twice(buf, tmp):
        buf, tmp = list(buf), list(tmp)
        n = count(len(tmp), len(buf))
        for i in range(n):
            tmp[i] = wadd(64, buf[i], 1)
        n = count(len(buf), len(tmp))
        for i in range(n):
            buf[i] = fmul(tmp[i], tmp[i])
        return Out(None, ("buf", buf), ("tmp", tmp))

    def iterate(buf, n):
        buf = list(buf)
        for r in range(n):
            buf = [fmul(x, wadd(64, x, r)) for x in buf]
        return Out(None, ("buf", buf))

    def unequal(out, a):
        out = list(out)
        n = count(len(out), len(a) // 2)
        for i in range(n):
            out[i] = a[2 * i]
        return Out(None, ("out", out))

    BIG = [3, 5, P - 1, 7, 1 << 40, M64, P, 0, 1, 0x1234_5678_9ABC_DEF0]
    CASE["gpu_basic"] = [
        ("squares", squares, [[BIG], [[]], [[2]], [list(range(1, 40))]]),
        ("pairs", pairs, [[[0, 0], [2, 3, 4, 5], 100], [[0] * 5, BIG, M64], [[], [], 1],
                          [[0], [9], 1], [[0, 0], [1, 2], 0], [[0] * 4, BIG, 7]]),
        ("mix", mix, [[[0] * 4, [1, 2, 3, 4], [5, 6, 7, 8, 9, 10]],
                      [[0] * 2, [65535, 65535], [255, 255, 0]],
                      [[0] * 4, [1, 2, 3, 4], [5, 6, 7]], [[], [], []],
                      [[1, 2, 3], [1, 2, 3], [1, 2, 3, 4]]]),
        ("captures", captures, [[[0] * 5, True, 200, 60000, 4000000000, M64],
                                [[0] * 5, False, 1, 2, 3, 4], [[0] * 3, False, 0, 0, 0, 0],
                                [[], True, 1, 1, 1, 1]]),
        ("localSource", local_source, [[0], [1], [P - 1], [M64]]),
        ("twice", twice, [[BIG, [0] * 10], [[1, 2], [0, 0, 0]], [[], []], [[M64], [5]]]),
        ("iterate", iterate, [[BIG, 0], [BIG, 1], [BIG, 5], [[], 3]]),
        ("unequal", unequal, [[[0, 0], [1, 2, 3, 4]], [[0, 0], [1, 2, 3]], [[0], [1, 2, 3, 4]],
                              [[0, 0, 0], [1, 2, 3, 4]]]),
    ]

    # ------------------------------------------------------------------ gpu_traps

    def add_one(buf):
        return Out(None, ("buf", [add(32, x, 1) for x in buf]))

    def div_each(buf, d):
        buf = list(buf)
        n = count(len(buf), len(d))
        for i in range(n):
            buf[i] = div(buf[i], d[i])
        return Out(None, ("buf", buf))

    TABLE = [11, 22, 33, 44, 55]

    def idx(a, i):
        if i >= len(a):
            raise Trap(OOB)
        return a[i]

    def lookup(out, ix):
        out = list(out)
        n = count(len(out), len(ix) // 2)
        for i in range(n):
            k = ix[2 * i:2 * i + 2]
            out[i] = add(16, idx(TABLE, k[0]), idx(k, k[1]))
        return Out(None, ("out", out))

    def shifts(buf, by):
        buf = list(buf)
        n = count(len(buf), len(by))
        for i in range(n):
            if by[i] >= 64:
                raise Trap(SHIFT)
            buf[i] = (buf[i] << by[i]) & M64
        return Out(None, ("buf", buf))

    def poly(x):
        acc = 1
        for k in range(3):
            v = add(32, x, k)
            acc = add(32, acc, mul(32, v, v))
        return acc

    def deep(buf):
        return Out(None, ("buf", [poly(x) for x in buf]))

    def halves(buf):
        out = []
        for x in buf:
            if x % 2 != 0:
                raise Trap(PRE)
            out.append(x // 2)
        return Out(None, ("buf", out))

    def limit(buf, cap):
        return Out(None, ("buf", [sub(64, cap, i) for i in range(len(buf))]))

    CASE["gpu_traps"] = [
        ("addOne", add_one, [[[1, 2, 3]], [[1, M32, 3]], [[M32]], [[0] * 9 + [M32]], [[]]]),
        ("divEach", div_each, [[[100, 200, 300], [1, 2, 3]],
                               [[8] * 8, [1, 2, 0, 4, 5, 6, 7, 8]],
                               [[8] * 8, [1, 2, 3, 4, 5, 6, 7, 0]],
                               [[100, 200], [1, 2, 3]], [[], []], [[5], [0]]]),
        ("lookup", lookup, [[[0, 0], [0, 0, 4, 1]], [[0, 0], [0, 0, 5, 1]],
                            [[0, 0], [0, 2, 4, 1]], [[0] * 3, [1, 1, 2, 0, 3, 1]],
                            [[0], [255, 0]], [[0], [4, 255]]]),
        ("shifts", shifts, [[[1, 1, 1], [0, 1, 63]], [[1, 1, 1], [0, 64, 1]],
                            [[M64], [255]], [[M64, 3], [8, 62]]]),
        ("deep", deep, [[[0, 1, 2, 100]], [[0, 65535, 2]], [[37000, 37836]], [[37837]],
                        [[1, 2, 3, 46340, 5]], [[]]]),
        ("halves", halves, [[[0, 2, 4, 100]], [[0, 2, 5, 100]], [[1]], [[]]]),
        ("limit", limit, [[[0] * 5, 10], [[0] * 5, 4], [[0] * 5, 3], [[0], 0], [[0, 0], 0]]),
    ]

    # ------------------------------------------------------------------ gpu_control

    def find(c, x):
        for k in range(8):
            if c[k] == x:
                return k
        return 99

    def first_pair(c, s, n):
        for a in range(n):
            for b in range(add(64, a, 1), n):
                if wadd(8, c[a], c[b]) == s:
                    return add(64, mul(64, a, 16), b)
        return 255

    def search(out, msg, x, n):
        out = list(out)
        cnt = count(len(out) // 2, len(msg) // 8)
        for i in range(cnt):
            c = msg[8 * i:8 * i + 8]
            out[2 * i] = find(c, x)
            out[2 * i + 1] = first_pair(c, x, 8 if n > 8 else n)
        return Out(None, ("out", out))

    def classify(x, d):
        if d != 0 and x // d > 10:
            return 3
        if d == 0 or x % d == 0:
            return 2
        if x > 100:
            return 1
        return 0

    def classes(out, d):
        out = list(out)
        n = count(len(out), len(d))
        for i in range(n):
            out[i] = classify(out[i], d[i])
        return Out(None, ("out", out))

    def steps(n):
        cnt = 0
        for _ in range(200):
            if n <= 1:
                return cnt
            n = n // 2 if n % 2 == 0 else add(64, mul(64, 3, n), 1)
            cnt = add(64, cnt, 1)
        return cnt

    def collatz(buf):
        return Out(None, ("buf", [steps(x) for x in buf]))

    def prefix(buf):
        buf = list(buf)
        for i in range(len(buf) // 4):
            acc = 0
            for k in range(4):
                v = buf[4 * i + k]
                if v % 2 == 1 or k == 3:
                    acc = wadd(32, acc, v)
                buf[4 * i + k] = acc
        return Out(None, ("buf", buf))

    MSG = [1, 2, 3, 4, 5, 6, 7, 8, 9, 9, 250, 6, 0, 0, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7]
    CASE["gpu_control"] = [
        ("search", search, [[[0] * 6, MSG, 7, 8], [[0] * 6, MSG, 3, 8], [[0] * 6, MSG, 0, 100],
                            [[0] * 6, MSG, 14, 3], [[0] * 6, MSG, 6, 0], [[0] * 4, MSG, 1, 8],
                            [[], [], 1, 1], [[0] * 6, MSG, 12, 5]]),
        ("searchInline", search, [[[0] * 6, MSG, 7, 8], [[0] * 6, MSG, 3, 8], [[0] * 6, MSG, 0, 100],
                                  [[0] * 6, MSG, 14, 3], [[0] * 6, MSG, 6, 0], [[], [], 1, 1],
                                  [[0] * 6, MSG, 12, 5]]),
        ("classes", classes, [[[0, 5, 50, 200, 101, 7, 99], [0, 5, 4, 300, 7, 0, 100]],
                              [[], []], [[1, 2], [1]]]),
        ("collatz", collatz, [[[0, 1, 2, 3, 6, 7, 27, 97, 871]], [[M64]], [[M64 // 3 + 1, 5]],
                              [[]], [[6171, 77031, 837799]]]),
        ("prefix", prefix, [[[1, 2, 3, 4, 5, 6, 7, 8]], [[M32, 1, 2, 3]], [[2, 4, 6, 8, 9]],
                            [[]], [[1, 2, 3]]]),
    ]

    # ------------------------------------------------------------------ gpu_mem

    WEIGHTS = [3, 5, 7, 11]
    BYTES = [1, 2, 3, 4, 5, 6, 7, 8]

    def dot(a, b):
        s = 0
        for k in range(4):
            s = wadd(64, s, wmul(64, a[k], b[k]))
        return s

    def dots(out, v):
        out = list(out)
        n = count(len(out) // 3, len(v) // 4)
        for i in range(n):
            x = v[4 * i:4 * i + 4]
            local = [wadd(64, x[k], i) for k in range(4)]
            r = local[::-1]
            out[3 * i:3 * i + 3] = [dot(x, WEIGHTS), dot(local, x), dot(r, WEIGHTS)]
        return Out(None, ("out", out))

    def rotate(buf):
        buf = list(buf)
        for i in range(len(buf) // 4):
            c = buf[4 * i:4 * i + 4]
            buf[4 * i:4 * i + 4] = [c[3], c[0], c[1], c[2]]
        return Out(None, ("buf", buf))

    def le(bs):
        return int.from_bytes(bytes(bs), "little")

    def be(bs):
        return int.from_bytes(bytes(bs), "big")

    def words(out, msg):
        out = list(out)
        n = count(len(out) // 8, len(msg) // 8)
        for i in range(n):
            c = msg[8 * i:8 * i + 8]
            lo, hi = le(c[0:4]), be(c[4:8])
            o = list((lo ^ le(BYTES[4:8])).to_bytes(4, "big"))
            o += list(((hi >> 16) & M16).to_bytes(2, "little"))
            o += [c[1], BYTES[i % 8]]
            out[8 * i:8 * i + 8] = o
        return Out(None, ("out", out))

    def unaligned(out, msg):
        out = list(out)
        n = count(len(out), len(msg) // 11)
        for i in range(n):
            c = msg[11 * i:11 * i + 11]
            out[i] = le(c[3:11]) ^ le(c[1:3])
        return Out(None, ("out", out))

    def stats(out, v):
        out = list(out)
        n = count(len(out) // 3, len(v) // 4)
        for i in range(n):
            c = v[4 * i:4 * i + 4]
            s, cnt, mx = 0, 0, 0
            for x in c:
                s, cnt, mx = add(64, s, x), add(8, cnt, 1), max(mx, x)
            out[3 * i:3 * i + 3] = [s, cnt, mx]
        return Out(None, ("out", out))

    def flags(out, v):
        out = list(out)
        n = count(len(out), len(v) // 4)
        for i in range(n):
            c = v[4 * i:4 * i + 4]
            acc = 0
            for x in c:
                t = mul(16, x, 257)
                if x % 2 == 1:
                    acc ^= t
            out[i] = acc
        return Out(None, ("out", out))

    V8 = [1, 2, 3, 4, M64, P, 1 << 63, 12345678901234567]
    B24 = [(37 * k + 11) % 256 for k in range(24)]
    CASE["gpu_mem"] = [
        ("dots", dots, [[[0] * 6, V8], [[0] * 3, V8[:4]], [[], []], [[0] * 3, V8], [[0] * 6, V8[:7]]]),
        ("rotate", rotate, [[[1, 2, 3, 4, 5, 6, 7, 8]], [[M32, 0, 1, 2]], [[1, 2, 3]], [[]]]),
        ("words", words, [[[0] * 24, B24], [[0] * 8, B24[:8]], [[0] * 16, B24[:23]], [[], []],
                          [[0] * 8, [255] * 8]]),
        ("unaligned", unaligned, [[[0, 0], B24[:22]], [[0], [255] * 11], [[0, 0], B24[:21]],
                                  [[], B24[:10]]]),
        ("stats", stats, [[[0] * 6, [1, 2, 3, 4, M32, M32, M32, 7]], [[0] * 3, [0, 0, 0, 0]],
                          [[], []], [[0] * 3, [9, 8, 7, 6, 5]]]),
        ("flags", flags, [[[0, 0], [1, 2, 3, 4, 255, 254, 253, 7]], [[0], [0, 0, 0, 0]],
                          [[0], [255, 255, 255, 255]], [[], []]]),
    ]

    # ------------------------------------------------------------------ gpu_u128

    def rot128(v, s, left):
        s %= 128
        if not left:
            s = (128 - s) % 128
        return ((v << s) | (v >> (128 - s))) & M128 if s else v

    def rot64(v, s, left):
        s %= 64
        if not left:
            s = (64 - s) % 64
        return ((v << s) | (v >> (64 - s))) & M64 if s else v

    def wide(out, a):
        out = list(out)
        n = count(len(out) // 2, len(a) // 2)
        for i in range(n):
            p = wadd(128, a[2 * i] * a[2 * i + 1], i)
            out[2 * i:2 * i + 2] = [p & M64, p >> 64]
        return Out(None, ("out", out))

    def divmod128(out, a):
        out = list(out)
        n = count(len(out) // 4, len(a) // 4)
        for i in range(n):
            x = a[4 * i:4 * i + 4]
            nn, d = (x[0] << 64) | x[1], (x[2] << 64) | x[3]
            q = div(nn, d)
            r = rem(nn, d)
            out[4 * i:4 * i + 4] = [q >> 64, q & M64, r >> 64, r & M64]
        return Out(None, ("out", out))

    def shifts128(out, a, k):
        out = list(out)
        n = count(len(out) // 2, len(a) // 2)
        for i in range(n):
            x = a[2 * i:2 * i + 2]
            v = (x[0] << 64) | x[1]
            s = k % 128
            w = rot128(v, s, True) ^ (v >> s) ^ (1 if v > M64 else 0)
            out[2 * i] = (w >> 64) ^ rot64(x[0], k % 64, False)
            out[2 * i + 1] = (w & M64) ^ rot64(x[1], k % 64, True)
        return Out(None, ("out", out))

    def square128(out, a):
        out = list(out)
        n = count(len(out) // 2, len(a) // 2)
        for i in range(n):
            v = (a[2 * i] << 64) | a[2 * i + 1]
            w = mul(128, v, v)
            out[2 * i:2 * i + 2] = [w >> 64, w & M64]
        return Out(None, ("out", out))

    W = [M64, M64, 3, 5, P, P - 1, 0, 9, 1 << 63, 2]
    D = [0, 100, 0, 7, M64, M64, 0, 3, 1, 0, 0, M64, 5, 6, 7, 8]
    CASE["gpu_u128"] = [
        ("wide", wide, [[[0] * 10, W], [[0] * 2, [M64, M64]], [[], []], [[0] * 4, W[:3]]]),
        ("divmod", divmod128, [[[0] * 16, D], [[0] * 4, [1, 2, 0, 0]], [[0] * 4, [M64, M64, 0, 1]],
                               [[0] * 4, [0, 5, M64, M64]], [[0] * 8, D[:8] ]]),
        ("shifts", shifts128, [[[0] * 10, W, 0], [[0] * 10, W, 1], [[0] * 10, W, 64],
                               [[0] * 10, W, 127], [[0] * 10, W, 200], [[0] * 4, W[:4], 37]]),
        ("square", square128, [[[0] * 4, [0, 5, 0, M64]], [[0] * 4, [0, M64, 1, 0]],
                               [[0] * 2, [0, 1 << 63]], [[0] * 6, [0, 3, 0, 4, 0, 1 << 32]]]),
    ]

    # ------------------------------------------------------------------ gpu_signed

    def smin(w):
        return -(1 << (w - 1))

    def smax(w):
        return (1 << (w - 1)) - 1

    def swrap(w, v):
        return ((v + (1 << (w - 1))) % (1 << w)) - (1 << (w - 1))

    def schk(w, v):
        if not smin(w) <= v <= smax(w):
            raise Trap(OVF)
        return v

    def stdiv(w, a, b):
        """Truncating division; traps on a zero divisor and on MIN / -1."""
        if b == 0:
            raise Trap(DIV0)
        if a == smin(w) and b == -1:
            raise Trap(OVF)
        q = abs(a) // abs(b)
        return -q if (a < 0) != (b < 0) else q

    def sflags(x, y):
        return (1 if x < y else 0) | (2 if x <= y else 0) | (4 if x > y else 0) | (8 if x >= y else 0)

    def sops(w):
        def run(out, a):
            out = list(out)
            n = count(len(out) // 7, len(a) // 2)
            for i in range(n):
                x, y = a[2 * i], a[2 * i + 1]
                q = stdiv(w, x, y)
                r = x - y * stdiv(w, x, y)
                # Python's >> on a negative number is the arithmetic shift
                out[7 * i:7 * i + 7] = [q, r, x >> 1, x >> (w - 1), (x * y) >> w,
                                        sflags(x, y), swrap(w, swrap(w, x * y) + y)]
            return Out(None, ("out", out))
        return run

    def shift_by(buf, by):
        buf = list(buf)
        n = count(len(buf), len(by))
        for i in range(n):
            if by[i] >= 64:
                raise Trap(SHIFT)
            buf[i] = buf[i] >> by[i]
        return Out(None, ("buf", buf))

    def widen(out, a):
        out = list(out)
        n = count(len(out) // 2, len(a) // 2)
        for i in range(n):
            x, y = a[2 * i], a[2 * i + 1]
            out[2 * i:2 * i + 2] = [schk(64, x + y), x * y]
        return Out(None, ("out", out))

    def sgrid(w):
        return [smin(w), smin(w) + 1, -7, -2, -1, 0, 1, 2, 7, smax(w) - 1, smax(w)]

    def no_zero_pairs(w):
        """Every grid pair with a nonzero divisor that is not MIN / -1, flattened."""
        g = sgrid(w)
        return [v for x in g for y in g if y != 0 and not (x == smin(w) and y == -1)
                for v in (x, y)]

    def ops_calls(w):
        ok = no_zero_pairs(w)
        return [[[0] * (7 * (len(ok) // 2)), ok], [[], []], [[0] * 7, [-7, 2]],
                [[0] * 21, [5, 3, -9, 0, 1, 1]],          # division by zero in chunk 1
                [[0] * 14, [1, 1, smin(w), -1]],          # MIN / -1 overflows
                [[0] * 14, [1, 2, 3, 4, 5, 6]]]           # unequal chunk counts

    CASE["gpu_signed"] = [
        ("ops32", sops(32), ops_calls(32)),
        ("ops64", sops(64), ops_calls(64)),
        ("shiftBy", shift_by, [[[smin(64), -1, -1000, smax(64), 12345, -12345],
                                [0, 63, 3, 62, 1, 7]],
                               [[-8, -8], [3, 64]], [[], []]]),
        ("widen", widen, [[[0] * 22, sgrid(32)], [[0] * 4, [smin(32), smin(32), smax(32), smax(32)]],
                          [[], []], [[0] * 2, [-1, 1]]]),
    ]
