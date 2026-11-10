"""Expected outputs of the Safety/Parallel cases of SPEC-v1: secret data (§9) and `par for`
(§10). Loaded by tools/gen_case_expects.py, which calls `register`.

`Secret<T>` has the values of `T` and `declassify` is the identity (§9.3), so the models of
the `sec_` cases are plain integer code: a `select` is a Python conditional, never the
mask formula the compiler emits. `par for` means the sequential loop (§10.3), so the models
of the `par_` cases are sequential loops. Nothing here is derived from `clever run`.
"""
import random

M8, M16, M32, M64, M128 = (2**w - 1 for w in (8, 16, 32, 64, 128))
GOLD = 0x9E3779B97F4A7C15


def register(m):
    Trap, Out, Tup = m.Trap, m.Out, m.Tup
    OVF, DIV0, OOB = m.OVF, m.DIV0, m.OOB
    add, sub, mul, wadd, wsub, wmul, div = m.add, m.sub, m.mul, m.wadd, m.wsub, m.wmul, m.div
    CASE = m.CASE

    def rotl(x, k):
        k %= 64
        return ((x << k) | (x >> (64 - k))) & M64 if k else x

    def rotr(x, k):
        return rotl(x, (64 - k % 64) % 64)

    # ------------------------------------------------------------------ sec_basic (§9)

    def cswap(swap, x, y):
        x, y = list(x), list(y)
        if swap:
            x, y = y, x
        return Out(None, ("x", x), ("y", y))

    def verify(tag, want):
        return tag == want

    def mask_sel(x, y, a, b):
        return a if x < y else b

    def sel(c, a, b):
        return a if c else b

    def var_cond(x, y):
        c = x < y
        c = c != (x == 7)
        c = (not c) or ((y == 9) and c)
        return x if c else y

    def min_max(x, y):
        return Tup((min(x, y), max(x, y)))

    def cond_sub(a, p):
        return a if a < p else a - p

    def arith(x, y, k):
        a = wadd(64, x, y)
        b = wsub(64, wmul(64, a, GOLD), y)
        c = ((b << 7) & M64) ^ (b >> 3) ^ rotl(b, k) ^ rotr(a, 13)
        w = c * x
        return ((c * y) >> 64) ^ (w & M64) ^ (w >> 64) ^ (a ^ M64)

    def classify(x):
        if x == 0:
            return 1
        return 2 if x & 1 == 1 else 3

    rng = random.Random(0x5EC2E7)
    K32 = [rng.getrandbits(8) for _ in range(32)]
    K32b = list(K32)
    K32b[31] ^= 0x80
    K32c = list(K32)
    K32c[0] ^= 1
    X5 = [rng.getrandbits(64) for _ in range(5)]
    Y5 = [rng.getrandbits(64) for _ in range(5)]
    BOOLS = [False, True]

    def sel_args(w):
        hi = (1 << w) - 1
        return [[c, a, b] for c in BOOLS for a, b in ((0, hi), (hi, 0), (1, 2), (hi - 1, hi))]

    PAIRS = [[0, 0], [0, 1], [1, 0], [M64, M64], [M64, 0], [0, M64], [7, 9], [7, 7], [5, 9],
             [1 << 63, (1 << 63) - 1]]
    CASE["sec_basic"] = [
        ("cswap", cswap, [[False, X5, Y5], [True, X5, Y5], [True, [0] * 5, [M64] * 5]]),
        ("verify", verify, [[K32, K32], [K32, K32b], [K32, K32c], [[0] * 32, [0] * 32]]),
        ("maskSel", mask_sel, [[1, 2, 7, 9], [3, 2, 7, 9], [2, 2, 7, 9], [0, M64, M64, 0],
                               [M64, 0, M64, 0]]),
        ("selBool", sel, [[c, a, b] for c in BOOLS for a in BOOLS for b in BOOLS]),
        ("sel8", sel, sel_args(8)),
        ("sel16", sel, sel_args(16)),
        ("sel32", sel, sel_args(32)),
        ("sel64", sel, sel_args(64)),
        ("sel128", sel, sel_args(128)),
        ("selPub", sel, sel_args(64)),
        ("bit8", lambda x, y: int(x < y), PAIRS),
        ("bit16", lambda x, y: int(x <= y), PAIRS),
        ("bit32", lambda x, y: int(x == y), PAIRS),
        ("bit64", lambda x, y: int(x != y), PAIRS),
        ("bit128", lambda x, y: int(x > y), PAIRS),
        ("varCond", var_cond, PAIRS),
        ("minMax", min_max, PAIRS),
        ("condSub", cond_sub, PAIRS + [[M64 - 3, M64 - 4294967295]]),
        ("arith", arith, [[x, y, k] for x, y in PAIRS[:6] for k in (0, 1, 63, 64, 200)]),
        ("classify", classify, [[0], [1], [2], [M64], [M64 - 1]]),
    ]

    # ------------------------------------------------------------------ sec_agg (§9)

    def mix(k, t):
        return wmul(64, k ^ t, GOLD)

    def record_field(k, ident):
        out = mix(k, 5)
        if ident > 3:
            out = wadd(64, out, 1)
        return out

    def local_array(x):
        a = [x, 1, 2, 3]
        a[1] = wmul(64, a[0], 3)
        a[2] = mix(a[1], x)
        return a[1] ^ a[2] ^ a[3]

    def inferred(x, i):
        a = [x, wadd(64, x, 1), 7]
        if i >= 3:
            raise Trap(OOB)
        return a[i]

    def sum32(xs):
        t = 0
        for v in xs:
            t = wadd(32, t, v)
        return t

    def xor_into(dst, src):
        dst = list(dst)
        for i in range(len(src)):
            if i >= len(dst):
                raise Trap(OOB)
            dst[i] ^= src[i]
        return Out(None, ("dst", dst))

    def fill_key(dst, v):
        return Out(None, ("dst", [v] * len(dst)))

    def copy_key(dst, src):
        if len(dst) != len(src):
            raise Trap(OOB)
        return Out(None, ("dst", list(src)))

    def words(buf, off):
        buf = list(buf)
        if off > len(buf) or 8 > len(buf) - off:
            raise Trap(OOB)
        w = int.from_bytes(bytes(buf[off:off + 8]), "little")
        buf[off:off + 8] = list(wmul(64, w, 3).to_bytes(8, "big"))
        return Out(w, ("buf", buf))

    def use_tuple(a, b):
        s, p = wadd(64, a, b), b >> 1
        return s if p == 0 else s ^ p

    def fold_blocks(key):
        acc = 0
        for i in range(len(key) // 4):
            for v in key[4 * i:4 * i + 4]:
                acc ^= v
        return acc

    def cswap_n(swap, x, y):
        if len(x) != len(y):
            raise Trap(OOB)
        x, y = list(x), list(y)
        if swap:
            x, y = y, x
        return Out(None, ("x", x), ("y", y))

    B12 = [rng.getrandbits(8) for _ in range(12)]
    W6 = [rng.getrandbits(32) for _ in range(6)]
    CASE["sec_agg"] = [
        ("pubArg", mix, [[0, 0], [1, 2], [M64, 1], [GOLD, GOLD]]),
        ("recordField", record_field, [[0, 0], [9, 3], [9, 4], [M64, M32]]),
        ("localArray", local_array, [[0], [1], [M64], [GOLD]]),
        ("inferred", inferred, [[5, 0], [5, 1], [M64, 1], [5, 2], [5, 3]]),
        ("sum", sum32, [[W6], [[]], [[M32, 1]], [[M32, M32, 2]]]),
        ("pubSlice", sum32, [[W6], [[]], [[M32, 1]]]),
        ("xorInto", xor_into, [[B12, B12[:5]], [B12[:5], B12[:5]], [B12[:4], B12[:5]], [[], []]]),
        ("fillKey", fill_key, [[B12, 0xAB], [[], 1], [[1], 0]]),
        ("copyKey", copy_key, [[[0] * 12, B12], [[0] * 11, B12], [[], []]]),
        ("words", words, [[B12, 0], [B12, 4], [B12, 5], [B12[:8], 0], [B12[:7], 0], [B12, 13]]),
        ("useTuple", use_tuple, [[1, 0], [1, 1], [M64, 2], [5, M64]]),
        ("foldBlocks", fold_blocks, [[B12], [B12[:11]], [B12[:3]], [[]]]),
        ("cswapN", cswap_n, [[True, X5, Y5], [False, X5, Y5], [True, X5[:3], Y5[:3]],
                             [True, X5, Y5[:4]], [True, [], []], [True, [1], [2]]]),
        ("pick", lambda k1, k2, which: k1 if which else k2, [[1, 2, True], [1, 2, False],
                                                             [M64, 0, True], [M64, 0, False]]),
    ]
