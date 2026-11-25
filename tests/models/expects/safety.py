"""Expected outputs of the Safety/Parallel cases of SPEC-v1: secret data (§9) and `par for`
(§10). Loaded by tools/gen_case_expects.py, which calls `register`.

`Secret<T>` has the values of `T` and `declassify` is the identity (§9.3), so the models of
the `sec_` cases are plain integer code: a `select` is a Python conditional, never the
mask formula the compiler emits. `par for` means the sequential loop (§10.3), so the models
of the `par_` cases are sequential loops. Nothing here is derived from `clever run`.
"""
import importlib.util
import pathlib
import random

M8, M16, M32, M64, M128 = (2**w - 1 for w in (8, 16, 32, 64, 128))
GOLD = 0x9E3779B97F4A7C15


def load(path):
    """The module at `path` (relative to the repository root)."""
    p = pathlib.Path(__file__).resolve().parents[3] / path
    spec = importlib.util.spec_from_file_location("model_" + p.stem, p)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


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

    # ------------------------------------------------------------------ sec_hw (§8.3)

    hw = load("tests/hw/check.py")                     # the models of the intrinsics
    aes = hw.aes_model
    keccak_f = load("tests/models/crypto/keccak_ref.py")._keccak_f
    rnd = random.Random(0x5EC)

    def u8s(n):
        return [rnd.getrandbits(8) for _ in range(n)]

    def words(n, w):
        return [rnd.getrandbits(w) for _ in range(n)]

    def le(ws, w):
        return hw.pack(ws, w // 8)

    def aes_secret(out, block, rk):
        s = aes.xor(block, rk[:16])
        for r in range(1, 10):
            s = aes.enc_round(s, rk[16 * r:16 * r + 16])
        return Out(None, ("out", aes.enc_last(s, rk[160:176])))

    def aes_secret4(out, inp, key):
        return Out(None, ("out", sum([aes.enc_round(inp[16 * j:16 * j + 16], key) for j in range(4)], [])))

    def clmul_secret(out, h, x):
        a, b = le(h, 64), le(x, 64)
        return Out(None, ("out", hw.words(hw.m_clmulLo(a + b) + hw.m_clmulHi(b + a), 8)))

    def sha256_secret(st, wk):
        r = hw.words(hw.m_sha256Rounds4(le(st, 32) + le(wk, 32)), 4)
        sched = hw.words(hw.m_sha256Sched4(le(r[0:4] + 3 * wk, 32)), 4)
        return Out(None, ("st", sched + r[4:8]))

    def sha512_secret(st, wk):
        r = hw.words(hw.m_sha512Rounds2(le(st, 64) + le(wk, 64)), 8)
        sched = hw.words(hw.m_sha512Sched2(le(r[0:4] + 3 * wk, 64)), 8)
        return Out(None, ("st", sched + r[2:8]))

    def crc_secret(c, b, w, x):
        return hw.crc32_raw(c, bytes([b]) + le([w], 32) + le([x], 64))

    KEY = list(aes.FIPS197[0][0])
    RK = sum(aes.key_expansion(KEY), [])
    CASE["sec_hw"] = [
        ("aesSecret", aes_secret, [[[0] * 16, list(p), RK] for p in (aes.FIPS197[0][1], aes.SP_PT[:16])] +
         [[[0] * 16, u8s(16), u8s(176)]]),
        ("aesSecret4", aes_secret4, [[[0] * 64, u8s(64), u8s(16)], [[0] * 64, [255] * 64, [0] * 16]]),
        ("subWords", lambda a, b: Tup((aes.sub_word(a), aes.sub_word(b))), [[0, M32], [0x00010253, 1]]),
        ("clmulSecret", clmul_secret, [[[0] * 4, words(2, 64), words(2, 64)], [[0] * 4, [M64] * 2, [M64] * 2]]),
        ("sha256Secret", sha256_secret, [[words(8, 32), words(4, 32)], [[M32] * 8, [0] * 4]]),
        ("sha512Secret", sha512_secret, [[words(8, 64), words(2, 64)], [[M64] * 8, [0] * 2]]),
        ("keccakSecret", lambda s: Out(None, ("s", list(keccak_f(s)))), [[[0] * 25], [words(25, 64)]]),
        ("keccakSecret2", lambda s, t: Out(None, ("s", list(keccak_f(s))), ("t", list(keccak_f(t)))),
         [[[0] * 25, words(25, 64)]]),
        ("keccakPublic", lambda s: Out(keccak_f(s)[0] == 0xF1258F7940E1DDE7, ("s", list(keccak_f(s)))),
         [[[0] * 25], [[1] * 25]]),
        ("crcSecret", crc_secret, [[0, 0, 0, 0], [M32, 0x61, 0x64636261, 0x6867666564636261]]),
        ("dotSecret", lambda acc, a, b: (acc + 4 * a * b) & M32, [[0, 255, 255], [M32, 2, 3]]),
        ("branchPublic", lambda w: int(w == 0), [[0], [1]]),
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

    # ------------------------------------------------------------------ par_ (§10)
    # `par for` means the sequential loop of §10.3. For `X.chunks(n)`: X, then n, then
    # count = len / n + (len % n != 0) (n == 0 traps), then chunk i is
    # X[i * n : i * n + min(n, len - i * n)].

    def par_chunks(xs, n):
        count = div(len(xs), n) + (1 if len(xs) % n != 0 else 0)
        return [(i, i * n, min(n, len(xs) - i * n)) for i in range(count)]

    def mixw(x, i):
        return wmul(64, x ^ wmul(64, i, GOLD), 0xBF58476D1CE4E5B9)

    def par_tag(buf, n):
        buf = list(buf)
        for i, off, ln in par_chunks(buf, n):
            for j in range(ln):
                buf[off + j] = wadd(64, mixw(buf[off + j], i), j)
        return Out(None, ("buf", buf))

    def par_lens(buf, n):
        buf = list(buf)
        for i, off, ln in par_chunks(buf, n):
            buf[off] = ln & M32
            if ln > 1:
                buf[off + 1] = i & M32
        return Out(None, ("buf", buf))

    def par_bump(buf, n):
        buf = list(buf)
        for i, off, ln in par_chunks(buf, n):
            for j in range(ln):
                buf[off + j] = add(8, buf[off + j], 1)
        return Out(None, ("buf", buf))

    def par_trap_at(buf, bad):
        buf = list(buf)
        for i, off, ln in par_chunks(buf, 2):
            d = 0 if i == bad else 3
            buf[off] = div(buf[off], d)
            if ln < 2:
                raise Trap(OOB)
            buf[off + 1] = wadd(16, buf[off + 1], buf[off])
        return Out(None, ("buf", buf))

    def par_on_array(x, n):
        a = [x] * 10
        for i, off, ln in par_chunks(a, n):
            for j in range(ln):
                a[off + j] = wadd(32, wmul(32, a[off + j], add(32, i & M32, 1)), j & M32)
        acc = 0
        for v in a:
            acc = wadd(32, wmul(32, acc, 31), v)
        return acc

    def par_tail(buf, skip, n):
        buf = list(buf)
        rest = sub(64, len(buf), skip)
        view = buf[skip:skip + rest]
        for i, off, ln in par_chunks(view, n):
            buf[skip + off] = wadd(64, i, 100)
        return Out(None, ("buf", buf))

    P13 = [rng.getrandbits(64) for _ in range(13)]
    B16 = [rng.getrandbits(8) for _ in range(16)]
    W16 = [rng.getrandbits(16) for _ in range(16)]
    CASE["par_chunks"] = [
        ("tag", par_tag, [[P13, 1], [P13, 13], [P13[:12], 3], [P13, 3], [P13, 4], [P13, 12],
                          [P13, 14], [P13, 1000], [P13[:5], M64], [P13[:5], M64 - 1],
                          [[], 1], [[], M64], [P13, 0], [[], 0]]),
        ("lens", par_lens, [[[0] * 10, 3], [[0] * 10, 5], [[0] * 10, 10], [[0] * 10, 11],
                            [[0] * 10, 1], [[0] * 7, 2], [[0] * 5, M64], [[], 4], [[0] * 3, 0]]),
        ("bump", par_bump, [[B16, 5], [[1, 2, 3, 4, 5, 6, 7, 8], 3], [[0, 1, 2, 255, 4], 2],
                            [[0] * 8, 8], [[], 2], [[7], 0]]),
        ("trapAt", par_trap_at, [[W16, 99], [W16, 3], [W16, 0], [W16, 7], [W16, 8],
                                 [W16[:15], 99], [W16[:15], 3], [[], 0]]),
        ("onArray", par_on_array, [[5, 1], [5, 3], [7, 4], [M32, 10], [9, 11], [9, M64], [1, 0]]),
        ("tail", par_tail, [[P13[:6], 0, 2], [P13[:6], 1, 2], [P13[:6], 2, 3], [P13[:6], 6, 2],
                            [P13[:6], 7, 2], [P13[:6], 1, 0], [P13[:6], 3, M64]]),
    ]

    def ex_chunks(xs, n):
        return [xs[i * n:(i + 1) * n] for i in range(len(xs) // n)]

    def same_count(*counts):
        if any(c != counts[0] for c in counts):
            raise Trap(OOB)
        return counts[0]

    def word4(c):
        return c[0] | (c[1] << 8) | (c[2] << 16) | (c[3] << 24)

    def par_reverse_each(buf):
        buf = list(buf)
        for i in range(len(buf) // 3):
            buf[3 * i], buf[3 * i + 2] = buf[3 * i + 2], buf[3 * i]
        return Out(None, ("buf", buf))

    def par_pack(out, msg):
        out = list(out)
        for i in range(same_count(len(out), len(msg) // 4)):
            out[i] = word4(msg[4 * i:4 * i + 4]) ^ (i & M32)
        return Out(None, ("out", out))

    def par_add_into(out, a, b):
        out = list(out)
        for i in range(same_count(len(out) // 2, len(a) // 2, len(b) // 2)):
            out[2 * i] = add(16, a[2 * i], b[2 * i])
            out[2 * i + 1] = wadd(16, a[2 * i + 1], b[2 * i + 1])
        return Out(None, ("out", out))

    CASE["par_exact"] = [
        ("reverseEach", par_reverse_each, [[B16], [B16[:15]], [B16[:2]], [[]], [B16[:3]]]),
        ("pack", par_pack, [[[0] * 4, B16], [[0] * 3, B16[:15]], [[0] * 4, B16[:15]], [[], []],
                            [[], B16[:3]], [[7], []], [[0] * 3, B16]]),
        ("addInto", par_add_into, [[[0] * 8, W16[:8], W16[8:]], [[0] * 9, W16[:9], W16[:9]],
                                   [[0] * 8, W16[:8], W16[:6]], [[0] * 2, [65535, 1], [1, 65535]],
                                   [[0] * 2, [65534, 1], [1, 65535]], [[], [], []],
                                   [[9], [8], [7]]]),
    ]

    SALT = 0x0123456789ABCDEF
    TABLE = [3, 5, 7, 11]

    def par_everything(out, n, w, flag, pa, pb, key, extra, acc):
        out, acc = list(out), list(acc)
        v = SALT ^ n
        r = wmul(64, 7, 3)
        local = [n, wadd(64, n, 1), wadd(64, n, 2)]
        for i, off, ln in par_chunks(out, n):
            x = v
            for t in (r, w >> 64, w & M64, TABLE[i & 3], key[i & 3]):
                x = wadd(64, x, t)
            if flag:
                s = 0
                for e in extra:
                    s = wadd(64, s, e)
                x ^= s
            for t in (acc[0], acc[1], local[i % 3], pa, (pb << 1) & M64, pa):
                x = wadd(64, x, t)
            for j in range(ln):
                out[off + j] = wadd(64, x, j)
        acc[0] = wadd(64, acc[0], 1)
        return Out(None, ("out", out), ("acc", acc))

    K4 = [rng.getrandbits(64) for _ in range(4)]
    E5 = [rng.getrandbits(64) for _ in range(5)]
    W128 = rng.getrandbits(128)
    CASE["par_capture"] = [
        ("everything", par_everything, [
            [[0] * 9, 2, W128, True, 1, 2, K4, E5, [10, 20]],
            [[0] * 9, 4, W128, False, M64, M64, K4, E5, [M64, 1]],
            [[0] * 9, 9, 0, True, 0, 1 << 63, K4, [], [0, 0]],
            [[0] * 9, 1, M128, True, 5, 6, [0] * 4, E5, [1, 2]],
            [[], 3, W128, True, 1, 2, K4, E5, [M64, M64]],
            [[0] * 3, 0, W128, True, 1, 2, K4, E5, [10, 20]]]),
    ]

    def par_spread(out, x, y):
        out = list(out)
        v = [x, y, x ^ y, wadd(32, x, y)]
        for i in range(len(out) // 16):
            for k in range(4):
                out[16 * i + 4 * k:16 * i + 4 * k + 4] = list(wadd(32, v[k], i & M32).to_bytes(4, "little"))
        return Out(None, ("out", out))

    CASE["par_vec"] = [
        ("spread", par_spread, [[[0] * 64, 1, 2], [[0] * 70, M32, 5], [[0] * 15, 1, 1], [[], 0, 0],
                                [[0] * 16, 0x80000000, 0x7FFFFFFF]]),
    ]
