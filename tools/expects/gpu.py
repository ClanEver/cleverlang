"""Expected outputs of the `gpu` cases of SPEC-v3 §5 (tests/cases/gpu_*.clv beyond the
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

