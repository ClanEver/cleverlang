"""Expected outputs of the `bytes` cases of SPEC-v3 §2: growable buffers (`Buf<T>`,
`Bytes`), copy-on-write, moves and drops, and the heap limit. Loaded by
tools/gen_case_expects.py, which calls `register`.

The heap model below reimplements the rules of SPEC-v3 §2.4 independently of the compiler
(`Clever/Flow/Heap.lean` is the code under test): a block of `s` bytes costs
`alignUp(s, 16) + 16` against the limit; every block has a 32-byte header and holds
`cap` elements of `esz` bytes; `alloc(0, _)` is the shared immortal empty block;
`reserve(b, need)` is `b` itself when it is unique and big enough (or when it is empty and
nothing is needed), else a new block of capacity `cap` (a copy for uniqueness) or
`max(need, 2·cap, ⌈32/esz⌉)` (growth), the elements copied, then the old one dropped;
`drop` frees a unique block and decrements a shared one; immortal blocks are never
counted. Each model mirrors the Clever source operation by operation: arguments before the
operation, a reassigned value made before the old one is dropped, the values of a scope
dropped at its end in reverse order, a moved value never dropped by its old owner.
Nothing here is derived from `clever run`.
"""

OOM = "out of memory"


def register(m):
    Trap = m.Trap
    CASE = m.CASE

    # `==` on byte sequences: equal iff same length and every byte equal; the flipped byte
    # (position `flip`) exists only when flip < n
    eq_args = [[n, f] for n in (0, 1, 7, 8, 9, 13, 15, 16, 17, 100) for f in sorted({0, max(n - 9, 0), n // 2, max(n - 1, 0), n + 3})]
    CASE["bytes_eq_words"] = [
        ("eqB", lambda n, f: f >= n, eq_args),
        ("neB", lambda n, f: f < n, eq_args),
        ("eqS", lambda n, f: f >= n, eq_args),
        ("eqView", lambda n, f: f >= n, eq_args),
        ("eqLen", lambda n, k: n == k, [[0, 0], [8, 9], [9, 8], [16, 16], [7, 15]]),
        ("eqArr", lambda x: x >= 12, [[0], [3], [8], [11], [20]]),
    ]

    class Heap:
        def __init__(self, limit=64 << 20):
            self.limit, self.used = limit, 0

        @staticmethod
        def cost(s):
            return (s + 15) // 16 * 16 + 16

        def halloc(self, size):
            if self.used + self.cost(size) > self.limit:
                raise Trap(OOM)
            self.used += self.cost(size)

        def hfree(self, size):
            self.used -= self.cost(size)

    class Block:
        def __init__(self, cap, data, esz, immortal=False):
            self.rc, self.cap, self.data, self.esz, self.immortal = 1, cap, data, esz, immortal

    def empty(esz):
        return Block(0, [], esz, immortal=True)

    def lit(bs):
        return Block(len(bs), list(bs), 1, immortal=True)

    def alloc(H, cap, length, esz):
        if cap == 0:
            return empty(esz)
        if cap >= 1 << 40:
            raise Trap(OOM)
        H.halloc(32 + cap * esz)
        return Block(cap, [0] * length, esz)

    def drop(H, b):
        if b is None or b.immortal:
            return
        if b.rc == 1:
            H.hfree(32 + b.cap * b.esz)
            b.rc = 0
        else:
            b.rc -= 1

    def share(b):
        if not b.immortal:
            b.rc += 1
        return b

    def reserve(H, b, need):
        if not b.immortal and b.rc == 1 and need <= b.cap:
            return b
        if len(b.data) == 0 and need == 0:
            return b
        if need <= b.cap:
            cap = b.cap
        else:
            cap = max(need, 2 * b.cap, (32 + b.esz - 1) // b.esz)
        n = alloc(H, cap, 0, b.esz)
        n.data = list(b.data)
        drop(H, b)
        return n

    class Var:
        """A variable holding a heap value (its cell)."""

        def __init__(self, b):
            self.b = b

        def move(self):
            b, self.b = self.b, None
            return b

    def push(H, v, x):
        b = reserve(H, v.b, len(v.b.data) + 1)
        b.data.append(x)
        v.b = b

    def push_le(H, v, x, k):
        b = reserve(H, v.b, len(v.b.data) + k)
        b.data += [(x >> (8 * i)) & 0xFF for i in range(k)]
        v.b = b

    def push_be(H, v, x, k):
        b = reserve(H, v.b, len(v.b.data) + k)
        b.data += [(x >> (8 * (k - 1 - i))) & 0xFF for i in range(k)]
        v.b = b

    def unique(H, v):
        """A writable view: copy-on-write."""
        v.b = reserve(H, v.b, len(v.b.data))
        return v.b

    def append(H, v, src):
        b = reserve(H, v.b, len(v.b.data) + len(src))
        b.data += list(src)
        v.b = b

    def resize(H, v, n, fill):
        k = len(v.b.data)
        if n < k:
            b = reserve(H, v.b, k)
            del b.data[n:]
            v.b = b
        elif n > k:
            b = reserve(H, v.b, n)
            b.data += [fill] * (n - k)
            v.b = b

    def truncate(H, v, n):
        k = len(v.b.data)
        if n < k:
            b = reserve(H, v.b, k)
            del b.data[n:]
            v.b = b

    def at(b, i):
        if i >= len(b.data):
            raise Trap(m.OOB)
        return b.data[i]

    def end(H, *vs):
        """The end of a scope: its variables, last declared first."""
        for v in reversed(vs):
            drop(H, v.b)

    class BytesV:
        """A `Bytes` result: rendered `x"0a0b"`."""

        def __init__(self, data):
            self.data = data

        def __str__(self):
            return 'x"' + "".join(f"{x:02x}" for x in self.data) + '"'

    def result(H, b):
        """The host receives a heap value and drops it."""
        data = list(b.data)
        drop(H, b)
        assert H.used == 0, "the model leaks"
        return BytesV(data)

    def scalar(H, x):
        assert H.used == 0, "the model leaks"
        return x

    def arg(H, xs, esz=1):
        """A heap argument as the host makes it (`clv_bytes_new`)."""
        b = alloc(H, len(xs), len(xs), esz)
        b.data = list(xs)
        return b

    # ------------------------------------------------------------------ heap_basic

    def build_(H, n):
        b = Var(empty(1))
        for i in range(n):
            push(H, b, i & 0xFF)
        return b.move()

    def build(n):
        H = Heap()
        return result(H, build_(H, n))

    def sum_(n):
        H = Heap()
        b = Var(build_(H, n))
        t = 0
        for i in range(len(b.b.data)):
            t = m.add(64, t, at(b.b, i))
        end(H, b)
        return scalar(H, t)

    def cow(n):
        H = Heap()
        b = Var(build_(H, n))
        c = Var(share(b.b))
        unique(H, b)
        b.b.data[0] = 200
        push(H, b, 7)
        r = len(c.b.data) * 1000 + at(c.b, 0) + len(b.b.data) * 1000000 + at(b.b, 0)
        end(H, b, c)
        return scalar(H, r)

    def literals():
        b, c = lit([1, 2, 0xFF]), lit(b"hi\n")
        return len(b.data) + len(c.data) + b.data[2] + c.data[2]

    def words(n):
        H = Heap()
        b = Var(alloc(H, 4, 0, 1))
        for i in range(n):
            push_le(H, b, i, 4)
        push_be(H, b, 0x0102, 2)
        return result(H, b.move())

    def grow(H, v, n):
        for i in range(n):
            push(H, v, (i + 1) & 0xFF)

    def extend(x, n):
        H = Heap()
        y = Var(arg(H, x))
        grow(H, y, n)
        return result(H, y.move())

    def lend(n):
        H = Heap()
        b = Var(empty(1))
        grow(H, b, n)
        c = Var(share(b.b))
        moved = c.move()
        k = len(moved.data)
        drop(H, moved)  # dropped at the end of `consume`
        r = k * 100 + len(b.b.data)
        end(H, b, c)
        return scalar(H, r)

    def view_cow(n):
        H = Heap()
        b = Var(build_(H, n))
        c = Var(share(b.b))
        s = unique(H, b)
        for i in range(len(s.data)):
            s.data[i] = 0
        t = sum(c.b.data) + sum(x * 1000 for x in b.b.data)
        end(H, b, c)
        return scalar(H, t)

    def edits(x):
        H = Heap()
        b = Var(arg(H, x))
        resize(H, b, 6, 9)
        truncate(H, b, 4)
        c = Var(alloc(H, len(b.b.data), len(b.b.data), 1))
        c.b.data = list(b.b.data)
        append(H, b, c.b.data)
        s = unique(H, b)
        if len(s.data) < 2:
            raise Trap(m.OOB)
        s.data[0], s.data[1] = 0xEF, 0xBE
        r = b.move()
        end(H, b, c)
        return result(H, r)

    def clear(x):
        H = Heap()
        b = Var(arg(H, x))
        truncate(H, b, 0)
        push(H, b, 5)
        r = len(b.b.data)
        end(H, b)
        return scalar(H, r)

    def zeros(n):
        H = Heap()
        return result(H, alloc(H, n, n, 1))

    def load_word(x, off):
        H = Heap()
        b = arg(H, x)
        if off > len(x) or 4 > len(x) - off:
            raise Trap(m.OOB)
        r = int.from_bytes(bytes(x[off:off + 4]), "little")
        drop(H, b)
        return scalar(H, r)

    def first_big(n, k):
        H = Heap()
        for i in range(n):
            b = Var(build_(H, i))
            if len(b.b.data) > k:
                r = len(b.b.data)
                end(H, b)
                return scalar(H, r)
            end(H, b)
        return scalar(H, 0)

    def break_out(n):
        H = Heap()
        t = 0
        for i in range(n):
            b = Var(build_(H, i))
            if i == 3:
                end(H, b)
                break
            t = m.add(64, t, len(b.b.data))
            end(H, b)
        return scalar(H, t)

    def reassign(n):
        H = Heap()
        b = Var(build_(H, n))
        new = build_(H, n + 1)
        drop(H, b.b)
        b.b = new
        c = Var(share(b.b))
        drop(H, b.b)
        b.b = empty(1)
        r = len(c.b.data) + len(b.b.data)
        end(H, b, c)
        return scalar(H, r)

    def words32(n):
        H = Heap()
        b = Var(empty(4))
        for i in range(n):
            push(H, b, m.mul(32, i, 3))
        t = 0
        for x in b.b.data:
            t = m.add(64, t, x)
        end(H, b)
        return scalar(H, t)

    CASE["heap_basic"] = [
        ("build", build, [[5], [0], [40]]),
        ("sum", sum_, [[10], [0], [300]]),
        ("cow", cow, [[3], [1], [33]]),
        ("literals", literals, [[]]),
        ("words", words, [[2], [0], [9]]),
        ("extend", extend, [[[7], 2], [[], 0], [[], 40], [list(range(32)), 1]]),
        ("lend", lend, [[5], [0], [70]]),
        ("viewCow", view_cow, [[4], [0], [40]]),
        ("edits", edits, [[[1, 2]], [[]], [list(range(10))]]),
        ("clear", clear, [[[1, 2, 3]], [[]]]),
        ("zeros", zeros, [[3], [0]]),
        ("loadWord", load_word, [[[1, 2, 3, 4, 5], 1], [[1, 2], 0], [[1, 2, 3, 4], 0],
                                 [[1, 2, 3, 4], 1], [[], 0]]),
        ("firstBig", first_big, [[10, 4], [3, 9], [0, 0]]),
        ("breakOut", break_out, [[10], [2], [0]]),
        ("reassign", reassign, [[4], [0]]),
        ("words32", words32, [[5], [0], [12]]),
    ]

    # ------------------------------------------------------------------ heap_cow

    def cbuild(H, n):
        b = Var(empty(1))
        for i in range(n):
            push(H, b, (i + 1) & 0xFF)
        return b

    def tot(b):
        return sum(b.data)

    def with_share(n, write):
        """`b = build(n); c = b.share(); write(b)`; then sum(c) * 1000 + sum(b)."""
        H = Heap()
        b = cbuild(H, n)
        c = Var(share(b.b))
        write(H, b)
        r = m.add(64, tot(c.b) * 1000, tot(b.b))
        end(H, b, c)
        return scalar(H, r)

    def zero_all(H, b):
        s = unique(H, b)
        s.data[:] = [0] * len(s.data)

    def zero_sub(H, b):
        k = m.sub(64, len(b.b.data), 2)
        s = unique(H, b)
        if 1 > len(s.data) or k > len(s.data) - 1:
            raise Trap(m.OOB)
        s.data[1:1 + k] = [0] * k

    def inc0(H, b):
        s = unique(H, b)
        s.data[0] = (at(s, 0) + 1) & 0xFF

    def push_two(H, b):
        push(H, b, 100)
        push(H, b, 101)

    def callee_share(n):
        H = Heap()
        b = cbuild(H, n)
        keep = Var(share(b.b))
        s = unique(H, b)
        if len(s.data) == 0:
            raise Trap(m.OOB)
        s.data[0] = 77
        inner = tot(keep.b) * 1000 + tot(b.b)
        end(H, keep)
        r = inner * 1000 + tot(b.b)
        end(H, b)
        return scalar(H, r)

    def store09(H, b):
        s = unique(H, b)
        if 2 > len(s.data):
            raise Trap(m.OOB)
        s.data[0:2] = [9, 9]

    def copy_zeros(H, b):
        z = Var(alloc(H, len(b.b.data), len(b.b.data), 1))
        s = unique(H, b)
        s.data[:] = list(z.b.data)
        # `z` lives to the end of the function: drop it with the others
        b.extra = z

    def with_share_z(n):
        H = Heap()
        b = cbuild(H, n)
        c = Var(share(b.b))
        copy_zeros(H, b)
        r = tot(c.b) * 1000 + tot(b.b)
        end(H, b, c, b.extra)
        return scalar(H, r)

    def chunks0(H, b):
        if len(b.b.data) % 2:
            pass  # chunksExact: the remainder is not visited
        s = unique(H, b)
        for i in range(0, len(s.data) - len(s.data) % 2, 2):
            s.data[i] = 0

    def via_truncate(n):
        H = Heap()
        b = cbuild(H, n)
        c = Var(share(b.b))
        truncate(H, b, 1)
        r = len(c.b.data) * 1000 + len(b.b.data)
        end(H, b, c)
        return scalar(H, r)

    def literal_shares(n):
        H = Heap()
        lv = Var(lit(b"abc"))
        t = 0
        for _ in range(n):
            c = Var(share(lv.b))
            t += len(c.b.data)
            end(H, c)
        w = Var(share(lv.b))
        unique(H, w).data[0] = 0
        r = t + tot(lv.b) * 1000 + tot(w.b)
        end(H, lv, w)
        return scalar(H, r)

    CASE["heap_cow"] = [
        ("viaSliceParam", lambda n: with_share(n, zero_all), [[4], [0], [40]]),
        ("viaSubView", lambda n: with_share(n, zero_sub), [[5], [2], [1]]),
        ("viaElement", lambda n: with_share(n, inc0), [[3], [0], [255]]),
        ("viaHandle", lambda n: with_share(n, push_two), [[3], [0], [32]]),
        ("viaCalleeShare", callee_share, [[3], [1], [0]]),
        ("viaStore", lambda n: with_share(n, store09), [[4], [1]]),
        ("viaCopyFrom", with_share_z, [[4], [0]]),
        ("viaChunks", lambda n: with_share(n, chunks0), [[4], [5], [0]]),
        ("viaTruncate", via_truncate, [[4], [0], [1]]),
        ("literalShares", literal_shares, [[1000000], [0]]),
    ]

    # ------------------------------------------------------------------ heap_flow

    KIB4 = 4096

    def ffill(H, n, x):
        b = Var(alloc(H, n, 0, 1))
        for _ in range(n):
            push(H, b, x)
        return b.move()

    def fl_pick(c, n):
        H = Heap(KIB4)
        b = Var(ffill(H, n, 1) if c else ffill(H, m.add(64, n, 1), 2))
        r = sum(b.b.data)
        end(H, b)
        return scalar(H, r)

    def fl_loop(k, n):
        H = Heap(KIB4)
        t = 0
        for _ in range(k):
            b = Var(ffill(H, n, 3))
            t = m.add(64, t, sum(b.b.data))
            end(H, b)
        return scalar(H, t)

    def fl_nested_return(k, n, stop):
        H = Heap(KIB4)
        outer = Var(ffill(H, n, 1))
        for i in range(k):
            a = Var(ffill(H, n, 2))
            if i == stop:
                b = Var(ffill(H, n, 3))
                r = sum(a.b.data) + sum(b.b.data) + sum(outer.b.data) + i
                end(H, outer, a, b)
                return scalar(H, r)
            end(H, a)
        r = sum(outer.b.data)
        end(H, outer)
        return scalar(H, r)

    def fl_nested_break(k, n, stop):
        H = Heap(KIB4)
        t = 0
        for _ in range(k):
            a = Var(ffill(H, n, 1))
            for j in range(k):
                b = Var(ffill(H, n, 2))
                if j == stop:
                    end(H, b)
                    break
                t = m.add(64, t, sum(b.b.data))
                end(H, b)
            t = m.add(64, t, sum(a.b.data))
            end(H, a)
        return scalar(H, t)

    def fl_contract(n):
        H = Heap(KIB4)
        b = Var(ffill(H, n, 9))
        if len(b.b.data) == 0:
            raise Trap("precondition failed")
        r = b.b.data[0]
        end(H, b)
        return scalar(H, r)

    def fl_temps(k, n):
        H = Heap(KIB4)
        t = 0
        for _ in range(k):
            tmp = Var(ffill(H, n, 1))
            t = m.add(64, t, sum(tmp.b.data))
            end(H, tmp)
        return scalar(H, t)

    CASE["heap_flow"] = [
        ("pick", fl_pick, [[True, 3], [False, 3], [True, 0], [False, 0], [True, 4048], [False, 4048]]),
        ("loop", fl_loop, [[100, 1000], [3, 4048], [3, 4049], [0, 0]]),
        ("nestedReturn", fl_nested_return, [[5, 900, 2], [5, 900, 9], [5, 1300, 0], [5, 1400, 0],
                                            [3, 2000, 9], [3, 2100, 9]]),
        ("nestedBreak", fl_nested_break, [[3, 500, 1], [3, 500, 0], [2, 1950, 5], [2, 2000, 5]]),
        ("contract", fl_contract, [[3], [0], [4048], [4049]]),
        ("temps", fl_temps, [[1000, 3000], [2, 4048], [2, 4049]]),
    ]

    # ------------------------------------------------------------------ mem_limit_small

    KIB = 1024

    def ml_zeros(n):
        H = Heap(KIB)
        b = Var(alloc(H, n, n, 1))
        r = len(b.b.data)
        end(H, b)
        return scalar(H, r)

    def ml_pushes(n):
        H = Heap(KIB)
        b = Var(empty(1))
        for i in range(n):
            push(H, b, i & 0xFF)
        r = len(b.b.data)
        end(H, b)
        return scalar(H, r)

    def ml_words(n):
        H = Heap(KIB)
        b = Var(empty(8))
        for i in range(n):
            push(H, b, i)
        r = len(b.b.data)
        end(H, b)
        return scalar(H, r)

    def ml_share_then_write(n):
        H = Heap(KIB)
        b = Var(alloc(H, n, 0, 1))
        push(H, b, 1)
        c = Var(share(b.b))
        unique(H, b).data[0] = 2
        r = len(b.b.data) + len(c.b.data) + b.b.data[0] * 10 + c.b.data[0] * 100
        end(H, b, c)
        return scalar(H, r)

    def ml_moved_on_one_branch(c, n, mm):
        H = Heap(KIB)
        a = Var(alloc(H, n, n, 1))
        k = 0
        if c:
            moved = a.move()
            k = len(moved.data)
            drop(H, moved)
        b = Var(alloc(H, mm, mm, 1))
        r = m.add(64, k, len(b.b.data))
        end(H, a, b)
        return scalar(H, r)

    def ml_reassign(n, mm):
        H = Heap(KIB)
        b = Var(alloc(H, n, n, 1))
        new = alloc(H, mm, mm, 1)
        drop(H, b.b)
        b.b = new
        r = len(b.b.data)
        end(H, b)
        return scalar(H, r)

    def ml_scopes(n, mm):
        H = Heap(KIB)
        k = 0
        for _ in range(3):
            a = Var(alloc(H, n, n, 1))
            k = m.add(64, k, len(a.b.data))
            end(H, a)
        b = Var(alloc(H, mm, mm, 1))
        r = m.add(64, k, len(b.b.data))
        end(H, b)
        return scalar(H, r)

    def ml_append_grow(n):
        H = Heap(KIB)
        src = Var(alloc(H, n, n, 1))
        b = Var(alloc(H, 4, 0, 1))
        append(H, b, src.b.data)
        append(H, b, src.b.data)
        r = len(b.b.data)
        end(H, src, b)
        return scalar(H, r)

    def ml_resizes(n, mm):
        H = Heap(KIB)
        b = Var(empty(1))
        resize(H, b, n, 7)
        resize(H, b, mm, 9)
        r = m.mul(64, len(b.b.data), 1000)
        last = m.sub(64, len(b.b.data), 1)
        r = m.add(64, r, at(b.b, last))
        end(H, b)
        return scalar(H, r)

    # the arguments sit on both sides of each function's last fitting size
    CASE["mem_limit_small"] = [
        ("zeros", ml_zeros, [[0], [1], [976], [977], [1 << 40], [(1 << 64) - 1]]),
        ("pushes", ml_pushes, [[0], [32], [33], [512], [513]]),
        ("words", ml_words, [[0], [4], [5], [64], [65]]),
        ("shareThenWrite", ml_share_then_write, [[1], [464], [465], [945]]),
        ("movedOnOneBranch", ml_moved_on_one_branch,
         [[True, 700, 976], [True, 700, 977], [False, 700, 224], [False, 700, 225],
          [False, 0, 976]]),
        ("reassign", ml_reassign, [[464, 464], [465, 465], [0, 976], [976, 0]]),
        ("scopes", ml_scopes, [[976, 976], [977, 0], [0, 977]]),
        ("appendGrow", ml_append_grow, [[1], [16], [216], [217]]),
        ("resizes", ml_resizes, [[10, 5], [5, 10], [304, 305], [305, 306], [600, 300],
                                 [0, 0], [976, 976]]),
    ]

    # ------------------------------------------------------------------ heap_iter
    # `for (x in b)`, the `T?` reads and lexicographic comparison (SPEC-v3 §2.1, §2.2)

    def ibuild(n, k):
        return [m.mul(32, i, k) & 0xFF for i in range(n)]

    def sum_in(n):
        t = 0
        for x in ibuild(n, 1):
            t = m.add(64, t, x)
        return t

    def view_in(n):
        t = 0
        for x in ibuild(n, 7):
            t = (m.mul(64, t, 3) + x) % (1 << 64)
        return t

    def pairs(n):
        b = [m.mul(32, i, 7) % 5 for i in range(n)]
        t = 0
        for x in b:
            for y in b:
                if x < y:
                    t = m.add(64, t, 1)
        return t

    def first_over(n, k):
        i = 0
        for x in ibuild(n, 3):
            if x > k:
                break
            i = m.add(64, i, 1)
        return i

    def get_at(n, i):
        b = ibuild(n, 5)
        return b[i] if i < len(b) else 1000

    def pop_all(n):
        b = [(i + 1) & 0xFFFF for i in range(n)]
        t = 0
        while b:
            t = m.add(64, m.mul(64, t, 2), b.pop())
        return m.add(64, m.mul(64, t, 1000), len(b))

    def get_int(x, off, k, be):
        if off <= len(x) and k <= len(x) - off:
            return int.from_bytes(bytes(x[off:off + k]), "big" if be else "little")
        return None

    def getters(x, off):
        t = 0
        for k, be, dflt in ((2, False, 7), (4, True, 11), (8, False, 13), (16, True, 17)):
            v = get_int(x, off, k, be)
            v = dflt if v is None else v
            t = m.add(64, t, v & ((1 << 64) - 1))
        return t

    def lex(a, b):
        return (a > b) - (a < b)   # Python compares lists lexicographically

    def eq_bytes(a, b):
        r = 0
        for flag, w in ((a == b, 1), (a != b, 10), (lex(a, b) < 0, 100), (lex(a, b) <= 0, 1000),
                        (lex(a, b) > 0, 10000), (lex(a, b) >= 0, 100000)):
            if flag:
                r += w
        return r

    def eq_words(n, mm):
        a = [i * 1000000007 for i in range(n)]
        b = [i * 1000000007 for i in range(mm)]
        r = 0
        if a == b:
            r += 1
        if lex(a, b) < 0:
            r += 10
        return r + (lex(a, b) + 5) * 100

    B = [1, 2]
    CASE["heap_iter"] = [
        ("sumIn", sum_in, [[300], [0], [5]]),
        ("viewIn", view_in, [[9], [0], [100]]),
        ("pairs", pairs, [[7], [0], [1], [20]]),
        ("firstOver", first_over, [[50, 100], [50, 255], [0, 0], [3, 0]]),
        ("getAt", get_at, [[10, 3], [10, 9], [10, 10], [0, 0], [10, (1 << 64) - 1]]),
        ("popAll", pop_all, [[5], [0], [1], [40]]),
        ("getters", getters, [[list(range(1, 17)), 0], [list(range(1, 17)), 1],
                              [list(range(1, 17)), 8], [[1, 2, 3, 4], 1], [[1, 2, 3, 4], 0],
                              [[], 0], [list(range(20)), 3], [list(range(20)), 21],
                              [list(range(20)), (1 << 64) - 1]]),
        ("eqBytes", eq_bytes, [[B, B], [B, [1, 2, 3]], [[2], [1, 3]], [[], []], [[], [0]],
                               [[1, 3], [1, 2, 255]], [[255], [0, 0]]]),
        ("cmpBytes", lex, [[[], [0]], [[0], []], [[5, 6], [5, 6]], [[5, 7], [5, 6, 0]]]),
        ("eqLit", lambda a: a == [1, 2], [[[1, 2]], [[1]], [[1, 2, 0]], [[]]]),
        ("eqWords", eq_words, [[5, 5], [5, 6], [3, 2], [0, 0], [0, 1]]),
    ]

    # ------------------------------------------------------------------ heap_string
    # `String` and templates (SPEC-v3 §2.2, §2.7). A `String` argument is written as a JSON
    # string (spaces as  , since call lines split on whitespace); a result renders
    # as a JSON string, like Python's `json.dumps(s, ensure_ascii=False)`.
    import json

    class StrV:
        def __init__(self, b):
            self.b = bytes(b)

        def __str__(self):
            return json.dumps(self.b.decode("utf-8"), ensure_ascii=False)

    def js(text):
        """A `String` argument in `clever run` syntax."""
        return json.dumps(text).replace(" ", "\\u0020")

    def u(a):
        """The UTF-8 bytes of a `String` argument."""
        return json.loads(a).encode("utf-8")

    def is_utf8(b):
        # RFC 3629: Python's strict decoder rejects overlong forms, surrogates, > U+10FFFF
        try:
            bytes(b).decode("utf-8", "strict")
            return True
        except UnicodeDecodeError:
            return False

    def dec(n):
        return str(n).encode()

    def hx(b):
        return bytes(b).hex().encode()

    def cmp3(a, b):
        return (a > b) - (a < b)

    def order(a, b):
        a, b = u(a), u(b)
        r = 0
        for flag, w in ((a == b, 1), (a != b, 10), (a < b, 100), (a >= b, 1000), (a == b"key", 10000)):
            if flag:
                r += w
        return r

    def bool_(b):
        return b"true" if b else b"false"

    def nested(n):
        inner = b"<" + dec(n) + b">"
        return StrV(inner + inner + b"[x]")

    def build(n):
        s = bytes(97 + (i % 26) for i in range(n))
        return StrV(s + b":" + dec(len(s)))

    def strict(b):
        if not is_utf8(b):
            raise Trap("precondition failed")
        return len(b)

    def codepoints(a):
        h, n = 0, 0
        for c in json.loads(a):
            h = (h * 1000003 + ord(c)) & ((1 << 64) - 1)
            n += 1
        return (h * 1000 + n) & ((1 << 64) - 1)

    LIT = "héllo \"q\"\t$5 \\ ✓"
    BAD_UTF8 = [
        [0x80], [0xbf], [0xc0, 0x80], [0xc1, 0xbf], [0xc2], [0xc2, 0x41], [0xdf, 0xc0],
        [0xe0, 0x80, 0x80], [0xe0, 0x9f, 0xbf], [0xe0, 0xa0], [0xed, 0xa0, 0x80],
        [0xed, 0xbf, 0xbf], [0xef, 0xbf], [0xf0, 0x80, 0x80, 0x80], [0xf0, 0x8f, 0xbf, 0xbf],
        [0xf4, 0x90, 0x80, 0x80], [0xf5, 0x80, 0x80, 0x80], [0xff], [0xfe],
        [0x41, 0xe2, 0x82], [0xf0, 0x9f, 0x98], [0x61, 0x80, 0x62],
    ]
    GOOD_UTF8 = [
        [], [0x00], [0x7f], [0xc2, 0x80], [0xdf, 0xbf], [0xe0, 0xa0, 0x80], [0xed, 0x9f, 0xbf],
        [0xee, 0x80, 0x80], [0xef, 0xbf, 0xbf], [0xf0, 0x90, 0x80, 0x80],
        [0xf4, 0x8f, 0xbf, 0xbf], [0xe2, 0x82, 0xac, 0x41], [0xf0, 0x9f, 0x98, 0x80, 0x0a],
    ]
    CASE["heap_string"] = [
        ("greet", lambda s, n: StrV(b"hello " + u(s) + b", you have " + dec(n) + b" messages"),
         [[js("bob"), 3], [js(""), 0], [js("Zoë ✓"), 4294967295]]),
        ("literal", lambda: StrV(LIT.encode()), [[]]),
        ("empty", lambda: StrV(b""), [[]]),
        ("byteLen", lambda s: len(u(s)), [[js("")], [js("abc")], [js("héllo")], [js("😀✓")]]),
        ("cmp", lambda a, b: cmp3(u(a), u(b)),
         [[js("ab"), js("b")], [js("b"), js("ab")], [js("ab"), js("ab")], [js(""), js("a")],
          [js("é"), js("z")], [js("a"), js("")]]),
        ("order", order, [[js("key"), js("kez")], [js("key"), js("key")], [js("z"), js("key")],
                          [js(""), js("")]]),
        ("ints", lambda a, b, c, d: StrV(b"|".join(dec(x) for x in (a, b, c, d))),
         [[0, 0, 0, 0], [255, 65535, (1 << 64) - 1, (1 << 128) - 1], [9, 10, 99, 100],
          [7, 1000, 10**19, 10**38]]),
        ("signedInts", lambda a, b, c, d: StrV(b"|".join(dec(x) for x in (a, b, c, d))),
         [[0, 0, 0, 0], [-128, -2**31, -2**63, -2**127], [127, 2**31 - 1, 2**63 - 1, 2**127 - 1],
          [-1, -10, -99, -100]]),
        ("mixed", lambda f, z, s: StrV(b"f=" + bool_(f) + b" z=" + hx(z) + b" s=" + u(s) +
                                       b" u=() n=" + dec(len(u(s)))),
         [[False, [0, 255], js("ü")], [True, [], js("")], [True, list(range(20)), js("a b")]]),
        ("nested", nested, [[42], [0]]),
        ("build", build, [[30], [0], [1]]),
        ("valid", is_utf8, [[b] for b in BAD_UTF8 + GOOD_UTF8]),
        ("decode", lambda b: StrV(bytes(b)) if is_utf8(b) else StrV(b"invalid"),
         [[b] for b in BAD_UTF8[:6] + GOOD_UTF8]),
        ("strict", strict, [[[0xff]], [[0x41]], [[0xed, 0xa0, 0x80]], [[0xe2, 0x82, 0xac]]]),
        ("roundTrip", lambda s: BytesV(list(u(s))), [[js("héllo")], [js("")]]),
        ("shared", lambda s: StrV(u(s) + b"/" + u(s)), [[js("a")], [js("")]]),
        ("codepoints", codepoints, [[js("")], [js("abc")], [js("héllo")], [js("€✓")],
                                    [js("😀a\U0010ffff")], [js("\u0080\u07ff\u0800\uffff")]]),
        ("firstWide", lambda s: next((ord(c) for c in json.loads(s) if ord(c) >= 0x80), 0),
         [[js("abc")], [js("abé€")], [js("😀")], [js("")]]),
    ]

    # ------------------------------------------------------------------ heap_map
    # `Map` and `Set` (SPEC-v3 §2.2): a Python dict iterated in sorted key order

    M64 = (1 << 64) - 1

    def next_key(x):
        return ((x * 6364136223846793005 + 1442695040888963407) & M64) >> 40

    def fill(n, seed):
        mp, x = {}, seed
        for i in range(n):
            x = next_key(x)
            mp[x % 1000] = i
        h = 0
        for k in sorted(mp):
            h = (h * 31 + k * 7 + mp[k]) & M64
        return (h * 1000003 + len(mp)) & M64

    def sorted_(n):
        return 1000000 + n

    def lookups(n, q):
        mp = {i * 3: i + 100 for i in range(n)}
        r = mp.get(q, 0)
        return r + 1000 if q in mp else r

    def removes(n, k):
        mp = {}
        for i in range(n):
            mp[i & 0xFF] = (i * 3) & 0xFFFF
        old = mp.pop(k, None)
        again = mp.pop(k, None)
        t = sum(key * v for key, v in mp.items())
        return m.add(64, m.mul(64, t, 10), (0 if old is None else 1) + (0 if again is None else 5))

    def replace(k):
        mp = {k: True, (k + 1) & 0xFFFF: False}
        return (1 if mp[k] else 0) * 10 + len(mp)

    def ends(n):
        ks = {(i * 7) % 101 for i in range(n)}
        lo = min(ks) if ks else 999
        hi = max(ks) if ks else 999
        return lo * 1000 + hi

    def window(n, lo, hi):
        mp = {i * 2: i for i in range(n)}
        sel = [k for k in sorted(mp) if lo <= k < hi]
        return len(sel) * 1000000 + sum(k + mp[k] for k in sel)

    def cow(n):
        b = {i: i for i in range(n)}
        a = dict(b)
        a[0] = 77
        a[n] = 5
        return b.get(0, 9) * 1000 + len(b) * 10 + len(a)

    def set_ops(n):
        s, added = set(), 0
        for i in range(n):
            k = (i * i % 37) & 0xFFFF
            if k not in s:
                added += 1
                s.add(k)
        gone = 0 in s
        s.discard(0)
        h = 0
        for k in sorted(s):
            h = (h * 37 + k) & M64
        return (h % 1000000007) * 1000 + added * 10 + (1 if gone else 0)

    def cleared(n):
        return 100 + 2

    CASE["heap_map"] = [
        ("fill", fill, [[0, 1], [1, 1], [10, 7], [1000, 3], [3000, 12345]]),
        ("sorted", sorted_, [[0], [1], [257]]),
        ("lookups", lookups, [[10, 9], [10, 10], [10, 27], [10, 30], [0, 0], [1000, 2997]]),
        ("removes", removes, [[10, 3], [10, 10], [300, 255], [0, 0], [256, 0]]),
        ("replace", replace, [[0], [65535], [7]]),
        ("ends", ends, [[0], [1], [30], [200]]),
        ("window", window, [[10, 3, 9], [10, 0, 100], [10, 20, 30], [10, 9, 3], [0, 0, 5],
                            [100, 50, 51]]),
        ("cow", cow, [[3], [1], [100]]),
        ("setOps", set_ops, [[0], [1], [10], [100]]),
        ("cleared", cleared, [[0], [10]]),
    ]

    # ------------------------------------------------------------------ heap_records
    # Records holding heap values (SPEC-v3 §2.3). Lengths and sums only; the drops are
    # checked by the interpreter on every call (a leak or a double free is an error).
    M64 = (1 << 64) - 1
    add, mul = m.add, m.mul

    def hr_mk(n):
        return ([n & 255, 7], n)

    def hr_total(a):
        return add(64, len(a[0]), a[1])

    def hr_consume(a):
        return add(64, mul(64, len(a[0]), 100), a[1])

    def hr_basic(n):
        a = hr_mk(n)
        t1 = hr_total(a)
        a = (a[0] + [1], a[1])
        t2 = hr_total(a)
        c = len(a[0])
        tag = b"x" + dec(n)
        t3 = len(a[0]) + len(tag)
        t4 = hr_consume(hr_mk(add(64, n, 1)))
        z = hr_mk(2)
        t5 = 9
        r = add(64, mul(64, t1, 1000000), mul(64, t2, 10000))
        r = add(64, r, mul(64, t3, 100))
        for x in (c, t4, z[1], t5):
            r = add(64, r, x)
        return r

    def hr_reads(n):
        s = sum(b"hey")
        r = add(64, s, n)
        return add(64, add(64, r, 1), int.from_bytes(b"he", "little"))

    def hr_strings(n):
        name = b"ann" + dec(n)
        g = b"hi " + name + b" #" + dec(n)
        return StrV(g + b" 1 " + dec(len(name)) + b" " + dec(len(name)))

    def hr_pick(c, n):
        return hr_mk(n) if c else ([0] * n, 0)

    def hr_loops(n):
        s = 0
        for i in range(n):
            a = hr_pick(i % 2 == 0, i)
            if i == 7:
                break
            s = add(64, s, add(64, hr_total(a), 1))
            if i == 5:
                s = add(64, s, hr_consume(hr_mk(i)))
        return s

    def hr_early(n):
        if n > 3:
            return hr_total(hr_mk(add(64, n, 1)))
        return hr_consume(hr_mk(n))

    CASE["heap_records"] = [
        ("basic", hr_basic, [[0], [5], [255], [M64 // 1000000 - 10]]),
        ("reads", hr_reads, [[0], [1], [M64 - 26000], [M64]]),
        ("strings", hr_strings, [[0], [7], [4294967295]]),
        ("swapped", lambda n: add(64, 2 * 1000, n + 1), [[0], [3], [1000]]),
        ("loops", hr_loops, [[0], [4], [6], [10], [100]]),
        ("returns", lambda n: add(64, mul(64, hr_early(n), 1000), hr_early(add(64, n, 5))),
         [[0], [1], [3], [4], [100]]),
        ("generic", lambda n: n + 2 * 100 + n * 10000, [[0], [3], [1000]]),
        ("copies", lambda n: StrV(b"acc%d %d acc%d %d 1 renamed 2 acc2 9 6 renamed" % (n, n, n, n)),
         [[0], [3], [100]]),
        ("destructure", lambda n: StrV(b"acc%d %d %d 2 3 4 3 7" % (n, n, n)), [[0], [5], [64]]),
    ]

    # ------------------------------------------------------------------ heap_map_update
    # `m.update(k) { .. }` (SPEC-v3 §2.8): the lambda changes the value at `k` in place.

    def mu_bump(n, k):
        m = {i * 3: i for i in range(10)}
        hits = 0
        found = k in m
        if found:
            m[k] = add(64, m[k], n)
            hits += 1
        s = 0
        for key in sorted(m):
            s = add(64, s, mul(64, m[key], key + 1))
        return add(64, add(64, mul(64, s, 10), hits), 1000000 if found else 0)

    def mu_twice(k):
        m = {1: 5, 200: 7}
        if k in m:
            m[k] = m[k] * 4
        return m[1] * 100 + m[200]

    def mu_flags(k):
        m = {4: False, 9: True}
        r = k in m
        if r:
            m[k] = not m[k]
        return (10 if m[4] else 0) + (1 if m[9] else 0) + (100 if r else 0) + len(m)

    CASE["heap_map_update"] = [
        ("bump", mu_bump, [[5, 0], [5, 3], [5, 4], [1, 27], [0, 30], [M64 // 50, 27], [M64, 3]]),
        ("twice", mu_twice, [[1], [200], [3]]),
        ("flags", mu_flags, [[4], [9], [5]]),
    ]

    # ------------------------------------------------------------------ heap_map_bytes
    # Maps and sets with byte-string keys (SPEC-v3 §2.2): bytewise key order (Python's
    # `bytes` order is exactly that), keys formatted in templates as hex (`Bytes`) or as text.

    def mb_basics(n):
        m = {b"banana": 1, b"apple": 2, b"cherry": 3, b"app": 4, b"": 5}
        m[b"banana"] = add(64, 10, n)
        g = m[b"banana"]
        r = m.pop(b"apple")
        r2 = 99
        u = b"cherry" in m
        m[b"cherry"] = mul(64, m[b"cherry"], 100)
        out = "".join(f" [{k.hex()}={m[k]}]" for k in sorted(m))
        return StrV(f"{g} {r} {r2} true false true {len(m)}{out}".encode())

    def mb_strings(k):
        s = {b"zeta", b"alpha", "é".encode(), b"%d" % k}
        s.discard(b"alpha")
        names = "".join("," + x.decode() for x in sorted(s))
        return StrV(f"false true {len(s)}{names} 2 false".encode())

    def mb_scrambled(n, step):
        m = {}
        for i in range(n):
            m[b"%d" % (i * step % n)] = i
        for i in range(n):
            if i % 3 == 0:
                m.pop(b"%d" % i, None)
        h = 0
        for key in sorted(m):
            for c in key:
                h = (h * 31 + c) & M32
            h = (h * 7 + m[key]) & M32
        rng = sum(1 for key in m if b"1" <= key < b"2")
        return StrV(f"{len(m)} {h} {len(m)} {rng}".encode())

    M32 = (1 << 32) - 1
    CASE["heap_map_bytes"] = [
        ("basics", mb_basics, [[0], [5], [M64 - 10]]),
        ("strings", mb_strings, [[7], [0], [4294967295]]),
        ("scrambled", mb_scrambled, [[0, 1], [1, 1], [100, 37], [300, 7], [257, 256]]),
    ]

    # ------------------------------------------------------------- heap_map_tree
    # The B+tree of SPEC-v3 §17.1 against a dict: deep trees, removals, byte-string keys.

    def mt_next(x):
        return ((x * 6364136223846793005 + 1442695040888963407) & M64) >> 21

    def mt_digest(d):
        h = len(d)
        for k in sorted(d):
            h = (h * 1000003 + k * 65537 + d[k]) & M64
        return h

    def mt_churn(n, rng, seed, keep):
        d, x = {}, seed
        for i in range(n):
            x = mt_next(x)
            d[x % rng] = i
        x = (seed + 1) & M64
        for i in range(n):
            x = mt_next(x)
            k = x % rng
            if k % keep != 0:
                d.pop(k, None)
        for k in range(rng):
            if k % keep != 0:
                d.pop(k, None)
        return mt_digest(d)

    def mt_drain(n, left, up):
        d = {i * 3: i for i in range(n)}
        d1 = mt_digest(d)
        for j in range(n - left):
            k = j * 3 if up else (n - 1 - j) * 3
            del d[k]
        d2 = mt_digest(d)
        f = min(d) if d else 999999999
        l = max(d) if d else 999999999
        for i in range(n):
            d[i * 3] = i + 1
        return (d1 * 31 + d2 * 17 + mt_digest(d) + f * 7 + l) & M64

    def mt_span(n, lo, hi):
        c, s = 0, 0
        for k in range(0, 2 * n, 2):
            if lo <= k < hi:
                c += 1
                s = (s * 31 + k + k // 2) & M64
        return (c * 1000000007 + s) & M64

    def mt_widths(n):
        a, b, c, d = {}, set(), {}, {}
        for i in range(n):
            a[(i * 167) & 0xFF] = i
            b.add((i * 40503) & 0xFFFF)
            c[(i * 2654435761) & M32] = i % 2 == 0
            d[i % 3 == 0] = i & 0xFF
        for i in range(n // 2):
            a.pop((i * 89) & 0xFF, None)
            b.discard((i * 40503) & 0xFFFF)
            c.pop((i * 2654435761) & M32, None)
        h = (len(a) * 7 + len(b) * 11 + len(c) * 13 + len(d)) & M64
        for k in sorted(a):
            h = (h * 31 + k * 3 + a[k]) & M64
        for k in sorted(b):
            h = (h * 31 + k) & M64
        for k in sorted(c):
            h = (h * 31 + k + (1 if c[k] else 0)) & M64
        for k in sorted(d):
            h = (h * 31 + (2 if k else 1) + d[k]) & M64
        return h

    def mt_words(n, step):
        d = {}
        for i in range(n):
            d[b"w%d" % (i * step % n)] = i
        for i in range(n):
            if i % 3 != 1:
                d.pop(b"w%d" % i, None)
        for i in range(n // 2):
            d[b"w%d" % (i * 2)] = (i + 7) & M32
        h = len(d)
        for k in sorted(d):
            for ch in k:
                h = (h * 31 + ch) & M64
            h = (h * 7 + d[k]) & M64
        r = sum(1 for k in d if b"w2" <= k < b"w3")
        return (h * 1000 + r) & M64

    def mt_names(n):
        s = {b"name-%d" % (((i * 7919) & M32) % 100000) for i in range(n)}
        return len(s) * 1000 + ord("a") * 31 + ord("z")

    def mt_shared(n):
        b = {i: i for i in range(n)}
        a = {i: i for i in range(n) if i % 2 == 1}
        a[n] = 1
        return (mt_digest(b) * 3 + mt_digest(a)) & M64

    CASE["heap_map_tree"] = [
        ("churn", mt_churn, [[0, 10, 1, 1], [1, 10, 1, 2], [600, 1000, 3, 2], [6000, 100000, 5, 3],
                             [3000, 4000, 9, 1], [3000, 100000, 11, 50]]),
        ("drain", mt_drain, [[1, 0, True], [40, 0, False], [600, 100, True], [5000, 0, True],
                             [5000, 3, False], [2000, 1000, False]]),
        ("span", mt_span, [[2000, 101, 3001], [2000, 0, 4000], [2000, 3001, 101], [2000, 3999, 5000],
                           [0, 0, 10], [40, 40, 41]]),
        ("widths", mt_widths, [[0], [1], [100], [2000]]),
        ("words", mt_words, [[0, 1], [10, 3], [1500, 37], [700, 1]]),
        ("names", mt_names, [[0], [1], [2000]]),
        ("shared", mt_shared, [[0], [1], [1000]]),
    ]

    # ------------------------------------------------------------- heap_map_edges
    # The B+tree at its edges (SPEC-v3 §17.1): the greatest key of each key type (equal to the
    # pad of the unused key slots) in deep trees, and the rebuild followed by more work.

    TOP = M64
    M8, M16 = 0xFF, 0xFFFF

    def me_digest(d):
        h = len(d)
        for k in sorted(d):
            h = (h * 1000003 + k * 65537 + d[k]) & M64
        return h

    def me_top64(n, step):
        d = {}
        for i in range(n):
            d[(TOP - i * step) & M64] = i
            d[(i * step) & M64] = (i + 1) & M64
        h = me_digest(d)
        h = (h * 31 + (1 if TOP in d else 0)) & M64
        h = (h * 31 + d.get(TOP, 777)) & M64
        h = (h * 31 + d.get(TOP - 1, 777)) & M64
        h = (h * 31 + (max(d) if d else 5) + (min(d) if d else 5)) & M64
        lo = (TOP - 10 * step) & M64
        c = 0
        for k in sorted(d):
            if lo <= k < TOP:
                c = (c * 7 + k + d[k]) & M64
        h = (h * 31 + c) & M64
        i = 0
        while i < n:
            h = (h * 31 + d.pop((TOP - i * step) & M64, 3)) & M64
            i += 2
        h = (h * 31 + (1 if TOP in d else 0) + (max(d) if d else 5)) & M64
        h = (h * 31 + me_digest(d)) & M64
        for j in range(n):
            d.pop((j * step) & M64, None)
        d[TOP] = 99
        return (h * 31 + me_digest(d)) & M64

    def me_tops(n):
        a, b, c, d = {}, set(), {}, set()
        for i in range(n):
            a[(M32 - i * 3) & M32] = i & M16
            b.add((M16 - ((i * 7) & M16)) & M16)
        for i in range(256):
            c[(255 - i) & M8] = i
        d.add(True)
        d.add(False)

        def probes(h):
            h = (h * 31 + a.get(M32, 9) + (2 if M16 in b else 0)) & M64
            h = (h * 31 + c.get(M8, 9) + (4 if True in d else 0)) & M64
            return h

        h = (len(a) * 7 + len(b) * 11 + len(c) * 13 + len(d)) & M64
        h = probes(h)
        h = (h * 31 + (max(a) if a else 1) + (max(c) if c else 1)) & M64
        for k in sorted(a):
            h = (h * 31 + k * 3 + a[k]) & M64
        for k in sorted(b):
            h = (h * 31 + k) & M64
        a.pop(M32, None)
        b.discard(M16)
        c.pop(M8, None)
        d.discard(True)
        h = probes(h)
        h = (h * 31 + (max(a) if a else 1) + (max(c) if c else 1)
             + len(a) + len(b) + len(c) + len(d)) & M64
        for k in sorted(c):
            h = (h * 31 + k + c[k]) & M64
        for k in sorted(d):
            h = (h * 31 + (2 if k else 1)) & M64
        return h

    def me_rebuild(n, left):
        m_, s = {}, set()
        for i in range(n):
            m_[(i * 2654435761) & M32] = i & M8
            s.add((i * 11400714819323198485) & M64)
        for i in range(n - left):
            m_.pop((i * 2654435761) & M32, None)
            s.discard((i * 11400714819323198485) & M64)
        for i in range(n // 2):
            m_[(i * 40503 + 7) & M32] = (i * 3) & M8
            s.add(i * 3)
        for i in range(n // 2):
            if i % 3 == 0:
                m_.pop((i * 40503 + 7) & M32, None)
                s.discard(i * 3)
        h = (len(m_) * 1000003 + len(s)) & M64
        for k in sorted(m_):
            h = (h * 31 + k * 5 + m_[k]) & M64
        for k in sorted(s):
            h = (h * 31 + k) & M64
        for i in range(n):
            if (i * 2654435761) & M32 in m_:
                h = (h * 7 + i) & M64
        return h

    def me_rebuild_bytes(n, left):
        d = {}
        for i in range(n):
            d[b"k%d" % (i * 7919 % n)] = i
        for i in range(n - left):
            d.pop(b"k%d" % i, None)
        for i in range(n // 2):
            d[b"k%d" % (i * 2)] = (i + 100) & M32
        h = len(d)
        for k in sorted(d):
            for ch in k:
                h = (h * 31 + ch) & M64
            h = (h * 7 + d[k]) & M64
        for i in range(n):
            h = (h * 3 + d.get(b"k%d" % i, 5)) & M64
        return h

    def me_odd_key(i):
        alpha = [0, 1, 127, 128, 255]
        x = (i * 2654435761) & M64
        b = bytearray()
        for _ in range(i % 13):
            b.append(alpha[x % 5])
            x //= 5
        return bytes(b)

    def me_odd(n):
        d = {}
        for i in range(n):
            d[me_odd_key(i)] = i
        for i in range(n):
            if i % 3 == 0:
                d.pop(me_odd_key(i), None)
        h = len(d)
        for k in sorted(d):
            h = (h * 131 + len(k)) & M64
            for ch in k:
                h = (h * 31 + ch) & M64
            h = (h * 7 + d[k]) & M64
        for i in range(n):
            h = (h * 3 + d.get(me_odd_key(i), 5)) & M64
        return h

    def me_odd_tail(n):
        d = {}
        h = 0
        for i in range(n):
            d[me_odd_key(i)] = i
            h = (h * 3 + d.get(me_odd_key(i), 5)) & M64
            h = (h * 3 + d.get(me_odd_key(i + 1), 5)) & M64
            h = (h * 3 + (1 if me_odd_key(i // 2) in d else 0)) & M64
        return (h * 131 + len(d)) & M64

    CASE["heap_map_edges"] = [
        ("top64", me_top64, [[0, 1], [1, 1], [40, 5], [3000, 1], [3000, 977]]),
        ("tops", me_tops, [[0], [1], [40], [3000]]),
        ("rebuild", me_rebuild, [[0, 0], [100, 5], [6000, 20], [6000, 3000], [2000, 0]]),
        ("rebuildBytes", me_rebuild_bytes, [[0, 0], [50, 3], [3000, 10], [3000, 1500]]),
        ("odd", me_odd, [[0], [13], [200], [3000]]),
        ("oddTail", me_odd_tail, [[0], [1], [13], [300], [3000]]),
    ]

    # ------------------------------------------------------------- heap_map_laws
    # A map is a Python dict; iteration is in sorted key order (SPEC-v3 §2.2). The four
    # laws are evaluated on the dict directly, so they hold exactly when the statements of
    # §2.10 are true of this model (they always are: `laws` is 15 on every input).

    M64x = 2**64 - 1

    def mbuild(ks, w):
        d = {}
        for i, k in enumerate(ks):
            d[k] = (w + i) % 2**64
        return d

    def map_laws(ks, w, k, v, o):
        r = 0
        d = mbuild(ks, w)
        before, had, n = d.get(o, M64x), k in d, len(d)
        d[k] = v
        if d.get(k) == v and (o == k or d.get(o, M64x) == before) and len(d) == n + (0 if had else 1):
            r |= 1
        d = mbuild(ks, w)
        before, old, had, n = d.get(o, M64x), d.get(k, M64x), k in d, len(d)
        rem = d.pop(k, M64x)
        if rem == old and k not in d and (o == k or d.get(o, M64x) == before) and len(d) == n - (1 if had else 0):
            r |= 2
        d = mbuild(ks, w)
        before, old, n = d.get(o, M64x), d.get(k), len(d)
        if k in d:
            d[k] = (d[k] + v) % 2**64
        self_ok = (k not in d) if old is None else d[k] == (old + v) % 2**64
        if self_ok and (o == k or d.get(o, M64x) == before) and len(d) == n:
            r |= 4
        r |= 8  # sorted(dict) is strictly increasing by construction
        return r

    def map_trace(ks, w, k, v, o):
        d = mbuild(ks, w)
        d[k] = v
        d.pop(o, None)
        h = len(d)
        for key in sorted(d):
            h = (h * 1000003 + key * 65537 + d[key]) % 2**64
        return h

    ml_inputs = [
        [[5, 3, 5, 9, 0, 65535], 7, 3, 100, 9],
        [[5, 3, 5, 9, 0, 65535], 7, 4, 100, 4],
        [[1, 1, 1, 1, 1, 1], 0, 1, M64x, 2],
        [[0, 1, 2, 3, 4, 5], M64x, 6, 1, 0],
        [[65535, 1000, 7, 7, 1000, 2], 2**63, 7, 2**63, 1000],
        [[9, 8, 7, 6, 5, 4], 1, 3, 0, 3],
        [[300, 200, 100, 0, 65534, 65535], 12345, 65535, 9, 300],
    ]
    CASE["heap_map_laws"] = [
        ("laws", map_laws, ml_inputs),
        ("trace", map_trace, ml_inputs),
        # the laws hold on the model, so every input gives 15
        ("bigLaws", lambda seed, n, k, v, o: 15,
         [[1, 1499, 77, 5, 78], [2, 1000, 4095, 0, 4095], [3, 600, 0, M64x, 1], [4, 33, 1, 1, 1],
          [5, 0, 0, 0, 0], [6, 1400, 2000, 9, 2001]]),
    ]

    # ------------------------------------------------------------------ heap_cow_facts
    # value semantics: a second reference keeps the value it had when taken, whatever the
    # writes after it (the copy-on-write checks the compiled code skips change nothing)

    W64 = 2**64

    def cf_build(n):
        return [i + 1 for i in range(n)]

    def cf_set(b, i, v):
        if i >= len(b):
            raise Trap(m.OOB)
        b[i] = v

    def cf_both(c, b):
        return (sum(c) % W64 * 1000000 + sum(b)) % W64

    def cf_between(n):
        b = cf_build(n)
        cf_set(b, 0, 100)
        c = list(b)
        cf_set(b, 1, 200)
        return cf_both(c, b)

    def cf_in_callee(n):
        b = cf_build(n)
        cf_set(b, 1, 9)
        cf_set(b, 0, 5)
        o = list(b)
        cf_set(b, 1, 7)
        return cf_both(o, b)

    def cf_callee_writes(n):
        b = cf_build(n)
        c = list(b)
        cf_set(b, 0, 50)
        cf_set(b, 1, 60)
        b[0], b[1] = b[1], b[0]
        return cf_both(c, b)

    def cf_record(n):
        b = cf_build(n)
        cf_set(b, 0, 11)
        keep = list(b)
        cf_set(b, 1, 22)
        cf_set(b, 0, 33)
        return cf_both(keep, b)

    def cf_loop(n, k):
        b = cf_build(n)
        keep = []
        cf_set(b, 0, 1)
        for i in range(len(b)):
            b[i] = b[i] * 3 % W64
            if i == k:
                keep = list(b)
        return cf_both(keep, b)

    def cf_branch(n, flag):
        b = cf_build(n)
        keep = []
        cf_set(b, 0, 4)
        if flag:
            keep = list(b)
        else:
            cf_set(b, 1, 8)
        cf_set(b, 2, 16)
        return cf_both(keep, b)

    def cf_shadowed(n):
        b = cf_build(n)
        c = list(b)
        cf_set(b, 0, 3)
        return cf_both(c, b)

    def cf_lambda(n, k):
        b = cf_build(n)
        keep = []
        cf_set(b, 0, 9)
        for _ in range(k):
            keep = list(b)
        cf_set(b, 1, 10)
        return cf_both(keep, b)

    def cf_nested(n):
        bb = [cf_build(n), cf_build(n)]
        cf_set(bb[0], 0, 70)
        c = list(bb[0])
        cf_set(bb[0], 1, 80)
        cf_set(bb[1], 0, 90)
        return (cf_both(c, bb[0]) * 7 + sum(bb[1])) % W64

    def cf_empty(n):
        b = [i + 2 for i in range(n)]
        cf_set(b, 0, 5)
        return sum(b)

    def cf_swap(n):
        b = cf_build(n)
        if 0 >= len(b) or 1 >= len(b):
            raise Trap(m.OOB)
        b[0], b[1] = b[1], b[0]
        c = list(b)
        if 1 >= len(b) or 2 >= len(b):
            raise Trap(m.OOB)
        b[1], b[2] = b[2], b[1]
        cf_set(b, 0, 1000)
        return cf_both(c, b)

    CASE["heap_cow_facts"] = [
        ("shareBetween", cf_between, [[5], [2], [1]]),
        ("shareByCall", cf_between, [[5], [3]]),
        ("shareInCallee", cf_in_callee, [[5], [2], [1]]),
        ("calleeWrites", cf_callee_writes, [[5], [2], [1]]),
        ("recordCopy", cf_record, [[5], [2], [1]]),
        ("shareInLoop", cf_loop, [[6, 2], [6, 0], [6, 5], [6, 9], [1, 0]]),
        ("shareOnBranch", cf_branch, [[4, True], [4, False], [3, True], [2, False]]),
        ("shadowed", cf_shadowed, [[3], [1], [0]]),
        ("shareInLambda", cf_lambda, [[4, 1], [4, 0], [4, 3], [1, 2]]),
        ("nested", cf_nested, [[3], [2], [1]]),
        ("emptyShared", cf_empty, [[3], [1], [0]]),
        ("swapAfterShare", cf_swap, [[4], [3], [2]]),
    ]

    # ------------------------------------------------------------------ unsafe_resize_uninit
    # `resizeUninit` is `resize` in the reference semantics; every slot is written before
    # it is read, so the fill value never shows (except for heap elements, always filled)

    def ru_resize(b, n, f):
        return b[:n] if n <= len(b) else b + [f] * (n - len(b))

    def ru_plain(n):
        b = ru_resize([7], n + 1, 0)
        for i in range(n, 0, -1):
            b[i] = i * 3 % W64
        t = 0
        for x in b:
            t = (t * 31 + x) % W64
        return (t * 1000 + len(b)) % W64

    def ru_records(n):
        b = ru_resize([], n, (0, 0))
        for k in range(len(b)):
            b[k] = (k, k * k % W64)
        keep = list(b)
        b = ru_resize(b, 2 * n, (1, 1))
        for k in range(n, len(b)):
            b[k] = (k + 1, 2)
        t = 0
        for (a, c) in b:
            t = (t * 7 + a + c) % W64
        return (t * 1000 + len(keep)) % W64

    def ru_shrink(n, mm):
        b = ru_resize([k + 1 for k in range(n)], mm, 0)
        t = 0
        for k in range(len(b)):
            if k >= n:
                b[k] = 100
            t = (t + b[k]) % W64
        return (t * 1000 + len(b)) % W64

    def ru_heap(n):
        b = ru_resize([b"x"], n, b"abc")
        t = sum(len(x) for x in b)
        if len(b) == 0:
            raise Trap(m.OOB)
        b[0] = b"zz"
        return (t * 1000 + len(b[0])) % W64

    CASE["unsafe_resize_uninit"] = [
        ("plain", ru_plain, [[5], [0], [100]]),
        ("records", ru_records, [[4], [0], [33]]),
        ("shrink", ru_shrink, [[5, 2], [5, 5], [2, 6], [0, 3]]),
        ("heap", ru_heap, [[4], [0], [1], [40]]),
    ]
