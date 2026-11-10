"""The `v2` profile: programs for the SPEC-v2 checks and the linear fact engine.

    python3 tools/fuzz/gen.py SEED v2                 # print one program
    python3 tools/fuzz/fuzz.py --profile v2 --targets v2 --count 300

`gen.py`'s generator and `clvast.Model` cover v0. This profile instead draws each entry point
from a family of shapes aimed at what the v2 engine reasons about, and computes every
expected outcome with a small Python model of that shape written from SPEC-v2 (it shares no
code with the compiler):

* `derived`: a term computed on some paths only, from a form that is exact there only
  (`if (p <= K) { t = (K - p) % C }`), for every op with definition axioms (`%`, `/`, `>>`,
  `&`, `|`, `mulHi`, `addCarry`, `subBorrow`), then a check after the merge that must not
  use them: an index, a store, an overflow, a `sub` view or a loop measure (the class of
  748e518);
* `contract`: a helper with `requires` (unsigned or signed) whose facts remove checks in its
  body, called with arguments that break each clause;
* `loop`: `while (c) decreases (m)` with `break`, a step that may be zero (measure trap),
  indices that may leave the array;
* `signed`: checked and wrapping I8..I128 arithmetic, `/ %` (zero, MIN / -1), `>>`,
  `uabs`, `checkedT` conversions, a converted index;
* `views`: two `sub` views of one buffer passed to one call (bounds, overlap) and a
  `records<R>` view, with guarded and unguarded accesses through `.len`;
* `lanes`: a `lanes for` reading at an offset;
* `parfor`: a `par for` over `chunksExact` reading at a chunk offset.

Expected text is `clever run`'s: a value (signed types print signed, Bool `true`/`false`)
or `trap: <reason>`.
"""
import random

M64 = (1 << 64) - 1


class Trap(Exception):
    def __init__(self, reason):
        super().__init__(reason)
        self.reason = reason


OVF, OOB, DZ, SHIFT = "overflow", "index out of bounds", "division by zero", \
    "shift amount out of range"
PRE, OVL, MEAS = "precondition failed", "overlapping borrows", "loop measure did not decrease"


# ---- semantics (SPEC-v1 §5, SPEC-v2 §2) ----

def rng(ty):
    s, w = ty[0] == "I", int(ty[1:])
    return (-(1 << (w - 1)), (1 << (w - 1)) - 1) if s else (0, (1 << w) - 1)


def chk(ty, v):
    lo, hi = rng(ty)
    if v < lo or v > hi:
        raise Trap(OVF)
    return v


def wrap(ty, v):
    w = int(ty[1:])
    v &= (1 << w) - 1
    if ty[0] == "I" and v >= 1 << (w - 1):
        v -= 1 << w
    return v


def tdiv(a, b):
    q = abs(a) // abs(b)
    return q if (a < 0) == (b < 0) else -q


def tmod(a, b):
    return a - b * tdiv(a, b)


def sdiv(ty, a, b, rem):
    if b == 0:
        raise Trap(DZ)
    if ty[0] == "I" and a == rng(ty)[0] and b == -1:
        raise Trap(OVF)
    return tmod(a, b) if rem else tdiv(a, b)


def lit(ty, v):
    return f"{v}{ty.lower()}"


def idx(n, i):
    if i < 0 or i >= n:
        raise Trap(OOB)
    return i


def show(ty, v):
    if ty == "Bool":
        return "true" if v else "false"
    return str(v)


def run_model(f, args):
    try:
        return f(*args)
    except Trap as t:
        return "trap: " + t.reason


# ---- the generator ----

class V2:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.funcs = []     # source text
        self.exports = []   # (name, [param types], result type, model, [arg tuples])
        self.records = set()
        self.n = 0

    def name(self, p):
        self.n += 1
        return f"{p}{self.n}"

    def ch(self, xs):
        return self.r.choice(xs)

    def edge(self, ty, extra=()):
        lo, hi = rng(ty)
        c = {lo, hi, 0, 1, lo + 1, hi - 1, (hi + 1) // 2, *extra}
        if ty[0] == "I":
            c |= {-1, -2}
        return [v for v in c if lo <= v <= hi]

    def args(self, cols):
        """6 argument tuples, each column drawn from its candidate list."""
        return [tuple(self.ch(c) for c in cols) for _ in range(6)]

    # -- derived terms on path-exact forms (748e518) --
    def derived(self):
        r = self.r
        nm = self.name("der")
        n = self.ch([4, 8, 16, 16])
        # K < n: a fact leaked from the arm (p <= K) would remove `a[p]` on the other path
        k = self.ch([3, 5, 7, 12, 15, 20] + [x for x in (3, 5, 7, 12) if x < n] * 2)
        arr = [r.randrange(100) for _ in range(n)]
        cmp_ = self.ch(["<=", "<", ">=", ">"])
        # the form is exact in the arm only: K - p under p <= K, p - K under p >= K
        form = (f"({k}u64 - p)", lambda p: k - p) if cmp_ in ("<=", "<") else \
            (f"(p - {k}u64)", lambda p: p - k)
        test = {"<=": lambda p: p <= k, "<": lambda p: p < k,
                ">=": lambda p: p >= k, ">": lambda p: p > k}[cmp_]
        c = self.ch([1, 2, 3, 4, 8])
        op = self.ch(["%", "/", ">>", "&", "|", "mulHi", "addCarry", "subBorrow"])
        e, fe = form
        if op == "%":
            dt, df = f"{e} % {c}u64", lambda x: x % c
        elif op == "/":
            dt, df = f"{e} / {c}u64", lambda x: x // c
        elif op == ">>":
            s = c % 4
            dt, df = f"{e} >> {s}u64", lambda x: x >> s
        elif op == "&":
            dt, df = f"{e} & {c}u64", lambda x: x & c
        elif op == "|":
            dt, df = f"{e} | {c}u64", lambda x: x | c
        elif op == "mulHi":
            m = self.ch([3, 1 << 62, M64])
            dt, df = f"mulHi({e}, {m}u64)", lambda x: (x * m) >> 64
        elif op == "addCarry":
            dt, df = None, lambda x: (x + c) & M64
        else:
            dt, df = None, lambda x: (x - c) & M64
        if dt is None:
            fn = "addCarry" if op == "addCarry" else "subBorrow"
            arm = f"    val (s, _) = {fn}({e}, {c}u64, false)\n    t = s\n"
        else:
            arm = f"    t = {dt}\n"
        els = self.ch([None, None, "q"])
        use = self.ch(["idx_p", "idx_q", "idx_t", "store", "ovf", "sub", "measure", "idx_tq",
                       "guard2", "guard2"])
        # guard2: the same test again after the merge (the arm ran: t is the derived term),
        # or one off by one (p in the second arm may have skipped the first)
        k2 = k + self.ch([0, 0, -1, 1])
        test2 = {"<=": lambda p: p <= k2, "<": lambda p: p < k2,
                 ">=": lambda p: p >= k2, ">": lambda p: p > k2}[cmp_]
        mut = use == "store"
        src = [f"export fun {nm}(p: U64, q: U64): U64 {{",
               f"  {'var' if mut else 'val'} a: Array<U64, {n}> = [{', '.join(f'{v}u64' for v in arr)}]",
               "  var t = 0u64",
               f"  if (p {cmp_} {k}u64) {{\n{arm}  }}" + (" else { t = q }" if els else "")]
        tail = {"idx_p": "  t +% a[p]", "idx_q": "  t +% a[q]", "idx_t": "  a[t] +% p",
                "idx_tq": "  a[t +% q]",
                "store": "  a[p] = 99u64\n  t +% a[0]", "ovf": "  t +% (p + 1u64)",
                "sub": f"  t +% {self.slice_sum()}(a.sub(t, q))",
                "guard2": f"  if (p {cmp_} {k2}u64) {{ a[t] +% a[p] }} else {{ t }}",
                "measure": "  if (p > 7u64) {\n    while (t < 10u64) decreases (p) { t = t +% 1u64 }\n  }\n  t"}[use]
        src.append(tail)
        src.append("}")
        self.funcs.append("\n".join(src))

        def model(p, q):
            t = 0
            if test(p):
                t = df(fe(p))
            elif els:
                t = q
            if use == "idx_p":
                return show("U64", (t + arr[idx(n, p)]) & M64)
            if use == "idx_q":
                return show("U64", (t + arr[idx(n, q)]) & M64)
            if use == "idx_t":
                return show("U64", (arr[idx(n, t)] + p) & M64)
            if use == "guard2":
                if test2(p):
                    return show("U64", (arr[idx(n, t)] + arr[idx(n, p)]) & M64)
                return show("U64", t)
            if use == "idx_tq":
                return show("U64", arr[idx(n, (t + q) & M64)])
            if use == "store":
                idx(n, p)
                return show("U64", (t + (99 if p == 0 else arr[0])) & M64)
            if use == "ovf":
                return show("U64", (t + chk("U64", p + 1)) & M64)
            if use == "sub":
                if t > n or q > n - t:
                    raise Trap(OOB)
                return show("U64", (t + sum(arr[t:t + q])) & M64)
            # measure: the measure p never decreases, so a second iteration traps
            if p > 7 and t < 10:
                if t + 1 < 10:
                    raise Trap(MEAS)
                t += 1
            return show("U64", t)
        cand = sorted({0, 1, k - 1, k, k + 1, n - 1, n, n + k, M64, M64 - k})
        self.exports.append((nm, ["U64", "U64"], "U64", model,
                             self.args([cand, [0, 1, 2, n - 1, n, M64]])))

    def slice_sum(self):
        """`sumSub(s: &Slice<U64>)`: the sum of a view (one helper per program)."""
        if not getattr(self, "_ss", False):
            self._ss = True
            self.funcs.append(
                "fun sumSub(s: &Slice<U64>): U64 {\n  var t = 0u64\n"
                "  for (i in 0u64 until s.len) { t = t +% s[i] }\n  t\n}")
        return "sumSub"

    # -- contracts --
    def contract(self):
        r = self.r
        nm, h = self.name("con"), self.name("req")
        n = self.ch([4, 8])
        arr = [r.randrange(1000) for _ in range(n)]
        signed = r.random() < 0.5
        if signed:
            ty = self.ch(["I32", "I64", "I16"])
            reqs = [f"i >= 0{ty.lower()}", f"i < {n}{ty.lower()}", f"j >= 0{ty.lower()}",
                    f"j <= i"]
            body = f"a[i.checkedU64()] +% a[(i - j).checkedU64()]"
            ok = [lambda i, j: i >= 0, lambda i, j: i < n, lambda i, j: j >= 0,
                  lambda i, j: j <= i]

            def bm(i, j):
                return (arr[idx(n, i)] + arr[idx(n, chk(ty, i - j))]) & M64
        else:
            ty = "U64"
            weak = r.random() < 0.3
            reqs = [f"i {'<=' if weak else '<'} {n}u64", "j <= i"]
            body = "a[i] +% a[i - j]"
            ok = [lambda i, j: i <= n if weak else i < n, lambda i, j: j <= i]

            def bm(i, j):
                return (arr[idx(n, i)] + arr[idx(n, chk(ty, i - j))]) & M64
        split = r.random() < 0.5
        rq = "\n".join(f"  requires {c}" for c in reqs) if split else \
            "  requires " + " && ".join(reqs)
        self.funcs.append(
            f"fun {h}(a: &Array<U64, {n}>, i: {ty}, j: {ty}): U64\n{rq}\n"
            f"  ensures result >= 0u64\n{{ {body} }}")
        self.funcs.append(
            f"export fun {nm}(i: {ty}, j: {ty}): U64 {{\n"
            f"  val a: Array<U64, {n}> = [{', '.join(f'{v}u64' for v in arr)}]\n"
            f"  {h}(a, i, j)\n}}")

        def model(i, j):
            if not all(c(i, j) for c in ok):
                raise Trap(PRE)
            return show("U64", bm(i, j))
        cand = self.edge(ty, (n - 1, n, 2, 3))
        self.exports.append((nm, [ty, ty], "U64", model, self.args([cand, cand])))

    # -- while / decreases / break --
    def loop(self):
        r = self.r
        nm = self.name("lp")
        n = self.ch([4, 8, 16])
        arr = [r.randrange(50) for _ in range(n)]
        mask = self.ch([7, 15, 31])
        wrap_idx = r.random() < 0.5
        ix = f"a[i % {n}u64]" if wrap_idx else "a[i]"
        self.funcs.append(
            f"export fun {nm}(nn: U64, st: U64, lim: U64): U64 {{\n"
            f"  val a: Array<U64, {n}> = [{', '.join(f'{v}u64' for v in arr)}]\n"
            f"  val m = nn & {mask}u64\n  val step = st & 3u64\n"
            "  var i = 0u64\n  var k = 0u64\n"
            "  while (i < m) decreases (m - i) {\n"
            "    if (k >= lim) { break }\n"
            f"    k = k + {ix}\n"
            "    i = i + step\n  }\n  k +% i\n}")

        def model(nn, st, lim):
            m, step = nn & mask, st & 3
            i = k = 0
            prev = None
            while i < m:
                meas = m - i
                if prev is not None and meas >= prev:
                    raise Trap(MEAS)
                prev = meas
                if k >= lim:
                    break
                k = chk("U64", k + arr[i % n if wrap_idx else idx(n, i)])
                i = chk("U64", i + step)
            return show("U64", (k + i) & M64)
        self.exports.append((nm, ["U64"] * 3, "U64", model,
                             self.args([[0, 1, 3, n - 1, n, n + 1, 31, M64],
                                        [0, 1, 2, 3, 5], [0, 10, 100, M64]])))

    # -- signed arithmetic --
    def signed(self):
        r = self.r
        nm = self.name("sg")
        ty = self.ch(["I8", "I16", "I32", "I64", "I128"])
        lo, hi = rng(ty)
        L = ty.lower()

        def leaf(d):
            if d <= 0 or r.random() < 0.3:
                if r.random() < 0.7:
                    v = self.ch(["a", "b"])
                    return v, (lambda env, v=v: env[v])
                c = r.randrange(1, 100)
                return lit(ty, c), (lambda env, c=c: c)
            return expr(d - 1)

        def expr(d):
            k = self.ch(["+", "-", "*", "/", "%", "+%", "-%", "*%", "neg", "uabs", ">>", "if"])
            x, fx = leaf(d)
            if k == "neg":
                return f"(-{x})", lambda env: chk(ty, -fx(env))
            if k == "uabs":
                # |x| as an unsigned value, back to the signed type checked
                ut = "U" + ty[1:]
                return f"uabs({x}).checked{ty}()", lambda env: chk(ty, abs(fx(env)))
            if k == ">>":
                ut = "U" + ty[1:]
                s = r.randrange(0, int(ty[1:]))
                return f"({x} >> {s}{ut.lower()})", \
                    lambda env: (_ for _ in ()).throw(Trap(SHIFT)) if s >= int(ty[1:]) else fx(env) >> s
            y, fy = leaf(d)
            if k == "if":
                return f"(if ({x} < {y}) {{ {x} }} else {{ {y} }})", \
                    lambda env: min(fx(env), fy(env))
            if k in ("+", "-", "*"):
                op = {"+": lambda u, v: u + v, "-": lambda u, v: u - v, "*": lambda u, v: u * v}[k]
                return f"({x} {k} {y})", lambda env: chk(ty, op(fx(env), fy(env)))
            if k in ("+%", "-%", "*%"):
                op = {"+%": lambda u, v: u + v, "-%": lambda u, v: u - v,
                      "*%": lambda u, v: u * v}[k]
                return f"({x} {k} {y})", lambda env: wrap(ty, op(fx(env), fy(env)))
            rem = k == "%"
            return f"({x} {k} {y})", lambda env: sdiv(ty, fx(env), fy(env), rem)

        body, fb = expr(self.ch([1, 2, 3]))
        tail = self.ch(["plain", "conv", "index"])
        if tail == "plain":
            rt, src, fin = ty, body, lambda v: v
        elif tail == "conv":
            rt = self.ch(["I8", "I16", "I32", "I64", "U8", "U32", "U64"])
            src, fin = f"{body}.checked{rt}()", lambda v: chk(rt, v)
        else:
            n = self.ch([4, 8])
            arr = [r.randrange(100) for _ in range(n)]
            rt = "U64"
            src = (f"{{ val t: Array<U64, {n}> = [{', '.join(f'{v}u64' for v in arr)}]\n"
                   f"  t[{body}.checkedU64()] }}")
            fin = lambda v: arr[idx(n, chk("U64", v))]
        self.funcs.append(f"export fun {nm}(a: {ty}, b: {ty}): {rt} = {src}")

        def model(a, b):
            return show(rt, fin(fb({"a": a, "b": b})))
        cand = self.edge(ty, (2, 3, 7, -7, 100, -100))
        self.exports.append((nm, [ty, ty], rt, model, self.args([cand, cand])))

    # -- views: sub (bounds, overlap), records --
    def views(self):
        r = self.r
        if r.random() < 0.5:
            nm, h = self.name("ov"), self.name("two")
            n = self.ch([8, 12, 16])
            arr = [r.randrange(100) for _ in range(n)]
            guard = r.random() < 0.5
            le = guard and r.random() < 0.3
            cmpv = "<=" if le else "<"
            body = (f"  if (i {cmpv} d.len && i {cmpv} s.len) {{ d[i] = d[i] +% s[i] }}\n" if guard else
                    "  d[i] = d[i] +% s[i]\n")
            self.funcs.append(f"fun {h}(d: &mut Slice<U64>, s: &Slice<U64>, i: U64): U64 {{\n"
                              f"{body}  d.len +% s.len\n}}")
            self.funcs.append(
                f"export fun {nm}(a1: U64, n1: U64, a2: U64, n2: U64, i: U64): U64 {{\n"
                f"  var buf: Array<U64, {n}> = [{', '.join(f'{v}u64' for v in arr)}]\n"
                f"  val r = {h}(buf.sub(a1, n1), buf.sub(a2, n2), i)\n"
                f"  r +% buf[0] +% buf[{n - 1}]\n}}")

            def model(a1, n1, a2, n2, i):
                b = list(arr)
                for a, m in ((a1, n1), (a2, n2)):
                    if a > n or m > n - a:
                        raise Trap(OOB)
                if n1 and n2 and a1 + n1 > a2 and a2 + n2 > a1:
                    raise Trap(OVL)
                if not guard or ((i <= n1 and i <= n2) if le else (i < n1 and i < n2)):
                    idx(n1, i)
                    v = b[a2 + idx(n2, i)]
                    b[a1 + i] = (b[a1 + i] + v) & M64
                return show("U64", (n1 + n2 + b[0] + b[n - 1]) & M64)
            c = [0, 1, 2, 3, n // 2, n - 1, n, M64]
            self.exports.append((nm, ["U64"] * 5, "U64", model, self.args([c, c, c, c, [0, 1, 2]])))
        else:
            nm, h = self.name("rv"), self.name("sumR")
            n = self.ch([8, 12])
            arr = [r.randrange(100) for _ in range(n)]
            self.records.add("data Pt(val x: U64, val y: U64)")
            guard = r.random() < 0.5
            acc = "if (i < v.len) { v[i].x +% v[i].y } else { 7u64 }" if guard else \
                "v[i].x +% v[i].y"
            self.funcs.append(f"fun {h}(v: &Slice<Pt>, i: U64): U64 = {acc}")
            self.funcs.append(
                f"export fun {nm}(off: U64, cnt: U64, i: U64): U64 {{\n"
                f"  val buf: Array<U64, {n}> = [{', '.join(f'{v}u64' for v in arr)}]\n"
                f"  {h}(buf.sub(0u64, {n}u64).records<Pt>(off, cnt), i)\n}}")

            def model(off, cnt, i):
                if off > n or cnt > (n - off) // 2:
                    raise Trap(OOB)
                if guard and i >= cnt:
                    return show("U64", 7)
                idx(cnt, i)
                return show("U64", (arr[off + 2 * i] + arr[off + 2 * i + 1]) & M64)
            c = [0, 1, 2, 3, n // 2 - 1, n // 2, n - 1, n, M64]
            self.exports.append((nm, ["U64"] * 3, "U64", model, self.args([c, c, c])))

    # -- lanes for --
    def lanes(self):
        r = self.r
        nm = self.name("ln")
        nl = self.ch([2, 4])
        n = nl + self.ch([0, 1, 2, 4])
        acc0 = [r.randrange(10) for _ in range(nl)]
        x = [r.randrange(50) for _ in range(n)]
        guard = self.ch([None, n - nl, n - nl, n - nl + 1])
        g = f"if (off <= {guard}u64) " if guard is not None else ""
        self.funcs.append(
            f"export fun {nm}(off: U64): U64 {{\n"
            f"  var acc: Array<U64, {nl}> = [{', '.join(f'{v}u64' for v in acc0)}]\n"
            f"  val x: Array<U64, {n}> = [{', '.join(f'{v}u64' for v in x)}]\n"
            f"  {g}{{\n    lanes for (l in 0u64 until {nl}) {{ acc[l] = acc[l] *% 3u64 +% x[l + off] }}\n  }}\n"
            f"  acc[0] +% acc[{nl - 1}]\n}}")

        def model(off):
            acc = list(acc0)
            if guard is None or off <= guard:
                for l in range(nl):
                    acc[l] = (acc[l] * 3 + x[idx(n, chk("U64", l + off))]) & M64
            return show("U64", (acc[0] + acc[nl - 1]) & M64)
        self.exports.append((nm, ["U64"], "U64", model,
                             self.args([[0, 1, 2, n - nl, n - nl + 1, n, M64]])))

    # -- par for --
    def parfor(self):
        r = self.r
        nm, h = self.name("pf"), self.name("chunked")
        k = self.ch([2, 3, 4])
        n = k * self.ch([2, 3, 4])
        arr = [r.randrange(100) for _ in range(n)]
        guard = r.random() < 0.5
        le = guard and r.random() < 0.3
        b = f"if (j {'<=' if le else '<'} c.len) {{ c[0] = c[j] +% i }}" if guard else "c[0] = c[j] +% i"
        self.funcs.append(f"fun {h}(s: &mut Slice<U64>, j: U64) {{\n"
                          f"  par for (i, c in s.chunksExact({k})) {{ {b} }}\n}}")
        self.funcs.append(
            f"export fun {nm}(j: U64): U64 {{\n"
            f"  var buf: Array<U64, {n}> = [{', '.join(f'{v}u64' for v in arr)}]\n"
            f"  {h}(buf.sub(0u64, {n}u64), j)\n"
            f"  var t = 0u64\n  for (i in 0u64 until {n}u64) {{ t = t *% 31u64 +% buf[i] }}\n  t\n}}")

        def model(j):
            b2 = list(arr)
            for c in range(n // k):
                if guard and (j > k if le else j >= k):
                    continue
                b2[c * k] = (b2[c * k + idx(k, j)] + c) & M64
            t = 0
            for v in b2:
                t = (t * 31 + v) & M64
            return show("U64", t)
        self.exports.append((nm, ["U64"], "U64", model, self.args([[0, 1, k - 1, k, M64]])))

    SHAPES = ("derived", "derived", "contract", "loop", "signed", "signed", "views",
              "lanes", "parfor")

    def program(self):
        for _ in range(self.r.randint(2, 4)):
            getattr(self, self.ch(self.SHAPES))()
        return self


def generate(seed, ncalls=6):
    g = V2(seed).program()
    funcs = g.funcs
    src = "// tools/fuzz gen_v2 (profile v2), seed %d\n\n" % seed + \
        "".join(r + "\n\n" for r in sorted(g.records)) + "\n\n".join(funcs) + "\n"
    calls = []
    for nm, _, _, model, argsets in g.exports:
        for a in argsets[:ncalls]:
            calls.append((nm, [str(v) for v in a], run_model(model, a)))
    return src, calls
