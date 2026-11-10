"""Random generator of well-typed Clever v0 programs (see tools/fuzz/README.md).

`generate(seed)` returns a `Case`: the program AST, its source text, and a list of calls
of scalar-only exported functions with the outcome computed by the independent model
(`clvast.Model`). Everything is deterministic in the seed.

Coverage: every scalar width (Bool, U8..U128), checked `+ - *` and unary `-`, wrapping
`+% -% *%`, `/ %`, `& | ^ ~`, shifts with same-width and narrower amounts, comparisons,
`&& || !`, `toUN` / `truncUN` / `Bool.toUN`, `mulHi`, `mulWide`, `rotl`, `rotr`,
`if`/`when` as expressions and statements, `for` loops (U32 / U64, annotated or not),
early `return` (also from inside expression branches), `val` / `var` (shadowing in inner
blocks), every compound assignment, arrays (literals, `[e; n]`, nested, element
assignment, whole-array assignment, U8..U128 indices including out-of-range ones whose
low bits are in range), records (positional / named construction, field reads, `copy`),
consts (scalar and array), helpers with by-value / `&` / `&mut` parameters and scalar,
array, record or Unit results, calls between functions, and every trap kind. Check
elision is exercised on purpose: indices and shift amounts are often masked (`& m`,
`% n`, `>> k`) through `val` bindings and `for` variables, which Elab's interval analysis
uses to drop checks.
"""
import copy
import os
import random
import re

from clvast import (WIDTHS, BOOL, UNIT, U, ARR, REC, is_u, is_scalar, mask, ARITH, CMPS,
                    Lit, BLit, Var, ConstRef, Un, Bin, Cast, Intr, Index, Field, RecLit, Copy,
                    ArrLit, ArrRep, Block, If, When, Call, Place, Let, Assign, For, IfS, WhenS,
                    Return, ExprS, Func, Program, Model, Trap, ModelError, emit_program)

# Identifiers that are not Clever keywords but are C keywords / libc / wasm-text / printer
# names: used for locals, parameters, fields and non-exported functions (exported names must
# be valid C symbols, see `validSymbol` in Clever/Backend/C.lean).
NASTY = ["int", "char", "long", "short", "double", "float", "signed", "unsigned", "void",
         "static", "auto", "register", "volatile", "switch", "case", "default", "goto",
         "break", "continue", "while", "do", "sizeof", "struct", "union", "enum", "typedef",
         "inline", "restrict", "main", "abort", "exit", "memcpy", "memset", "printf", "malloc",
         "free", "bool", "NULL", "v0", "v1", "v12", "clv_t", "uint8_t", "UINT64_MAX",
         "local", "block", "loop", "br", "select", "memory", "result", "param", "end", "i32",
         "i64", "tmp", "r", "sp", "it", "unreachable", "trap", "ret", "x_t", "_x", "__y",
         "_Z", "Self", "self", "this", "new", "match", "fn", "let", "mod", "type", "is",
         "object", "null", "undefined", "Infinity", "NaN", "eval", "arguments", "u8", "u64",
         # Lean keywords / commands that are plain identifiers in Clever (the Lean model)
         "while", "repeat", "using", "hiding", "renaming", "nonrec", "generalizing", "at",
         "by", "do", "then", "where", "with", "match", "let", "have", "show", "from", "calc",
         "this", "sorry", "Type", "Prop", "theorem", "def", "open", "end", "instance"]
# Names Clever itself reserves (types, intrinsics, methods): never generated.
RESERVED = {"Bool", "U8", "U16", "U32", "U64", "U128", "Unit", "Array", "mulHi", "mulWide",
            "rotl", "rotr", "copy", "true", "false"}
# Clever keywords (Clever/Syntax/Token.lean `Keyword`): not identifiers.
CLEVER_KEYWORDS = {"const", "data", "fun", "export", "extern", "law", "val", "var", "if",
                   "else", "when", "for", "in", "until", "return", "true", "false", "mut"}


def lean_token_words():
    """Every word Lean's tokenizer reads as a keyword in an emitted model
    (Clever/Backend/LeanKeywords.lean, generated from Lean's token table) that is an
    ordinary identifier in Clever: the Lean model must quote each of them."""
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "Clever",
                        "Backend", "LeanKeywords.lean")
    text = open(path).read().split("def leanTokenWords", 1)[1]
    return sorted(set(re.findall(r'"([^"]+)"', text)) - CLEVER_KEYWORDS - RESERVED - {"_"})


LEAN_WORDS = lean_token_words()


# Generation profiles, picked by seed: a general mix, an arithmetic-heavy one (deep scalar
# expressions over U64 / U128, few aggregates: legalization and check placement), and a
# memory-heavy one (arrays, records, `&mut`: layout, copies, bounds checks).
PROFILES = [
    {"name": "mix", "widths": [(8, 3), (16, 2), (32, 4), (64, 5), (128, 3)], "scalar": 0.72,
     "records": [(0, 3), (1, 3), (2, 2)], "depth": (2, 4), "litleaf": 0.22, "helpers": 1.0},
    {"name": "arith", "widths": [(8, 1), (16, 1), (32, 2), (64, 4), (128, 5)], "scalar": 0.95,
     "records": [(0, 1)], "depth": (3, 5), "litleaf": 0.12, "helpers": 0.6},
    {"name": "mem", "widths": [(8, 3), (16, 2), (32, 3), (64, 3), (128, 2)], "scalar": 0.45,
     "records": [(1, 2), (2, 2), (3, 1)], "depth": (2, 3), "litleaf": 0.25, "helpers": 1.5},
]
# Aimed at Clever/Flow/Optimize.lean (`--profile opt`; not in the seed rotation, so the
# seeds of the three profiles above keep their programs): small literal `for` loops around
# the C expansion limit (16 iterations), fixed `var` buffers of scalars indexed by
# constants, loop variables and `i + k` / `i - k` (traps on the last iterations of an
# expanded loop), short loop- and buffer-free helpers taking `&mut` / `&` arrays (the
# inliner only takes pointer helpers without loops or stack buffers) with early returns,
# shift amounts from loop variables, and dead bindings.
OPT_PROFILE = {"name": "opt", "widths": [(8, 3), (16, 2), (32, 4), (64, 5), (128, 2)],
               "scalar": 0.55, "records": [(0, 4), (1, 1)], "depth": (2, 3), "litleaf": 0.3,
               "helpers": 1.6, "opt": True}
PROFILE_BY_NAME = {p["name"]: p for p in PROFILES + [OPT_PROFILE]}
# `v2` (tools/fuzz/gen_v2.py, never picked by seed): SPEC-v2 shapes with their own models.
PROFILE_BY_NAME["v2"] = {"name": "v2"}


class Bind:
    __slots__ = ("name", "ty", "kind")

    def __init__(self, name, ty, kind):
        self.name, self.ty, self.kind = name, ty, kind  # kind: val var param ref mut for


class Case:
    def __init__(self, seed, prog, src, calls):
        self.seed, self.prog, self.src, self.calls = seed, prog, src, calls


class Gen:
    def __init__(self, seed, profile=None, avoid=()):
        self.r = random.Random(seed)
        self.avoid = set(avoid)
        if isinstance(profile, str):
            self.prof = PROFILE_BY_NAME[profile]
        else:
            self.prof = PROFILES[profile if profile is not None else seed % len(PROFILES)]
        self.opt = self.prof.get("opt", False)
        # inside a helper meant to be inlined: no loops, no aggregate locals
        self.inl = False
        self.p = Program()
        self.gnames = set()
        self.lnames = set()
        self.cnt = 0
        self.scopes = []
        self.excl = set()
        self.frozen = set()
        self.fn = None
        self.loop = 0
        self.stmt_budget = 0

    # ------------------------------------------------------------ helpers
    def ch(self, xs):
        return self.r.choice(xs)

    def p_(self, x):
        return self.r.random() < x

    def wch(self, pairs):
        tot = sum(w for _, w in pairs)
        x = self.r.random() * tot
        for v, w in pairs:
            x -= w
            if x < 0:
                return v
        return pairs[-1][0]

    def fresh(self, prefix, nasty=True):
        self.cnt += 1
        if nasty and self.p_(0.12):
            n = self.ch(NASTY if self.p_(0.5) else LEAN_WORDS)
            if n not in self.gnames and n not in RESERVED and n not in self.avoid and \
                    not self.lookup(n):
                return n
        return f"{prefix}{self.cnt}"

    def gfresh(self, prefix, nasty=False):
        while True:
            n = self.fresh(prefix, nasty)
            if n not in self.gnames and n not in self.lnames:
                self.gnames.add(n)
                return n

    def width(self):
        return self.wch(self.prof["widths"])

    def scalar_ty(self, bool_w=1.0):
        if self.p_(0.12 * bool_w):
            return BOOL
        return U(self.width())

    def any_ty(self, depth=0):
        x = self.r.random()
        if x < self.prof["scalar"] or depth > 1:
            return self.scalar_ty()
        if x < 0.9 or not self.p.records:
            return ARR(self.any_ty(depth + 1) if self.p_(0.2) else self.scalar_ty(),
                       self.arr_len())
        return REC(self.ch(self.p.rec_order))

    def arr_len(self):
        k = self.r.random()
        if k < 0.9:
            return self.r.randint(1, 6)
        if k < 0.98:
            return self.r.randint(7, 40)
        return self.ch([64, 100, 255, 256, 257, 1000])

    def interesting(self, w):
        m = mask(w)
        k = self.r.random()
        if k < 0.18:
            return self.r.randint(0, 3)
        if k < 0.36:
            return self.r.randint(0, min(m, 40))
        if k < 0.46:
            return m - self.r.randint(0, min(m, 2))
        if k < 0.54:
            return ((1 << (w - 1)) + self.r.choice([-1, 0, 1])) & m
        if k < 0.64:
            b = self.r.randint(1, w - 1)
            return ((1 << b) + self.r.choice([-1, 0, 1])) & m
        if k < 0.69 and w >= 64:
            # limb boundaries of the 32-bit (wasm i32) and 64-bit (U128 legalization) halves
            b = self.r.choice([32, 64] if w == 128 else [32])
            lo = self.r.choice([0, 1, mask(b), mask(b) - 1, self.r.randint(0, mask(b))])
            hi = self.r.choice([0, 1, mask(w - b), self.r.randint(0, mask(w - b))])
            return (hi << b) | lo
        if k < 0.74:
            return self.r.randint(0, m) >> self.r.randint(0, w - 1)
        return self.r.randint(0, m)

    def lit(self, t, v=None):
        if t == BOOL:
            return BLit(self.p_(0.5) if v is None else bool(v))
        if v is None:
            v = self.interesting(t[1])
        fmt = self.wch([("dec", 6), ("hex", 2), ("us", 1), ("hexus", 1)])
        return Lit(t, v & mask(t[1]), fmt, self.p_(0.3))

    # ------------------------------------------------------------ scopes
    def lookup(self, n):
        for sc in reversed(self.scopes):
            if n in sc:
                return sc[n]
        return None

    def bind(self, name, ty, kind):
        self.scopes[-1][name] = Bind(name, ty, kind)

    def visible(self):
        seen = {}
        for sc in self.scopes:
            for n, b in sc.items():
                seen[n] = b
        return [b for b in seen.values() if b.name not in self.excl]

    def push(self):
        self.scopes.append({})

    def pop(self):
        self.scopes.pop()

    def local_name(self, prefix):
        """A fresh local name; sometimes shadows a binding of an *outer* scope."""
        if len(self.scopes) > 1 and self.p_(0.08):
            outer = [n for sc in self.scopes[1:-1] for n in sc if n not in self.scopes[-1]]
            if outer:
                return self.ch(outer)
        while True:
            n = self.fresh(prefix)
            if not self.lookup(n) and n not in self.gnames:
                self.lnames.add(n)
                return n

    def own_name(self, prefix):
        """A fresh local name that shadows nothing: for bindings a generator shape adds
        next to names it is about to use (local_name may pick one of those)."""
        while True:
            n = self.fresh(prefix, nasty=False)
            if not self.lookup(n) and n not in self.gnames:
                self.lnames.add(n)
                return n

    # ------------------------------------------------------------ access paths
    def paths(self, t, roots, maxd=3):
        """Expressions of type `t` reading a binding / const through index and field steps."""
        out = []
        for base, bty in roots:
            self._paths(base, bty, t, maxd, out)
        return out

    def _paths(self, e, ty, t, d, out):
        if ty == t:
            out.append(e)
        if d == 0:
            return
        if ty[0] == "arr":
            self._paths(("idx", e, ty), ty[1], t, d - 1, out)
        elif ty[0] == "rec":
            for f, ft in self.p.records[ty[1]]:
                self._paths(("fld", e, f, ft), ft, t, d - 1, out)

    def build_path(self, pe, dd):
        if isinstance(pe, tuple) and pe[0] == "idx":
            a = self.build_path(pe[1], dd)
            return Index(a, self.index_expr(pe[2][2], dd), pe[2][1])
        if isinstance(pe, tuple) and pe[0] == "fld":
            r = self.build_path(pe[1], dd)
            return Field(r, pe[2], pe[3])
        return copy.copy(pe)

    def readable_roots(self):
        roots = [(Var(b.name, b.ty), b.ty) for b in self.visible()]
        roots += [(ConstRef(n, t), t) for n, t, _ in self.p.consts]
        return roots

    def read_of(self, t, d):
        if d > 0 and self.p_(0.12):
            e = self.read_of_temp(t, d)
            if e is not None:
                return e
        ps = self.paths(t, self.readable_roots())
        if not ps:
            return None
        return self.build_path(self.ch(ps), d)

    def read_of_temp(self, t, d):
        """Index / field paths into a temporary aggregate: a call result or a literal
        (`h(x)[i].f`, `[a, b][i]`, `R(..).f`), which Lower keeps outside named places."""
        aggs = [f.ret for f in self.p.funcs.values()
                if f.ret[0] in ("arr", "rec") and all(m != "&mut" for _, m, _ in f.params)]
        aggs += [ARR(t, self.r.randint(1, 4))]
        aggs += [REC(r) for r in self.p.rec_order]
        self.r.shuffle(aggs)
        for at in aggs:
            ps = self.paths(t, [("root", at)])
            ps = [p for p in ps if p != "root"]
            if not ps:
                continue
            p = self.ch(ps)
            root = self.call_to(at, d) if self.p_(0.6) else None
            if root is None:
                root = self.ex_arr(at, d - 1) if at[0] == "arr" else self.ex_rec(at, d - 1)

            def subst(pe):
                if pe == "root":
                    return root
                if pe[0] == "idx":
                    return ("idx", subst(pe[1]), pe[2])
                return ("fld", subst(pe[1]), pe[2], pe[3])
            return self.build_path(subst(p), d - 1)
        return None

    # ------------------------------------------------------------ expressions
    def small(self, t, bound, d):
        """An expression of uint type `t` whose value is < bound (bound >= 1)."""
        w = t[1]
        if bound > mask(w):
            return self.ex(t, d)
        bound = max(1, bound)
        k = self.r.random()
        if k < 0.3 or d <= 0:
            return self.lit(t, self.r.randint(0, bound - 1))
        if k < 0.6:
            return Bin("%", self.ex(t, d - 1), Lit(t, bound, "dec", self.p_(0.3)), t)
        if bound & (bound - 1) == 0:
            return Bin("&", self.ex(t, d - 1), Lit(t, bound - 1, "hex", self.p_(0.3)), t)
        b = bound.bit_length() - 1  # 2^b <= bound
        if b == 0:
            return self.lit(t, 0)
        return Bin(">>", self.ex(t, d - 1), Lit(t, w - b, "dec", self.p_(0.3)), t)

    def index_ty(self):
        return U(self.wch([(8, 1), (16, 1), (32, 3), (64, 3), (128, 1)]))

    def index_expr(self, n, d):
        t = self.index_ty()
        k = self.r.random()
        fors = [b for b in self.visible() if b.kind == "for"]
        if k < 0.35 or d <= 0:
            if self.p_(0.4):
                return Lit(U(64), self.r.randint(0, n - 1), "dec", False)
            return self.lit(t, self.r.randint(0, min(n - 1, mask(t[1]))))
        if k < 0.6:
            return self.small(t, n, d)
        if self.opt and fors and k < 0.62:
            b = self.ch(fors)
            if self.p_(0.5):
                return Var(b.name, b.ty)
            # i + k / i - k / i * 2: in range for some iterations, out of range (or an
            # underflow trap) for others, which an expanded loop must keep in order
            op = self.wch([("+", 3), ("-", 2), ("*", 1), ("+%", 1), ("&", 1)])
            kk = self.r.randint(0, 3) if op != "&" else self.r.randint(0, n)
            return Bin(op, Var(b.name, b.ty), Lit(b.ty, kk, "dec", self.p_(0.5)), b.ty)
        if k < 0.72 and fors:
            b = self.ch(fors)
            return Var(b.name, b.ty)
        if k < 0.8:
            # a value whose low bits are a valid index but which is out of range
            if t[1] >= 32:
                hi = 1 << self.r.choice([s for s in (8, 16, 31, 32, 63, 64, 96) if s < t[1]])
                return Bin("|", Lit(t, hi, "hex", True), self.small(t, n, d - 1), t)
            return self.lit(t, n + self.r.randint(0, 3))
        if k < 0.85:
            return self.lit(t, min(n + self.r.randint(0, 2), mask(t[1])))
        return self.ex(t, d - 1)

    def operand(self, t, d):
        if t[1] >= 8 and self.p_(0.45):
            return self.small(t, 1 << self.r.randint(1, max(1, t[1] - 1)), d)
        return self.ex(t, d)

    def amount(self, t, d):
        """A shift / rotate amount for a value of type t: same type or narrower."""
        aw = self.ch([w for w in (8, 16, 32, 64, 128) if w <= t[1]])
        at = U(aw)
        k = self.r.random()
        fors = [b for b in self.visible() if b.kind == "for" and b.ty[1] <= t[1]]
        if self.opt and fors and self.p_(0.3):
            b = self.ch(fors)
            # a loop variable scaled toward the width: trap once `i * s >= width`
            s = self.ch([1, t[1] // 8, t[1] // 4, t[1] // 2])
            if s <= 1:
                return Var(b.name, b.ty)
            return Bin("*", Var(b.name, b.ty), Lit(b.ty, s, "dec", True), b.ty)
        if k < 0.8:
            return self.small(at, min(t[1], 1 << aw), d)
        if k < 0.84:
            return self.lit(at, min(t[1] + self.r.randint(0, 3), mask(aw)))
        if k < 0.88 and aw >= 64:
            # in-range low bits, out-of-range high bits: the whole amount must be checked
            hi = 1 << self.r.choice([s for s in (8, 32, 63, 64, 100) if s < aw])
            return Bin("|", Lit(at, hi, "hex", True), self.small(at, t[1], d - 1), at)
        return self.ex(at, d)

    def converted(self, t, d):
        """Read a scalar of another type and convert it to `t` (feeds inputs everywhere)."""
        srcs = [U(w) for w in WIDTHS if U(w) != t] + [BOOL]
        self.r.shuffle(srcs)
        for st in srcs:
            ps = self.paths(st, self.readable_roots())
            if not ps:
                continue
            x = self.build_path(self.ch(ps), d)
            if t == BOOL:
                if st == BOOL:
                    return x
                return Bin(self.ch(CMPS), x, self.lit(st), BOOL)
            if st == BOOL:
                return Cast("to", x, t)
            return Cast("to" if st[1] < t[1] else "trunc", x, t)
        return None

    def ex(self, t, d):
        if t == UNIT:
            raise ValueError("unit expression")
        if d <= 0 or self.p_(0.18):
            return self.leaf(t, d)
        if is_u(t):
            return self.ex_u(t, d)
        if t == BOOL:
            return self.ex_b(t, d)
        if t[0] == "arr":
            return self.ex_arr(t, d)
        return self.ex_rec(t, d)

    def leaf(self, t, d=0):
        if is_scalar(t) and self.p_(self.prof["litleaf"]):
            return self.lit(t)
        e = self.read_of(t, max(d - 1, 0)) if self.p_(0.92) else None
        if e is not None:
            return e
        if is_scalar(t) and self.p_(0.8):
            e = self.converted(t, max(d - 1, 0))
            if e is not None:
                return e
        if is_scalar(t):
            return self.lit(t)
        if t[0] == "arr":
            if self.p_(0.5) or t[2] > 8:
                return ArrRep(self.leaf(t[1]), t[2], t)
            return ArrLit([self.leaf(t[1]) for _ in range(t[2])], t)
        fs = self.p.records[t[1]]
        return RecLit(t[1], [(f, self.leaf(ft)) for f, ft in fs], False)

    def branchy(self, t, d):
        k = self.r.random()
        if k < 0.6:
            e = If(self.ex(BOOL, d - 1), self.eblock(t, d - 1), self.eblock(t, d - 1), t)
            if e.t.res is None and e.e.res is None:
                e.e = Block([], self.ex(t, d - 1), t)  # see ALL_DIVERGE in README
            return e
        arms = [(self.ex(BOOL, d - 1), self.eblock(t, d - 1))
                for _ in range(self.r.randint(1, 3))]
        e = When(arms, self.eblock(t, d - 1), t)
        if all(b.res is None for _, b in arms) and e.els.res is None:
            e.els = Block([], self.ex(t, d - 1), t)
        return e

    def eblock(self, t, d):
        """A branch of an `if` / `when` expression."""
        if self.fn is not None and self.p_(0.05):
            return Block([self.ret_stmt(d)], None, t)
        stmts = []
        if self.stmt_budget > 0 and self.p_(0.25):
            self.push()
            for _ in range(self.r.randint(1, 2)):
                stmts += self.stmt(max(d, 1), tail=False)
            res = self.ex(t, d)
            self.pop()
            return Block(stmts, res, t)
        return Block([], self.ex(t, d), t)

    def call_to(self, t, d):
        fs = [f for f in self.p.funcs.values() if f.ret == t and
              all(m != "&mut" for _, m, _ in f.params)]
        if not fs:
            return None
        f = self.ch(fs)
        return Call(f.name, self.call_args(f, [None] * len(f.params), d), t)

    def call_args(self, f, plan, d):
        """Arguments left to right. A variable borrowed by a `&` argument may not be
        assigned by a later argument (the ownership checker rejects that), so its root is
        frozen while the remaining arguments are generated."""
        saved = self.frozen
        args = []
        for (pn, m, pt), pl in zip(f.params, plan):
            if pl is not None:
                args.append(self.mkplace(pl[0], pl[1], d - 1))
                continue
            a = self.ex(pt, d - 1)
            args.append(a)
            if m == "&":
                r = a
                while isinstance(r, (Index, Field)):
                    r = r.a if isinstance(r, Index) else r.r
                if isinstance(r, Var):
                    self.frozen = self.frozen | {r.name}
        self.frozen = saved
        return args

    def boundary(self, t, d):
        """`(e & m) op k` with `m + k` at 2^b - 1, 2^b or 2^b + 1 (b <= width): the exact
        edge where Optimize's interval rules for add / sub / or / trunc must give up, with
        a truncation to `t` from a wider type when the edge is t's own width."""
        w = t[1]
        wider = [x for x in (16, 32, 64, 128) if x > w]
        if wider and self.p_(0.4):
            st, b = U(self.ch(wider)), w
        else:
            st, b = t, self.r.randint(1, w)
        sw = st[1]
        m = (1 << self.r.randint(0, b)) - 1
        k = min(mask(sw), max(0, (1 << b) - m + self.ch([-1, 0, 0, 1])))
        x = Bin("&", self.ex(st, d - 1), Lit(st, m, "hex", True), st)
        e = Bin(self.ch(["+%", "+", "-%", "|", "^", "+%"]), x, Lit(st, k, "dec", True), st)
        if st != t:
            e = Cast("trunc", e, t)
        return e

    def ex_u(self, t, d):
        w = t[1]
        if self.opt and d > 0 and self.p_(0.1):
            return self.boundary(t, d)
        k = self.wch([("arith", 6), ("wrap", 4), ("divrem", 2), ("bit", 4), ("shift", 3),
                      ("un", 1.5), ("cast", 3), ("intr", 3), ("branch", 1.5), ("call", 1.5),
                      ("read", 2)])
        if k == "arith":
            op = self.wch([("+", 3), ("-", 2), ("*", 2)])
            return Bin(op, self.operand(t, d - 1), self.operand(t, d - 1), t)
        if k == "wrap":
            return Bin(self.ch(["+%", "-%", "*%"]), self.ex(t, d - 1), self.ex(t, d - 1), t)
        if k == "divrem":
            op = self.ch(["/", "%"])
            if self.p_(0.5):
                dv = self.lit(t, self.r.randint(1, min(mask(w), 300)))
            else:
                dv = self.ex(t, d - 1)
            return Bin(op, self.ex(t, d - 1), dv, t)
        if k == "bit":
            return Bin(self.ch(["&", "|", "^"]), self.ex(t, d - 1), self.ex(t, d - 1), t)
        if k == "shift":
            return Bin(self.ch(["<<", ">>"]), self.ex(t, d - 1), self.amount(t, d - 1), t)
        if k == "un":
            if self.p_(0.25):
                return Un("-", self.ex(t, d - 1) if self.p_(0.5) else self.small(t, 1, d - 1), t)
            return Un("~", self.ex(t, d - 1), t)
        if k == "cast":
            narrower = [x for x in (8, 16, 32, 64, 128) if x < w]
            wider = [x for x in (8, 16, 32, 64, 128) if x > w]
            kk = self.r.random()
            if kk < 0.15:
                return Cast("to", self.ex(BOOL, d - 1), t)
            if kk < 0.55 and narrower:
                return Cast("to", self.ex(U(self.ch(narrower)), d - 1), t)
            if kk < 0.95 and wider:
                return Cast("trunc", self.ex(U(self.ch(wider)), d - 1), t)
            return Cast(self.ch(["to", "trunc"]), self.ex(t, d - 1), t)
        if k == "intr":
            opts = ["rotl", "rotr"]
            if w <= 64:
                opts.append("mulHi")
            if w >= 16:
                opts += ["mulWide", "mulWide"]
            nm = self.ch(opts)
            if nm == "mulHi":
                return Intr(nm, self.ex(t, d - 1), self.ex(t, d - 1), t)
            if nm == "mulWide":
                h = U(w // 2)
                return Intr(nm, self.ex(h, d - 1), self.ex(h, d - 1), t)
            return Intr(nm, self.ex(t, d - 1), self.amount(t, d - 1) if self.p_(0.5) else
                        self.ex(U(self.ch([x for x in (8, 16, 32, 64, 128) if x <= w])),
                                d - 1), t)
        if k == "branch":
            return self.branchy(t, d)
        if k == "call":
            c = self.call_to(t, d)
            if c is not None:
                return c
        return self.leaf(t, d)

    def ex_b(self, t, d):
        k = self.wch([("cmp", 6), ("logic", 3), ("strict", 2), ("not", 1.5), ("branch", 1),
                      ("call", 1), ("read", 1.5)])
        if k == "cmp":
            ct = U(self.width())
            if self.opt and self.p_(0.25):
                # compare a boundary value with 0, 1 or the edge itself
                e = self.boundary(ct, d)
                v = self.ch([0, 1, mask(ct[1]), self.interesting(ct[1])])
                return Bin(self.ch(CMPS), e, self.lit(ct, v), t)
            if self.p_(0.1):
                return Bin(self.ch(["==", "!="]), self.ex(BOOL, d - 1), self.ex(BOOL, d - 1), t)
            return Bin(self.ch(CMPS), self.ex(ct, d - 1), self.ex(ct, d - 1), t)
        if k == "logic":
            return Bin(self.ch(["&&", "||"]), self.ex(BOOL, d - 1), self.ex(BOOL, d - 1), t)
        if k == "strict":
            return Bin(self.ch(["&", "|", "^"]), self.ex(BOOL, d - 1), self.ex(BOOL, d - 1), t)
        if k == "not":
            return Un("!", self.ex(BOOL, d - 1), t)
        if k == "branch":
            return self.branchy(t, d)
        if k == "call":
            c = self.call_to(t, d)
            if c is not None:
                return c
        return self.leaf(t, d)

    def ex_arr(self, t, d):
        k = self.wch([("lit", 3), ("rep", 2), ("read", 3), ("call", 1.5), ("branch", 0.5)])
        if k == "lit" and t[2] <= 8:
            return ArrLit([self.ex(t[1], d - 1) for _ in range(t[2])], t)
        if k == "rep":
            return ArrRep(self.ex(t[1], d - 1), t[2], t)
        if k == "call":
            c = self.call_to(t, d)
            if c is not None:
                return c
        if k == "branch":
            return self.branchy(t, d)
        return self.leaf(t, d)

    def ex_rec(self, t, d):
        fs = self.p.records[t[1]]
        k = self.wch([("pos", 2), ("named", 2), ("copy", 2), ("read", 3), ("call", 1),
                      ("branch", 0.6)])
        if k == "branch":
            return self.branchy(t, d)
        if k == "pos":
            return RecLit(t[1], [(f, self.ex(ft, d - 1)) for f, ft in fs], False)
        if k == "named":
            order = list(fs)
            self.r.shuffle(order)
            return RecLit(t[1], [(f, self.ex(ft, d - 1)) for f, ft in order], True)
        if k == "copy":
            base = self.ex(t, d - 1)
            ups = self.r.sample(fs, self.r.randint(1, len(fs)))
            return Copy(base, [(f, self.ex(ft, d - 1)) for f, ft in ups])
        if k == "call":
            c = self.call_to(t, d)
            if c is not None:
                return c
        return self.leaf(t, d)

    # ------------------------------------------------------------ places
    def places(self, t=None, kinds=("var", "mut")):
        roots = [b for b in self.visible() if b.kind in kinds and b.name not in self.frozen]
        out = []
        for b in roots:
            self._places(b, b.ty, 0, t, out)
        return out

    def _places(self, b, ty, depth, t, out):
        if t is None or ty == t:
            out.append((b, depth, ty))
        if ty[0] == "arr" and depth < 3:
            self._places(b, ty[1], depth + 1, t, out)

    def mkplace(self, b, depth, d):
        idx, ty = [], b.ty
        for _ in range(depth):
            idx.append(self.index_expr(ty[2], d))
            ty = ty[1]
        return Place(b.name, b.ty, idx, ty)

    # ------------------------------------------------------------ statements
    def ret_stmt(self, d):
        if self.fn.ret == UNIT:
            return Return(None)
        return Return(self.ex(self.fn.ret, d))

    def stmts(self, n, d, tail=True):
        out = []
        for _ in range(n):
            if self.stmt_budget <= 0:
                break
            out += self.stmt(d)
        if tail and self.fn is not None and self.p_(0.3 if self.opt else 0.12):
            out.append(self.ret_stmt(d))
        return out

    def stmt(self, d, tail=True):
        self.stmt_budget -= 1
        if self.opt:
            k = self.wch([("val", 4), ("var", 4), ("assign", 4), ("compound", 4),
                          ("for", 4 if self.loop < 2 and not self.inl else 0), ("if", 2.5),
                          ("when", 1), ("call", 3), ("dead", 1.5), ("guard", 3),
                          ("phi", 0 if self.inl else 1.5)])
        else:
            k = self.wch([("val", 5), ("var", 3), ("assign", 4), ("compound", 3),
                          ("for", 2.5 if self.loop < 2 else 0), ("if", 2), ("when", 1),
                          ("call", 2), ("dead", 1)])
        if self.opt and k == "var" and not self.inl and self.p_(0.45):
            # a fixed buffer of scalars: a stack slot Optimize may turn into scalars
            t = ARR(self.scalar_ty(), self.r.choice([1, 2, 3, 4, 4, 6, 8, 12, 16, 33]))
            name = self.local_name("b")
            s = Let(name, True, self.p_(0.4), t, self.ex(t, d))
            self.bind(name, t, "var")
            return [s]
        if k == "guard":
            g = self.guard_stmt(d)
            if g is not None:
                return g
            k = "val"
        if k == "phi":
            return self.phi_stmt(d)
        if k in ("val", "var", "dead"):
            if self.inl:
                t = self.scalar_ty()
            else:
                t = self.any_ty() if self.p_(0.3) else self.scalar_ty()
            name = self.local_name("x" if k != "var" else "v")
            mut = k == "var"
            if is_u(t) and not mut and self.p_(0.35):
                # a masked binding: Elab keeps its interval and may elide later checks
                e = self.small(t, 1 << self.r.randint(1, min(t[1], 8)), d)
            elif self.p_(0.15) and self.callable_mut():
                return self.call_stmt(d, bind=(name, mut))
            else:
                e = self.ex(t, d)
            s = Let(name, mut, self.p_(0.4), t, e)
            self.bind(name, t, "var" if mut else "val")
            return [s]
        if k in ("assign", "compound"):
            ps = self.places() if k == "assign" else \
                [p for p in self.places() if is_u(p[2]) or p[2] == BOOL]
            if not ps:
                return self.stmt(d, tail)
            if self.opt and self.p_(0.6):
                ps = [p for p in ps if p[1] > 0] or ps
            b, depth, ty = self.ch(ps)
            pl = self.mkplace(b, depth, d - 1)
            if k == "assign":
                return [Assign(pl, None, self.ex(ty, d))]
            if ty == BOOL:
                return [Assign(pl, self.ch(["&", "|", "^"]), self.ex(BOOL, d))]
            op = self.ch(["+", "-", "*", "/", "%", "<<", ">>", "&", "|", "^", "+%", "-%", "*%"])
            if op in ("<<", ">>"):
                e = self.amount(ty, d - 1)
            elif op in ("/", "%") and self.p_(0.6):
                e = self.lit(ty, self.r.randint(1, 100))
            elif op in ("+", "-", "*"):
                e = self.operand(ty, d - 1)
            else:
                e = self.ex(ty, d - 1)
            return [Assign(pl, op, e)]
        if k == "for":
            t = U(self.ch([32, 64]))
            name = self.local_name("i")
            kk = self.r.random()
            if self.opt and kk < 0.7:
                # literal bounds around the expansion limit (16) of the C lowering
                a = self.r.randint(0, 3)
                lo = self.lit(t, a)
                hi = self.lit(t, a + self.wch([(self.r.randint(0, 6), 5),
                                               (self.r.randint(7, 15), 2),
                                               (self.r.randint(16, 18), 2)]))
            elif kk < 0.4:
                lo = self.lit(t, self.r.randint(0, 2))
                hi = self.lit(t, self.r.randint(0, 6))
            elif kk < 0.75:
                lo = self.lit(t, self.r.randint(0, 2)) if self.p_(0.6) else self.small(t, 4, d - 1)
                hi = self.small(t, 7, d - 1)
            else:
                lo = self.ex(t, d - 1)
                hi = Bin(self.ch(["+", "+%"]), copy.deepcopy(lo),
                         self.lit(t, self.r.randint(0, 5)), t)
            self.loop += 1
            self.push()
            self.bind(name, t, "for")
            self.push()
            body = self.stmts(self.r.randint(1, 3), d)
            self.pop()
            self.pop()
            self.loop -= 1
            return [For(name, t, self.p_(0.3), lo, hi, body)]
        if k == "if":
            c = self.ex(BOOL, d)
            t = self.sub_stmts(d)
            e = None
            kk = self.r.random()
            if kk < 0.4:
                e = self.sub_stmts(d)
            elif kk < 0.55:
                e = self.stmt_if_only(d)
            return [IfS(c, t, e)]
        if k == "when":
            arms = [(self.ex(BOOL, d), self.sub_stmts(d)) for _ in range(self.r.randint(1, 3))]
            els = self.sub_stmts(d) if self.p_(0.6) else None
            return [WhenS(arms, els)]
        if k == "call":
            return self.call_stmt(d)
        return []

    def guard_stmt(self, d):
        """`if (x < n) { b[x] ... }`: a buffer access under a comparison of an immutable
        index against a bound near the buffer length, so that Optimize's branch
        refinement (`refine`) decides whether the bounds check stays."""
        xs = [b for b in self.visible() if b.kind in ("val", "param", "for", "ref") and
              is_u(b.ty)]
        bufs = [b for b in self.visible() if b.ty[0] == "arr" and is_scalar(b.ty[1])]
        bufs += [ConstRef(n, t) for n, t, _ in self.p.consts if t[0] == "arr"]
        if not bufs or not (xs or any(f.kind == "for" for f in self.visible())):
            return None
        b = self.ch(bufs)
        name, bty = (b.name, b.ty)
        n, et = bty[2], bty[1]
        pre = []
        fors = [f for f in self.visible() if f.kind == "for"]
        mods = [b for b in xs if b.kind != "for" and mask(b.ty[1]) >= n + 2]
        if mods and self.p_(0.45):
            # `val x = p % (n + 2)`: immutable (Optimize refines only immutable values),
            # and equal to the edge value n on about one call in n + 2, where an
            # off-by-one in the refined interval shows up as a lost bounds trap
            src = self.ch(mods)
            y = self.own_name("x")
            pre = [Let(y, False, self.p_(0.3), src.ty,
                       Bin("%", Var(src.name, src.ty), Lit(src.ty, n + 2, "dec", True),
                           src.ty))]
            self.bind(y, src.ty, "val")
            x = Bind(y, src.ty, "val")
        elif fors and self.p_(0.4):
            # a copy of a sweeping loop variable (Lower keeps it an alias of the counter
            # in a rolled loop; expanded loops make it a constant per iteration)
            f = self.ch(fors)
            y = self.own_name("x")
            init = Var(f.name, f.ty) if self.p_(0.6) else \
                Bin(self.ch(["+", "-%"]), Var(f.name, f.ty), Lit(f.ty, 1, "dec", True), f.ty)
            pre = [Let(y, False, self.p_(0.3), f.ty, init)]
            self.bind(y, f.ty, "val")
            x = Bind(y, f.ty, "val")
        else:
            if not xs:
                return None
            x = self.ch(xs)
        xv = Var(x.name, x.ty)

        def bound():
            return Lit(x.ty, min(mask(x.ty[1]), max(0, n + self.ch([-2, -1, 0, 0, 1]))),
                       "dec", self.p_(0.3))
        cond = Bin(self.ch(CMPS), xv, bound(), BOOL)
        if self.p_(0.3):
            cond = Bin(self.ch(["&&", "||"]), cond, Bin(self.ch(CMPS), copy.copy(xv), bound(),
                                                     BOOL), BOOL)

        def access():
            writable = isinstance(b, Bind) and b.kind in ("var", "mut") and \
                name not in self.frozen and name not in self.excl
            if writable and self.p_(0.5):
                op = None if self.p_(0.5) else \
                    self.ch(["&", "|", "^"] if et == BOOL else ["+%", "^", "|"])
                return [Assign(Place(name, bty, [copy.copy(xv)], et), op, self.ex(et, d - 1))]
            src = Var(name, bty) if isinstance(b, Bind) else b
            y = self.own_name("x")
            self.bind(y, et, "val")
            return [Let(y, False, self.p_(0.3), et, Index(copy.copy(src), copy.copy(xv), et))]
        self.push()
        t = access()
        self.pop()
        e = None
        if self.p_(0.3):
            self.push()
            e = access()
            self.pop()
        return pre + [IfS(cond, t, e)]

    def phi_stmt(self, d):
        """`var v = k; if (c) { v = e } [else { v = e' }]; val y = v op ..`: a variable with
        a known value before a branch that may change it, read after the merge."""
        t = U(self.width())
        v = self.own_name("v")
        out = [Let(v, True, self.p_(0.4), t, self.lit(t))]
        self.bind(v, t, "var")
        pl = Place(v, t, [], t)
        then = [Assign(pl, None, self.ex(t, d - 1))]
        els = None
        kk = self.r.random()
        if kk < 0.4:
            els = [Assign(Place(v, t, [], t), None, self.ex(t, d - 1))]
        elif kk < 0.7:
            then, els = [], then
        out.append(IfS(self.ex(BOOL, d - 1), then, els))
        y = self.own_name("x")
        use = Bin(self.ch(["+%", "^", "-%", ">>"]) , Var(v, t),
                  self.lit(t, self.r.randint(0, min(3, t[1] - 1))), t)
        out.append(Let(y, False, self.p_(0.3), t, use))
        self.bind(y, t, "val")
        return out

    def stmt_if_only(self, d):
        els = self.sub_stmts(d) if self.p_(0.5) else None
        return [IfS(self.ex(BOOL, d), self.sub_stmts(d), els)]

    def sub_stmts(self, d):
        self.push()
        ss = self.stmts(self.r.randint(1, 3), d - 1 if d > 1 else 1)
        self.pop()
        return ss

    def callable_mut(self):
        return [f for f in self.p.funcs.values() if any(m == "&mut" for _, m, _ in f.params)]

    def call_stmt(self, d, bind=None):
        fs = list(self.p.funcs.values())
        if not fs:
            return []
        if bind is not None:
            fs = [f for f in self.callable_mut() if f.ret != UNIT]
            if not fs:
                return []
        f = self.ch(fs)
        roots, plan, pre = set(), [], []
        for pn, m, pt in f.params:
            if m == "&mut":
                cands = [p for p in self.places(pt) if p[0].name not in roots]
                if not cands and self.opt and not self.inl:
                    # declare a buffer of the parameter's type to lend; a name of its
                    # own (local_name may shadow, and may pick the `val` bind's name)
                    name = self.own_name("b")
                    pre.append(Let(name, True, self.p_(0.4), pt, self.ex(pt, d - 1)))
                    self.bind(name, pt, "var")
                    cands = [p for p in self.places(pt) if p[0].name == name and p[1] == 0]
                if not cands:
                    return pre
                b, depth, _ = self.ch(cands)
                roots.add(b.name)
                plan.append((b, depth))
            else:
                plan.append(None)
        saved = self.excl
        self.excl = saved | roots
        args = self.call_args(f, plan, d)
        self.excl = saved
        call = Call(f.name, args, f.ret)
        if bind is not None:
            name, mut = bind
            s = Let(name, mut, self.p_(0.4), f.ret, call)
            self.bind(name, f.ret, "var" if mut else "val")
            return pre + [s]
        return pre + [ExprS(call)]

    # ------------------------------------------------------------ declarations
    def gen_records(self):
        for _ in range(self.wch(self.prof["records"])):
            name = self.gfresh("R")
            fs = []
            used = set()
            for _ in range(self.r.randint(1, 4)):
                fname = self.fresh("f")
                while fname in used or fname in RESERVED:
                    fname = self.fresh("f", nasty=False)
                used.add(fname)
                fs.append((fname, self.any_ty()))
            self.p.records[name] = fs
            self.p.rec_order.append(name)

    def gen_consts(self):
        self.scopes = [{}]
        for _ in range(self.r.randint(0, 4)):
            name = self.gfresh("K")
            if self.p_(0.65):
                t = U(self.width())
                for _ in range(5):
                    e = self.ex_const(t, 2)
                    try:
                        Model(self.p_with_const(name, t, e))
                        break
                    except Trap:
                        e = None
                if e is None:
                    e = self.lit(t)
            else:
                et = self.scalar_ty()
                t = ARR(et, self.r.randint(1, 8))
                e = ArrLit([self.lit(et) for _ in range(t[2])], t)
            self.p.consts.append((name, t, e))

    def p_with_const(self, name, t, e):
        q = Program()
        q.records = self.p.records
        q.consts = self.p.consts + [(name, t, e)]
        return q

    def ex_const(self, t, d):
        cs = [ConstRef(n, ct) for n, ct, _ in self.p.consts if ct == t]
        if d <= 0 or self.p_(0.3):
            return self.ch(cs) if cs and self.p_(0.5) else self.lit(t)
        op = self.ch(["+", "-", "*", "+%", "*%", "&", "|", "^", "/", "%", "<<", ">>"])
        if op in ("<<", ">>"):
            return Bin(op, self.ex_const(t, d - 1), self.lit(t, self.r.randint(0, t[1] - 1)), t)
        return Bin(op, self.ex_const(t, d - 1), self.ex_const(t, d - 1), t)

    def gen_func(self, export):
        name = self.gfresh("e" if export else "h", nasty=not export)
        params = []
        pnames = set()
        for _ in range(self.wch([(0, 1), (1, 3), (2, 4), (3, 3), (4, 1)])):
            pn = self.fresh("p")
            while pn in pnames or pn in self.gnames:
                pn = self.fresh("p", nasty=False)
            pnames.add(pn)
            self.lnames.add(pn)
            if export:
                params.append((pn, "", self.scalar_ty(bool_w=1.5)))
            elif self.opt:
                # by-value aggregates are copied into a stack buffer: not inlined
                m = self.wch([("", 3), ("&", 2), ("&mut", 4)])
                pt = ARR(self.scalar_ty(), self.r.choice([1, 2, 3, 4, 4, 6, 8, 12, 16])) \
                    if m and self.p_(0.75) else self.any_ty() if m else self.scalar_ty()
                params.append((pn, m, pt))
            else:
                m = self.wch([("", 5), ("&", 1.5), ("&mut", 2)])
                params.append((pn, m, self.any_ty()))
        if export:
            ret = UNIT if self.p_(0.08) else self.scalar_ty()
        else:
            ret = UNIT if (any(m == "&mut" for _, m, _ in params) and self.p_(0.5)) \
                else self.any_ty()
        if self.opt and not export and self.p_(0.6):
            ret = UNIT if self.p_(0.4) else self.scalar_ty()
        f = Func(name, params, ret, None, export)
        self.fn = f
        # most opt-profile helpers stay small and free of loops and buffers: inlinable
        self.inl = self.opt and not export and self.p_(0.7)
        self.scopes = [{}]
        for pn, m, pt in params:
            self.bind(pn, pt, {"": "param", "&": "ref", "&mut": "mut"}[m])
        d = self.r.randint(*self.prof["depth"])
        if ret != UNIT and self.p_(0.04 if self.opt else 0.15):
            f.ebody = self.ex(ret, d)
        else:
            self.stmt_budget = self.r.randint(3, 8 if self.inl else 14)
            self.push()
            ss = self.stmts(self.r.randint(1, 6), d, tail=False)
            if ret == UNIT:
                res = None
                if self.p_(0.1):
                    ss.append(Return(None))
            elif self.p_(0.1):
                ss.append(Return(self.ex(ret, d)))
                res = None
            else:
                res = self.ex(ret, d)
            self.pop()
            f.body = Block(ss, res, ret)
        self.fn = None
        self.inl = False
        self.p.funcs[name] = f
        return f

    def gen_args(self, f):
        args = []
        for _, _, t in f.params:
            if t == BOOL:
                args.append(self.p_(0.5))
            else:
                args.append(self.interesting(t[1]))
        return args

    def program(self, ncalls=6):
        self.gen_records()
        self.gen_consts()
        hw = self.prof["helpers"]
        for _ in range(self.wch([(0, 1), (1, 2), (2, 3 * hw), (3, 2 * hw), (4, hw)])):
            self.gen_func(False)
        exports = [self.gen_func(True) for _ in range(self.wch([(1, 2), (2, 3), (3, 2)]))]
        self.p.order = list(self.p.funcs)
        self.r.shuffle(self.p.order)
        calls = []
        for f in exports:
            for _ in range(ncalls):
                calls.append((f.name, self.gen_args(f)))
        return calls


def fmt_arg(v):
    if isinstance(v, bool):
        return "true" if v else "false"
    return str(v)


def model_calls(prog, calls):
    """[(fn, [arg text], expected text)]; raises ModelError if the model cannot run."""
    out = []
    for fn, args in calls:
        m = Model(prog)
        out.append((fn, [fmt_arg(a) for a in args], m.run_export(fn, args)))
    return out


# Names that hit an already-reported, still open bug (tests/fuzz/regressions/OPEN);
# `fuzz.py --avoid-known` leaves them out so that a campaign can look past it. None now:
# the Lean-keyword names of lean_keyword_identifiers are fixed.
KNOWN_BAD_NAMES = []


def generate(seed, ncalls=6, parens="min", avoid=(), profile=None):
    """`profile`: None (by seed among PROFILES) or a name from PROFILE_BY_NAME."""
    if profile == "v2":
        import gen_v2
        src, calls = gen_v2.generate(seed, ncalls)
        return Case(seed, None, src, calls)
    for attempt in range(20):
        g = Gen(seed * 1000 + attempt, profile=profile, avoid=avoid)
        try:
            calls = g.program(ncalls)
            src = emit_program(g.p, parens)
            expected = model_calls(g.p, calls)
        except (ModelError, RecursionError):
            continue
        return Case(seed, g.p, src, expected)
    raise RuntimeError(f"seed {seed}: no program after 20 attempts")


if __name__ == "__main__":
    import sys
    c = generate(int(sys.argv[1]) if len(sys.argv) > 1 else 0,
                 profile=sys.argv[2] if len(sys.argv) > 2 else None)
    print(c.src)
    for fn, args, want in c.calls:
        print(f"// >>> {fn} {' '.join(args)}\n//     {want}")
