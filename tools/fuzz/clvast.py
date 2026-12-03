"""Typed AST for generated Clever v0 programs, its printer, and an independent model.

The fuzzer builds programs as trees of the classes below. Each tree can be

* printed as `.clvr` source (`emit_program`), with unsuffixed integer literals only where
  Clever's elaborator types them from context (`fix_literals` decides which literal needs
  a suffix, following the rules documented in `Clever/Core/Elab.lean`), and
* evaluated by `Model`, a direct big-step evaluator written from the semantics of the base language (docs/book/08-v01-reference.md)
  and `Clever/Core/Core.lean` (*Evaluation order*). It shares no code with the compiler, so
  it is an independent check of the reference interpreter as well as of the backends.

Types are tuples: ("bool",), ("u", w), ("unit",), ("arr", elem, n), ("rec", name).
Values: Python bool / int, tuples for arrays, ("rec", name, fields) for records. Values are
immutable: element assignment builds a new tuple, which gives value semantics for free.
"""

BOOL = ("bool",)
UNIT = ("unit",)


def U(w):
    return ("u", w)


def ARR(t, n):
    return ("arr", t, n)


def REC(n):
    return ("rec", n)


WIDTHS = (8, 16, 32, 64, 128)


def is_u(t):
    return t[0] == "u"


def is_scalar(t):
    return t[0] in ("u", "bool")


def tystr(t):
    k = t[0]
    if k == "bool":
        return "Bool"
    if k == "u":
        return f"U{t[1]}"
    if k == "unit":
        return "Unit"
    if k == "arr":
        return f"Array<{tystr(t[1])}, {t[2]}>"
    return t[1]


def mask(w):
    return (1 << w) - 1


class Trap(Exception):
    def __init__(self, reason):
        super().__init__(reason)
        self.reason = reason


class ModelError(Exception):
    """The program is outside what the model supports (or ill-formed): not a test."""


class Ret(Exception):
    def __init__(self, v):
        self.v = v


OVF, DIV0, OOB, SHIFT = "overflow", "division by zero", "index out of bounds", \
    "shift amount out of range"

# ---------------------------------------------------------------- expressions


class Node:
    __slots__ = ()

    def kids(self):
        return []


class Lit(Node):
    """Integer literal; `sfx` = print the u-suffix; `fmt` in dec / hex / us (underscores)."""
    __slots__ = ("ty", "v", "fmt", "sfx")

    def __init__(self, ty, v, fmt="dec", sfx=False):
        self.ty, self.v, self.fmt, self.sfx = ty, v, fmt, sfx


class BLit(Node):
    __slots__ = ("v",)
    ty = BOOL

    def __init__(self, v):
        self.v = v


class Var(Node):
    __slots__ = ("name", "ty")

    def __init__(self, name, ty):
        self.name, self.ty = name, ty


class ConstRef(Node):
    __slots__ = ("name", "ty")

    def __init__(self, name, ty):
        self.name, self.ty = name, ty


class Un(Node):
    __slots__ = ("op", "a", "ty")

    def __init__(self, op, a, ty):
        self.op, self.a, self.ty = op, a, ty

    def kids(self):
        return [self.a]


ARITH = ("+", "-", "*", "+%", "-%", "*%", "/", "%", "&", "|", "^")
SHIFTS = ("<<", ">>")
CMPS = ("==", "!=", "<", "<=", ">", ">=")
LOGIC = ("&&", "||")
PREC = {"*": 10, "/": 10, "%": 10, "*%": 10, "+": 9, "-": 9, "+%": 9, "-%": 9,
        "<<": 8, ">>": 8, "&": 7, "^": 6, "|": 5, "<": 4, "<=": 4, ">": 4, ">=": 4,
        "==": 3, "!=": 3, "&&": 2, "||": 1}


class Bin(Node):
    __slots__ = ("op", "a", "b", "ty")

    def __init__(self, op, a, b, ty):
        self.op, self.a, self.b, self.ty = op, a, b, ty

    def kids(self):
        return [self.a, self.b]


class Cast(Node):
    """`a.toUN()` (kind "to": zero-extend or Bool -> int) / `a.truncUN()` ("trunc")."""
    __slots__ = ("kind", "a", "ty")

    def __init__(self, kind, a, ty):
        self.kind, self.a, self.ty = kind, a, ty

    def kids(self):
        return [self.a]


class Intr(Node):
    __slots__ = ("name", "a", "b", "ty")

    def __init__(self, name, a, b, ty):
        self.name, self.a, self.b, self.ty = name, a, b, ty

    def kids(self):
        return [self.a, self.b]


class Index(Node):
    __slots__ = ("a", "i", "ty")

    def __init__(self, a, i, ty):
        self.a, self.i, self.ty = a, i, ty

    def kids(self):
        return [self.a, self.i]


class Field(Node):
    __slots__ = ("r", "f", "ty")

    def __init__(self, r, f, ty):
        self.r, self.f, self.ty = r, f, ty

    def kids(self):
        return [self.r]


class RecLit(Node):
    """`R(a, b)` (positional, fields in declaration order) or `R(f2 = b, f1 = a)` (named,
    `fields` in the printed order; evaluation follows the printed order)."""
    __slots__ = ("name", "fields", "named", "ty")

    def __init__(self, name, fields, named):
        self.name, self.fields, self.named, self.ty = name, fields, named, REC(name)

    def kids(self):
        return [e for _, e in self.fields]


class Copy(Node):
    __slots__ = ("r", "ups", "ty")

    def __init__(self, r, ups):
        self.r, self.ups, self.ty = r, ups, r.ty

    def kids(self):
        return [self.r] + [e for _, e in self.ups]


class ArrLit(Node):
    __slots__ = ("es", "ty")

    def __init__(self, es, ty):
        self.es, self.ty = es, ty

    def kids(self):
        return list(self.es)


class ArrRep(Node):
    __slots__ = ("e", "n", "ty")

    def __init__(self, e, n, ty):
        self.e, self.n, self.ty = e, n, ty

    def kids(self):
        return [self.e]


class Block(Node):
    """`{ stmts; res }` used as an `if` / `when` branch (res is None in statement form)."""
    __slots__ = ("stmts", "res", "ty")

    def __init__(self, stmts, res, ty):
        self.stmts, self.res, self.ty = stmts, res, ty

    def kids(self):
        return [self.res] if self.res is not None else []


class If(Node):
    __slots__ = ("c", "t", "e", "ty")

    def __init__(self, c, t, e, ty):
        self.c, self.t, self.e, self.ty = c, t, e, ty

    def kids(self):
        return [self.c, self.t, self.e]


class When(Node):
    __slots__ = ("arms", "els", "ty")

    def __init__(self, arms, els, ty):
        self.arms, self.els, self.ty = arms, els, ty

    def kids(self):
        out = []
        for c, b in self.arms:
            out += [c, b]
        return out + [self.els]


class Call(Node):
    """`args[i]` is an expression, or a `Place` for a `&mut` parameter."""
    __slots__ = ("f", "args", "ty")

    def __init__(self, f, args, ty):
        self.f, self.args, self.ty = f, args, ty

    def kids(self):
        return [a for a in self.args if not isinstance(a, Place)]


# ---------------------------------------------------------------- places / statements


class Place:
    """root variable + index chain (fields of records are immutable in v0)."""
    __slots__ = ("root", "idx", "ty", "rty")

    def __init__(self, root, rty, idx, ty):
        self.root, self.rty, self.idx, self.ty = root, rty, idx, ty


class Let:
    __slots__ = ("name", "mut", "annot", "ty", "e")

    def __init__(self, name, mut, annot, ty, e):
        self.name, self.mut, self.annot, self.ty, self.e = name, mut, annot, ty, e


class Assign:
    __slots__ = ("p", "op", "e")

    def __init__(self, p, op, e):
        self.p, self.op, self.e = p, op, e


class For:
    __slots__ = ("name", "ty", "annot", "lo", "hi", "body")

    def __init__(self, name, ty, annot, lo, hi, body):
        self.name, self.ty, self.annot, self.lo, self.hi, self.body = name, ty, annot, lo, hi, body


class IfS:
    __slots__ = ("c", "t", "e")  # e: None, list of stmts, or [IfS] printed as `else if`

    def __init__(self, c, t, e):
        self.c, self.t, self.e = c, t, e


class WhenS:
    __slots__ = ("arms", "els")

    def __init__(self, arms, els):
        self.arms, self.els = arms, els


class Return:
    __slots__ = ("e",)

    def __init__(self, e):
        self.e = e


class ExprS:
    __slots__ = ("e",)

    def __init__(self, e):
        self.e = e


class Func:
    __slots__ = ("name", "params", "ret", "body", "export", "ebody")

    def __init__(self, name, params, ret, body, export, ebody=None):
        # params: [(name, mode, ty)], mode in "", "&", "&mut"
        self.name, self.params, self.ret, self.body, self.export = name, params, ret, body, export
        self.ebody = ebody  # an expression body (`= e`) instead of `body`

    @property
    def scalar_sig(self):
        return all(m == "" and is_scalar(t) for _, m, t in self.params) and \
            (is_scalar(self.ret) or self.ret == UNIT)


class Program:
    def __init__(self):
        self.records = {}   # name -> [(field, ty)]
        self.rec_order = []
        self.consts = []    # [(name, ty, expr)]
        self.funcs = {}     # name -> Func
        self.order = []     # print order of functions


# ---------------------------------------------------------------- literal context

def needs(e):
    """Elab's `needsContext` on the printed form of `e`."""
    if isinstance(e, Lit):
        return not e.sfx
    if isinstance(e, Un) and e.op in ("-", "~"):
        return needs(e.a)
    if isinstance(e, Bin):
        if e.op in SHIFTS:
            return needs(e.a)
        if e.op in CMPS or e.op in LOGIC:
            return False
        return needs(e.a) and needs(e.b)
    if isinstance(e, If):
        return needs(e.t) and needs(e.e)
    if isinstance(e, Block):
        return e.res is not None and needs(e.res)
    if isinstance(e, When):
        return all(needs(b) for _, b in e.arms) and needs(e.els)
    return False


def force(e):
    """Make `e` self-typed by suffixing the literal(s) its type would come from."""
    if isinstance(e, Lit):
        e.sfx = True
    elif isinstance(e, Un):
        force(e.a)
    elif isinstance(e, Bin):
        force(e.a)
    elif isinstance(e, If):
        force(e.t)
    elif isinstance(e, Block):
        force(e.res)
    elif isinstance(e, When):
        force(e.arms[0][1])


def diverges(b):
    """Elab's `divE` (Clever/Core/Elab.lean): every path executes a `return`. A block
    diverges if it has no result or any statement of it diverges (the tail is dead)."""
    return div_e(b)


def div_e(e):
    if e is None:
        return False
    if isinstance(e, Block):
        return e.res is None or any(div_s(s) for s in e.stmts) or div_e(e.res)
    if isinstance(e, (Un, Cast)):
        return div_e(e.a)
    if isinstance(e, Bin):
        return div_e(e.a) or (e.op not in ("&&", "||") and div_e(e.b))
    if isinstance(e, Intr):
        return div_e(e.a) or div_e(e.b)
    if isinstance(e, Call):
        return any(div_arg(a) for a in e.args)
    if isinstance(e, Field):
        return div_e(e.r)
    if isinstance(e, Index):
        return div_e(e.a) or div_e(e.i)
    if isinstance(e, RecLit):
        return any(div_e(x) for _, x in e.fields)
    if isinstance(e, Copy):
        return div_e(e.r) or any(div_e(x) for _, x in e.ups)
    if isinstance(e, ArrLit):
        return any(div_e(x) for x in e.es)
    if isinstance(e, ArrRep):
        return div_e(e.e)
    if isinstance(e, If):
        return div_e(e.c) or (div_e(e.t) and div_e(e.e))
    if isinstance(e, When):
        return div_arms([(c, b) for c, b in e.arms], lambda: div_e(e.els))
    return False


def div_arms(arms, els):
    """`when` arms as Core's nested `ite`: c1 diverges, or b1 and the rest do."""
    if not arms:
        return els()
    (c, b), rest = arms[0], arms[1:]
    return div_e(c) or (div_b(b) and div_arms(rest, els))


def div_b(b):
    """A statement-list branch (list) or an expression branch."""
    if isinstance(b, list):
        return any(div_s(s) for s in b)
    return div_e(b)


def div_arg(a):
    if isinstance(a, Place):
        return any(div_e(i) for i in a.idx)
    return div_e(a)


def div_s(s):
    if isinstance(s, Return):
        return True
    if isinstance(s, Let):
        return div_e(s.e)
    if isinstance(s, Assign):
        return any(div_e(i) for i in s.p.idx) or div_e(s.e)
    if isinstance(s, For):
        return div_e(s.lo) or div_e(s.hi)
    if isinstance(s, IfS):
        return div_e(s.c) or (s.e is not None and div_b(s.t) and div_b(s.e))
    if isinstance(s, WhenS):
        return div_arms(s.arms, lambda: s.els is not None and div_b(s.els))
    if isinstance(s, ExprS):
        return div_e(s.e)
    return False


def half(t):
    return U(t[1] // 2)


class LitFixer:
    """Decide which literals need a suffix, mirroring Elab's expected-type propagation."""

    def __init__(self, prog):
        self.prog = prog

    def e(self, e, exp):
        if needs(e) and exp != e.ty:
            force(e)
        E = e.ty if exp == e.ty else None
        if isinstance(e, (Lit, BLit, Var, ConstRef)):
            return
        if isinstance(e, Un):
            self.e(e.a, BOOL if e.op == "!" else E)
        elif isinstance(e, Bin):
            if e.op in LOGIC:
                self.e(e.a, BOOL)
                self.e(e.b, BOOL)
            elif e.op in SHIFTS:
                self.e(e.a, E)
                self.amount(e.b, e.a.ty)
            else:
                self.pair(e.a, e.b, E if e.op not in CMPS else None)
        elif isinstance(e, Cast):
            if e.kind == "to" and needs(e.a):
                self.e(e.a, e.ty)
            else:
                self.e(e.a, None)
        elif isinstance(e, Intr):
            if e.name == "mulHi":
                self.pair(e.a, e.b, E)
            elif e.name == "mulWide":
                self.pair(e.a, e.b, half(e.ty) if E else None)
            else:
                self.e(e.a, E)
                self.amount(e.b, e.a.ty)
        elif isinstance(e, Index):
            self.e(e.a, None)
            self.e(e.i, U(64) if needs(e.i) else None)
        elif isinstance(e, Field):
            self.e(e.r, None)
        elif isinstance(e, RecLit):
            ft = dict(self.prog.records[e.name])
            for f, x in e.fields:
                self.e(x, ft[f])
        elif isinstance(e, Copy):
            self.e(e.r, None)
            ft = dict(self.prog.records[e.r.ty[1]])
            for f, x in e.ups:
                self.e(x, ft[f])
        elif isinstance(e, ArrLit):
            self.branches(e.es, e.ty[1], e.ty[1] if E else None)
        elif isinstance(e, ArrRep):
            self.e(e.e, e.ty[1] if E else None)
        elif isinstance(e, (If, When)):
            if isinstance(e, If):
                self.e(e.c, BOOL)
                bs = [e.t, e.e]
            else:
                for c, _ in e.arms:
                    self.e(c, BOOL)
                bs = [b for _, b in e.arms] + [e.els]
            self.branches(bs, e.ty, E)
        elif isinstance(e, Block):
            self.stmts(e.stmts)
            if e.res is not None:
                self.e(e.res, E)
        elif isinstance(e, Call):
            f = self.prog.funcs[e.f]
            for (_, m, t), a in zip(f.params, e.args):
                if isinstance(a, Place):
                    self.place(a)
                else:
                    self.e(a, t)
        else:
            raise TypeError(type(e))

    def branches(self, bs, ty, E):
        """Elab's `elabBranches`: with an expected type every branch gets it; without one,
        the branches that do not need context go first, and the first of them that does
        not diverge fixes the type for the rest."""
        if E is not None:
            for b in bs:
                self.e(b, E)
            return
        order = [b for b in bs if not needs(b)] + [b for b in bs if needs(b)]
        known = None
        for b in order:
            if known is None and needs(b):
                force(b)
            self.e(b, known)
            if known is None and not diverges(b):
                known = ty

    def pair(self, a, b, E):
        if E is not None:
            self.e(a, E)
            self.e(b, E)
        elif needs(a) and not needs(b):
            self.e(b, None)
            self.e(a, b.ty)
        else:
            self.e(a, None)
            self.e(b, a.ty)

    def amount(self, k, vt):
        if needs(k):
            self.e(k, vt)
        else:
            self.e(k, None)

    def place(self, p):
        for i in p.idx:
            self.e(i, U(64) if needs(i) else None)

    def stmts(self, ss, ret=None):
        for s in ss:
            self.s(s, ret)

    def s(self, s, ret):
        if isinstance(s, Let):
            self.e(s.e, s.ty if s.annot else None)
        elif isinstance(s, Assign):
            self.place(s.p)
            if s.op in ("<<", ">>"):
                self.amount(s.e, s.p.ty)
            else:
                self.e(s.e, s.p.ty)
        elif isinstance(s, For):
            if s.annot:
                self.e(s.lo, s.ty)
                self.e(s.hi, s.ty)
            else:
                if needs(s.lo) and needs(s.hi) and s.ty != U(64):
                    force(s.lo)
                if needs(s.lo) and needs(s.hi):
                    self.e(s.lo, U(64))
                    self.e(s.hi, U(64))
                else:
                    self.pair(s.lo, s.hi, None)
            self.stmts(s.body, ret)
        elif isinstance(s, IfS):
            self.e(s.c, BOOL)
            self.stmts(s.t, ret)
            if s.e is not None:
                self.stmts(s.e, ret)
        elif isinstance(s, WhenS):
            for c, b in s.arms:
                self.e(c, BOOL)
                self.stmts(b, ret)
            if s.els is not None:
                self.stmts(s.els, ret)
        elif isinstance(s, Return):
            if s.e is not None:
                self.e(s.e, self.ret)
        elif isinstance(s, ExprS):
            self.e(s.e, None)
        else:
            raise TypeError(type(s))

    def func(self, f):
        self.ret = f.ret
        if f.ebody is not None:
            self.e(f.ebody, f.ret)
        else:
            self.stmts(f.body.stmts)
            if f.body.res is not None:
                self.e(f.body.res, f.ret)

    def program(self):
        for n, t, e in self.prog.consts:
            self.e(e, t)
        for f in self.prog.funcs.values():
            self.func(f)


def fix_literals(prog):
    LitFixer(prog).program()


# ---------------------------------------------------------------- printer


def lit_text(e):
    v = e.v
    if e.fmt == "hex":
        s = hex(v)
    elif e.fmt == "us" and v >= 1000:
        s = f"{v:_}"
    elif e.fmt == "hexus" and v >= 0x10000:
        h = f"{v:x}"
        parts = []
        while h:
            parts.insert(0, h[-4:])
            h = h[:-4]
        s = "0x" + "_".join(parts)
    else:
        s = str(v)
    if e.sfx:
        s += f"u{e.ty[1]}"
    return s


ATOMS = (Lit, BLit, Var, ConstRef, Call, Index, Field, RecLit, Copy, ArrLit, ArrRep, Intr)


class Printer:
    def __init__(self, prog, parens="min"):
        self.prog = prog
        self.parens = parens  # "min": precedence-minimal (plus some extra), "all"

    def x(self, e, ind):
        """Print expression `e` (an atom or a full expression)."""
        if isinstance(e, Lit):
            return lit_text(e)
        if isinstance(e, BLit):
            return "true" if e.v else "false"
        if isinstance(e, (Var, ConstRef)):
            return e.name
        if isinstance(e, Un):
            return e.op + self.atom(e.a, ind)
        if isinstance(e, Bin):
            p = PREC[e.op]
            return f"{self.sub(e.a, p, False, ind)} {e.op} {self.sub(e.b, p, True, ind)}"
        if isinstance(e, Cast):
            return f"{self.atom(e.a, ind)}.{e.kind}U{e.ty[1]}()" if is_u(e.ty) else "?"
        if isinstance(e, Intr):
            return f"{e.name}({self.x(e.a, ind)}, {self.x(e.b, ind)})"
        if isinstance(e, Index):
            return f"{self.atom(e.a, ind)}[{self.x(e.i, ind)}]"
        if isinstance(e, Field):
            return f"{self.atom(e.r, ind)}.{e.f}"
        if isinstance(e, RecLit):
            if e.named:
                fs = ", ".join(f"{f} = {self.x(x, ind)}" for f, x in e.fields)
            else:
                fs = ", ".join(self.x(x, ind) for _, x in e.fields)
            return f"{e.name}({fs})"
        if isinstance(e, Copy):
            fs = ", ".join(f"{f} = {self.x(x, ind)}" for f, x in e.ups)
            return f"{self.atom(e.r, ind)}.copy({fs})"
        if isinstance(e, ArrLit):
            return "[" + ", ".join(self.x(x, ind) for x in e.es) + "]"
        if isinstance(e, ArrRep):
            return f"[{self.x(e.e, ind)}; {e.n}]"
        if isinstance(e, If):
            return (f"if ({self.x(e.c, ind)}) {self.block(e.t, ind)} else "
                    f"{self.block(e.e, ind)}")
        if isinstance(e, When):
            pad = "  " * (ind + 1)
            arms = "".join(f"{pad}{self.x(c, ind + 1)} -> {self.arm(b, ind + 1)}\n"
                           for c, b in e.arms)
            arms += f"{pad}else -> {self.arm(e.els, ind + 1)}\n"
            return "when {\n" + arms + "  " * ind + "}"
        if isinstance(e, Block):
            return self.block(e, ind)
        if isinstance(e, Call):
            return f"{e.f}(" + ", ".join(self.arg(a, ind) for a in e.args) + ")"
        raise TypeError(type(e))

    def arg(self, a, ind):
        return self.placetext(a, ind) if isinstance(a, Place) else self.x(a, ind)

    def placetext(self, p, ind):
        return p.root + "".join(f"[{self.x(i, ind)}]" for i in p.idx)

    def atom(self, e, ind):
        s = self.x(e, ind)
        if isinstance(e, ATOMS):
            return s
        return f"({s})"

    def sub(self, e, p, right, ind):
        s = self.x(e, ind)
        if isinstance(e, Bin):
            cp = PREC[e.op]
            if self.parens == "all" or cp < p or (right and cp <= p) or \
                    (cp in (3, 4) and p in (3, 4)):
                return f"({s})"
            return s
        if isinstance(e, (If, When, Block)):
            return f"({s})"
        return s

    def block(self, b, ind):
        pad = "  " * (ind + 1)
        lines = [self.stmt(s, ind + 1) for s in b.stmts]
        if b.res is not None:
            lines.append(pad + self.x(b.res, ind + 1))
        if not lines:
            return "{ }"
        if len(lines) == 1 and "\n" not in lines[0] and len(lines[0]) < 70:
            return "{ " + lines[0].strip() + " }"
        return "{\n" + "\n".join(lines) + "\n" + "  " * ind + "}"

    def arm(self, b, ind):
        if not b.stmts and b.res is not None and not isinstance(b.res, (If, When)):
            return self.x(b.res, ind)
        return self.block(b, ind)

    def stmts(self, ss, ind):
        pad = "  " * ind
        lines = [self.stmt(s, ind) for s in ss]
        return "{\n" + "\n".join(lines) + ("\n" if lines else "") + "  " * (ind - 1) + "}" \
            if lines else "{ }"

    def stmt(self, s, ind):
        pad = "  " * ind
        if isinstance(s, Let):
            kw = "var" if s.mut else "val"
            an = f": {tystr(s.ty)}" if s.annot else ""
            return f"{pad}{kw} {s.name}{an} = {self.x(s.e, ind)}"
        if isinstance(s, Assign):
            op = (s.op or "") + "="
            return f"{pad}{self.placetext(s.p, ind)} {op} {self.x(s.e, ind)}"
        if isinstance(s, For):
            an = f": {tystr(s.ty)}" if s.annot else ""
            return (f"{pad}for ({s.name}{an} in {self.x(s.lo, ind)} until "
                    f"{self.x(s.hi, ind)}) {self.stmts(s.body, ind + 1)}")
        if isinstance(s, IfS):
            out = f"{pad}if ({self.x(s.c, ind)}) {self.stmts(s.t, ind + 1)}"
            if s.e is not None:
                if len(s.e) == 1 and isinstance(s.e[0], IfS):
                    out += " else " + self.stmt(s.e[0], ind).lstrip()
                else:
                    out += " else " + self.stmts(s.e, ind + 1)
            return out
        if isinstance(s, WhenS):
            p2 = "  " * (ind + 1)
            arms = "".join(f"{p2}{self.x(c, ind + 1)} -> {self.stmts(b, ind + 2)}\n"
                           for c, b in s.arms)
            if s.els is not None:
                arms += f"{p2}else -> {self.stmts(s.els, ind + 2)}\n"
            return f"{pad}when {{\n{arms}{pad}}}"
        if isinstance(s, Return):
            return f"{pad}return" + ("" if s.e is None else " " + self.x(s.e, ind))
        if isinstance(s, ExprS):
            return pad + self.x(s.e, ind)
        raise TypeError(type(s))

    def func(self, f):
        ps = ", ".join(f"{n}: {m + ' ' if m else ''}{tystr(t)}" for n, m, t in f.params)
        head = ("export " if f.export else "") + f"fun {f.name}({ps})"
        if f.ret != UNIT:
            head += f": {tystr(f.ret)}"
        if f.ebody is not None:
            return f"{head} = {self.x(f.ebody, 0)}\n"
        lines = [self.stmt(s, 1) for s in f.body.stmts]
        if f.body.res is not None:
            lines.append("  " + self.x(f.body.res, 1))
        return head + " {\n" + "\n".join(lines) + ("\n" if lines else "") + "}\n"

    def program(self):
        out = ["// generated by tools/fuzz (clvfuzz)\n"]
        for r in self.prog.rec_order:
            fs = ", ".join(f"val {f}: {tystr(t)}" for f, t in self.prog.records[r])
            out.append(f"data {r}({fs})\n")
        for n, t, e in self.prog.consts:
            out.append(f"const {n}: {tystr(t)} = {self.x(e, 0)}\n")
        for n in self.prog.order:
            out.append(self.func(self.prog.funcs[n]))
        return "\n".join(out)


def emit_program(prog, parens="min"):
    fix_literals(prog)
    return Printer(prog, parens).program()


# ---------------------------------------------------------------- model


def render(v):
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, int):
        return str(v)
    if v == ():
        return "[]"
    if isinstance(v, tuple) and len(v) == 3 and v[0] == "rec":
        return f"{v[1]}(" + ", ".join(render(x) for x in v[2]) + ")"
    if v is None:
        return "()"
    return "[" + ", ".join(render(x) for x in v) + "]"


def rotl(w, x, k):
    k %= w
    return ((x << k) | (x >> (w - k))) & mask(w) if k else x


def binop(op, a, b, t):
    """Apply a non-short-circuit binary operator (operands already evaluated)."""
    if t == BOOL or isinstance(a, bool):
        if op == "&":
            return a and b
        if op == "|":
            return a or b
        if op == "^":
            return a != b
        if op == "==":
            return a == b
        if op == "!=":
            return a != b
        raise ModelError(f"bool op {op}")
    w = t[1]
    m = mask(w)
    if op == "+":
        r = a + b
        if r > m:
            raise Trap(OVF)
        return r
    if op == "-":
        if b > a:
            raise Trap(OVF)
        return a - b
    if op == "*":
        r = a * b
        if r > m:
            raise Trap(OVF)
        return r
    if op == "+%":
        return (a + b) & m
    if op == "-%":
        return (a - b) & m
    if op == "*%":
        return (a * b) & m
    if op in ("/", "%"):
        if b == 0:
            raise Trap(DIV0)
        return a // b if op == "/" else a % b
    if op == "&":
        return a & b
    if op == "|":
        return a | b
    if op == "^":
        return a ^ b
    if op in ("<<", ">>"):
        if b >= w:
            raise Trap(SHIFT)
        return (a << b) & m if op == "<<" else a >> b
    if op == "==":
        return a == b
    if op == "!=":
        return a != b
    if op == "<":
        return a < b
    if op == "<=":
        return a <= b
    if op == ">":
        return a > b
    if op == ">=":
        return a >= b
    raise ModelError(op)


class Model:
    """Big-step evaluator. Environments are lists of dicts (innermost last)."""

    def __init__(self, prog, fuel=2_000_000):
        self.prog = prog
        self.fuel = fuel
        self.consts = {}
        for n, t, e in prog.consts:
            self.consts[n] = self.ev(e, [{}])

    def tick(self):
        self.fuel -= 1
        if self.fuel < 0:
            raise ModelError("model out of fuel")

    # -- environment
    def lookup(self, env, n):
        for sc in reversed(env):
            if n in sc:
                return sc[n]
        if n in self.consts:
            return self.consts[n]
        raise ModelError(f"unbound {n}")

    def setvar(self, env, n, v):
        for sc in reversed(env):
            if n in sc:
                sc[n] = v
                return
        raise ModelError(f"assign to unbound {n}")

    # -- places
    def ploc(self, p, env):
        idx = []
        t = p.rty
        for ie in p.idx:
            i = self.ev(ie, env)
            if i >= t[2]:
                raise Trap(OOB)
            idx.append(i)
            t = t[1]
        return (p.root, idx)

    def pread(self, loc, env):
        v = self.lookup(env, loc[0])
        for i in loc[1]:
            v = v[i]
        return v

    def pwrite(self, loc, env, nv):
        root, idx = loc

        def upd(v, idx):
            if not idx:
                return nv
            i = idx[0]
            return v[:i] + (upd(v[i], idx[1:]),) + v[i + 1:]
        self.setvar(env, root, upd(self.lookup(env, root), idx))

    # -- expressions
    def ev(self, e, env):
        self.tick()
        if isinstance(e, Lit):
            return e.v
        if isinstance(e, BLit):
            return e.v
        if isinstance(e, Var):
            return self.lookup(env, e.name)
        if isinstance(e, ConstRef):
            return self.consts[e.name]
        if isinstance(e, Un):
            a = self.ev(e.a, env)
            if e.op == "!":
                return not a
            if e.op == "~":
                return mask(e.ty[1]) ^ a
            if a != 0:
                raise Trap(OVF)
            return 0
        if isinstance(e, Bin):
            if e.op == "&&":
                return self.ev(e.a, env) and self.ev(e.b, env)
            if e.op == "||":
                return self.ev(e.a, env) or self.ev(e.b, env)
            a = self.ev(e.a, env)
            b = self.ev(e.b, env)
            return binop(e.op, a, b, e.a.ty)
        if isinstance(e, Cast):
            a = self.ev(e.a, env)
            if isinstance(a, bool):
                return int(a)
            return a & mask(e.ty[1])
        if isinstance(e, Intr):
            a = self.ev(e.a, env)
            b = self.ev(e.b, env)
            w = e.a.ty[1]
            if e.name == "mulHi":
                return (a * b) >> w
            if e.name == "mulWide":
                return a * b
            if e.name == "rotl":
                return rotl(w, a, b)
            if e.name == "rotr":
                return rotl(w, a, (w - b % w) % w)
            raise ModelError(e.name)
        if isinstance(e, Index):
            a = self.ev(e.a, env)
            i = self.ev(e.i, env)
            if i >= len(a):
                raise Trap(OOB)
            return a[i]
        if isinstance(e, Field):
            r = self.ev(e.r, env)
            names = [f for f, _ in self.prog.records[r[1]]]
            return r[2][names.index(e.f)]
        if isinstance(e, RecLit):
            names = [f for f, _ in self.prog.records[e.name]]
            vals = {}
            for f, x in e.fields:
                vals[f] = self.ev(x, env)
            return ("rec", e.name, tuple(vals[f] for f in names))
        if isinstance(e, Copy):
            r = self.ev(e.r, env)
            names = [f for f, _ in self.prog.records[r[1]]]
            fs = list(r[2])
            for f, x in e.ups:
                fs[names.index(f)] = self.ev(x, env)
            return ("rec", r[1], tuple(fs))
        if isinstance(e, ArrLit):
            return tuple(self.ev(x, env) for x in e.es)
        if isinstance(e, ArrRep):
            v = self.ev(e.e, env)
            return (v,) * e.n
        if isinstance(e, If):
            c = self.ev(e.c, env)
            return self.ev(e.t if c else e.e, env)
        if isinstance(e, When):
            for c, b in e.arms:
                if self.ev(c, env):
                    return self.ev(b, env)
            return self.ev(e.els, env)
        if isinstance(e, Block):
            env2 = env + [{}]
            self.run(e.stmts, env2)
            return None if e.res is None else self.ev(e.res, env2)
        if isinstance(e, Call):
            return self.call_expr(e, env)
        raise ModelError(type(e))

    def call_expr(self, e, env):
        f = self.prog.funcs[e.f]
        vals, locs = [], []
        for (_, m, t), a in zip(f.params, e.args):
            if isinstance(a, Place):
                loc = self.ploc(a, env)
                locs.append(loc)
                vals.append(self.pread(loc, env))
            else:
                vals.append(self.ev(a, env))
        r, outs = self.call(f, vals)
        for loc, v in zip(locs, outs):
            self.pwrite(loc, env, v)
        return r

    def call(self, f, vals):
        """Returns (result, final values of the &mut parameters)."""
        sc = {n: v for (n, _, _), v in zip(f.params, vals)}
        env = [sc]
        try:
            if f.ebody is not None:
                r = self.ev(f.ebody, env)
            else:
                self.run(f.body.stmts, env)
                r = None if f.body.res is None else self.ev(f.body.res, env)
        except Ret as rr:
            r = rr.v
        return r, [sc[n] for n, m, _ in f.params if m == "&mut"]

    # -- statements
    def run(self, ss, env):
        for s in ss:
            self.st(s, env)

    def st(self, s, env):
        self.tick()
        if isinstance(s, Let):
            env[-1][s.name] = self.ev(s.e, env)
        elif isinstance(s, Assign):
            loc = self.ploc(s.p, env)
            if s.op is None:
                self.pwrite(loc, env, self.ev(s.e, env))
            else:
                cur = self.pread(loc, env)
                v = self.ev(s.e, env)
                self.pwrite(loc, env, binop(s.op, cur, v, s.p.ty))
        elif isinstance(s, For):
            lo = self.ev(s.lo, env)
            hi = self.ev(s.hi, env)
            for i in range(lo, hi):
                self.tick()
                self.run(s.body, env + [{s.name: i}, {}])
        elif isinstance(s, IfS):
            if self.ev(s.c, env):
                self.run(s.t, env + [{}])
            elif s.e is not None:
                self.run(s.e, env + [{}])
        elif isinstance(s, WhenS):
            for c, b in s.arms:
                if self.ev(c, env):
                    self.run(b, env + [{}])
                    return
            if s.els is not None:
                self.run(s.els, env + [{}])
        elif isinstance(s, Return):
            raise Ret(None if s.e is None else self.ev(s.e, env))
        elif isinstance(s, ExprS):
            self.ev(s.e, env)
        else:
            raise ModelError(type(s))

    def run_export(self, fname, args):
        """`clever run`-style rendering of one call: value text or `trap: reason`."""
        try:
            r, _ = self.call(self.prog.funcs[fname], args)
        except Trap as t:
            return f"trap: {t.reason}"
        return render(r)
