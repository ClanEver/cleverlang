#!/usr/bin/env python3
"""clever-torture program generator: deterministic, seed-driven, type- and ownership-valid
`.clvr` programs aimed at the heap / ownership / control-flow corners of the compiler.

    python3 tools/torture/gen.py SEED [--profile P] [-o out.clvr]

Every program has 1-4 `export fun eK(...)` entry points whose parameters are scalars and
whose result is a U64 checksum: `h` starts at the FNV-1a offset basis and every computed
value (scalars of every width, lengths and contents of heap values, the variant a `when`
took, loop trip counts) is mixed into it, so a miscompilation anywhere changes the result.
The calls to run are written next to the program (`generate(seed)` returns them).

The generator keeps a typed environment: scalar variables (with their type and
mutability) and heap variables (Bytes, Buf<U64>, String, a record holding Bytes + String,
an enum with heap payloads, `Bytes?`, `Buf<P>`, `Map<U64, U64>`, a recursive list) with
their ownership state. A heap variable is moved at most once; a move inside a branch or a
loop body ends the variable for the rest of the enclosing scope, and an outer variable is
never moved inside a loop unless the same statement reassigns it.

Termination: `for` loops have bounds reduced modulo a small constant, `while` loops carry
an explicit `fuel` measure decremented first thing in the body, recursion takes a fuel
parameter.

Traps are allowed and intended (checked arithmetic, `checkedT`, out-of-range indices,
`!!`, division by zero on rare paths): every backend must trap on exactly the same calls.
Most operations are guarded so that most calls run to the end.
"""
import argparse
import random
import sys

# 1: the first sweep (scalars, heap kinds, control flow); 2: + fork-join, Map/Set temporaries,
# Buf<Bytes>, Msg?, Outer, Buf<H>, deeper `?` chains, `return` from `when` arms, reads
# through heap fields of temporary records; 3: one `Outer` observer parenthesised (in a
# `for` bound `% k` it bound to its right operand only: seed 10547 looped ~2^63 times)
GEN_VERSION = 3

UNS = ["U8", "U16", "U32", "U64", "U128"]
SGN = ["I8", "I16", "I32", "I64", "I128"]
INTS = UNS + SGN
W = {"U8": 8, "U16": 16, "U32": 32, "U64": 64, "U128": 128,
     "I8": 8, "I16": 16, "I32": 32, "I64": 64, "I128": 128, "Bool": 1}

HEAP_KINDS = ["Bytes", "Buf<U64>", "String", "H", "Msg", "Bytes?", "Buf<P>", "Map<U64, U64>", "List",
              "Buf<Bytes>", "Msg?", "Outer", "Buf<H>"]

PRELUDE = r"""
data P(val a: U64, val b: I32)
data H(val tag: U64, val body: Bytes, val name: String)
data Outer(val inner: H, val k: U32, val extra: Buf<U64>)
data Box<T>(val v: T)
enum Msg { Nil, Num(val v: U64), Blob(val b: Bytes, val n: U32), Pair(val s: String, val t: Buf<U64>) }
enum List { End, Cons(val head: U64, val tail: List) }
enum Fault { Bad(val code: U8), Gone, Many(val why: String) }

{inl}fun mix(h: U64, v: U64): U64 = (h ^ v) *% 1099511628211u64
fun f128(x: U128): U64 = x.truncU64() ^ (x >> 64u32).truncU64()
fun mkBytes(n: U64, s: U64): Bytes {
  var b = Bytes()
  for (i in 0u64 until n % 24u64) { b.push((i *% s +% 7u64).truncU8()) }
  b
}
fun mkBuf(n: U64, s: U64): Buf<U64> {
  var b = Buf<U64>()
  for (i in 0u64 until n % 24u64) { b.push(i *% s ^ 0x9e3779b97f4a7c15u64) }
  b
}
fun mkStr(k: U64): String = "s${k % 1000u64}-${k % 7u64}"
fun mkOpt(flag: Bool, n: U64): Bytes? = if (flag) Some(mkBytes(n, 3u64)) else null
fun optLen(flag: Bool, n: U64): U64? {
  val a = mkOpt(flag, n)?
  a.len + 1u64
}
fun mkRes(x: U64): Result<Bytes, Fault> {
  if (x % 5u64 == 0u64) return Err(Fault.Bad(x.truncU8()))
  if (x % 7u64 == 0u64) return Err(Fault.Gone)
  if (x % 11u64 == 0u64) return Err(Fault.Many(mkStr(x)))
  Ok(mkBytes(x % 9u64, x))
}
fun faultCode(f: &Fault): U64 = when (f) {
  is Fault.Bad -> f.code.toU64() + 1u64
  Fault.Gone -> 2000u64
  is Fault.Many -> 3000u64 + f.why.len
}
fun chain(x: U64): Result<U64, Fault> {
  val a = mkRes(x)?
  val b = mkRes(x +% 1u64)?
  Ok(a.len * 31u64 +% b.len)
}
fun resVal(x: U64): U64 {
  val r = chain(x)
  when (r) {
    is Ok -> r.value
    is Err -> faultCode(r.error)
  }
}
fun sumB(b: &Bytes): U64 {
  var s = 0u64
  for (x in b) { s = s *% 31u64 +% x.toU64() }
  s
}
fun sumU(b: &Buf<U64>): U64 {
  var s = 0u64
  for (i in 0u64 until b.len) { s = mix(s, b[i]) }
  s
}
fun sumP(b: &Buf<P>): U64 {
  var s = 0u64
  for (i in 0u64 until b.len) { s = mix(s, b[i].a ^ b[i].b.toI64().truncU64()) }
  s
}
fun bump(b: &mut Buf<U64>, x: U64) {
  b.push(x)
  if (b.len > 1u64) { b[0u64] = b[0u64] +% x }
}
fun bumpB(b: &mut Buf<U8>, x: U8) {
  if (b.len > 0u64) { b[b.len - 1u64] = b[b.len - 1u64] ^ x } else { b.push(x) }
}
fun eatB(b: Bytes): U64 = sumB(b) +% b.len
fun eatS(s: String): U64 = s.len * 3u64
fun eatH(r: H): U64 = r.tag ^ r.body.len ^ r.name.len
fun mkMsg(k: U64): Msg {
  if (k % 4u64 == 0u64) return Msg.Nil
  if (k % 4u64 == 1u64) return Msg.Num(k)
  if (k % 4u64 == 2u64) return Msg.Blob(mkBytes(k, k), k.truncU32())
  Msg.Pair(mkStr(k), mkBuf(k, 3u64))
}
fun weigh(m: &Msg): U64 = when (m) {
  Msg.Nil -> 1u64
  is Msg.Num -> m.v *% 3u64
  is Msg.Blob -> sumB(m.b) +% m.n.toU64()
  is Msg.Pair -> m.s.len * 100u64 +% sumU(m.t)
}
fun mkList(n: U64): List {
  var l = List.End
  for (i in 0u64 until n % 40u64) { l = List.Cons(i *% 7u64, l) }
  l
}
fun lsum(l: &List, fuel: U32): U64 decreases (fuel) = when (l) {
  List.End -> 17u64
  is List.Cons -> if (fuel == 0u32) 0u64 else mix(lsum(l.tail, fuel - 1u32), l.head)
}
fun recF(n: U64, fuel: U32): U64 decreases (fuel) = if (fuel == 0u32) n else mix(recF(n +% 1u64, fuel - 1u32), n)
fun isEven(n: U32, fuel: U32): Bool decreases (fuel, 1u32) = if (n == 0u32 || fuel == 0u32) true else isOdd(n - 1u32, fuel - 1u32)
fun isOdd(n: U32, fuel: U32): Bool decreases (fuel, 0u32) = if (n == 0u32 || fuel == 0u32) false else isEven(n - 1u32, fuel - 1u32)
fun <T> id(x: T): T = x
fun <T> pick(c: Bool, a: T, b: T): T = if (c) a else b
fun sq(x: U64): U64 = x *% x +% 1u64
fun mkH(k: U64): H = H(k, mkBytes(k, 3u64), mkStr(k))
fun mkOuter(k: U64): Outer = Outer(mkH(k), k.truncU32(), mkBuf(k, 7u64))
fun tri(n: U64): U64 {
  var s = 0u64
  for (i in 0u64 until n % 50u64) { s = s +% i *% i }
  s
}
fun mkMap(k: U64): Map<U64, U64> {
  var m = Map<U64, U64>()
  for (i in 0u64 until k % 9u64) { m.set(i *% k % 16u64, i +% k) }
  m
}
fun mkSet(k: U64): Set<U64> {
  var s = Set<U64>()
  s.add(k % 10u64)
  s.add(k / 3u64 % 10u64)
  s
}
fun firstOf(b: &Bytes): U8? = if (b.len == 0u64) null else b[0u64]
fun msgOpt(k: U64): Msg? = if (k % 3u64 == 0u64) null else Some(mkMsg(k))
fun deepRes(x: U64): Result<U64, Fault> {
  val c = chain(x)?
  val o = msgOpt(x) ?: return Err(Fault.Gone)
  Ok(c +% weigh(o))
}
fun deepVal(x: U64): U64 = deepRes(x).unwrapOr(4242u64)
fun optChain(f: Bool, n: U64): U64? {
  val b = mkOpt(f, n)?
  val c = firstOf(b)?
  c.toU64() + 1u64
}
"""


def lit(rng, t, small=False):
    """A suffixed literal of type t (boundary values often)."""
    if t == "Bool":
        return rng.choice(["true", "false"])
    w = W[t]
    if t in UNS:
        if small:
            v = rng.randrange(0, 17)
        else:
            v = rng.choice([0, 1, 2, 3, 7, (1 << w) - 1, (1 << (w - 1)), (1 << (w - 1)) - 1,
                            rng.randrange(0, 1 << w), rng.randrange(0, 256) % (1 << w),
                            (1 << (w // 2)) + rng.choice([-1, 0, 1])])
            v %= (1 << w)
        return f"{v}u{w}"
    lo, hi = -(1 << (w - 1)), (1 << (w - 1)) - 1
    if small:
        v = rng.randrange(-8, 9)
    else:
        v = rng.choice([0, 1, -1, 2, -2, lo, hi, lo + 1, rng.randrange(lo, hi + 1),
                        rng.randrange(-300, 300)])
        v = max(lo, min(hi, v))
    return f"{v}i{w}" if v >= 0 else f"({v}i{w})"


def to_u64(e, t):
    if t == "U64":
        return e
    if t == "Bool" or t in ("U8", "U16", "U32"):
        return f"{e}.toU64()"
    if t == "U128":
        return f"f128({e})"
    if t in ("I8", "I16", "I32"):
        return f"{e}.toI64().truncU64()"
    if t == "I64":
        return f"{e}.truncU64()"
    if t == "I128":
        return f"f128({e}.truncU128())"
    raise ValueError(t)


def unsigned_of(t):
    return "U" + t[1:] if t.startswith("I") else t


class Var:
    def __init__(self, name, ty, mut, depth, heap=False):
        self.name, self.ty, self.mut, self.depth, self.heap = name, ty, mut, depth, heap
        self.alive = True
        self.borrowed = False  # a `val` of a borrowed / smart-cast form: never moved


class Fn:
    def __init__(self, name, params, ret):
        self.name, self.params, self.ret = name, params, ret


class Gen:
    def __init__(self, seed, profile="mix"):
        self.rng = random.Random(seed)
        self.seed = seed
        self.profile = profile
        self.n = 0
        self.lines = []
        self.helpers = []  # scalar helpers callable from expressions
        self.scopes = []
        self.loop_depth = 0
        self.in_entry = False
        self.ret_ty = "U64"
        self.stmt_budget = 0
        self.heapw = {"heap": 0.75, "arith": 0.25, "mix": 0.5, "ctl": 0.55}.get(profile, 0.5)

    # ---------------------------------------------------------------- names / scopes
    def fresh(self, p="v"):
        self.n += 1
        return f"{p}{self.n}"

    def vars(self):
        return [v for s in self.scopes for v in s]

    def scal(self, t=None, mut=None):
        out = []
        for v in self.vars():
            if v.heap or not v.alive:
                continue
            if t is not None and v.ty != t:
                continue
            if mut is not None and v.mut != mut:
                continue
            out.append(v)
        return out

    def heaps(self, kind=None, mut=None):
        out = []
        for v in self.vars():
            if not v.heap or not v.alive:
                continue
            if kind is not None and v.ty != kind:
                continue
            if mut is not None and v.mut != mut:
                continue
            out.append(v)
        return out

    def declare(self, name, ty, mut, heap=False):
        v = Var(name, ty, mut, len(self.scopes), heap)
        self.scopes[-1].append(v)
        return v

    def emit(self, s, ind):
        self.lines.append("  " * ind + s)

    def chance(self, p):
        return self.rng.random() < p

    # ---------------------------------------------------------------- scalar expressions
    def expr(self, t, d=3):
        rng = self.rng
        if t == "Bool":
            return self.bexpr(d)
        if d <= 0 or self.chance(0.25):
            vs = self.scal(t)
            if vs and self.chance(0.7):
                return rng.choice(vs).name
            return lit(rng, t)
        k = rng.random()
        w = W[t]
        signed = t in SGN
        if k < 0.30:
            op = rng.choice(["+%", "-%", "*%", "^", "&", "|", "+%", "^"])
            return f"({self.expr(t, d - 1)} {op} {self.expr(t, d - 1)})"
        if k < 0.38:
            # checked arithmetic: usually on operands whose range excludes overflow (what
            # the check-elision analyses reason about), sometimes on anything (a trap)
            op = rng.choice(["+", "-", "*"])
            a = self.expr(t, d - 1)
            b = lit(rng, t, small=True)
            if self.chance(0.12) or w < 16:
                return f"({a} {op} {b})"
            if t in UNS:
                if op == "-":
                    return f"(({a} | 16u{w}) - ({b} & 15u{w}))"
                return f"(({a} & 255u{w}) {op} ({b} & 15u{w}))"
            return f"({a}.truncI8().to{t}() {op} {b})"
        if k < 0.45:
            op = rng.choice(["/", "%"])
            a = self.expr(t, d - 1)
            if self.chance(0.85):
                b = f"({self.expr(t, d - 1)} | {lit(rng, t, small=True) if not signed else '1i' + str(w)})"
                if t in UNS:
                    b = f"({self.expr(t, d - 1)} | 1u{w})"
            else:
                b = self.expr(t, d - 1)
            return f"({a} {op} {b})"
        if k < 0.53:
            amt_t = rng.choice([u for u in UNS if W[u] <= w] if w >= 8 else ["U8"])
            amt = f"({self.expr(amt_t, d - 1)} & {w - 1}u{W[amt_t]})" if W[amt_t] >= 8 and (w - 1) < (1 << W[amt_t]) else lit(rng, amt_t, small=True)
            if self.chance(0.04):
                amt = self.expr(amt_t, d - 1)  # may be out of range: shift trap
            op = rng.choice(["<<", ">>"])
            return f"({self.expr(t, d - 1)} {op} {amt})"
        if k < 0.57 and t in UNS:
            f = rng.choice(["rotl", "rotr"])
            return f"{f}({self.expr(t, d - 1)}, {self.expr('U32', d - 1)} & {min(w - 1, 31)}u32)" if w >= 32 else \
                f"{f}({self.expr(t, d - 1)}, {lit(rng, 'U8', small=True)})"
        if k < 0.60:
            return f"(~{self.expr(t, d - 1)})"
        if k < 0.62 and signed and self.chance(0.3):
            return f"(-{self.expr(t, d - 1)})"
        if k < 0.72:
            return self.cast_to(t, d)
        if k < 0.78:
            return f"(if ({self.bexpr(d - 1)}) {self.expr(t, d - 1)} else {self.expr(t, d - 1)})"
        if k < 0.81:
            return f"select({self.bexpr(d - 1)}, {self.expr(t, d - 1)}, {self.expr(t, d - 1)})"
        if k < 0.86:
            hs = [h for h in self.helpers if h.ret == t]
            if hs:
                h = rng.choice(hs)
                return f"{h.name}({', '.join(self.expr(pt, d - 1) for pt in h.params)})"
        if k < 0.89 and t == "U128":
            return f"mulWide({self.expr('U64', d - 1)}, {self.expr('U64', d - 1)})"
        if k < 0.91 and t == "I128":
            return f"mulWide({self.expr('I64', d - 1)}, {self.expr('I64', d - 1)})"
        if k < 0.93 and t in ("U64", "I64"):
            return f"mulHi({self.expr(t, d - 1)}, {self.expr(t, d - 1)})"
        if k < 0.95:
            return f"id({self.expr(t, d - 1)})"
        if k < 0.97:
            return f"Box({self.expr(t, d - 1)}).v"
        if t == "U64" and self.heaps() and self.chance(0.8):
            return self.observe(d - 1)
        if t == "U64":
            return self.u64_misc(d - 1)
        return self.cast_to(t, d)

    def leaf(self, t):
        """A variable or literal of type t (template interpolations stay one line)."""
        vs = self.scal(t)
        if vs and self.chance(0.7):
            return self.rng.choice(vs).name
        return lit(self.rng, t)

    def cast_to(self, t, d):
        """A conversion into t from some other integer type."""
        rng = self.rng
        s = rng.choice([x for x in INTS if x != t] + ["Bool"])
        e = self.expr(s, d - 1)
        if s == "Bool":
            if t in UNS:
                return f"{e}.to{t}()"
            return f"{e}.toU8().to{t}()" if W[t] > 8 else f"{e}.toU8().checked{t}()"
        ws, wt = W[s], W[t]
        if (s in UNS and t in UNS and ws < wt) or (s in SGN and t in SGN and ws < wt) or \
                (s in UNS and t in SGN and ws < wt):
            return f"{e}.to{t}()"
        if ws >= wt and self.chance(0.9):
            return f"{e}.trunc{t}()"
        if ws < wt and self.chance(0.85):
            # unsigned/signed mix that cannot be widened losslessly: go through the bits
            return f"{e}.trunc{unsigned_of(s)}().to{unsigned_of(t)}().trunc{t}()" if W[s] < W[t] else f"{e}.trunc{t}()"
        return f"{e}.checked{t}()"  # traps when out of range

    def bexpr(self, d=2):
        rng = self.rng
        if d <= 0 or self.chance(0.15):
            vs = self.scal("Bool")
            if vs and self.chance(0.6):
                return rng.choice(vs).name
            return rng.choice(["true", "false"])
        k = rng.random()
        if k < 0.40:
            t = rng.choice(INTS + ["U64", "U32"])
            op = rng.choice(["<", "<=", ">", ">=", "==", "!="])
            return f"({self.expr(t, d - 1)} {op} {self.expr(t, d - 1)})"
        if k < 0.55:
            op = rng.choice(["&&", "||"])
            return f"({self.bexpr(d - 1)} {op} {self.bexpr(d - 1)})"
        if k < 0.60:
            return f"(!{self.bexpr(d - 1)})"
        if k < 0.80:
            return self.heap_cond(d - 1)
        if k < 0.85:
            return f"isEven({self.expr('U32', d - 1)} % 40u32, 64u32)"
        if k < 0.90:
            hs = [h for h in self.helpers if h.ret == "Bool"]
            if hs:
                h = rng.choice(hs)
                return f"{h.name}({', '.join(self.expr(pt, d - 1) for pt in h.params)})"
        return f"(({self.expr('U64', d - 1)} & 1u64) == 0u64)"

    def heap_cond(self, d):
        """A Bool built around a heap temporary, often in a short-circuit position (the
        temporary exists on one path only: the 7db9a290 class)."""
        rng = self.rng
        c = self.bexpr(d - 1) if d > 0 else rng.choice(["true", "false"])
        n = self.expr("U64", max(0, d - 1))
        f = self.bexpr(max(0, d - 1)) if d > 0 else "true"
        forms = [
            f"({c} && mkOpt({f}, {n}) == null)",
            f"({c} || mkOpt({f}, {n}) != null)",
            f"(mkBytes({n}, 3u64).len > {lit(rng, 'U64', small=True)})",
            f"({c} && sumB(mkBytes({n}, 5u64)) != 0u64)",
            f"({c} || mkStr({n}).len == 4u64)",
            f"chain({n}).isOk()",
            f"({c} && mkRes({n}).isErr())",
            f"(mkOpt({f}, {n}) != null)",
            f"({c} && weigh(mkMsg({n})) > 50u64)",
            f"(id(mkBytes({n}, 1u64)).len == 3u64)",
            f"({c} && optLen({f}, {n}) != null)",
        ]
        hv = self.heaps()
        if hv:
            v = rng.choice(hv)
            forms.append(f"({c} && {self.observe_var(v, d)} > {lit(rng, 'U64', small=True)})")
            # (not `x == null` itself as a condition: the else arm would smart-cast x)
            if v.ty == "String":
                other = rng.choice([x for x in self.heaps("String")])
                forms.append(f"({v.name} == {other.name})")
        return rng.choice(forms)

    def u64_misc(self, d):
        rng = self.rng
        n = self.expr("U64", max(0, d))
        forms = [
            f"(optLen({self.bexpr(max(0, d - 1))}, {n}) ?: 13u64)",
            f"(mkOpt({self.bexpr(max(0, d - 1))}, {n})?.len ?: 21u64)",
            f"resVal({n})",
            f"chain({n}).unwrapOr(99u64)",
            f"weigh(mkMsg({n}))",
            f"eatB(mkBytes({n}, 7u64))",
            f"sumU(mkBuf({n}, 5u64))",
            f"lsum(mkList({n}), 64u32)",
            f"recF({n}, ({self.expr('U32', max(0, d - 1))} % 24u32))",
            f"(if ({self.heap_cond(max(0, d - 1))}) {lit(rng, 'U64')} else {n})",
            f"(when (mkMsg({n})) {{ Msg.Nil -> 3u64\n else -> 4u64 }})",
            f"pick({self.bexpr(max(0, d - 1))}, mkBytes({n}, 2u64), mkBytes(3u64, {n})).len",
            f"mkStr({n}).len",
            f"\"k${{{self.leaf('U64')}}}-$h\".len" if self.in_entry else f"mkStr({n}).len",
            f"mkMap({n}).len",
            f"(mkMap({n}).get({self.leaf('U64')} % 16u64) ?: 31u64)",
            f"(if (mkSet({n}).contains({self.leaf('U64')} % 10u64)) 1u64 else 0u64)",
            f"(mkSet({n}).first() ?: 77u64)",
            f"id(mkMap({n})).len",
            f"pick({self.bexpr(max(0, d - 1))}, mkMap({n}), mkMap(3u64)).len",
            f"deepVal({n})",
            f"(optChain({self.bexpr(max(0, d - 1))}, {n}) ?: 6u64)",
            f"tri({n})",
            f"mkH({n}).body.len",
            f"(mkH({n}).name.len +% sumB(mkH({n}).body))",
            f"mkOuter({n}).inner.body.len",
            f"(if (mkOuter({n}).extra.len > 0u64) mkOuter({n}).extra[0u64] else 1u64)",
            f"mkH({n}).body.share().len",
            f"mkH({n}).body[{self.leaf('U64')} % 4u64].toU64()",
        ]
        return rng.choice(forms)

    # ---------------------------------------------------------------- heap values
    def observe_var(self, v, d=1):
        rng = self.rng
        x = v.name
        t = v.ty
        n = self.expr("U64", max(0, d - 1)) if d > 0 else "1u64"
        if t == "Bytes":
            return rng.choice([f"{x}.len", f"sumB({x})",
                               f"(if ({x}.len > 0u64) {x}[{n} % {x}.len].toU64() else 3u64)",
                               f"{x}[{n} % 6u64].toU64()" if self.chance(0.3) else f"{x}.len"])
        if t == "Buf<U64>":
            return rng.choice([f"{x}.len", f"sumU({x})",
                               f"(if ({x}.len > 0u64) {x}[{n} % {x}.len] else 5u64)",
                               f"{x}[{n} % 5u64]" if self.chance(0.3) else f"{x}.len"])
        if t == "String":
            return rng.choice([f"{x}.len", f"(if ({x} == mkStr(1u64)) 1u64 else 2u64)",
                               f"\"<${x}>\".len"])
        if t == "H":
            return rng.choice([f"{x}.tag", f"{x}.body.len", f"{x}.name.len", f"sumB({x}.body)",
                               f"({x}.tag ^ sumB({x}.body))"])
        if t == "Msg":
            return f"weigh({x})"
        if t == "Bytes?":
            return rng.choice([f"({x}?.len ?: 11u64)", f"(if ({x} == null) 1u64 else 2u64)"])
        if t == "Buf<P>":
            return rng.choice([f"{x}.len", f"sumP({x})",
                               f"(if ({x}.len > 0u64) {x}[0u64].a else 6u64)"])
        if t == "Map<U64, U64>":
            return rng.choice([f"{x}.len", f"({x}.get({n} % 8u64) ?: 12u64)"])
        if t == "List":
            return f"lsum({x}, 64u32)"
        if t == "Buf<Bytes>":
            return rng.choice([f"{x}.len", f"(if ({x}.len > 0u64) {x}[0u64].len else 8u64)",
                               f"(if ({x}.len > 1u64) sumB({x}[1u64]) else 9u64)",
                               f"(if ({x}.len > 0u64) (firstOf({x}[{x}.len - 1u64]) ?: 3u8).toU64() else 2u64)"])
        if t == "Msg?":
            return rng.choice([f"(if ({x} == null) 1u64 else 2u64)"])
        if t == "Outer":
            return rng.choice([f"{x}.inner.body.len", f"({x}.inner.tag ^ {x}.k.toU64())",
                               f"sumU({x}.extra)", f"(sumB({x}.inner.body) +% {x}.inner.name.len)"])
        if t == "Buf<H>":
            return rng.choice([f"{x}.len", f"(if ({x}.len > 0u64) {x}[0u64].body.len +% {x}[0u64].tag else 4u64)",
                               f"(if ({x}.len > 1u64) sumB({x}[{x}.len - 1u64].body) else 5u64)"])
        raise ValueError(t)

    def observe(self, d=1):
        return self.observe_var(self.rng.choice(self.heaps()), d)

    def ctor(self, t, d=2):
        """An owned value of heap type t (never moves an existing variable)."""
        rng = self.rng
        n = self.expr("U64", max(0, d - 1))
        same = [v for v in self.heaps(t) if t not in ("Map<U64, U64>",)]
        if same and self.chance(0.2) and t in ("Bytes", "Buf<U64>", "String", "Buf<P>"):
            return f"{rng.choice(same).name}.share()"
        if t == "Bytes":
            forms = [f"mkBytes({n}, {self.expr('U64', 0)})", "Bytes()", f"Bytes.zeros({n} % 5u64)",
                     f"id(mkBytes({n}, 9u64))", f"(mkOpt({self.bexpr(0)}, {n}) ?: Bytes())",
                     f"(if ({self.bexpr(max(0, d - 1))}) mkBytes({n}, 2u64) else Bytes())", 'b"tort"']
            hs = self.heaps("H")
            if hs:
                forms.append(f"{rng.choice(hs).name}.body.share()")
            return rng.choice(forms)
        if t == "Buf<U64>":
            return rng.choice([f"mkBuf({n}, {self.expr('U64', 0)})", "Buf<U64>()",
                               f"pick({self.bexpr(0)}, mkBuf({n}, 1u64), Buf<U64>())"])
        if t == "String":
            return rng.choice([f"mkStr({n})", f"\"t${{{self.leaf('U64')}}}x\"", '"lit"', f"id(mkStr({n}))"])
        if t == "H":
            return f"H({n}, {self.ctor('Bytes', d - 1)}, {self.ctor('String', d - 1)})"
        if t == "Msg":
            return rng.choice([f"mkMsg({n})", "Msg.Nil", f"Msg.Num({n})",
                               f"Msg.Blob({self.ctor('Bytes', d - 1)}, {self.expr('U32', 0)})",
                               f"Msg.Pair({self.ctor('String', d - 1)}, {self.ctor('Buf<U64>', d - 1)})"])
        if t == "Bytes?":
            return rng.choice([f"mkOpt({self.bexpr(0)}, {n})", "null",
                               f"Some({self.ctor('Bytes', d - 1)})"])
        if t == "Buf<P>":
            return "Buf<P>()"
        if t == "Map<U64, U64>":
            return "Map<U64, U64>()"
        if t == "List":
            return rng.choice([f"mkList({n})", "List.End", f"List.Cons({n}, mkList(3u64))"])
        if t == "Buf<Bytes>":
            return "Buf<Bytes>()"
        if t == "Msg?":
            return rng.choice([f"msgOpt({n})", "null", f"Some({self.ctor('Msg', d - 1)})"])
        if t == "Outer":
            return f"Outer({self.ctor('H', d - 1)}, {self.expr('U32', 0)}, {self.ctor('Buf<U64>', d - 1)})"
        if t == "Buf<H>":
            return "Buf<H>()"
        raise ValueError(t)

    # ---------------------------------------------------------------- statements
    def mixin(self, e, ind):
        self.emit(f"h = mix(h, {e})", ind)

    def block(self, ind, n):
        self.scopes.append([])
        for _ in range(n):
            self.stmt(ind)
        self.scopes.pop()

    def end_moved(self, v, inner):
        """v was moved: dead from here on (in a nested branch or loop: dead for the rest
        of its own scope too, since the move may have happened)."""
        v.alive = False

    def stmt(self, ind):
        rng = self.rng
        self.stmt_budget -= 1
        if self.stmt_budget < 0:
            self.mixin(self.expr("U64", 2), ind)
            return
        nested = len(self.scopes) - 1  # 0 at the function's top level
        r = rng.random()
        heapish = self.chance(self.heapw)
        if heapish:
            self.heap_stmt(ind)
            return
        if r < 0.22:
            t = rng.choice(INTS + ["Bool", "U64", "U64", "U32"])
            name = self.fresh()
            mut = self.chance(0.5)
            ann = f": {t}" if self.chance(0.3) else ""
            self.emit(f"{'var' if mut else 'val'} {name}{ann} = {self.expr(t)}", ind)
            self.declare(name, t, mut)
            if self.chance(0.6):
                self.mixin(to_u64(name, t), ind)
            return
        if r < 0.32:
            vs = self.scal(mut=True)
            if vs:
                v = rng.choice(vs)
                if v.ty != "Bool" and self.chance(0.4):
                    op = rng.choice(["+%=", "-%=", "*%=", "^=", "|=", "&="] * 4 + ["+=", "-="])
                    rhs = self.expr(v.ty, 2) if op not in ("+=", "-=") else lit(rng, v.ty, small=True)
                    self.emit(f"{v.name} {op} {rhs}", ind)
                else:
                    self.emit(f"{v.name} = {self.expr(v.ty)}", ind)
                self.mixin(to_u64(v.name, v.ty), ind)
                return
        if r < 0.45:
            t = rng.choice(INTS + ["Bool"])
            self.mixin(to_u64(f"({self.expr(t)})", t), ind)
            return
        if r < 0.58 and nested < 3:
            self.emit(f"if ({self.bexpr()}) {{", ind)
            self.block(ind + 1, rng.randrange(1, 4))
            if self.chance(0.6):
                self.emit("} else {", ind)
                self.block(ind + 1, rng.randrange(1, 4))
            self.emit("}", ind)
            return
        if r < 0.68 and nested < 3:
            i = self.fresh("i")
            lo = lit(rng, "U64", small=True) if self.chance(0.7) else "0u64"
            hi = f"({self.expr('U64', 1)} % {rng.randrange(1, 9)}u64)" if self.chance(0.6) else lit(rng, "U64", small=True)
            self.emit(f"for ({i} in {lo} until {hi}) {{", ind)
            self.loop_depth += 1
            self.scopes.append([])
            self.declare(i, "U64", False)
            self.mixin(i, ind + 1)
            for _ in range(rng.randrange(1, 4)):
                self.stmt(ind + 1)
            if self.chance(0.2):
                self.emit(f"if ({self.bexpr(1)}) {{ break }}", ind + 1)
            self.scopes.pop()
            self.loop_depth -= 1
            self.emit("}", ind)
            return
        if r < 0.76 and nested < 3:
            f = self.fresh("fuel")
            self.emit(f"var {f} = {rng.randrange(0, 12)}u32", ind)
            self.emit(f"while ({f} > 0u32 && {self.bexpr(1)}) decreases ({f}) {{", ind)
            self.emit(f"{f} = {f} - 1u32", ind + 1)
            self.loop_depth += 1
            self.scopes.append([])
            for _ in range(rng.randrange(1, 4)):
                self.stmt(ind + 1)
            if self.chance(0.2):
                self.emit(f"if ({self.bexpr(1)}) {{ break }}", ind + 1)
            self.scopes.pop()
            self.loop_depth -= 1
            self.emit("}", ind)
            self.mixin(f.replace("fuel", "fuel") + ".toU64()", ind)
            return
        if r < 0.80 and self.in_entry and nested > 0:
            self.emit(f"if ({self.bexpr(1)}) {{ return mix(h, {self.expr('U64', 1)}) }}", ind)
            return
        if r < 0.86:
            # arrays and tuples
            t = rng.choice(["U64", "U32", "I16", "U8"])
            name = self.fresh("arr")
            n = rng.choice([2, 4, 8])
            if self.chance(0.5):
                self.emit(f"var {name} = [{', '.join(self.expr(t, 1) for _ in range(n))}]", ind)
            else:
                self.emit(f"var {name} = [{self.expr(t, 1)}; {n}]", ind)
            idx = f"({self.expr('U64', 1)} & {n - 1}u64)"
            self.emit(f"{name}[{idx}] = {self.expr(t, 1)}", ind)
            self.mixin(to_u64(f"{name}[{self.expr('U64', 1)} & {n - 1}u64]", t), ind)
            if self.chance(0.15):
                self.mixin(to_u64(f"{name}[{self.expr('U64', 1)} % {n + 1}u64]", t), ind)  # may trap
            return
        if r < 0.90:
            a, b = self.fresh("tp"), self.fresh("tq")
            ta, tb = rng.choice(INTS), rng.choice(INTS + ["Bool"])
            self.emit(f"val ({a}, {b}) = ({self.expr(ta)}, {self.expr(tb)})", ind)
            self.declare(a, ta, False)
            self.declare(b, tb, False)
            self.mixin(f"({to_u64(a, ta)} ^ {to_u64(b, tb)})", ind)
            return
        if r < 0.94:
            # a when over a Msg temporary bound by val (smart casts), every arm returning a U64
            m = self.fresh("m")
            self.emit(f"val {m} = mkMsg({self.expr('U64', 2)})", ind)
            wn = self.fresh('w')
            self.emit(f"val {wn} = when ({m}) {{", ind)
            if self.in_entry and self.chance(0.3):
                self.emit(f"Msg.Nil -> return mix(h, {self.expr('U64', 1)})", ind + 1)
            else:
                self.emit(f"Msg.Nil -> {self.expr('U64', 1)}", ind + 1)
            self.emit(f"is Msg.Num -> {m}.v +% {self.expr('U64', 1)}", ind + 1)
            self.emit(f"is Msg.Blob -> {{", ind + 1)
            self.emit(f"val q = {m}.b.len", ind + 2)
            self.emit(f"if (q > 2u64) q else {m}.n.toU64()", ind + 2)
            self.emit("}", ind + 1)
            self.emit(f"is Msg.Pair -> {m}.s.len +% {m}.t.len", ind + 1)
            self.emit("}", ind)
            self.mixin(wn, ind)
            return
        if r < 0.97:
            self.par_stmt(ind)
            return
        self.mixin(self.u64_misc(2), ind)

    def par_stmt(self, ind):
        """Fork-join (SPEC-v3 §10.4): a parallel `let` of pure scalar calls, or a `par for`
        over the chunks of an array or a Buf; every target must give the sequential meaning."""
        rng = self.rng
        if self.chance(0.5):
            a, b = self.fresh("pa"), self.fresh("pb")
            self.emit(f"val {a} = {self.expr('U64', 2)}", ind)
            self.emit(f"val {b} = {self.expr('U64', 2)}", ind)
            fs = [f"sq({a})", f"recF({b}, {rng.randrange(0, 9)}u32)", f"tri({a} ^ {b})",
                  f"sq({b} +% {a})", f"recF({a}, 3u32)"]
            x, y = self.fresh("px"), self.fresh("py")
            self.emit(f"val ({x}, {y}) = par({rng.choice(fs)}, {rng.choice(fs)})", ind)
            self.mixin(f"{x} ^ ({y} *% 3u64)", ind)
            return
        arr = self.fresh("pf")
        n = rng.choice([4, 8, 12])
        k = rng.choice([1, 2, 4])
        if self.chance(0.5):
            self.emit(f"var {arr} = [{self.expr('U64', 1)}; {n}]", ind)
        else:
            self.emit(f"var {arr} = mkBuf({self.expr('U64', 1)} % 13u64, 5u64)", ind)
        i, c, j = self.fresh("pi"), self.fresh("pc"), self.fresh("pj")
        self.emit(f"par for ({i}, {c} in {arr}.chunks({k}u64)) {{", ind)
        self.emit(f"for ({j} in 0u64 until {c}.len) {{", ind + 1)
        body = rng.choice([f"sq({c}[{j}] ^ {i})", f"{c}[{j}] *% {rng.randrange(1, 99)}u64 +% {i}",
                           f"recF({i} +% {j}, 4u32)", f"tri({c}[{j}]) ^ {j}"])
        self.emit(f"{c}[{j}] = {body}", ind + 2)
        self.emit("}", ind + 1)
        self.emit("}", ind)
        self.emit(f"for ({j} in 0u64 until {arr}.len) {{ h = mix(h, {arr}[{j}]) }}", ind)

    def heap_stmt(self, ind):
        rng = self.rng
        in_loop = self.loop_depth > 0
        hv = self.heaps()
        r = rng.random()
        if not hv or r < 0.22:
            t = rng.choice(HEAP_KINDS)
            name = self.fresh("x")
            mut = self.chance(0.6) or t in ("Buf<P>", "Map<U64, U64>", "Buf<Bytes>", "Buf<H>")
            ann = f": {t}" if (t in ("Bytes?", "Msg?") or self.chance(0.2)) else ""
            self.emit(f"{'var' if mut else 'val'} {name}{ann} = {self.ctor(t)}", ind)
            self.declare(name, t, mut, heap=True)
            if t == "Buf<P>":
                for _ in range(rng.randrange(0, 4)):
                    self.emit(f"{name}.push(P({self.expr('U64', 1)}, {self.expr('I32', 1)}))", ind)
            if t == "Buf<H>":
                for _ in range(rng.randrange(0, 3)):
                    self.emit(f"{name}.push({self.ctor('H', 1)})", ind)
            if t == "Buf<Bytes>":
                for _ in range(rng.randrange(0, 4)):
                    self.emit(f"{name}.push({self.ctor('Bytes', 1)})", ind)
            if t == "Map<U64, U64>":
                for _ in range(rng.randrange(0, 5)):
                    self.emit(f"{name}.set({self.expr('U64', 1)} % 8u64, {self.expr('U64', 1)})", ind)
            self.mixin(self.observe_var(self.vars()[-1]), ind)
            return
        v = rng.choice(hv)
        if r < 0.40:
            self.mixin(self.observe_var(v, 2), ind)
            return
        if r < 0.55 and v.mut:
            self.mutate(v, ind)
            return
        if r < 0.62 and v.ty in ("Bytes", "Buf<U64>", "String", "Buf<P>"):
            # share, then write one side: copy-on-write must keep the other intact
            y = self.fresh("sh")
            self.emit(f"{'var' if self.chance(0.5) else 'val'} {y} = {v.name}.share()", ind)
            yv = self.declare(y, v.ty, self.lines[-1].lstrip().startswith("var"), heap=True)
            if v.mut and self.chance(0.6):
                self.mutate(v, ind)
            elif yv.mut:
                self.mutate(yv, ind)
            self.mixin(f"({self.observe_var(v, 1)} ^ {self.observe_var(yv, 1)})", ind)
            return
        if r < 0.70:
            # move out
            nested = len(self.scopes) - 1 > v.depth - 1 and v.depth < len(self.scopes)
            inner = v.depth < len(self.scopes)  # declared in an enclosing scope
            if in_loop and inner and not v.mut:
                self.mixin(self.observe_var(v, 1), ind)
                return
            eat = {"Bytes": "eatB", "String": "eatS", "H": "eatH"}.get(v.ty)
            if v.ty == "Msg":
                e = f"weigh(id({v.name}))"
            elif v.ty == "Bytes?":
                e = f"({v.name} ?: Bytes()).len"
            elif v.ty == "List":
                e = f"lsum(id({v.name}), 8u32)"
            elif v.ty == "Msg?":
                e = f"weigh(id({v.name}) ?: Msg.Nil)"
            elif v.ty == "Outer":
                e = f"id({v.name}).inner.body.len"
            elif eat:
                e = f"{eat}({v.name})"
            else:
                e = f"id({v.name}).len"
            self.mixin(e, ind)
            v.alive = False  # the new value cannot be built from the moved one
            if in_loop and inner:
                # moved inside a loop: reassigned in the same iteration
                self.emit(f"{v.name} = {self.ctor(v.ty)}", ind)
                v.alive = True
            elif v.mut and self.chance(0.4):
                self.emit(f"{v.name} = {self.ctor(v.ty)}", ind)
                v.alive = True
            return
        if r < 0.76 and v.mut:
            # reassign (drops the old value), possibly from a value derived from it
            if v.ty == "H" and self.chance(0.5):
                self.emit(f"{v.name} = {v.name}.copy(tag = {v.name}.tag +% {self.expr('U64', 1)})", ind)
            elif v.ty == "String" and self.chance(0.5):
                self.emit(f"{v.name} = \"${{{v.name}}}+${{{self.leaf('U64')}}}\"", ind)
            elif v.ty == "Bytes?" and self.chance(0.4):
                self.emit(f"{v.name} = null", ind)
            else:
                self.emit(f"{v.name} = {self.ctor(v.ty)}", ind)
            self.mixin(self.observe_var(v, 1), ind)
            return
        if r < 0.84:
            # elvis with early exit / Option smart cast / Result when
            k = rng.random()
            y = self.fresh("o")
            n = self.expr("U64", 2)
            if k < 0.35 and self.in_entry:
                ex = "break" if (in_loop and self.chance(0.5)) else f"return mix(h, {lit(rng, 'U64', small=True)})"
                self.emit(f"val {y} = mkOpt({self.bexpr(1)}, {n}) ?: {ex}", ind)
                self.declare(y, "Bytes", False, heap=True)
                self.mixin(f"sumB({y})", ind)
            elif k < 0.6:
                self.emit(f"val {y} = mkRes({n})", ind)
                self.emit("when (" + y + ") {", ind)
                self.emit(f"is Ok -> {{ h = mix(h, sumB({y}.value)) }}", ind + 1)
                self.emit(f"is Err -> {{ h = mix(h, faultCode({y}.error)) }}", ind + 1)
                self.emit("}", ind)
            elif k < 0.8:
                self.emit(f"val {y} = mkOpt({self.bexpr(1)}, {n})", ind)
                self.emit(f"if ({y} != null) {{", ind)
                self.emit(f"h = mix(h, {y}.len +% sumB({y}))", ind + 1)
                self.emit("} else {", ind)
                self.emit(f"h = mix(h, {lit(rng, 'U64', small=True)})", ind + 1)
                self.emit("}", ind)
            else:
                # !! traps on null / Err (a trap every backend must reproduce)
                f = self.bexpr(1) if self.chance(0.3) else "true"
                self.mixin(f"mkOpt({f}, {n})!!.len", ind)
            return
        if r < 0.90 and v.ty == "Msg" and not v.mut:
            self.emit(f"when ({v.name}) {{", ind)
            self.emit(f"is Msg.Blob -> {{", ind + 1)
            self.emit(f"h = mix(h, sumB({v.name}.b))", ind + 2)
            if self.chance(0.5):
                k = self.fresh("kb")
                self.emit(f"val {k} = {v.name}.b.share()", ind + 2)
                self.emit(f"h = mix(h, {k}.len)", ind + 2)
            self.emit("}", ind + 1)
            self.emit(f"is Msg.Pair -> {{ h = mix(h, {v.name}.s.len +% sumU({v.name}.t)) }}", ind + 1)
            self.emit(f"else -> {{ h = mix(h, {lit(rng, 'U64', small=True)}) }}", ind + 1)
            self.emit("}", ind)
            return
        if r < 0.95:
            # a heap value chosen by a branch: temporaries in both arms
            y = self.fresh("c")
            t = rng.choice(["Bytes", "String", "Buf<U64>", "H", "Msg"])
            self.emit(f"val {y} = if ({self.bexpr(1)}) {self.ctor(t, 1)} else {self.ctor(t, 1)}", ind)
            self.declare(y, t, False, heap=True)
            self.mixin(self.observe_var(self.vars()[-1], 1), ind)
            return
        # heap temporaries in a while condition
        f = self.fresh("fuel")
        self.emit(f"var {f} = {rng.randrange(0, 9)}u32", ind)
        self.emit(f"while ({f} > 0u32 && {self.heap_cond(1)}) decreases ({f}) {{", ind)
        self.emit(f"{f} = {f} - 1u32", ind + 1)
        self.emit(f"h = mix(h, {f}.toU64())", ind + 1)
        self.emit("}", ind)

    def mutate(self, v, ind):
        rng = self.rng
        x = v.name
        if v.ty == "Bytes":
            k = rng.random()
            if k < 0.4:
                self.emit(f"{x}.push({self.expr('U8', 1)})", ind)
            elif k < 0.6:
                self.emit(f"bumpB({x}, {self.expr('U8', 1)})", ind)
            elif k < 0.8:
                self.emit(f"if ({x}.len > {lit(rng, 'U64', small=True)}) {{ {x}[0u64] = {self.expr('U8', 1)} }}", ind)
            else:
                self.emit(f"{x}.fill({self.expr('U8', 1)})", ind)
        elif v.ty == "Buf<U64>":
            k = rng.random()
            if k < 0.4:
                self.emit(f"{x}.push({self.expr('U64', 1)})", ind)
            elif k < 0.7:
                self.emit(f"bump({x}, {self.expr('U64', 1)})", ind)
            else:
                self.emit(f"if ({x}.len > 0u64) {{ {x}[{x}.len - 1u64] = {self.expr('U64', 1)} }}", ind)
        elif v.ty == "Buf<P>":
            self.emit(f"{x}.push(P({self.expr('U64', 1)}, {self.expr('I32', 1)}))", ind)
        elif v.ty == "Map<U64, U64>":
            self.emit(f"{x}.set({self.expr('U64', 1)} % 8u64, {self.expr('U64', 1)})", ind)
        elif v.ty == "String":
            self.emit(f"{x} = \"${{{x}}}${{{self.leaf('U8')}}}\"", ind)
        elif v.ty == "Bytes?":
            self.emit(f"{x} = {self.ctor('Bytes?', 1)}", ind)
        elif v.ty == "List":
            self.emit(f"{x} = List.Cons({self.expr('U64', 1)}, {x})", ind)
        elif v.ty == "Buf<Bytes>":
            self.emit(f"{x}.push({self.ctor('Bytes', 1)})", ind)
        elif v.ty == "Buf<H>":
            self.emit(f"{x}.push({self.ctor('H', 1)})", ind)
        else:
            self.emit(f"{x} = {self.ctor(v.ty, 1)}", ind)

    # ---------------------------------------------------------------- functions
    def helper(self, idx):
        rng = self.rng
        name = f"g{idx}"
        np_ = rng.randrange(1, 4)
        params = [rng.choice(INTS + ["Bool", "U64", "U32"]) for _ in range(np_)]
        ret = rng.choice(INTS + ["Bool", "U64", "U64"])
        pnames = [f"p{k}" for k in range(np_)]
        attrs = ""
        if self.chance(0.15):
            attrs = "@inline(always)\n"
        self.scopes = [[]]
        for pn, pt in zip(pnames, params):
            self.declare(pn, pt, False)
        self.lines.append(f"{attrs}fun {name}({', '.join(f'{a}: {t}' for a, t in zip(pnames, params))}): {ret} {{")
        self.emit("var h = 0x51ed270b2a8c4f13u64", 1)
        self.stmt_budget = rng.randrange(2, 7)
        self.in_entry = False
        for _ in range(rng.randrange(1, 5)):
            self.stmt(1)
        if ret == "Bool":
            self.emit(f"(h & 1u64) == 0u64 || {self.bexpr(1)}", 1)
        elif ret == "U64":
            self.emit(f"h ^ {self.expr('U64', 2)}", 1)
        else:
            self.emit(f"h.trunc{ret}() ^ {self.expr(ret, 2)}" if W[ret] <= 64 and ret in UNS else
                      f"{self.expr(ret, 2)}", 1)
        self.lines.append("}")
        self.lines.append("")
        self.helpers.append(Fn(name, params, ret))

    def noabort_helper(self):
        """A `@noabort` function whose every trap is excluded by a guard."""
        self.lines.append("@noabort")
        self.lines.append("fun guardedAt(a: &Array<U64, 8>, i: U64, d: U64): U64 {")
        self.lines.append("  val x = if (i < 8u64) a[i] else 0u64")
        self.lines.append("  if (d == 0u64) x else x / d +% (x % d)")
        self.lines.append("}")
        self.lines.append("")

    def entry(self, idx):
        rng = self.rng
        name = f"e{idx}"
        ptypes = [rng.choice(["U64", "U64", "U32", "U8", "Bool", "I32", "I64", "U128", "I8"])
                  for _ in range(rng.randrange(1, 4))]
        pnames = [f"a{k}" for k in range(len(ptypes))]
        self.scopes = [[]]
        for pn, pt in zip(pnames, ptypes):
            self.declare(pn, pt, False)
        self.lines.append(f"export fun {name}({', '.join(f'{a}: {t}' for a, t in zip(pnames, ptypes))}): U64 {{")
        self.emit("var h = 14695981039346656037u64", 1)
        for pn, pt in zip(pnames, ptypes):
            self.mixin(to_u64(pn, pt), 1)
        self.in_entry = True
        self.stmt_budget = rng.randrange(10, 40)
        while self.stmt_budget > 0:
            self.stmt(1)
        if self.has_noabort and self.chance(0.5):
            self.mixin(f"guardedAt([1u64, 2u64, 3u64, 4u64, 5u64, 6u64, 7u64, 8u64], {self.expr('U64', 1)}, {self.expr('U64', 1)})", 1)
        self.emit("h", 1)
        self.lines.append("}")
        self.lines.append("")
        self.in_entry = False
        return name, ptypes

    def program(self):
        rng = self.rng
        inl = "@inline(always)\n" if self.chance(0.3) else ""
        out_head = [f"// clever-torture seed {self.seed} profile {self.profile}",
                    "// generated by tools/torture/gen.py: do not edit"]
        if self.chance(0.4):
            out_head.append(f"@limits(heap = {rng.choice([64, 256, 1024])} KiB)")
        self.lines = out_head + [PRELUDE.replace("{inl}", inl)]
        self.has_noabort = self.chance(0.3)
        if self.has_noabort:
            self.noabort_helper()
        for k in range(rng.randrange(0, 4)):
            self.helper(k)
        entries = []
        for k in range(rng.randrange(1, 4)):
            entries.append(self.entry(k))
        calls = []
        for name, ptypes in entries:
            for _ in range(5):
                calls.append((name, [arg_lit(rng, t) for t in ptypes]))
        return "\n".join(self.lines) + "\n", calls


def arg_lit(rng, t):
    """An argument in `clever run` syntax (no suffix; signed with a leading `-`)."""
    if t == "Bool":
        return rng.choice(["true", "false"])
    w = W[t]
    if t in UNS:
        v = rng.choice([0, 1, 2, 3, 5, 7, 11, 13, 35, 77, (1 << w) - 1, 1 << (w - 1),
                        rng.randrange(0, 64), rng.randrange(0, 1 << w)])
        return str(v % (1 << w))
    lo, hi = -(1 << (w - 1)), (1 << (w - 1)) - 1
    v = rng.choice([0, 1, -1, 5, -7, lo, hi, rng.randrange(-64, 64), rng.randrange(lo, hi + 1)])
    return str(v)


PROFILES = ["mix", "heap", "arith", "ctl"]


def generate(seed, profile=None):
    if profile is None:
        profile = PROFILES[seed % len(PROFILES)]
    return Gen(seed, profile).program()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("seed", type=int)
    ap.add_argument("--profile", default=None, choices=PROFILES)
    ap.add_argument("-o")
    ap.add_argument("--calls", help="also write the calls file here")
    a = ap.parse_args()
    src, calls = generate(a.seed, a.profile)
    if a.o:
        open(a.o, "w").write(src)
    else:
        sys.stdout.write(src)
    if a.calls:
        open(a.calls, "w").write("".join(f"{fn} {' '.join(args)}\n" for fn, args in calls))


if __name__ == "__main__":
    main()
