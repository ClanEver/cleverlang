#!/usr/bin/env python3
"""A user's method may have any name.

`a.sub(b)` on a record is the record's method, not the slice view, `w.parse(i)` in a loop is a
call, not the body of a `par for`. This compiles one program (`PROGRAM`, with `METHOD` for the
method's name) under every name the compiler gives a meaning to: built-in methods, views and
statics, intrinsics, and the words it uses itself in generated names. The program declares the
method in every way (record member, extension, trait impl, default trait method, type
parameter, enum, value class, generic record, heap types) and calls it in every expression
position and on every kind of receiver. Its C must be the C of the same program with a name
that means nothing, name for name.

    python3 tests/names/check.py [NAME...]
"""
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CLEVER = os.environ.get("CLEVER", os.path.join(ROOT, ".lake", "build", "bin", "clever"))
OUT = os.path.join(ROOT, "out", "names")
NEUTRAL = "zork"

NAMES = """
sub len get set push pop lane withLane chunks chunksExact elements swap swapWith fill copyFrom
toU8 toU64 toU128 toI64 toF32 toF64 truncU8 checkedU32 min max abs sqrt rsqrt pow share append
clear resize resizeUninit truncate toBuf makeUnique utf8 compareTo codepoints contains remove
update add isSome isNull isOk isErr ok unwrapOr load store storeLe storeBe storePartial loadLe
loadLe32 loadBe64 storeLe64 fetchAdd fetchSub compareAndSwap send receive start await range fast
exact toBits fma records rotl rotr select clz ctz mulHi mulWide addCarry subBorrow byteSwap eq ne
lt compare hash show copyRange getLe32 pushLe32 fromBits fromUtf8 maxLane laneMask
anyNonZero blend shuffle splat from addSat minS countBits concat eor3 old result encode decode
par par0 parse partial parallel impl checked new spawn body thunk0 ghost inv measure mono drop
clone line apply plus minus times div rem not rangeTo value main init field dispatch atomic
locked lock unlock yield sched
""".split()

# names an extension or member may not take on some type (SPEC-v3 §1.2), and what is reported
RESERVED = {
    "copy": "extension `R1.copy` would hide the built-in method `copy` of R1; choose another name",
}

PROGRAM = '''
fun idf(x: U64): U64 = x
fun arr2(a: &Array<U64, 2>): U64 = a[0] *% 3u64 +% a[1]
fun two(x: U64): (U64, U64) = (x, x +% 1u64)
fun bump(p: &mut U64, k: U64) { p = p +% k }
fun ap(x: U64, g: (U64) -> U64): U64 = g(x) +% g(x +% 1u64)

// a record member: two scalar arguments (the shape of the view X.sub(offset, count))
data R1(val v: U64) {
  fun METHOD(&this, a: U64, b: U64): U64 = this.v +% a *% 7u64 +% b
  fun inside(&this, y: U64): U64 = idf(this.METHOD(y, this.METHOD(1u64, 2u64))) +% this.METHOD(y, y)
}
data Holder(val w: R1, val k: U64)
const C1: R1 = R1(17u64)
const CA: Array<R1, 2> = [R1(1u64), R1(2u64)]
fun mk(x: U64): R1 = R1(x)

export fun positions(x: U64, y: U64): U64 {
  val w = R1(x)
  var t = w.METHOD(y, 1u64)
  t = w.METHOD(t, 2u64)
  t +%= w.METHOD(t, 3u64)
  val a = [w.METHOD(y, 1u64), w.METHOD(1u64, y)]
  val (p, q) = two(w.METHOD(y, 5u64))
  var z = [x, y, 1u64, 2u64]
  bump(z[w.METHOD(y, 1u64) & 3u64], w.METHOD(1u64, 1u64))
  if (w.METHOD(y, 1u64) > 5u64 && w.METHOD(x, 1u64) != 77u64) { t = t +% 1u64 }
  when (w.METHOD(y, 0u64) & 3u64) {
    0u64 -> { t = t +% w.METHOD(1u64, 1u64) }
    else -> { t = t ^ w.METHOD(2u64, 1u64) }
  }
  var n = 0u64
  while (n < 3u64 && w.METHOD(n, 1u64) > n) decreases (3u64 - n) { n = n + 1u64 }
  for (i in 0u64 until w.METHOD(y, 1u64) & 3u64) { t = t +% w.METHOD(i, t) }
  val s = "a${w.METHOD(y, 1u64)}b"
  val o: U64? = w.METHOD(y, 4u64)
  par for (i, e in z.elements()) { e = e +% w.METHOD(i, 1u64) }
  if (t == 9u64) { return w.METHOD(t, 1u64) }
  t +% arr2(a) +% p *% q +% z[0] +% z[3] +% n +% s.len +% (o ?: 0u64) +% (1u64 << (w.METHOD(y, 1u64) & 7u64))
    +% ap(y) { e -> idf(w.METHOD(e, w.METHOD(e, 1u64))) }
}

export fun receivers(x: U64, y: U64, r: &R1, m: &mut R1, h: &Holder, ar: &Array<R1, 2>): U64 {
  val opt: R1? = null
  val ow = mk(x)
  val bl = if (x > 3u64) ow.METHOD(1u64, 2u64) else R1(y).METHOD(y, 2u64)
  idf(r.METHOD(y, 1u64)) +% idf(m.METHOD(r.METHOD(1u64, 2u64), y)) +% idf(h.w.METHOD(y, 1u64))
    +% idf(ar[1].METHOD(y, ar[y & 1u64].METHOD(y, 2u64))) +% idf(mk(x).METHOD(y, 1u64))
    +% idf(R1(x).METHOD(y, 1u64)) +% idf((ow).METHOD(y, 1u64)) +% idf(C1.METHOD(y, CA[1].METHOD(1u64, y)))
    +% bl +% (opt?.METHOD(y, 1u64) ?: 3u64) +% ow.inside(y) +% Holder(ow, 1u64).w.METHOD(1u64, y)
}

// a trait method over This: an impl for a record and for U64, a default method, a type
// parameter, a generic record
trait Arith {
  fun METHOD(&this, o: &This): This
  fun num(&this): U64
  fun mk(x: U64): This
  fun dflt(&this, o: &This): U64 = this.METHOD(this.METHOD(o)).num()
}
data R2(val v: U64)
impl Arith for R2 {
  fun METHOD(&this, o: &R2): R2 = R2(this.v -% o.v *% 3u64)
  fun num(&this): U64 = this.v
  fun mk(x: U64): R2 = R2(x)
}
impl Arith for U64 {
  fun METHOD(&this, o: &U64): U64 = this *% 5u64 -% o
  fun num(&this): U64 = this
  fun mk(x: U64): U64 = x
}
data Pair2<T>(val a: T, val b: T)
fun <T: Arith> tail(a: T, b: T): T = a.METHOD(b)
fun <T: Arith> nested(a: T, b: T): T = a.METHOD(a.METHOD(T.mk(1u64))).METHOD(b.METHOD(a))
fun <T: Arith> inPair(p: &Pair2<T>, i: U64): T {
  val z = [p.a, p.b.METHOD(p.a)]
  p.a.METHOD(p.b.METHOD(z[i & 1u64].METHOD(z[0])))
}
export fun generic(x: U64, y: U64): U64 {
  val a = R2(x)
  val b = R2(y)
  tail<R2>(a, b).v +% nested<R2>(a, b).v +% a.dflt(b) +% a.METHOD(a.METHOD(b).METHOD(b)).v
    +% inPair<R2>(Pair2<R2>(a, b), y).v +% nested<U64>(x, y) +% inPair<U64>(Pair2<U64>(x, y), x)
    +% x.METHOD(y.METHOD(x)) +% Pair2<R2>(a.METHOD(b), b).a.v
}

// an extension that changes its receiver: the only statement of a loop body
data R3(val v: U64)
fun R3.METHOD(&mut this, a: U64) { this = R3(this.v *% 3u64 +% a) }
export fun loops(n: U64): U64 {
  var w = R3(1u64)
  var z = [R3(1u64), R3(2u64), R3(n)]
  for (i in 0u64 until n) { w.METHOD(i) }
  for (i in 0u64 until 3u64) { z[i].METHOD(i) }
  w.v +% z[0].v +% z[1].v *% 3u64 +% z[2].v *% 5u64
}

// enums (a heap one too) and a value class
enum E { A(val w: R1), B(val k: U64),
  fun METHOD(&this, a: U64, b: U64): U64 = when (this) {
    is E.A -> idf(this.w.METHOD(a, b))
    is E.B -> this.k +% a
  }
}
enum L { Nil, Cons(val x: U64, val rest: L),
  fun METHOD(&this, a: U64, b: U64): U64 decreases (a) = when (this) {
    is L.Cons -> this.x +% (if (a > 0u64) idf(this.rest.METHOD(a - 1u64, b)) else b)
    L.Nil -> b
  }
}
value class V(val v: U64) { fun METHOD(this, a: U64): V = V(this.v -% a) }
export fun enums(x: U64, y: U64): U64 {
  val e = if (x > 3u64) E.A(R1(x)) else E.B(x)
  val l = L.Cons(x, L.Cons(y, L.Nil))
  val t = when (e) {
    is E.A -> idf(e.w.METHOD(y, e.w.METHOD(1u64, 2u64)))
    is E.B -> e.METHOD(y, 1u64)
  }
  t +% idf(e.METHOD(e.METHOD(1u64, y), 3u64)) +% idf(l.METHOD(5u64, l.METHOD(1u64, 2u64)))
    +% V(x).METHOD(V(y).METHOD(1u64).v).v
}

// records that hold a buffer, results that are buffers, elements of a Buf
data R4(val b: Bytes) {
  fun METHOD(&this, a: U64, n: U8): Bytes {
    var r = Bytes()
    r.push(this.b[a])
    r.push(n)
    r
  }
}
fun blen(b: &Bytes): U64 = b.len +% (if (b[0] == 3u8) 1u64 else 2u64)
fun viaRef(w: &R4, y: U8): U64 = blen(w.METHOD(1u64, y))
export fun heap(x: U64, c: U8): U64 {
  var b = Bytes()
  b.push(3u8)
  b.push(c)
  val w = R4(b)
  val q = w.METHOD(0u64, c)
  var rs = Buf<R1>()
  rs.push(R1(x))
  rs.push(R1(x +% 1u64))
  var s = blen(q) +% blen(q.sub(1u64, 1u64)) +% blen(w.METHOD(1u64, c)) +% viaRef(w, c)
  for (r in rs) { s = s +% idf(r.METHOD(x, r.METHOD(1u64, 2u64))) }
  for (i in 0u64 until rs.len) { s = s +% idf(rs[i].METHOD(x, rs[i].METHOD(1u64, 2u64))) }
  s
}

// contracts and laws
data R5(val v: U64) { fun METHOD(this, a: U64, b: U64): U64 = this.v & a & b }
fun contract(w: R5, a: U64): U64
  requires w.METHOD(a, 3u64) < 4u64
  ensures result == w.METHOD(a, w.METHOD(a, 7u64))
= w.METHOD(a, w.METHOD(a, 7u64))
law small(w: R5, a: U64): w.METHOD(a, w.METHOD(a, 1u64)) <= 1u64
  proof by bv
export fun contracts(x: U64, y: U64): U64 = contract(R5(x), y)

// a task calls it
export suspend fun task(x: U64): U64 {
  val w = R1(x)
  var t = 0u64
  scope {
    val c = spawn { w.METHOD(1u64, 2u64) }
    t = c.await() +% idf(w.METHOD(3u64, 4u64))
  }
  t +% w.METHOD(t, 1u64)
}
'''


def compile_(name, program=PROGRAM):
    """The C of the program under a method name, or its diagnostics."""
    src = os.path.join(OUT, f"names_{name}.clvr")
    open(src, "w").write(program.replace("METHOD", name))
    r = subprocess.run([CLEVER, "c", src, "-o", src + ".c"], capture_output=True, text=True)
    if r.returncode != 0:
        return False, re.sub(r"^\S+\.clvr:", "", r.stderr.strip())
    return True, open(src + ".c").read()


def main():
    os.makedirs(OUT, exist_ok=True)
    names = sys.argv[1:] or NAMES
    ok, control = compile_(NEUTRAL)
    if not ok:
        print(f"the program does not compile with the method name `{NEUTRAL}`:\n{control}")
        return 1
    bad = 0
    with ThreadPoolExecutor(int(os.environ.get("JOBS", "4"))) as ex:
        for name, (ok, text) in zip(names, ex.map(compile_, names)):
            # (both sides renamed: the name may occur in the C for other reasons)
            want = control.replace(name, NEUTRAL)
            if not ok:
                print(f"method name `{name}`: {text.splitlines()[0]}")
                bad = 1
            elif text.replace(name, NEUTRAL) != want:
                a, b = text.replace(name, NEUTRAL).split("\n"), want.split("\n")
                d = next(((x, y) for x, y in zip(a, b) if x != y), ("", ""))
                print(f"method name `{name}`: the C differs from the one for `{NEUTRAL}`:\n"
                      f"  {d[0].strip()[:150]}\n  {d[1].strip()[:150]}")
                bad = 1
        for name, want in RESERVED.items():
            ok, text = compile_(name)
            if ok or want not in text:
                print(f"method name `{name}`: expected the error {want!r}, got {text[:200]!r}")
                bad = 1
    if not bad:
        print(f"method names: {len(names)} names compile to the code of `{NEUTRAL}`")
    return bad


if __name__ == "__main__":
    sys.exit(main())
