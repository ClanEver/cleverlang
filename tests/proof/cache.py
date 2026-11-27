#!/usr/bin/env python3
"""The proof cache of `clever prove` (SPEC-v1 §11.4; Clever/Proof/Cache.lean, DepKey.lean).

    tests/proof/cache.py          the laws of Clever's kernel and `@noabort` (no Lean)
    tests/proof/cache.py --lean   the laws Lean proves (starts Lean several times)

Each edit of a program is proven with the cache of the unedited one (`--incremental`), and:

* an edit of something a law does not depend on, of comments or layout: every verdict is from
  the cache;
* an edit of something it depends on (a callee, directly or not, a constant, the order of a
  record's fields, a clause, a lemma, an invariant, an impl behind a trait call, an imported
  file): a miss, and a law the edit breaks is reported FAILED;
* for every edit the verdicts are those of a run with an empty cache.

Then: damaged, truncated, renamed and forged entries, another compiler, the shared directory
(`CLEVER_PROVE_CACHE`), and that a run which writes a manifest takes no kernel verdict from any
cache. The time of an all-cached run is printed; only a generous bound is asserted, what counts
is the number of hits.
"""
import concurrent.futures
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
os.chdir(ROOT)
CLEVER = os.environ.get("CLEVER", os.path.join(ROOT, ".lake/build/bin/clever"))
LEAN = "--lean" in sys.argv
OUT = os.path.join("out", "proof-cache-test" + ("-lean" if LEAN else ""))
SRC = "tests/proof/cache"
fails = 0
done = 0


def check(what, ok, detail=""):
    global fails, done
    done += 1
    if not ok:
        fails += 1
        print(f"FAIL {what}" + (f"\n{detail}" if detail else ""))


class Run:
    """One `clever prove`: the exit code, and per law its status word and whether it is cached."""

    def __init__(self, path, cache, incremental=True, shared=None, clever=None, env=None, extra=()):
        e = dict(os.environ, CLEVER_PROVE_STATS="1", CLEVER_KERNEL_TIMES="1")
        e.pop("CLEVER_PROVE_CACHE", None)
        if shared:
            e["CLEVER_PROVE_CACHE"] = shared
        e.update(env or {})
        args = [clever or CLEVER, "prove", path, "--cache", cache, *extra]
        if incremental:
            args.append("--incremental")
        elif "-o" not in extra and "--verify" not in extra:
            args += ["-o", os.path.join(OUT, "manifest.json")]
        t = time.time()
        p = subprocess.run(args, capture_output=True, text=True, env=e)
        self.secs = time.time() - t
        self.code, self.out, self.err = p.returncode, p.stdout, p.stderr
        self.status, self.cached = {}, set()
        for l in self.out.splitlines():
            m = re.match(r"(proven \([^)]*\)|proven-native|proven|unproven|FAILED|noabort) +(\S+)", l)
            if m:
                name = m.group(2).rstrip(":")
                st = m.group(1)
                if st == "noabort":
                    st = "noabort FAILED" if "FAILED" in l else "noabort"
                self.status[name] = st
                if re.search(r"cached\]?$|\(cached\)$", l):
                    self.cached.add(name)
        self.lean_ran = "; Lean" in self.out and " ran" in self.out

    def missed(self):
        return {n for n, s in self.status.items() if s != "unproven"} - self.cached


def fresh(name):
    d = os.path.join(OUT, name)
    shutil.rmtree(d, ignore_errors=True)
    return d


def write(name, text):
    p = os.path.join(OUT, name)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    open(p, "w").write(text)
    return p


def edit(text, *pairs):
    for old, new in pairs:
        assert text.count(old) >= 1, old
        text = text.replace(old, new, 1)
    return text


def entries(cache):
    return sorted(os.path.join(cache, f) for f in os.listdir(cache) if f.endswith(".json"))


def key_of(fields):
    """`Proof.keyOf`: length-prefixed, so that no two lists of fields have one encoding."""
    b = f"[{len(fields)}]".encode()
    for f in fields:
        f = f.encode()
        b += f"{len(f)}:".encode() + f
    return "sha256:" + hashlib.sha256(b).hexdigest()


def forge(path, change):
    """Rewrite an entry and give it the digest of its new fields: what somebody who can write
    the directory can do."""
    j = json.load(open(path))
    change(j)
    fs = ["clever-cache-entry-v1", j["kind"], j["key"], str(len(j["entries"]))]
    for e in j["entries"]:
        fs += [e["name"], e["kind"], "-" if e["function"] is None else "f", e["function"] or "",
               e["key"], e["status"], str(len(e["axioms"])), *e["axioms"], e["message"]]
    j["sum"] = key_of(fs + j["lines"])
    json.dump(j, open(path, "w"))


def same_as_fresh(runs):
    """Each (what, program, run): the verdicts are those of a run with an empty cache."""
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        fs = pool.map(lambda i: Run(runs[i][1], fresh(f"cache_fresh{i}")), range(len(runs)))
        for (what, _, r), f in zip(runs, fs):
            check(f"{what}: the verdicts are those of a run with an empty cache",
                  r.status == f.status and r.code == f.code,
                  f"cached {r.code} {r.status}\nfresh  {f.code} {f.status}\n{f.err}")


# name, edits, laws that must miss and come out FAILED, laws that must be hits
KERNEL_EDITS = [
    ("an unrelated function", [("x +% 1u32", "x +% 2u32")], [], "all"),
    ("a new function and law", [("fun unrelated", "fun extra(x: U32): U32 = inner(x)\n\nfun unrelated")], [], "all"),
    ("an unrelated function removed", [("fun unrelated(x: U32): U32 = x +% 1u32\n", "")], [], "all"),
    ("comments and layout",
     [("// The program", "// An edited comment\n//\n// The program"),
      ("= inner(x) +% LIMIT", "=\n    // a comment inside\n    inner( x )   +%   LIMIT // and after"),
      ("ensures result <= 10u32", "ensures   result  <=  10u32"),
      ("  var s = 0u64", "\n\n  // the sum\n  var s = 0u64")], [], "all"),
    ("a callee's body", [("= p.a\n", "= p.b\n")], ["firstOf"], ["outerBound", "appLen", "clampTwice"]),
    ("a callee's callee", [("x & 7u32", "x & 15u32")], ["outerBound"], ["firstOf", "appLen", "clampTwice"]),
    ("a constant", [("LIMIT: U32 = 10u32", "LIMIT: U32 = 11u32")], ["outerBound", "clamp.ensures.0"], ["firstOf", "appLen"]),
    ("the order of a record's fields", [("val a: U32, val b: U32", "val b: U32, val a: U32")], ["firstOf"], ["outerBound", "appLen"]),
    ("a record's field names swapped in the reader", [("data P(val a: U32, val b: U32)", "data P(val b: U32, val a: U32)"),
      ("this.a & 3u32", "this.b & 3u32")], ["firstOf"], ["outerBound"]),
    ("an ensures clause", [("ensures result <= 10u32", "ensures result <= 9u32")], ["clamp.ensures.0"], ["firstOf", "outerBound"]),
    ("a law's statement", [("outer(x) <= 17u32", "outer(x) <= 16u32")], ["outerBound"], ["firstOf"]),
    ("a lemma", [("law clampLow(x: U32): clamp(x) <= 10u32", "law clampLow(x: U32): clamp(x) <= 9u32")],
     ["clampLow", "clampUsed"], ["firstOf", "outerBound", "appLen"]),
    ("a lemma of a data law", [("len(app(a, b)) == len(a) +% len(b)", "len(app(a, b)) == len(a) +% len(a)")],
     ["appLen"], ["firstOf", "outerBound", "clampTwice"]),
    ("the order of an enum's variants", [("  Nil,\n  Cons(val head: U8, val tail: L)", "  Cons(val head: U8, val tail: L),\n  Nil")],
     [], ["firstOf", "outerBound", "clampTwice"]),
    ("a recursive function", [("1u64 +% len(xs.tail)", "xs.head.toU64() +% len(xs.tail)")], [], ["firstOf", "outerBound"]),
    ("a recursive function, broken", [("L.Cons(a.head, app(a.tail, b))", "L.Cons(a.head, L.Cons(a.head, app(a.tail, b)))")],
     ["appLen"], ["firstOf", "outerBound"]),
    ("an impl behind a trait call", [("this.a & 3u32", "this.a & 7u32")], ["sizedP"], ["outerBound", "appLen"]),
    ("a loop invariant", [("invariant (s == sumTo(b, i))", "invariant (s == sumTo(b, i) +% 1u64)")],
     ["sum.invariant.0"], ["firstOf", "outerBound", "appLen"]),
    ("a loop's body", [("s = s +% b[i].toU64()", "s = s +% b[i].toU64() +% 1u64")], ["sum.invariant.0"], ["firstOf", "outerBound"]),
    ("a function the invariant calls", [("sumTo(b, n - 1u64) +% b", "sumTo(b, n - 1u64) +% 1u64 +% b")], ["sum.invariant.0"], ["firstOf"]),
    # the same words in another order
    ("a parameter that shadows a constant", [("fun outer(x: U32): U32 = inner(x) +% LIMIT", "fun outer(limit: U32): U32 = inner(limit) +% limit")],
     ["outerBound"], ["firstOf", "clampTwice"]),
    ("a constant that takes a function's place", [("= inner(x) +% LIMIT", "= inner(LIMIT) +% x")], ["outerBound"], ["firstOf"]),
    ("two functions with their names exchanged",
     [("fun inner(x: U32): U32 = x & 7u32", "fun unrelated(x: U32): U32 = x & 7u32"),
      ("fun unrelated(x: U32): U32 = x +% 1u32", "fun inner(x: U32): U32 = x +% 1u32")], ["outerBound"], ["firstOf"]),
    ("a law's parameters exchanged", [("law firstOf(x: U32, y: U32)", "law firstOf(y: U32, x: U32)")], [], ["outerBound"]),
    ("a script", [("law outerBound(x: U32): outer(x) <= 17u32\n  proof by bv", "law outerBound(x: U32): outer(x) <= 17u32\n  proof by rfl")],
     ["outerBound"], ["firstOf"]),
    ("a requires clause", [("fun inner(x: U32): U32 = x & 7u32", "fun inner(x: U32): U32\n  requires x < 8u32\n  = x & 7u32")],
     ["outerBound"], ["firstOf", "appLen"]),
]


def kernel():
    base = open(f"{SRC}/base.clvr").read()
    cache = fresh("cache")
    p = write("p.clvr", base)
    r0 = Run(p, cache)
    laws = {n for n, s in r0.status.items() if s != "unproven"}
    check("the program proves", r0.code == 0 and "FAILED" not in r0.out and len(laws) >= 11, r0.out + r0.err)
    check("the first run takes nothing from the cache", not r0.cached, r0.out)
    r1 = Run(p, cache)
    check("the second run takes everything from the cache", not r1.missed() and r1.status == r0.status, r1.out)
    check("an all-cached run is fast", r1.secs < 5, f"{r1.secs:.2f} s")
    print(f"all cached: {r1.secs * 1000:.0f} ms, the first run {r0.secs * 1000:.0f} ms")
    print("  " + "; ".join(l for l in r1.err.splitlines() if l.startswith("prove:")))
    runs = []
    for i, (what, edits, broken, hits) in enumerate(KERNEL_EDITS):
        path = write(f"edit{i}.clvr", edit(base, *edits))
        r = Run(path, cache)
        if hits == "all":
            hits = laws
        check(f"{what}: hits", set(hits) <= r.cached, f"missed {sorted(set(hits) - r.cached)}\n{r.out}{r.err}")
        for l in broken:
            check(f"{what}: {l} is a miss", l not in r.cached, r.out)
            check(f"{what}: {l} is FAILED", r.status.get(l) == "FAILED", r.out)
        check(f"{what}: exit code", r.code == (4 if broken else r.code), r.out)
        runs.append((what, path, r))
    same_as_fresh(runs)
    check("the first program is still cached", not Run(p, cache).missed())

    # an imported file
    write("pkg/clever.toml", '[package]\nname = "pkg"\n')
    b = write("pkg/b.clvr", "package pkg\n\nfun helper(x: U32): U32 = x & 7u32\n\nfun idle(x: U32): U32 = x\n")
    a = write("pkg/a.clvr", "package pkg\n\nlaw small(x: U32): helper(x) <= 7u32\n  proof by bv\n")
    Run(a, cache)
    check("an imported file, unchanged: a hit", "small" in Run(a, cache).cached)
    write("pkg/b.clvr", open(b).read().replace("fun idle(x: U32): U32 = x\n", "fun idle(x: U32): U32 = x +% 1u32\n"))
    check("an unrelated function of an imported file: a hit", "small" in Run(a, cache).cached)
    write("pkg/b.clvr", open(b).read().replace("x & 7u32", "x & 15u32"))
    r = Run(a, cache)
    check("a function of an imported file: a miss, FAILED", r.status.get("small") == "FAILED" and "small" not in r.cached, r.out + r.err)

    # what a run that writes a manifest takes from the cache: nothing that decides a kernel law
    r = Run(p, cache, incremental=False)
    check("a manifest run rechecks every kernel law", not r.cached and "kernel" in r.err and "(0 of " in r.err, r.err)
    check("a manifest run uses the certificates", "certificate from the cache" in r.err and "solver" not in r.err, r.err)
    check("a manifest run uses the proof objects", all(f"kernel: {n}: proof object from the cache" in r.err
          for n in ("firstOf", "appLen", "appLenComm", "sizedP", "sum.ensures.0", "sum.invariant.0.step")), r.err)
    man = json.load(open(os.path.join(OUT, "manifest.json")))
    check("the manifest is that of an empty cache", (Run(p, fresh("cache_m"), incremental=False), True)[1]
          and man == json.load(open(os.path.join(OUT, "manifest.json"))))
    check("--incremental writes no manifest, and takes no -o / --verify / --via",
          all(subprocess.run([CLEVER, "prove", p, "--incremental", *x], capture_output=True).returncode == 2
              for x in (["-o", "m.json"], ["--verify", "m.json"], ["--via", "lean"])))
    # forged verdicts: only a run that licenses nothing believes one
    bad = fresh("cache_bad")
    Run(p, bad)
    for f in entries(bad):
        forge(f, lambda j: [e.update(status="failed", message="forged") for e in j["entries"]])
    r = Run(p, bad)
    check("(the forgeries are read by --incremental)", "FAILED" in r.status.values(), r.out)
    r = Run(p, bad, incremental=False)
    check("a manifest run ignores forged kernel verdicts", r.status == r0.status and r.code == 0, r.out)
    check("--verify ignores the cache", Run(p, bad, incremental=False, extra=["--verify", os.path.join(OUT, "manifest.json")]).code == 0)

    # damaged entries
    def spoil(how):
        d = fresh("cache_spoilt")
        shutil.copytree(cache_good, d)
        for f in entries(d):
            how(d, f)
        r = Run(p, d)
        return r
    cache_good = fresh("cache_good")
    Run(p, cache_good)
    for what, how in [
        ("truncated", lambda d, f: open(f, "r+").truncate(os.path.getsize(f) // 2)),
        ("empty", lambda d, f: open(f, "w").close()),
        ("not JSON", lambda d, f: open(f, "wb").write(b"\x00\xff\xfe garbage")),
        ("a changed status", lambda d, f: open(f, "r+").write(open(f).read().replace("proven", "failed"))),
        ("a changed name", lambda d, f: (lambda t: open(f, "w").write(t))(open(f).read().replace('"name":"', '"name":"z'))),
        ("another key inside", lambda d, f: (lambda t: open(f, "w").write(t))(re.sub(r"sha256:[0-9a-f]", "sha256:0", open(f).read()))),
    ]:
        r = spoil(how)
        check(f"{what} entries are misses", not r.cached and r.status == r0.status, r.out + r.err)
    # an entry under another entry's name
    d = fresh("cache_spoilt")
    shutil.copytree(cache_good, d)
    fs = entries(d)
    texts = [open(f).read() for f in fs]
    for f, t in zip(fs, texts[1:] + texts[:1]):
        open(f, "w").write(t)
    r = Run(p, d)
    check("entries under each other's names are misses", not r.cached and r.status == r0.status, r.out)
    # damaged proofs: searched for again
    d = fresh("cache_spoilt")
    shutil.copytree(cache_good, d)
    proofs = sorted(f for f in os.listdir(d) if f.endswith(".proof"))
    check("(there are proof objects)", len(proofs) >= 3, str(proofs))
    ptexts = [open(os.path.join(d, f)).read() for f in proofs]
    for f, t in zip(proofs, ptexts[1:] + ptexts[:1]):
        open(os.path.join(d, f), "w").write(t)
    for f in os.listdir(d):
        if f.endswith(".lrat"):
            open(os.path.join(d, f), "w").write("1 0 1 0\n")
    r = Run(p, d, incremental=False)
    check("wrong proofs and certificates are refused, and found again", r.status == r0.status and "solver" in r.err, r.out + r.err)

    # another compiler: the same program but for a byte at the end of the file
    other = os.path.join(OUT, "clever-other")
    shutil.copyfile(CLEVER, other)
    with open(other, "ab") as f:
        f.write(b"\n")
    os.chmod(other, 0o755)
    if subprocess.run([other, "hash", p], capture_output=True).returncode != 0:
        print("skip: this host does not run a changed executable")
    else:
        r = Run(p, cache, clever=other)
        check("another compiler: every verdict is a miss", not r.cached and r.status == r0.status, r.out)
    os.remove(other)

    # the shared directory
    shared = fresh("shared")
    Run(p, fresh("cache_a"), shared=shared)
    r = Run(p, fresh("cache_b"), shared=shared)
    check("--incremental reads the shared directory", not r.missed(), r.out)
    r = Run(p, fresh("cache_c"))
    check("without CLEVER_PROVE_CACHE it is not read", not r.cached)
    r = Run(p, fresh("cache_d"), shared=shared, incremental=False)
    check("a manifest run takes certificates from it, no verdicts",
          "certificate from the cache" in r.err and "(0 of " in r.err and r.status == r0.status, r.err)
    for f in entries(shared):
        os.remove(f)
    r = Run(p, cache, shared=shared)
    check("the local directory comes first", not r.missed())
    os.chmod(shared, 0o555)
    r = Run(write("q.clvr", base.replace("7u32", "6u32")), fresh("cache_e"), shared=shared)
    check("a shared directory that cannot be written is left alone", r.code == 0, r.out + r.err)
    os.chmod(shared, 0o755)
    check("no temporary files are left", not [f for d in ("cache", "shared") for f in os.listdir(os.path.join(OUT, d)) if f.startswith(".tmp")])
    # writers of the same entries at once
    d = fresh("cache_race")
    ps = [subprocess.Popen([CLEVER, "prove", p, "--cache", d, "--incremental"], stdout=subprocess.PIPE, stderr=subprocess.PIPE) for _ in range(4)]
    codes = [q.communicate() and q.returncode for q in ps]
    check("four writers of one cache", codes == [0] * 4 and not Run(p, d).missed(), str(codes))

    # @noabort: the whole program is the key
    nb = open(f"{SRC}/noabort.clvr").read()
    cache = fresh("cache_nb")
    n = write("n.clvr", nb)
    r0 = Run(n, cache)
    check("@noabort holds", r0.code == 0 and r0.status.get("look") == "noabort" and "look" not in r0.cached, r0.out + r0.err)
    check("@noabort: a hit", "look" in Run(n, cache).cached)
    check("@noabort: a comment, a hit", "look" in Run(write("n.clvr", "// more\n\n" + nb), cache).cached)
    r = Run(write("n.clvr", edit(nb, ("x +% 1u64", "x +% 2u64"))), cache)
    check("@noabort: any other edit, a miss", r.status.get("look") == "noabort" and "look" not in r.cached, r.out)
    r = Run(write("n.clvr", edit(nb, ("x & 3u64", "x & 7u64"))), cache)
    check("@noabort: a broken callee", r.status.get("look") == "noabort FAILED" and r.code == 4, r.out)
    r = Run(write("n.clvr", edit(nb, ("    proof by bv\n", ""))), cache)
    check("@noabort: without the fact it rests on", r.status.get("look") == "noabort FAILED" and r.code == 4, r.out)
    write("n.clvr", nb)
    r = Run(n, cache, incremental=False)
    check("@noabort is computed in a manifest run", r.status.get("look") == "noabort" and not r.cached, r.out)


LEAN_EDITS = [
    ("an unrelated function", [("x *% 3u64", "x *% 5u64")], [], False),
    ("comments and layout", [("// The program", "// Edited\n\n// The program"), ("= inc(inc(x))", "=\n  inc( inc( x ) ) // twice"),
      ("fun first", "\n\n// the first\nfun first")], [], False),
    ("a new declaration", [("fun unrelated", "data Q(val z: U8)\n\nfun extra(q: Q): U8 = q.z\n\nfun unrelated")], [], False),
    ("a callee's callee", [("x +% 1u64\n\nfun twice", "x +% 3u64\n\nfun twice")], ["twiceIs"], True),
    ("the order of a record's fields", [("val a: U64, val b: U64", "val b: U64, val a: U64")], ["firstIs"], True),
    ("the statement of a kernel law a Lean proof uses", [("law incKernel(x: U64): inc(x) == x +% 1u64", "law incKernel(x: U64): inc(x) >= 0u64")],
     ["incLean"], True),
    ("the proof of a kernel law a Lean proof uses", [("  proof by bv\n", "  proof by decide\n")], ["incKernel", "incLean"], False),
    ("a proof", [("delta first\n    exact beq_self_eq_true _", "delta first\n    exact beq_self_eq_true y")], ["firstIs"], True),
]


def lean():
    base = open(f"{SRC}/lean.clvr").read()
    cache = fresh("cache")
    p = write("l.clvr", base)
    r0 = Run(p, cache, incremental=False)
    check("the program proves with Lean", r0.code == 0 and r0.lean_ran and len(r0.status) == 4 and "FAILED" not in r0.out, r0.out + r0.err)
    r = Run(p, cache, incremental=False)
    check("a second run does not start Lean", not r.lean_ran and r.status == r0.status, r.out)
    print(f"all cached: {r.secs * 1000:.0f} ms, with Lean {r0.secs * 1000:.0f} ms")
    for what, edits, broken, runs in LEAN_EDITS:
        path = write("l.clvr", edit(base, *edits))
        r = Run(path, cache, incremental=False)
        check(f"{what}: Lean {'runs' if runs else 'is not started'}", r.lean_ran == runs, r.out + r.err)
        for l in broken:
            check(f"{what}: {l} is FAILED", r.status.get(l) == "FAILED", r.out)
        if not broken:
            check(f"{what}: the verdicts", r.status == r0.status, r.out)
    # one opaque proof text: every key is the whole model
    opaque = base + "\nlaw viaTactic(x: U64): x == x\n  proof by lean:\n    intro x\n    run_tac pure ()\n    exact beq_self_eq_true _\n"
    o = write("o.clvr", opaque)
    r = Run(o, cache, incremental=False)
    check("an opaque proof: Lean runs", r.lean_ran, r.out + r.err)
    check("... and is cached as a whole", not Run(o, cache, incremental=False).lean_ran)
    r = Run(write("o.clvr", opaque.replace("x *% 3u64", "x *% 5u64")), cache, incremental=False)
    check("an opaque proof: an unrelated edit runs Lean again", r.lean_ran, r.out)
    # the shared directory never gives a manifest run a verdict
    shared = fresh("shared")
    write("l.clvr", base)
    Run(p, fresh("cache_a"), incremental=False, shared=shared)
    r = Run(p, fresh("cache_b"), incremental=False, shared=shared)
    check("a manifest run takes no Lean verdict from the shared directory", r.lean_ran, r.out)
    r = Run(p, fresh("cache_c"), shared=shared)
    check("--incremental does", not r.lean_ran and r.status == r0.status, r.out)
    # a proof that uses a law without naming it (`clever_eq_laws` builds `Eq.lawful$T`): an edit
    # that changes the key of `Eq.reflexive<T>` but not that of `Eq.lawful<T>` (a function named
    # like a word of the prelude) cuts the lawful proof out of the model of the next run. The
    # laws stay proven, as with an empty cache, and stay so on a run from that cache.
    eq = ("data Pair(val lo: U64, val hi: U8)\nimpl Eq for Pair {\n"
          "  fun eq(&this, other: &Pair): Bool = this.lo == other.lo && this.hi == other.hi\n"
          "  law reflexive proof by lean: clever_eq_laws\n  law symmetric proof by lean: clever_eq_laws\n"
          "  law transitive proof by lean: clever_eq_laws\n}\n\nfun get(x: U64): U64 = x +% 1u64\n\n"
          "export fun same(a: U64, b: U64): Bool = Pair(a, 1u8) == Pair(b, 1u8)\n")
    ec = fresh("cache_eq")
    e0 = Run(write("e.clvr", eq), ec, incremental=False)
    check("built law names: the program proves", e0.code == 0 and "FAILED" not in e0.out, e0.out + e0.err)
    e1 = Run(write("e.clvr", eq.replace("fun get(", "fun traps(")), ec, incremental=False)
    check("built law names: a renamed function leaves every law proven", e1.code == 0 and "FAILED" not in e1.out, e1.out + e1.err)
    e2 = Run(os.path.join(OUT, "e.clvr"), ec, incremental=False)
    check("built law names: ... and so does the next run, from the cache",
          e2.code == 0 and "FAILED" not in e2.out and not e2.lean_ran, e2.out + e2.err)
    # the compiler is in the key
    other = os.path.join(OUT, "clever-other")
    shutil.copyfile(CLEVER, other)
    with open(other, "ab") as f:
        f.write(b"\n")
    os.chmod(other, 0o755)
    if subprocess.run([other, "hash", p], capture_output=True).returncode == 0:
        check("another compiler: Lean runs", Run(p, cache, incremental=False, clever=other).lean_ran)
    os.remove(other)


os.makedirs(OUT, exist_ok=True)
(lean if LEAN else kernel)()
print(f"PROOF CACHE OK ({done} checks)" if fails == 0 else f"{fails} of {done} checks FAILED")
sys.exit(1 if fails else 0)
