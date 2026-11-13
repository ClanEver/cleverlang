#!/usr/bin/env python3
"""Tests of the law tools (SPEC-v1 §11.6). Run through tests/tools/run.sh."""
import json
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CLEVER = os.path.join(ROOT, ".lake", "build", "bin", "clever")
OUT = os.path.join(ROOT, "out", "tools")
CASES = "tests/tools/cases"
LAWS = "examples/goldilocks_laws.clv"
LAZY = "examples/poseidon2_lazy.clv"

failures = []


def sh(args, timeout=600):
    p = subprocess.run(args, cwd=ROOT, capture_output=True, text=True, timeout=timeout)
    return p.returncode, p.stdout, p.stderr


def check(name, ok, detail=""):
    print(f"  {'ok  ' if ok else 'FAIL'} {name}" + (f"  ({detail})" if detail and not ok else ""))
    if not ok:
        failures.append(name)


def mutate(src, name, old, new):
    """A copy of `src` with the one line `old` replaced by `new`."""
    text = open(os.path.join(ROOT, src)).read()
    assert text.count(old + "\n") == 1, f"pattern not found exactly once: {old!r}"
    path = os.path.join(OUT, name)
    open(path, "w").write(text.replace(old + "\n", new + "\n"))
    return path


# The planted bugs of proofs/check.sh: (file, description, line, replacement, a law that must fail)
PLANTED = [
    (LAWS, "canon keeps p itself", "fun canon(x: U64): U64 = if (x >= P) { x - P } else { x }",
     "fun canon(x: U64): U64 = if (x > P) { x - P } else { x }", "canon_lt"),
    (LAWS, "add carry off by one", "    s + EPSILON", "    s + EPSILON + 1", "add_spec"),
    (LAWS, "sub borrow off by one", "    d - EPSILON", "    d - EPSILON + 1", "sub_spec"),
    (LAWS, "reduce128 drops 2^96 term", "  var t0 = lo -% hiHi", "  var t0 = lo", "reduce128_spec"),
    (LAZY, "exp7Raw computes x^6", "  mulRaw(x3, x4)", "  mulRaw(x2, x4)", "exp7Raw_spec"),
]


def section_test():
    print("== clever test")
    # mlkem768.clv imports keccak.clv: `clever test` expands imports like `clever run`
    for src in (LAWS, LAZY, "examples/goldilocks_contracts.clv", "lib/crypto/mlkem768.clv"):
        code, out, err = sh([CLEVER, "test", src])
        check(f"{src}: every law passes", code == 0 and "FAIL" not in out and "untested law" not in out,
              out[-300:] + err)
    for i, (src, desc, old, new, law) in enumerate(PLANTED):
        path = mutate(src, f"planted{i}.clv", old, new)
        code, out, _ = sh([CLEVER, "test", path])
        check(f"planted bug `{desc}`: counterexample for {law}",
              code == 4 and f"FAIL law {law}:" in out, out[-300:])
    fx = f"{CASES}/test_laws.clv"
    code, out, _ = sh([CLEVER, "test", fx])
    check("fixture exits 4", code == 4)
    want = {
        "ok law inc.ensures.0": "an `ensures` whose body traps on some inputs passes",
        "FAIL law divides.ensures.0: evaluating the claim traps (division by zero)":
            "an `ensures` whose clause traps fails",
        "ok law bump.ensures.0": "`old` and the value at exit",
        "FAIL law bump.ensures.1: claim is false": "a false `ensures` fails",
        "untested law narrow.ensures.0: requires too narrow for random testing":
            "a narrow `requires` is reported untested",
        "FAIL law sum_no_overflow: evaluating the claim traps (overflow)": "a law that traps fails",
        "ok law two (1 inputs)": "a law without parameters runs once",
        "ok law first_is_first": "array parameters",
        "FAIL law not_magic: claim is false\n  a = 3735928559": "literal edge values are tried",
    }
    for text, name in want.items():
        check(name, text in out, out)
    # seeds are reproducible, and the rerun line reproduces the failure
    a = sh([CLEVER, "test", fx, "--seed", "7"])
    b = sh([CLEVER, "test", fx, "--seed", "7"])
    c = sh([CLEVER, "test", LAWS, "--seed", "7", "--json"])
    d = sh([CLEVER, "test", LAWS, "--seed", "8", "--json"])
    check("the same seed gives the same report", a == b)
    check("--json parses and lists every law", len(json.loads(c[1])["laws"]) == 10)
    check("another seed still passes", json.loads(d[1])["laws"][0]["status"] == "ok")
    code, out, _ = sh([CLEVER, "test", fx, "--law", "bump.ensures.1", "--seed", "7", "--n", "50"])
    check("--law runs one law", code == 4 and out.count(" law ") == 1 and "--seed 7 --n 50" in out, out)
    code, _, err = sh([CLEVER, "test", fx, "--law", "nope"])
    check("an unknown law is a usage error", code == 2 and "no law named" in err)
    code, _, err = sh([CLEVER, "test", "tests/cases/err_parse.clv"])
    check("a compile error exits 1", code == 1)


def section_heap():
    print("== clever test over heap values")
    # heap values (SPEC-v3 §2.12, §7.2): Bytes, String, records and optionals holding them,
    # recursive enums; the derived codec of a heap record is tested on generated values
    code, out, _ = sh([CLEVER, "test", f"{CASES}/test_heap_laws.clv", "--n", "200"])
    check("heap fixture exits 4", code == 4, out)
    for law in ("appendLen", "utf8Valid", "namedLen", "mirrorSize"):
        check(f"heap law {law} passes", f"ok law {law} (" in out, out)
    for law in ("Codec<Scale>.roundtrip<Packet>", "Codec<Scale>.canonical<Packet>",
                "Codec<Scale>.roundtrip<Tx>", "Codec<Scale>.canonical<Tx>"):
        code, out2, _ = sh([CLEVER, "test", f"{CASES}/test_heap_codec.clv", "--law", law, "--n", "300"])
        check(f"derived heap codec law {law} passes", code == 0 and f"ok law {law} (" in out2, out2)
    # the compiled Map (a B+tree, SPEC-v3 §17.1) against the laws the model proves (§2.10),
    # on small maps and on maps with internal nodes
    code, out3, _ = sh([CLEVER, "test", "tests/cases/heap_map_laws.clv", "--n", "40"])
    check("map laws pass on the compiled map", code == 0 and "8 laws: 8 ok" in out3, out3)
    for law, cex in (("shortBytes", "  b = x\""), ("noEuro", "  s = \""), ("someShort", "  o = Some(x\""),
                     ("smallTree", "  t = Tree.Node("), ("listTotal", "  xs = List.Cons(x\"")):
        check(f"heap law {law} fails with a counterexample",
              f"FAIL law {law}: claim is false\n{cex}" in out, out)


def strip_spec_laws(src, name):
    """A copy of `src` without the laws named `*_spec` (a law runs to the next top-level line)."""
    out, skip = [], False
    for line in open(os.path.join(ROOT, src)).read().split("\n"):
        if line.startswith("law "):
            skip = line.split("(")[0].endswith("_spec")
        elif line and not line[0].isspace():
            skip = False
        if not skip:
            out.append(line)
    path = os.path.join(OUT, name)
    open(path, "w").write("\n".join(out))
    return path


def section_mutate():
    print("== clever spec-mutate")
    res = os.path.join(OUT, "goldilocks_laws.mutants.json")
    code, out, err = sh([CLEVER, "spec-mutate", LAWS, "-o", res])
    check("goldilocks_laws: no mutant survives", code == 0 and "SURVIVED" not in out, out[-400:] + err)
    r = json.load(open(res))
    by = {f["name"]: f for f in r["functions"]}
    for fn in ("canon", "add", "sub", "reduce128", "mul"):
        f = by[fn]
        check(f"goldilocks_laws: every non-equivalent mutant of {fn} is killed by a law",
              f["survived"] == 0 and f["killedByVectorOnly"] == 0 and f["killed"] > 0, str(f))
    check("the result file lists what is not pinned", r["unpinned"] == [] and r["laws"] == 10)
    weak = strip_spec_laws(LAWS, "goldilocks_no_spec.clv")
    code, out, _ = sh([CLEVER, "spec-mutate", weak, "--no-vectors"])
    check("without the _spec laws mutants survive (exit 5)", code == 5 and "SURVIVED" in out, out[-300:])
    check("a survivor comes with an input that tells it apart",
          "differs on: " in out and "original: " in out and "mutant: " in out)
    # every kind of change, on a fixture
    fx = f"{CASES}/mutants.clv"
    code, out, _ = sh([CLEVER, "spec-mutate", fx, "--all"])
    check("fixture: exit 5", code == 5)
    for change in ["`a +% b` -> `a -% b`", "condition `c && !(a < b)` -> `true`",
                   "condition `c && !(a < b)` -> `false`", "swap the branches of `if (c && !(a < b))`",
                   "`c && !(a < b)` -> `c || !(a < b)`", "`!(a < b)` -> `a < b`", "`a < b` -> `a <= b`",
                   "`x ^ 3` -> `x & 3`", "`x ^ 3` -> `x | 3`", "`3` -> `4`", "`3` -> `2`",
                   "delete `x = ..`", "`rotl(x, 5)` -> `rotl(5, x)`", "`5` -> `6`",
                   "delete `out[..] = ..`", "`x +%= ..` -> `x -%= ..`", "delete `x +%= ..`",
                   "`sub2(x, a)` -> `sub2(a, x)`"]:
        check(f"fixture: mutant {change}", f"  {change}\n" in out, out[:200])
    check("fixture: a pinned function has no survivor",
          "function pick" in out and "mutants 3: killed 3," in out)
    check("fixture: an unpinned function has only survivors", "mutants 23: killed 0," in out)
    code, out, _ = sh([CLEVER, "spec-mutate", fx, "--fn", "pick"])
    check("--fn restricts the run and exits 0 when all are killed",
          code == 0 and "function mix" not in out and "total: 3 mutants" in out)
    a = sh([CLEVER, "spec-mutate", fx, "--max", "10", "--seed", "3"])
    b = sh([CLEVER, "spec-mutate", fx, "--max", "10", "--seed", "3"])
    c = sh([CLEVER, "spec-mutate", fx, "--max", "10", "--seed", "4"])
    check("--max samples, reproducibly per seed",
          a == b and "total: 10 mutants (sampled from 27)" in a[1] and a[1] != c[1], a[1][-200:])
    # a recorded call catches what no law does, and says so
    code, out, _ = sh([CLEVER, "spec-mutate", "examples/goldilocks_contracts.clv", "--all"])
    check("a mutant only a vector catches is reported apart from the laws",
          code == 0 and "killed by a vector only 5" in out and "no law fails; caught by `addAny" in out,
          out[-300:])


def section_equiv():
    print("== clever equiv")
    fx = f"{CASES}/equiv.clv"

    def equiv(src, f, g, *extra, timeout="30"):
        return sh([CLEVER, "equiv", src, f, g, "--timeout", timeout, *extra])

    code, out, _ = equiv(fx, "canon", "canonRewritten")
    check("canon against a rewritten canon is proven", code == 0 and out.startswith("proven by "), out)
    check("a kernel-only proof is not reported as native", "native" not in out, out)
    code, out, _ = equiv(fx, "canon", "canonMasked")
    check("canon against a branch-free canon is proven", code == 0 and out.startswith("proven by "), out)
    code, out, _ = equiv(fx, "triple", "tripleShift")
    check("a bv_decide proof is reported as native",
          code == 0 and "(native: the Lean compiler is trusted)" in out, out)
    code, out, _ = equiv(fx, "add", "addRaw")
    check("add against addRaw: counterexample", code == 4 and "counterexample: add and addRaw differ" in out, out)
    code, out, _ = equiv(fx, "twice", "twiceBut")
    check("a difference only the SAT solver finds is confirmed in the interpreter",
          code == 4 and "x = 6148914691236517207" in out, out)
    code, _, err = equiv(fx, "canon", "other")
    check("different signatures are a usage error", code == 2 and "different signatures" in err, err)
    a = equiv(fx, "add", "addRaw", "--seed", "7")
    b = equiv(fx, "add", "addRaw", "--seed", "7")
    check("seeds are reproducible", a == b)
    for f, g in (("perm_chain_out", "perm_chain_out_fast"), ("perm_chain_xor", "perm_chain_xor_fast")):
        code, out, _ = equiv("examples/poseidon2.clv", f, g, "--n", "200", timeout="20")
        check(f"Poseidon2 {f} against {g}: unknown", code == 6 and out.startswith("unknown: "), out)


SECTIONS = {"test": section_test, "heap": section_heap, "mutate": section_mutate,
            "equiv": section_equiv}


def main():
    os.makedirs(OUT, exist_ok=True)
    names = sys.argv[1:] or list(SECTIONS)
    for n in names:
        if n not in SECTIONS:
            sys.exit(f"unknown section {n}; sections: {' '.join(SECTIONS)}")
        SECTIONS[n]()
    if failures:
        print(f"FAILED: {len(failures)} check(s)")
        sys.exit(1)
    print("ALL OK")


if __name__ == "__main__":
    main()
