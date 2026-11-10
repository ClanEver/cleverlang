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
    for src in (LAWS, LAZY, "examples/goldilocks_contracts.clv"):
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


SECTIONS = {"test": section_test}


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
