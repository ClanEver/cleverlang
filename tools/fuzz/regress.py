#!/usr/bin/env python3
"""Run the fuzz regressions (tests/fuzz/regressions/*.clv) on every target.

    python3 tools/fuzz/regress.py [NAME ...]

Each NAME.clv has a NAME.expect in the tests/cases format (`>>> fn args` + the expected
`clever run` output). A regression passes when the program builds on every target, the
interpreter, the Lean model and the interpreter on the optimized C / wasm Flow print the
expected blocks, and C (-O0, -O2, sanitizers) and both wasm routes (`clever wasm` and
`clever wasm --direct`), optimized and `--no-opt`, agree
with them (trap / value). The header comment of each file records what
the compiler did when the regression was found. Prints one line per file; exit 1 if
any fails, except the open ones listed in tests/fuzz/regressions/OPEN (bug not fixed yet),
which are reported as `open`. An open one that passes also fails the run, so that OPEN
stays accurate (remove its name once the bug is fixed).
"""
import os
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import backends  # noqa: E402

DIR = os.path.join(backends.ROOT, "tests", "fuzz", "regressions")


def parse_expect(path):
    calls, cur = [], None
    for line in open(path).read().splitlines():
        if line.startswith(">>> "):
            words = line[4:].split()
            cur = [words[0], words[1:], []]
            calls.append(cur)
        elif cur is not None:
            cur[2].append(line)
    return [(fn, args, "\n".join(out)) for fn, args, out in calls]


def open_names():
    path = os.path.join(DIR, "OPEN")
    if not os.path.exists(path):
        return set()
    return {line.split("#", 1)[0].strip() for line in open(path)} - {""}


def main(argv):
    names = argv or sorted(f[:-4] for f in os.listdir(DIR) if f.endswith(".clv"))
    opened = open_names()
    bad = 0
    for n in names:
        src = os.path.join(DIR, n + ".clv")
        exp = parse_expect(os.path.join(DIR, n + ".expect"))
        calls = [(fn, args) for fn, args, _ in exp]
        work = tempfile.mkdtemp(prefix="clvregress")
        res = backends.run_all(src, calls, backends.OPT_TARGETS + ("lean",), work)
        mm = backends.compare(calls, [w for _, _, w in exp], res)
        if mm:
            bad += n not in opened
            kinds = sorted({k for k, *_ in mm})
            print(f"{'open' if n in opened else 'FAIL'} {n}: {', '.join(kinds)}")
            for k, i, want, got in mm[:6]:
                where = "" if i is None else f" [{calls[i][0]} {' '.join(calls[i][1])}]"
                print(f"     {k}{where}: want {want!r} got {backends.short(got, 160)!r}")
        elif n in opened:
            bad += 1
            print(f"FAIL {n}: passes but is listed in OPEN (remove it there)")
        else:
            print(f"ok   {n}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
