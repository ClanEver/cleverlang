#!/usr/bin/env python3
"""Differential check: json.clvr in Clever's reference interpreter against model.py.

Small inputs only (the interpreter runs every vector operation lane by lane): for each,
json_validate, json_minify and json_parse are called through `clever run --calls`, and the
result, the minified bytes, the tape words and the string bytes must equal the model's.

  check_model.py --compiler .lake/build/bin/clever [--count 400]
"""
import argparse
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import model  # noqa: E402
from check import rand_value, ws  # noqa: E402


def arr(xs):
    return "[" + ",".join(str(x) for x in xs) + "]"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--compiler", type=Path, required=True)
    ap.add_argument("--count", type=int, default=400)
    o = ap.parse_args()
    rng = random.Random(77)
    cases = [b"", b" ", b"0", b"-0", b"1.5e3", b"true", b"nul", b"\"\"", b"[]", b"{}", b"[1,]",
             b'{"a":1}', b'{"a" 1}', b'"\\u00e9\\ud83d\\ude00"', b'"\\ud800"', b'"a\\qb"',
             b'"tab\there"', b"\"\xff\"", b"\"\xe2\x82\xac\"", b"[" * 3 + b"]" * 3,
             b'["' + b"x" * 70 + b'"]', b"  " * 40 + b"[1, 2]", b'"\\\\\\""', b"12345678901234567890",
             b"-9223372036854775808", b"18446744073709551616", b"[1 2]", b'{"a":[true,false,null]}']
    while len(cases) < o.count:
        d = (ws(rng) + rand_value(rng, 3) + ws(rng)).encode()
        if len(d) <= 150:
            cases.append(d)
        if rng.random() < 0.3 and d:
            m = bytearray(d)
            m[rng.randrange(len(m))] = rng.choice(b'{}[],:"\\ 0e.-tx\x80')
            cases.append(bytes(m))
    calls = []
    for d in cases:
        n = len(d)
        calls.append(f"json_validate {arr(d)} {arr([0] * (n + 320))} {arr([0] * 2048)}")
        calls.append(f"json_minify {arr(d)} {arr([0] * (n + 320))}")
        calls.append(f"json_parse {arr(list(d) + [0xA5] * 64)} {n} {arr([0] * (n + 320))} "
                     f"{arr([0] * (2 * n + 4))} {arr([0] * (2 * n + 64))} {arr([0] * 2048)}")
    with tempfile.NamedTemporaryFile("w", suffix=".calls", delete=False) as f:
        f.write("\n".join(calls) + "\n")
        path = f.name
    out = subprocess.check_output([str(o.compiler), "run", str(HERE / "json.clvr"), "--calls", path],
                                  text=True)
    # per call a header `>>> CODE NOUT NERR ...`, then NOUT lines of stdout and NERR of stderr
    lines, results, i = out.splitlines(), [], 0
    while i < len(lines):
        code, nout, nerr = (int(x) for x in lines[i].split()[1:4])
        results.append((code, "\n".join(lines[i + 1:i + 1 + nout])))
        i += 1 + nout + nerr
    assert len(results) == len(calls), (len(results), len(calls))
    bad = 0

    def field(text, name):
        m = re.search(r"^" + name + r" = \[([^\]]*)\]", text, re.M)
        return [int(x) for x in m.group(1).split(",")] if m and m.group(1).strip() else []

    for k, d in enumerate(cases):
        want = model.tape(d)
        (c1, v), (c2, m), (c3, p) = results[3 * k:3 * k + 3]
        problems = []
        if c1 or v.splitlines()[0] != ("true" if want else "false"):
            problems.append(f"validate {v.splitlines()[:1]}")
        mm = model.minify(d)
        mlen = int(m.splitlines()[0])
        got = None if mlen == (1 << 64) - 1 else bytes(field(m, "out")[:mlen])
        if c2 or got != mm:
            problems.append(f"minify {got!r} want {mm!r}")
        words = int(p.splitlines()[0])
        if c3 or (words != 0) != (want is not None):
            problems.append(f"parse returned {words}")
        elif want:
            if field(p, "tape")[:words] != want[0]:
                problems.append("tape differs")
            if bytes(field(p, "strs")[:len(want[1])]) != want[1]:
                problems.append("strings differ")
        if problems:
            bad += 1
            print("FAIL", d, problems)
    print(f"{'FAIL' if bad else 'PASS'} {len(cases)} inputs x 3 exports in the interpreter "
          f"against model.py ({bad} mismatches)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
