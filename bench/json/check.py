#!/usr/bin/env python3
"""Correctness of bench/json before any timing: the native build of json.clvr (through
`bench dump`, with guard pages after every input) against the independent model of
model.py, Python's json module and simdjson.

  check.py --bench out/json/bench --suite JSONTestSuite/test_parsing --files DIR... [--quick]

For every input: json_validate = model.validate; json_minify = model.minify (also = the
minify of simdjson wherever that succeeds); json_parse's tape and strings = model.tape,
and the value the tape describes = Python's json.loads. The inputs: every file of
JSONTestSuite's test_parsing (every y_ must be accepted, every n_ rejected; the i_
decisions are listed), the benchmark files, random documents, documents shifted across
every offset of a 64-byte block, every truncation of some documents, single-byte
mutations, deep nesting around the depth limit and every length from 0 to 200 bytes.
"""
import argparse
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import model  # noqa: E402

sys.setrecursionlimit(20000)


def rand_string(rng):
    parts = []
    for _ in range(rng.randrange(0, 12)):
        k = rng.randrange(12)
        if k < 5:
            parts.append(rng.choice(["a", "hello", " ", "x y", "0", "{}", "[,]", ":", "é", "€", "😀", "日本"]))
        elif k == 5:
            parts.append(rng.choice(['\\"', "\\\\", "\\/", "\\b", "\\f", "\\n", "\\r", "\\t"]))
        elif k == 6:
            parts.append("\\u%04x" % rng.choice([0, 0x1F, 0x41, 0xE9, 0x20AC, 0xFFFF, 0x7FF, 0x800]))
        elif k == 7:
            parts.append("\\uD83D\\uDE00")
        elif k == 8:
            parts.append("\\" * rng.randrange(1, 5) * 2)
        elif k == 9:
            parts.append(rng.choice(["\\uDC00", "\\uD800", "\\uD800x", "\\uD800\\u0041"]))
        else:
            parts.append("".join(rng.choice("abcdefghijklmnopqrstuvwxyz0123456789 ") for _ in range(rng.randrange(1, 40))))
    return '"' + "".join(parts) + '"'


def rand_number(rng):
    k = rng.randrange(10)
    if k == 0:
        return str(rng.choice([0, -0, 1, -1, 2**63 - 1, -2**63, 2**63, 2**64 - 1, 2**64, -2**63 - 1, 10**20, 12345678901234567890]))
    if k == 1:
        return rng.choice(["-0", "0.0", "1e5", "1E+5", "-1e-5", "0.5e0", "123.456", "1.7976931348623157e308", "5e-324", "1e400"])
    if k < 6:
        return str(rng.randrange(-10**6, 10**6))
    if k < 8:
        return repr(rng.uniform(-1e6, 1e6))
    return str(rng.randrange(0, 10**rng.randrange(1, 25)))


def ws(rng):
    return "".join(rng.choice(" \t\n\r") for _ in range(rng.choice([0, 0, 0, 1, 1, 2, 5])))


def rand_value(rng, depth):
    k = rng.randrange(10 if depth < 6 else 6)
    if k < 2:
        return rand_string(rng)
    if k < 4:
        return rand_number(rng)
    if k == 4:
        return rng.choice(["true", "false", "null"])
    if k == 5:
        return rng.choice(["[]", "{}", "[ ]", "{ }"])
    if k < 8:
        return "[" + ",".join(ws(rng) + rand_value(rng, depth + 1) + ws(rng) for _ in range(rng.randrange(1, 6))) + "]"
    return "{" + ",".join(ws(rng) + rand_string(rng) + ws(rng) + ":" + ws(rng) + rand_value(rng, depth + 1) + ws(rng)
                          for _ in range(rng.randrange(1, 6))) + "}"


def generated(rng, quick):
    """(name, bytes) of every generated input."""
    out = []
    docs = [(ws(rng) + rand_value(rng, 0) + ws(rng)).encode() for _ in range(200 if quick else 2000)]
    out += [("random-%d" % i, d) for i, d in enumerate(docs)]
    # a document shifted through every offset of a block, and padded to lengths around
    # every multiple of 64 up to 320
    base = b'{"a":"x\\"y\\\\","b":[1,-2.5e3,true,null],"c":"\\u00e9\\ud83d\\ude00 \xe2\x82\xac"}'
    for k in range(0, 130):
        out.append(("shift-%d" % k, b" " * k + base))
        out.append(("shift-str-%d" % k, b'"' + b"a" * k + b'\\\\\\"' + b"b" * (k % 7) + b'"'))
    for target in range(1, 321):
        d = b'["' + b"s" * max(0, target - 4) + b'"]'
        out.append(("len-%d" % target, d[:max(target, 0)] if target < 4 else d))
    # every byte string of lengths 0 .. 200 over a small alphabet
    alphabet = b'{}[],:" \\tfnu0123456789-.eE\x80\xc3\xa9'
    for n in range(0, 201):
        for r in range(2 if quick else 6):
            out.append(("alpha-%d-%d" % (n, r), bytes(rng.choice(alphabet) for _ in range(n))))
    # every truncation of some documents
    for i, d in enumerate(docs[:6 if quick else 30]):
        for n in range(len(d) + 1):
            out.append(("trunc-%d-%d" % (i, n), d[:n]))
    # single-byte mutations
    for i in range(500 if quick else 6000):
        d = bytearray(rng.choice(docs))
        if d:
            d[rng.randrange(len(d))] = rng.choice(alphabet + bytes([rng.randrange(256)]))
        out.append(("mutate-%d" % i, bytes(d)))
    # nesting around the depth limit, and a long run of backslashes across blocks
    for depth in (1, 2, 63, 64, 65, 1023, 1024, 1025, 2000):
        out.append(("deep-array-%d" % depth, b"[" * depth + b"]" * depth))
        out.append(("deep-object-%d" % depth, b'{"k":' * depth + b"0" + b"}" * depth))
        out.append(("deep-mixed-%d" % depth, b"".join(b"[" if j % 2 else b'{"":' for j in range(depth)) +
                    b"1" + b"".join(b"]" if j % 2 else b"}" for j in reversed(range(depth)))))
        out.append(("deep-unclosed-%d" % depth, b"[" * depth))
    for n in range(0, 140):
        out.append(("backslashes-%d" % n, b'["' + b"\\" * n + b'"]'))
    # numbers for the double conversion: random significands of 1 to 20 digits with
    # exponents over the whole range, the halfway points between neighbouring doubles,
    # subnormals and the largest values
    import struct
    hard = ["2.2250738585072011e-308", "2.2250738585072014e-308", "4.9406564584124654e-324",
            "2.4703282292062327e-324", "2.4703282292062328e-324", "1.7976931348623157e308",
            "1.7976931348623158e308", "1.7976931348623159e308", "9007199254740993.0", "0.1",
            "1e23", "8.98846567431158e307", "4.35679146518e-311", "123456789012345678e-20",
            "7.2057594037927933e16", "1.00000000000000011102230246251565404236316680908203125",
            "5e-324", "1e-400", "-0.0", "0e9999999999", "1e308", "1e309", "-1e-7",
            "10000000000000000000000", "1.8446744073709552e19", "18446744073709551615.0"]
    for k in range(60 if quick else 400):
        nums = list(hard) if k == 0 else []
        while len(nums) < 2000:
            r = rng.random()
            if r < 0.3:
                d = rng.choice([1.0, -1.0]) * rng.uniform(0, 1) * 10 ** rng.randrange(-330, 309)
                bits = struct.unpack("<Q", struct.pack("<d", abs(d)))[0]
                lo = struct.unpack("<d", struct.pack("<Q", bits))[0]
                hi = struct.unpack("<d", struct.pack("<Q", min(bits + 1, 0x7FEFFFFFFFFFFFFF)))[0]
                from decimal import Decimal
                mid = (Decimal(lo) + Decimal(hi)) / 2
                nums.append(("%.17e" % d) if r < 0.15 else format(mid, ".25e"))
            else:
                digits = "".join(rng.choice("0123456789") for _ in range(rng.randrange(1, 21)))
                dot = rng.randrange(0, len(digits) + 1)
                txt = (digits[:dot] or "0") + ("." + digits[dot:] if dot < len(digits) else ".0")
                txt = txt.lstrip("0") or "0"
                if txt.startswith("."):
                    txt = "0" + txt
                nums.append(rng.choice(["", "-"]) + txt + "e" + str(rng.randrange(-345, 312)))
        out.append(("numbers-%d" % k, ("[" + ",".join(nums) + "]").encode()))
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--bench", type=Path, required=True)
    ap.add_argument("--suite", type=Path, required=True, help="JSONTestSuite's test_parsing directory")
    ap.add_argument("--files", type=Path, nargs="*", default=[], help="benchmark files")
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--seed", type=int, default=20261114)
    o = ap.parse_args()
    rng = random.Random(o.seed)
    inputs = [("suite/" + p.name, p.read_bytes()) for p in sorted(o.suite.glob("*.json"))]
    inputs += [("file/" + p.name, p.read_bytes()) for p in o.files]
    inputs += generated(rng, o.quick)
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        paths = []
        for i, (name, data) in enumerate(inputs):
            p = tmp / ("in%d" % i)
            p.write_bytes(data)
            paths.append(str(p))
        (tmp / "list").write_text("\n".join(paths) + "\n")
        res = tmp / "res"
        res.mkdir()
        lines = subprocess.check_output([str(o.bench), "dump", str(tmp / "list"), str(res)], text=True).splitlines()
        assert len(lines) == len(inputs), (len(lines), len(inputs))
        fails, counts, idecisions, sj_disagree = [], {}, [], []
        n_valid = n_min_sj = 0
        for (name, data), line in zip(inputs, lines):
            i, cv, sv, words, sjmin_ok, cmlen, smlen = line.split()
            stem = res / i

            def fail(what):
                fails.append("%s: %s (input %r)" % (name, what, data[:120]))
            want = model.tape(data)
            valid = want is not None
            if (cv == "1") != valid:
                fail("validate %s, model %s" % (cv, valid))
            if (int(words) != 0) != valid:
                fail("parse %s words, model valid=%s" % (words, valid))
            if (sv == "1") != valid:
                sj_disagree.append((name, sv == "1"))
            m = model.minify(data)
            got_min = (stem.with_suffix(".min").read_bytes() if (stem.with_suffix(".min")).exists() else None)
            if int(cmlen) < 0:
                got_min = None
            if got_min != m:
                fail("minify %r, model %r" % (got_min and got_min[:80], m and m[:80]))
            if sjmin_ok == "1" and m is not None:
                n_min_sj += 1
                if stem.with_suffix(".smin").read_bytes() != m:
                    fail("minify differs from simdjson's")
            if valid and int(words):
                n_valid += 1
                tw = stem.with_suffix(".tape").read_bytes()
                got = [int.from_bytes(tw[k:k + 8], "little") for k in range(0, len(tw), 8)]
                strs = stem.with_suffix(".strs").read_bytes()
                if got != want[0]:
                    k = next(k for k in range(min(len(got), len(want[0])) + 1)
                             if k >= len(got) or k >= len(want[0]) or got[k] != want[0][k])
                    fail("tape differs at word %d" % k)
                elif strs[:len(want[1])] != want[1]:
                    fail("string buffer differs")
                else:
                    try:
                        if model.decode(got, strs, data) != model.python_value(data):
                            fail("tape value differs from json.loads")
                    except RecursionError:
                        pass
            if name.startswith("suite/"):
                kind = name[6]
                counts.setdefault(kind, [0, 0])
                counts[kind][0 if cv == "1" else 1] += 1
                if kind == "y" and cv != "1":
                    fail("JSONTestSuite y_ rejected")
                if kind == "n" and cv == "1":
                    fail("JSONTestSuite n_ accepted")
                if kind == "i":
                    idecisions.append((name[6:], cv == "1", sv == "1"))
    for f in fails[:40]:
        print("FAIL", f)
    y, n = counts.get("y", [0, 0]), counts.get("n", [0, 0])
    print("JSONTestSuite: y_ %d accepted of %d, n_ %d rejected of %d, i_ %d accepted of %d" % (
        y[0], sum(y), n[1], sum(n), sum(1 for _, a, _ in idecisions if a), len(idecisions)))
    for name, a, s in idecisions:
        print("  %-55s %s%s" % (name, "accepted" if a else "rejected", "" if a == s else "  (simdjson: %s)" % ("accepted" if s else "rejected")))
    print("inputs: %d; valid with tapes compared: %d; minify also equal to simdjson's: %d" % (len(inputs), n_valid, n_min_sj))
    acc = [n for n, a in sj_disagree if a]
    rej = [n for n, a in sj_disagree if not a]
    print("simdjson's DOM parse (not compared, for information) rejects %d inputs the RFC 8259 "
          "model accepts and accepts %d it rejects%s" % (len(rej), len(acc), (": " + ", ".join(acc[:12])) if acc else ""))
    if fails:
        print("FAIL: %d mismatches" % len(fails))
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
