#!/usr/bin/env python3
"""bench/jsonstd: the whitespace of a JSON text outside its strings, and its minified form.

  wsruns.py FILE...             per file: bytes, tokens, whitespace runs by length, and how
                                many of the parser's whitespace tests (one before every token)
                                meet no whitespace, one byte, or a longer run
  wsruns.py --minify FILE OUT   FILE without the whitespace outside strings (nothing else
                                changes: numbers and escapes keep their text)

A token is a structural character, a string, a number or a literal: `jsonParse` of
lib/std/json.clvr calls `jsonWs` once before each. Used by run.py for its `.min` rows.
"""
import sys
from collections import Counter

WS = b" \t\n\r"


def scan(data):
    """(minified bytes, Counter of run lengths before a token (0 included), tokens)"""
    out = bytearray()
    runs = Counter()
    i, n, tokens = 0, len(data), 0
    while i < n:
        j = i
        while j < n and data[j] in WS:
            j += 1
        if j >= n:
            break
        runs[j - i] += 1
        tokens += 1
        i = j
        c = data[i]
        if c == 0x22:
            j = i + 1
            while data[j] != 0x22:
                j += 2 if data[j] == 0x5C else 1
            j += 1
        elif c in b"{}[],:":
            j = i + 1
        else:
            j = i
            while j < n and data[j] not in b" \t\n\r{}[],:\"":
                j += 1
        out += data[i:j]
        i = j
    return bytes(out), runs, tokens


def main():
    a = sys.argv[1:]
    if a and a[0] == "--minify":
        out, _, _ = scan(open(a[1], "rb").read())
        open(a[2], "wb").write(out)
        return
    for path in a:
        data = open(path, "rb").read()
        out, runs, tokens = scan(data)
        ws = len(data) - len(out)
        one = runs[1]
        longer = sum(v for k, v in runs.items() if k > 1)
        print(f"{path}: {len(data)} bytes, {ws} whitespace ({100 * ws / len(data):.1f}%), "
              f"{tokens} tokens")
        print(f"  tests meeting no whitespace {runs[0]} ({100 * runs[0] / tokens:.1f}%), one byte "
              f"{one} ({100 * one / tokens:.1f}%), a longer run {longer} "
              f"({100 * longer / tokens:.1f}%)")
        hist = sorted((k, v) for k, v in runs.items() if k > 0)
        buckets = Counter()
        for k, v in hist:
            b = k if k <= 4 else ("5-16" if k <= 16 else ("17-64" if k <= 64 else "65+"))
            buckets[b] += v
        print("  runs by length: " + ", ".join(f"{k}: {v}" for k, v in buckets.items()))
        top = sorted(hist, key=lambda kv: -kv[1])[:8]
        print("  most common lengths: " + ", ".join(f"{k}: {v}" for k, v in top))


if __name__ == "__main__":
    main()
