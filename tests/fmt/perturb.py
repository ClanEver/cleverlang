#!/usr/bin/env python3
"""Scramble the horizontal layout of a .clvr file without changing its tokens, for the
`clever fmt` tests (SPEC-v3 §7.5): `fmt(perturb(x)) == fmt(x)` must hold for every file.

Only lines that hold code and nothing the formatter keeps verbatim are touched: lines with
a comment, a string or byte-string literal, an attribute, or inside a `proof by` (or `exists by`) block or a
block comment are left alone. On the others the indentation becomes 0..9 spaces and every
run of spaces inside the line becomes 1..3 spaces (whitespace is only ever widened or
moved, never removed between two tokens, so no two tokens can merge).

  python3 tests/fmt/perturb.py SEED < in.clvr > out.clvr
"""
import random
import re
import sys


def perturb(text, seed):
    rng = random.Random(seed)
    out = []
    proof_indent = None
    depth = 0
    for line in text.split("\n"):
        stripped = line.lstrip(" ")
        indent = len(line) - len(stripped)
        if proof_indent is not None:
            if stripped and indent <= proof_indent:
                # the line that ends a proof block keeps its indentation: indented deeper it
                # would join the block (the lexer ends the block by indentation)
                proof_indent = None
                out.append(line)
                # it may start the next proof block itself (`law .. proof by bv` after another)
                if re.search(r"\b(proof|exists)\s+by\b", line) or re.search(r"(^|\s)proof\s*$", line):
                    proof_indent = indent
                continue
            else:
                out.append(line)
                continue
        if depth > 0 or "/*" in line or "*/" in line:
            # block comments nest; a line inside or touching one is left alone
            k = 0
            while k < len(line) - 1:
                two = line[k:k + 2]
                if two == "//" and depth == 0:
                    break
                if two == "/*":
                    depth += 1
                    k += 2
                elif two == "*/" and depth > 0:
                    depth -= 1
                    k += 2
                else:
                    k += 1
            out.append(line)
            continue
        # `exists by` (SPEC-v3 §4.7) starts a proof block like `proof by`, and so does `proof`
        # alone at the end of a line (a loop invariant's `start by` / `step by` block, §9.7)
        if re.search(r"\b(proof|exists)\s+by\b", line) or re.search(r"(^|\s)proof\s*$", line):
            proof_indent = indent
            out.append(line)
            continue
        if not stripped or "//" in line or '"' in line or "@" in line:
            out.append(line)
            continue
        body = re.sub(r" +", lambda m: " " * rng.randint(1, 3), stripped)
        out.append(" " * rng.randint(0, 9) + body)
    return "\n".join(out)


if __name__ == "__main__":
    sys.stdout.write(perturb(sys.stdin.read(), int(sys.argv[1])))
