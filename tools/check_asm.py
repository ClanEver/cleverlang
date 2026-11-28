#!/usr/bin/env python3
"""Assembly expectations: pin the instruction selection a performance claim rests on.

Each tests/asm/NAME.toml names a Clever source, an exported function and what its arm64
assembly (`clever c` + clang -O3 -S) must look like. Owners add checks by adding a file;
this tool does not change (SPEC-v1 §13.2).

  source   = "tests/cases/carry_basic.clvr"   # relative to the repository root
  function = "add4"                           # an exported function
  arch     = "arm64"                          # the check is skipped on other machines
  flags    = ["-O3"]                          # optional clang flags (default -O3)
  [count]   adds = 1                          # exact number of each mnemonic
  [max]     cset = 0                          # upper bounds
  [min]     adcs = 3                          # lower bounds
  sequence = ["adds", "adcs", "adcs", "adcs"] # these appear in this order ...
  nothing_between = ["cset"]                  # ... with none of these in between
  forbid   = ["bl"]                           # mnemonics that must not occur at all
  no_branches = true                          # no conditional branch (b.cc, cbz, tbz, ...)

  python3 tools/check_asm.py            # every tests/asm/*.toml
  python3 tools/check_asm.py add4 mont  # some of them
  python3 tools/check_asm.py --show add4  # print the function's instructions
"""
import glob
import os
import platform
import re
import subprocess
import sys
import tomllib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "out", "asm")
COND = ("b.", "cbz", "cbnz", "tbz", "tbnz")


def function_body(asm, name):
    """Mnemonics (and full lines) of function `name` in clang's arm64 assembly. An export
    that handles secret data is a wrapper that calls its body `clv_s_NAME` and then erases the
    stack (SPEC-v1 §9.7): the expectations are about the body."""
    body = function_body1(asm, "clv_s_" + name)
    return body if body else function_body1(asm, name)


def function_body1(asm, name):
    lines, on = [], False
    for line in asm.splitlines():
        if line.startswith(f"_{name}:") or line.startswith(f"{name}:"):
            on = True
            continue
        if on:
            s = line.strip()
            if s.startswith(".cfi_endproc"):
                break
            if not s or s.startswith((".", ";", "//")) or s.endswith(":"):
                continue
            lines.append(s)
    return lines


def check(path, show=False):
    spec = tomllib.load(open(path, "rb"))
    name = os.path.basename(path)[:-5]
    arch = spec.get("arch", "arm64")
    if platform.machine() not in (arch, "aarch64" if arch == "arm64" else arch):
        return name, "skip", f"needs {arch}, this is {platform.machine()}"
    os.makedirs(OUT, exist_ok=True)
    cfile = os.path.join(OUT, name + ".c")
    sfile = os.path.join(OUT, name + ".s")
    clever = os.path.join(ROOT, ".lake", "build", "bin", "clever")
    p = subprocess.run([clever, "c", os.path.join(ROOT, spec["source"]), "-o", cfile,
                        *spec.get("clever_flags", [])], capture_output=True, text=True)
    if p.returncode != 0:
        return name, "FAIL", f"clever c: {p.stderr.strip()}"
    p = subprocess.run([os.environ.get("CC", "clang"), "-std=c11", *spec.get("flags", ["-O3"]),
                        "-S", cfile, "-o", sfile], capture_output=True, text=True)
    if p.returncode != 0:
        return name, "FAIL", f"clang: {p.stderr.strip()}"
    body = function_body(open(sfile).read(), spec["function"])
    if not body:
        return name, "FAIL", f"function {spec['function']} not found in the assembly"
    if show:
        print("\n".join("    " + l for l in body))
    # Apple's assembler writes the vector arrangement into some mnemonics
    # (`sha256h.4s`, `ld1.16b`) where GNU syntax puts it on the operands (`sha256h`)
    mn = [re.sub(r"\.\d+[bhsdq]$", "", l.split()[0]) for l in body]
    bad = []
    for m, n in spec.get("count", {}).items():
        if mn.count(m) != n:
            bad.append(f"{m}: {mn.count(m)} (want exactly {n})")
    for m, n in spec.get("max", {}).items():
        if mn.count(m) > n:
            bad.append(f"{m}: {mn.count(m)} (want at most {n})")
    for m, n in spec.get("min", {}).items():
        if mn.count(m) < n:
            bad.append(f"{m}: {mn.count(m)} (want at least {n})")
    for m in spec.get("forbid", []):
        if m in mn:
            bad.append(f"{m} occurs")
    if spec.get("no_branches") and any(m.startswith(COND) for m in mn):
        bad.append("conditional branch: " + ", ".join(sorted({m for m in mn if m.startswith(COND)})))
    seq = spec.get("sequence")
    if seq:
        watch = set(seq) | set(spec.get("nothing_between", []))
        filt = [m for m in mn if m in watch]
        if not any(filt[i:i + len(seq)] == seq for i in range(len(filt) - len(seq) + 1)):
            bad.append(f"sequence {' '.join(seq)} not found uninterrupted (saw {' '.join(filt[:24])})")
    summary = ", ".join(f"{m}={mn.count(m)}" for m in sorted(set(spec.get("report", []))))
    return name, ("FAIL" if bad else "ok"), "; ".join(bad) if bad else summary


def main(argv):
    show = "--show" in argv
    names = [a for a in argv if not a.startswith("--")]
    paths = sorted(glob.glob(os.path.join(ROOT, "tests", "asm", "*.toml")))
    if names:
        paths = [p for p in paths if os.path.basename(p)[:-5] in names]
    fails = 0
    for p in paths:
        name, status, note = check(p, show)
        print(f"{status:<4} {name:<16} {note}")
        fails += status == "FAIL"
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
