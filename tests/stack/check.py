#!/usr/bin/env python3
"""Stack checks of recursive functions (SPEC-v3 §2.5, §4.3).

tests/stack/stack.clvr recurses 10^8 deep (self and mutual recursion, large frames, a recursive
export, inside a `par for`). The native program must die of the trap's signal, never of a stack
fault, at every optimization level and under AddressSanitizer, on the main thread, on small
threads and on a stack the thread does not know; `--trap=return` must report status 14 and keep
serving after `clv_reset`. On wasm and JS the engine ends it, with the data segments intact.
Small depths must give the same results on all of them. The check must be at the entry of the
recursive functions and nowhere else, freestanding C must reject recursion, and the trust report
must count the checks.

    python3 tests/stack/check.py
"""
import json
import os
import re
import shutil
import signal
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CLEVER = os.environ.get("CLEVER", os.path.join(ROOT, ".lake", "build", "bin", "clever"))
CC = os.environ.get("CC", "clang")
NODE = os.environ.get("NODE", "node")
OUT = os.path.join(ROOT, "out", "stack")
HERE = os.path.join(ROOT, "tests", "stack")
SRC = os.path.join(HERE, "stack.clvr")
DRIVER = os.path.join(HERE, "driver.c")
RT = os.path.join(ROOT, "runtime", "clever_rt.c")
TRAP = {-signal.SIGTRAP, -signal.SIGILL}
DEEP = 10**8
M = 2**64 - 1
RECURSIVE = {"deep", "ping", "pong", "wide", "tall", "direct"}
FUNCS = ["self", "mutual", "frames", "reserve", "direct", "inPar"]
bad = []


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, **kw)


def need(p, what):
    if p.returncode:
        sys.exit(f"stack: {what} failed: {p.stderr or p.stdout}")


def fail(msg):
    bad.append(msg)


def model(fn, n):
    """The result of `fn(n)`, the source's operations in order (None: not modelled)."""
    def deep(n, x):
        x = (x + n * (n + 1) // 2) & M
        for k in range(1, n + 1):
            x = (x * x + k) & M
        return x
    if fn == "self":
        return deep(n, 1)
    if fn == "direct":
        x = 11
        for k in range(1, n + 1):
            x = (x * x + k) & M
        return x
    if fn == "mutual":
        a = 1 if n % 2 == 0 else 2
        for k in range(1, n + 1):
            a = (a * a + k) & M if (n - k) % 2 == 0 else ((a ^ k) * a + 1) & M
        return a
    if fn == "inPar":
        return (deep(n + 3, 3) + deep(n + 15, 15)) & M
    return None


def native(exe, what, modes, small):
    for mode in modes:
        for fn in FUNCS:
            p = run([exe, mode, fn, str(small)], timeout=120)
            want = small_results[fn]
            if p.returncode != 0 or p.stdout.strip() != str(want):
                fail(f"{what}, {mode}: {fn}({small}) gave exit {p.returncode} {p.stdout.strip()!r}, want {want}")
            p = run([exe, mode, fn, str(DEEP)], timeout=120)
            if p.returncode not in TRAP:
                fail(f"{what}, {mode}: {fn}({DEEP}) ended with {p.returncode}, not the trap's signal")


os.makedirs(OUT, exist_ok=True)
SMALL = 9
small_results = {}
for fn in FUNCS:
    r = run([CLEVER, "run", SRC, fn, str(SMALL)])
    need(r, f"clever run {fn}")
    small_results[fn] = int(r.stdout)
    want = model(fn, SMALL)
    if want is not None and want != small_results[fn]:
        fail(f"interpreter: {fn}({SMALL}) = {small_results[fn]}, want {want}")
    if fn in ("frames", "reserve"):
        continue  # the interpreter's own stack memory makes these slow at its depth limit
    r = run([CLEVER, "run", SRC, fn, str(DEEP)])
    if r.returncode != 3 or r.stdout.strip() != "trap: stack overflow":
        fail(f"interpreter: {fn}({DEEP}) gave exit {r.returncode} {r.stdout.strip()!r}")

# -- native
for opt in ([], ["--no-opt"]):
    name = "stack" + ("_noopt" if opt else "")
    c = os.path.join(OUT, name + ".c")
    need(run([CLEVER, "c", SRC, *opt, "-o", c]), "clever c")
    for label, flags in (("-O0", ["-O0"]), ("-O2", ["-O2"]), ("-O3", ["-O3"]),
                         ("ASan -O0", ["-O0", "-fsanitize=address,undefined"])):
        if opt and label not in ("-O0", "-O2"):
            continue
        exe = os.path.join(OUT, name + label.replace(" ", "_"))
        o = exe + ".o"
        need(run([CC, "-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic", *flags, "-c", c, "-o", o]),
             f"clang {label}")
        need(run([CC, "-w", *flags, o, DRIVER, RT, "-lpthread", "-o", exe]), f"clang {label}")
        # ASan does not know a ucontext stack without annotations
        modes = ["main"] if "ASan" in label else ["main", "foreign", str(512 << 10), str(8 << 20)]
        if "foreign" in modes and run([exe, "foreign", "flat", "1"]).returncode == 3:
            modes.remove("foreign")
        native(exe, f"C {' '.join(opt + [label])}", modes, SMALL)

# the check is in the recursive functions only
text = open(os.path.join(OUT, "stack.c")).read()
checked = {n for n in re.findall(r"^static \w+ clv_g_(?:clv_f\d+_)?(\w+)\(", text, re.M)}
if checked != RECURSIVE:
    fail(f"functions with a stack check: {sorted(checked)}, want {sorted(RECURSIVE)}")
if text.count("if (CLV_STACK_LOW(clv_sl))") != len(RECURSIVE):
    fail("not one check per recursive function")
flat = text[text.index("\nuint64_t flat(", text.index("/* Flow function flat")):]
flat = flat[:flat.index("\n}\n")]
if "clv_s" in flat or "CLV_S" in flat:
    fail("a function without recursion has stack check code")
plain = os.path.join(OUT, "plain.c")
need(run([CLEVER, "c", os.path.join(ROOT, "tests", "cases", "arith_checked.clvr"), "-o", plain]), "clever c")
if "CLV_STACK" in open(plain).read():
    fail("a unit without recursion has the stack check prelude")

# -- --trap=return
c = os.path.join(OUT, "ret.c")
need(run([CLEVER, "c", SRC, "--trap=return", "-o", c]), "clever c --trap=return")
for flags in (["-O0"], ["-O2"]):
    exe = os.path.join(OUT, "ret" + flags[0])
    need(run([CC, "-std=c11", "-w", "-DTRAP_RETURN", *flags, c, DRIVER, RT, "-lpthread", "-o", exe]), "clang")
    for mode in ("main", str(512 << 10)):
        for fn in FUNCS:
            p = run([exe, mode, fn, str(DEEP)], timeout=120)
            want = f"14 255 0 {small_results[fn]}"
            if p.stdout.strip() != want:
                fail(f"--trap=return {flags[0]}, {mode}: {fn} printed {p.stdout.strip()!r} (exit {p.returncode}), want {want!r}")

# -- an executable: one unit with the capabilities' C host
exe = os.path.join(OUT, "exe")
need(run([CLEVER, "c", os.path.join(HERE, "exe.clvr"), "--exe", "-o", exe]), "clever c --exe")
for args, want in (([], {7}), (["x"], TRAP)):
    p = run([exe, *args], timeout=120)
    if p.returncode not in want:
        fail(f"--exe {args}: ended with {p.returncode}, want {sorted(want)}")

# -- wasm and JS: the engine's limit, and memory is intact
JS = """
import { readFileSync } from "node:fs";
const [kind, path, small, deep] = process.argv.slice(2);
const out = {};
for (const fn of ["self", "mutual", "frames", "reserve", "direct", "inPar"]) {
  let call;
  if (kind === "js") {
    const m = (await import(path)).instantiate({});
    call = (f, n) => m.api[f](n);
  } else {
    const { instance } = await WebAssembly.instantiate(readFileSync(path), {});
    call = (f, n) => BigInt.asUintN(64, instance.exports[f](n));
  }
  const r = { small: String(call(fn, BigInt(small))), flat: String(call("flat", 100n)) };
  try { r.deep = String(call(fn, BigInt(deep))); } catch (e) { r.err = `${e.constructor.name}: ${e.message}`; }
  r.after = String(call("flat", 100n));
  out[fn] = r;
}
console.log(JSON.stringify(out));
"""
if shutil.which(NODE):
    js = os.path.join(OUT, "run.mjs")
    open(js, "w").write(JS)
    flat100 = run([CLEVER, "run", SRC, "flat", "100"]).stdout.strip()
    ENGINE = "RangeError: Maximum call stack size exceeded"
    # `frames` and `reserve` exhaust the 64 KiB of stack in linear memory first
    for kind, cmd, ext, mem in (
            ("wasm", ["wasm"], "wasm", "RuntimeError: unreachable"),
            ("wasm -g", ["wasm", "-g"], "g.wasm", "RuntimeError: unreachable"),
            ("wasm --direct", ["wasm", "--direct"], "direct.wasm", "RuntimeError: unreachable"),
            ("js", ["js"], "mjs", None)):
        out = os.path.join(OUT, "stack." + ext)
        need(run([CLEVER, cmd[0], SRC, *cmd[1:], "-o", out]), f"clever {kind}")
        p = run([NODE, js, "js" if kind == "js" else "wasm", out, str(SMALL), str(DEEP)], timeout=300)
        need(p, f"node {kind}")
        for fn, r in json.loads(p.stdout).items():
            if r["small"] != str(small_results[fn]) or r["flat"] != flat100:
                fail(f"{kind}: {fn}({SMALL}) = {r['small']}, want {small_results[fn]}")
            if r["after"] != flat100:
                fail(f"{kind}: after the stack overflow of {fn} the data segment changed")
            if kind == "js":
                ok = r.get("err") == ENGINE or (fn in ("frames", "reserve") and r.get("err") == "CleverTrap: trap: stack overflow")
            else:
                ok = r.get("err") == ENGINE or (fn in ("frames", "reserve") and r.get("err") == mem)
            if not ok:
                fail(f"{kind}: {fn}({DEEP}) gave {r.get('err') or r.get('deep')}")

# -- freestanding C rejects recursion
p = run([CLEVER, "c", os.path.join(HERE, "neg_freestanding.clvr"), "--freestanding", "-o", os.path.join(OUT, "fs.c")])
if p.returncode == 0 or "recursion is forbidden" not in p.stderr or "recursive: down" not in p.stderr:
    fail(f"--freestanding accepted recursion (exit {p.returncode}): {p.stderr.strip()}")

# -- the trust report counts them
r = run([CLEVER, "trust", SRC, "--no-env"])
need(r, "clever trust")
row = re.search(r"^.*stack checks +(\d+) recursive functions.*: (.*)$", r.stdout, re.M)
if not row or int(row[1]) != len(RECURSIVE) or set(row[2].split(", ")) != RECURSIVE:
    fail(f"clever trust: stack checks row {row and row[0]!r}")
r = run([CLEVER, "trust", SRC, "--target", "wasm", "--no-env"])
if "engine call stack" not in r.stdout or "stack checks " in r.stdout:
    fail("clever trust --target wasm: no `engine call stack` row, or a `stack checks` row")

if bad:
    print("\n".join("stack: " + b for b in bad))
    sys.exit(1)
print(f"stack: {len(FUNCS)} recursions trap on C (-O0..-O3, ASan, threads, --trap=return), end on wasm and JS")
