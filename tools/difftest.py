#!/usr/bin/env python3
"""Differential test runner for Clever Zero (driven by tests/run.sh).

For every tests/cases/NAME.clv, examples/NAME.clv, lib/crypto/NAME.clv (whose expectations
are tests/crypto/NAME.expect, plus tests/crypto/NAME.native.expect for calls that only the
compiled targets run), tests/sched/NAME.clv (SPEC-v2 §6) and tests/fuzz/regressions/NAME.clv (except
the open regressions listed in tests/fuzz/regressions/OPEN, whose bug is not fixed yet):
  * NAME.err present: `clever check` must fail and its stderr must contain the .err text;
    a .err of several lines (SPEC-v3 §7.10: one per error) needs each line, in that order,
    and a first line `# errors: N` exactly N errors (no cascade; the indented `help:` line
    of an error is part of it);
  * otherwise `clever check` must succeed, and every `>>> fn args` call in NAME.expect is run
      - interp: `clever run NAME.clv fn args` must print exactly the expected block (the
                fast interpreter, SPEC-v3 §6.11);
      - interp-spec: the same with `--interp=check`: the reference interpreter's result,
                after the fast one's has been compared with it in every part (outcome,
                memory, step count, heap, output; SPEC-v3 §6.11);
      - c:      `clever c` + clang + a generated driver (tools/c_harness.py): exports whose
                parameters are scalars, arrays of scalars or slices and whose result is a
                scalar, Unit, a tuple or an array (records stay interpreter-only);
      - wasm:   `clever wasm` (the default LLVM route: wasm32 C linked by clang) + Node
                (tools/wasm_run.mjs), the same exports;
      - js:     `clever js` (SPEC-v3 §11.2, the module legalized for w32) + Node, the same
                harness (tools/wasm_run.mjs with the w32 ABI); traps must give the
                interpreter's reason exactly;
    the wasm module is first checked with `wasm-validate` (WABT) restricted to MVP plus
    multi-value, when it is installed;
      - lean:   `clever lean --calls` + `lake env lean`: the Lean model must check (laws
                proved, `sorry` only on the laws it reports as unproved, no other
                diagnostics) and its `#eval` of every call must print exactly the expected
                block, trap reasons included;
    on c / wasm an expected `trap: ...` only has to trap (the reason is
    interpreter-only), and only the signal of `__builtin_trap()` / a wasm `unreachable`
    counts: any other crash is an ERROR. Programs that take buffers are also built with
    ASan + UBSan, and programs with assumptions with `-DCLEVER_CHECK_ASSUMES`; programs
    with a guard the linear engine removed are also built with `clever c --check-elisions`
    (every such removal kept as a checked assumption, SPEC-v2 §1.7).
`--poison` builds c and wasm with `-DCLEVER_HEAP_POISON` and runs js with
CLEVER_HEAP_POISON=1 (SPEC-v3 §2.4, "Uninitialized capacity"): every heap byte the program
never wrote is 0xA5 there and zero in the interpreter, so a program that reads one prints
something else and fails.
c and wasm are compiled with the Flow optimizer (the default); `--no-opt` passes
`--no-opt` to `clever c` / `clever wasm` instead, so both pipelines can be checked against the same
unoptimized interpreter. The interpreter and the Lean model are never optimized.
examples/poseidon2.clv and the noncanonical variant examples/poseidon2_lazy.clv are also
checked against tests/vectors/poseidon2_perm_vectors.txt (the outputs of Plonky3's
`default_goldilocks_poseidon2_12`, recorded once) for chained permutations, through the
`perm_chain_*` functions each exports.

Prints a table (one row per program, one column per target) and exits 1 on any failure.
"""
import argparse
import concurrent.futures as cf
import glob
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time

TOOLS = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(TOOLS)
RUNTIME = os.path.join(ROOT, "runtime", "clever_rt.c")
sys.path.insert(0, TOOLS)
import c_harness  # noqa: E402
import tiers  # noqa: E402
import clvsig  # noqa: E402
import jobserver  # noqa: E402

# wasm-validate flags for the feature set both wasm routes promise: MVP plus multi-value.
MVP_MULTIVALUE = ["--disable-bulk-memory", "--disable-sign-extension", "--disable-mutable-globals",
                  "--disable-saturating-float-to-int", "--disable-reference-types",
                  "--disable-simd", "--disable-tail-call"]
TARGETS = ["interp", "interp-spec", "c", "wasm", "js", "lean"]
# Not run by default: the interpreter on the Flow `clever js` prints (legalized for w32,
# SPEC-v3 §11.2 interp row), so the 32-bit limb rewrites are tested in the reference
# semantics, trap reasons included (tests/js/run.sh).
EXTRA_TARGETS = ["interp-w32"]


# ---------------------------------------------------------------- helpers

# At most --jobs child processes at a time, however many programs and call chunks are in
# flight (set by main), and under tests/run.sh one of the cores the sections share
# (tools/jobserver.py).
SLOTS = threading.BoundedSemaphore(os.cpu_count() or 4)


def sh(cmd, inp=None, timeout=600, cwd=ROOT):
    with SLOTS, jobserver.slot():
        try:
            p = subprocess.run(cmd, input=inp, capture_output=True, text=True, timeout=timeout,
                               cwd=cwd)
            return p.returncode, p.stdout, p.stderr
        except subprocess.TimeoutExpired:
            return -999, "", f"timeout after {timeout}s: {' '.join(cmd)}"
        except OSError as e:
            return -998, "", f"{e}"


def short(s, n=300):
    s = s.strip().replace("\n", " | ")
    return s if len(s) <= n else s[:n] + " ..."


def parse_expect(path):
    """[(fn, [args], expected_text)] from a .expect file."""
    return parse_expect_lines(open(path).read().splitlines())


class Ulp(str):
    """An expected text whose floats may differ by up to `ulp` units in the last place
    (SPEC-v3 §5.7, `FastF32`): written as a first line `~ulp N` under the `>>>` line. Every
    other character must match exactly; two NaNs match; a float matches only a float of the
    same width. `==` with a plain string compares within the tolerance (Python tries the
    subclass's `__eq__` first), so every runner that compares `got == want` honours it."""

    def __new__(cls, text, ulp):
        o = super().__new__(cls, text)
        o.ulp = ulp
        return o

    def __eq__(self, other):
        return isinstance(other, str) and within_ulp(str(other), str(self), self.ulp)

    def __ne__(self, other):
        return not self.__eq__(other)

    __hash__ = str.__hash__


_FLT = re.compile(r"f(32|64):0x([0-9a-f]+)")


def _ordered(w, b):
    sign = 1 << (w - 1)
    return -(b & (sign - 1)) if b & sign else b


def within_ulp(got, want, n):
    """Do `got` and `want` agree except for floats at most `n` ulps apart?"""
    gs, ws = _FLT.split(got), _FLT.split(want)
    if len(gs) != len(ws):
        return False
    for i in range(0, len(ws), 3):
        if gs[i] != ws[i]:
            return False
        if i + 2 < len(ws):
            w = int(ws[i + 1])
            if gs[i + 1] != ws[i + 1]:
                return False
            a, b = int(gs[i + 2], 16), int(ws[i + 2], 16)
            inf = 0x7F800000 if w == 32 else 0x7FF0000000000000
            nan = lambda x: x & ((1 << (w - 1)) - 1) > inf  # noqa: E731
            if nan(a) or nan(b):
                if not (nan(a) and nan(b)):
                    return False
            elif abs(_ordered(w, a) - _ordered(w, b)) > n:
                return False
    return True


def parse_expect_lines(lines):
    """[(fn, [args], text)] from lines in the .expect format. A block whose first line is
    `~ulp N` gives an `Ulp` text (compared within N ulps)."""
    calls, cur = [], None
    for line in lines:
        if line.startswith(">>>"):
            words = line[3:].split()
            cur = [words[0], words[1:], []]
            calls.append(cur)
        elif cur is not None:
            cur[2].append(line)
    out = []
    for fn, args, ls in calls:
        if ls and ls[0].startswith("~ulp "):
            out.append((fn, args, Ulp("\n".join(ls[1:]).rstrip("\n"), int(ls[0].split()[1]))))
        else:
            out.append((fn, args, "\n".join(ls).rstrip("\n")))
    return out


def judge_interp(call, code, so, se):
    """(good, detail) for one `clever run` call that exited `code` printing `so` / `se`."""
    fn, args, want = call
    got = so.rstrip("\n")
    good = got == want and (code == 3) == want.startswith("trap:") and code in (0, 3)
    detail = f"{fn} {' '.join(args)}: want {short(want, 120)!r}, got {short(got, 120)!r}"
    if code not in (0, 3):
        detail += f" (exit {code}: {short(se, 200)})"
    return good, detail


def native_expect(text):
    """What a C / wasm harness line must be for an expected `clever run` block: the lines
    of the block (the result, then each `&mut` parameter) joined by ` ; ` (an `Ulp` text
    stays one)."""
    r = "TRAP" if text.startswith("trap:") else "R " + text.replace("\n", " ; ")
    return Ulp(r, text.ulp) if isinstance(text, Ulp) else r


# What every tier leaves out because it costs much and finds little (2026-11-14, tests/README):
# the reference interpreter (interp-spec) does not run lib/ (its crypto programs were most of
# its time; tests/cases exercise the same instructions), lib/ programs are not rebuilt under
# ASan + UBSan, and the Lean model of a lib/ program runs its first LEAN_LIB_CALLS calls.
LEAN_LIB_CALLS = 8


def is_lib(src):
    return os.path.relpath(src, ROOT).split(os.sep)[0] == "lib"


def trim_targets(src, targets, quick_unchanged=False):
    """`targets` without the ones a program skips (above). In the quick tier an unchanged
    lib/ program runs on the interpreter only: its C and wasm builds take minutes each."""
    if is_lib(src) and quick_unchanged:
        return [t for t in targets if t == "interp" or t not in TARGETS]
    return [t for t in targets if t != "interp-spec"] if is_lib(src) else targets


# Programs also built with ASan + UBSan (SPEC-v1 §2 F6): the features that take buffers.
SANITIZED = ("sl_", "vec_", "req_", "par_", "tup_", "carry_", "view_", "heap_", "mem_limit_")
SANITIZE = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
# Traps the Lean model does not model (SPEC-v3 §2.5): those calls are skipped there.
RESOURCE_TRAPS = ("trap: out of memory", "trap: stack overflow")
# Interpreter calls per `clever run --calls` process, at least (a program's calls are split in
# up to --jobs chunks of this size or more, so long call lists still run in parallel).
INTERP_CHUNK = 24


class Cell:
    """Result of one (program, target) pair."""

    def __init__(self):
        self.ok = 0
        self.total = 0
        self.status = None  # None (counts), "skip", "ERR"
        self.note = ""
        self.fails = []

    def add(self, good, what):
        self.total += 1
        if good:
            self.ok += 1
        else:
            self.fails.append(what)

    def err(self, note):
        self.status = "ERR"
        self.note = note

    def skip(self, note=""):
        self.status = "skip"
        self.note = note

    @property
    def failed(self):
        return self.status == "ERR" or self.ok != self.total

    def text(self):
        if self.status == "ERR":
            return "ERR"
        if self.status == "skip":
            return "-"
        if self.total == 0:
            return "-"
        return f"{'ok' if self.ok == self.total else 'FAIL'} {self.ok}/{self.total}"


# ---------------------------------------------------------------- result cache
#
# A program whose every cell passed is recorded under a key that hashes everything the
# result can depend on: the compiler binary, the runtime, the harness, the toolchain
# versions and the options, every program a test can import (lib/ and examples/), the
# program's own source, expectations and package, and the Poseidon2 vectors. A later run
# with the same key reuses the recorded cells instead of running the program. Failures are
# never recorded, so a failing program always runs again. `--no-cache` (or
# CLEVER_DIFFTEST_CACHE=0) runs everything.

CACHE_VERSION = "2"
CACHE_DIR = os.path.join(ROOT, "out", "difftest-cache")


def _digest_files(h, paths):
    for path in sorted(paths):
        h.update(os.path.relpath(path, ROOT).encode() + b"\0")
        with open(path, "rb") as f:
            for chunk in iter(lambda: f.read(1 << 20), b""):
                h.update(chunk)
        h.update(b"\0")


_PACKAGES = {}
_PACKAGES_LOCK = threading.Lock()


def _package_digest(d):
    """The digest of a package's sources, computed once per run (tests/ is one package of
    hundreds of programs)."""
    with _PACKAGES_LOCK:
        if d not in _PACKAGES:
            h = hashlib.sha256()
            _digest_files(h, set(_tree(os.path.relpath(d, ROOT), (".clv", ".toml"))))
            _PACKAGES[d] = h.hexdigest()
        return _PACKAGES[d]


def _tree(rel, exts):
    out = []
    for dp, _, fs in os.walk(os.path.join(ROOT, rel)):
        out += [os.path.join(dp, f) for f in fs if f.endswith(exts)]
    return out


def _version(cmd):
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=30)
        return p.stdout + p.stderr
    except (OSError, subprocess.TimeoutExpired):
        return "none"


def cache_base_key(o):
    """The part of every program's key that does not depend on the program."""
    h = hashlib.sha256(CACHE_VERSION.encode())
    files = [o.clever, os.path.join(ROOT, "lean-toolchain"), os.path.join(ROOT, "lakefile.toml"),
             os.path.join(ROOT, "lake-manifest.json")]
    files += [os.path.join(TOOLS, f) for f in ("difftest.py", "c_harness.py", "clvsig.py", "tiers.py",
                                                "wasm_run.mjs")]
    files += _tree("runtime", ("",))
    files += _tree("Clever", (".lean", ".clv"))  # the model prelude and what the Lean models import
    files += _tree("lib", (".clv", ".toml"))
    files += _tree("examples", (".clv", ".toml", ".expect"))
    files += [os.path.join(ROOT, "tests", "vectors", "poseidon2_perm_vectors.txt")]
    _digest_files(h, [f for f in files if os.path.isfile(f)])
    for cmd in ([o.cc, "--version"], [o.node, "--version"], ["wasm-validate", "--version"]):
        h.update(_version(cmd).encode())
    for var in ("CC", "CLEVER_CC", "CLEVER_TV", "CFLAGS", "CLEVER_THREADS"):
        h.update(f"{var}={os.environ.get(var, '')}\0".encode())
    h.update(json.dumps([o.no_opt, o.debug_info, o.interp_max_perms, o.batch, o.timeout,
                         o.tier == "quick", o.poison]).encode())
    return h.hexdigest()


def cache_key(base, src, targets):
    """The key of one program on these targets."""
    h = hashlib.sha256(base.encode())
    h.update(json.dumps(sorted(targets)).encode())
    # the program's own path: programs of one package hash the same package tree
    h.update(os.path.relpath(src, ROOT).encode() + b"\0")
    stem = expect_stem(src)
    files = [src] + [stem + ext for ext in (".expect", ".native.expect", ".err") if os.path.exists(stem + ext)]
    # a program of a package: the package's sources (the nearest clever.toml at or above
    # it), which it may import; the other programs' expectations are not inputs
    d = os.path.dirname(src)
    while d.startswith(ROOT) and d != ROOT:
        if os.path.exists(os.path.join(d, "clever.toml")):
            h.update(_package_digest(d).encode())
            break
        d = os.path.dirname(d)
    _digest_files(h, set(f for f in files if os.path.isfile(f)))
    return h.hexdigest()


def cell_to_json(c):
    return {"ok": c.ok, "total": c.total, "status": c.status, "note": c.note}


def cell_from_json(d):
    c = Cell()
    c.ok, c.total, c.status, c.note = d["ok"], d["total"], d["status"], d["note"]
    return c


# ---------------------------------------------------------------- per-target runners

TIMINGS = []  # (seconds, row label, target): the slowest are listed with --slowest
TIMES_FILE = os.path.join(ROOT, "out", "difftest-times.json")


def timed(label, target, fn, *args):
    t = time.time()
    try:
        return fn(*args)
    finally:
        TIMINGS.append((time.time() - t, label, target))


class Runner:
    def __init__(self, opts):
        self.o = opts
        # `--debug-info` (SPEC-v3 §6.6): the `-g` builds, unoptimized like `--no-opt`
        if opts.debug_info:
            opts.no_opt = True
        self.out = os.path.join(ROOT, "out", "difftest-g" if opts.debug_info else
                                "difftest-noopt" if opts.no_opt else "difftest")
        if opts.poison:
            self.out += "-poison"
        self.flags = ["-g"] if opts.debug_info else ["--no-opt"] if opts.no_opt else []
        self.wasm_validate = shutil.which("wasm-validate")
        os.makedirs(self.out, exist_ok=True)
        self.calls_dir = os.path.join(self.out, "calls")
        os.makedirs(self.calls_dir, exist_ok=True)

    # -- interp
    def interp(self, src, calls, cell, extra=()):
        """Every call through `clever run SRC --calls FILE` (the program elaborated once per
        chunk of calls), judged exactly as one `clever run SRC fn args` per call would be:
        same stdout, same exit code, and the same per-call time limit (the batch reports
        each call's time). Calls a batch does not answer (a crash, a timeout) are rerun one
        process per call."""
        if not calls:
            return
        n = len(calls)
        k = max(1, min(self.o.jobs, n // INTERP_CHUNK))
        size = -(-n // k)
        chunks = [calls[i:i + size] for i in range(0, n, size)]
        # interp-spec: the reference interpreter is ~200x slower than the fast one and only
        # checks that they agree, so a call it does not finish in the time limit is left out
        # (counted in the note), not failed; the fast interpreter runs every call
        spec = "--interp=check" in extra
        slow = 0
        with cf.ThreadPoolExecutor(len(chunks)) as ex:
            for res in ex.map(lambda ch: self.interp_chunk(src, ch, extra), chunks):
                for good, detail in res:
                    if spec and not good and "exit -999: timeout after" in detail:
                        slow += 1
                        continue
                    cell.add(good, detail)
        if slow:
            cell.note = f"{slow} call(s) left out: the reference interpreter's time limit"

    def interp_one(self, src, call, extra):
        fn, args, _ = call
        return sh([self.o.clever, "run", src, fn] + args + list(extra), timeout=self.o.timeout)

    def interp_chunk(self, src, calls, extra):
        results = []  # (code, stdout, stderr) per call answered by the batch
        if self.o.batch:
            fd, cfile = tempfile.mkstemp(suffix=".calls", dir=self.calls_dir)
            with os.fdopen(fd, "w") as f:
                f.write("".join(f"{fn} {' '.join(a)}\n" for fn, a, _ in calls))
            code, so, se = sh([self.o.clever, "run", src, "--calls", cfile] + list(extra),
                              timeout=self.o.timeout * len(calls))
            os.unlink(cfile)
            lines = so.split("\n")
            i = 0
            while len(results) < len(calls) and i < len(lines) and lines[i].startswith(">>> "):
                head = lines[i][4:].split()
                if len(head) != 4:
                    break
                c, nout, nerr, ms = map(int, head)
                body = lines[i + 1:i + 1 + nout + nerr]
                if len(body) != nout + nerr:
                    break
                i += 1 + nout + nerr
                out = "".join(l + "\n" for l in body[:nout])
                err = "".join(l + "\n" for l in body[nout:])
                if ms > self.o.timeout * 1000:
                    fn, args, _ = calls[len(results)]
                    c, out, err = -999, "", f"timeout after {self.o.timeout}s: clever run {src} {fn} {' '.join(args)}"
                results.append((c, out, err))
            if code != 0 and len(results) == len(calls):
                results = []  # not a clean batch: trust none of it
        # whatever the batch left unanswered: one process per call, as before
        results += [self.interp_one(src, c, extra) for c in calls[len(results):]]
        return [judge_interp(c, *r) for c, r in zip(calls, results)]

    # -- C
    def c(self, name, src, sigs, calls, cell):
        cfile = os.path.join(self.out, name + ".c")
        code, so, se = sh([self.o.clever, "c", src, *self.flags, "-o", cfile])
        if code != 0:
            return cell.err(f"clever c: {short(se or so)}")
        obj = os.path.join(self.out, name + ".o")
        # the optimized C must compile without -Wall warnings (no `x != x` guards, ...);
        # an export may share a C library function's name (`remainder`): that is the
        # program's choice, not the printer's
        warn = [] if self.o.no_opt else ["-Wall", "-Werror", "-Wno-incompatible-library-redeclaration"]
        poison = ["-DCLEVER_HEAP_POISON"] if self.o.poison else []
        code, so, se = sh([self.o.cc, "-std=c11", "-O2", *warn, *poison, "-c", cfile, "-o", obj])
        if code != 0:
            return cell.err(f"clang (emitted C): {short(se)}")
        exports = [s for s in sigs.values() if s.kind == "export" and s.native]
        externs = [s for s in sigs.values() if s.kind == "extern"]
        hfile = os.path.join(self.out, name + "_harness.c")
        open(hfile, "w").write(c_harness.generate(exports, externs))
        # a module with `par for` runs its loops through the thread runtime (SPEC-v1 §10.4), one
        # with suspend tasks its tasks (SPEC-v3 §10.9 C5)
        ctext = open(cfile).read()
        rt = [RUNTIME] if "clv_par_for(" in ctext or "clv_tasks_run(" in ctext else []
        exe = os.path.join(self.out, name + "_c")
        code, so, se = sh([self.o.cc, "-std=c11", "-O2", "-w", hfile, obj, *rt, "-o", exe])
        if code != 0:
            return cell.err(f"clang (harness): {short(se)}")
        # Extra builds of the same C that must give the same results: every assumption
        # turned into a check (SPEC-v1 §6.4), and ASan + UBSan for the programs that pass
        # buffers (§2 F6). A sanitizer report is an `ERROR` line, never a trap.
        builds = [("", exe)]
        variants = []
        quick = self.o.tier == "quick"  # one build per program; the full tier adds the variants
        if "CLV_ASSUME(" in ctext and not quick:
            variants.append(("assumes checked", ["-DCLEVER_CHECK_ASSUMES"], "_c_chk"))
        if not self.o.no_opt and not quick:
            # SPEC-v2 §1.7: every guard the linear engine removed, kept as a checked assumption
            efile = os.path.join(self.out, name + "_elided.c")
            code, so, se = sh([self.o.clever, "c", src, "--check-elisions", "-o", efile])
            if code != 0:
                return cell.err(f"clever c --check-elisions: {short(se or so)}")
            if "built with --check-elisions" in open(efile).read():
                variants.append(("elisions checked", ["-DCLEVER_CHECK_ASSUMES"], "_c_eli", efile))
        if not quick and (os.path.basename(src).startswith(SANITIZED)
                          or "examples" in src.split(os.sep)):
            variants.append(("ASan+UBSan", SANITIZE, "_c_san"))
        if rt and not quick:
            # the runtime's threads must not race with each other or with the loop bodies
            variants.append(("TSan", ["-fsanitize=thread"], "_c_tsan"))
        for label, flags, suffix, *vsrc in variants:
            vexe = os.path.join(self.out, name + suffix)
            vc = vsrc[0] if vsrc else cfile
            code, so, se = sh([self.o.cc, "-std=c11", "-O1", "-w", *flags, *poison, hfile, vc, *rt,
                               "-o", vexe])
            if code != 0:
                return cell.err(f"clang ({label}): {short(se)}")
            builds.append((label, vexe))
        if not calls:
            return
        for label, bexe in builds:
            code, so, se = sh([bexe], inp="".join(f"{fn} {' '.join(sigs[fn].native_args(a))}\n"
                                                  for fn, a, _ in calls),
                              timeout=self.o.timeout * max(1, len(calls) // 10))
            lines = so.splitlines()
            tag = f" [{label}]" if label else ""
            for i, (fn, args, want) in enumerate(calls):
                got = sigs[fn].native_got(lines[i]) if i < len(lines) else f"<missing> {short(se, 200)}"
                w = native_expect(want)
                cell.add(got == w, f"{fn} {' '.join(args)}{tag}: want {short(w, 120)!r}, "
                                   f"got {short(got, 120)!r}")

    # -- wasm (the LLVM route: wasm32 C linked by clang)
    def wasm(self, name, src, sigs, calls, cell):
        tag = ""
        wfile = os.path.join(self.out, name + ".wasm")
        code, so, se = sh([self.o.clever, "wasm", src, *self.flags, "-o", wfile])
        if code != 0:
            return cell.err(f"clever wasm: {short(se or so)}")
        if self.wasm_validate:
            # a module that holds a `Vec` is built with -msimd128 (SPEC-v1 §7.4); every
            # other module must stay MVP plus multi-value
            feats = MVP_MULTIVALUE
            # (the whole build: a package program reaches `Vec`s through its imports)
            if "Vec<" in clvsig.load_source(src):
                feats = [f for f in feats if f != "--disable-simd"]
            code, so, se = sh([self.wasm_validate, *feats, wfile])
            if code != 0:
                return cell.err(f"wasm-validate (MVP + multi-value): {short(se or so)}")
        if not calls:
            code, so, se = sh([self.o.node, "-e",
                               f"new WebAssembly.Module(require('fs').readFileSync({json.dumps(wfile)}))"])
            if code != 0:
                cell.err(f"invalid wasm: {short(se)}")
            return
        spec = {"wasm": wfile, "sigs": {n: s.json() for n, s in sigs.items()},
                "calls": [[fn, sigs[fn].native_args(a)] for fn, a, _ in calls]}
        sfile = os.path.join(self.out, name + tag + "_wasm.json")
        json.dump(spec, open(sfile, "w"))
        code, so, se = sh([self.o.node, os.path.join(TOOLS, "wasm_run.mjs"), sfile],
                          timeout=self.o.timeout * max(1, len(calls) // 10))
        if code != 0 and not so:
            return cell.err(f"node: {short(se)}")
        lines = so.splitlines()
        for i, (fn, args, want) in enumerate(calls):
            got = sigs[fn].native_got(lines[i]) if i < len(lines) else f"<missing> {short(se, 200)}"
            w = native_expect(want)
            cell.add(got == w, f"{fn} {' '.join(args)}: want {short(w, 120)!r}, got {short(got, 120)!r}")

    # -- JS (SPEC-v3 §11.2): the ES module `clever js` prints, run by Node
    def js(self, name, src, sigs, calls, cell):
        jfile = os.path.join(self.out, name + ".mjs")
        code, so, se = sh([self.o.clever, "js", src, *self.flags, "-o", jfile])
        if code != 0:
            return cell.err(f"clever js: {short(se or so)}")
        if not calls:
            code, so, se = sh([self.o.node, "--check", jfile])
            if code != 0:
                cell.err(f"invalid JS: {short(se)}")
            return
        spec = {"js": jfile, "sigs": {n: s.json() for n, s in sigs.items()},
                "calls": [[fn, sigs[fn].native_args(a)] for fn, a, _ in calls]}
        sfile = os.path.join(self.out, name + "_js.json")
        json.dump(spec, open(sfile, "w"))
        # recursion (SPEC-v3 §3.7) runs 10^4 deep: a 60 MB thread stack where the hard limit
        # allows it (V8's own limit stays below it), else Node's default
        code, so, se = sh(["bash", "-c", 'if ulimit -s 60000 2>/dev/null; then exec "$0" --stack-size=50000 "$@"; '
                           'else exec "$0" "$@"; fi', self.o.node, os.path.join(TOOLS, "wasm_run.mjs"), sfile],
                          timeout=self.o.timeout * max(1, len(calls) // 10))
        if code != 0 and not so:
            return cell.err(f"node: {short(se)}")
        lines = so.splitlines()
        for i, (fn, args, want) in enumerate(calls):
            got = sigs[fn].native_got(lines[i]) if i < len(lines) else f"<missing> {short(se, 200)}"
            # the trap reason is compared too: the JS target throws the interpreter's text
            w = "TRAP " + want[len("trap: "):] if want.startswith("trap:") else native_expect(want)
            cell.add(got == w, f"{fn} {' '.join(args)}: want {short(w, 120)!r}, got {short(got, 120)!r}")

    # -- Lean model
    def lean(self, name, src, calls, cell, fragment=frozenset(), unsafe=frozenset()):
        # SPEC-v3 §2.5: the model does not model resources, so a call whose expected
        # result is a resource trap is not run there (`skip: resource trap`); SPEC-v3 §10.5:
        # a `suspend` export is the program fragment, which the model leaves out
        # (`skip: program fragment`)
        kept = [c for c in calls if c[2] not in RESOURCE_TRAPS and c[0] not in fragment]
        # SPEC-v3 §11.4: unsafe code is not in the Lean model yet (its memory model is U2)
        if any(c[0] in unsafe for c in calls):
            return cell.skip("unsafe code")
        # SPEC-v3 §10.12: shared state (atomics, locked classes) is not in the Lean model yet
        if re.search(r"\bAtomic<|\blocked class\b", open(src).read()):
            return cell.skip("shared state")
        if calls and not kept:
            if any(c[0] in fragment for c in calls):
                return cell.skip("program fragment")
            return cell.skip("resource trap")
        calls = kept
        d = os.path.join(self.out, "lean")
        os.makedirs(d, exist_ok=True)
        cfile = os.path.join(d, name + ".calls")
        lfile = os.path.join(d, name + ".lean")  # the model's namespace is the file stem
        open(cfile, "w").write("".join(f"{fn} {' '.join(a)}\n" for fn, a, _ in calls))
        code, so, se = sh([self.o.clever, "lean", src, "-o", lfile, "--calls", cfile])
        if code != 0:
            return cell.err(f"clever lean: {short(se or so)}")
        code, so, se = sh([self.o.lake, "env", "lean", lfile],
                          timeout=max(600, self.o.timeout * max(1, len(calls) // 10)))
        lines = open(lfile).read().splitlines()
        header = next((l for l in lines[:8] if "unproved laws (by sorry):" in l), "")
        listed = header.split("unproved laws (by sorry):", 1)[-1].strip()
        unproved = set() if listed in ("", "none") else {x.strip() for x in listed.split(",")}
        # Diagnostics are `FILE:LINE:COL: severity: message` (continuation lines indented);
        # everything else is #eval output.
        prefix = lfile + ":"
        out, diags, sorried = [], [], set()
        for line in so.splitlines():
            if line.startswith(prefix):
                loc, _, msg = line[len(prefix):].partition(": ")
                if msg == "warning: declaration uses `sorry`":
                    decl = lines[int(loc.split(":")[0]) - 1].split()
                    sorried.add(decl[1] if len(decl) > 1 and decl[0] == "theorem" else "?" + loc)
                else:
                    diags.append(line[len(prefix):])
            elif diags and line.startswith(" "):
                diags[-1] += " | " + line.strip()
            else:
                out.append(line)
        if code != 0 or diags or se.strip():
            return cell.err(f"lean (exit {code}): {short(' || '.join(diags) or se or so)}")
        if sorried != unproved:
            return cell.err(f"lean: `sorry` on {sorted(sorried)}, but the model lists "
                            f"{sorted(unproved)} as its unproved laws")
        blocks = parse_expect_lines(out)
        for i, (fn, args, want) in enumerate(calls):
            gfn, gargs, gtext = blocks[i] if i < len(blocks) else (None, None, "<missing>")
            good = (gfn, gargs) == (fn, args) and gtext == want
            cell.add(good, f"{fn} {' '.join(args)}: want {short(want, 120)!r}, got {short(gtext, 120)!r}")


# ---------------------------------------------------------------- poseidon2 vectors

def read_vectors():
    out = {}
    path = os.path.join(ROOT, "tests", "vectors", "poseidon2_perm_vectors.txt")
    for line in open(path):
        if line.startswith("perm"):
            head, vals = line.split(":", 1)
            out[int(head.split()[1])] = [int(v) for v in vals.split()]
    return out


POSEIDON_PROGRAMS = ("poseidon2", "poseidon2_lazy")


def poseidon_calls(source_name, opts, exported):
    """Extra rows for a Poseidon2 program: [(row label, calls, interpreter / Lean subset,
    problem)], restricted to the `perm_chain_*` functions in `exported`: every output element
    and the xor of every `perm N` line of tests/vectors/poseidon2_perm_vectors.txt (the outputs
    of Plonky3's `default_goldilocks_poseidon2_12`, recorded once)."""
    vec = read_vectors()
    calls = [(fn, [str(n), str(i)], str(v))
             for fn in ("perm_chain_out", "perm_chain_out_fast") if fn in exported
             for n, vals in sorted(vec.items()) for i, v in enumerate(vals)]
    for n, vals in sorted(vec.items()):
        x = 0
        for v in vals:
            x ^= v
        calls += [(fn, [str(n)], str(x))
                  for fn in ("perm_chain_xor", "perm_chain_xor_fast") if fn in exported]
    small = [c for c in calls if int(c[1][0]) <= opts.interp_max_perms]
    return [(f"{source_name} vs ref vectors", calls, small, None)]


# ---------------------------------------------------------------- main

REGRESSIONS = os.path.join(ROOT, "tests", "fuzz", "regressions")


def open_regressions():
    """Names listed in tests/fuzz/regressions/OPEN (one per line, `#` comments): fuzz
    regressions whose compiler bug is not fixed yet, so they are not run here."""
    path = os.path.join(REGRESSIONS, "OPEN")
    if not os.path.exists(path):
        return set()
    return {line.split("#", 1)[0].strip() for line in open(path)} - {""}


def expect_stem(src):
    """Path without extension of a program's .expect / .err files: next to the source,
    except for lib/crypto/NAME.clv, whose expectations live in tests/crypto/."""
    stem = os.path.splitext(src)[0]
    if os.path.dirname(src) == os.path.join(ROOT, "lib", "crypto"):
        return os.path.join(ROOT, "tests", "crypto", os.path.basename(stem))
    return stem


def collect(opts):
    """(programs to run, open fuzz regressions left out)."""
    progs = sorted(glob.glob(os.path.join(ROOT, "tests", "cases", "*.clv")))
    progs += sorted(glob.glob(os.path.join(ROOT, "examples", "*.clv")))
    progs += sorted(glob.glob(os.path.join(ROOT, "lib", "crypto", "*.clv")))
    progs += sorted(glob.glob(os.path.join(ROOT, "tests", "sched", "*.clv")))
    # package programs (SPEC-v3 §8): an entry file with its .expect next to it
    progs += sorted(p for p in glob.glob(os.path.join(ROOT, "tests", "packages", "**", "*.clv"), recursive=True)
                    if os.path.exists(p[:-4] + ".expect"))
    opened = open_regressions()
    regs = sorted(glob.glob(os.path.join(REGRESSIONS, "*.clv")))
    progs += [p for p in regs if os.path.basename(p)[:-4] not in opened]
    left = [os.path.basename(p)[:-4] for p in regs if os.path.basename(p)[:-4] in opened]
    if opts.filter:
        keep = lambda p: any(f in os.path.basename(p) for f in opts.filter)  # noqa: E731
        progs = [p for p in progs if keep(p)]
        left = [p for p in left if keep(p)]
    if opts.under:
        dirs = [d.rstrip("/") + "/" for d in opts.under.split(",") if d]
        progs = [p for p in progs if any(os.path.relpath(p, ROOT).startswith(d) for d in dirs)]
    return progs, left


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("filter", nargs="*", help="only programs whose file name contains one of these")
    ap.add_argument("--under", default="",
                    help="only programs below these directories (comma-separated, e.g. tests/cases,examples)")
    ap.add_argument("--clever", default=os.path.join(ROOT, ".lake", "build", "bin", "clever"))
    ap.add_argument("--cc", default=os.environ.get("CC", "clang"))
    ap.add_argument("--node", default=os.environ.get("NODE", "node"))
    ap.add_argument("--lake", default=os.environ.get("LAKE", "lake"))
    ap.add_argument("--targets", default=",".join(TARGETS))
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 4)
    ap.add_argument("--timeout", type=int, default=120, help="seconds per interpreter call")
    ap.add_argument("--interp-max-perms", type=int, default=2,
                    help="largest chained-permutation count run in the interpreter "
                         "and the Lean model")
    ap.add_argument("--debug-info", action="store_true",
                    help="compile c / wasm / js with `-g` (SPEC-v3 §6.6: #line, DWARF, source "
                         "maps; unoptimized Flow)")
    ap.add_argument("--no-opt", action="store_true",
                    help="compile c / wasm with `--no-opt` (unoptimized Flow)")
    ap.add_argument("--poison", action="store_true",
                    help="fill unwritten heap bytes with 0xA5 on c / wasm / js "
                         "(-DCLEVER_HEAP_POISON, CLEVER_HEAP_POISON=1)")
    ap.add_argument("--tier", choices=["full", "land", "quick"], default="full",
                    help="land: every program on interp and c, the other targets only where "
                         "the change since the merge-base with --base can reach them "
                         "(tools/tiers.py)")
    ap.add_argument("--base", default="main", help="the branch the land tier compares with")
    ap.add_argument("--no-batch", dest="batch", action="store_false",
                    help="one `clever run` process per interpreter call (no `--calls` batches)")
    ap.add_argument("--slowest", type=int, default=0, metavar="N",
                    help="list the N slowest (program, target) pairs")
    ap.add_argument("-v", "--verbose", action="store_true", help="list every failing call")
    ap.add_argument("--no-cache", dest="cache", action="store_false",
                    help="run every program, ignoring results recorded in out/difftest-cache")
    o = ap.parse_args(argv)
    clvsig.CLEVER = o.clever
    if o.poison:
        # wasm: `clever wasm` compiles with CLEVER_WASM_CFLAGS; js: the runtime reads the
        # variable; both are inherited by every child process
        os.environ["CLEVER_WASM_CFLAGS"] = "-O3 -DCLEVER_HEAP_POISON"
        os.environ["CLEVER_HEAP_POISON"] = "1"
    targets = [t for t in o.targets.split(",") if t]
    for t in targets:
        if t not in TARGETS + EXTRA_TARGETS:
            ap.error(f"unknown target {t}")
    cols_all = TARGETS + [t for t in EXTRA_TARGETS if t in targets]
    if not os.path.exists(o.clever):
        print(f"clever binary not found: {o.clever} (run `lake build` first)")
        return 2
    missing = [t for t, tool in (("c", o.cc), ("wasm", o.node),
                                 ("js", o.node), ("lean", o.lake))
               if t in targets and not shutil.which(tool)]
    if missing:
        print(f"missing tools for targets {missing}")
        return 2

    global SLOTS
    SLOTS = threading.BoundedSemaphore(max(1, o.jobs))
    r = Runner(o)
    t_start = time.time()
    # Lean models take a second or more each: check them in the background while the other
    # targets run, and wait for all of them before printing the table.
    lean_pool = cf.ThreadPoolExecutor(max(2, o.jobs // 2))
    lean_jobs = []
    notes = []  # row-level reasons (skipped or failed reference checks), printed once
    progs, open_regs = collect(o)
    # Lean module names are file stems: two programs with one stem get distinct ones
    names, seen = [], {}
    for src in progs:
        stem = os.path.splitext(os.path.basename(src))[0]
        seen[stem] = seen.get(stem, 0) + 1
        names.append(stem if seen[stem] == 1 else f"{stem}_{seen[stem]}")

    # the land tier (tools/tiers.py): every program on the interpreter and C, the other
    # targets where the change can reach them
    all_targets = targets
    if o.tier in ("land", "quick"):
        land_every, land_full = tiers.difftest_plan(tiers.changed_files(o.base),
                                                    quick=o.tier == "quick")
    land_narrowed = []

    def err_matches(want, se):
        """Does stderr `se` have the errors of a .err text (see the module doc)?"""
        lines = [l for l in want.split("\n") if l.strip()]
        count = None
        if lines and lines[0].startswith("# errors:"):
            count = int(lines[0].split(":", 1)[1])
            lines = lines[1:]
        if len(lines) <= 1 and count is None:
            return want in se
        at = 0
        for l in lines:
            k = se.find(l, at)
            if k < 0:
                return False
            at = k + len(l)
        # an error is a line that does not start with a space (`  help: ..` lines are not)
        return count is None or len([l for l in se.split("\n") if l.strip() and not l[0].isspace()]) == count

    def program(src, name):
        """(rows, notes) of one program; its Lean jobs go to lean_jobs."""
        rows, notes = [], []
        targets = all_targets
        unchanged = o.tier in ("land", "quick") and not land_full(src)
        if unchanged:
            targets = [t for t in all_targets if t in land_every or t not in TARGETS]
            if targets != all_targets:
                land_narrowed.append(src)
        targets = trim_targets(src, targets, unchanged and o.tier == "quick")
        stem = expect_stem(src)
        rel = os.path.relpath(src, ROOT)
        cells = {k: Cell() for k in ["check"] + cols_all}
        code, so, se = sh([o.clever, "check", rel])
        if os.path.exists(stem + ".err"):
            want = open(stem + ".err").read().strip()
            good = code == 1 and err_matches(want, se)
            cells["check"].add(good, f"want exit 1 and stderr containing {want!r}; "
                                      f"got exit {code}, stderr {short(se or so, 200)!r}")
            for t in cols_all:
                cells[t].skip()
            rows.append((rel, "err", cells))
            return rows, notes
        cells["check"].add(code == 0, f"clever check: exit {code}: {short(se or so, 300)}")
        if not os.path.exists(stem + ".expect"):
            cells["check"].add(False, "missing .expect")
            rows.append((rel, "run", cells))
            return rows, notes
        calls = parse_expect(stem + ".expect")
        try:
            sigs = clvsig.signatures(clvsig.load_source(src))
        except ValueError as e:
            sigs = {}
            cells["check"].add(False, f"signature parse: {e}")
        native = [c for c in calls if c[0] in sigs and sigs[c[0]].kind == "export" and sigs[c[0]].native]
        if os.path.exists(stem + ".native.expect"):
            # calls too many or too long for the interpreter and the Lean model
            more = parse_expect(stem + ".native.expect")
            bad = [c[0] for c in more if c not in native and not (
                c[0] in sigs and sigs[c[0]].kind == "export" and sigs[c[0]].native)]
            cells["check"].add(not bad, f".native.expect calls non-exports: {sorted(set(bad))}")
            native = native + [c for c in more if c[0] not in bad]
        exported = {n for n, s in sigs.items() if s.kind == "export"}
        extra = poseidon_calls(name, o, exported) if name in POSEIDON_PROGRAMS else []
        if code != 0:
            for t in cols_all:
                cells[t].err("check failed") if t in targets else cells[t].skip()
            rows.append((rel, "run", cells))
            for label, *_ in extra:
                ec = {k: Cell() for k in ["check"] + cols_all}
                for t in cols_all:
                    ec[t].err("check failed") if t in targets else ec[t].skip()
                rows.append((label, "run", ec))
            return rows, notes
        # the Lean model first (it is often the slowest), then the other targets side by
        # side: each writes its own files under out/
        if "lean" in targets:
            fragment = frozenset(n for n, s in sigs.items() if getattr(s, "suspend", False))
            unsafe = frozenset(n for n, s in sigs.items() if getattr(s, "unsafe", False))
            lean_jobs.append(lean_pool.submit(timed, rel, "lean", r.lean, name, rel,
                                              calls[:LEAN_LIB_CALLS] if is_lib(src) else calls,
                                              cells["lean"], fragment, unsafe))
        else:
            cells["lean"].skip()
        work = []
        if "interp" in targets:
            work.append(lambda: timed(rel, "interp", r.interp, rel, calls, cells["interp"]))
        else:
            cells["interp"].skip()
        if "interp-spec" in targets:
            work.append(lambda: timed(rel, "interp-spec", r.interp, rel, calls, cells["interp-spec"],
                                      ["--interp=check"]))
        else:
            cells["interp-spec"].skip()
        if "interp-w32" in targets:
            work.append(lambda: timed(rel, "interp-w32", r.interp, rel, calls, cells["interp-w32"], ["--target", "js"]))
        for t, fn in (("c", r.c), ("wasm", r.wasm), ("js", r.js)):
            if t in targets:
                work.append(lambda t=t, fn=fn: timed(rel, t, fn, name, rel, sigs, native, cells[t]))
            else:
                cells[t].skip()
        with cf.ThreadPoolExecutor(max(1, len(work))) as tex:
            for f in [tex.submit(w) for w in work]:
                f.result()
        rows.append((rel, "run", cells))
        for label, ecalls, esmall, problem in extra:
            ec = {k: Cell() for k in ["check"] + cols_all}
            ec["check"].skip()
            if problem is not None:
                kind, why = problem
                for t in cols_all:
                    ec[t].err(why) if kind == "ERR" and t in targets else ec[t].skip(why)
                notes.append(f"[{label}] {'ERR' if kind == 'ERR' else 'skipped'}: {why}")
                rows.append((label, "run", ec))
                continue
            if "interp" in targets:
                r.interp(rel, esmall, ec["interp"])
            else:
                ec["interp"].skip()
            if "interp-spec" in targets:
                r.interp(rel, esmall, ec["interp-spec"], ["--interp=check"])
            else:
                ec["interp-spec"].skip()
            if "interp-w32" in targets:
                r.interp(rel, esmall, ec["interp-w32"], ["--target", "js"])
            for t, fn in (("c", r.c), ("wasm", r.wasm), ("js", r.js)):
                if t in targets:
                    fn(name + "_extra", rel, sigs, ecalls, ec[t])
                else:
                    ec[t].skip()
            if "lean" in targets:
                lean_jobs.append(lean_pool.submit(
                    r.lean, name + "_extra" + str(len(rows)), rel, esmall, ec["lean"]))
            else:
                ec["lean"].skip()
            rows.append((label, "run", ec))
        return rows, notes

    use_cache = o.cache and os.environ.get("CLEVER_DIFFTEST_CACHE", "1") != "0"
    base_key = cache_base_key(o) if use_cache else None
    keys, from_cache = {}, set()

    def program_targets(src):
        if o.tier in ("land", "quick") and not land_full(src):
            return trim_targets(src, [t for t in all_targets if t in land_every or t not in TARGETS],
                                o.tier == "quick")
        return trim_targets(src, all_targets)

    def cached_program(src, name):
        if not use_cache:
            return program(src, name)
        key = keys[src] = cache_key(base_key, src, program_targets(src))
        path = os.path.join(CACHE_DIR, key + ".json")
        try:
            rec = json.load(open(path))
            if rec["src"] != os.path.relpath(src, ROOT):
                raise ValueError("record of another program")
            rows_ = [(label, kind, {c: cell_from_json(v) for c, v in cells.items()})
                     for label, kind, cells in rec["rows"]]
            from_cache.add(src)
            if o.tier in ("land", "quick") and program_targets(src) != trim_targets(src, all_targets):
                land_narrowed.append(src)
            return rows_, rec["notes"]
        except (OSError, ValueError, KeyError):
            return program(src, name)

    rows = []  # (label, kind, {"check": Cell, target: Cell})
    # programs run in parallel (each child process takes one of the --jobs slots); rows keep
    # the programs' order
    # the programs that took longest last time start first (out/difftest-times.json), so a
    # slow one does not start near the end
    try:
        last = json.load(open(TIMES_FILE))
    except (OSError, ValueError):
        last = {}
    rels = [os.path.relpath(p, ROOT) for p in progs]
    order = sorted(range(len(progs)), key=lambda i: -last.get(rels[i], 1e9))
    with cf.ThreadPoolExecutor(max(1, o.jobs)) as ex:
        futs = {i: ex.submit(cached_program, progs[i], names[i]) for i in order}
        per_prog = {}
        for i in range(len(progs)):
            prog_rows, prog_notes = futs[i].result()
            per_prog[i] = (prog_rows, prog_notes)
            rows += prog_rows
            notes += prog_notes
    for j in lean_jobs:
        j.result()
    lean_pool.shutdown()
    # record the programs that passed everywhere (after the Lean jobs: their cells are final)
    if use_cache:
        os.makedirs(CACHE_DIR, exist_ok=True)
        for i, (prog_rows, prog_notes) in per_prog.items():
            src = progs[i]
            if src in from_cache or src not in keys:
                continue
            if any(cells[c].failed for _, _, cells in prog_rows for c in cells):
                continue
            rec = {"src": os.path.relpath(src, ROOT), "rows": [(label, kind, {c: cell_to_json(v) for c, v in cells.items()})
                            for label, kind, cells in prog_rows], "notes": prog_notes}
            tmp = os.path.join(CACHE_DIR, keys[src] + f".tmp{os.getpid()}")
            with open(tmp, "w") as f:
                json.dump(rec, f)
            os.replace(tmp, os.path.join(CACHE_DIR, keys[src] + ".json"))
    took = dict(last)
    for rel in set(rels):
        took[rel] = 0.0
    for dt, label, _ in TIMINGS:
        if label in took:
            took[label] = max(took[label], round(dt, 1))
    try:
        json.dump(took, open(TIMES_FILE, "w"), indent=0, sort_keys=True)
    except OSError:
        pass

    # ---- table
    w = max([len(l) for l, _, _ in rows] + [8])
    cols = ["check"] + cols_all
    print(f"{'program':<{w}}  " + "  ".join(f"{c:<12}" for c in cols))
    print("-" * (w + 2 + 14 * len(cols)))
    nfail = 0
    for label, _, cells in rows:
        print(f"{label:<{w}}  " + "  ".join(f"{cells[c].text():<12}" for c in cols))
        nfail += any(cells[c].failed for c in cols)
    print("-" * (w + 2 + 14 * len(cols)))
    # ---- details
    shown = 0
    for n in notes:
        print(n)
    noted = {n[1:].split("]", 1)[0] for n in notes}
    for label, _, cells in rows:
        for c in cols:
            cell = cells[c]
            if cell.status == "ERR" and cell.note != "check failed" and label not in noted:
                print(f"[{label} / {c}] ERR: {cell.note}")
            limit = len(cell.fails) if o.verbose else 3
            for f in cell.fails[:limit]:
                print(f"[{label} / {c}] {f}")
                shown += 1
            if len(cell.fails) > limit:
                print(f"[{label} / {c}] ... {len(cell.fails) - limit} more (use -v)")
    if open_regs:
        print(f"not run, listed in tests/fuzz/regressions/OPEN: {', '.join(open_regs)}")
    if land_narrowed:
        cut = sorted(set(all_targets) - set(land_every))
        print(f"land tier: {', '.join(cut)} not run on {len(land_narrowed)} unchanged program(s) "
              f"(tools/tiers.py; the full tier runs them)")
    for dt, label, t in sorted(TIMINGS, reverse=True)[:o.slowest]:
        print(f"slowest: {dt:7.1f}s  {label} / {t}")
    if from_cache:
        print(f"{len(from_cache)} of {len(progs)} program(s) unchanged since a passing run: "
              f"results reused from out/difftest-cache (--no-cache runs them)")
    total = len(rows)
    print(f"{total - nfail}/{total} programs passed on all targets "
          f"({', '.join(targets)}) in {time.time() - t_start:.1f}s")
    return 1 if nfail else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
