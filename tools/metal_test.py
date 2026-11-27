#!/usr/bin/env python3
"""GPU differential tests (SPEC-v1 §10.5), driven by tests/metal/run.sh.

For every program that contains `par(gpu) for` (tests/cases/gpu_*.clvr and the examples that
use it), and for the optimized and the `--no-opt` build of each:

  clever metal F -> C with the launch stubs -> clang, linked with runtime/clever_metal.m
  and the generated driver of tools/c_harness.py; the kernels compiled ahead of time (the
  default, SPEC-v3 §5.3), from source at run time (--msl-source) and unoptimized (--no-opt)

Every call of the program's .expect file then runs on the GPU and must give
  * the expected block of the .expect file (written by an independent Python model, and
    checked against the interpreter by tests/run.sh), and
  * exactly what `clever run` (the reference interpreter) prints for the same call, when
    --interp is given (the default in tests/metal/run.sh);
an expected `trap: ...` must be the trap signal, never another crash.

Also checked: a build run with CLEVER_METAL_DISABLE=1 (no device) must abort with a message
instead of computing anything, and a program without `par(gpu) for` must give byte-for-byte
the output of `clever c`.

Each call runs in its own process (Metal does not survive fork without exec, which the
shared C driver uses to isolate traps).

  python3 tools/metal_test.py [filter...] [--interp] [-v] [--jobs N]
Exit code 1 on any mismatch; 0 with a `skip` line when the machine has no Metal device.
"""
import argparse
import concurrent.futures as cf
import glob
import os
import signal
import subprocess
import sys

TOOLS = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(TOOLS)
sys.path.insert(0, TOOLS)
import c_harness  # noqa: E402
import clvsig  # noqa: E402
from difftest import Ulp, native_expect, parse_expect, sh, short  # noqa: E402

OUT = os.path.join(ROOT, "out", "metal")
FRAMEWORKS = ["-framework", "Metal", "-framework", "Foundation"]
TRAP_SIGNAL = signal.SIGTRAP if os.uname().machine in ("arm64", "aarch64") else signal.SIGILL


def programs(filters):
    ps = sorted(glob.glob(os.path.join(ROOT, "tests", "cases", "*.clvr")))
    ps += sorted(glob.glob(os.path.join(ROOT, "examples", "*.clvr")))
    ps = [p for p in ps if "par(gpu)" in open(p).read() and os.path.exists(os.path.splitext(p)[0] + ".expect")]
    if filters:
        ps = [p for p in ps if any(f in os.path.basename(p) for f in filters)]
    return ps


def build(o, src, tag, flags):
    """The driver executable for `src`, or (None, error)."""
    name = os.path.splitext(os.path.basename(src))[0] + tag
    cfile = os.path.join(OUT, name + ".c")
    code, so, se = sh([o.clever, "metal", src, *flags, "-o", cfile])
    if code != 0:
        return None, f"clever metal: {short(se or so)}"
    # SPEC-v3 §5.3: kernels are compiled ahead of time unless --msl-source is given
    aot = "_lib[] = {" in open(cfile).read()
    if aot == ("--msl-source" in flags):
        return None, "clever metal: " + ("embedded a metallib with --msl-source" if aot
                                         else "no ahead-of-time metallib embedded")
    sigs = clvsig.signatures(open(src).read())
    exports = [s for s in sigs.values() if s.kind == "export" and s.native]
    externs = [s for s in sigs.values() if s.kind == "extern"]
    hfile = os.path.join(OUT, name + "_harness.c")
    open(hfile, "w").write(c_harness.generate(exports, externs, bench=True))
    exe = os.path.join(OUT, name)
    # a module with a CPU `par for` as well runs it through the thread runtime (§10.4)
    rt = [os.path.join(ROOT, "runtime", "clever_rt.c")] if any(k in open(cfile).read() for k in ("clv_par_for(", "clv_tasks_run(")) else []
    code, so, se = sh([o.cc, "-std=c11", "-O2", "-w", cfile, hfile, o.rt, *rt, *FRAMEWORKS, "-o", exe])
    if code != 0:
        return None, f"clang: {short(se)}"
    return exe, None


def run_call(o, exe, fn, args, env=None):
    """One call in its own process: the driver's line, as tools/c_harness.py prints it."""
    try:
        p = subprocess.run([exe, "0", fn, *args], capture_output=True, text=True,
                           timeout=o.timeout, env=env)
    except subprocess.TimeoutExpired:
        return "ERROR timeout", ""
    if p.returncode < 0:
        sig = -p.returncode
        return ("TRAP" if sig == TRAP_SIGNAL else f"ERROR signal {sig}"), p.stderr
    lines = p.stdout.splitlines()
    if p.returncode != 0 or not lines:
        return f"ERROR exit {p.returncode} {short(p.stdout)}", p.stderr
    return lines[0], p.stderr


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("filter", nargs="*")
    ap.add_argument("--clever", default=os.path.join(ROOT, ".lake", "build", "bin", "clever"))
    ap.add_argument("--cc", default=os.environ.get("CC", "clang"))
    ap.add_argument("--interp", action="store_true", help="also compare with `clever run` directly")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--timeout", type=int, default=120)
    ap.add_argument("-v", "--verbose", action="store_true")
    o = ap.parse_args(argv)
    os.makedirs(OUT, exist_ok=True)

    # the runtime, once; and is there a device at all?
    o.rt = os.path.join(OUT, "clever_metal.o")
    code, so, se = sh([o.cc, "-O2", "-Wall", "-Wextra", "-Werror", "-fobjc-arc", "-c",
                       os.path.join(ROOT, "runtime", "clever_metal.m"), "-o", o.rt])
    if code != 0:
        print(f"FAIL runtime/clever_metal.m does not compile: {short(se, 2000)}")
        return 1
    probe = os.path.join(OUT, "probe")
    open(probe + ".c", "w").write('#include "clever_metal.h"\nint main(void) { return clv_metal_available() ? 0 : 7; }\n')
    code, so, se = sh([o.cc, "-I", os.path.join(ROOT, "runtime"), probe + ".c", o.rt, *FRAMEWORKS, "-o", probe])
    if code != 0:
        print(f"FAIL probe does not link: {short(se, 2000)}")
        return 1
    if subprocess.run([probe]).returncode != 0:
        print("skip: no Metal device on this machine; nothing was run")
        return 0

    failures, total, rows = [], 0, []
    for src in programs(o.filter):
        calls = parse_expect(os.path.splitext(src)[0] + ".expect")
        sigs = clvsig.signatures(open(src).read())
        row = [os.path.relpath(src, ROOT)]
        # AOT metallib (the default), the same compiled from source at run time, and
        # unoptimized kernels: each call must give the expected and the interpreter's output
        for tag, flags in (("", []), ("_src", ["--msl-source"]), ("_noopt", ["--no-opt"])):
            exe, err = build(o, src, tag, flags)
            label = {"": "opt", "_src": "msl-source", "_noopt": "no-opt"}[tag]
            if err:
                failures.append(f"{row[0]} [{label}]: {err}")
                row.append("ERROR")
                continue

            def one(c, exe=exe):
                fn, args, want = c
                # a borrowed record or a record slice crosses as its bytes (tools/clvsig.py)
                got, _ = run_call(o, exe, fn, sigs[fn].native_args(args))
                got = sigs[fn].native_got(got)
                bad = []
                if got != native_expect(want):
                    bad.append(f"want {short(native_expect(want), 160)!r}, got {short(got, 160)!r}")
                if o.interp:
                    code, so, se = sh([o.clever, "run", src, fn] + args, timeout=o.timeout)
                    ref = native_expect(so.rstrip("\n")) if code in (0, 3) else f"<clever run exit {code}>"
                    if isinstance(want, Ulp):
                        # FastF32 (SPEC-v3 §5.7): the GPU is within the stated tolerance
                        ref = Ulp(ref, want.ulp)
                    if got != ref:
                        bad.append(f"interpreter {short(ref, 160)!r}, GPU {short(got, 160)!r}")
                return fn, args, bad

            good = 0
            with cf.ThreadPoolExecutor(o.jobs) as ex:
                for fn, args, bad in ex.map(one, calls):
                    total += 1
                    if bad:
                        failures.append(f"{row[0]} [{label}] {fn} {' '.join(args)}: {'; '.join(bad)}")
                    else:
                        good += 1
            row.append(f"{'ok' if good == len(calls) else 'FAIL'} {good}/{len(calls)}")
            # no device: a message and abort(), not a result (first call that launches)
            if not tag and calls:
                env = dict(os.environ, CLEVER_METAL_DISABLE="1")
                seen = False
                for fn, args, want in calls:
                    got, se = run_call(o, exe, fn, sigs[fn].native_args(args), env)
                    got = sigs[fn].native_got(got)
                    if got == f"ERROR signal {int(signal.SIGABRT)}" and "no Metal device" in se:
                        seen = True
                        break
                    if not want.startswith("trap:") and got == native_expect(want):
                        continue  # a call that never launches (count 0) may still return
                    failures.append(f"{row[0]} [no device] {fn}: got {short(got)!r} {short(se)!r}")
                    break
                row.append("ok" if seen else "FAIL")
        rows.append(row)

    # a program without par(gpu) is exactly `clever c`
    plain = os.path.join(ROOT, "examples", "goldilocks.clvr")
    a = sh([o.clever, "c", plain])
    b = sh([o.clever, "metal", plain])
    if a[0] != 0 or a != b:
        failures.append("examples/goldilocks.clvr: `clever metal` differs from `clever c`")

    w = max([len(r[0]) for r in rows] + [10])
    print(f"{'program':<{w}}  {'gpu (AOT)':<12} {'no device':<10} {'--msl-source':<12} {'--no-opt':<12}")
    for r in rows:
        cells = r[1:] + [""] * 4
        print(f"{r[0]:<{w}}  {cells[0]:<12} {cells[1]:<10} {cells[2]:<12} {cells[3]:<12}")
    for f in failures if o.verbose else failures[:20]:
        print("  FAIL " + f)
    if len(failures) > 20 and not o.verbose:
        print(f"  ... {len(failures) - 20} more (-v)")
    print(f"{total} GPU calls, {len(failures)} failures"
          + (" (each compared with the interpreter as well)" if o.interp else ""))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
