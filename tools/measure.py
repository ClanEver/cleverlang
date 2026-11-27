#!/usr/bin/env python3
"""Measurement tools of SPEC-v2 §7, behind `clever profile` and `clever asm`.

  python3 tools/measure.py profile F.clvr --driver D.c [--samples N] [--hz 1000] [--json]
                                    [--opt-off P1,P2] [--cc-flags "-O3 ..."] [-- driver args]
  python3 tools/measure.py asm F.clvr --fn NAME [--cc-flags "-O3 ..."] [--opt-off P1,P2]
                                [--against OBJ_OR_LIB:SYMBOL] [--full] [--json]
  python3 tools/measure.py machine          # the machine label alone

`clever profile ...` and `clever asm ...` run this file with the same arguments (the
`clever` binary is passed in $CLEVER). Works on Linux and macOS, aarch64 and x86_64.

profile (§7.1): builds `clever c F.clvr` with the driver and runtime/clever_prof.c (clang
-O3), runs it N times as fresh processes and prints per run and median: wall time, user and
system CPU time and maximum RSS (os.wait4 in the parent), the hardware counters the
platform allows (else why not), and per-function attribution from SIGPROF samples. The
machine label (OS, kernel, CPU, logical CPUs, load average, OrbStack VM) heads every
report: numbers from different labels never go into one ratio (§0.3 rule 5).

asm (§7.4): compiles with clang, disassembles with llvm-objdump and prints the function's
instruction histogram in the classes below and its size; with --against, the same for a
symbol of an object file or static library, side by side.

Other tools import this module: tools/perf_expect.py, tools/ablate.py.
"""
import json
import os
import platform
import re
import shlex
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RUNTIME = os.path.join(ROOT, "runtime")
DARWIN = platform.system() == "Darwin"


def clever_bin():
    return os.environ.get("CLEVER") or os.path.join(ROOT, ".lake", "build", "bin", "clever")


def cc():
    return os.environ.get("CC", "clang")


def tool(*names):
    """The first of `names` on PATH (also Homebrew's LLVM on macOS)."""
    extra = ["/opt/homebrew/opt/llvm/bin", "/usr/local/opt/llvm/bin"]
    for n in names:
        p = shutil.which(n)
        if p:
            return p
        for d in extra:
            if os.access(os.path.join(d, n), os.X_OK):
                return os.path.join(d, n)
    return None


class Fail(Exception):
    pass


def run(cmd, **kw):
    r = subprocess.run(cmd, capture_output=True, text=True, **kw)
    if r.returncode != 0:
        raise Fail(f"failed (exit {r.returncode}): {shlex.join(cmd)}\n{r.stderr.strip()}")
    return r


# ---------------------------------------------------------------- machine label

def _read(path):
    try:
        with open(path) as f:
            return f.read()
    except OSError:
        return ""


def machine():
    """The machine label of §7.1 as a dict; `str_label` prints it."""
    sysname = platform.system()
    cpu = ""
    if sysname == "Darwin":
        try:
            cpu = run(["sysctl", "-n", "machdep.cpu.brand_string"]).stdout.strip()
        except (Fail, OSError):
            pass
    else:
        info = _read("/proc/cpuinfo")
        m = re.search(r"^model name\s*:\s*(.+)$", info, re.M)
        if m:
            cpu = m.group(1).strip()
        else:
            imp = re.search(r"^CPU implementer\s*:\s*(\S+)", info, re.M)
            part = re.search(r"^CPU part\s*:\s*(\S+)", info, re.M)
            vendors = {"0x41": "ARM", "0x61": "Apple", "0x51": "Qualcomm", "0xc0": "Ampere"}
            if imp:
                cpu = f"{vendors.get(imp.group(1), imp.group(1))} part {part.group(1) if part else '?'}"
    version = _read("/proc/version")
    vm = "OrbStack Linux VM" if "orbstack" in version.lower() else ""
    return {
        "os": sysname, "kernel": platform.release(), "arch": platform.machine(),
        "cpu": cpu or "unknown", "cpus": os.cpu_count(),
        "load": [round(x, 2) for x in os.getloadavg()], "vm": vm,
    }


def str_label(m):
    s = f"{m['os']} {m['kernel']} {m['arch']}, CPU {m['cpu']}, {m['cpus']} logical CPUs"
    if m["vm"]:
        s += f", {m['vm']}"
    return s + f", load average {' '.join(f'{x:.2f}' for x in m['load'])}"


# ---------------------------------------------------------------- building

def clever_c(src, out_c, flags=()):
    """`clever c src -o out_c flags...`."""
    run([clever_bin(), "c", src, "-o", out_c, *flags])


def link(c_files, exe, cflags=None):
    """clang -std=c11 (-O3 by default) with the runtime headers, linking clever_prof.c, and
    the `par for` thread runtime clever_rt.c when a file calls it (SPEC-v1 §10.4)."""
    cflags = list(cflags) if cflags is not None else ["-O3"]
    libs = ["-ldl"] if platform.system() == "Linux" else []  # dladdr before glibc 2.34
    par = any(f.endswith(".c") and ("clv_par_for(" in open(f).read() or "clv_tasks_run(" in open(f).read()) for f in c_files)
    rt = [os.path.join(RUNTIME, "clever_rt.c")] if par else []
    if par and platform.system() == "Linux":
        libs.append("-lpthread")
    run([cc(), "-std=c11", *cflags, "-w", "-I", RUNTIME, *c_files,
         os.path.join(RUNTIME, "clever_prof.c"), *rt, "-o", exe, *libs])


def c_functions(ctext):
    """Names of the functions defined in a `clever c` output."""
    pat = re.compile(r"^(?:static )?(?:inline )?[\w ]+?\b(\w+)\((.*)\) \{$", re.M)
    return {m.group(1) for m in pat.finditer(ctext)}


def clever_name(csym):
    """Clever's name for a C symbol: `clv_f12_msmWindow_impl` -> `msmWindow_impl`."""
    m = re.match(r"clv_f\d+_(.+)$", csym)
    return m.group(1) if m else csym


# ---------------------------------------------------------------- running

def run_rusage(exe, args, env=None, report=None, hz=1000, cwd=None, stdout_path=None):
    """Run `exe args` as a fresh process and reap it with os.wait4: wall time from the
    parent, user / system CPU time and maximum RSS of the child alone. With `report`, the
    clever_prof runtime writes its JSON report there."""
    e = dict(os.environ if env is None else env)
    if report:
        e["CLEVER_PROF_OUT"] = report
        e["CLEVER_PROF_HZ"] = str(hz)
    with tempfile.TemporaryFile() as fo, tempfile.TemporaryFile() as fe:
        t0 = time.perf_counter()
        p = subprocess.Popen([exe, *args], stdout=fo, stderr=fe, env=e, cwd=cwd)
        _, status, ru = os.wait4(p.pid, 0)
        t1 = time.perf_counter()
        p.returncode = os.waitstatus_to_exitcode(status)
        fo.seek(0)
        fe.seek(0)
        out = fo.read().decode(errors="replace")
        err = fe.read().decode(errors="replace")
    rss = ru.ru_maxrss if DARWIN else ru.ru_maxrss * 1024
    return {"exit": p.returncode, "stdout": out, "stderr": err, "wall_s": t1 - t0,
            "user_s": ru.ru_utime, "sys_s": ru.ru_stime, "maxrss_bytes": rss}


# ---------------------------------------------------------------- symbolization

def symbols(exe):
    """Sorted (address, name) of the text symbols of `exe`."""
    nm = tool("llvm-nm", "nm")
    r = run([nm, "-n", "--defined-only", exe] if "llvm" in os.path.basename(nm) or not DARWIN
            else [nm, "-n", exe])
    out = []
    for line in r.stdout.splitlines():
        parts = line.split()
        if len(parts) >= 3 and parts[1] in ("t", "T"):
            name = parts[2]
            if DARWIN and name.startswith("_"):
                name = name[1:]
            out.append((int(parts[0], 16), name))
    return out


def attribute(report, syms, clever_funcs):
    """Samples per function: Clever functions by their Clever name; the rest marked."""
    import bisect
    addrs = [a for a, _ in syms]
    anchor = dict((n, a) for a, n in syms).get("clv_prof_begin")
    slide = int(report["anchor"], 16) - anchor if anchor is not None else 0
    per = {}
    for pc_s, n, obj, sname in report["pcs"]:
        pc = int(pc_s, 16)
        if obj is not None:
            key = f"[{os.path.basename(obj)}] {sname or '?'}"
        else:
            i = bisect.bisect_right(addrs, pc - slide) - 1
            name = syms[i][1] if i >= 0 else "?"
            key = clever_name(name) if name in clever_funcs else f"[C] {name}"
        per[key] = per.get(key, 0) + n
    return per


# ---------------------------------------------------------------- profile

def fmt_bytes(n):
    return f"{n / 2**20:.1f} MiB"


def profile(src, driver, samples=5, hz=1000, args=(), cflags=None, clever_flags=(),
            workdir=None, quiet=False):
    """Build and profile; returns the report dict (see `print_profile`)."""
    work = workdir or tempfile.mkdtemp(prefix="clever-profile-")
    os.makedirs(work, exist_ok=True)
    label = machine()
    cfile = os.path.join(work, "prog.c")
    clever_c(src, cfile, clever_flags)
    exe = os.path.join(work, "prog")
    link([cfile, driver], exe, cflags)
    cfuncs = c_functions(open(cfile).read())
    syms = symbols(exe)
    runs, per = [], {}
    for k in range(samples):
        rep = os.path.join(work, f"report{k}.json")
        if os.path.exists(rep):
            os.remove(rep)
        r = run_rusage(exe, list(args), report=rep, hz=hz)
        if r["exit"] != 0:
            raise Fail(f"run {k + 1}: exit {r['exit']}\n{r['stderr'].strip()}")
        prof = json.load(open(rep))
        r["region"] = prof["region"]
        r["region_wall_s"] = prof["wall_ns"] / 1e9
        r["counters"] = prof["counters"]
        r["samples"] = prof["samples"]
        r["dropped"] = prof["dropped"]
        for f, n in attribute(prof, syms, cfuncs).items():
            per[f] = per.get(f, 0) + n
        runs.append(r)
    med = {}
    for key in ("wall_s", "user_s", "sys_s", "maxrss_bytes", "region_wall_s", "samples"):
        med[key] = statistics.median(r[key] for r in runs)
    for c in runs[0]["counters"]:
        vals = [r["counters"][c].get("value") for r in runs]
        if all(v is not None for v in vals):
            med[c] = statistics.median(vals)
    return {"machine": label, "label": str_label(label), "source": src, "driver": driver,
            "args": list(args), "hz": hz, "runs": runs, "median": med,
            "functions": dict(sorted(per.items(), key=lambda kv: -kv[1])),
            "stdout": runs[0]["stdout"], "binary": exe}


def print_profile(rep, out=sys.stdout):
    p = lambda *a: print(*a, file=out)
    p(f"machine: {rep['label']}")
    region = rep["runs"][0]["region"]
    p(f"program: {rep['source']} with {rep['driver']} {' '.join(rep['args'])}".rstrip())
    p(f"measured: {'the clv_prof_begin/clv_prof_end region' if region else 'the whole process'}"
      " (counters, samples); wall/CPU/RSS: the whole process, from the parent")
    hdr = f"{'run':>4} {'wall s':>9} {'user s':>9} {'sys s':>8} {'max RSS':>11}"
    if region:
        hdr += f" {'region s':>9}"
    cnames = list(rep["runs"][0]["counters"])
    avail = [c for c in cnames if all("value" in r["counters"][c] for r in rep["runs"])]
    for c in avail:
        hdr += f" {c:>16}"
    hdr += f" {'samples':>8}"
    p(hdr)

    def row(name, r):
        s = (f"{name:>4} {r['wall_s']:9.4f} {r['user_s']:9.4f} {r['sys_s']:8.4f} "
             f"{fmt_bytes(r['maxrss_bytes']):>11}")
        if region:
            s += f" {r['region_wall_s']:9.4f}"
        for c in avail:
            v = r["counters"][c]["value"] if "counters" in r else r[c]
            s += f" {int(v):>16,}"
        return s + f" {int(r['samples']):>8}"
    for k, r in enumerate(rep["runs"]):
        p(row(str(k + 1), r))
    p(row("med", dict(rep["median"], counters={c: {"value": rep["median"][c]} for c in avail})))
    for c in cnames:
        if c not in avail:
            err = next((r["counters"][c].get("error") for r in rep["runs"]
                        if "error" in r["counters"][c]), "unavailable")
            p(f"{c}: not available: {err}")
    few = [k + 1 for k, r in enumerate(rep["runs"]) if r["samples"] < 1000]
    if few:
        p(f"warning: runs {', '.join(map(str, few))} collected fewer than 1,000 samples "
          f"(ITIMER_PROF at {rep['hz']} Hz advances with the scheduler tick on Linux); "
          "lengthen the region or raise --hz")
    if any(r["dropped"] for r in rep["runs"]):
        p("warning: the sample buffer overflowed; some samples were dropped")
    total = sum(rep["functions"].values())
    if total:
        p(f"samples by function, {total:,} over {len(rep['runs'])} runs "
          "(time in an inlined function is attributed to its caller):")
        for f, n in list(rep["functions"].items())[:25]:
            p(f"  {100 * n / total:6.2f}%  {n:>8,}  {f}")


def cmd_profile(argv):
    import argparse
    if "--" in argv:
        i = argv.index("--")
        argv, dargs = argv[:i], argv[i + 1:]
    else:
        dargs = []
    ap = argparse.ArgumentParser(prog="clever profile")
    ap.add_argument("src")
    ap.add_argument("--driver", required=True)
    ap.add_argument("--samples", type=int, default=5)
    ap.add_argument("--hz", type=int, default=1000)
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--opt-off", default="")
    ap.add_argument("--cc-flags", default="-O3")
    ap.add_argument("--keep", help="build directory to keep")
    a = ap.parse_args(argv)
    cflags = shlex.split(a.cc_flags)
    clever_flags = ["--opt-off", a.opt_off] if a.opt_off else []
    rep = profile(a.src, a.driver, a.samples, a.hz, dargs, cflags, clever_flags, a.keep)
    if a.json:
        for r in rep["runs"]:
            r.pop("stderr", None)
        json.dump(rep, sys.stdout, indent=1)
        print()
    else:
        sys.stdout.write(rep["stdout"])
        print_profile(rep)
    return 0


# ---------------------------------------------------------------- asm

CLASSES = [
    "mul", "mulhi", "carry", "load", "store", "branch", "select", "simd", "total",
]
CLASS_DOC = {
    "mul": "low multiplies (mul, madd, msub, umull, smull, mneg; imul)",
    "mulhi": "high multiplies (umulh, smulh; x86 mul/mulx)",
    "carry": "add/sub with carry (adds, adcs, adc, subs, sbcs, sbc, ngc; adc, sbb, adcx, adox)",
    "load": "loads (ldr*, ldp, ldur*; x86 memory source operands)",
    "store": "stores (str*, stp, stur*; x86 memory destination operands)",
    "branch": "branches, calls, returns",
    "select": "conditional selects (csel, cset, csetm, csinc, csinv, csneg, cinc, cneg; cmov, set)",
    "simd": "vector instructions",
}


def classify(mn, ops, arch):
    """The classes of one instruction (mnemonic, operand text)."""
    out = []
    if arch in ("arm64", "aarch64"):
        if mn in ("mul", "madd", "msub", "umull", "smull", "mneg", "umaddl", "smaddl",
                  "umsubl", "smsubl", "umnegl", "smnegl"):
            out.append("mul")
        if mn in ("umulh", "smulh"):
            out.append("mulhi")
        if mn in ("adds", "adcs", "adc", "subs", "sbcs", "sbc", "ngc", "ngcs", "cmn", "cmp"):
            if mn not in ("cmp", "cmn"):
                out.append("carry")
        if mn.startswith(("ldr", "ldp", "ldur", "ld1", "ld2", "ld3", "ld4", "ldnp", "ldar", "ldxr")):
            out.append("load")
        if mn.startswith(("str", "stp", "stur", "st1", "st2", "st3", "st4", "stnp", "stlr", "stxr")):
            out.append("store")
        if mn in ("b", "bl", "br", "blr", "ret", "cbz", "cbnz", "tbz", "tbnz") or mn.startswith("b."):
            out.append("branch")
        if mn in ("csel", "cset", "csetm", "csinc", "csinv", "csneg", "cinc", "cneg", "cinv"):
            out.append("select")
        if re.search(r"\bv\d+\.", ops) or re.search(r"\bq\d+\b", ops):
            out.append("simd")
    else:
        if mn.startswith("imul"):
            out.append("mul")
        if mn.startswith("mulx") or re.match(r"mul[bwlq]?$", mn):
            out.append("mulhi")
        if re.match(r"(adc|sbb|adcx|adox)[bwlq]?$", mn):
            out.append("carry")
        mem = [o for o in ops.split(",") if "(" in o or "[" in o]
        if mem and not mn.startswith("lea") and not mn.startswith("nop"):
            last = ops.split(",")[-1]
            if ("(" in last or "[" in last) and len(ops.split(",")) > 1:
                out.append("store")
            else:
                out.append("load")
        if mn.startswith(("j", "call", "ret")):
            out.append("branch")
        if mn.startswith(("cmov", "set")):
            out.append("select")
        if "%xmm" in ops or "%ymm" in ops or "%zmm" in ops:
            out.append("simd")
    return out


def disassemble(path, symbol=None, demangle=True):
    """{symbol: [(addr, mnemonic, operands)]} of the text sections of `path` (an object,
    executable or static library); only `symbol` when given and found by exact name."""
    od = tool("llvm-objdump", "objdump")
    if not od:
        raise Fail("no llvm-objdump (or objdump) on PATH")
    cmd = [od, "-d", "--no-show-raw-insn"]
    if demangle:
        cmd.append("-C")
    r = run(cmd + [path])
    # Apple's assembler labels the start of a section `ltmpN`, and objdump then prints that
    # label instead of the function there (an export at address 0); name it from the symbol
    # table (objects only: in an archive every member starts at 0)
    alias = {}
    nm = tool("llvm-nm", "nm")
    if nm and path.endswith(".o"):
        for line in run([nm, path]).stdout.splitlines():
            p = line.split()
            if len(p) == 3 and p[1] in "Tt" and not p[2].startswith(("ltmp", "l_", "L")):
                alias.setdefault(int(p[0], 16), p[2])
    funcs, cur = {}, None
    head = re.compile(r"^([0-9a-fA-F]+) <(.+)>:$")
    ins = re.compile(r"^\s*([0-9a-fA-F]+):\s+(\S+)\s*(.*)$")
    for line in r.stdout.splitlines():
        m = head.match(line)
        if m:
            name = m.group(2)
            if re.fullmatch(r"ltmp\d+", name) and int(m.group(1), 16) in alias:
                name = alias[int(m.group(1), 16)]
            if DARWIN and name.startswith("_"):
                name = name[1:]
            cur = funcs.setdefault(name, [])
            continue
        if cur is None:
            continue
        m = ins.match(line)
        if m:
            ops = m.group(3).split("//")[0].split(";")[0].split("<")[0].strip()
            cur.append((int(m.group(1), 16), m.group(2), ops))
    return funcs


def find_symbol(funcs, name, what):
    if name in funcs:
        return name
    cands = [n for n in funcs if re.fullmatch(rf"clv_f\d+_{re.escape(name)}", n)]
    if not cands:
        cands = [n for n in funcs if name in n]
    if len(cands) == 1:
        return cands[0]
    if not cands:
        raise Fail(f"{what}: no function {name} in the disassembly (a static function that "
                   "clang inlined everywhere has no body of its own; try its caller)")
    raise Fail(f"{what}: {name} is ambiguous: {', '.join(sorted(cands)[:12])}")


def histogram(insts, arch=None):
    arch = arch or platform.machine()
    h = dict.fromkeys(CLASSES, 0)
    for _, mn, ops in insts:
        for c in classify(mn, ops, arch):
            h[c] += 1
    h["total"] = len(insts)
    return h


def size_of(insts):
    if not insts:
        return 0
    # the last instruction's length: 4 on aarch64; on x86 an estimate from the gaps
    step = 4 if platform.machine() in ("arm64", "aarch64") else 1
    return insts[-1][0] - insts[0][0] + step


def asm_of(src, fn, cflags=None, clever_flags=(), workdir=None):
    """(symbol, instructions) of Clever function `fn` compiled with clang."""
    work = workdir or tempfile.mkdtemp(prefix="clever-asm-")
    cfile = os.path.join(work, "prog.c")
    ofile = os.path.join(work, "prog.o")
    clever_c(src, cfile, clever_flags)
    cflags = list(cflags) if cflags is not None else ["-O3"]
    run([cc(), "-std=c11", *cflags, "-w", "-c", cfile, "-o", ofile])
    funcs = disassemble(ofile)
    sym = find_symbol(funcs, fn, src)
    return sym, funcs[sym]


def cmd_asm(argv):
    import argparse
    ap = argparse.ArgumentParser(prog="clever asm")
    ap.add_argument("src")
    ap.add_argument("--fn", required=True)
    ap.add_argument("--cc-flags", default="-O3")
    ap.add_argument("--opt-off", default="")
    ap.add_argument("--against", help="OBJ_OR_LIB:SYMBOL")
    ap.add_argument("--full", action="store_true")
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args(argv)
    clever_flags = ["--opt-off", a.opt_off] if a.opt_off else []
    sym, insts = asm_of(a.src, a.fn, shlex.split(a.cc_flags), clever_flags)
    h = histogram(insts)
    cols = [(f"{a.fn} ({sym})", h, size_of(insts), insts)]
    if a.against:
        path, _, bsym = a.against.rpartition(":")
        if not path:
            raise Fail("--against needs OBJ_OR_LIB:SYMBOL")
        bf = disassemble(path)
        bname = find_symbol(bf, bsym, path)
        cols.append((bname, histogram(bf[bname]), size_of(bf[bname]), bf[bname]))
    if a.json:
        json.dump([{"symbol": n, "histogram": hh, "bytes": sz} for n, hh, sz, _ in cols],
                  sys.stdout, indent=1)
        print()
        return 0
    print(f"machine: {str_label(machine())}")
    print(f"clang {' '.join(shlex.split(a.cc_flags))}, disassembled with {os.path.basename(tool('llvm-objdump', 'objdump'))}")
    w = 10
    print(f"{'class':<8}" + "".join(f"{(n[:30]):>32}" for n, *_ in cols) +
          (f"{'diff':>{w}}" if len(cols) == 2 else ""))
    for c in CLASSES + ["bytes"]:
        vals = [sz if c == "bytes" else hh[c] for _, hh, sz, _ in cols]
        line = f"{c:<8}" + "".join(f"{v:>32}" for v in vals)
        if len(vals) == 2:
            line += f"{vals[0] - vals[1]:>+{w}}"
        print(line)
    if a.full:
        print()
        for k, v in CLASS_DOC.items():
            print(f"  {k:<7} {v}")
        print()
        lists = [[f"{mn} {ops}".strip() for _, mn, ops in ins] for *_, ins in cols]
        n = max(len(x) for x in lists)
        for i in range(n):
            print("".join(f"{(l[i] if i < len(l) else '')[:44]:<46}" for l in lists).rstrip())
    return 0


def main(argv):
    if not argv:
        print(__doc__, file=sys.stderr)
        return 2
    try:
        if argv[0] == "profile":
            return cmd_profile(argv[1:])
        if argv[0] == "asm":
            return cmd_asm(argv[1:])
        if argv[0] == "machine":
            print(str_label(machine()))
            return 0
    except Fail as e:
        print(f"clever {argv[0]}: {e}", file=sys.stderr)
        return 1
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
