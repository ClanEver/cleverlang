#!/usr/bin/env python3
"""clever-torture: 5-backend differential runner and delta shrinker.

    python3 tools/torture/run.py --seeds 0:500 [--jobs 6] [--targets all] [--keep]
    python3 tools/torture/run.py --file prog.clvr --calls calls.txt      # one program
    python3 tools/torture/run.py --shrink out/torture/fail/SEED          # minimise a failure
    python3 tools/torture/run.py --shrink prog.clvr --calls calls.txt

Every program (from tools/torture/gen.py) is run on

  ref     `clever run --calls --interp=check`: the reference interpreter (Flow.Interp), after
          the fast interpreter's whole result (outcome, memory, steps, heap, output) was
          compared with it; a leak or a double free is reported by the interpreter itself
  iopt    `clever run --target c`: the interpreter on the optimized Flow the C backend prints
  iw32    `clever run --target js`: the interpreter on the Flow legalized for w32
  csan    `clever c --tv=strict` + clang -O0 -fsanitize=address,undefined: zero sanitizer
          reports, and `clv_heap_used == 0` after every call that returns
  copt    the same C at clang -O3 -Wall -Werror, also checked for `clv_heap_used == 0`
  cnoopt  `clever c --no-opt` + clang -O1 (bonus)
  wasm    `clever wasm --direct` + `wasm-validate` (Wasm 2.0) + Node
  js      `clever js` (w32) + Node (trap reasons compared exactly)
  noabort `clever c --require-noabort` on programs with a `@noabort` function (build only)

Verdicts: `clever` must not crash or report an internal error; `--tv=strict` must accept;
every target must agree with `ref` on value / trap (and on the trap reason where the target
reports one); the sanitizer build must be silent and leak-free; wasm-validate must accept.

Failures are saved under out/torture/fail/SEED/ (program, calls, report.json). Shrinking
deletes functions, statements, blocks and sub-expressions while the failure keeps its
signature (kind + target), and writes min.clvr / min.calls next to the input.
"""
import argparse
import concurrent.futures as cf
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time

TOOLS = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ROOT = os.path.dirname(TOOLS)
sys.path.insert(0, os.path.join(TOOLS, "torture"))
sys.path.insert(0, TOOLS)
import gen  # noqa: E402
import clvsig  # noqa: E402

CLEVER = os.environ.get("CLEVER") or os.path.join(ROOT, ".lake", "build", "bin", "clever")
CC = os.environ.get("CC", "/usr/bin/clang")
NODE = shutil.which("node") or "node"
WASM_VALIDATE = shutil.which("wasm-validate")
OUT = os.path.join(ROOT, "out", "torture")
ALL_TARGETS = ["ref", "iopt", "iw32", "csan", "copt", "cnoopt", "wasm", "js", "noabort"]
SAN = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
ICE = re.compile(r"internal error|PANIC|panic|uncaught exception|INTERNAL|stack overflow detected|Segmentation", re.I)

CTYPE = {"Bool": "uint8_t", "U8": "uint8_t", "U16": "uint16_t", "U32": "uint32_t",
         "U64": "uint64_t", "U128": "unsigned __int128", "I8": "uint8_t", "I16": "uint16_t",
         "I32": "uint32_t", "I64": "uint64_t", "I128": "unsigned __int128"}


def sh(cmd, inp=None, timeout=120, cwd=None, env=None):
    try:
        p = subprocess.run(cmd, input=inp, capture_output=True, text=True, timeout=timeout,
                           cwd=cwd, env=env)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return -999, "", f"timeout after {timeout}s: {' '.join(cmd[:3])}"
    except OSError as e:
        return -998, "", str(e)


def short(s, n=400):
    s = (s or "").strip().replace("\n", " | ")
    return s if len(s) <= n else s[:n] + " ..."


# ------------------------------------------------------------------------- calls

def read_calls(path):
    out = []
    for line in open(path):
        parts = line.split()
        if parts:
            out.append((parts[0], parts[1:]))
    return out


def write_calls(path, calls):
    open(path, "w").write("".join(f"{fn} {' '.join(a)}\n" for fn, a in calls))


def parse_batch(so, n):
    """`clever run --calls` output: per call `>>> code nout nerr ms` then the lines."""
    res = []
    lines = so.split("\n")
    i = 0
    while len(res) < n and i < len(lines) and lines[i].startswith(">>> "):
        head = lines[i][4:].split()
        c, nout, nerr = int(head[0]), int(head[1]), int(head[2])
        body = lines[i + 1:i + 1 + nout + nerr]
        i += 1 + nout + nerr
        res.append((c, "\n".join(body[:nout]), "\n".join(body[nout:])))
    return res


def outcome_of_interp(c, out, err):
    """('val', text) | ('trap', reason) | ('err', text)."""
    t = out.strip()
    if t.startswith("trap: "):
        return ("trap", t[len("trap: "):])
    if c != 0 or err.strip():
        return ("err", short(err or out, 300))
    return ("val", t)


def outcome_of_native(line):
    if line is None:
        return ("err", "<missing>")
    if line.startswith("R "):
        return ("val", line[2:].strip())
    if line == "TRAP":
        return ("trap", None)
    if line.startswith("TRAP "):
        return ("trap", line[5:].strip())
    return ("err", line[:300])


# ------------------------------------------------------------------------- C harness

def c_lit(ty, a):
    if ty == "Bool":
        return "1" if a == "true" else "0"
    w = gen.W[ty]
    v = int(a)
    if v < 0:
        v += 1 << w
    if w == 128:
        hi, lo = v >> 64, v & ((1 << 64) - 1)
        return f"(((unsigned __int128){hi}ULL << 64) | (unsigned __int128){lo}ULL)"
    return f"({CTYPE[ty]}){v}ULL"


def c_harness(sigs, calls, has_heap):
    """Appended to the emitted C (same translation unit, so it sees `clv_heap_used`). Each
    call runs in a forked child: `R <u64> H <heap bytes still allocated>`, `TRAP` (the
    signal of __builtin_trap), or `ERROR <what>`."""
    cases = []
    for k, (fn, args) in enumerate(calls):
        ptys = sigs.get(fn)
        if ptys is None or len(ptys) != len(args):
            raise KeyError(f"no export {fn} taking {len(args)} arguments")
        cargs = ", ".join(c_lit(t, a) for t, a in zip(ptys, args))
        cases.append(f"    case {k}: r = {fn}({cargs}); break;")
    heap = "clv_heap_used" if has_heap else "0"
    return f"""
/* ---- clever-torture harness ---- */
#include <stdio.h>
#include <stdlib.h>
#include <signal.h>
#include <unistd.h>
#include <sys/wait.h>
static void clvt_one(int k) {{
  uint64_t r = 0;
  switch (k) {{
{chr(10).join(cases)}
    default: _exit(3);
  }}
  printf("R %llu H %llu\\n", (unsigned long long)r, (unsigned long long)({heap}));
  fflush(stdout);
  _exit(0);
}}
int main(void) {{
  for (int k = 0; k < {len(calls)}; k++) {{
    fflush(stdout);
    pid_t pid = fork();
    if (pid == 0) clvt_one(k);
    int st = 0;
    waitpid(pid, &st, 0);
    if (WIFSIGNALED(st) && (WTERMSIG(st) == SIGTRAP || WTERMSIG(st) == SIGILL)) printf("TRAP\\n");
    else if (WIFSIGNALED(st)) printf("ERROR signal %d\\n", WTERMSIG(st));
    else if (WEXITSTATUS(st) != 0) printf("ERROR exit %d\\n", WEXITSTATUS(st));
    fflush(stdout);
  }}
  return 0;
}}
"""


def entry_sigs(src):
    """{fn: [param types]} of the `export fun`s (scalar parameters, U64 result)."""
    out = {}
    for m in re.finditer(r"export fun (\w+)\(([^)]*)\): U64", src):
        ps = [p.split(":")[1].strip() for p in m.group(2).split(",") if p.strip()]
        out[m.group(1)] = ps
    return out


# ------------------------------------------------------------------------- one program

class Result:
    def __init__(self):
        self.fails = []  # (kind, target, detail)
        self.stats = {}  # target -> calls agreeing
        self.ncalls = 0
        self.ref = []

    def fail(self, kind, target, detail):
        self.fails.append((kind, target, short(detail, 1200)))

    @property
    def sig(self):
        return sorted({(k, t) for k, t, _ in self.fails})

    @property
    def fine_sig(self):
        """(kind, target, what): `what` names the compiler message class (a clang warning
        flag, an internal error's text without names and positions), so a shrink keeps the
        same bug rather than any failure of the same kind."""
        out = set()
        for k, t, d in self.fails:
            w = ""
            if k == "cc":
                m = re.search(r"\[(-W[\w-]+)", d)
                w = m.group(1) if m else re.sub(r"\S*:\d+:\d+:", "", d)[:60]
            elif k in ("ice", "tv-reject", "build", "noabort-reject"):
                m = re.search(r"(internal error[^|]*|translation validation[^|]*|error[^|]*)", d)
                w = re.sub(r"`[^`]*`|\b[a-z]\w*\d+\b|\d+", "_", m.group(1) if m else d)[:80]
            out.add((k, t, w))
        return sorted(out)


def run_program(src_path, calls, d, targets, timeout=120):
    """Run one program on every target in `targets`; returns a Result."""
    R = Result()
    R.ncalls = len(calls)
    src = open(src_path).read()
    cfile = os.path.join(d, "calls.txt")
    write_calls(cfile, calls)
    # ---- ref
    code, so, se = sh([CLEVER, "run", src_path, "--calls", cfile, "--interp=check"],
                      timeout=timeout * 3)
    batch = parse_batch(so, len(calls))
    if len(batch) != len(calls):
        kind = "ice" if ICE.search(se) else ("reject" if code == 1 else "ref-crash")
        R.fail(kind, "ref", se or so)
        return R
    ref = [outcome_of_interp(*b) for b in batch]
    # a program the front end refuses: every call fails with the same compile-time message
    if ref and all(o[0] == "err" for o in ref) and len({o[1] for o in ref}) == 1 and \
            re.search(r"\.clvr:\d+:\d+:", ref[0][1]):
        R.fail("ice" if ICE.search(ref[0][1]) else "reject", "ref", ref[0][1])
        return R
    R.ref = ref
    for k, o in enumerate(ref):
        if o[0] == "err":
            R.fail("interp-error", "ref", f"call {k} {calls[k]}: {o[1]}")
    R.stats["ref"] = len(calls)

    def compare(target, outs, reasons):
        good = 0
        for k, (want, got) in enumerate(zip(ref, outs)):
            if want[0] == "err":
                continue
            ok = got[0] == want[0] and (got[0] != "val" or got[1] == want[1])
            if ok and reasons and got[0] == "trap" and got[1] is not None and got[1] != want[1]:
                ok = False
            if ok:
                good += 1
            else:
                R.fail("diverge", target, f"call {k} {calls[k][0]} {' '.join(calls[k][1])}: "
                                          f"ref {want} vs {target} {got}")
        R.stats[target] = good

    # ---- interpreter on optimized / legalized Flow
    for t, tgt in (("iopt", "c"), ("iw32", "js")):
        if t not in targets:
            continue
        code, so, se = sh([CLEVER, "run", src_path, "--calls", cfile, "--target", tgt],
                          timeout=timeout * 3)
        b = parse_batch(so, len(calls))
        if len(b) != len(calls):
            R.fail("ice" if ICE.search(se) else "build", t, se or so)
            continue
        compare(t, [outcome_of_interp(*x) for x in b], True)

    sigs = entry_sigs(src)

    # ---- C
    def c_target(label, cflags_clever, ccflags, check_heap, opt_c=None):
        cpath = opt_c or os.path.join(d, f"{label}.c")
        if opt_c is None:
            code, so, se = sh([CLEVER, "c", src_path, *cflags_clever, "-o", cpath], timeout=timeout * 3)
            if code != 0:
                if "translation validation" in se:
                    R.fail("tv-reject", label, se)
                else:
                    R.fail("ice" if ICE.search(se) else "build", label, se or so)
                return None
        ctext = open(cpath).read()
        has_heap = "static uint64_t clv_heap_used" in ctext
        hpath = os.path.join(d, f"{label}_h.c")
        open(hpath, "w").write(ctext + c_harness(sigs, calls, has_heap))
        exe = os.path.join(d, f"{label}.exe")
        # a module with `par` runs its loops on the thread runtime (SPEC-v1 §10.4)
        rt = [os.path.join(ROOT, "runtime", "clever_rt.c")] \
            if "clv_par_for(" in ctext or "clv_tasks_run(" in ctext or "clv_par" in ctext else []
        code, so, se = sh([CC, "-std=c11", *ccflags, hpath, *rt, "-lm", "-o", exe], timeout=timeout * 3)
        if code != 0:
            R.fail("cc", label, se)
            return cpath
        env = dict(os.environ, ASAN_OPTIONS="detect_leaks=0:abort_on_error=0",
                   UBSAN_OPTIONS="print_stacktrace=1")
        code, so, se = sh([exe], timeout=timeout * 2, env=env)
        lines = so.splitlines()
        outs = []
        for k in range(len(calls)):
            line = lines[k] if k < len(lines) else None
            if line and line.startswith("R ") and " H " in line:
                v, hused = line[2:].split(" H ")
                if check_heap and int(hused) != 0 and ref[k][0] == "val":
                    R.fail("leak", label, f"call {k} {calls[k]}: clv_heap_used = {hused} after return")
                line = "R " + v
            outs.append(outcome_of_native(line))
        if "ERROR: AddressSanitizer" in se or "runtime error:" in se:
            R.fail("sanitizer", label, se[:3000])
        compare(label, outs, False)
        return cpath

    opt_c = None
    if "csan" in targets or "copt" in targets or "cstrict" in targets:
        opt_c = os.path.join(d, "opt.c")
        code, so, se = sh([CLEVER, "c", src_path, "--tv=strict", "-o", opt_c], timeout=timeout * 3)
        if code != 0:
            R.fail("tv-reject" if "translation validation" in se else
                   ("ice" if ICE.search(se) else "build"), "c-strict", se or so)
            opt_c = None
    if opt_c and "csan" in targets:
        c_target("csan", [], ["-O0", "-g", "-w", *SAN], True, opt_c)
    if opt_c and "copt" in targets:
        c_target("copt", [], ["-O3", "-Wall", "-Werror", "-Wno-incompatible-library-redeclaration",
                              "-Wno-unused-function"], True, opt_c)
    if "cnoopt" in targets:
        c_target("cnoopt", ["--no-opt"], ["-O1", "-w"], True)
    if "noabort" in targets and "@noabort" in src:
        code, so, se = sh([CLEVER, "c", src_path, "--require-noabort", "-o", os.path.join(d, "na.c")],
                          timeout=timeout * 3)
        if code != 0:
            R.fail("noabort-reject", "noabort", se or so)

    # ---- wasm (direct) and JS through Node
    nsigs = None
    if "wasm" in targets or "js" in targets:
        try:
            nsigs = clvsig.signatures(src)
        except Exception as e:  # noqa: BLE001
            R.fail("harness", "sigs", str(e))
    if nsigs is not None:
        jcalls = [[fn, nsigs[fn].native_args(a)] for fn, a in calls]
        jsigs = {n: s.json() for n, s in nsigs.items() if s.kind == "export"}
        if "wasm" in targets:
            wpath = os.path.join(d, "p.wasm")
            code, so, se = sh([CLEVER, "wasm", src_path, "--direct", "-o", wpath], timeout=timeout * 3)
            if code != 0:
                R.fail("ice" if ICE.search(se) else "build", "wasm", se or so)
            else:
                ok = True
                if WASM_VALIDATE:
                    code, so, se = sh([WASM_VALIDATE, wpath])
                    if code != 0:
                        R.fail("wasm-validate", "wasm", se or so)
                        ok = False
                if ok:
                    spec = os.path.join(d, "wasm.json")
                    json.dump({"wasm": wpath, "sigs": jsigs, "calls": jcalls}, open(spec, "w"))
                    code, so, se = sh([NODE, os.path.join(TOOLS, "wasm_run.mjs"), spec], timeout=timeout * 2)
                    lines = so.splitlines()
                    compare("wasm", [outcome_of_native(lines[k] if k < len(lines) else None)
                                     for k in range(len(calls))], False)
                    if code != 0 and not so:
                        R.fail("node", "wasm", se)
        if "js" in targets:
            jpath = os.path.join(d, "p.mjs")
            code, so, se = sh([CLEVER, "js", src_path, "-o", jpath], timeout=timeout * 3)
            if code != 0:
                R.fail("ice" if ICE.search(se) else "build", "js", se or so)
            else:
                spec = os.path.join(d, "js.json")
                json.dump({"js": jpath, "sigs": jsigs, "calls": jcalls}, open(spec, "w"))
                code, so, se = sh(["bash", "-c", 'if ulimit -s 60000 2>/dev/null; then exec "$0" --stack-size=50000 "$@"; '
                                   'else exec "$0" "$@"; fi', NODE, os.path.join(TOOLS, "wasm_run.mjs"), spec],
                                  timeout=timeout * 2)
                lines = so.splitlines()
                compare("js", [outcome_of_native(lines[k] if k < len(lines) else None)
                               for k in range(len(calls))], True)
                if code != 0 and not so:
                    R.fail("node", "js", se)
    return R


# ------------------------------------------------------------------------- campaign

def run_seed(seed, targets, keep, profile=None):
    src, calls = gen.generate(seed, profile)
    d = os.path.join(OUT, "work", str(seed))
    os.makedirs(d, exist_ok=True)
    p = os.path.join(d, "p.clvr")
    open(p, "w").write(src)
    t0 = time.time()
    R = run_program(p, calls, d, targets)
    dt = time.time() - t0
    if R.fails:
        f = os.path.join(OUT, "fail", str(seed))
        os.makedirs(f, exist_ok=True)
        shutil.copy(p, os.path.join(f, "p.clvr"))
        write_calls(os.path.join(f, "calls.txt"), calls)
        json.dump({"seed": seed, "fails": R.fails, "stats": R.stats, "sig": R.sig,
                   "targets": targets}, open(os.path.join(f, "report.json"), "w"), indent=1)
    if not keep:
        shutil.rmtree(d, ignore_errors=True)
    return seed, R, dt


def snapshot_clever():
    """Run a campaign on a copy of the compiler, so a rebuild during it cannot break it."""
    global CLEVER
    os.makedirs(os.path.join(OUT, "bin"), exist_ok=True)
    snap = os.path.join(OUT, "bin", f"clever-{os.getpid()}")
    shutil.copy2(CLEVER, snap)
    CLEVER = snap
    clvsig.CLEVER = snap
    return snap


def campaign(a):
    lo, hi = map(int, a.seeds.split(":"))
    snapshot_clever()
    targets = ALL_TARGETS if a.targets == "all" else a.targets.split(",")
    os.makedirs(OUT, exist_ok=True)
    log = open(os.path.join(OUT, f"campaign_{lo}_{hi}.jsonl"), "a")
    t0 = time.time()
    n = execs = calls = traps = 0
    bad = {}
    lock = threading.Lock()
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        futs = [ex.submit(run_seed, s, targets, a.keep, a.profile) for s in range(lo, hi)]
        for fu in cf.as_completed(futs):
            seed, R, dt = fu.result()
            with lock:
                n += 1
                calls += R.ncalls
                traps += sum(1 for o in R.ref if o[0] == "trap")
                execs += sum(1 for t in R.stats if t != "ref") + 1
                rec = {"seed": seed, "ok": not R.fails, "sig": R.sig, "stats": R.stats,
                       "calls": R.ncalls, "traps": sum(1 for o in R.ref if o[0] == "trap"),
                       "secs": round(dt, 2)}
                log.write(json.dumps(rec) + "\n")
                log.flush()
                if R.fails:
                    bad[seed] = R.sig
                    print(f"FAIL seed {seed}: {R.sig} :: {R.fails[0][2][:300]}", flush=True)
                if n % 25 == 0 or n == hi - lo:
                    print(f"[{n}/{hi - lo}] {time.time() - t0:.0f}s fails={len(bad)} calls={calls} "
                          f"traps={traps} backend-runs={execs}", flush=True)
    summary = {"seeds": f"{lo}:{hi}", "gen_version": gen.GEN_VERSION, "programs": n, "calls": calls, "ref_traps": traps,
               "backend_program_runs": execs, "targets": targets, "failing_seeds": bad,
               "secs": round(time.time() - t0, 1)}
    json.dump(summary, open(os.path.join(OUT, f"summary_{lo}_{hi}.json"), "w"), indent=1)
    print(json.dumps(summary, indent=1, default=str))
    return 1 if bad else 0


# ------------------------------------------------------------------------- shrinker

def balanced_spans(lines):
    """(start, end) line spans of brace blocks: a line ending in `{` to its matching `}`."""
    spans, stack = [], []
    for i, l in enumerate(lines):
        s = l.rstrip()
        opens = s.count("{") - s.count("}")
        if s.endswith("{") and opens > 0:
            stack.append(i)
        elif s.lstrip().startswith("}") and stack:
            j = stack.pop()
            if not s.endswith("{"):
                spans.append((j, i))
            else:
                stack.append(j)
    return spans


def paren_groups(line):
    out, st = [], []
    for i, ch in enumerate(line):
        if ch == "(":
            st.append(i)
        elif ch == ")" and st:
            j = st.pop()
            out.append((j, i + 1))
    return out


REPL = ["0u64", "1u64", "true", "false", "0u32", "1u32", "0u8", "0i32"]


def shrink(path, calls, targets, want_sig, budget=6000):
    d = tempfile.mkdtemp(prefix="shrink", dir=os.path.join(OUT))
    tests = [0]

    def interesting(text, cs):
        tests[0] += 1
        p = os.path.join(d, "t.clvr")
        open(p, "w").write(text)
        wd = tempfile.mkdtemp(dir=d)
        try:
            R = run_program(p, cs, wd, targets, timeout=60)
        except Exception:  # noqa: BLE001  (a candidate the harness cannot drive)
            return False
        finally:
            shutil.rmtree(wd, ignore_errors=True)
        sig = set(R.fine_sig)
        return bool(sig) and set(want_sig) <= sig and not any(k == "reject" for k, _, _ in sig)

    text = open(path).read()
    # one failing call is enough
    for k in range(len(calls)):
        if len(calls) > 1 and interesting(text, [calls[k]]):
            calls = [calls[k]]
            break
    assert interesting(text, calls), "the failure does not reproduce"
    changed = True
    while changed and tests[0] < budget:
        changed = False
        lines = text.split("\n")
        # 1. brace blocks, largest first (functions, loops, ifs)
        for (i, j) in sorted(balanced_spans(lines), key=lambda s: s[0] - s[1]):
            if j >= len(lines):
                continue
            cand = "\n".join(lines[:i] + lines[j + 1:])
            if interesting(cand, calls):
                text, changed = cand, True
                break
        if changed:
            continue
        # 2. single lines
        for i in range(len(lines) - 1, -1, -1):
            if not lines[i].strip():
                continue
            cand = "\n".join(lines[:i] + lines[i + 1:])
            if interesting(cand, calls):
                text, changed = cand, True
                lines = text.split("\n")
        if changed:
            continue
        # 2b. pairs of lines (two functions that call each other, a decl and its only use)
        nonblank = [i for i, l in enumerate(lines) if l.strip()]
        for x in range(len(nonblank)):
            for y in range(x + 1, len(nonblank)):
                i, j = nonblank[x], nonblank[y]
                cand = "\n".join(l for k, l in enumerate(lines) if k not in (i, j))
                if interesting(cand, calls):
                    text, changed = cand, True
                    break
            if changed or tests[0] > budget:
                break
        if changed:
            continue
        # 3. unwrap a block: keep its body, drop the header and closing brace
        for (i, j) in balanced_spans(lines):
            cand = "\n".join(lines[:i] + lines[i + 1:j] + lines[j + 1:])
            if interesting(cand, calls):
                text, changed = cand, True
                break
        if changed:
            continue
        # 4. sub-expressions: a parenthesised group by one of its operands or a constant
        for i, l in enumerate(lines):
            if not l.strip():
                continue
            for (a, b) in sorted(paren_groups(l), key=lambda s: s[0] - s[1]):
                inner = l[a + 1:b - 1]
                opts = REPL[:]
                parts = re.split(r" (?:\+%|-%|\*%|\^|&|\||\+|-|\*|/|%|<<|>>|&&|\|\|) ", inner, maxsplit=1)
                if len(parts) == 2:
                    opts = parts + opts
                for o in opts:
                    cand_l = l[:a] + o + l[b:]
                    if cand_l == l:
                        continue
                    cand = "\n".join(lines[:i] + [cand_l] + lines[i + 1:])
                    if interesting(cand, calls):
                        text, changed = cand, True
                        lines = text.split("\n")
                        break
                if changed:
                    break
            if changed:
                break
    # drop prelude helpers that are now unused (cheap pass is covered by the line pass)
    out = os.path.splitext(path)[0]
    open(out + ".min.clvr", "w").write(text)
    write_calls(out + ".min.calls", calls)
    shutil.rmtree(d, ignore_errors=True)
    print(f"shrunk to {len(text.splitlines())} lines in {tests[0]} tests: {out}.min.clvr")
    return text, calls


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--seeds", help="LO:HI")
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--targets", default="all")
    ap.add_argument("--profile", default=None, choices=gen.PROFILES)
    ap.add_argument("--keep", action="store_true")
    ap.add_argument("--file")
    ap.add_argument("--calls")
    ap.add_argument("--shrink")
    ap.add_argument("--budget", type=int, default=6000)
    ap.add_argument("--out", help="results directory (default out/torture)")
    ap.add_argument("--clever", help="the compiler to test (default .lake/build/bin/clever)")
    ap.add_argument("--which", type=int, default=None, help="which failure of the program to shrink for")
    a = ap.parse_args()
    global OUT, CLEVER
    if a.out:
        OUT = os.path.abspath(a.out)
    if a.clever:
        CLEVER = os.path.abspath(a.clever)
        clvsig.CLEVER = CLEVER
    os.makedirs(OUT, exist_ok=True)
    targets = ALL_TARGETS if a.targets == "all" else a.targets.split(",")
    if a.shrink:
        p = a.shrink
        if os.path.isdir(p):
            calls = read_calls(os.path.join(p, "calls.txt"))
            p = os.path.join(p, "p.clvr")
        else:
            calls = read_calls(a.calls)
        wd = tempfile.mkdtemp(dir=OUT)
        full = run_program(p, calls, wd, targets).fine_sig
        if not full:
            print("no failure to shrink")
            return 1
        pick = full[0] if a.which is None else full[a.which]
        # shrink on the failing target only (plus ref)
        # a `--tv=strict` failure needs only the C emission (`cstrict`: no clang builds)
        tg = sorted({"ref", pick[1]} if pick[1] in ALL_TARGETS else {"ref", "cstrict"})
        want = [pick]
        print(f"shrinking for {want} on {tg}")
        shrink(p, calls, tg, want, a.budget)
        return 0
    if a.file:
        d = tempfile.mkdtemp(dir=OUT)
        R = run_program(a.file, read_calls(a.calls), d, targets)
        print(json.dumps({"fails": R.fails, "stats": R.stats, "ref": R.ref}, indent=1))
        return 1 if R.fails else 0
    return campaign(a)


if __name__ == "__main__":
    sys.exit(main())
