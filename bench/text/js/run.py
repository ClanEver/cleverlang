#!/usr/bin/env python3
"""bench/text/js: base64Encode / base64Decode of lib/std on the JS target (`clever js`, Node).

For every (compiler, standard library) pair given, builds b64.clvr to an ES module; then for
ROUNDS rounds, the pairs alternating, runs each as a fresh Node process that calls the export
with `reps` repetitions (best of 5 after a warm-up) and with 0 (the setup), and prints the
median time per call and the checksums, which must agree across the pairs.

  python3 bench/text/js/run.py [--pair NAME=CLEVER_BIN:STD_DIR ...] [--rounds N] [--n BYTES]
                               [--scans]

--scans times reverse search, one-byte text operations, ASCII case and buffered reads.
"""
import argparse
import os
import shutil
import statistics
import subprocess

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
HERE = os.path.join(ROOT, "bench", "text", "js")
OUT = os.path.join(ROOT, "out", "textbench-js")

NODE = r"""
import { pathToFileURL } from "node:url";
const [file, fn, n, reps] = process.argv.slice(2);
const m = await import(pathToFileURL(file).href);
const env = new Proxy({}, { get: (_, name) => () => { throw new Error(`extern ${String(name)}`); } });
const run = (r) => {
  const inst = m.instantiate({ env });
  const t0 = process.hrtime.bigint();
  const v = inst.exports[fn](Number(n), 0, r, 0);
  return [Number(process.hrtime.bigint() - t0), v];
};
run(Number(reps));
let best = Infinity, base = Infinity, sum = null;
for (let i = 0; i < 5; i++) {
  const [t, v] = run(Number(reps));
  const [t0] = run(0);
  best = Math.min(best, t); base = Math.min(base, t0); sum = v;
}
console.log(String(sum), (best - base) / Number(reps));
"""


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pair", action="append", default=[])
    ap.add_argument("--rounds", type=int, default=5)
    ap.add_argument("--n", type=int, default=1 << 20)
    ap.add_argument("--scans", action="store_true", help="time text scans instead of Base64")
    ap.add_argument("--reps", type=int, default=20)
    o = ap.parse_args()
    pairs = o.pair or ["here=%s:%s" % (os.path.join(ROOT, ".lake", "build", "bin", "clever"),
                                       os.path.join(ROOT, "lib", "std"))]
    os.makedirs(OUT, exist_ok=True)
    node = os.path.join(OUT, "run.mjs")
    with open(node, "w") as f:
        f.write(NODE)
    mods = {}
    stem = "scan" if o.scans else "b64"
    funcs = ("rfindLoop", "linesLoop", "splitLoop", "replaceLoop", "caseLoop", "readLoop") if o.scans else ("encLoop", "decLoop")
    for p in pairs:
        name, rest = p.split("=", 1)
        clever, std = rest.split(":", 1)
        d = os.path.join(OUT, name)
        os.makedirs(d, exist_ok=True)
        shutil.copy(os.path.join(HERE, stem + ".clvr"), d)
        with open(os.path.join(d, "clever.toml"), "w") as f:
            f.write('[deps]\nstd = { path = "%s" }\n' % os.path.abspath(std))
        subprocess.check_call([clever, "js", os.path.join(d, stem + ".clvr"), "-o", os.path.join(d, stem + ".mjs")])
        mods[name] = os.path.join(d, stem + ".mjs")
    for fn in funcs:
        times = {k: [] for k in mods}
        sums = {}
        for r in range(o.rounds):
            order = list(mods) if r % 2 == 0 else list(mods)[::-1]
            for k in order:
                out = subprocess.check_output(["node", node, mods[k], fn, str(o.n), str(o.reps)], text=True)
                s, ns = out.split()
                sums.setdefault(k, s)
                assert sums[k] == s, (fn, k, "checksum changed")
                times[k].append(float(ns))
        assert len(set(sums.values())) == 1, (fn, sums)
        line = "%-8s %d bytes:" % (fn, o.n)
        for k in mods:
            line += "  %s %9.1f us" % (k, statistics.median(times[k]) / 1e3)
        ks = list(mods)
        if len(ks) == 2:
            ratio = statistics.median([y / x for x, y in zip(times[ks[0]], times[ks[1]])])
            line += "  %s/%s %.3f" % (ks[1], ks[0], ratio)
        print(line + "   load %.1f" % os.getloadavg()[0], flush=True)


if __name__ == "__main__":
    main()
