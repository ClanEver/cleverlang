// `clever wasm --direct` (Clever's own Wasm 2.0 emitter) against `clever wasm` (the LLVM
// route) in Node/V8. Run by bench/wasm_direct/run.sh, which builds OUT/NAME.direct.wasm and
// OUT/NAME.llvm.wasm for every source below:
//
//   node bench/wasm_direct/bench.mjs OUT [ROUNDS]
//
// Every workload calls one export through Clever's wasm ABI (an array is an i32 pointer into
// the exported memory above `__heap_base`, a `&Bytes` an (i32 pointer, i64 length) pair) on
// fixed inputs written once. Both builds run in this one process, alternating (the order
// reverses every other round), ROUNDS rounds (default 15) of about 150 ms each; a round's
// time is the mean time per call over its calls. After every round the two builds' outputs
// on fresh inputs must be equal, or the run aborts. Prints, per workload, the median and
// best per-call time of each build, the median of the per-round ratios direct / llvm with
// the number of rounds direct was faster, and the module sizes. BENCH_JSON=FILE also writes
// everything as JSON.
import { readFileSync, writeFileSync, statSync } from "node:fs";

const dir = process.argv[2];
const ROUNDS = Number(process.argv[3] ?? 15);
const fill = (n, seed) => Uint8Array.from({ length: n }, (_, i) => (i * 131 + seed * 7 + (i >> 8)) & 255);

// args: ["out", n] output buffer; ["in", bytes] input array; ["slice", bytes] a &Bytes;
// ["u32", v]. `per` is the unit the throughput is reported in: bytes or calls.
const MiB = 1 << 20;
const W = [
  { name: "poseidon2 perm (lazy)", file: "poseidon2_lazy", fn: "perm_chain_xor_fast",
    args: [["u32", 2000]], ret: "u64", unit: "perm", perCall: 2000 },
  { name: "sha256 1 MiB", file: "sha256", fn: "sha256", args: [["out", 32], ["slice", fill(MiB, 1)]], bytes: MiB },
  { name: "sha256 1 KiB", file: "sha256", fn: "sha256", args: [["out", 32], ["slice", fill(1024, 2)]], bytes: 1024 },
  { name: "sha256 64 B", file: "sha256", fn: "sha256", args: [["out", 32], ["slice", fill(64, 3)]], bytes: 64 },
  { name: "sha256_portable 1 MiB", file: "sha256", fn: "sha256_portable", args: [["out", 32], ["slice", fill(MiB, 4)]], bytes: MiB },
  { name: "sha512 1 MiB", file: "sha512", fn: "sha512", args: [["out", 64], ["slice", fill(MiB, 5)]], bytes: MiB },
  { name: "sha512 1 KiB", file: "sha512", fn: "sha512", args: [["out", 64], ["slice", fill(1024, 6)]], bytes: 1024 },
  { name: "sha512 64 B", file: "sha512", fn: "sha512", args: [["out", 64], ["slice", fill(64, 7)]], bytes: 64 },
  { name: "sha512_portable 1 MiB", file: "sha512", fn: "sha512_portable", args: [["out", 64], ["slice", fill(MiB, 8)]], bytes: MiB },
  { name: "ml-kem-768 keygen", file: "mlkem768", fn: "mlkem768Keygen",
    args: [["out", 1184], ["out", 2400], ["in", fill(32, 9)], ["in", fill(32, 10)]], unit: "op", perCall: 1 },
  { name: "ml-kem-768 encaps", file: "mlkem768", fn: "mlkem768Encaps",
    args: [["out", 1088], ["out", 32], ["ek"], ["in", fill(32, 11)]], unit: "op", perCall: 1 },
  { name: "ml-kem-768 decaps", file: "mlkem768", fn: "mlkem768Decaps",
    args: [["out", 32], ["dk"], ["ct"]], unit: "op", perCall: 1 },
];

function instantiate(path) {
  const mod = new WebAssembly.Module(readFileSync(path));
  const imports = {};
  for (const imp of WebAssembly.Module.imports(mod)) {
    imports[imp.module] ??= {};
    imports[imp.module][imp.name] = () => { throw new Error(`import ${imp.name} called`); };
  }
  return new WebAssembly.Instance(mod, imports).exports;
}

// ML-KEM inputs that depend on keygen: one key pair and one ciphertext, from the LLVM build
// (both builds are checked to agree on them).
const kem = {};

function setup(ex, w) {
  const mem = ex.memory;
  let top = Math.ceil(Number(ex.__heap_base.value) / 16) * 16;
  const alloc = (n) => {
    const at = top;
    top = Math.ceil((top + n) / 16) * 16;
    const need = Math.ceil(top / 65536) - mem.buffer.byteLength / 65536;
    if (need > 0) mem.grow(need);
    return at;
  };
  const args = [];
  const outs = [];
  const ins = [];
  for (const a of w.args) {
    const kind = a[0];
    if (kind === "u32") { args.push(a[1]); continue; }
    const bytes = kind === "out" ? new Uint8Array(a[1]) : kind === "ek" ? kem.ek : kind === "dk" ? kem.dk
      : kind === "ct" ? kem.ct : a[1];
    const at = alloc(Math.max(1, bytes.length));
    new Uint8Array(mem.buffer, at, bytes.length).set(bytes);
    args.push(at);
    if (kind === "slice") args.push(BigInt(bytes.length));
    if (kind === "out") outs.push([at, bytes.length]);
    else ins.push([at, bytes.length]);
  }
  const f = ex[w.fn];
  if (typeof f !== "function") throw new Error(`no export ${w.fn}`);
  const run = () => f(...args);
  const read = () => {
    const r = run();
    const parts = [typeof r === "bigint" ? r.toString() : String(r)];
    for (const [at, n] of outs) parts.push(Buffer.from(new Uint8Array(mem.buffer, at, n)).toString("hex"));
    return parts.join("|");
  };
  // fresh inputs for the agreement check: perturb the first byte of every input
  const perturb = (k) => {
    for (const [at, n] of ins) { if (n > 0) new Uint8Array(mem.buffer, at, 1)[0] ^= k; }
  };
  return { run, read, perturb };
}

function timeRound(s, ms) {
  // calls per round: as many as fit in `ms`, at least 1
  let calls = 0;
  const t0 = performance.now();
  let t = t0;
  while (t - t0 < ms) { s.run(); calls++; t = performance.now(); }
  return (t - t0) / calls;
}

const median = (xs) => { const a = [...xs].sort((x, y) => x - y); const m = a.length >> 1; return a.length % 2 ? a[m] : (a[m - 1] + a[m]) / 2; };

const results = [];
const files = [...new Set(W.map((w) => w.file))];
const sizes = {};
for (const f of files) {
  sizes[f] = { direct: statSync(`${dir}/${f}.direct.wasm`).size, llvm: statSync(`${dir}/${f}.llvm.wasm`).size };
}

// ML-KEM key pair and ciphertext
{
  const ex = instantiate(`${dir}/mlkem768.llvm.wasm`);
  const kg = setup(ex, W.find((w) => w.fn === "mlkem768Keygen"));
  kg.run();
  const mem = new Uint8Array(ex.memory.buffer);
  const hb = Math.ceil(Number(ex.__heap_base.value) / 16) * 16;
  kem.ek = mem.slice(hb, hb + 1184);
  kem.dk = mem.slice(Math.ceil((hb + 1184) / 16) * 16, Math.ceil((hb + 1184) / 16) * 16 + 2400);
  const ex2 = instantiate(`${dir}/mlkem768.llvm.wasm`);
  const en = setup(ex2, W.find((w) => w.fn === "mlkem768Encaps"));
  en.run();
  const m2 = new Uint8Array(ex2.memory.buffer);
  const hb2 = Math.ceil(Number(ex2.__heap_base.value) / 16) * 16;
  kem.ct = m2.slice(hb2, hb2 + 1088);
}

for (const w of W) {
  const impls = {
    direct: setup(instantiate(`${dir}/${w.file}.direct.wasm`), w),
    llvm: setup(instantiate(`${dir}/${w.file}.llvm.wasm`), w),
  };
  // warm-up and agreement on the given inputs
  for (const k of ["direct", "llvm"]) for (let i = 0; i < 3; i++) impls[k].run();
  const a0 = impls.direct.read(), b0 = impls.llvm.read();
  if (a0 !== b0) throw new Error(`${w.name}: builds disagree: ${a0.slice(0, 80)} vs ${b0.slice(0, 80)}`);
  const t = { direct: [], llvm: [] };
  const ratios = [];
  for (let r = 0; r < ROUNDS; r++) {
    const order = r % 2 ? ["llvm", "direct"] : ["direct", "llvm"];
    const got = {};
    for (const k of order) got[k] = timeRound(impls[k], 150);
    t.direct.push(got.direct); t.llvm.push(got.llvm);
    ratios.push(got.direct / got.llvm);
    for (const k of ["direct", "llvm"]) impls[k].perturb(r + 1);
    const a = impls.direct.read(), b = impls.llvm.read();
    if (a !== b) throw new Error(`${w.name}: builds disagree after round ${r}`);
  }
  const per = w.bytes ? w.bytes : w.perCall;
  const thr = (ms) => w.bytes ? (w.bytes / MiB) / (ms / 1e3) : per / (ms / 1e3);
  const row = {
    name: w.name, file: w.file,
    direct_ms: median(t.direct), llvm_ms: median(t.llvm),
    direct_best_ms: Math.min(...t.direct), llvm_best_ms: Math.min(...t.llvm),
    ratio_median: median(ratios), direct_faster: ratios.filter((x) => x < 1).length, rounds: ROUNDS,
    unit: w.bytes ? "MiB/s" : `${w.unit}/s`,
    direct_thr: thr(median(t.direct)), llvm_thr: thr(median(t.llvm)),
    samples: t,
  };
  results.push(row);
  const fmt = (x) => x >= 100 ? x.toFixed(0) : x >= 10 ? x.toFixed(1) : x.toFixed(2);
  const per1 = w.bytes ? "" : ` (${fmt(median(t.direct) * 1e6 / w.perCall)} vs ${fmt(median(t.llvm) * 1e6 / w.perCall)} ns/${w.unit})`;
  console.log(`${w.name.padEnd(24)} direct ${fmt(row.direct_thr)} ${row.unit}, llvm ${fmt(row.llvm_thr)} ${row.unit}${per1}; ` +
    `direct/llvm ${row.ratio_median.toFixed(3)} (faster in ${row.direct_faster}/${ROUNDS})`);
}
for (const f of files) console.log(`size ${f}: direct ${sizes[f].direct} B, llvm ${sizes[f].llvm} B`);
if (process.env.BENCH_JSON) {
  writeFileSync(process.env.BENCH_JSON, JSON.stringify({ node: process.version, rounds: ROUNDS, sizes, results }, null, 1));
}
