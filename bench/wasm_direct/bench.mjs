// `clever wasm --direct` (Clever's own Wasm 2.0 emitter) against `clever wasm` (the LLVM
// route) and, where a crate exists, Rust compiled to wasm32-unknown-unknown, in Node/V8. Run
// by bench/wasm_direct/run.sh, which builds OUT/NAME.direct.wasm and OUT/NAME.llvm.wasm for
// every Clever source below and OUT/RUST.rust.wasm, OUT/RUST.rust-simd.wasm (the same crate
// with `-C target-feature=+simd128`) for every Rust crate it can build:
//
//   node bench/wasm_direct/bench.mjs OUT [ROUNDS]
//
// Every workload calls one export through Clever's wasm ABI (an array is an i32 pointer into
// the exported memory above `__heap_base`, a `&Bytes` an (i32 pointer, i64 length) pair, a
// U64 an i64) on fixed inputs written once; the Rust exports have the same C signature. All
// builds of a workload run in this one process, alternating (the order reverses every other
// round), ROUNDS rounds (default 15) of about 150 ms each; a round's time is the mean time
// per call over its calls. After every round the builds' outputs on fresh inputs must be
// equal, or the run aborts; then the given inputs are put back for the next round. Prints, per workload, the median per-call time of each build, the
// median of the per-round ratios direct / llvm (and direct / the faster Rust build) with the
// number of rounds direct was faster, and the module sizes. BENCH_JSON=FILE also writes
// everything as JSON.
import { readFileSync, writeFileSync, statSync, existsSync } from "node:fs";

const dir = process.argv[2];
const ROUNDS = Number(process.argv[3] ?? 15);
const fill = (n, seed) => Uint8Array.from({ length: n }, (_, i) => (i * 131 + seed * 7 + (i >> 8)) & 255);
const hex = (s) => Uint8Array.from(s.match(/../g) ?? [], (b) => parseInt(b, 16));

// RFC 8032 §7.1 "SHA(abc)": a valid signature of a 64-byte message
const ed = JSON.parse(readFileSync(new URL("../../tests/vectors/crypto/rfc8032_ed25519.json", import.meta.url)));
const edv = (Array.isArray(ed) ? ed : Object.values(ed).find(Array.isArray)).find((v) => v.name === "SHA(abc)");

// args: ["out", n] output buffer; ["in", bytes] input array; ["inout", bytes] both; ["slice",
// bytes] a &Bytes; ["u32", v]; ["u64", v]. `rust`: [crate, export] of the Rust counterpart.
const MiB = 1 << 20;
const W = [
  { name: "poseidon2 perm (lazy)", file: "poseidon2_lazy", fn: "perm_chain_xor_fast",
    args: [["u32", 2000]], unit: "perm", perCall: 2000, rust: ["poseidon2", "perm_chain_xor_fast"] },
  { name: "sha256 1 MiB", file: "sha256", fn: "sha256", args: [["out", 32], ["slice", fill(MiB, 1)]], bytes: MiB,
    rust: ["sha2", "rust_sha256"] },
  { name: "sha256 1 KiB", file: "sha256", fn: "sha256", args: [["out", 32], ["slice", fill(1024, 2)]], bytes: 1024,
    rust: ["sha2", "rust_sha256"] },
  { name: "sha256 64 B", file: "sha256", fn: "sha256", args: [["out", 32], ["slice", fill(64, 3)]], bytes: 64,
    rust: ["sha2", "rust_sha256"] },
  { name: "sha256_portable 1 MiB", file: "sha256", fn: "sha256_portable", args: [["out", 32], ["slice", fill(MiB, 4)]], bytes: MiB },
  { name: "sha512 1 MiB", file: "sha512", fn: "sha512", args: [["out", 64], ["slice", fill(MiB, 5)]], bytes: MiB,
    rust: ["sha2", "rust_sha512"] },
  { name: "sha512 1 KiB", file: "sha512", fn: "sha512", args: [["out", 64], ["slice", fill(1024, 6)]], bytes: 1024,
    rust: ["sha2", "rust_sha512"] },
  { name: "sha512 64 B", file: "sha512", fn: "sha512", args: [["out", 64], ["slice", fill(64, 7)]], bytes: 64,
    rust: ["sha2", "rust_sha512"] },
  { name: "sha512_portable 1 MiB", file: "sha512", fn: "sha512_portable", args: [["out", 64], ["slice", fill(MiB, 8)]], bytes: MiB },
  { name: "blake2b-512 1 MiB", file: "blake2b", fn: "blake2b512", args: [["out", 64], ["slice", fill(MiB, 12)]], bytes: MiB,
    rust: ["hash", "rs_blake2b512"] },
  { name: "blake2b-512 1 KiB", file: "blake2b", fn: "blake2b512", args: [["out", 64], ["slice", fill(1024, 13)]], bytes: 1024,
    rust: ["hash", "rs_blake2b512"] },
  { name: "sha3-256 1 KiB", file: "keccak", fn: "sha3_256", args: [["out", 32], ["slice", fill(1024, 14)]], bytes: 1024,
    rust: ["hash", "rs_sha3_256"] },
  { name: "keccak-f[1600]", file: "keccak", fn: "keccakF1600", args: [["inout", fill(200, 15)]], unit: "perm", perCall: 1 },
  { name: "x25519 scalar mult", file: "x25519", fn: "x25519", args: [["out", 32], ["in", fill(32, 16)], ["in", fill(32, 17)]],
    unit: "op", perCall: 1, rust: ["dalek", "base_x25519"] },
  { name: "ed25519 verify (64 B)", file: "ed25519", fn: "ed25519_verify",
    args: [["in", hex(edv.public)], ["in", hex(edv.sig)], ["slice", hex(edv.msg)]], unit: "op", perCall: 1,
    rust: ["dalek", "base_ed25519_verify"] },
  { name: "ml-kem-768 keygen", file: "mlkem768", fn: "mlkem768Keygen",
    args: [["out", 1184], ["out", 2400], ["in", fill(32, 9)], ["in", fill(32, 10)]], unit: "op", perCall: 1,
    rust: ["mlkem", "rs_mlkem768Keygen"] },
  { name: "ml-kem-768 encaps", file: "mlkem768", fn: "mlkem768Encaps",
    args: [["out", 1088], ["out", 32], ["ek"], ["in", fill(32, 11)]], unit: "op", perCall: 1,
    rust: ["mlkem", "rs_mlkem768Encaps"] },
  { name: "ml-kem-768 decaps", file: "mlkem768", fn: "mlkem768Decaps",
    args: [["out", 32], ["dk"], ["ct"]], unit: "op", perCall: 1, rust: ["mlkem", "rs_mlkem768Decaps"] },
  // lib/std containers (bench/hashmap, bench/vec): 10^5 elements, checksums compared
  { name: "HashMap insert 1e5", file: "hashmap", fn: "insert", args: [["u64", 100000n], ["u64", 0n]], unit: "op", perCall: 1 },
  { name: "HashMap lookup 1e5", file: "hashmap", fn: "lookup", args: [["u64", 100000n], ["u64", 0n]], unit: "op", perCall: 1 },
  { name: "Map (B+tree) insert 1e5", file: "hashmap", fn: "insert", args: [["u64", 100000n], ["u64", 2n]], unit: "op", perCall: 1 },
  { name: "Buf<Rec> sortBy 1e5", file: "vec", fn: "recSort", args: [["u64", 100000n]], unit: "op", perCall: 1 },
  { name: "Buf<String> sort 1e5", file: "vec", fn: "strSort", args: [["u64", 100000n]], unit: "op", perCall: 1 },
  { name: "Map<String,Buf> insert 1e5", file: "vec", fn: "mapInsert", args: [["u64", 100000n]], unit: "op", perCall: 1 },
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
// (every build is checked to agree on them).
const kem = {};

// Inputs go above `__heap_base` (Clever's ABI: the host area); a Rust module's allocator owns
// what is above its `__heap_base`, so there they go into pages grown for them.
function setup(ex, w, fn, rust) {
  const mem = ex.memory;
  let top = rust ? mem.buffer.byteLength : Math.ceil(Number(ex.__heap_base.value) / 16) * 16;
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
    if (kind === "u32" || kind === "u64") { args.push(a[1]); continue; }
    // each build its own copy: `perturb` changes it
    const bytes = kind === "out" ? new Uint8Array(a[1]) : (kind === "ek" ? kem.ek : kind === "dk" ? kem.dk
      : kind === "ct" ? kem.ct : a[1]).slice();
    const at = alloc(Math.max(1, bytes.length));
    new Uint8Array(mem.buffer, at, bytes.length).set(bytes);
    args.push(at);
    if (kind === "slice") args.push(BigInt(bytes.length));
    if (kind === "out" || kind === "inout") outs.push([at, bytes.length]);
    if (kind !== "out") ins.push([at, bytes.length, bytes]);
  }
  const f = ex[fn];
  if (typeof f !== "function") throw new Error(`no export ${fn}`);
  const run = () => f(...args);
  const read = () => {
    // an in-out argument is reset first, so every build starts from the same state
    for (const [at, n, b] of ins) if (outs.some(([o]) => o === at)) new Uint8Array(mem.buffer, at, n).set(b);
    const r = run();
    const parts = [typeof r === "bigint" ? r.toString() : r === undefined ? "" : String(Number(r))];
    for (const [at, n] of outs) parts.push(Buffer.from(new Uint8Array(mem.buffer, at, n)).toString("hex"));
    return parts.join("|");
  };
  // fresh inputs for the agreement check: the first byte of every input changed by `k`;
  // `k = 0` puts the given inputs back, which every timed round runs on (a changed key or
  // signature would time a rejection instead)
  const orig = ins.map(([, , b]) => b.slice());
  const perturb = (k) => {
    ins.forEach(([at, n, b], i) => {
      b.set(orig[i]);
      if (n > 0) b[0] ^= k;
      new Uint8Array(mem.buffer, at, n).set(b);
    });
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
const RUSTS = ["rust", "rust-simd"];
const rustPath = (w, v) => w.rust && `${dir}/${w.rust[0]}.${v}.wasm`;

const results = [];
const files = [...new Set(W.map((w) => w.file))].filter((f) => existsSync(`${dir}/${f}.direct.wasm`));
const sizes = {};
for (const f of files) {
  sizes[f] = { direct: statSync(`${dir}/${f}.direct.wasm`).size, llvm: statSync(`${dir}/${f}.llvm.wasm`).size };
}
for (const c of [...new Set(W.filter((w) => w.rust).map((w) => w.rust[0]))]) {
  for (const v of RUSTS) if (existsSync(`${dir}/${c}.${v}.wasm`)) sizes[`${c}.${v}`] = statSync(`${dir}/${c}.${v}.wasm`).size;
}

// ML-KEM key pair and ciphertext
if (files.includes("mlkem768")) {
  const ex = instantiate(`${dir}/mlkem768.llvm.wasm`);
  const kg = setup(ex, W.find((w) => w.fn === "mlkem768Keygen"), "mlkem768Keygen");
  kg.run();
  const mem = new Uint8Array(ex.memory.buffer);
  const hb = Math.ceil(Number(ex.__heap_base.value) / 16) * 16;
  kem.ek = mem.slice(hb, hb + 1184);
  kem.dk = mem.slice(Math.ceil((hb + 1184) / 16) * 16, Math.ceil((hb + 1184) / 16) * 16 + 2400);
  const ex2 = instantiate(`${dir}/mlkem768.llvm.wasm`);
  const en = setup(ex2, W.find((w) => w.fn === "mlkem768Encaps"), "mlkem768Encaps");
  en.run();
  const m2 = new Uint8Array(ex2.memory.buffer);
  const hb2 = Math.ceil(Number(ex2.__heap_base.value) / 16) * 16;
  kem.ct = m2.slice(hb2, hb2 + 1088);
}

const fmt = (x) => x >= 100 ? x.toFixed(0) : x >= 10 ? x.toFixed(1) : x.toFixed(2);
for (const w of W) {
  if (!files.includes(w.file)) continue;
  const impls = {
    direct: setup(instantiate(`${dir}/${w.file}.direct.wasm`), w, w.fn),
    llvm: setup(instantiate(`${dir}/${w.file}.llvm.wasm`), w, w.fn),
  };
  for (const v of RUSTS) if (w.rust && existsSync(rustPath(w, v))) impls[v] = setup(instantiate(rustPath(w, v)), w, w.rust[1], true);
  const names = Object.keys(impls);
  // warm-up and agreement on the given inputs
  for (const k of names) for (let i = 0; i < 3; i++) impls[k].run();
  const check = (when) => {
    const want = impls.llvm.read();
    for (const k of names) {
      const got = impls[k].read();
      if (got !== want) throw new Error(`${w.name}: ${k} disagrees with llvm ${when}: ${got.slice(0, 80)} vs ${want.slice(0, 80)}`);
    }
  };
  check("on the given inputs");
  const t = Object.fromEntries(names.map((k) => [k, []]));
  for (let r = 0; r < ROUNDS; r++) {
    const order = r % 2 ? [...names].reverse() : names;
    for (const k of order) t[k].push(timeRound(impls[k], 150));
    for (const k of names) impls[k].perturb((r % 255) + 1);
    check(`after round ${r}`);
    for (const k of names) impls[k].perturb(0);
  }
  const ratios = (k) => t.direct.map((d, i) => d / t[k][i]);
  const rusts = names.filter((k) => RUSTS.includes(k));
  const bestRust = rusts.sort((a, b) => median(t[a]) - median(t[b]))[0];
  const per = w.bytes ? w.bytes : w.perCall;
  const thr = (ms) => w.bytes ? (w.bytes / MiB) / (ms / 1e3) : per / (ms / 1e3);
  const row = {
    name: w.name, file: w.file, unit: w.bytes ? "MiB/s" : `${w.unit}/s`, rounds: ROUNDS,
    ms: Object.fromEntries(names.map((k) => [k, median(t[k])])),
    best_ms: Object.fromEntries(names.map((k) => [k, Math.min(...t[k])])),
    thr: Object.fromEntries(names.map((k) => [k, thr(median(t[k]))])),
    direct_llvm: median(ratios("llvm")), direct_faster_llvm: ratios("llvm").filter((x) => x < 1).length,
    best_rust: bestRust ?? null,
    direct_rust: bestRust ? median(ratios(bestRust)) : null,
    direct_faster_rust: bestRust ? ratios(bestRust).filter((x) => x < 1).length : null,
    samples: t,
  };
  results.push(row);
  const cell = (k) => w.bytes ? `${fmt(row.thr[k])} ${row.unit}` : `${fmt(row.ms[k] * 1e6 / w.perCall)} ns/${w.unit}`;
  console.log(`${w.name.padEnd(28)} ${names.map((k) => `${k} ${cell(k)}`).join(", ")}; ` +
    `direct/llvm ${row.direct_llvm.toFixed(3)} (${row.direct_faster_llvm}/${ROUNDS})` +
    (bestRust ? `, direct/${bestRust} ${row.direct_rust.toFixed(3)} (${row.direct_faster_rust}/${ROUNDS})` : ""));
}
for (const [f, s] of Object.entries(sizes)) {
  console.log(typeof s === "number" ? `size ${f}: ${s} B` : `size ${f}: direct ${s.direct} B, llvm ${s.llvm} B`);
}
if (process.env.BENCH_JSON) {
  writeFileSync(process.env.BENCH_JSON, JSON.stringify({ node: process.version, v8: process.versions.v8, rounds: ROUNDS, sizes, results }, null, 1));
}
