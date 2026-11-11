// The JS target against the LLVM wasm route and against @noble (SPEC-v3 §11.2: "its speed
// is measured against wasm-c and reported"). Run on the machine being measured:
//
//   tools/bench_js/run.sh OUT        (builds the modules into OUT, then runs this)
//   node tools/bench_js/bench.mjs OUT
//
// OUT holds NAME.wasm (`clever wasm`) and NAME.mjs (`clever js`) for every workload below;
// tools/bench_js/npm/node_modules holds @noble/hashes and @noble/curves (`npm ci` there).
// Each workload is one export called through its raw ABI (w32 for JS, wasm32 for wasm) on
// fixed inputs placed once in the instance's memory, and the @noble function on the same
// inputs as Uint8Arrays. All builds run in this one process, alternating, 7 rounds of about
// 200 ms each; the median time per call of each is printed. After every round each build
// makes one more call on freshly written inputs, and the outputs must agree (wasm against
// JS, and Clever's output bytes or result against @noble's), or the run aborts.
// Single-threaded. BENCH_JSON=FILE also writes the medians as JSON.
import { readFileSync, writeFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { createRequire } from "node:module";

const dir = process.argv[2];
const req = createRequire(new URL("./npm/package.json", import.meta.url));
const noble = async (p) => import(pathToFileURL(req.resolve(p)).href);
const { sha256 } = await noble("@noble/hashes/sha2.js");
const { blake2b } = await noble("@noble/hashes/blake2.js");
const { sha3_256, keccakP } = await noble("@noble/hashes/sha3.js");
const { x25519, ed25519 } = await noble("@noble/curves/ed25519.js");

const fill = (n, seed) => Uint8Array.from({ length: n }, (_, i) => (i * 131 + seed) & 255);
const MSG = fill(1024, 7);
const K = fill(32, 11);
const U = fill(32, 13);
const SK = fill(32, 17);
const PK = ed25519.getPublicKey(SK);
const SMSG = fill(64, 19);
const SIG = ed25519.sign(SMSG, SK);
const KECCAK_IN = fill(200, 23);

// args: ["out", n] an output buffer (pointer); ["in", bytes] an input array (pointer);
// ["inout", bytes] both; ["slice", bytes] an input slice (pointer, length); ["u32", v]
const W = [
  {
    name: "sha256 1 KiB", file: "sha256", fn: "sha256_portable",
    args: [["out", 32], ["slice", MSG]], noble: () => sha256(MSG),
  },
  {
    name: "blake2b-512 1 KiB", file: "blake2b", fn: "blake2b512",
    args: [["out", 64], ["slice", MSG]], noble: () => blake2b(MSG),
  },
  {
    name: "sha3-256 1 KiB", file: "keccak", fn: "sha3_256",
    args: [["out", 32], ["slice", MSG]], noble: () => sha3_256(MSG),
  },
  {
    name: "keccak-f[1600]", file: "keccak", fn: "keccakF1600",
    args: [["inout", KECCAK_IN]],
    noble: () => {
      const s = new Uint32Array(KECCAK_IN.slice().buffer);
      keccakP(s, 24);
      return new Uint8Array(s.buffer);
    },
  },
  {
    name: "x25519 scalar mult", file: "x25519", fn: "x25519",
    args: [["out", 32], ["in", K], ["in", U]], noble: () => x25519.scalarMult(K, U),
  },
  {
    name: "ed25519 verify (64 B msg)", file: "ed25519", fn: "ed25519_verify",
    args: [["in", PK], ["in", SIG], ["slice", SMSG]], ret: "bool",
    noble: () => ed25519.verify(SIG, SMSG, PK),
  },
  {
    name: "poseidon2 perm_chain_xor(100)", file: "poseidon2", fn: "perm_chain_xor",
    args: [["u32", 100]], ret: "u64",
  },
];

function setup(inst, js, w) {
  const ex = inst.exports;
  let top = Math.ceil(Number(ex.__heap_base.value) / 16) * 16;
  const args = [];
  const places = []; // [at, bytes], rewritten before each checked call
  let outAt = -1, outN = 0;
  for (const [k, v] of w.args) {
    if (k === "u32") { args.push(v); continue; }
    const n = typeof v === "number" ? v : v.length;
    const at = top;
    top = Math.ceil((at + n) / 16) * 16;
    const need = top - ex.memory.buffer.byteLength;
    if (need > 0) ex.memory.grow(Math.ceil(need / 65536));
    if (k === "out" || k === "inout") { outAt = at; outN = n; }
    if (k !== "out") places.push([at, v]);
    args.push(at);
    if (k === "slice") { if (js) args.push(n, 0); else args.push(BigInt(n)); }
  }
  const write = () => {
    for (const [at, v] of places) new Uint8Array(ex.memory.buffer, at, v.length).set(v);
  };
  write();
  const f = ex[w.fn];
  const out = () => {
    write();
    const r = f(...args);
    if (outAt >= 0) return Array.from(new Uint8Array(ex.memory.buffer, outAt, outN)).join(",");
    if (w.ret === "bool") return String(r !== 0);
    const vals = Array.isArray(r) ? r.map((x) => BigInt(x >>> 0)) : [BigInt(r)];
    return String(js ? vals[0] | (vals[1] << 32n) : vals[0]);
  };
  return { call: () => f(...args), out };
}

function time(run, budgetMs) {
  let n = 1;
  for (;;) {
    const t0 = performance.now();
    for (let i = 0; i < n; i++) run();
    const dt = performance.now() - t0;
    if (dt > budgetMs) return (dt / n) * 1e6; // ns per call
    n *= 2;
  }
}

const median = (xs) => [...xs].sort((a, b) => a - b)[Math.floor(xs.length / 2)];
const fmt = (ns) => (ns >= 1e6 ? `${(ns / 1e6).toFixed(2)} ms` : `${(ns / 1e3).toFixed(2)} us`);
const nobleOut = (r) => (typeof r === "boolean" ? String(r) : Array.from(r).join(","));
console.log(`node ${process.version}, 1 thread; median of 7 alternating rounds, time per call`);
console.log(`${"workload".padEnd(30)} ${"wasm-c".padStart(10)} ${"js".padStart(10)} ` +
  `${"noble".padStart(10)}  js/wasm js/noble`);
const rows = [];
for (const w of W) {
  const wasm = new WebAssembly.Instance(new WebAssembly.Module(readFileSync(`${dir}/${w.file}.wasm`)), {});
  const jsMod = await import(pathToFileURL(`${dir}/${w.file}.mjs`).href);
  const a = setup(wasm, false, w);
  const b = setup(jsMod.instantiate(), true, w);
  const ta = [], tb = [], tn = [];
  for (let r = 0; r < 7; r++) {
    ta.push(time(a.call, 200));
    tb.push(time(b.call, 200));
    if (w.noble) tn.push(time(w.noble, 200));
    const oa = a.out(), ob = b.out();
    if (oa !== ob) { console.log(`${w.name}: wasm and js outputs differ`); process.exit(1); }
    if (w.noble && nobleOut(w.noble()) !== oa) {
      console.log(`${w.name}: Clever and @noble outputs differ`); process.exit(1);
    }
  }
  const ma = median(ta), mb = median(tb), mn = w.noble ? median(tn) : NaN;
  rows.push({ name: w.name, wasm_ns: ma, js_ns: mb, noble_ns: w.noble ? mn : null });
  console.log(`${w.name.padEnd(30)} ${fmt(ma).padStart(10)} ${fmt(mb).padStart(10)} ` +
    `${(w.noble ? fmt(mn) : "-").padStart(10)}  ${(mb / ma).toFixed(2).padStart(6)}x ` +
    `${(w.noble ? (mb / mn).toFixed(2) + "x" : "-").padStart(8)}`);
}
if (process.env.BENCH_JSON) {
  writeFileSync(process.env.BENCH_JSON, JSON.stringify({ node: process.version, rows }, null, 2) + "\n");
}
