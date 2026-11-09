// Run calls against a wasm module emitted by `clever wasm` (Node 24).
//
//   node tools/wasm_run.mjs SPEC.json
//
// SPEC = { "wasm": "out/x.wasm",
//          "sigs": { "fn": { "params": ["U64", "Bool", ...], "ret": "U32" }, ... },
//          "calls": [["fn", ["1", "0xFF", "true"]], ...],
//          "bench": false }
//
// ABI (Flow calling convention after Legalize .wasm): U8/U16/U32/Bool are i32 (JS Number),
// U64 is i64 (JS BigInt), U128 is a (lo, hi) pair of i64 in parameters and a two-value
// (multi-value) result [lo, hi]; Unit results return nothing.
//
// Prints one line per call: `R <value>` (rendered like `clever run`), `TRAP` (a wasm trap,
// i.e. `unreachable`), or `ERROR <message>`. Each call gets a fresh instance, so a trap
// cannot leave stale state (e.g. the stack pointer global) behind.
//
// With "bench": true, the single call is timed instead: prints `R <value>` then
// `TIME <milliseconds>` (best of "reps" runs, default 5, after one warm-up run).
import { readFileSync } from "node:fs";

const spec = JSON.parse(readFileSync(process.argv[2], "utf8"));
const bytes = readFileSync(spec.wasm);

const M64 = (1n << 64n) - 1n;

function parseNat(s) {
  let t = s.replaceAll("_", "");
  for (const suf of ["u128", "u64", "u32", "u16", "u8"]) {
    if (t.endsWith(suf)) { t = t.slice(0, -suf.length); break; }
  }
  if (!/^(0[xX][0-9a-fA-F]+|0[bB][01]+|[0-9]+)$/.test(t)) throw new Error(`bad integer ${s}`);
  return BigInt(t.replace(/^0X/, "0x").replace(/^0B/, "0b"));
}

const BITS = { U8: 8, U16: 16, U32: 32, U64: 64, U128: 128 };

function toWasmArgs(ty, s) {
  if (ty === "Bool") {
    if (s === "true") return [1];
    if (s === "false") return [0];
    throw new Error(`bad Bool ${s}`);
  }
  const n = parseNat(s);
  const bits = BITS[ty];
  if (bits === undefined) throw new Error(`unsupported parameter type ${ty}`);
  if (n >> BigInt(bits) !== 0n) throw new Error(`${s} does not fit in ${ty}`);
  if (bits <= 32) return [Number(n)];
  if (bits === 64) return [n];
  return [n & M64, n >> 64n];
}

function render(ty, r) {
  switch (ty) {
    case "Unit":
      return r === undefined ? "()" : `badunit(${r})`;
    case "Bool":
      return r === 1 ? "true" : r === 0 ? "false" : `badbool(${r})`;
    case "U8": case "U16": case "U32":
      return String(r >>> 0);
    case "U64":
      return BigInt.asUintN(64, r).toString();
    case "U128": {
      if (!Array.isArray(r) || r.length !== 2) return `badu128(${r})`;
      return ((BigInt.asUintN(64, r[1]) << 64n) | BigInt.asUintN(64, r[0])).toString();
    }
    default:
      throw new Error(`unsupported result type ${ty}`);
  }
}

const module = new WebAssembly.Module(bytes);

function makeImports() {
  const imports = {};
  for (const imp of WebAssembly.Module.imports(module)) {
    imports[imp.module] ??= {};
    if (imp.kind === "function") {
      imports[imp.module][imp.name] = () => { throw new Error(`extern ${imp.name} called`); };
    } else if (imp.kind === "memory") {
      imports[imp.module][imp.name] = new WebAssembly.Memory({ initial: 16 });
    }
  }
  return imports;
}

function prepare(fn, args) {
  const sig = spec.sigs[fn];
  if (!sig) throw new Error(`no signature for ${fn}`);
  if (sig.params.length !== args.length) throw new Error(`${fn}: wrong argument count`);
  return [sig, sig.params.flatMap((ty, i) => toWasmArgs(ty, args[i]))];
}

function callOnce(fn, wargs) {
  const inst = new WebAssembly.Instance(module, makeImports());
  const f = inst.exports[fn];
  if (typeof f !== "function") throw new Error(`no export ${fn}`);
  return f(...wargs);
}

const out = [];
if (spec.bench) {
  const [fn, args] = spec.calls[0];
  const [sig, wargs] = prepare(fn, args);
  let r = callOnce(fn, wargs);
  let best = Infinity;
  for (let k = 0; k < (spec.reps ?? 5); k++) {
    const t0 = performance.now();
    r = callOnce(fn, wargs);
    best = Math.min(best, performance.now() - t0);
  }
  out.push(`R ${render(sig.ret, r)}`, `TIME ${best.toFixed(3)}`);
} else {
  for (const [fn, args] of spec.calls) {
    try {
      const [sig, wargs] = prepare(fn, args);
      out.push(`R ${render(sig.ret, callOnce(fn, wargs))}`);
    } catch (e) {
      if (e instanceof WebAssembly.RuntimeError) out.push("TRAP");
      else out.push(`ERROR ${String(e.message ?? e).replaceAll("\n", " ")}`);
    }
  }
}
process.stdout.write(out.join("\n") + "\n");
