#!/usr/bin/env node
// tests/wasm/run.mjs — load a Clever-emitted .wasm, call exports, print the results.
//
// usage:
//   node tests/wasm/run.mjs FILE.wasm FN [ARG...] [--write A:T:V,..]* [--read A:T:N]* [options]
//   node tests/wasm/run.mjs FILE.wasm --batch CALLS.txt [options]
//   node tests/wasm/run.mjs FILE.wasm --info
//
// ARG: an integer (decimal, 0x hex, `_` separators allowed). The parameter type (i32/i64) is
//      read from the module's type section, so U64 arguments may exceed 2^53 and 2^63
//      (i64 arguments are passed as BigInt with the bit pattern of the unsigned value).
//      `heap` / `heap+N` stand for the module's __heap_base export (+N).
// per call:
//   --write ADDR:TY:V1,V2,...   before the call, store values at ADDR (TY = u8|u16|u32|u64,
//                               little-endian, consecutive). Repeatable.
//   --read ADDR:TY:N            after the call, print N values of type TY from ADDR as one
//                               line `[v1, v2, ...]`. Repeatable, printed in order.
// options:
//   --batch FILE                one call per non-empty, non-# line (same syntax as the command
//                               line: FN ARG... --write ... --read ...), all on ONE instance, in
//                               order. Each call prints `>>> line` and then its output.
//   --imports FILE.mjs          module whose default export maps import names to functions
//                               (otherwise every import is a stub that returns zeros and
//                               logs its call on stderr).
//   --times N                   call the export N times (prints the results of the last call
//                               and the mean time per call on stderr).
//   --info                      print the exports (with signatures) and imports.
//
// Output (stdout): one line per result value, unsigned decimal (i64 via BigInt), then one line
// per --read. On a wasm trap: the single line `trap: <message>` (exit code 3 for a single call;
// batch mode continues with the next call on the same instance).
// Exit codes: 0 ok, 2 usage / load error, 3 trap (single call).

import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { resolve } from "node:path";

function die(msg) {
  console.error(`run.mjs: ${msg}`);
  process.exit(2);
}

// ---- minimal wasm binary reader: types, imports, functions, exports --------------------
function readModuleInfo(bytes) {
  let p = 0;
  const u8 = () => bytes[p++];
  const uleb = () => {
    let result = 0, shift = 0, b;
    do { b = u8(); result += (b & 0x7f) * 2 ** shift; shift += 7; } while (b & 0x80);
    return result;
  };
  const name = () => { const n = uleb(); const s = Buffer.from(bytes.subarray(p, p + n)).toString("utf8"); p += n; return s; };
  const valtype = (b) => ({ 0x7f: "i32", 0x7e: "i64", 0x7d: "f32", 0x7c: "f64" })[b] ?? `0x${b.toString(16)}`;
  if (bytes[0] !== 0 || bytes[1] !== 0x61 || bytes[2] !== 0x73 || bytes[3] !== 0x6d) die("not a wasm binary");
  p = 8;
  const types = [], funcTypes = [], exports = new Map(), imports = [];
  while (p < bytes.length) {
    const id = u8(), size = uleb(), end = p + size;
    if (id === 1) {
      const n = uleb();
      for (let i = 0; i < n; i++) {
        if (u8() !== 0x60) die("bad functype");
        const np = uleb(); const params = []; for (let j = 0; j < np; j++) params.push(valtype(u8()));
        const nr = uleb(); const results = []; for (let j = 0; j < nr; j++) results.push(valtype(u8()));
        types.push({ params, results });
      }
    } else if (id === 2) {
      const n = uleb();
      for (let i = 0; i < n; i++) {
        const mod = name(), field = name(), kind = u8();
        if (kind === 0) { const t = uleb(); funcTypes.push(t); imports.push({ mod, field, type: t }); }
        else die(`unsupported import kind ${kind}`);
      }
    } else if (id === 3) {
      const n = uleb();
      for (let i = 0; i < n; i++) funcTypes.push(uleb());
    } else if (id === 7) {
      const n = uleb();
      for (let i = 0; i < n; i++) { const nm = name(), kind = u8(), idx = uleb(); exports.set(nm, { kind, idx }); }
    }
    p = end;
  }
  return { types, funcTypes, exports, imports };
}

// ---- command line -------------------------------------------------------------------------
const argv = process.argv.slice(2);
if (argv.length < 2) die("usage: run.mjs FILE.wasm (FN [ARG...] [--write A:T:V,..] [--read A:T:N] | --batch F | --info) [--imports F.mjs] [--times N]");
const file = argv[0];
let importsFile = null, times = 1, info = false, batch = null;
const callTokens = [];
for (let i = 1; i < argv.length; i++) {
  const a = argv[i];
  if (a === "--imports") importsFile = argv[++i];
  else if (a === "--times") times = Number(argv[++i]);
  else if (a === "--info") info = true;
  else if (a === "--batch") batch = argv[++i];
  else callTokens.push(a);
}

let bytes;
try { bytes = new Uint8Array(readFileSync(file)); } catch (e) { die(`cannot read ${file}: ${e.message}`); }
try { new WebAssembly.Module(bytes); } catch (e) { die(`invalid module: ${e.message}`); }
const minfo = readModuleInfo(bytes);
const sigOf = (fidx) => minfo.types[minfo.funcTypes[fidx]];

if (info) {
  for (const [nm, { kind, idx }] of minfo.exports) {
    if (kind === 0) { const s = sigOf(idx); console.log(`func ${nm}(${s.params.join(", ")}) -> (${s.results.join(", ")})`); }
    else console.log(`${["func", "table", "memory", "global"][kind]} ${nm}`);
  }
  for (const im of minfo.imports) { const s = minfo.types[im.type]; console.log(`import ${im.mod}.${im.field}(${s.params.join(", ")}) -> (${s.results.join(", ")})`); }
  process.exit(0);
}

// ---- instantiate --------------------------------------------------------------------------
let userImports = {};
if (importsFile) userImports = (await import(pathToFileURL(resolve(importsFile)).href)).default ?? {};
const env = {};
for (const im of minfo.imports) {
  const s = minfo.types[im.type];
  const f = userImports[im.field] ?? ((...xs) => {
    console.error(`import ${im.mod}.${im.field}(${xs.join(", ")})`);
    const zs = s.results.map((t) => (t === "i64" ? 0n : 0));
    return zs.length === 1 ? zs[0] : zs.length === 0 ? undefined : zs;
  });
  (env[im.mod] ??= {})[im.field] = f;
}
let instance;
try { instance = (await WebAssembly.instantiate(bytes, env)).instance; }
catch (e) { die(`instantiate failed: ${e.message}`); }
const ex = instance.exports;
const heapBase = ex.__heap_base ? Number(ex.__heap_base.value) : 0;

class UsageError extends Error {}
const parseBig = (s) => {
  const t = s.replace(/_/g, "");
  const m = /^heap(?:\+(.+))?$/.exec(t);
  if (m) return BigInt(heapBase) + (m[1] ? BigInt(m[1]) : 0n);
  try { return BigInt(t); } catch { throw new UsageError(`bad integer \`${s}\``); }
};
const toArg = (s, ty) => (ty === "i64" ? BigInt.asIntN(64, parseBig(s)) : Number(BigInt.asIntN(32, parseBig(s))));
const fromResult = (v, ty) => (ty === "i64" ? BigInt.asUintN(64, BigInt(v)) : BigInt.asUintN(32, BigInt(v))).toString();

// ---- memory access ------------------------------------------------------------------------
const widths = { u8: 1, u16: 2, u32: 4, u64: 8 };
const mem = () => new DataView(ex.memory.buffer);
function parseMemSpec(spec) {
  const [a, ty, v] = (spec ?? "").split(":");
  if (!(ty in widths) || v === undefined) throw new UsageError(`bad memory spec \`${spec}\` (want ADDR:u8|u16|u32|u64:...)`);
  return { addr: Number(parseBig(a)), ty, v };
}
function store(addr, ty, x) {
  const d = mem();
  if (ty === "u8") d.setUint8(addr, Number(BigInt.asUintN(8, x)));
  else if (ty === "u16") d.setUint16(addr, Number(BigInt.asUintN(16, x)), true);
  else if (ty === "u32") d.setUint32(addr, Number(BigInt.asUintN(32, x)), true);
  else d.setBigUint64(addr, BigInt.asUintN(64, x), true);
}
function load(addr, ty) {
  const d = mem();
  if (ty === "u8") return BigInt(d.getUint8(addr));
  if (ty === "u16") return BigInt(d.getUint16(addr, true));
  if (ty === "u32") return BigInt(d.getUint32(addr, true));
  return d.getBigUint64(addr, true);
}

// ---- one call: tokens = FN ARG... [--write A:T:V,..]* [--read A:T:N]* ---------------------
// Returns the output lines; a trap yields ["trap: msg"] and sets `trapped`.
let trapped = false;
function runCall(tokens) {
  const writes = [], reads = [], pos = [];
  for (let i = 0; i < tokens.length; i++) {
    if (tokens[i] === "--write") writes.push(tokens[++i]);
    else if (tokens[i] === "--read") reads.push(tokens[++i]);
    else pos.push(tokens[i]);
  }
  const [fnName, ...argStrs] = pos;
  const exp = minfo.exports.get(fnName);
  if (!exp || exp.kind !== 0) throw new UsageError(`no exported function \`${fnName}\``);
  const sig = sigOf(exp.idx);
  if (argStrs.length !== sig.params.length)
    throw new UsageError(`\`${fnName}\` takes ${sig.params.length} arguments (${sig.params.join(", ")}), got ${argStrs.length}`);
  for (const w of writes) {
    const { addr, ty, v } = parseMemSpec(w);
    v.split(",").filter((s) => s.length).forEach((s, i) => store(addr + i * widths[ty], ty, parseBig(s)));
  }
  const args = argStrs.map((s, i) => toArg(s, sig.params[i]));
  let res;
  try {
    const t0 = process.hrtime.bigint();
    for (let k = 0; k < times; k++) res = ex[fnName](...args);
    const t1 = process.hrtime.bigint();
    if (times > 1) console.error(`${fnName}: ${(Number(t1 - t0) / times / 1000).toFixed(3)} us/call over ${times} calls`);
  } catch (e) {
    if (e instanceof WebAssembly.RuntimeError) { trapped = true; return [`trap: ${e.message}`]; }
    throw e;
  }
  const out = [];
  const vals = sig.results.length === 0 ? [] : sig.results.length === 1 ? [res] : Array.from(res);
  vals.forEach((v, i) => out.push(fromResult(v, sig.results[i])));
  for (const r of reads) {
    const { addr, ty, v } = parseMemSpec(r);
    const xs = [];
    for (let i = 0; i < Number(v); i++) xs.push(load(addr + i * widths[ty], ty).toString());
    out.push(`[${xs.join(", ")}]`);
  }
  return out;
}

try {
  if (batch !== null) {
    const lines = readFileSync(batch, "utf8").split("\n").map((l) => l.trim())
      .filter((l) => l.length && !l.startsWith("#"));
    for (const line of lines) {
      console.log(`>>> ${line}`);
      for (const o of runCall(line.split(/\s+/))) console.log(o);
    }
  } else {
    for (const o of runCall(callTokens)) console.log(o);
    if (trapped) process.exit(3);
  }
} catch (e) {
  if (e instanceof UsageError) die(e.message);
  throw e;
}
