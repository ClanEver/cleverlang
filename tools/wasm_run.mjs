// Run calls against a wasm module emitted by `clever wasm` (Node 24).
//
//   node tools/wasm_run.mjs SPEC.json
//
// SPEC = { "wasm": "out/x.wasm",
//          "sigs": { "fn": { "params": [{ "mode": "", "ty": ["scalar", "U64"] }, ...],
//                            "names": ["x", ...], "ret": ["scalar", "U32"] }, ... },
//          "calls": [["fn", ["1", "0xFF", "true", "[1,2,3]"]], ...],
//          "bench": false }
// A type is ["scalar", name] | ["array", elem, n] | ["slice", elem] | ["rslice", R, size] |
// ["tuple", [..]] | ["bytes"] (an owned Bytes, SPEC-v3 §2.4: an i32 handle made with the
// export `clv_bytes_new`, read back with `clv_bytes_data` / `clv_bytes_len`, released with
// `clv_drop`) | ["unit"] (tools/clvsig.py).
//
// ABI (Flow calling convention after Legalize .wasm): U8/U16/U32/Bool are i32 (JS Number),
// U64 is i64 (JS BigInt), U128 is a (lo, hi) pair of i64 in parameters and a two-value
// (multi-value) result [lo, hi]; Unit results return nothing. An array is an i32 pointer to
// its elements, a slice (ptr: i32, len: i64), a tuple result one value per component (two
// for a U128), an array result a hidden first pointer parameter. Buffers are written into
// the exported memory above `__heap_base` (SPEC-v1 §3.5).
//
// Prints one line per call: `R <value>[ ; name = <value>]...` (the result rendered like
// `clever run`, then every `&mut` parameter), `TRAP` (only a wasm `unreachable`), or
// `ERROR <message>` (anything else, e.g. a memory fault: never counted as a trap, SPEC-v1
// §2 F6). Each call gets a fresh instance, so a trap cannot leave stale state behind.
//
// With "bench": true, the single call is timed instead: prints `R <value>` then
// `TIME <milliseconds>` (best of "reps" runs, default 5, after one warm-up run).
//
// SPEC = { "js": "out/x.mjs", ... } runs an ES module emitted by `clever js` (SPEC-v3
// §11.2) instead, through its `instantiate`, with the w32 ABI: every value is a JS number
// per 32-bit limb (a U64 is `lo, hi`, a U128 four limbs, lowest first; a slice length is a
// U64), several results an array. A `CleverTrap` prints `TRAP <reason>` (the interpreter's
// reason text, compared exactly); only a CleverTrap is a trap.
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

const spec = JSON.parse(readFileSync(process.argv[2], "utf8"));
const JS = spec.js !== undefined;
const jsModule = JS ? await import(pathToFileURL(spec.js).href) : null;
const bytes = JS ? null : readFileSync(spec.wasm);

const M64 = (1n << 64n) - 1n;

function parseNat(s) {
  let t = s.replaceAll("_", "");
  for (const suf of ["u128", "u64", "u32", "u16", "u8", "i128", "i64", "i32", "i16", "i8"]) {
    if (t.endsWith(suf)) { t = t.slice(0, -suf.length); break; }
  }
  if (!/^(0[xX][0-9a-fA-F]+|0[bB][01]+|[0-9]+)$/.test(t)) throw new Error(`bad integer ${s}`);
  return BigInt(t.replace(/^0X/, "0x").replace(/^0B/, "0b"));
}

const BITS = { Bool: 1, U8: 8, U16: 16, U32: 32, U64: 64, U128: 128,
               I8: 8, I16: 16, I32: 32, I64: 64, I128: 128 };
// Signed values (SPEC-v2 §2) travel as their two's-complement bits and print signed.
const isSigned = (name) => name.startsWith("I");
const bytesOf = (name) => (name === "Bool" ? 1 : BITS[name] / 8);

// The value of a scalar argument as a BigInt (a Bool as 0n / 1n).
function scalarValue(name, s) {
  if (name === "Bool") {
    if (s === "true") return 1n;
    if (s === "false") return 0n;
    throw new Error(`bad Bool ${s}`);
  }
  const bits = BITS[name];
  if (bits === undefined) throw new Error(`unsupported parameter type ${name}`);
  if (isSigned(name)) {
    const neg = s.startsWith("-");
    const n = neg ? -parseNat(s.slice(1)) : parseNat(s);
    if (BigInt.asIntN(bits, n) !== n) throw new Error(`${s} does not fit in ${name}`);
    return BigInt.asUintN(bits, n);
  }
  const n = parseNat(s);
  if (n >> BigInt(bits) !== 0n) throw new Error(`${s} does not fit in ${name}`);
  return n;
}

// A U64 or U128 as 32-bit limbs (the JS ABI), lowest first.
function limbs(v, n) {
  const out = [];
  for (let k = 0; k < n; k++) out.push(Number((v >> BigInt(32 * k)) & 0xffffffffn));
  return out;
}

function scalarArgs(name, v) {
  const bits = BITS[name];
  if (bits <= 32) return [Number(v)];
  if (JS) return limbs(v, bits / 32);
  if (bits === 64) return [v];
  return [v & M64, v >> 64n];
}

// Element type name and element count of an array / slice type.
function elemOf(ty) {
  let n = 1;
  while (ty[0] === "array") { n *= ty[2]; ty = ty[1]; }
  if (ty[0] === "slice") ty = ty[1];
  if (ty[0] === "rslice") return ["U8", n];  // the bytes of the records (clvsig.py)
  return [ty[1], n];
}

function dimsOf(ty) {
  const d = [];
  while (ty[0] === "array") { d.push(ty[2]); ty = ty[1]; }
  return d;
}

// Every scalar of `[a,b,[c,d]]`, in order.
function listValues(name, s) {
  if (!s.startsWith("[")) throw new Error(`bad list ${s}`);
  return s.split(/[\[\],]/).filter((t) => t !== "").map((t) => scalarValue(name, t));
}

function renderScalar(name, v) {
  if (name === "Bool") return v === 1n ? "true" : v === 0n ? "false" : `badbool(${v})`;
  if (isSigned(name)) return BigInt.asIntN(BITS[name], v).toString();
  return v.toString();
}

function readScalar(view, off, name) {
  let v = 0n;
  for (let j = bytesOf(name) - 1; j >= 0; j--) v = (v << 8n) | BigInt(view.getUint8(off + j));
  return v;
}

function renderArr(view, off, name, dims) {
  if (dims.length === 0) return renderScalar(name, readScalar(view, off, name));
  const stride = dims.slice(1).reduce((a, b) => a * b, bytesOf(name));
  const parts = [];
  for (let i = 0; i < dims[0]; i++) parts.push(renderArr(view, off + i * stride, name, dims.slice(1)));
  return `[${parts.join(", ")}]`;
}

// One component of a result from the flat list of wasm results.
function takeScalar(name, vals) {
  const bits = BITS[name];
  if (bits <= 32) return BigInt.asUintN(bits === 1 ? 32 : bits, BigInt(vals.shift() >>> 0));
  if (JS) {
    let v = 0n;
    for (let k = 0; k < bits / 32; k++) v |= BigInt(vals.shift() >>> 0) << BigInt(32 * k);
    return v;
  }
  if (bits === 64) return BigInt.asUintN(64, vals.shift());
  const lo = BigInt.asUintN(64, vals.shift());
  return (BigInt.asUintN(64, vals.shift()) << 64n) | lo;
}

const module = JS ? null : new WebAssembly.Module(bytes);

function makeImports() {
  const imports = {};
  if (JS) {
    const env = new Proxy({}, { get: (_, name) => () => { throw new Error(`extern ${String(name)} called`); } });
    return { env };
  }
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

// Instantiate, place the buffers, call, and render the result line.
function callOnce(fn, args) {
  const sig = spec.sigs[fn];
  if (!sig) throw new Error(`no signature for ${fn}`);
  if (sig.params.length !== args.length) throw new Error(`${fn}: wrong argument count`);
  const inst = JS ? jsModule.instantiate(makeImports()) : new WebAssembly.Instance(module, makeImports());
  const f = inst.exports[fn];
  if (typeof f !== "function") throw new Error(`no export ${fn}`);
  const memory = inst.exports.memory;
  let top = 0;
  const alloc = (size, align) => {
    if (top === 0) {
      const hb = inst.exports.__heap_base;
      if (hb === undefined) throw new Error("module does not export __heap_base");
      top = Number(hb.value);
    }
    top = Math.ceil(top / align) * align;
    const at = top;
    top += size;
    const need = Math.ceil(top / 65536) - memory.buffer.byteLength / 65536;
    if (need > 0) memory.grow(need);
    return at;
  };
  const wargs = [];
  const pending = []; // [position in wargs, byte values] of the owned Bytes arguments
  const outs = []; // [name, offset, elem, dims]
  let sret = null;
  if (sig.ret && sig.ret[0] === "array") {
    const [elem, n] = elemOf(sig.ret);
    sret = alloc(Math.max(1, n * bytesOf(elem)), 16);
    wargs.push(sret);
  }
  sig.params.forEach((p, i) => {
    const ty = p.ty;
    if (ty[0] === "scalar") { wargs.push(...scalarArgs(ty[1], scalarValue(ty[1], args[i]))); return; }
    if (ty[0] === "bytes") {
      // made after every other buffer: the module's heap starts at the end of memory
      pending.push([wargs.length, listValues("U8", args[i])]);
      wargs.push(0);
      return;
    }
    const [elem, total] = elemOf(ty);
    const vals = listValues(elem, args[i]);
    if (ty[0] === "array" && vals.length !== total) throw new Error(`bad argument ${args[i]}`);
    const eb = bytesOf(elem);
    const at = alloc(Math.max(1, vals.length * eb), Math.min(eb, 16));
    const view = new DataView(memory.buffer);
    vals.forEach((v, k) => {
      for (let j = 0; j < eb; j++) view.setUint8(at + k * eb + j, Number((v >> BigInt(8 * j)) & 0xffn));
    });
    wargs.push(at);
    const u64 = (n) => (JS ? [n, 0] : [BigInt(n)]);
    if (ty[0] === "slice") wargs.push(...u64(vals.length));
    // a record slice arrives as the bytes of its records; its length counts records
    if (ty[0] === "rslice") wargs.push(...u64(vals.length / ty[2]));
    const flat = ty[0] === "slice" || ty[0] === "rslice";
    if (p.mode === "&mut") outs.push([sig.names[i], at, elem, flat ? [vals.length] : dimsOf(ty)]);
  });
  for (const [at, vals] of pending) {
    const h = JS ? inst.exports.clv_bytes_new(vals.length, 0) : inst.exports.clv_bytes_new(BigInt(vals.length));
    const d = inst.exports.clv_bytes_data(h);
    const v = new Uint8Array(memory.buffer);
    vals.forEach((x, k) => { v[d + k] = Number(x); });
    wargs[at] = h;
  }
  const r = f(...wargs);
  const view = new DataView(memory.buffer);
  const flat = r === undefined ? [] : Array.isArray(r) ? [...r] : [r];
  let text;
  const ret = sig.ret;
  if (ret[0] === "unit") text = flat.length === 0 ? "()" : `badunit(${flat})`;
  else if (ret[0] === "scalar") text = renderScalar(ret[1], takeScalar(ret[1], flat));
  else if (ret[0] === "tuple") text = `(${ret[1].map((e) => renderScalar(e[1], takeScalar(e[1], flat))).join(", ")})`;
  else if (ret[0] === "bytes") {
    const h = flat[0];
    const len = inst.exports.clv_bytes_len(h);
    const n = JS ? len[0] + len[1] * 2 ** 32 : Number(len);
    const d = inst.exports.clv_bytes_data(h);
    const v = new Uint8Array(memory.buffer, d, n);
    text = `x"${Array.from(v, (b) => b.toString(16).padStart(2, "0")).join("")}"`;
    inst.exports.clv_drop(h);
  }
  else text = renderArr(view, sret, elemOf(ret)[0], dimsOf(ret));
  for (const [name, at, elem, dims] of outs) text += ` ; ${name} = ${renderArr(view, at, elem, dims)}`;
  return text;
}

const out = [];
if (spec.bench) {
  const [fn, args] = spec.calls[0];
  let r = callOnce(fn, args);
  let best = Infinity;
  for (let k = 0; k < (spec.reps ?? 5); k++) {
    const t0 = performance.now();
    r = callOnce(fn, args);
    best = Math.min(best, performance.now() - t0);
  }
  out.push(`R ${r}`, `TIME ${best.toFixed(3)}`);
} else {
  for (const [fn, args] of spec.calls) {
    try {
      out.push(`R ${callOnce(fn, args)}`);
    } catch (e) {
      // only `unreachable` is a trap; a memory fault or anything else is a compiler bug
      if (JS && e instanceof jsModule.CleverTrap) out.push(`TRAP ${e.reason}`);
      else if (!JS && e instanceof WebAssembly.RuntimeError && e.message === "unreachable") out.push("TRAP");
      else out.push(`ERROR ${String(e.message ?? e).replaceAll("\n", " ")}`);
    }
  }
}
process.stdout.write(out.join("\n") + "\n");
