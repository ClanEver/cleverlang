// Clever JS runtime (SPEC-v3 §11.2). `clever js` prints this file into every module it
// emits: the part before `BEGIN INSTANCE` at module level, the part between the two markers
// inside `instantiate`, where the generated functions see `u8`, `dv` and `SP` as closure
// variables. The file is also a valid ES module on its own (the instance part is wrapped in
// `clvInstanceTemplate`), so `node --check runtime/clever_rt.mjs` checks its syntax.
//
// Values. A Flow module legalized for `w32` has only `bv 32` values and 32-bit pointers;
// both are JS numbers kept in [0, 2^32) (every operation ends in `>>> 0`).
//
// Memory. One ArrayBuffer, little-endian, accessed through a DataView (out-of-range accesses
// throw RangeError, never a trap). Layout: [0, 16) unused; the data segments; the stack
// (`alloca`, `stackSize` bytes, freed on return); then `__heap_base`, above which a host
// places its buffers; the heap starts at the end of memory at the first `halloc`, as on
// wasm32 (runtime/clever_heap.h), so host buffers are never reused. Growing memory replaces
// the buffer, and `u8`/`dv` with it.
//
// Heap accounting (SPEC-v3 §2.4, §2.5): a block of `s` bytes costs `alignUp(s, 16) + 16`
// against the heap limit; an allocation above the limit is the trap `out of memory`.
// Size-class free lists (powers of two from 32 bytes, a 16-byte prefix holding the class and
// the size), zero-filled blocks, as on wasm32.

/** A Clever trap: `reason` is the interpreter's text (e.g. "overflow"). */
export class CleverTrap extends Error {
  constructor(reason) {
    super(`trap: ${reason}`);
    this.name = "CleverTrap";
    this.reason = reason;
  }
}

/** The bytes of a hex string. */
function clvHex(s) {
  const out = new Uint8Array(s.length >>> 1);
  for (let i = 0; i < out.length; i++) out[i] = parseInt(s.substr(2 * i, 2), 16);
  return out;
}

/** Rotate left / right by `k mod 32`. */
function clvRotl(x, k) {
  k &= 31;
  return ((x << k) | (x >>> ((32 - k) & 31))) >>> 0;
}
function clvRotr(x, k) {
  k &= 31;
  return ((x >>> k) | (x << ((32 - k) & 31))) >>> 0;
}

/** High 32 bits of the 64-bit product of two 32-bit values (`int32` or `uint32` bits),
 * as an `int32` (w32 legalization expands `mulhiU`; kept for modules that leave it). */
function clvMulhi(a, b) {
  a >>>= 0; b >>>= 0;
  const al = a & 0xffff, ah = a >>> 16, bl = b & 0xffff, bh = b >>> 16;
  const t = ah * bl + ((al * bl) >>> 16);
  const u = al * bh + (t & 0xffff);
  return (ah * bh + Math.floor(t / 65536) + Math.floor(u / 65536)) | 0;
}

// Conversions of the typed API (`instantiate(..).api`, SPEC-v3 §11.2): a JS value to the
// w32 ABI's limbs and back.

/** An integer argument of `bits` bits (a number, or a bigint for 64 and 128) as limbs. */
function clvArg(x, bits) {
  if (bits === 1) return [x ? 1 : 0];
  if (bits <= 32) {
    const v = typeof x === "bigint" ? Number(BigInt.asUintN(bits, x)) : x;
    return [bits === 32 ? v >>> 0 : (v & ((1 << bits) - 1)) >>> 0];
  }
  const v = BigInt.asUintN(bits, BigInt(x));
  const out = [];
  for (let k = 0; k < bits / 32; k++) out.push(Number((v >> BigInt(32 * k)) & 0xffffffffn));
  return out;
}

/** A result of `bits` bits from the limbs `r` (a number or an array): a number up to 32
 * bits, a bigint above; `signed` reads two's complement. */
function clvRes(r, bits, signed) {
  const v = Array.isArray(r) ? r : [r];
  if (bits === 1) return v[0] !== 0;
  if (bits <= 32) {
    const x = v[0] >>> 0;
    return signed ? (bits === 32 ? x | 0 : (x << (32 - bits)) >> (32 - bits)) : x;
  }
  let x = 0n;
  for (let k = 0; k < bits / 32; k++) x |= BigInt(v[k] >>> 0) << BigInt(32 * k);
  return signed ? BigInt.asIntN(bits, x) : x;
}

// Running a module as a script (`node f.mjs FN ARGS...`): the export FN of the typed API is
// called on ARGS written as for `clever run` (`42`, `0xff`, `-5`, `1_000`, `true`, `()`, and
// for bytes `[1, 2, 3]`), and the output is `clever run`'s: the result (`Value.render`:
// decimal, `true`, `()`, an owned `Bytes` as `x"0a0b"`), then `name = value` per `&mut`
// parameter (bytes as `[1, 2]`); a trap prints `trap: REASON` and exits with 3.

/** One argument of kind `k` ("bool", "uN", "iN", "bytes", "mbytes", "unit") from its text. */
function clvParseArg(k, s) {
  s = s.trim();
  if (k === "bool") {
    if (s === "true" || s === "false") return s === "true";
  } else if (/^[ui][0-9]+$/.test(k)) {
    // an integer of the type's range: `uN` in [0, 2^N), `iN` in [-2^(N-1), 2^(N-1))
    const t = s.replaceAll("_", "");
    const bits = BigInt(k.slice(1));
    if (/^-?(0x[0-9a-fA-F]+|[0-9]+)$/.test(t)) {
      const v = t.startsWith("-") ? -BigInt(t.slice(1)) : BigInt(t);
      const lo = k[0] === "u" ? 0n : -(1n << (bits - 1n));
      const hi = k[0] === "u" ? 1n << bits : 1n << (bits - 1n);
      if (v >= lo && v < hi) return v;
    }
  } else if (k === "bytes" || k === "mbytes") {
    if (s.startsWith("[") && s.endsWith("]")) {
      const xs = s.slice(1, -1).split(",").map((x) => x.trim()).filter((x) => x !== "");
      if (xs.every((x) => /^(0x[0-9a-fA-F]+|[0-9]+)$/.test(x.replaceAll("_", "")) &&
          Number(x.replaceAll("_", "")) < 256)) {
        return Uint8Array.from(xs.map((x) => Number(x.replaceAll("_", ""))));
      }
    }
  } else if (k === "unit") {
    if (s === "()") return undefined;
  }
  throw new Error(`clever: cannot read ${JSON.stringify(s)} as ${k}`);
}

/** `Value.render` of a typed-API value of kind `k`. */
function clvRender(k, v) {
  if (k === "unit") return "()";
  if (k === "bool") return v ? "true" : "false";
  if (k === "mbytes") return "[" + Array.from(v).join(", ") + "]"; // a slice
  if (k === "bytes") {
    return 'x"' + Array.from(v, (b) => b.toString(16).padStart(2, "0")).join("") + '"';
  }
  return String(v);
}

/** The script entry: `sigs[name] = [[[param, kind], ...], resultKind]`. */
function clvRunMain(instantiate, sigs, argv) {
  const [fn, ...args] = argv;
  const sig = fn === undefined ? undefined : sigs[fn];
  if (sig === undefined) {
    console.error(`usage: node MODULE.mjs FN ARGS...; FN one of: ${Object.keys(sigs).join(", ")}`);
    return 2;
  }
  const [ps, rk] = sig;
  if (args.length !== ps.length) {
    console.error(`clever: ${fn} takes ${ps.length} arguments, got ${args.length}`);
    return 2;
  }
  let vals;
  try {
    vals = ps.map(([, k], i) => clvParseArg(k, args[i]));
  } catch (e) {
    console.error(e.message);
    return 2;
  }
  const { api } = instantiate();
  let r;
  try {
    r = api[fn](...vals);
  } catch (e) {
    if (e instanceof CleverTrap) {
      console.log(`trap: ${e.reason}`);
      return 3;
    }
    throw e;
  }
  const lines = [clvRender(rk, r)];
  ps.forEach(([n, k], i) => { if (k === "mbytes") lines.push(`${n} = ${clvRender(k, vals[i])}`); });
  console.log(lines.join("\n"));
  return 0;
}

function clvInstanceTemplate(L) {
  // BEGIN INSTANCE
  let buf = new ArrayBuffer(L.initialBytes);
  let u8 = new Uint8Array(buf);
  let dv = new DataView(buf);
  for (const [at, hex] of L.datas) u8.set(clvHex(hex), at);
  const stackBase = L.stackBase;
  const stackEnd = L.stackBase + L.stackSize;
  let SP = stackBase;

  /** Grow memory to at least `bytes` bytes (whole 64 KiB pages). */
  function grow(bytes) {
    if (bytes <= buf.byteLength) return;
    const size = Math.ceil(bytes / 65536) * 65536;
    // 2 GiB: every address is a non-negative `int32` (the generated code's representation)
    if (size > 0x80000000) throw new Error("clever: memory exhausted (2 GiB)");
    const nb = new ArrayBuffer(size);
    new Uint8Array(nb).set(u8);
    buf = nb;
    u8 = new Uint8Array(buf);
    dv = new DataView(buf);
  }

  /** Fresh zero-filled stack memory, freed when the calling function returns. */
  function alloca(size, align) {
    const p = Math.ceil(SP / align) * align;
    if (p + size > stackEnd) throw new Error("clever: stack exhausted");
    SP = p + size;
    u8.fill(0, p, p + size);
    return p;
  }

  let heapUsed = 0, heapTop = 0, heapEnd = 0;
  const heapFree = new Array(33).fill(0);
  const heapCost = (s) => Math.ceil(s / 16) * 16 + 16;

  function halloc(size, align) {
    if (size > L.heapLimit || heapUsed + heapCost(size) > L.heapLimit) {
      throw new CleverTrap("out of memory");
    }
    heapUsed += heapCost(size);
    return blockAlloc(size);
  }

  function hfree(p) {
    heapUsed -= heapCost(dv.getFloat64(p - 8, true));
    blockFree(p);
  }

  /** A host buffer holding `bytes` (the typed API's `&Bytes`): a block of the same
   * allocator, not counted against the program's heap limit. */
  function hostBytes(bytes) {
    const p = blockAlloc(bytes.length);
    u8.set(bytes, p);
    return p;
  }

  /** A zero-filled block of `size` bytes: size-class free lists, as on wasm32. */
  function blockAlloc(size) {
    const total = size + 16;
    let k = 5;
    while (2 ** k < total) k++;
    if (k >= 32) throw new Error("clever: heap block too large");
    let blk = heapFree[k];
    if (blk !== 0) {
      heapFree[k] = dv.getUint32(blk + 16, true);
      u8.fill(0, blk, blk + 2 ** k);
    } else {
      if (heapTop === 0) heapTop = heapEnd = buf.byteLength;
      const need = 2 ** k;
      if (heapEnd - heapTop < need) {
        grow(heapTop + need);
        heapEnd = buf.byteLength;
      }
      blk = heapTop;
      heapTop += need;
    }
    dv.setUint32(blk, k, true);
    dv.setFloat64(blk + 8, size, true);
    return blk + 16;
  }

  function blockFree(p) {
    const blk = p - 16;
    const k = dv.getUint32(blk, true);
    dv.setUint32(blk + 16, heapFree[k], true);
    heapFree[k] = blk;
  }

  const memory = {
    get buffer() { return buf; },
    grow(pages) { const old = buf.byteLength / 65536; grow(buf.byteLength + pages * 65536); return old; },
  };
  // END INSTANCE
  return { memory, alloca, halloc, hfree, hostBytes, blockFree, SP };
}

export {
  clvInstanceTemplate as _clvInstanceTemplate, clvRotl as _clvRotl, clvRotr as _clvRotr,
  clvMulhi as _clvMulhi, clvArg as _clvArg, clvRes as _clvRes, clvRunMain as _clvRunMain,
};
