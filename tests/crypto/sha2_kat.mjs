// Known-answer driver for lib/crypto/sha256.clvr and sha512.clvr on wasm
// (tests/crypto/sha2_kat.py): the same checks as sha2_kat.c, with the buffers placed in
// the module's memory above `__heap_base`.
//
//   node sha2_kat.mjs MODULE.wasm sha256|sha512 VECTORS.txt
//
// Prints `ok <messages> <monte checkpoints>` or the first mismatch, exit 1.
import { readFileSync } from "node:fs";

const [wasmPath, alg, vecPath] = process.argv.slice(2);
const DLEN = alg === "sha256" ? 32 : 64;
const CTXLEN = alg === "sha256" ? 104 : 200;
const { instance } = await WebAssembly.instantiate(readFileSync(wasmPath), {});
const ex = instance.exports;
const base = ex.__heap_base.value;
const MAXMSG = 1 << 16;
const need = Math.ceil((base + MAXMSG + 4096) / 65536) - ex.memory.buffer.byteLength / 65536;
if (need > 0) ex.memory.grow(need);
const mem = () => new Uint8Array(ex.memory.buffer);
const OUT = base, SCRATCH = base + 64, CTX = base + 128, MSG = base + 512;

const unhex = (s) => (s === "-" ? new Uint8Array(0) : Uint8Array.from(Buffer.from(s, "hex")));
const same = (at, want) => want.every((b, i) => mem()[at + i] === b);
const fail = (what, len) => { console.log(`FAIL ${what}, message of ${len} bytes`); process.exit(1); };

function stream(len, want, how) {
  let x = 0x243f6a88 ^ len, off = 0, k = 0;
  mem().fill(0xa5, CTX, CTX + CTXLEN);
  ex[alg + "_init"](CTX);
  while (off < len) {
    x ^= x << 13; x ^= x >>> 17; x ^= x << 5; x >>>= 0;   // xorshift32
    let n;
    if (how === 0) n = 1;
    else if (how === 1) n = x % (3 * DLEN * 2);
    else if (how === 2) n = DLEN * 2;
    else if (how === 3) n = k === 0 ? 1 : DLEN * 2;
    else n = DLEN * 2 - 1;
    n = Math.min(n, len - off);
    ex[alg + "_update"](CTX, MSG + off, BigInt(n));
    off += n;
    if (k++ === 2) ex[alg + "_final"](CTX, SCRATCH);
  }
  ex[alg + "_final"](CTX, OUT);
  return same(OUT, want);
}

let nmsg = 0, nmonte = 0;
for (const line of readFileSync(vecPath, "utf8").split("\n")) {
  const f = line.split(" ");
  if (f[0] === "M") {
    const msg = unhex(f[1]), want = unhex(f[2]);
    mem().set(msg, MSG);
    mem().fill(0x5a, OUT, OUT + DLEN);
    ex[alg](OUT, MSG, BigInt(msg.length));
    if (!same(OUT, want)) fail("one-shot", msg.length);
    mem().fill(0x5a, OUT, OUT + DLEN);
    ex[alg + "_spec"](OUT, MSG, BigInt(msg.length));
    if (!same(OUT, want)) fail("specification-style", msg.length);
    mem().fill(0x5a, OUT, OUT + DLEN);
    ex[alg + "_portable"](OUT, MSG, BigInt(msg.length));
    if (!same(OUT, want)) fail("portable", msg.length);
    for (let how = 0; how < 5; how++) if (!stream(msg.length, want, how)) fail("streaming", msg.length);
    nmsg++;
  } else if (f[0] === "C") {
    // md[0], md[1], md[2] live at MSG, MSG + DLEN, MSG + 2 DLEN; the next digest goes to OUT
    const seed = unhex(f[1]);
    mem().set(seed, MSG + 2 * DLEN);
    for (let j = 0; j < 100; j++) {
      mem().copyWithin(MSG, MSG + 2 * DLEN, MSG + 3 * DLEN);
      mem().copyWithin(MSG + DLEN, MSG + 2 * DLEN, MSG + 3 * DLEN);
      for (let i = 3; i < 1003; i++) {
        ex[alg](OUT, MSG, BigInt(3 * DLEN));
        mem().copyWithin(MSG, MSG + DLEN, MSG + 3 * DLEN);
        mem().copyWithin(MSG + 2 * DLEN, OUT, OUT + DLEN);
      }
      if (!same(MSG + 2 * DLEN, unhex(f[2 + j]))) { console.log(`FAIL Monte Carlo checkpoint ${j}`); process.exit(1); }
      nmonte++;
    }
  }
}
console.log(`ok ${nmsg} ${nmonte}`);
