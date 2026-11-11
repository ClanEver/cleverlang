// SPEC-v3 §4.4, §4.9: a wasm host for programs with `main(io: Io)`: the members of the
// standard capabilities as imports of module `env`, as runtime/clever_io.c implements them
// (CLEVER_CLOCK / CLEVER_SEED fix the oracles), standard input from this process.
// `node main.mjs prog.wasm` builds the run's `Io` above `__heap_base` (standard output 1,
// standard error 2, every counter 0), gives every other parameter of `clever_main` a zeroed
// 4 KiB block (the zero model value of a capability), and calls it.
import { readFileSync, writeSync } from "node:fs";

const M64 = (1n << 64n) - 1n;
let memory;
const dv = () => new DataView(memory.buffer);
const ld = (p) => dv().getBigUint64(p, true);
const st = (p, v) => dv().setBigUint64(p, BigInt.asUintN(64, v), true);
const input = (() => { try { return readFileSync(0); } catch { return Buffer.alloc(0); } })();
const env = (n) => (process.env[n] ? BigInt(process.env[n]) : null);
const out = (log, bytes, nl) => {
  const fd = ld(log) === 2n ? 2 : 1;
  const b = nl ? Buffer.concat([Buffer.from(bytes), Buffer.from("\n")]) : Buffer.from(bytes);
  if (b.length) writeSync(fd, b);
  st(log + 8, ld(log + 8) + BigInt(b.length));
  st(log + 16, ld(log + 16) + (nl ? 1n : 0n));
};
const bytes = (p, n) => new Uint8Array(memory.buffer, p, Number(n));
function splitmix(seed, n) {
  let z = BigInt.asUintN(64, seed + (n + 1n) * 0x9E3779B97F4A7C15n);
  z = BigInt.asUintN(64, (z ^ (z >> 30n)) * 0xBF58476D1CE4E5B9n);
  z = BigInt.asUintN(64, (z ^ (z >> 27n)) * 0x94D049BB133111EBn);
  return z ^ (z >> 31n);
}
const imports = { env: {
  clever_io_write: (o, d, n) => out(o, bytes(d, n), false),
  clever_io_println: (o, d, n) => out(o, bytes(d, n), true),
  clever_io_print_u64: (o, x) => out(o, Buffer.from(BigInt.asUintN(64, x).toString()), true),
  clever_io_read_byte: (o) => {
    const pos = ld(o + 8);
    if (ld(o) !== 0n || pos >= BigInt(input.length)) return 256n;
    st(o + 8, pos + 1n);
    return BigInt(input[Number(pos)]);
  },
  clever_io_clock_now: (o) => {
    const n = ld(o); st(o, n + 1n);
    const t0 = env("CLEVER_CLOCK");
    return t0 !== null ? BigInt.asUintN(64, t0 + n) : process.hrtime.bigint() & M64;
  },
  clever_io_random: (o) => {
    const n = ld(o); st(o, n + 1n);
    const seed = env("CLEVER_SEED");
    if (seed === null) throw new Error("set CLEVER_SEED");
    return splitmix(seed, n);
  },
} };
const { instance } = await WebAssembly.instantiate(readFileSync(process.argv[2]), imports);
const x = instance.exports;
memory = x.memory;
const base = x.__heap_base.value;
const io = base;
st(io, 1n); st(io + 24, 2n);   // OutLog streams of out and err
const args = [io];
for (let k = 1; k < x.clever_main.length; k++) args.push(base + 4096 * k);
x.clever_main(...args);
