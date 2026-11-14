// Wasm timing driver for bench/poseidon2/rust-baseline/bench.sh (Node 24).
//
//   node bench.mjs N REPS FILE.wasm EXPORT
//
// Instantiates FILE.wasm (no imports), calls EXPORT(N) (a `(i32) -> i64`
// function: U32 -> U64) once untimed as a warm-up so V8 has tiered up, then
// REPS timed times, printing one line per timed call:
//
//   RUN <xor> <elapsed ns>
import { readFileSync } from "node:fs";

const [n, reps, file, name] = process.argv.slice(2);
if (!name) {
  console.error("usage: node bench.mjs N REPS FILE.wasm EXPORT");
  process.exit(2);
}
const { instance } = await WebAssembly.instantiate(readFileSync(file), {});
const fn = instance.exports[name];
if (typeof fn !== "function") {
  console.error(`${file}: no exported function ${name}`);
  process.exit(2);
}
const N = Number(n) >>> 0;
fn(N);
for (let i = 0; i < Number(reps); i++) {
  const t0 = process.hrtime.bigint();
  const r = fn(N);
  const t1 = process.hrtime.bigint();
  console.log(`RUN ${BigInt.asUintN(64, r)} ${t1 - t0}`);
}
