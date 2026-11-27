// SPEC-v3 §4.6: the host storage of tests/caps/storage_host.c for a wasm `--caps=host` build
// of tests/cases/eff_storage.clvr: the imports `env.storage_get`, `env.storage_set` and
// `env.storage_remove` over a JavaScript Map holding at most 16 keys. Replays the operation
// sequences of tests/caps/driver.c (same generator) and prints the same transcript.
import { readFileSync } from "node:fs";

const M64 = (1n << 64n) - 1n;
const u64 = (x) => BigInt.asUintN(64, x);
let map = new Map();
const env = {
  storage_get: (k) => map.get(u64(k)) ?? 0n,
  storage_set: (k, v) => {
    k = u64(k);
    if (!map.has(k) && map.size >= 16) return 0;
    map.set(k, u64(v));
    return 1;
  },
  storage_remove: (k) => (map.delete(u64(k)) ? 1 : 0),
};
const { instance } = await WebAssembly.instantiate(readFileSync(process.argv[2]), { env });
const { apply, move } = instance.exports;

let rng = 0x2545F4914F6CDD1Dn;
function next() {
  rng ^= (rng << 13n) & M64;
  rng ^= rng >> 7n;
  rng ^= (rng << 17n) & M64;
  return rng;
}
function value() {
  const r = next();
  switch (Number(r % 4n)) {
    case 0: return r >> 56n;
    case 1: return M64 - (r >> 58n);
    default: return next();
  }
}
const pool = [];
for (let i = 0; i < 24; i++) pool.push(next());
const out = [];
for (let seq = 0; seq < 1000; seq++) {
  map = new Map();
  let line = `${seq}:`;
  for (let op = 0; op < 20; op++) {
    const r = next();
    const a = pool[Number(next() % 24n)], b = pool[Number(next() % 24n)];
    if (r % 5n === 4n) line += ` ${move(a, b, value()) ? 1 : 0}`;
    else line += ` ${u64(apply(r % 5n, a, value()))}`;
  }
  const es = [...map.entries()].sort((x, y) => (x[0] < y[0] ? -1 : x[0] > y[0] ? 1 : 0));
  line += " |" + es.map(([k, v]) => ` ${k.toString(16)}=${v.toString(16)}`).join("");
  out.push(line);
}
process.stdout.write(out.join("\n") + "\n");
