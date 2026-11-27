// tests/heap/poison/run.sh: the calls of peek.expect against a wasm build of peek.clvr
// (`node driver.mjs peek.wasm`), one line each.
import { readFileSync } from "node:fs";

const { instance } = await WebAssembly.instantiate(readFileSync(process.argv[2]), {});
const x = instance.exports;
for (const n of [4n, 100n, 20000n]) console.log(`fresh ${n}: ${BigInt.asUintN(64, x.fresh(n))}`);
for (const n of [8n, 13n]) console.log(`slack ${n}: ${x.slack(n) & 255}`);
console.log(`grown 100000 false: ${BigInt.asUintN(64, x.grown(100000n, 0))}`);
console.log(`grown 100000 true: ${BigInt.asUintN(64, x.grown(100000n, 1))}`);
