// All work stays inside each module; one JS call runs the entire permutation chain.
import fs from 'node:fs';
import {performance} from 'node:perf_hooks';
const [specFile] = process.argv.slice(2);
const spec = JSON.parse(fs.readFileSync(specFile, 'utf8'));
const cases = spec.cases.map(c => ({...c, ms: [], exports:
  new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(c.file)), {}).exports}));
for (const c of cases) {
  for (const n of [0, 1, 2, 3, 10, 100, 1000]) for (let i = 0; i < 12; i++) {
    if (c.exports.perm_chain_out_fast(n, i) !== cases[0].exports.perm_chain_out_fast(n, i))
      throw Error(`${c.name}: lane ${i} disagrees at chain length ${n}`);
  }
  c.exports.perm_chain_xor_fast(spec.n);
}
const want = cases[0].exports.perm_chain_xor_fast(spec.n);
for (let k = 0; k < spec.samples; k++) {
  for (const c of (k % 2 ? [...cases].reverse() : cases)) {
    const t = performance.now();
    const result = c.exports.perm_chain_xor_fast(spec.n);
    c.ms.push(performance.now() - t);
    if (result !== want) throw Error(`${c.name}: timed output disagrees`);
  }
  console.error(`Wasm sample ${k + 1}/${spec.samples}: outputs agree`);
}
console.log(JSON.stringify(cases.map(({name, ms}) => ({name, ms,
  median_ns: [...ms].sort((a,b) => a-b)[Math.floor(ms.length / 2)] * 1e6 / spec.n})), null, 2));
