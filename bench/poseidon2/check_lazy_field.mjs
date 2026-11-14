// Exact integer oracle for the word-level implementation emitted by the Lean compiler.
import fs from 'node:fs';
const file = process.argv[2];
const fields = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(file)), {}).exports;
const p = 0xffffffff00000001n, mask = (1n << 64n) - 1n;
const edges = [0n, 1n, 2n, 0xfffffffen, 0xffffffffn, 0x100000000n, p-1n, p, p+1n, mask];
let checks = 0;
function check(actual, expected, operation) {
  if (BigInt.asUintN(64, actual) !== expected) throw Error(`${operation} disagrees`);
  checks++;
}
function pair(a,b) {
  check(fields.field_add(a,b), (a+b)%p, 'add');
  check(fields.field_round(a,b%p), (a+b%p)%p, 'round');
  check(fields.field_mul(a,b), (a*b)%p, 'mul');
  check(fields.field_reduce(a,b), (a+(b<<64n))%p, 'reduce');
}
for (const a of edges) for (const b of edges) pair(a,b);
let seed = 123456789n;
function next() {
  seed ^= seed << 13n; seed ^= seed >> 7n; seed ^= seed << 17n;
  return seed &= mask;
}
for (let i=0; i<20000; i++) pair(next(),next());
console.log(`${checks} word-arithmetic checks passed`);
