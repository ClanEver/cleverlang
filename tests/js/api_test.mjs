// The typed API of `clever js` (SPEC-v3 §11.2) on tests/js/api.clvr:
//   node tests/js/api_test.mjs out/js/api.mjs
// Every expected value is computed here with BigInt arithmetic (never by Clever); the
// arguments are fixed edge cases plus 200 pseudo-random draws per export (xorshift, fixed
// seed). Prints `ok N checks` or the first mismatches, and exits nonzero on any.
import { pathToFileURL } from "node:url";

const mod = await import(pathToFileURL(process.argv[2]).href);
const { api } = mod.instantiate();

let seed = 0x9e3779b97f4a7c15n;
function rnd(bits) {
  let v = 0n;
  for (let k = 0; k < bits; k += 64) {
    seed ^= (seed << 13n) & 0xffffffffffffffffn;
    seed ^= seed >> 7n;
    seed ^= (seed << 17n) & 0xffffffffffffffffn;
    v = (v << 64n) | seed;
  }
  // sometimes small, sometimes all ones, to reach the limb boundaries
  const shape = Number(seed & 7n);
  if (shape === 0) return v & 0xffn;
  if (shape === 1) return BigInt.asUintN(bits, -1n - (v & 3n));
  if (shape === 2) return (1n << BigInt(Number(v % BigInt(bits)))) & ((1n << BigInt(bits)) - 1n);
  return BigInt.asUintN(bits, v);
}
const M = (bits) => (1n << BigInt(bits)) - 1n;
let checks = 0;
const bad = [];
function eq(what, got, want) {
  checks++;
  const same = got instanceof Uint8Array ? want instanceof Uint8Array && got.length === want.length && got.every((x, i) => x === want[i]) : got === want;
  if (!same) bad.push(`${what}: want ${want}, got ${got}`);
}
const edges = (bits) => [0n, 1n, 2n, M(bits), M(bits) - 1n, 1n << BigInt(bits - 1), M(32), 1n << 32n].map((x) => x & M(bits));

for (const a of [...edges(8), ...Array.from({ length: 200 }, () => rnd(8))])
  for (const b of [0n, 1n, 255n, rnd(8)]) eq(`add8 ${a} ${b}`, api.add8(Number(a), Number(b)), Number((a + b) & 255n));

for (let k = 0; k < 200; k++) {
  const a = Number(BigInt.asIntN(32, rnd(32)));
  eq(`neg32 ${a}`, api.neg32(a), Number(BigInt.asIntN(32, -BigInt(a))));
}
eq("neg32 MIN", api.neg32(-2147483648), -2147483648);

for (const a of [...edges(64), ...Array.from({ length: 200 }, () => rnd(64))]) {
  const b = rnd(64);
  eq(`mul64 ${a} ${b}`, api.mul64(a, b), (a * b) & M(64));
  const sa = BigInt.asIntN(64, a), sb = BigInt.asIntN(64, b);
  eq(`sub64 ${sa} ${sb}`, api.sub64(sa, sb), BigInt.asIntN(64, sa - sb));
  eq(`isOdd ${a}`, api.isOdd(a), (a & 1n) === 1n);
}

for (const a of [...edges(128), ...Array.from({ length: 200 }, () => rnd(128))]) {
  const b = rnd(128);
  eq(`mul128 ${a} ${b}`, api.mul128(a, b), (a * b) & M(128));
  if (b !== 0n) eq(`div128 ${a} ${b}`, api.div128(a, b), a / b);
  const n = Number(rnd(8) % 128n);
  eq(`shr128 ${a} ${n}`, api.shr128(a, n), a >> BigInt(n));
}

// 32-bit words: values of 2^31 and above, where the int32 representation differs
const trapOf = (f) => {
  try { return f(); } catch (e) { return e instanceof mod.CleverTrap ? `trap: ${e.reason}` : `error: ${e}`; }
};
const rotr = (a, n) => ((a >> BigInt(n % 32)) | (a << BigInt((32 - (n % 32)) % 32))) & M(32);
for (const a of [...edges(32), ...Array.from({ length: 200 }, () => rnd(32))]) {
  for (const b of [0n, 1n, 0x7fffffffn, 0x80000000n, M(32), rnd(32), rnd(32)]) {
    const na = Number(a), nb = Number(b);
    eq(`mulhi32 ${a} ${b}`, api.mulhi32(na, nb), Number((a * b) >> 32n));
    eq(`div32 ${a} ${b}`, trapOf(() => api.div32(na, nb)), b === 0n ? "trap: division by zero" : Number(a / b));
    eq(`rem32 ${a} ${b}`, trapOf(() => api.rem32(na, nb)), b === 0n ? "trap: division by zero" : Number(a % b));
    eq(`lt32 ${a} ${b}`, api.lt32(na, nb), a < b);
    eq(`ge32 ${a} ${b}`, api.ge32(na, nb), a >= b);
    const sa = BigInt.asIntN(32, a), sb = BigInt.asIntN(32, b);
    const q = sb === 0n ? "trap: division by zero"
      : sa === -(1n << 31n) && sb === -1n ? "trap: overflow" : Number(sa / sb);
    eq(`sdiv32 ${sa} ${sb}`, trapOf(() => api.sdiv32(Number(sa), Number(sb))), q);
    eq(`slt32 ${sa} ${sb}`, api.slt32(Number(sa), Number(sb)), sa < sb);
  }
  const b64 = rnd(64);
  const a64 = (a << 32n) | rnd(32);
  eq(`mulhi64 ${a64} ${b64}`, api.mulhi64(a64, b64), (a64 * b64) >> 64n);
  for (const n of [0, 1, 7, 31, 32, 33, 63]) eq(`rotr32 ${a} ${n}`, api.rotr32(Number(a), n), Number(rotr(a, n)));
  eq(`rotl7 ${a}`, api.rotl7(Number(a)), Number(rotr(a, 25)));
  const sa = BigInt.asIntN(32, a);
  for (const n of [0, 1, 16, 31, 32]) {
    eq(`shr32 ${a} ${n}`, trapOf(() => api.shr32(Number(a), n)), n >= 32 ? "trap: shift amount out of range" : Number(a >> BigInt(n)));
    eq(`sar32 ${sa} ${n}`, trapOf(() => api.sar32(Number(sa), n)), n >= 32 ? "trap: shift amount out of range" : Number(sa >> BigInt(n)));
  }
  eq(`bigConst ${a}`, api.bigConst(Number(a)), a > 0x90000000n);
  eq(`addK ${a}`, api.addK(Number(a)), Number((a + 0xdeadbeefn) & M(32)));
}

eq("not true", api.not(true), false);
eq("not false", api.not(false), true);

// a trap is a CleverTrap carrying the interpreter's reason
for (const [a, b] of [[0xffffffff, 1], [0x80000000, 0x80000000], [1, 2]]) {
  let got;
  try { got = api.addChecked(a, b); } catch (e) { got = e instanceof mod.CleverTrap ? `trap: ${e.reason}` : `error: ${e}`; }
  const s = BigInt(a) + BigInt(b);
  eq(`addChecked ${a} ${b}`, got, s > M(32) ? "trap: overflow" : Number(s));
}
// and a division by zero
{
  let got;
  try { got = api.div128(5n, 0n); } catch (e) { got = e instanceof mod.CleverTrap ? `trap: ${e.reason}` : `error: ${e}`; }
  eq("div128 5 0", got, "trap: division by zero");
}

for (const n of [0, 1, 7, 64, 1000]) {
  const bytes = Uint8Array.from({ length: n }, (_, i) => Number((BigInt(i) * 2654435761n) & 255n));
  eq(`sumBytes len ${n}`, api.sumBytes(bytes), bytes.reduce((s, x) => s + BigInt(x), 0n));
  const rev = bytes.slice();
  api.reverse(rev);
  eq(`reverse len ${n}`, rev, bytes.slice().reverse());
  for (const k of [0, 3, 300]) {
    const want = new Uint8Array(n + k);
    want.set(bytes);
    for (let i = 0; i < k; i++) want[n + i] = (i + 1) & 255;
    eq(`extend len ${n} by ${k}`, api.extend(bytes, k), want);
  }
}

// floats: F64 against JS arithmetic, F32 against Math.fround (fma: exact for these small
// integers), truncation traps outside I32
for (const [a, b] of [[3, 4], [0.1, 0.2], [1e200, 1e200], [-0, 0], [NaN, 1]]) {
  eq(`hyp64 ${a} ${b}`, Object.is(api.hyp64(a, b), Math.sqrt(a * a + b * b)) ||
    (Number.isNaN(api.hyp64(a, b)) && Number.isNaN(Math.sqrt(a * a + b * b))), true);
}
eq("mad32 1.5 2 0.1", api.mad32(1.5, 2, 0.1), Math.fround(3 + Math.fround(0.1)));
eq("mad32 rounds its inputs", api.mad32(0.1, 1, 0), Math.fround(0.1));
eq("floor32 -7.9", api.floor32(-7.9), -7);
{
  let got;
  try { got = api.floor32(3e9); } catch (e) { got = e instanceof mod.CleverTrap ? `trap: ${e.reason}` : `error: ${e}`; }
  eq("floor32 3e9", got, "trap: overflow");
}

if (bad.length) {
  for (const b of bad.slice(0, 20)) console.log("FAIL " + b);
  console.log(`${bad.length} of ${checks} checks failed`);
  process.exit(1);
}
console.log(`ok ${checks} checks`);
