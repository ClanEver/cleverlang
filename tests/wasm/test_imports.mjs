// Host functions for the wasm backend tests (Clever/Tests/Wasm.lean): `--imports` of run.mjs.
export default {
  // (i64) -> i64: BigInt in, BigInt out (wrapped to 64 bits by the JS-API).
  hostDouble: (x) => x * 2n,
  // (i32) -> (i32, i32): multi-value results are returned as an iterable.
  hostPair: (a) => [a, (a * 3) | 0],
};
