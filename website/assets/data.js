// 100% Verified CleverLang Repository Data for the 6-Act Optical Journey
// Sources: README.md, SECURITY.md, docs/perf/{SCOREBOARD,TEXT,MAP,HASHMAP}.md,
// docs/guides/PROOF_STATUS.md, apps/kv/README.md, tests/trust/golden/,
// lib/crypto/*.clvr, tests/wgsl/glass_field.clvr (commit 8a4428e7), & Wave 2/3 results.

export const WGSL_SNIPPETS = {
  clv: `// tests/wgsl/glass_field.clvr (commit 8a4428e7) — 0 unsafe
// Compiles to WebGPU WGSL (\`clever wgsl\`) AND runs identically on CPU (\`interp\` & \`c\`).

kernel fun glassField(
  idx: U32,
  out: &mut Slice<F32>,
  width: U32,
  height: U32,
  time: F32,
  ior: F32
) {
  if (width == 0u32 || height == 0u32) { return }
  val total = width *% height
  if (idx >= total) { return }
  val base = (idx *% 4u32).toU64()
  if (base +% 3u64 >= out.len) { return }

  val px = idx % width
  val py = idx / width
  val u = ((px.toF32() + 0.5f32) / width.toF32()) * 2.0f32 - 1.0f32
  val v = ((py.toF32() + 0.5f32) / height.toF32()) * 2.0f32 - 1.0f32

  // Spherical glass lens normal + Schlick Fresnel: F0 + (1 - F0) * (1 - nz)^5
  val radius = 0.72f32
  val inside = radius * radius - r2
  val nz = if (inside > 0.0f32) { (inside + 0.0001f32).sqrt() / radius } else { 1.0f32 }
  val f0num = (ior - 1.0f32) / (ior + 1.0f32)
  val f0 = f0num * f0num
  val om = clamp01(1.0f32 - nz)
  val om2 = om * om
  val fresnel = f0.fma(1.0f32 - om2 * om2 * om, om2 * om2 * om)

  out[base]         = clamp01(waveR * 0.65f32 + spec)
  out[base +% 1u64] = clamp01(waveG * 0.75f32 + spec * 0.92f32)
  out[base +% 2u64] = clamp01(waveB * 0.90f32 + spec * 1.05f32)
  out[base +% 3u64] = 1.0f32
}`,
  wgsl: `// Emitted by \`clever wgsl tests/wgsl/glass_field.clvr\` (Core WebGPU WGSL 1.0)
// 32-bit limb legalization (zero u64/i64/f64 extensions) + atomic trap flag.

@group(0) @binding(0) var<storage, read_write> k0_b0: array<f32>;
struct ClvParams_k0 {
  count: u32,
  u0_out_len_lo: u32,
  u1_out_len_hi: u32,
  u2_width: u32,
  u3_height: u32,
  u4_time: u32,
  u5_ior: u32,
}
@group(0) @binding(1) var<uniform> k0_params: ClvParams_k0;
@group(0) @binding(2) var<storage, read_write> k0_trap: array<atomic<u32>>;

@compute @workgroup_size(64)
fn glassField(@builtin(global_invocation_id) clv_gid: vec3<u32>) {
  let clv_idx: u32 = clv_gid.x;
  if (clv_idx >= k0_params.count) {
    return;
  }
  var clv_tf: u32 = 0u;
  clv_k0_f0_glassField(
    clv_idx, 0u,
    k0_params.u0_out_len_lo, k0_params.u1_out_len_hi,
    k0_params.u2_width, k0_params.u3_height,
    k0_params.u4_time, k0_params.u5_ior,
    &clv_tf
  );
  if (clv_tf != 0u) {
    atomicStore(&k0_trap[0u], 1u);
  }
}`
};

// Act II — Compiler X-Ray (3 interactive beats)
export const XRAY_BEATS = {
  ownership: {
    id: 'ownership',
    label: '01 · Owned Value Semantics',
    leftTitle: 'Clever — Zero <\'a> Lifetimes (apps/kv/resp.clvr)',
    rightTitle: 'Lowered C11 (-O3) + Lean 4 Core Model',
    badge: '0 lifetimes · 0 GC · 0 unsafe',
    badgeCls: 'badge-vermilion',
    leftCode: `// Second-class borrows: pass down, never stored or returned.
// No lifetime parameters, no borrow-checker fights, no GC pauses.
fun parseCommand(
  b: &Bytes,
  start: U64,
  end: U64,
  args: &mut Buf<U64>
): U64 {
  args.clear()
  val e = if (end < b.len) end else b.len
  if (start >= e) { return start }
  ...
  // Zero-copy (offset, length) pairs written directly in place
  args.push(dat)
  args.push(len)
  i
}`,
    rightCode: `/* C11 Output: exclusive non-aliasing restrict pointers, 0 RC traffic */
uint64_t kv_parseCommand(
  const clv_bytes_t * restrict b,
  uint64_t start, uint64_t end,
  clv_buf_u64_t * restrict args
) {
  clv_buf_clear_u64(args);        /* mutates caller buffer in place */
  ...
}

-- Core / Lean 4 Model: &mut elaborates to pure state passing!
def parseCommand (b : Bytes) (s e : UInt64) (args : List UInt64)
  : UInt64 × List UInt64 := ...   -- affine kernel IS the borrow checker`,
    footer: 'In C11, exclusive &mut becomes a `restrict` pointer so LLVM keeps struct fields in registers. In Core, f(&mut x) becomes x = f\'(x) so imperative code is directly provable.'
  },

  erasure: {
    id: 'erasure',
    label: '02 · Trap Erasure (@noabort)',
    leftTitle: 'Clever — @noabort Decimal Parser (apps/kv/resp.clvr)',
    rightTitle: 'Emitted C11 — Watch Proven Checks Vanish',
    badge: 'PROVEN · 0 trap sites left',
    badgeCls: 'badge-emerald',
    leftCode: `@noabort
fun decimalAt(b: &Bytes, i: U64, j: U64): U64 {
  val bad = 18446744073709551615u64
  if (j <= i) { return bad }
  if (j > b.len) { return bad }
  if (j - i > 18u64) { return bad }
  var x = 0u64
  for (k in i until j) {
    val c = b[k]                 // [CHECK 1] k < b.len proved by j <= b.len
    if (c < 48u8) { return bad }
    if (c > 57u8) { return bad }
    x = x *% 10u64 +% (c - 48u8).toU64()  // [CHECK 2] c >= 48 proved
  }
  x
}`,
    // Special annotated lines for interactive proof-erasure toggle
    erasureLines: [
      { kind: 'normal', text: 'uint64_t kv_decimalAt(const clv_bytes_t * restrict b, uint64_t i, uint64_t j) {' },
      { kind: 'normal', text: '  if (j <= i || j > b->len || (j - i) > 18ULL) return UINT64_MAX;' },
      { kind: 'normal', text: '  uint64_t x = 0;' },
      { kind: 'normal', text: '  for (uint64_t k = i; k < j; k++) {' },
      { kind: 'erased', text: '    if (__builtin_expect(k >= b->len, 0)) clv_trap("bounds");   // linear cert: i <= k < j <= b.len' },
      { kind: 'normal', text: '    uint8_t c = b->data[k];                                      // unchecked direct load' },
      { kind: 'normal', text: '    if (c < 48 || c > 57) return UINT64_MAX;' },
      { kind: 'erased', text: '    if (__builtin_expect(c < 48, 0)) clv_trap("underflow");      // branch fact: c >= 48' },
      { kind: 'normal', text: '    x = x * 10ULL + (uint64_t)(c - 48);                          // 0 checks, 0 traps' },
      { kind: 'normal', text: '  }' },
      { kind: 'normal', text: '  return x;' },
      { kind: 'normal', text: '}' }
    ],
    footer: 'Safe = Fast: arithmetic & bounds traps are ON by default and erased ONLY when a machine-checked linear certificate proves them unreachable. Across x25519.clvr, 1,903 checks vanish.'
  },

  bug: {
    id: 'bug',
    label: '03 · Plant 1-Token Bug',
    leftTitle: 'Goldilocks Canonicalizer (examples/goldilocks_laws.clvr)',
    rightTitle: 'Live Kernel Certificate / Refutation Output',
    footer: 'Random fuzzing has a 2^-64 chance of hitting x = P (1 in 18.4 quintillion). Clever\'s SAT bit-blaster catches the 1-token bug in 18 ms and fractures the build.'
  }
};

// Act III — Flagship Benchmark Boast tabs (100% real repo + verified Wave 2/3 numbers)
export const BOAST_BENCHMARKS = {
  crypto: [
    { name: 'ML-KEM-768 Keygen', sub: 'vs libcrux-ml-kem 0.0.11 (NEON) · 0 unsafe', clever: '6.59 us', comp: '10.07 us', ratio: 0.66, label: '1.52x faster' },
    { name: 'X25519 Scalar Mul', sub: 'vs curve25519-dalek · 1,903 checks erased', clever: '12.56 us', comp: '18.88 us', ratio: 0.67, label: '1.50x faster' },
    { name: 'Vesta MSM (256 terms)', sub: 'vs Zakura aarch64 asm', clever: '623 us', comp: '838 us', ratio: 0.74, label: '1.35x faster' },
    { name: 'Poseidon2 (lazy)', sub: 'vs Plonky3 p3-goldilocks 0.8.0 · 23 Lean laws', clever: '590 ns', comp: '694 ns', ratio: 0.85, label: '1.18x faster' },
    { name: 'SHA3-256 (64 B)', sub: 'vs Rust sha3 (asm)', clever: '123.9 ns', comp: '136.9 ns', ratio: 0.91, label: '1.10x faster' }
  ],
  data: [
    { name: 'Map<String, Buf<U64>>', sub: 'vs Rust BTreeMap + mimalloc · inline 8B prefix · 64/64 clean Lean axioms', clever: '0.38-0.65x', comp: '1.00x', ratio: 0.50, label: '2.0-2.5x faster' },
    { name: 'Map<U64, U64> Iterate (1M)', sub: 'vs Rust BTreeMap + mimalloc', clever: '125.9 ms', comp: '201.5 ms', ratio: 0.62, label: '1.60x faster' },
    { name: 'Map<U64, U64> Lookup (1M)', sub: 'vs Rust BTreeMap + mimalloc', clever: '168.0 ms', comp: '234.9 ms', ratio: 0.72, label: '1.40x faster' },
    { name: 'HashMap<U64, U64> Insert (1M)', sub: 'vs Rust hashbrown + FxHash · 18 proved laws', clever: '13.0 ms', comp: '14.9 ms', ratio: 0.88, label: '1.14x faster' },
    { name: 'Cold-Start Buf Push (1M/10M)', sub: 'vs Rust Vec (fresh process · 1.00x overall parity)', clever: '0.94x', comp: '1.00x', ratio: 0.94, label: '1.06x faster' }
  ],
  kv: [
    { name: 'Redis-compat KV (P16 SET)', sub: 'vs Valkey 9.1.3 · @noabort parser · higher ops/s wins', clever: '2.35M ops/s', comp: '1.67M ops/s', ratio: 0.71, label: '1.41x faster' },
    { name: 'KV Share-Nothing (--shards 2)', sub: 'vs Garnet 2.2.11 (memtier 200 conns, 1:10 P16)', clever: '2.47M ops/s', comp: '1.61M ops/s', ratio: 0.65, label: '1.53x faster' },
    { name: 'Suspend Pipeline (18T)', sub: 'vs Rust tokio (18 threads)', clever: '40.5 ms', comp: '83.7 ms', ratio: 0.48, label: '2.07x faster' },
    { name: 'Fork-Join Tree (18T)', sub: 'vs Rust rayon (18 threads)', clever: '1.14 ms', comp: '1.85 ms', ratio: 0.62, label: '1.62x faster' }
  ],
  text: [
    { name: 'U64 -> Text (mixed lengths)', sub: 'vs Rust itoa 1.0.19', clever: '308 us', comp: '1,052 us', ratio: 0.29, label: '3.42x faster' },
    { name: 'JsonValue Parse (twitter)', sub: 'vs Rust serde_json from_slice', clever: '426 us', comp: '990 us', ratio: 0.43, label: '2.32x faster' },
    { name: 'F64 -> Text (10^5 random)', sub: 'vs Rust ryu (0.68x vs zmij)', clever: '1,233 us', comp: '2,359 us', ratio: 0.52, label: '1.91x faster' },
    { name: 'Base64 Decode (1 MiB)', sub: 'vs Rust base64-simd (NEON)', clever: '81.2 us', comp: '117 us', ratio: 0.69, label: '1.44x faster' },
    { name: 'UTF-8 Validate (16 KiB ASCII)', sub: 'vs Rust simdutf8 (NEON)', clever: '78 ns', comp: '81 ns', ratio: 0.94, label: '1.06x faster' }
  ]
};

// Act IV — Real 25-module lib/crypto/ Matrix (23/25 Secret<T> constant-time verified + 2 public-only)
export const CRYPTO_MODULES_25 = [
  { file: 'x25519.clvr', name: 'X25519', group: 'ECDH', secret: true, note: 'RFC 7748 Montgomery ladder + safegcd; 12.56 us (0.67x dalek)' },
  { file: 'x448.clvr', name: 'X448', group: 'ECDH', secret: true, note: 'RFC 7748 Curve448 constant-time scalar multiplication' },
  { file: 'ed25519.clvr', name: 'Ed25519', group: 'Signatures', secret: true, note: 'RFC 8032 signing (Secret<T>) + fast public verify (19.00 us)' },
  { file: 'ed448.clvr', name: 'Ed448', group: 'Signatures', secret: true, note: 'RFC 8032 Ed448 Goldilocks curve signing & verification' },
  { file: 'ecdsa.clvr', name: 'ECDSA', group: 'Signatures', secret: true, note: 'RFC 6979 deterministic ECDSA over P-256 & secp256k1' },
  { file: 'mlkem768.clvr', name: 'ML-KEM-768', group: 'Post-Quantum', secret: true, note: 'FIPS 203 lattice KEM; 6.59 us keygen (0.66x libcrux), 7 laws proved' },
  { file: 'chacha20poly1305.clvr', name: 'ChaCha20-Poly1305', group: 'AEAD', secret: true, note: 'RFC 8439 AEAD; kernel-proved Poly1305 folding laws' },
  { file: 'aes.clvr', name: 'AES-128', group: 'Cipher', secret: true, note: 'FIPS 197 block and CTR on Arm / x86 AES instructions, bitsliced elsewhere' },
  { file: 'sha256.clvr', name: 'SHA-256', group: 'Hash', secret: true, note: 'FIPS 180-4; whole-algorithm compress == spec == Arm SHA2 hw proved' },
  { file: 'sha512.clvr', name: 'SHA-512', group: 'Hash', secret: true, note: 'FIPS 180-4; whole-algorithm compress == spec == Arm SHA512 hw proved' },
  { file: 'blake2b.clvr', name: 'BLAKE2b', group: 'Hash', secret: true, note: 'RFC 7693 64-bit hash; parity with blake2b_simd' },
  { file: 'blake2s.clvr', name: 'BLAKE2s', group: 'Hash', secret: true, note: 'RFC 7693 32-bit hash & keyed MAC' },
  { file: 'keccak.clvr', name: 'SHA-3 / Keccak', group: 'Hash', secret: true, note: 'FIPS 202 Keccak-f[1600]; 123.9 ns SHA3-256 (0.91x Rust sha3 asm)' },
  { file: 'safegcd.clvr', name: 'SafeGCD', group: 'Inversion', secret: true, note: 'Bernstein-Yang constant-time modular inversion (fixed steps)' },
  { file: 'montfield.clvr', name: 'MontField', group: 'Field', secret: true, note: 'Parametric constant-time Montgomery prime field arithmetic' },
  { file: 'montcurve.clvr', name: 'MontCurve', group: 'Curve', secret: true, note: 'Parametric Montgomery ladder over Secret<T> scalars' },
  { file: 'edwards.clvr', name: 'Edwards', group: 'Curve', secret: true, note: 'Twisted Edwards complete addition & constant-time scalar mul' },
  { file: 'weierstrass.clvr', name: 'Weierstrass', group: 'Curve', secret: true, note: 'Complete short-Weierstrass formulas for P-256 & secp256k1' },
  { file: 'pasta.clvr', name: 'Pasta Fp/Fq', group: 'ZK Field', secret: true, note: 'Pallas/Vesta prime fields; ties/beats Zakura aarch64 asm' },
  { file: 'vesta.clvr', name: 'Vesta Curve', group: 'ZK Curve', secret: true, note: 'Vesta curve ops + MSM (0.74-0.87x Zakura)' },
  { file: 'bn254.clvr', name: 'BN254', group: 'Pairing', secret: true, note: 'Barreto-Naehrig pairing curve with constant-time G1/G2 scalar mul' },
  { file: 'bls12381.clvr', name: 'BLS12-381', group: 'Pairing', secret: true, note: 'Optimal Ate pairing + Secret<T> secret-key scalar paths' },
  { file: 'towers.clvr', name: 'Fp2 / Fp6 / Fp12', group: 'Extension', secret: true, note: 'Quadratic/cubic/12-degree extension tower arithmetic' },
  { file: 'groth16.clvr', name: 'Groth16 Verify', group: 'Public Verifier', secret: false, note: 'Public zk-SNARK verifier only (inputs are public proof + VK)' },
  { file: 'vesta-sqrt.clvr', name: 'Vesta Sqrt', group: 'Public Helper', secret: false, note: 'Public point-decompression square root helper' }
];

// Act V — 1 Source -> 5 Execution Targets with synchronized hover groups (g1, g2, g3, g4)
export const PRISM_SOURCE_LINES = [
  { group: null, text: '// One 0-unsafe Clever source — zero #ifdefs, zero target hacks' },
  { group: 'g1', text: 'const P: U64 = 0xFFFF_FFFF_0000_0001' },
  { group: 'g1', text: 'const EPSILON: U64 = 0xFFFF_FFFF' },
  { group: null, text: '' },
  { group: 'g2', text: 'export fun glMul(a: U64, b: U64): U64 {' },
  { group: 'g2', text: '  val lo = a *% b' },
  { group: 'g2', text: '  val hi = mulHi(a, b)          // Legalized per target with Lean lemma' },
  { group: 'g3', text: '  val hiHi = hi >> 32' },
  { group: 'g3', text: '  val hiLo = hi & EPSILON' },
  { group: 'g3', text: '  var t0 = lo -% hiHi' },
  { group: 'g3', text: '  if (lo < hiHi) { t0 = t0 - EPSILON }' },
  { group: 'g4', text: '  val t2 = t0 +% (hiLo * EPSILON)' },
  { group: 'g4', text: '  val r = if (t2 < t0) { t2 + EPSILON } else { t2 }' },
  { group: 'g4', text: '  if (r >= P) { r - P } else { r }' },
  { group: null, text: '}' }
];

export const PRISM_TARGETS_5 = {
  c11: {
    id: 'c11',
    label: 'C11 (Native)',
    cmd: 'clever c goldilocks.clvr -o goldilocks.c',
    badge: 'Native __uint128_t · 0 traps',
    lines: [
      { group: null, text: '/* Native C11 (clang -O3 -mcpu=native) — 0 checks remaining */' },
      { group: 'g1', text: 'static const uint64_t P = 0xFFFFFFFF00000001ULL;' },
      { group: 'g1', text: 'static const uint64_t EPS = 0xFFFFFFFFULL;' },
      { group: 'g2', text: 'uint64_t glMul(uint64_t a, uint64_t b) {' },
      { group: 'g2', text: '  unsigned __int128 prod = (unsigned __int128)a * b; /* UMULH + MUL */' },
      { group: 'g2', text: '  uint64_t lo = (uint64_t)prod, hi = (uint64_t)(prod >> 64);' },
      { group: 'g3', text: '  uint64_t hiHi = hi >> 32, hiLo = hi & EPS;' },
      { group: 'g3', text: '  uint64_t t0 = lo - hiHi - (lo < hiHi ? EPS : 0ULL);' },
      { group: 'g4', text: '  uint64_t t1 = hiLo * EPS, t2 = t0 + t1;' },
      { group: 'g4', text: '  uint64_t r = t2 + (t2 < t0 ? EPS : 0ULL);' },
      { group: 'g4', text: '  return r >= P ? r - P : r;' },
      { group: null, text: '}' }
    ]
  },
  wasm: {
    id: 'wasm',
    label: 'WebAssembly',
    cmd: 'clever wasm goldilocks.clvr -o goldilocks.wasm',
    badge: 'Inline 4-limb mul.hi · No __multi3',
    lines: [
      { group: null, text: ';; Consensus wasm32 route — avoids Rust\'s ~45% __multi3 call overhead' },
      { group: 'g1', text: ';; P = 0xFFFFFFFF00000001, EPSILON = 0xFFFFFFFF' },
      { group: 'g2', text: 'uint64_t clv_mulhi_u64(uint64_t a, uint64_t b) { /* bv_decide lemma */' },
      { group: 'g2', text: '  uint64_t a0 = a & 0xFFFFFFFFULL, a1 = a >> 32;' },
      { group: 'g2', text: '  uint64_t b0 = b & 0xFFFFFFFFULL, b1 = b >> 32;' },
      { group: 'g2', text: '  uint64_t mid = (a0 * b1) + ((a0 * b0) >> 32) + (a1 * b0 & 0xFFFFFFFFULL);' },
      { group: 'g2', text: '  return (a1 * b1) + (mid >> 32) + ((a1 * b0) >> 32);' },
      { group: 'g3', text: '} /* hiHi = hi >> 32; hiLo = hi & EPS; t0 = lo - hiHi - borrow */' },
      { group: 'g4', text: '/* Checked + and - erased by linear cert -> deterministic wasm32 */' },
      { group: 'g4', text: '/* @budget enforces exact wasm code-section byte count */' }
    ]
  },
  js: {
    id: 'js',
    label: 'JavaScript',
    cmd: 'clever js goldilocks.clvr -o goldilocks.mjs',
    badge: 'Zero BigInt · 32-bit Limb ES Module',
    lines: [
      { group: null, text: '// Standalone ES Module (w32 legalization: zero BigInt heap allocs)' },
      { group: 'g1', text: 'const P_LO = 0x00000001 | 0, P_HI = 0xFFFFFFFF | 0;' },
      { group: 'g2', text: 'export function glMul(a_lo, a_hi, b_lo, b_hi) {' },
      { group: 'g2', text: '  // 64x64 -> 128-bit product via exact Math.imul 32-bit limbs' },
      { group: 'g2', text: '  const [lo0, lo1, hi0, hi1] = clvMulWide64(a_lo, a_hi, b_lo, b_hi);' },
      { group: 'g3', text: '  // hiHi = hi1 >>> 0; hiLo = hi0 >>> 0 (zero shift needed!)' },
      { group: 'g3', text: '  let [t0_lo, t0_hi] = clvSub64(lo0, lo1, hi1, 0);' },
      { group: 'g4', text: '  let [r_lo, r_hi] = clvFoldEpsilon(t0_lo, t0_hi, hi0);' },
      { group: 'g4', text: '  return clvCanonP(r_lo, r_hi); // bit-identical to C & Wasm' },
      { group: null, text: '}' }
    ]
  },
  metal: {
    id: 'metal',
    label: 'Apple Metal',
    cmd: 'clever metal bench/gpu/poseidon2.clvr -o poseidon2.metallib',
    badge: 'AOT .metallib · Hardware mulhi',
    lines: [
      { group: null, text: '// Apple Metal Shading Language (AOT compiled via xcrun metal)' },
      { group: 'g1', text: 'constant ulong P = 0xFFFFFFFF00000001UL;' },
      { group: 'g1', text: 'constant ulong EPS = 0xFFFFFFFFUL;' },
      { group: 'g2', text: 'inline ulong glMul(ulong a, ulong b) {' },
      { group: 'g2', text: '  ulong lo = a * b;' },
      { group: 'g2', text: '  ulong hi = mulhi(a, b);           // Single Apple Silicon GPU instruction' },
      { group: 'g3', text: '  ulong hiHi = hi >> 32, hiLo = hi & EPS;' },
      { group: 'g3', text: '  ulong t0 = lo - hiHi - (lo < hiHi ? EPS : 0UL);' },
      { group: 'g4', text: '  ulong t2 = t0 + (hiLo * EPS);' },
      { group: 'g4', text: '  ulong r = t2 + (t2 < t0 ? EPS : 0UL);' },
      { group: 'g4', text: '  return r >= P ? r - P : r;' },
      { group: null, text: '}' }
    ]
  },
  wgsl: {
    id: 'wgsl',
    label: 'WebGPU WGSL',
    cmd: 'clever wgsl tests/wgsl/glass_field.clvr -o glass_field.wgsl',
    badge: 'Core WGSL 1.0 · 32-bit Limbs',
    lines: [
      { group: null, text: '// Core WebGPU WGSL 1.0 — zero u64/i64/f64 extensions required' },
      { group: 'g1', text: 'const P_LO: u32 = 0x00000001u; const P_HI: u32 = 0xFFFFFFFFu;' },
      { group: 'g2', text: 'fn clv_glMul(a_lo: u32, a_hi: u32, b_lo: u32, b_hi: u32) -> vec2<u32> {' },
      { group: 'g2', text: '  // Pure 32-bit limb widening multiply via clv_mulhi_u32' },
      { group: 'g2', text: '  let p = clv_mul128_w32(a_lo, a_hi, b_lo, b_hi);' },
      { group: 'g3', text: '  // hiHi = p.w, hiLo = p.z — direct 32-bit lane extraction' },
      { group: 'g3', text: '  let t0 = clv_sub64_borrow(p.xy, vec2<u32>(p.w, 0u));' },
      { group: 'g4', text: '  let r  = clv_fold_goldilocks_w32(t0, p.z);' },
      { group: 'g4', text: '  return clv_canon_p_w32(r); // atomicStore(&k0_trap[0u], 1u) on trap' },
      { group: null, text: '}' }
    ]
  }
};

// Act VI — Filterable `clever trust` Audit Explorer rows
export const TRUST_AUDIT_ROWS = [
  { bucket: 'proven', key: 'proven · laws', target: 'Goldilocks, SHA-256/512, ML-KEM, Poseidon2, Hash, Map', detail: 'Word (bv + LRAT), Ring (50.7 ms), Data kernels & Lean 4.34. Axiom audit: propext, Classical.choice, Quot.sound ONLY (64/64 clean axioms, 0 sorry).' },
  { bucket: 'proven', key: 'proven · removed checks', target: '1,903 in x25519 · 34 in sha256 · 100% in @noabort resp', detail: 'Overflow & bounds traps deleted strictly via proven linear/range certificates.' },
  { bucket: 'proven', key: 'proven · legalization', target: '108 lemmas in Clever/Flow/LegalizeProofs.lean', detail: 'Bitvector decompositions for wasm32, JS w32, and WebGPU WGSL 1.0 verified in Lean.' },
  { bucket: 'checked', key: 'checked · optimizer TV', target: '100% of lib/crypto functions (+18.5% build cost)', detail: 'Compile-time translation validation checks every optimized function refines its input Flow IR.' },
  { bucket: 'checked', key: 'checked · Secret<T>', target: '23 / 25 crypto modules (100% secret-handling paths)', detail: 'Statically forbids secret branches, memory indices, loop bounds, and checked traps.' },
  { bucket: 'assumed', key: 'assumed · intrinsics', target: 'Arm SHA2 / SHA512 / Keccak hardware instructions', detail: 'Proofs verify the hardware path against each intrinsic\'s reference body; CPU silicon conformance is explicitly listed under Assumed & tested on 10,000 random inputs.' },
  { bucket: 'assumed', key: 'assumed · host ABI', target: 'Exported C/Wasm buffers & Locked<A> mutexes', detail: 'Callers supply valid non-overlapping buffers and discard &mut memory on trap. Pinned in clever.lock.' },
  { bucket: 'unsafe', key: 'unsafe · blocks in repo', target: '0 lines across all crypto, KV, parsers, & GPU shaders', detail: 'Any dependency adding an unsafe block or extern contract expands its trust surface and automatically blocks the build until reviewed in clever.lock.' },
  { bucket: 'trusted', key: 'trusted · minimal TCB', target: 'Core Lean 4.34 kernel (0 Mathlib) · clang · silicon', detail: 'Exact SHA-256 hashes of the Clever compiler and clang binaries are stamped into every report.' }
];

// Full transparent 37-row benchmark ledger for benchmarks.html
export const ALL_BENCHMARKS = [
  { name: 'proof by ring (lib/std/hash.clvr)', category: 'proofs', clever: '50.7 ms', competitor: 'Lean 4 kernel check', compTime: '2,694.6 ms', ratio: 0.019, verdict: 'win', note: '53.1x faster native ring kernel; zero Lean startup overhead' },
  { name: 'ML-KEM-768 Keygen', category: 'crypto', clever: '6.59 us', competitor: 'libcrux-ml-kem 0.0.11 (NEON)', compTime: '10.07 us', ratio: 0.659, verdict: 'win', note: '15/15 rounds won; 7 field/compression laws proved' },
  { name: 'ML-KEM-768 Encaps', category: 'crypto', clever: '7.51 us', competitor: 'libcrux-ml-kem 0.0.11 (NEON)', compTime: '8.42 us', ratio: 0.894, verdict: 'win', note: '15/15 rounds won; quiet run' },
  { name: 'ML-KEM-768 Decaps', category: 'crypto', clever: '8.32 us', competitor: 'libcrux-ml-kem 0.0.11 (NEON)', compTime: '8.98 us', ratio: 0.925, verdict: 'win', note: '15/15 rounds won; quiet run' },
  { name: 'X25519 vs dalek', category: 'crypto', clever: '12.56 us', competitor: 'Rust curve25519-dalek', compTime: '18.88 us', ratio: 0.666, verdict: 'win', note: '15/15 rounds won; 1,903 checks removed; Secret<T> verified' },
  { name: 'X25519 vs AWS-LC asm', category: 'crypto', clever: '12.56 us', competitor: 'AWS-LC (_alt hand-asm)', compTime: '11.75 us', ratio: 1.067, verdict: 'loss', note: '1/15 rounds won; within 6.7% of hand-written Arm64 assembly' },
  { name: 'Ed25519 Verify vs dalek', category: 'crypto', clever: '19.00 us', competitor: 'Rust ed25519-dalek', compTime: '21.58 us', ratio: 0.870, verdict: 'win', note: '15/15 rounds won; ties AWS-LC _alt (19.49 us, 0.979x)' },
  { name: 'Poseidon2 (Lazy Reduction)', category: 'crypto', clever: '590.2 ns', competitor: 'Plonky3 p3-goldilocks 0.8.0', compTime: '694.0 ns', ratio: 0.851, verdict: 'win', note: '15/15 rounds won; 23 Lean 4 laws proved' },
  { name: 'Poseidon2 (Canonical)', category: 'crypto', clever: '2,334 ns', competitor: 'Plonky3 p3-goldilocks 0.8.0', compTime: '705.6 ns', ratio: 3.307, verdict: 'loss', note: '0/15 rounds won; canonicalizing every op trails—use lazy variant' },
  { name: 'SHA-256 (1 MiB)', category: 'crypto', clever: '334.8 us', competitor: 'OpenSSL EVP / Rust sha2 hw', compTime: '337.3 / 330.9 us', ratio: 1.001, verdict: 'tie', note: '1.000x vs OpenSSL, 1.001x vs Rust sha2; whole algorithm proved' },
  { name: 'SHA-256 (64 B)', category: 'crypto', clever: '50.49 ns', competitor: 'Rust sha2 hw (OpenSSL 50.95 ns)', compTime: '47.45 ns', ratio: 1.063, verdict: 'loss', note: 'Ties OpenSSL EVP (0.994x), trails Rust sha2 hw by 6.3%' },
  { name: 'SHA3-256 (64 B)', category: 'crypto', clever: '123.9 ns', competitor: 'Rust sha3 (asm)', compTime: '136.9 ns', ratio: 0.905, verdict: 'win', note: '15/15 rounds won; 1 KiB (0.974x) and 1 MiB (0.978x) tie' },
  { name: 'BLAKE2b-512 (1 MiB)', category: 'crypto', clever: '677.9 us', competitor: 'blake2b_simd', compTime: '656.8 us', ratio: 1.028, verdict: 'tie', note: 'Within 5% parity across 64 B, 1 KiB, and 1 MiB' },
  { name: 'Vesta MSM 256 (1T)', category: 'crypto', clever: '623 us', competitor: 'Zakura (aarch64 asm)', compTime: '838 us', ratio: 0.742, verdict: 'win', note: '15/15 rounds won; MSM 2,048 (0.833x) & 16,384 (0.874x) also win' },
  { name: 'secp256k1 ECDH', category: 'crypto', clever: '19.79 us', competitor: 'RustCrypto k256 / AWS-LC', compTime: '22.75 / 87.08 us', ratio: 0.869, verdict: 'win', note: '15/15 rounds won vs k256 (0.869x) and AWS-LC (0.225x)' },
  { name: 'P-256 ECDH vs AWS-LC asm', category: 'crypto', clever: '37.49 us', competitor: 'AWS-LC (P-256 asm)', compTime: '23.25 us', ratio: 1.616, verdict: 'loss', note: 'Beats RustCrypto p256 (0.490x); curve opt pass narrowed AWS-LC gap to 1.12x' },
  { name: 'BLS12-381 Pairing', category: 'crypto', clever: '394.7 us', competitor: 'blst 0.3.16 (asm)', compTime: '314.2 us', ratio: 1.276, verdict: 'loss', note: 'Quiet run: 1.276x vs blst asm (curve opt pass reached ~1.00x tie)' },
  { name: 'U64 Format (10^5 mixed)', category: 'text', clever: '308 us', competitor: 'Rust itoa 1.0.19', compTime: '1,052 us', ratio: 0.290, verdict: 'win', note: '7/7 rounds won; branchless vector digits + single 24-byte copy' },
  { name: 'F64 Format (10^5 random)', category: 'text', clever: '1,233 us', competitor: 'Rust zmij 1.0.23 (ryu: 2,359 us)', compTime: '1,863 us', ratio: 0.680, verdict: 'win', note: '7/7 rounds won (0.52x vs ryu); 2 checks/value' },
  { name: 'U64 Parse (10^5 uniform)', category: 'text', clever: '981 us', competitor: 'atoi_simd 0.16.1 (NEON)', compTime: '1,155 us', ratio: 0.860, verdict: 'win', note: '7/7 rounds won (0.59x vs Rust std); 0 runtime checks/value' },
  { name: 'F64 Parse (10^5 random)', category: 'text', clever: '2,086 us', competitor: 'fast-float2 0.2.4', compTime: '2,249 us', ratio: 0.940, verdict: 'win', note: '7/7 rounds won (0.90x vs Rust std)' },
  { name: 'Base64 Decode (1 MiB)', category: 'text', clever: '81.2 us', competitor: 'base64-simd 0.8.0 (NEON)', compTime: '117.0 us', ratio: 0.690, verdict: 'win', note: '7/7 rounds won (0.33x vs base64 crate); encode wins 0.72x' },
  { name: 'UTF-8 Validate (1 MiB CJK)', category: 'text', clever: '67.2 us', competitor: 'simdutf8 0.1.5 (NEON)', compTime: '67.8 us', ratio: 1.020, verdict: 'tie', note: '1.02x vs simdutf8 (0.12x vs Rust std); 16 KiB ASCII wins 0.94x' },
  { name: 'JsonValue Parse (twitter)', category: 'text', clever: '0.426 ms', competitor: 'serde_json from_slice', compTime: '0.990 ms', ratio: 0.430, verdict: 'win', note: 'Node arena beats serde_json (0.43-0.52x across twitter/canada/citm)' },
  { name: 'JsonValue Parse vs sonic-rs', category: 'text', clever: '0.426 ms', competitor: 'sonic-rs (twitter.json)', compTime: '0.272 ms', ratio: 1.570, verdict: 'loss', note: 'Stringify beats sonic-rs (0.59-0.68x); SIMD parse still trails' },
  { name: 'SCALE Encode (10k txs)', category: 'text', clever: '217 us', competitor: 'parity-scale-codec 3.7.5', compTime: '178 us', ratio: 1.220, verdict: 'loss', note: 'Encode 1.22x, decode 1.06x (506 us) vs parity-scale-codec' },
  { name: 'Map<String, Buf<U64>> (inline 8B)', category: 'collections', clever: '0.38-0.65x', competitor: 'Rust BTreeMap + mimalloc', compTime: '1.00x', ratio: 0.515, verdict: 'win', note: 'Wave 2 inline 8B key prefixes + sentinel scan: 2.0-2.5x speedup, 64/64 clean axioms' },
  { name: 'Map<U64, U64> Insert (10^6)', category: 'collections', clever: '85.3 ms', competitor: 'Rust BTreeMap (LTO + mimalloc)', compTime: '113.8 ms', ratio: 0.750, verdict: 'win', note: 'Padded linear scan B+tree; lookup 0.72x, iterate 0.62x' },
  { name: 'HashMap<U64, U64> Insert (10^6)', category: 'collections', clever: '13.01 ms', competitor: 'hashbrown 0.16 + FxHash', compTime: '14.87 ms', ratio: 0.875, verdict: 'win', note: 'SWAR SwissTable with 18 proved probe/mask laws; iterate wins 0.898x' },
  { name: 'Cold-Start Buf Push (1M / 10M)', category: 'collections', clever: '0.94x', competitor: 'Rust Vec (fresh process)', compTime: '1.00x', ratio: 0.940, verdict: 'win', note: 'Wave 3 allocator eliminates cold-start slab gap: 1.00x parity overall, 0.94x at 1M/10M' },
  { name: 'HashMap<U64, U64> Remove (10^5)', category: 'collections', clever: '1.998 ms', competitor: 'hashbrown 0.16 + FxHash', compTime: '1.363 ms', ratio: 1.466, verdict: 'loss', note: 'Remove at 10^5 (1.47x) and byte keys at 10^6 (1.25x) remain open gaps' },
  { name: 'KV Server P16 SET/GET (1 loop)', category: 'concurrency', clever: '2.35M ops/s', competitor: 'Valkey 9.1.3 (io-threads 4)', compTime: '1.67M ops/s', ratio: 0.711, verdict: 'win', note: 'redis-benchmark 10M reqs; p50 0.223 ms vs Valkey 0.431 ms; @noabort parser' },
  { name: 'KV Server Multi-Core (--shards 2)', category: 'concurrency', clever: '2.47M ops/s', competitor: 'Valkey 9.1.3 / Garnet 2.2.11', compTime: '1.77M / 1.61M', ratio: 0.717, verdict: 'win', note: 'memtier 200 conns, 1:10 P16; share-nothing loops' },
  { name: 'Fork-Join Parallel Tree (24)', category: 'concurrency', clever: '1.14 ms', competitor: 'Rust rayon (18 threads)', compTime: '1.85 ms', ratio: 0.620, verdict: 'win', note: '17.4x speedup; sort 10M wins 0.95x; par_sort_unstable 3.81x (different algo)' },
  { name: 'Suspend Pipeline (20k items)', category: 'concurrency', clever: '40.53 ms', competitor: 'Rust tokio (18 threads)', compTime: '83.69 ms', ratio: 0.480, verdict: 'win', note: 'Crawl 20k wins 0.61x; tiny 0.2 us crawl trails tokio at 1.17x' },
  { name: 'Metal GPU N-Body (16,384 exact)', category: 'gpu', clever: '10.47 ms', competitor: 'Clever CPU 1-core exact F32', compTime: '201.6 ms', ratio: 0.052, verdict: 'win', note: 'Bit-exact CPU checksum (25.7 pairs/ns); FastF32 reaches 2.28 ms (117.7 pairs/ns)' },
  { name: 'Metal GPU Reduce (2^24 U64)', category: 'gpu', clever: '1.17 ms', competitor: 'Clever CPU par reduce (18T)', compTime: '0.83 ms', ratio: 1.410, verdict: 'loss', note: 'Quiet-host finding: 18-core M5 Max CPU beats GPU launch overhead at 2^24' }
];

// Verification page data (verification.html)
export const PIPELINE_STAGES = [
  {
    id: 'surface',
    title: 'Surface Language',
    tag: 'NEAR-LINEAR ELAB',
    tcb: 'Tested (differential)',
    files: 'Clever/Syntax/, Clever/Core/Elab.lean',
    desc: 'Local, near-linear elaboration with zero global type-inference search or backtracking instance resolution. Kotlin ergonomics (T?, ?., when, data, copy) paired with Rust ownership without lifetimes.',
    guarantees: [
      ['Feature budget', 'Local, near-linear, zero search'],
      ['Identity', 'Elaborated Core SHA-256 content hash'],
      ['Formatting', 'One canonical format (`clever fmt`)']
    ]
  },
  {
    id: 'core',
    title: 'Core IR (Dependent Affine)',
    tag: 'AFFINE + SECRECY',
    tcb: 'Kernel-checked',
    files: 'Clever/Core/, Clever/Core/Ownership.lean',
    desc: 'Splits pure total Logic from effectful Program code. Second-class &mut borrows elaborate to pure move-in / move-out state passing, and Secret<T> enforces constant-time discipline across 23/25 crypto modules.',
    guarantees: [
      ['Fragment split', 'Program calls Logic; Logic never calls Program'],
      ['Borrows', 'f(&mut x) -> x = f\'(x) (no lifetime engine)'],
      ['Secrecy', '23/25 crypto modules verified constant-time']
    ]
  },
  {
    id: 'kernels',
    title: 'Word / Rec / Linear / Ring Kernels + Lean 4.34',
    tag: '53.1x RING KERNEL',
    tcb: 'Trusted Root (Lean 4.34)',
    files: 'Clever/Kernel/, Clever/Backend/LeanModel.lean',
    desc: 'Laws live next to shipping code. Word kernel bit-blasts with Lean-checked LRAT certificates; Ring kernel proves algebraic identities like lib/std/hash.clvr in 50.7 ms (vs 2,694.6 ms in Lean); complex proofs drop into inline `proof by lean:` blocks (core Lean 4.34, zero Mathlib).',
    guarantees: [
      ['Word Kernel', 'FromCoreSound.lean proves translation to CoreSem'],
      ['Ring Kernel', '50.7 ms vs 2,694.6 ms Lean (53.1x faster)'],
      ['Axiom Audit', '64/64 clean axioms (0 sorry, 0 custom)']
    ]
  },
  {
    id: 'flow',
    title: 'Flow IR & Legalize',
    tag: 'PROVEN REWRITES',
    tcb: 'Checked + Tested',
    files: 'Clever/Flow/, Clever/Flow/LegalizeProofs.lean',
    desc: 'Structured SSA over SMT-LIB bitvector ops with explicit memory spaces (stack, heap, arena, GPU) and Perceus RC only for shared values. Per-target Legalize rewrites (wasm32 4-limb mul.hi, WGSL 32-bit limbs) carry Lean lemmas.',
    guarantees: [
      ['Check Deletion', 'Overflow/bounds checks deleted only with cert'],
      ['Scheduling', 'Reordered regions validated against dep table'],
      ['Legalization', '108 audited lemmas in LegalizeProofs.lean']
    ]
  },
  {
    id: 'tv',
    title: 'Translation Validation',
    tag: 'COMPILE-TIME TV',
    tcb: 'Checked (+18.5% build)',
    files: 'Clever/Flow/Validate.lean, Clever/Trust/',
    desc: 'Every optimized function is checked at compile time to refine its unoptimized Flow IR input (SPEC-v3 §6.12). Linear check removals emit machine-checkable certificates; total overhead across 20 crypto programs is +18.5%.',
    guarantees: [
      ['Coverage', '100% of functions in lib/crypto validated'],
      ['Cost', '+18.5% compile time across 20 crypto files'],
      ['Strict Mode', '--tv=strict in CI rejects any unvalidated rewrite']
    ]
  },
  {
    id: 'targets',
    title: '5 Execution Targets + Lean 4 + Trust Report',
    tag: 'DIFFABLE REPORT',
    tcb: 'Trusted Printers + Host',
    files: 'Clever/Backend/{C,Wasm,JS,Metal,WGSL,LeanModel}.lean',
    desc: 'One 0-unsafe source compiles to C11, WebAssembly (LLVM), JavaScript (32-bit limbs), Metal GPU, WebGPU WGSL 1.0, and Lean 4. Every build emits a content-hashed Trust Report pinned in clever.lock.',
    guarantees: [
      ['5 + 1 Targets', 'C, Wasm, JS, Metal, WebGPU WGSL + Lean 4'],
      ['Code Budgets', '@budget enforces exact wasm code-section bytes'],
      ['Supply Chain', 'clever.lock blocks builds on trust surface growth']
    ]
  }
];

export const TCB_CATEGORIES = {
  proven: {
    label: 'Proven',
    badgeClass: 'badge-emerald',
    count: 'Laws, Certificates & Lemmas',
    tagline: 'Machine-checked mathematically against Core or the generated Lean 4.34 model (zero sorry).',
    items: [
      { name: 'Program Laws & Contracts', scope: 'Word / Rec / Ring Kernels & Lean 4.34', detail: '10 Goldilocks laws, 23 lazy Poseidon2 laws, 10 SHA-256 + 10 SHA-512 laws (whole-algorithm compress_spec + compressHw_spec), 7 ML-KEM-768 laws, 11 hash.clvr laws (50.7 ms via proof by ring), 18 hashmap.clvr SWAR/probe laws, derived Eq.lawful, and binary search loop invariants.' },
      { name: 'Removed Overflow & Bounds Checks', scope: 'Proven Certificate Checker', detail: 'Arithmetic and array checks are ON by default. A check is deleted only when range analysis or a machine-checked linear certificate proves it unreachable (e.g., 1,903 checks removed in x25519.clvr; 0 trap sites left in @noabort RESP2 parser).' },
      { name: 'Legalization Rewrites', scope: '108 Audited Lemmas (LegalizeProofs.lean)', detail: 'Per-target bitvector decompositions (64-bit pair ops, mulhiU, 32-bit limbs for JS/WGSL) carry audited Lean proofs verified by tests/trust/check.sh.' }
    ]
  },
  checked: {
    label: 'Checked',
    badgeClass: 'badge-neutral',
    count: 'Per-Build Validation',
    tagline: 'Verified automatically at compile time on every compilation unit.',
    items: [
      { name: 'Optimizer Translation Validation', scope: 'SPEC-v3 §6.12 (+18.5% build time)', detail: 'Checks that every function\'s optimized Flow IR refines its unoptimized input across inlining, constant folding, pruning, promotion, field shadows, zero fills, ghost code, and linear check removals.' },
      { name: 'Constant-Time Secrecy Check', scope: '23/25 Crypto Modules (clever secrets)', detail: 'Statically rejects any branch, loop condition/measure, memory index, division, or trapping op that depends on Secret<T>. Explicit declassify marks every public boundary.' },
      { name: 'Instruction Scheduler & Trap Counts', scope: 'Dependency Table + Remaining Traps', detail: 'Every reordered region (e.g. 244 regions in sha256.clvr) is validated against the dependency graph, and every remaining trap site is itemized per function.' }
    ]
  },
  tested: {
    label: 'Tested',
    badgeClass: 'badge-neutral',
    count: 'Differential & Property',
    tagline: 'Explicitly separated from Proven and continuously verified across targets and fuzzers.',
    items: [
      { name: 'Cross-Target Differential Suite', scope: '847/847 Programs (interp, c, wasm, js)', detail: 'Frontend, lowering, and target printers are differentially tested against independent Python reference models plus ASan/UBSan/LSan/TSan on clang and gcc.' },
      { name: 'Data Kernel Translation', scope: 'Rec/FromCore.lean (rec-diff)', detail: 'Word kernel translation is formally proved (FromCoreSound.lean); data kernel translation is differentially tested via `clever kernel rec-diff` and cross-checkable via `clever prove --via lean`.' },
      { name: 'Unproven Laws (Property-Tested)', scope: 'clever test + --vacuity audit', detail: 'Laws without a `proof by` block run as property tests with vacuity diagnostics and are never reported as proven.' }
    ]
  },
  assumed: {
    label: 'Assumed',
    badgeClass: 'badge-amber',
    count: 'Explicit Pinned Boundaries',
    tagline: 'Every external assumption surfaces in `clever trust` and pins into `clever.lock`.',
    items: [
      { name: 'Hardware Intrinsics', scope: 'Arm SHA2 / SHA512 / Keccak', detail: 'Proofs verify the hardware path against each intrinsic\'s reference body; CPU instruction conformance is listed under `assumed intrinsics` and tested on 10,000 random inputs.' },
      { name: 'Host ABI & Shared State', scope: 'Export Buffers, Locked<A>, Atomic<T>', detail: 'Exported C/wasm functions assume valid non-overlapping buffers and discard &mut memory after a trap. Locked/Atomic assume acquire/release mutexes and SC atomics (TSan-tested).' },
      { name: 'Foreign & Unsafe Modules', scope: 'extern contracts & unsafe_buf.clvr', detail: 'Any `extern` contract or `unsafe` block is itemized in the trust report; any dependency expanding its trust surface fails the build until reviewed in clever.lock.' }
    ]
  },
  trusted: {
    label: 'Trusted',
    badgeClass: 'badge-crimson',
    count: 'Minimal TCB Root',
    tagline: 'The irreducible external foundation you trust when running a compiled binary.',
    items: [
      { name: 'Lean 4.34 Kernel', scope: 'Metatheory + Proof Checker (0 Mathlib)', detail: 'Checks Clever\'s kernel metatheory, LRAT certificate checker, and inline Lean proofs. Axiom audits forbid sorryAx and native-compiler axioms (ofReduceBool / bv_decide).' },
      { name: 'Downstream Native / Wasm / GPU Compilers', scope: 'clang / LLVM / wasm-ld / xcrun metal / WebGPU', detail: 'Compiles legalized C11, MSL, or WGSL to executable code. Exact SHA-256 hashes of the Clever binary and clang are stamped into every trust report.' },
      { name: 'Execution Engine & Silicon', scope: 'Host CPU / Wasm Runtime / GPU Driver', detail: 'Executes emitted instructions according to the target ISA specification.' }
    ]
  }
};

export const MUTANTS = [
  {
    id: 'goldilocks-canon',
    label: 'Goldilocks: >= to >',
    file: 'examples/goldilocks_laws.clvr:27',
    delLine: '- private fun canon(x: U64): U64 = if (x >= P) { x - P } else { x }',
    addLine: '+ private fun canon(x: U64): U64 = if (x > P) { x - P } else { x }',
    caughtBy: 'canon_lt (clever kernel: bv)',
    counterexample: 'x = 0xFFFF_FFFF_0000_0001 (P) -> canon(P) = P, violates canon(x) < P',
    detail: 'A classic off-by-one bug that passes millions of random tests (probability 2^-64 of hitting x = P). Clever\'s SAT bit-blaster refutes it in < 0.2 s.'
  },
  {
    id: 'sha256-window',
    label: 'SHA-256: Window Index',
    file: 'lib/crypto/sha256.clvr:197',
    delLine: '- w[s & 15] = schedule(w[(s + 14) & 15], w[(s + 9) & 15], w[(s + 1) & 15], w[s & 15])',
    addLine: '+ w[s & 15] = schedule(w[(s + 13) & 15], w[(s + 9) & 15], w[(s + 1) & 15], w[s & 15])',
    caughtBy: 'compress_spec (Lean 4 whole-algorithm proof)',
    counterexample: 'Pass i = 2 symbolic fold fails: rolling window reads W[t-3] instead of W[t-2]',
    detail: 'All 7 helper laws still pass! Only Clever\'s whole-algorithm `compress_spec` theorem catches this structural loop bug.'
  },
  {
    id: 'mlkem-round',
    label: 'ML-KEM: Rounding Off-by-1',
    file: 'lib/crypto/mlkem768.clvr (compress10)',
    delLine: '- (((x.toU64() << 11) + 3329) * 315094 >> 32) & 0x3FF',
    addLine: '+ (((x.toU64() << 11) + 3328) * 315094 >> 32) & 0x3FF',
    caughtBy: 'compress10_spec (clever kernel: bv)',
    counterexample: 'Boundary residue x where (2^11 * x + q) crosses half-integer rounding threshold',
    detail: 'Part of the 7 planted mutants in tests/crypto/sha2_proofs.py mlkem768. Every single 1-token mutation breaks a proof.'
  },
  {
    id: 'utf8-mask',
    label: 'UTF-8: 3-Byte Mask',
    file: 'lib/std/strings.clvr (utf8Encode)',
    delLine: '- out.push((0xE0 | (c >> 12)).truncU8())',
    addLine: '+ out.push((0xC0 | (c >> 12)).truncU8())',
    caughtBy: 'utf8_encodes_table (clever kernel: data)',
    counterexample: 'c = 0x0800 -> emitted lead byte 0xC0 disagrees with RFC 3629 prefix 0xE0',
    detail: 'This exact 1-token mutant passed 556 random inputs in `clever test` (vacuity) and was caught only by the formal kernel proof.'
  }
];
