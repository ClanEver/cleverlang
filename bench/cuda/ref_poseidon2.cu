/* Hand-written CUDA C++ Goldilocks-12 Poseidon2 baseline (exact same algorithm and Plonky3
 * round constants as examples/poseidon2.clvr `permuteFast`), verifying bit-identical digest
 * against Clever CUDA. Compiled with `nvcc -O3`. */
#include <cuda_runtime.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static constexpr uint64_t P = 0xFFFFFFFF00000001ull;
static constexpr uint64_t EPS = 0xFFFFFFFFull;

__device__ __constant__ uint64_t INITIAL_RC[48] = {
  1431286215153372998ull, 3509349009260703107ull, 2289575380984896342ull, 10625215922958251110ull,
  17137022507167291684ull, 17143426961497010024ull, 9589775313463224365ull, 7736066733515538648ull,
  2217569167061322248ull, 10394930802584583083ull, 4612393375016695705ull, 5332470884919453534ull,
  8724526834049581439ull, 17673787971454860688ull, 2519987773101056005ull, 7999687124137420323ull,
  18312454652563306701ull, 15136091233824155669ull, 1257110570403430003ull, 5665449074466664773ull,
  16178737609685266571ull, 52855143527893348ull, 8084454992943870230ull, 2597062441266647183ull,
  3342624911463171251ull, 6781356195391537436ull, 4697929572322733707ull, 4179687232228901671ull,
  17841073646522133059ull, 18340176721233187897ull, 13152929999122219197ull, 6306257051437840427ull,
  4974451914008050921ull, 11258703678970285201ull, 581736081259960204ull, 18323286026903235604ull,
  10250026231324330997ull, 13321947507807660157ull, 13020725208899496943ull, 11416990495425192684ull,
  7221795794796219413ull, 2607917872900632985ull, 2591896057192169329ull, 10485489452304998145ull,
  9480186048908910015ull, 2645141845409940474ull, 16242299839765162610ull, 12203738590896308135ull
};

__device__ __constant__ uint64_t INTERNAL_RC[22] = {
  5395176197344543510ull, 17941136338888340715ull, 7559392505546762987ull, 549633128904721280ull,
  15658455328409267684ull, 10078371877170729592ull, 2349868247408080783ull, 13105911261634181239ull,
  12868653202234053626ull, 9471330315555975806ull, 4580289636625406680ull, 13222733136951421572ull,
  4555032575628627551ull, 7619130111929922899ull, 4547848507246491777ull, 5662043532568004632ull,
  15723873049665279492ull, 13585630674756818185ull, 6990417929677264473ull, 6373257983538884779ull,
  1005856792729125863ull, 17850970025369572891ull
};

__device__ __constant__ uint64_t TERMINAL_RC[48] = {
  14306783492963476045ull, 12653264875831356889ull, 10887434669785806501ull, 7221072982690633460ull,
  9953585853856674407ull, 13497620366078753434ull, 18140292631504202243ull, 17311934738088402529ull,
  6686302214424395771ull, 11193071888943695519ull, 10233795775801758543ull, 3362219552562939863ull,
  8595401306696186761ull, 7753411262943026561ull, 12415218859476220947ull, 12517451587026875834ull,
  3257008032900598499ull, 2187469039578904770ull, 657675168296710415ull, 8659969869470208989ull,
  12526098871288378639ull, 12525853395769009329ull, 15388161689979551704ull, 7880966905416338909ull,
  2911694411222711481ull, 6420652251792580406ull, 323544930728360053ull, 11718666476052241225ull,
  2449132068789045592ull, 17993014181992530560ull, 15161788952257357966ull, 3788504801066818367ull,
  1282111773460545571ull, 8849495164481705550ull, 8380852402060721190ull, 2161980224591127360ull,
  2440151485689245146ull, 17521895002090134367ull, 13821005335130766955ull, 17513705631114265826ull,
  17068447856797239529ull, 17964439003977043993ull, 5685000919538239429ull, 11615940660682589106ull,
  2522854885180605258ull, 12584118968072796115ull, 17841258728624635591ull, 10821564568873127316ull
};

__device__ __constant__ uint64_t DIAG[12] = {
  0xFFFFFFFEFFFFFFFFull, 1ull, 2ull, 0x7FFFFFFF80000001ull,
  3ull, 4ull, 0x7FFFFFFF80000000ull, 0xFFFFFFFEFFFFFFFEull,
  0xFFFFFFFEFFFFFFFDull, 0xBFFFFFFF40000001ull, 0x3FFFFFFFC0000000ull, 0xDFFFFFFF20000001ull
};

__device__ __forceinline__ uint64_t gl_canon(uint64_t x) { return x >= P ? x - P : x; }

__device__ __forceinline__ uint64_t gl_add(uint64_t a, uint64_t b) {
  uint64_t s = a + b;
  if (s < a) return s + EPS;
  return gl_canon(s);
}

__device__ __forceinline__ uint64_t gl_reduce128(uint64_t lo, uint64_t hi) {
  uint64_t hiHi = hi >> 32;
  uint64_t hiLo = hi & EPS;
  uint64_t t0 = lo - hiHi;
  if (lo < hiHi) t0 -= EPS;
  uint64_t t1 = hiLo * EPS;
  uint64_t t2 = t0 + t1;
  uint64_t r = (t2 < t1) ? (t2 + EPS) : t2;
  return gl_canon(r);
}

__device__ __forceinline__ uint64_t gl_mul(uint64_t a, uint64_t b) {
  return gl_reduce128(a * b, __umul64hi(a, b));
}

__device__ __forceinline__ uint64_t gl_exp7(uint64_t x) {
  uint64_t x2 = gl_mul(x, x);
  uint64_t x3 = gl_mul(x2, x);
  uint64_t x4 = gl_mul(x2, x2);
  return gl_mul(x3, x4);
}

struct u128 { uint64_t lo, hi; };
__device__ __forceinline__ u128 u128_add(u128 a, u128 b) {
  uint64_t lo = a.lo + b.lo;
  return { lo, a.hi + b.hi + (lo < a.lo) };
}

__device__ __forceinline__ void mat4w(u128 w[12], int o) {
  u128 x0 = w[o], x1 = w[o + 1], x2 = w[o + 2], x3 = w[o + 3];
  u128 t01 = u128_add(x0, x1);
  u128 t23 = u128_add(x2, x3);
  u128 t0123 = u128_add(t01, t23);
  u128 t01123 = u128_add(t0123, x1);
  u128 t01233 = u128_add(t0123, x3);
  w[o]     = u128_add(t01123, t01);
  w[o + 1] = u128_add(u128_add(t01123, x2), x2);
  w[o + 2] = u128_add(t01233, t23);
  w[o + 3] = u128_add(u128_add(t01233, x0), x0);
}

__device__ __forceinline__ void ext_linear(uint64_t s[12]) {
  u128 w[12];
  #pragma unroll
  for (int i = 0; i < 12; i++) w[i] = { s[i], 0 };
  mat4w(w, 0); mat4w(w, 4); mat4w(w, 8);
  u128 sums[4];
  #pragma unroll
  for (int j = 0; j < 4; j++) sums[j] = u128_add(u128_add(w[j], w[j + 4]), w[j + 8]);
  #pragma unroll
  for (int i = 0; i < 12; i++) {
    u128 t = u128_add(w[i], sums[i & 3]);
    s[i] = gl_reduce128(t.lo, t.hi);
  }
}

__device__ __forceinline__ void int_linear(uint64_t s[12]) {
  u128 acc = { 0, 0 };
  #pragma unroll
  for (int i = 0; i < 12; i++) acc = u128_add(acc, { s[i], 0 });
  uint64_t sum = gl_reduce128(acc.lo, acc.hi);
  #pragma unroll
  for (int i = 0; i < 12; i++) {
    uint64_t lo = s[i] * DIAG[i];
    uint64_t hi = __umul64hi(s[i], DIAG[i]);
    uint64_t lo2 = lo + sum;
    uint64_t hi2 = hi + (lo2 < lo);
    s[i] = gl_reduce128(lo2, hi2);
  }
}

__global__ void poseidon2_ref_kernel(uint64_t* __restrict__ states, uint64_t n, uint32_t rounds) {
  uint64_t idx = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x;
  if (idx >= n) return;
  uint64_t *base = states + idx * 12;
  uint64_t s[12];
  #pragma unroll
  for (int i = 0; i < 12; i++) s[i] = base[i];

  for (uint32_t c = 0; c < rounds; c++) {
    ext_linear(s);
    #pragma unroll
    for (int r = 0; r < 4; r++) {
      #pragma unroll
      for (int i = 0; i < 12; i++) s[i] = gl_exp7(gl_add(s[i], INITIAL_RC[r * 12 + i]));
      ext_linear(s);
    }
    for (int r = 0; r < 22; r++) {
      s[0] = gl_exp7(gl_add(s[0], INTERNAL_RC[r]));
      int_linear(s);
    }
    #pragma unroll
    for (int r = 0; r < 4; r++) {
      #pragma unroll
      for (int i = 0; i < 12; i++) s[i] = gl_exp7(gl_add(s[i], TERMINAL_RC[r * 12 + i]));
      ext_linear(s);
    }
  }
  #pragma unroll
  for (int i = 0; i < 12; i++) base[i] = s[i];
}

static double now_s(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (double)t.tv_sec + (double)t.tv_nsec * 1e-9;
}

int main(int argc, char **argv) {
  uint64_t n = argc > 1 ? strtoull(argv[1], 0, 0) : 262144;
  uint32_t rounds = argc > 2 ? (uint32_t)strtoul(argv[2], 0, 0) : 64;
  int samples = argc > 3 ? atoi(argv[3]) : 5;
  uint64_t len = n * 12, bytes = len * 8;

  uint64_t *in = (uint64_t *)malloc(bytes);
  uint64_t x = 0x9E3779B97F4A7C15ull;
  for (uint64_t i = 0; i < len; i++) {
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    in[i] = x % P;
  }

  uint64_t *hg = NULL, *dg = NULL;
  cudaMallocHost(&hg, bytes);
  cudaMalloc(&dg, bytes);
  int tpb = 256, grid = (int)((n + tpb - 1) / tpb);
  cudaEvent_t ev0, ev1;
  cudaEventCreate(&ev0);
  cudaEventCreate(&ev1);

  /* Warm-up */
  memcpy(hg, in, 12 * 8);
  cudaMemcpy(dg, hg, 12 * 8, cudaMemcpyHostToDevice);
  poseidon2_ref_kernel<<<1, 32>>>(dg, 1, 1);
  cudaDeviceSynchronize();

  double best_k = 1e30, best_e2e = 1e30;
  for (int s = 0; s < samples; s++) {
    memcpy(hg, in, bytes);
    double t0 = now_s();
    cudaMemcpy(dg, hg, bytes, cudaMemcpyHostToDevice);
    cudaEventRecord(ev0);
    poseidon2_ref_kernel<<<grid, tpb>>>(dg, n, rounds);
    cudaEventRecord(ev1);
    cudaMemcpy(hg, dg, bytes, cudaMemcpyDeviceToHost);
    cudaDeviceSynchronize();
    double e2e = now_s() - t0;
    float ms = 0.0f;
    cudaEventElapsedTime(&ms, ev0, ev1);
    if (e2e < best_e2e) best_e2e = e2e;
    if (ms * 1e-3 < best_k) best_k = ms * 1e-3;
  }

  uint64_t d = 0;
  for (uint64_t i = 0; i < len; i++) d ^= hg[i] * (i | 1);
  double perms = (double)n * (double)rounds;
  printf("  hand_cuda    kernel=%.3fms (%.2f Mperm/s, %.2f ns/perm)  e2e=%.3fms (%.2f Mperm/s) digest=%016llx\n",
         best_k * 1e3, perms / best_k * 1e-6, best_k / perms * 1e9,
         best_e2e * 1e3, perms / best_e2e * 1e-6, (unsigned long long)d);
  return 0;
}
