/* Hand-written CUDA C++ 256-bit Pasta Fq Montgomery multiplication baseline matching
 * tests/cases/gpu_msm.clvr `fqMulChainBatch` bit-for-bit. Compiled with `nvcc -O3`. */
#include <cuda_runtime.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static constexpr uint64_t Q0 = 0x8C46EB2100000001ull;
static constexpr uint64_t Q1 = 0x224698FC0994A8DDull;
static constexpr uint64_t Q2 = 0x0000000000000000ull;
static constexpr uint64_t Q3 = 0x4000000000000000ull;
static constexpr uint64_t PINV = 0x8C46EB20FFFFFFFFull; /* -Q0^{-1} mod 2^64 */

__device__ __forceinline__ void mac(uint64_t a, uint64_t b, uint64_t c, uint64_t d,
                                    uint64_t &lo, uint64_t &hi) {
  uint64_t p_lo = a * b;
  uint64_t p_hi = __umul64hi(a, b);
  uint64_t s1 = p_lo + c;
  uint64_t c1 = s1 < p_lo;
  uint64_t s2 = s1 + d;
  uint64_t c2 = s2 < s1;
  lo = s2;
  hi = p_hi + c1 + c2;
}

__device__ __forceinline__ void fq_mul(const uint64_t a[4], const uint64_t b[4], uint64_t out[4]) {
  uint64_t r0 = 0, r1 = 0, r2 = 0, r3 = 0;
  #pragma unroll
  for (int i = 0; i < 4; i++) {
    uint64_t ai = a[i], c = 0, r4;
    mac(ai, b[0], r0, 0, r0, c);
    mac(ai, b[1], r1, c, r1, c);
    mac(ai, b[2], r2, c, r2, c);
    mac(ai, b[3], r3, c, r3, r4);

    uint64_t k = r0 * PINV;
    uint64_t dummy;
    mac(k, Q0, r0, 0, dummy, c);
    mac(k, Q1, r1, c, r0, c);
    mac(k, Q2, r2, c, r1, c);
    mac(k, Q3, r3, c, r2, c);
    r3 = r4 + c;
  }
  /* Final conditional subtraction of Q */
  uint64_t d0 = r0 - Q0; uint64_t b0 = r0 < Q0;
  uint64_t t1 = r1 - Q1; uint64_t b1a = r1 < Q1; uint64_t d1 = t1 - b0; uint64_t b1 = b1a | (t1 < b0);
  uint64_t d2 = r2 - b1; uint64_t b2 = r2 < b1;
  uint64_t t3 = r3 - Q3; uint64_t b3a = r3 < Q3; uint64_t d3 = t3 - b2; uint64_t b3 = b3a | (t3 < b2);
  if (b3 == 0) {
    out[0] = d0; out[1] = d1; out[2] = d2; out[3] = d3;
  } else {
    out[0] = r0; out[1] = r1; out[2] = r2; out[3] = r3;
  }
}

__global__ void fq_mul_chain_ref(uint64_t* __restrict__ xs, uint64_t n,
                                 const uint64_t* __restrict__ y_in, uint32_t rounds) {
  uint64_t i = (uint64_t)blockIdx.x * blockDim.x + threadIdx.x;
  if (i >= n) return;
  uint64_t a[4] = { xs[4*i], xs[4*i+1], xs[4*i+2], xs[4*i+3] };
  uint64_t b[4] = { y_in[0], y_in[1], y_in[2], y_in[3] };
  for (uint32_t r = 0; r < rounds; r++) {
    uint64_t t[4];
    fq_mul(a, b, t);
    a[0] = t[0]; a[1] = t[1]; a[2] = t[2]; a[3] = t[3];
  }
  xs[4*i] = a[0]; xs[4*i+1] = a[1]; xs[4*i+2] = a[2]; xs[4*i+3] = a[3];
}

static double now_s(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (double)t.tv_sec + (double)t.tv_nsec * 1e-9;
}

static uint64_t rng = 0x243F6A8885A308D3ull;
static uint64_t next_u64(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

int main(int argc, char **argv) {
  /* Advance rng past the exact same bucket-sort calls if N/W are given, so digest matches bench_msm! */
  uint64_t skip_n = argc > 1 ? strtoull(argv[1], 0, 0) : 0;
  uint64_t skip_w = argc > 2 ? strtoull(argv[2], 0, 0) : 0;
  uint64_t fe = argc > 3 ? strtoull(argv[3], 0, 0) : 1048576;
  uint32_t fr = argc > 4 ? (uint32_t)strtoul(argv[4], 0, 0) : 256;
  int samples = argc > 5 ? atoi(argv[5]) : 5;

  for (uint64_t i = 0; i < skip_n * skip_w; i++) (void)next_u64();

  uint64_t bytes = fe * 32;
  uint64_t *xin = (uint64_t *)malloc(bytes);
  for (uint64_t i = 0; i < fe * 4; i++) xin[i] = next_u64() >> ((i % 4 == 3) ? 3 : 0);
  uint64_t hy[4] = { 0x1234567890ABCDEFull, 0x0FEDCBA987654321ull,
                     0x1111111111111111ull, 0x0123456789ABCDEFull };

  uint64_t *hx = NULL, *dx = NULL, *dy = NULL;
  cudaMallocHost(&hx, bytes);
  cudaMalloc(&dx, bytes);
  cudaMalloc(&dy, 32);
  cudaMemcpy(dy, hy, 32, cudaMemcpyHostToDevice);

  int tpb = 256, grid = (int)((fe + tpb - 1) / tpb);
  cudaEvent_t ev0, ev1;
  cudaEventCreate(&ev0);
  cudaEventCreate(&ev1);

  /* Warm-up */
  memcpy(hx, xin, 32);
  cudaMemcpy(dx, hx, 32, cudaMemcpyHostToDevice);
  fq_mul_chain_ref<<<1, 32>>>(dx, 1, dy, 1);
  cudaDeviceSynchronize();

  double best_k = 1e30, best_e2e = 1e30;
  for (int s = 0; s < samples; s++) {
    memcpy(hx, xin, bytes);
    double t0 = now_s();
    cudaMemcpy(dx, hx, bytes, cudaMemcpyHostToDevice);
    cudaEventRecord(ev0);
    fq_mul_chain_ref<<<grid, tpb>>>(dx, fe, dy, fr);
    cudaEventRecord(ev1);
    cudaMemcpy(hx, dx, bytes, cudaMemcpyDeviceToHost);
    cudaDeviceSynchronize();
    double e2e = now_s() - t0;
    float ms = 0.0f;
    cudaEventElapsedTime(&ms, ev0, ev1);
    if (e2e < best_e2e) best_e2e = e2e;
    if (ms * 1e-3 < best_k) best_k = ms * 1e-3;
  }

  uint64_t fq_d = 0;
  for (uint64_t i = 0; i < fe * 4; i++) fq_d ^= hx[i] * (i | 1);
  double muls = (double)fe * (double)fr;
  printf("  fq_mul_256   hand_cuda    kernel=%.3fms (%.2f Mmul/s, %.2f ns/mul)  e2e=%.3fms  digest=%016llx\n",
         best_k * 1e3, muls / best_k * 1e-6, best_k / muls * 1e9,
         best_e2e * 1e3, (unsigned long long)fq_d);
  return 0;
}
