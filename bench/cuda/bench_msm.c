/* Clever CUDA vs CPU Vesta MSM bucket sums & 256-bit Pasta Fq Montgomery mul benchmark.
 * Linked with `clever cuda` output of tests/cases/gpu_msm.clvr, runtime/clever_cuda.c,
 * and runtime/clever_rt.c. */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "clever_cuda.h"
#include "clever_rt.h"

void bucketSums(uint8_t *out, uint64_t outLen, uint8_t *pts, uint64_t ptsLen, uint8_t *idx,
                uint64_t idxLen, uint8_t *off, uint64_t offLen);
void bucketSumsCpu(uint8_t *out, uint64_t outLen, uint8_t *pts, uint64_t ptsLen, uint8_t *idx,
                   uint64_t idxLen, uint8_t *off, uint64_t offLen);
void fqMulChainBatch(uint8_t *xs, uint64_t len, uint8_t *y, uint32_t n);
void fqMulChainBatchCpu(uint8_t *xs, uint64_t len, uint8_t *y, uint32_t n);

static double now_s(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (double)t.tv_sec + (double)t.tv_nsec * 1e-9;
}

static uint64_t rng = 0x243F6A8885A308D3ull;
static uint64_t next_u64(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

int main(int argc, char **argv) {
  if (argc < 8) {
    fprintf(stderr, "usage: bench_msm POINTS.bin N WINDOWS BUCKETS FQELEMS FQROUNDS SAMPLES\n");
    return 2;
  }
  uint64_t n = strtoull(argv[2], 0, 0), W = strtoull(argv[3], 0, 0), B = strtoull(argv[4], 0, 0);
  uint64_t fe = strtoull(argv[5], 0, 0);
  uint32_t fr = (uint32_t)strtoul(argv[6], 0, 0);
  int samples = atoi(argv[7]);

  uint64_t *pts = clv_cuda_alloc(n * 64);
  FILE *f = fopen(argv[1], "rb");
  if (!f || fread(pts, 64, n, f) != n) {
    fprintf(stderr, "cannot read %llu points from %s\n", (unsigned long long)n, argv[1]);
    return 2;
  }
  fclose(f);

  uint64_t nb = W * B;
  uint64_t *cnt = calloc(nb + 1, 8), *dig = malloc(n * W * 8);
  for (uint64_t w = 0; w < W; w++)
    for (uint64_t i = 0; i < n; i++) {
      uint64_t b = w * B + next_u64() % B;
      dig[w * n + i] = b;
      cnt[b + 1]++;
    }
  uint64_t *off = clv_cuda_alloc((nb + 1) * 8);
  uint64_t *idx = clv_cuda_alloc(n * W * 8);
  off[0] = 0;
  for (uint64_t b = 0; b < nb; b++) off[b + 1] = off[b] + cnt[b + 1];
  uint64_t *pos = malloc(nb * 8);
  memcpy(pos, off, nb * 8);
  for (uint64_t w = 0; w < W; w++)
    for (uint64_t i = 0; i < n; i++) idx[pos[dig[w * n + i]]++] = i;

  uint64_t *og = clv_cuda_alloc(nb * 96);
  uint64_t *oc = malloc(nb * 96);

  /* Fq 256-bit Montgomery multiplication chains */
  uint64_t *xin = malloc(fe * 32);
  uint64_t *xg = clv_cuda_alloc(fe * 32);
  uint64_t *xc = malloc(fe * 32);
  for (uint64_t i = 0; i < fe * 4; i++) xin[i] = next_u64() >> ((i % 4 == 3) ? 3 : 0);
  uint64_t y[4] = { 0x1234567890ABCDEFull, 0x0FEDCBA987654321ull,
                    0x1111111111111111ull, 0x0123456789ABCDEFull };

  /* Warm-up */
  bucketSums((uint8_t *)og, 12, (uint8_t *)pts, n * 8, (uint8_t *)idx, n * W, (uint8_t *)off, nb + 1);
  bucketSumsCpu((uint8_t *)oc, 12, (uint8_t *)pts, n * 8, (uint8_t *)idx, n * W, (uint8_t *)off, nb + 1);
  if (memcmp(og, oc, 96) != 0) { fprintf(stderr, "MISMATCH bucketSums warmup\n"); return 1; }
  memcpy(xg, xin, 32); fqMulChainBatch((uint8_t *)xg, 4, (uint8_t *)y, 1);
  memcpy(xc, xin, 32); fqMulChainBatchCpu((uint8_t *)xc, 4, (uint8_t *)y, 1);
  if (memcmp(xg, xc, 32) != 0) { fprintf(stderr, "MISMATCH fqMul warmup\n"); return 1; }

  double best_bk_k = 1e30, best_bk_e2e = 1e30;
  double best_fq_k = 1e30, best_fq_e2e = 1e30;
  for (int s = 0; s < samples; s++) {
    clv_cuda_reset_stats();
    double t0 = now_s();
    bucketSums((uint8_t *)og, nb * 12, (uint8_t *)pts, n * 8, (uint8_t *)idx, n * W, (uint8_t *)off, nb + 1);
    double e2e = now_s() - t0;
    clv_cuda_stats st;
    clv_cuda_get_stats(&st);
    if (e2e < best_bk_e2e) best_bk_e2e = e2e;
    if (st.gpu_s < best_bk_k) best_bk_k = st.gpu_s;

    memcpy(xg, xin, fe * 32);
    clv_cuda_reset_stats();
    t0 = now_s();
    fqMulChainBatch((uint8_t *)xg, fe * 4, (uint8_t *)y, fr);
    e2e = now_s() - t0;
    clv_cuda_get_stats(&st);
    if (e2e < best_fq_e2e) best_fq_e2e = e2e;
    if (st.gpu_s < best_fq_k) best_fq_k = st.gpu_s;
  }

  /* Verify exact GPU == CPU match */
  double t0 = now_s();
  bucketSumsCpu((uint8_t *)oc, nb * 12, (uint8_t *)pts, n * 8, (uint8_t *)idx, n * W, (uint8_t *)off, nb + 1);
  double cpu_bk = now_s() - t0;
  if (memcmp(og, oc, nb * 96) != 0) { fprintf(stderr, "MISMATCH bucketSums GPU vs CPU\n"); return 1; }

  uint64_t vfe = fe < 32768 ? fe : 32768;
  memcpy(xc, xin, vfe * 32);
  t0 = now_s();
  fqMulChainBatchCpu((uint8_t *)xc, vfe * 4, (uint8_t *)y, fr);
  double cpu_fq = now_s() - t0;
  if (memcmp(xg, xc, vfe * 32) != 0) { fprintf(stderr, "MISMATCH fqMul GPU vs CPU\n"); return 1; }

  uint64_t fq_d = 0;
  for (uint64_t i = 0; i < fe * 4; i++) fq_d ^= xg[i] * (i | 1);

  double adds = (double)n * (double)W;
  double muls = (double)fe * (double)fr;
  double cmuls = (double)vfe * (double)fr;
  printf("points=%llu windows=%llu buckets=%llu (%.2fM ec_adds) | fq=%llux%u (%.2fM muls) digest=%016llx\n",
         (unsigned long long)n, (unsigned long long)W, (unsigned long long)B, adds * 1e-6,
         (unsigned long long)fe, fr, muls * 1e-6, (unsigned long long)fq_d);
  printf("  msm_buckets  clever_cuda  kernel=%.3fms (%.2f Madd/s, %.2f ns/add)  e2e=%.3fms\n",
         best_bk_k * 1e3, adds / best_bk_k * 1e-6, best_bk_k / adds * 1e9, best_bk_e2e * 1e3);
  printf("  msm_buckets  clever_cpu   (%u threads) %.3fms (%.2f Madd/s, %.2f ns/add)\n",
         clv_rt_threads(), cpu_bk * 1e3, adds / cpu_bk * 1e-6, cpu_bk / adds * 1e9);
  printf("  fq_mul_256   clever_cuda  kernel=%.3fms (%.2f Mmul/s, %.2f ns/mul)  e2e=%.3fms\n",
         best_fq_k * 1e3, muls / best_fq_k * 1e-6, best_fq_k / muls * 1e9, best_fq_e2e * 1e3);
  printf("  fq_mul_256   clever_cpu   (%u threads, %llux%u) %.3fms (%.2f Mmul/s, %.2f ns/mul)\n",
         clv_rt_threads(), (unsigned long long)vfe, fr,
         cpu_fq * 1e3, cmuls / cpu_fq * 1e-6, cpu_fq / cmuls * 1e9);
  return 0;
}
