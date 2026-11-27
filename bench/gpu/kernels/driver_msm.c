/* GPU vs CPU benchmark driver for tests/cases/gpu_msm.clvr (bench/gpu/kernels/run_msm.sh,
 * SPEC-v3 §5): the bucket sums of a Vesta MSM and chains of Pasta Fq products.
 *
 *   bench_msm POINTS.bin N WINDOWS BUCKETS FQELEMS FQROUNDS SAMPLES
 *
 * Buckets: every point lands in one bucket of each of WINDOWS windows (a pseudo-random
 * digit per point and window, as for random scalars), so there are WINDOWS * BUCKETS
 * buckets and N * WINDOWS additions; one GPU thread (or one `par for` index) per bucket.
 * Each sample runs the GPU and the CPU (`par for`, CLEVER_THREADS threads) variants in a
 * rotating order and checks that they agree. Prints best and median times. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "clever_metal.h"
#include "clever_rt.h"

void bucketSums(uint8_t *out, uint64_t outLen, uint8_t *pts, uint64_t ptsLen, uint8_t *idx,
                uint64_t idxLen, uint8_t *off, uint64_t offLen);
void bucketSumsCpu(uint8_t *out, uint64_t outLen, uint8_t *pts, uint64_t ptsLen, uint8_t *idx,
                   uint64_t idxLen, uint8_t *off, uint64_t offLen);
void fqMulChainBatch(uint8_t *xs, uint64_t len, uint8_t *y, uint32_t n);
void fqMulChainBatchCpu(uint8_t *xs, uint64_t len, uint8_t *y, uint32_t n);

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC_RAW, &t);
  return (double)t.tv_sec + (double)t.tv_nsec * 1e-9;
}
static int cmp(const void *a, const void *b) {
  double x = *(const double *)a, y = *(const double *)b;
  return x < y ? -1 : x > y;
}
static uint64_t rng = 0x243F6A8885A308D3ull;
static uint64_t next(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

int main(int argc, char **argv) {
  if (argc < 8) { fprintf(stderr, "usage: bench_msm POINTS.bin N WINDOWS BUCKETS FQELEMS FQROUNDS SAMPLES\n"); return 2; }
  uint64_t n = strtoull(argv[2], 0, 0), W = strtoull(argv[3], 0, 0), B = strtoull(argv[4], 0, 0);
  uint64_t fe = strtoull(argv[5], 0, 0);
  uint32_t fr = (uint32_t)strtoul(argv[6], 0, 0);
  int samples = atoi(argv[7]);
  if (samples > 64) samples = 64;
  uint64_t *pts = malloc(n * 64);
  FILE *f = fopen(argv[1], "rb");
  if (!f || fread(pts, 64, n, f) != n) { fprintf(stderr, "cannot read %llu points\n", (unsigned long long)n); return 2; }
  fclose(f);
  /* counting sort of (window, digit) per point into bucket lists */
  uint64_t nb = W * B, *cnt = calloc(nb + 1, 8), *dig = malloc(n * W * 8);
  for (uint64_t w = 0; w < W; w++)
    for (uint64_t i = 0; i < n; i++) { uint64_t b = w * B + next() % B; dig[w * n + i] = b; cnt[b + 1]++; }
  uint64_t *off = malloc((nb + 1) * 8), *idx = malloc(n * W * 8);
  off[0] = 0;
  for (uint64_t b = 0; b < nb; b++) off[b + 1] = off[b] + cnt[b + 1];
  uint64_t *pos = malloc(nb * 8);
  memcpy(pos, off, nb * 8);
  for (uint64_t w = 0; w < W; w++)
    for (uint64_t i = 0; i < n; i++) idx[pos[dig[w * n + i]]++] = i;
  uint64_t *og = clv_metal_alloc(nb * 96), *oc = clv_metal_alloc(nb * 96);
  /* Fq chains: canonical elements (below 2^254 < q) */
  uint64_t *xin = malloc(fe * 32), *xg = clv_metal_alloc(fe * 32), *xc = clv_metal_alloc(fe * 32);
  for (uint64_t i = 0; i < fe * 4; i++) xin[i] = next() >> ((i % 4 == 3) ? 3 : 0);
  uint64_t y[4] = { 0x1234567890ABCDEFull, 0x0FEDCBA987654321ull, 0x1111111111111111ull, 0x0123456789ABCDEFull };
  /* warm-up: kernel compile, thread pool */
  bucketSums((uint8_t *)og, 12, (uint8_t *)pts, n * 8, (uint8_t *)idx, n * W, (uint8_t *)off, nb + 1);
  bucketSumsCpu((uint8_t *)oc, 12, (uint8_t *)pts, n * 8, (uint8_t *)idx, n * W, (uint8_t *)off, nb + 1);
  memcpy(xg, xin, 32); fqMulChainBatch((uint8_t *)xg, 4, (uint8_t *)y, 1);
  memcpy(xc, xin, 32); fqMulChainBatchCpu((uint8_t *)xc, 4, (uint8_t *)y, 1);
  double t[4][64];
  for (int s = 0; s < samples; s++) {
    memcpy(xg, xin, fe * 32); memcpy(xc, xin, fe * 32);
    for (int k = 0; k < 4; k++) {
      int which = (s + k) % 4;
      double t0 = now();
      switch (which) {
      case 0: bucketSums((uint8_t *)og, nb * 12, (uint8_t *)pts, n * 8, (uint8_t *)idx, n * W, (uint8_t *)off, nb + 1); break;
      case 1: bucketSumsCpu((uint8_t *)oc, nb * 12, (uint8_t *)pts, n * 8, (uint8_t *)idx, n * W, (uint8_t *)off, nb + 1); break;
      case 2: fqMulChainBatch((uint8_t *)xg, fe * 4, (uint8_t *)y, fr); break;
      case 3: fqMulChainBatchCpu((uint8_t *)xc, fe * 4, (uint8_t *)y, fr); break;
      }
      t[which][s] = now() - t0;
    }
    if (memcmp(og, oc, nb * 96) != 0) { fprintf(stderr, "MISMATCH bucket sums GPU vs CPU\n"); return 1; }
    if (memcmp(xg, xc, fe * 32) != 0) { fprintf(stderr, "MISMATCH Fq chains GPU vs CPU\n"); return 1; }
  }
  for (int k = 0; k < 4; k++) qsort(t[k], samples, sizeof(double), cmp);
  double adds = (double)n * W, muls = (double)fe * fr;
  printf("points=%llu windows=%llu buckets=%llu (%llu threads of work) fq=%llux%u threads=%u\n",
         (unsigned long long)n, (unsigned long long)W, (unsigned long long)B,
         (unsigned long long)nb, (unsigned long long)fe, fr, clv_rt_threads());
  printf("  bucket sums gpu  best %8.2f ms  median %8.2f ms  (%.1f ns/add)\n", t[0][0] * 1e3, t[0][samples / 2] * 1e3, t[0][samples / 2] / adds * 1e9);
  printf("  bucket sums cpu  best %8.2f ms  median %8.2f ms  (%.1f ns/add)\n", t[1][0] * 1e3, t[1][samples / 2] * 1e3, t[1][samples / 2] / adds * 1e9);
  printf("  fq mul     gpu   best %8.2f ms  median %8.2f ms  (%.2f ns/mul)\n", t[2][0] * 1e3, t[2][samples / 2] * 1e3, t[2][samples / 2] / muls * 1e9);
  printf("  fq mul     cpu   best %8.2f ms  median %8.2f ms  (%.2f ns/mul)\n", t[3][0] * 1e3, t[3][samples / 2] * 1e3, t[3][samples / 2] / muls * 1e9);
  return 0;
}
