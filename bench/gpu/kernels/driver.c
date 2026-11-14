/* GPU vs CPU benchmark driver (bench/gpu/kernels/run.sh, SPEC-v3 §5). Linked with one
 * `clever metal` output that exports
 *   void permChainBatch(uint8_t *states, uint64_t len, uint32_t rounds)     par(gpu) for
 *   void permChainBatchCpu(uint8_t *states, uint64_t len, uint32_t rounds)  par for
 * and with runtime/clever_metal.m and runtime/clever_rt.c.
 *
 *   bench STATES ROUNDS SAMPLES
 *
 * Each sample runs the three variants in a rotating order on the same canonical input:
 * GPU, CPU on CLEVER_THREADS threads (the `par for`; the thread count is fixed by the
 * environment for the whole process, so run.sh runs the process once per thread count),
 * and checks that every variant produced the same states. Prints per variant the best and
 * median ns per permutation. The GPU time includes wrapping the (page-aligned, shared)
 * buffer, the launch and waiting for completion; the kernel compile happens in a warm-up
 * call before the first sample. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "clever_metal.h"
#include "clever_rt.h"

void permChainBatch(uint8_t *states, uint64_t len, uint32_t rounds);
void permChainBatchCpu(uint8_t *states, uint64_t len, uint32_t rounds);

static const uint64_t P = 0xFFFFFFFF00000001ull;

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC_RAW, &t);
  return (double)t.tv_sec + (double)t.tv_nsec * 1e-9;
}

static int cmp(const void *a, const void *b) {
  double x = *(const double *)a, y = *(const double *)b;
  return x < y ? -1 : x > y;
}

int main(int argc, char **argv) {
  uint64_t n = argc > 1 ? strtoull(argv[1], 0, 0) : (1u << 16);
  uint32_t rounds = argc > 2 ? (uint32_t)strtoul(argv[2], 0, 0) : 4;
  int samples = argc > 3 ? atoi(argv[3]) : 9;
  uint64_t len = n * 12, bytes = len * 8;
  uint64_t *in = malloc(bytes);
  uint64_t x = 0x9E3779B97F4A7C15ull;
  for (uint64_t i = 0; i < len; i++) { x ^= x << 13; x ^= x >> 7; x ^= x << 17; in[i] = x % P; }
  uint64_t *g = clv_metal_alloc(bytes), *c = clv_metal_alloc(bytes);
  /* warm-up: compiles the kernel, starts the thread pool */
  memcpy(g, in, bytes); permChainBatch((uint8_t *)g, 12, 1);
  memcpy(c, in, bytes); permChainBatchCpu((uint8_t *)c, 12, 1);
  double tg[256], tc[256];
  if (samples > 256) samples = 256;
  for (int s = 0; s < samples; s++) {
    memcpy(g, in, bytes); memcpy(c, in, bytes);
    for (int k = 0; k < 2; k++) {
      int which = (s + k) & 1;
      double t0 = now();
      if (which == 0) permChainBatch((uint8_t *)g, len, rounds);
      else permChainBatchCpu((uint8_t *)c, len, rounds);
      double dt = now() - t0;
      if (which == 0) tg[s] = dt; else tc[s] = dt;
    }
    if (memcmp(g, c, bytes) != 0) { fprintf(stderr, "MISMATCH between GPU and CPU\n"); return 1; }
  }
  /* the first state is [0..11]'s chain only when the input is; print a digest instead */
  uint64_t d = 0;
  for (uint64_t i = 0; i < len; i++) d ^= g[i] * (i | 1);
  qsort(tg, samples, sizeof(double), cmp);
  qsort(tc, samples, sizeof(double), cmp);
  double perms = (double)n * rounds;
  printf("states=%llu rounds=%u threads=%u digest=%016llx\n", (unsigned long long)n, rounds,
         clv_rt_threads(), (unsigned long long)d);
  printf("  gpu  best %8.2f ns/perm  median %8.2f ns/perm  (%.1f Mperm/s)\n",
         tg[0] / perms * 1e9, tg[samples / 2] / perms * 1e9, perms / tg[samples / 2] * 1e-6);
  printf("  cpu  best %8.2f ns/perm  median %8.2f ns/perm  (%.1f Mperm/s)\n",
         tc[0] / perms * 1e9, tc[samples / 2] / perms * 1e9, perms / tc[samples / 2] * 1e-6);
  return 0;
}
