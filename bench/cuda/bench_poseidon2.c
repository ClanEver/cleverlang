/* Clever CUDA vs CPU Poseidon2 Goldilocks-12 batch benchmark driver.
 * Linked with `clever cuda` output of tests/cases/gpu_poseidon2.clvr (or p2lazy.clvr),
 * runtime/clever_cuda.c, and runtime/clever_rt.c. */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "clever_cuda.h"
#include "clever_rt.h"

void permChainBatch(uint8_t *states, uint64_t len, uint32_t rounds);
void permChainBatchCpu(uint8_t *states, uint64_t len, uint32_t rounds);

static const uint64_t P = 0xFFFFFFFF00000001ull;

static double now_s(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (double)t.tv_sec + (double)t.tv_nsec * 1e-9;
}

int main(int argc, char **argv) {
  uint64_t n = argc > 1 ? strtoull(argv[1], 0, 0) : 262144;
  uint32_t rounds = argc > 2 ? (uint32_t)strtoul(argv[2], 0, 0) : 64;
  int samples = argc > 3 ? atoi(argv[3]) : 5;
  int run_cpu = argc > 4 ? atoi(argv[4]) : 1;

  uint64_t len = n * 12, bytes = len * 8;
  uint64_t *in = malloc(bytes);
  uint64_t x = 0x9E3779B97F4A7C15ull;
  for (uint64_t i = 0; i < len; i++) {
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    in[i] = x % P;
  }

  uint64_t *g = clv_cuda_alloc(bytes);
  uint64_t *c = malloc(bytes);

  /* Warm-up (compiles kernel + starts CPU thread pool) */
  memcpy(g, in, 12 * 8); permChainBatch((uint8_t *)g, 12, 1);
  memcpy(c, in, 12 * 8); permChainBatchCpu((uint8_t *)c, 12, 1);
  if (memcmp(g, c, 12 * 8) != 0) {
    fprintf(stderr, "MISMATCH on warm-up GPU vs CPU\n");
    return 1;
  }

  double best_gpu_k = 1e30, best_gpu_e2e = 1e30;
  for (int s = 0; s < samples; s++) {
    memcpy(g, in, bytes);
    clv_cuda_reset_stats();
    double t0 = now_s();
    permChainBatch((uint8_t *)g, len, rounds);
    double e2e = now_s() - t0;
    clv_cuda_stats st;
    clv_cuda_get_stats(&st);
    if (e2e < best_gpu_e2e) best_gpu_e2e = e2e;
    if (st.gpu_s < best_gpu_k) best_gpu_k = st.gpu_s;
  }

  uint64_t d = 0;
  for (uint64_t i = 0; i < len; i++) d ^= g[i] * (i | 1);

  double perms = (double)n * (double)rounds;
  printf("states=%llu rounds=%u total_perms=%.2fM digest=%016llx\n",
         (unsigned long long)n, rounds, perms * 1e-6, (unsigned long long)d);
  printf("  clever_cuda  kernel=%.3fms (%.2f Mperm/s, %.2f ns/perm)  e2e=%.3fms (%.2f Mperm/s)\n",
         best_gpu_k * 1e3, perms / best_gpu_k * 1e-6, best_gpu_k / perms * 1e9,
         best_gpu_e2e * 1e3, perms / best_gpu_e2e * 1e-6);

  if (run_cpu) {
    /* Run CPU on a slice if huge, or full batch to verify bit-identical digest! */
    uint64_t cn = n > 65536 ? 65536 : n;
    uint32_t cr = rounds > 8 ? 8 : rounds;
    /* Verify exact match on first min(n, 4096) states at full rounds first */
    uint64_t vn = n < 4096 ? n : 4096;
    memcpy(c, in, vn * 12 * 8);
    permChainBatchCpu((uint8_t *)c, vn * 12, rounds);
    if (memcmp(g, c, vn * 12 * 8) != 0) {
      fprintf(stderr, "MISMATCH between GPU and CPU on first %llu states!\n", (unsigned long long)vn);
      return 1;
    }
    memcpy(c, in, cn * 12 * 8);
    double t0 = now_s();
    permChainBatchCpu((uint8_t *)c, cn * 12, cr);
    double dt = now_s() - t0;
    double cperms = (double)cn * (double)cr;
    printf("  clever_cpu   (%u threads, %llux%u) %.3fms (%.2f Mperm/s, %.2f ns/perm)\n",
           clv_rt_threads(), (unsigned long long)cn, cr,
           dt * 1e3, cperms / dt * 1e-6, dt / cperms * 1e9);
  }
  return 0;
}
