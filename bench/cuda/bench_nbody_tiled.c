/* Clever CUDA Tiled N-body benchmark driver (exact tiled, fast rsqrt untiled, fast tiled+rsqrt). */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef USE_CUDA_RT
#include "clever_cuda.h"
#endif

void accelTiledExact(uint8_t *out, uint64_t out_len, const uint8_t *p, uint64_t p_len);
void accelTiledFast(uint8_t *out, uint64_t out_len, const uint8_t *p, uint64_t p_len);
void accelFastRsqrt(uint8_t *out, uint64_t out_len, const uint8_t *p, uint64_t p_len);

static double now_s(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (double)t.tv_sec + (double)t.tv_nsec * 1e-9;
}

int main(int argc, char **argv) {
  uint64_t n = argc > 1 ? strtoull(argv[1], 0, 10) : 65536;
  int reps = argc > 2 ? atoi(argv[2]) : 5;
  const char *mode = argc > 3 ? argv[3] : "tiled_fast";
  void (*f)(uint8_t *, uint64_t, const uint8_t *, uint64_t) = accelTiledFast;
  if (strcmp(mode, "tiled_exact") == 0) f = accelTiledExact;
  else if (strcmp(mode, "rsqrt") == 0) f = accelFastRsqrt;
  else if (strcmp(mode, "tiled_fast") == 0) f = accelTiledFast;

#ifdef USE_CUDA_RT
  float *p = clv_cuda_alloc(16 * n);
  float *a = clv_cuda_alloc(12 * n);
  float *e = clv_cuda_alloc(12 * n);
#else
  float *p = malloc(16 * n), *a = malloc(12 * n), *e = malloc(12 * n);
#endif
  uint64_t s = 0x9E3779B97F4A7C15ull;
  for (uint64_t i = 0; i < 4 * n; i++) {
    s ^= s << 13; s ^= s >> 7; s ^= s << 17;
    p[i] = (float)((s >> 40) & 0xFFFFFF) / 16777216.0f * ((i & 3) == 3 ? 1.0f : 100.0f);
  }

  /* Warm-up & exact reference */
  accelTiledExact((uint8_t *)e, 3 * n, (uint8_t *)p, 4 * n);
  if (f != accelTiledExact) f((uint8_t *)a, 3 * n, (uint8_t *)p, 4 * n);
  else memcpy(a, e, 12 * n);

  double best_wall = 1e30, best_gpu = 1e30;
  for (int r = 0; r < reps; r++) {
#ifdef USE_CUDA_RT
    clv_cuda_reset_stats();
#endif
    double t0 = now_s();
    f((uint8_t *)a, 3 * n, (uint8_t *)p, 4 * n);
    double wall = now_s() - t0;
    if (wall < best_wall) best_wall = wall;
#ifdef USE_CUDA_RT
    clv_cuda_stats st;
    clv_cuda_get_stats(&st);
    if (st.gpu_s < best_gpu) best_gpu = st.gpu_s;
#else
    best_gpu = best_wall;
#endif
  }

  uint64_t h = 1469598103934665603ull, worst = 0;
  for (uint64_t i = 0; i < 3 * n; i++) {
    uint32_t b, c;
    memcpy(&b, &a[i], 4);
    memcpy(&c, &e[i], 4);
    h = (h ^ b) * 1099511628211ull;
    int64_t kb = (b >> 31) ? -(int64_t)(b & 0x7fffffffu) : (int64_t)b;
    int64_t kc = (c >> 31) ? -(int64_t)(c & 0x7fffffffu) : (int64_t)c;
    uint64_t dist = (uint64_t)(kb > kc ? kb - kc : kc - kb);
    if (dist > worst) worst = dist;
  }

  double pairs = (double)n * (double)n;
  double flops = 20.0 * pairs;
  printf("n=%llu mode=%s kernel=%.3fms (%.1f GFLOPS, %.2f pairs/ns) e2e=%.3fms checksum=%016llx max_ulp=%llu\n",
         (unsigned long long)n, mode, best_gpu * 1e3, flops / (best_gpu * 1e9),
         pairs / (best_gpu * 1e9), best_wall * 1e3,
         (unsigned long long)h, (unsigned long long)worst);
  return 0;
}
