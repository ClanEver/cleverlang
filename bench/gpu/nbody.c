/* Driver for bench/gpu/nbody.clv (bench/gpu/run.sh): N bodies on a deterministic
 * pseudo-random cloud, `accel` run REPS times after one warm-up; prints the best time per
 * call, pairs per nanosecond and a checksum of the accelerations' bits. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

void accel(uint8_t *out, uint64_t out_len, const uint8_t *p, uint64_t p_len);

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec + t.tv_nsec * 1e-9;
}

int main(int argc, char **argv) {
  uint64_t n = argc > 1 ? strtoull(argv[1], 0, 10) : 16384;
  int reps = argc > 2 ? atoi(argv[2]) : 5;
  float *p = malloc(16 * n), *a = malloc(12 * n);
  uint64_t s = 0x9E3779B97F4A7C15ull;
  for (uint64_t i = 0; i < 4 * n; i++) {
    s ^= s << 13; s ^= s >> 7; s ^= s << 17;
    p[i] = (float)((s >> 40) & 0xFFFFFF) / 16777216.0f * ((i & 3) == 3 ? 1.0f : 100.0f);
  }
  accel((uint8_t *)a, 3 * n, (uint8_t *)p, 4 * n);
  double best = 1e30;
  for (int r = 0; r < reps; r++) {
    double t0 = now();
    accel((uint8_t *)a, 3 * n, (uint8_t *)p, 4 * n);
    double t = now() - t0;
    if (t < best) best = t;
  }
  uint64_t h = 1469598103934665603ull;
  for (uint64_t i = 0; i < 3 * n; i++) {
    uint32_t b;
    memcpy(&b, &a[i], 4);
    h = (h ^ b) * 1099511628211ull;
  }
  printf("n=%llu best %.3f ms  %.2f pairs/ns  checksum %016llx\n", (unsigned long long)n,
         best * 1e3, (double)n * n / (best * 1e9), (unsigned long long)h);
  return 0;
}
