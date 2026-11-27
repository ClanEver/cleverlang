/* Driver for bench/gpu/nbody.clvr (bench/gpu/run.sh): N bodies on a deterministic
 * pseudo-random cloud, `accel` (exact F32) or, with a third argument `fast`, `accelFast`
 * (FastF32) run REPS times after one warm-up; prints the best time per call, pairs per
 * nanosecond, a checksum of the accelerations' bits and their largest distance in ulps
 * from the exact `accel`. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

void accel(uint8_t *out, uint64_t out_len, const uint8_t *p, uint64_t p_len);
void accelFast(uint8_t *out, uint64_t out_len, const uint8_t *p, uint64_t p_len);

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec + t.tv_nsec * 1e-9;
}

int main(int argc, char **argv) {
  uint64_t n = argc > 1 ? strtoull(argv[1], 0, 10) : 16384;
  int reps = argc > 2 ? atoi(argv[2]) : 5;
  int fast = argc > 3 && strcmp(argv[3], "fast") == 0;
  void (*f)(uint8_t *, uint64_t, const uint8_t *, uint64_t) = fast ? accelFast : accel;
  float *p = malloc(16 * n), *a = malloc(12 * n), *e = malloc(12 * n);
  uint64_t s = 0x9E3779B97F4A7C15ull;
  for (uint64_t i = 0; i < 4 * n; i++) {
    s ^= s << 13; s ^= s >> 7; s ^= s << 17;
    p[i] = (float)((s >> 40) & 0xFFFFFF) / 16777216.0f * ((i & 3) == 3 ? 1.0f : 100.0f);
  }
  accel((uint8_t *)e, 3 * n, (uint8_t *)p, 4 * n);
  f((uint8_t *)a, 3 * n, (uint8_t *)p, 4 * n);
  double best = 1e30;
  for (int r = 0; r < reps; r++) {
    double t0 = now();
    f((uint8_t *)a, 3 * n, (uint8_t *)p, 4 * n);
    double t = now() - t0;
    if (t < best) best = t;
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
  printf("n=%llu best %.3f ms  %.2f pairs/ns  checksum %016llx  max %llu ulps from exact\n",
         (unsigned long long)n, best * 1e3, (double)n * n / (best * 1e9), (unsigned long long)h,
         (unsigned long long)worst);
  return 0;
}
