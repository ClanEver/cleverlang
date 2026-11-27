/* Reductions at scale (SPEC-v3 §5.4, §5.9 "2^24 elements"), host only: links the
 * `clever metal` output of tests/cases/gpu_reduce.clvr. Checks maxGpu / maxCpu / sumGpu /
 * linGpu / linGpu1 on N elements against C models of the fixed tree (linGpu's combine
 * 3a + b is not associative, so only the exact tree matches), then times maxGpu against
 * maxCpu.
 *   bench_reduce N SAMPLES */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "clever_metal.h"
#include "clever_rt.h"

uint64_t maxGpu(const uint8_t *xs, uint64_t n);
uint64_t maxCpu(const uint8_t *xs, uint64_t n);
uint64_t sumGpu(const uint8_t *xs, uint64_t n);
uint64_t linGpu(const uint8_t *xs, uint64_t n);
uint64_t linGpu1(const uint8_t *xs, uint64_t n);

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC_RAW, &t);
  return (double)t.tv_sec + (double)t.tv_nsec * 1e-9;
}
static int cmp(const void *a, const void *b) {
  double x = *(const double *)a, y = *(const double *)b;
  return x < y ? -1 : x > y;
}

/* the tree of SPEC-v3 §5.4 for combine(a, b) = 3a + b, empty 0, grain G */
static uint64_t lin_tree(const uint64_t *x, uint64_t n, uint64_t G) {
  uint64_t m = (n + G - 1) / G, *r = malloc((m ? m : 1) * 8);
  for (uint64_t k = 0; k < m; k++) {
    uint64_t acc = 0;
    for (uint64_t i = k * G; i < n && i < (k + 1) * G; i++) acc = acc * 3 + x[i];
    r[k] = acc;
  }
  if (m == 0) { free(r); return 0; }
  while (m > 1) {
    uint64_t j = 0;
    for (uint64_t i = 0; i + 1 < m; i += 2) r[j++] = r[i] * 3 + r[i + 1];
    if (m % 2) r[j++] = r[m - 1];
    m = j;
  }
  uint64_t v = r[0];
  free(r);
  return v;
}

int main(int argc, char **argv) {
  uint64_t n = argc > 1 ? strtoull(argv[1], 0, 0) : (1u << 24);
  int samples = argc > 2 ? atoi(argv[2]) : 9;
  if (samples > 64) samples = 64;
  uint64_t *x = clv_metal_alloc(n * 8), s = 0x2545F4914F6CDD1Dull, mx = 0, sum = 0;
  for (uint64_t i = 0; i < n; i++) {
    s ^= s << 13; s ^= s >> 7; s ^= s << 17;
    x[i] = s;
    if (s > mx) mx = s;
    sum += s * s;
  }
  int bad = 0;
  uint64_t a = maxGpu((uint8_t *)x, n), b = maxCpu((uint8_t *)x, n), c = sumGpu((uint8_t *)x, n),
           d = linGpu((uint8_t *)x, n), e = lin_tree(x, n, 1024);
  if (a != mx || b != mx) { printf("FAIL max: gpu %llu cpu %llu want %llu\n", (unsigned long long)a, (unsigned long long)b, (unsigned long long)mx); bad = 1; }
  if (c != sum) { printf("FAIL sum\n"); bad = 1; }
  if (d != e) { printf("FAIL lin tree: gpu %llu want %llu\n", (unsigned long long)d, (unsigned long long)e); bad = 1; }
  /* grain 1: blocks of 1,024 grains per GPU thread, then the host levels (SPEC-v3 §5.4) */
  uint64_t d1 = linGpu1((uint8_t *)x, n), e1 = lin_tree(x, n, 1);
  if (d1 != e1) { printf("FAIL lin tree, grain 1: gpu %llu want %llu\n", (unsigned long long)d1, (unsigned long long)e1); bad = 1; }
  if (!bad) printf("n=%llu: maxGpu, maxCpu, sumGpu, linGpu and linGpu1 equal the C models\n", (unsigned long long)n);
  double tg[64], tc[64];
  for (int k = 0; k < samples; k++) {
    for (int j = 0; j < 2; j++) {
      double t0 = now();
      uint64_t v = ((k + j) & 1) ? maxCpu((uint8_t *)x, n) : maxGpu((uint8_t *)x, n);
      double dt = now() - t0;
      if (v != mx) { printf("FAIL timed max\n"); return 1; }
      if ((k + j) & 1) tc[k] = dt; else tg[k] = dt;
    }
  }
  qsort(tg, samples, 8, cmp);
  qsort(tc, samples, 8, cmp);
  printf("max of %llu U64, threads=%u: gpu median %.3f ms (best %.3f), cpu median %.3f ms (best %.3f)\n",
         (unsigned long long)n, clv_rt_threads(), tg[samples / 2] * 1e3, tg[0] * 1e3,
         tc[samples / 2] * 1e3, tc[0] * 1e3);
  return bad;
}
