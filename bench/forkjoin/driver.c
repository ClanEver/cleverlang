/* bench/forkjoin/run.sh: time one program of forkjoin.clv (compiled by `clever c`, linked
 * with runtime/clever_rt.c). Usage: driver PROG SIZE CUT REPS, PROG one of
 *   fib N        Fibonacci(N) by fork-join
 *   sort N       mergesort of N pseudo-random U64 (splitmix64, seed 1); checks the order
 *   tree H       sum of a complete binary tree of height H (2^H - 1 nodes in DFS order,
 *                child links as U32 indices, node 0 unused)
 *   enumtree H   the same tree as a recursive enum built inside Clever (enumTree); the time
 *                is (best(build + 11 sums) - best(build + 1 sum)) / 10, since the build
 *                cannot be left out of a call
 *   queens N     N-Queens solutions
 * Prints `PROG SIZE CUT result best_seconds` (best of REPS runs; setup not timed). */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

uint64_t fib(uint64_t n, uint64_t cut);
void msort(uint8_t *a, uint64_t a_len, uint8_t *t, uint64_t t_len, uint64_t cut);
uint64_t treeSum(const uint8_t *l, uint64_t l_len, const uint8_t *r, uint64_t r_len,
                 const uint8_t *v, uint64_t v_len, uint64_t h, uint64_t cut);
uint64_t queens(uint64_t n, uint64_t cut);
uint64_t enumTree(uint64_t h, uint64_t cut, uint64_t k);

static double now(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static uint64_t sm(uint64_t *s) {
  uint64_t z = (*s += 0x9E3779B97F4A7C15ull);
  z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull;
  z = (z ^ (z >> 27)) * 0x94D049BB133111EBull;
  return z ^ (z >> 31);
}

static uint32_t *L, *R;
static uint64_t *V, next_id;
static uint32_t build(uint64_t h) {
  if (h == 0) return 0;
  uint32_t me = (uint32_t)next_id++;
  V[me] = me * 2654435761ull;
  L[me] = build(h - 1);
  R[me] = build(h - 1);
  return me;
}

int main(int argc, char **argv) {
  if (argc < 5) return 2;
  const char *p = argv[1];
  uint64_t n = strtoull(argv[2], 0, 10), cut = strtoull(argv[3], 0, 10);
  int reps = atoi(argv[4]);
  double best = 1e30;
  uint64_t res = 0;
  if (!strcmp(p, "fib")) {
    for (int k = 0; k < reps; k++) {
      double t0 = now();
      res = fib(n, cut);
      double dt = now() - t0;
      if (dt < best) best = dt;
    }
  } else if (!strcmp(p, "sort")) {
    uint64_t *src = malloc(n * 8), *a = malloc(n * 8), *t = malloc(n * 8);
    uint64_t s = 1;
    for (uint64_t i = 0; i < n; i++) src[i] = sm(&s);
    for (int k = 0; k < reps; k++) {
      memcpy(a, src, n * 8);
      double t0 = now();
      msort((uint8_t *)a, n, (uint8_t *)t, n, cut);
      double dt = now() - t0;
      if (dt < best) best = dt;
    }
    for (uint64_t i = 1; i < n; i++)
      if (a[i - 1] > a[i]) { printf("NOT SORTED at %" PRIu64 "\n", i); return 1; }
    res = a[n / 2];
  } else if (!strcmp(p, "tree")) {
    uint64_t m = ((uint64_t)1 << n);
    L = malloc(m * 4); R = malloc(m * 4); V = malloc(m * 8);
    L[0] = R[0] = 0; V[0] = 0;
    next_id = 1;
    build(n);
    for (int k = 0; k < reps; k++) {
      double t0 = now();
      res = treeSum((uint8_t *)L, m, (uint8_t *)R, m, (uint8_t *)V, m, n, cut);
      double dt = now() - t0;
      if (dt < best) best = dt;
    }
  } else if (!strcmp(p, "enumtree")) {
    double many = 1e30, one = 1e30;
    for (int k = 0; k < reps; k++) {
      double t0 = now();
      res = enumTree(n, cut, 1);
      double dt = now() - t0;
      if (dt < one) one = dt;
      t0 = now();
      (void)enumTree(n, cut, 11);
      dt = now() - t0;
      if (dt < many) many = dt;
    }
    best = (many - one) / 10;
  } else if (!strcmp(p, "queens")) {
    for (int k = 0; k < reps; k++) {
      double t0 = now();
      res = queens(n, cut);
      double dt = now() - t0;
      if (dt < best) best = dt;
    }
  } else return 2;
  printf("%s %" PRIu64 " %" PRIu64 " %" PRIu64 " %.6f\n", p, n, cut, res, best);
  return 0;
}
