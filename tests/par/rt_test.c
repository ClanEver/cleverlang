/* Unit test of runtime/clever_rt.c (tests/par/run.sh): every index of 0 .. count-1 is run
 * exactly once, for counts around the grain boundaries; the ranges of a count near 2^64
 * add up without overflow; a clv_par_for inside a range runs on its own thread; and
 * several host threads may call clv_par_for at once. Prints `ok` or the first failure. */
#include "../../runtime/clever_rt.h"

#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>

#define MAXN 200003u

typedef struct {
  _Atomic unsigned char *hits;
  _Atomic uint64_t calls;
} cover_t;

static void cover(void *p, uint64_t lo, uint64_t hi) {
  cover_t *c = p;
  atomic_fetch_add(&c->calls, 1);
  for (uint64_t i = lo; i < hi; i++) atomic_fetch_add(&c->hits[i], 1);
}

static int check_count(uint64_t n) {
  cover_t c;
  c.hits = calloc(n ? n : 1, 1);
  atomic_init(&c.calls, 0);
  clv_par_for(n, &c, cover);
  int ok = 1;
  for (uint64_t i = 0; i < n; i++)
    if (atomic_load(&c.hits[i]) != 1) {
      printf("FAIL count %llu: index %llu ran %u times\n", (unsigned long long)n,
             (unsigned long long)i, (unsigned)atomic_load(&c.hits[i]));
      ok = 0;
      break;
    }
  if (n == 0 && atomic_load(&c.calls) > 1) { printf("FAIL count 0: %llu calls\n", (unsigned long long)atomic_load(&c.calls)); ok = 0; }
  free((void *)c.hits);
  return ok;
}

static void span(void *p, uint64_t lo, uint64_t hi) {
  if (hi < lo) abort();
  atomic_fetch_add((_Atomic uint64_t *)p, hi - lo);
}

static _Atomic uint64_t inner_total;
static void inner(void *p, uint64_t lo, uint64_t hi) {
  (void)p;
  atomic_fetch_add(&inner_total, hi - lo);
}
static void outer(void *p, uint64_t lo, uint64_t hi) {
  (void)p;
  for (uint64_t i = lo; i < hi; i++) clv_par_for(1000, 0, inner);
}

static void *host(void *arg) {
  uintptr_t k = (uintptr_t)arg;
  for (int r = 0; r < 20; r++)
    if (!check_count(1000 + 37 * k + r)) return (void *)1;
  return 0;
}

int main(void) {
  int ok = 1;
  uint64_t t = clv_rt_threads();
  uint64_t counts[] = {0, 1, 2, 3, 7, 8, 9, t * 8 - 1, t * 8, t * 8 + 1, t * 16 + 3, 1000, 4096,
                       65537, MAXN};
  for (size_t i = 0; i < sizeof counts / sizeof counts[0]; i++) ok &= check_count(counts[i]);
  uint64_t big[] = {UINT64_MAX, UINT64_MAX - 1, (uint64_t)1 << 63, ((uint64_t)1 << 63) + 12345};
  for (size_t i = 0; i < 4; i++) {
    _Atomic uint64_t sum;
    atomic_init(&sum, 0);
    clv_par_for(big[i], (void *)&sum, span);
    if (atomic_load(&sum) != big[i]) {
      printf("FAIL count %llu: ranges add up to %llu\n", (unsigned long long)big[i],
             (unsigned long long)atomic_load(&sum));
      ok = 0;
    }
  }
  atomic_init(&inner_total, 0);
  clv_par_for(64, 0, outer);
  if (atomic_load(&inner_total) != 64000) {
    printf("FAIL nested: %llu of 64000 indices\n", (unsigned long long)atomic_load(&inner_total));
    ok = 0;
  }
  pthread_t th[4];
  for (uintptr_t k = 0; k < 4; k++) pthread_create(&th[k], 0, host, (void *)k);
  for (int k = 0; k < 4; k++) {
    void *r;
    pthread_join(th[k], &r);
    if (r) ok = 0;
  }
  if (ok) printf("ok\n");
  return ok ? 0 : 1;
}
