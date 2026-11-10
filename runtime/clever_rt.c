/* Clever runtime: the CPU launch of `par for` (SPEC-v1 §10.4). See clever_rt.h.
 *
 * The range 0 .. count-1 is cut into grains of max(1, count / (threads * 8)) indices, so
 * that each thread takes about eight grains and the cost of a call into the thunk is paid
 * per grain, not per index. On macOS the grains go through dispatch_apply_f; elsewhere (and
 * on macOS with -DCLEVER_RT_FORCE_PTHREAD) through a pthread pool created on first use,
 * whose workers and the caller claim grains from one atomic counter.
 *
 * A trap inside fn is __builtin_trap() and ends the process, on a worker as anywhere
 * else. Build flags: -DCLEVER_RT_SEQUENTIAL (no threads at all), -DCLEVER_RT_FORCE_PTHREAD
 * (the pool on macOS too). Environment: CLEVER_THREADS=N. */
#include "clever_rt.h"

#include <stdlib.h>

#ifndef CLEVER_RT_SEQUENTIAL

#include <pthread.h>
#include <stdatomic.h>
#include <unistd.h>

#if defined(__APPLE__) && !defined(CLEVER_RT_FORCE_PTHREAD)
#define CLV_RT_DISPATCH 1
#include <dispatch/dispatch.h>
#endif

typedef void (*clv_thunk)(void *ctx, uint64_t lo, uint64_t hi);

typedef struct {
  clv_thunk fn;
  void *ctx;
  uint64_t count;
  uint64_t grain;
  uint64_t grains;
  _Atomic uint64_t next; /* the next unclaimed grain (pool only) */
} clv_job;

/* set while this thread runs a range: a nested clv_par_for runs sequentially */
static _Thread_local int clv_in_range = 0;

static unsigned clv_threads = 1;
static pthread_once_t clv_threads_once = PTHREAD_ONCE_INIT;

static void clv_read_threads(void) {
  long n = 0;
  const char *s = getenv("CLEVER_THREADS");
  if (s && *s) {
    char *end;
    long v = strtol(s, &end, 10);
    if (*end == 0 && v > 0) n = v;
  }
  if (n <= 0) n = sysconf(_SC_NPROCESSORS_ONLN);
  if (n <= 0) n = 1;
  if (n > 1024) n = 1024;
  clv_threads = (unsigned)n;
}

unsigned clv_rt_threads(void) {
  pthread_once(&clv_threads_once, clv_read_threads);
  return clv_threads;
}

/* grain g: [g * grain, min(count, (g + 1) * grain)), without overflow */
static void clv_run_grain(const clv_job *j, uint64_t g) {
  uint64_t lo = g * j->grain;
  uint64_t hi = j->count - lo > j->grain ? lo + j->grain : j->count;
  j->fn(j->ctx, lo, hi);
}

#ifdef CLV_RT_DISPATCH

static void clv_dispatch_grain(void *p, size_t g) {
  int was = clv_in_range;
  clv_in_range = 1;
  clv_run_grain((const clv_job *)p, (uint64_t)g);
  clv_in_range = was;
}

static int clv_launch(clv_job *j) {
  dispatch_apply_f((size_t)j->grains, DISPATCH_APPLY_AUTO, j, clv_dispatch_grain);
  return 1;
}

#else /* the pthread pool */

static pthread_mutex_t clv_mu = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t clv_work = PTHREAD_COND_INITIALIZER;
static pthread_cond_t clv_idle = PTHREAD_COND_INITIALIZER;
static pthread_mutex_t clv_busy = PTHREAD_MUTEX_INITIALIZER; /* one job at a time */
static clv_job *clv_cur = 0;
static uint64_t clv_gen = 0;      /* bumped for every job */
static unsigned clv_active = 0;   /* workers still inside the current job */
static unsigned clv_workers = 0;  /* threads started */
static pthread_once_t clv_pool_once = PTHREAD_ONCE_INIT;

static void clv_claim(clv_job *j) {
  int was = clv_in_range;
  clv_in_range = 1;
  for (;;) {
    uint64_t g = atomic_fetch_add_explicit(&j->next, 1, memory_order_relaxed);
    if (g >= j->grains) break;
    clv_run_grain(j, g);
  }
  clv_in_range = was;
}

static void *clv_worker(void *arg) {
  (void)arg;
  uint64_t seen = 0;
  pthread_mutex_lock(&clv_mu);
  for (;;) {
    while (clv_gen == seen) pthread_cond_wait(&clv_work, &clv_mu);
    seen = clv_gen;
    clv_job *j = clv_cur;
    pthread_mutex_unlock(&clv_mu);
    clv_claim(j);
    pthread_mutex_lock(&clv_mu);
    /* after this the job (on the caller's stack) is not touched again */
    if (--clv_active == 0) pthread_cond_signal(&clv_idle);
  }
  return 0;
}

static void clv_start_pool(void) {
  unsigned want = clv_rt_threads() - 1; /* the caller is the last thread */
  pthread_attr_t a;
  pthread_attr_init(&a);
  pthread_attr_setdetachstate(&a, PTHREAD_CREATE_DETACHED);
  for (unsigned k = 0; k < want; k++) {
    pthread_t t;
    if (pthread_create(&t, &a, clv_worker, 0) != 0) break;
    clv_workers++;
  }
  pthread_attr_destroy(&a);
}

static int clv_launch(clv_job *j) {
  pthread_once(&clv_pool_once, clv_start_pool);
  if (clv_workers == 0) return 0;
  /* another host thread holds the pool: run on this thread instead of waiting */
  if (pthread_mutex_trylock(&clv_busy) != 0) return 0;
  atomic_store_explicit(&j->next, 0, memory_order_relaxed);
  pthread_mutex_lock(&clv_mu);
  clv_cur = j;
  clv_active = clv_workers;
  clv_gen++;
  pthread_cond_broadcast(&clv_work);
  pthread_mutex_unlock(&clv_mu);
  clv_claim(j);
  pthread_mutex_lock(&clv_mu);
  while (clv_active != 0) pthread_cond_wait(&clv_idle, &clv_mu);
  clv_cur = 0;
  pthread_mutex_unlock(&clv_mu);
  pthread_mutex_unlock(&clv_busy);
  return 1;
}

#endif /* CLV_RT_DISPATCH */

void clv_par_for(uint64_t count, void *ctx, void (*fn)(void *ctx, uint64_t lo, uint64_t hi)) {
  if (count <= 1 || clv_in_range) {
    fn(ctx, 0, count);
    return;
  }
  unsigned t = clv_rt_threads();
  if (t <= 1) {
    fn(ctx, 0, count);
    return;
  }
  clv_job j;
  j.fn = fn;
  j.ctx = ctx;
  j.count = count;
  j.grain = count / ((uint64_t)t * 8u);
  if (j.grain == 0) j.grain = 1;
  j.grains = count / j.grain + (count % j.grain != 0);
  atomic_init(&j.next, 0);
  if (j.grains <= 1 || !clv_launch(&j)) fn(ctx, 0, count);
}

#else /* CLEVER_RT_SEQUENTIAL */

void clv_par_for(uint64_t count, void *ctx, void (*fn)(void *ctx, uint64_t lo, uint64_t hi)) {
  fn(ctx, 0, count);
}

unsigned clv_rt_threads(void) { return 1; }

#endif
