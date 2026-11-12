/* Clever runtime: the CPU launch of `par for` and parallel `let` (SPEC-v1 §10.4, SPEC-v3
 * §10.4, §10.9). See clever_rt.h.
 *
 * A work-stealing pool. Threads: the host thread that makes the outermost call (the
 * *root*) and CLEVER_THREADS - 1 workers (default: one per online CPU), started on first
 * use and parked on a condition variable while no root is running. Each of them owns a
 * Chase-Lev deque of tasks (Lê, Pop, Cohen and Zappa Nardelli, PPoPP 2013, with
 * sequentially consistent top/bottom so ThreadSanitizer sees every edge). A task is a range
 * [lo, hi) of one clv_par_for call; it lives in the stack frame of the call that forked it,
 * which does not return before the task is done, so forking allocates nothing.
 *
 * clv_par_for(count, ctx, fn) on a pool thread runs [0, count) by lazy binary splitting:
 * while more than one grain is left and its own deque holds fewer than CLEVER_SLACK tasks,
 * it pushes the upper half as a task and goes on with the lower half; otherwise it runs one
 * grain (fn(ctx, lo, lo + grain)) and checks again. So a fork costs a push and a pop when
 * nobody steals, and a call made while the deque already has slack (the common case deep
 * in a recursion: every other thread is busy) costs a deque-size check and plain calls:
 * the sequential fallback below the grain, decided at run time from the observed load
 * instead of a fixed depth. A thread whose task was stolen does not block: it steals and
 * runs other tasks until its own is done. Idle workers steal from random victims while a
 * root runs, and park a little after it ends.
 *
 * Grain: max(1, count / (threads * 8)) indices. A parallel `let` has count = n components,
 * so its grain is one component. Nested calls (a par for inside a range, a parallel `let`
 * inside a component, recursion) fork on the calling thread's deque like any other.
 *
 * Another host thread calling while a root is running runs its call sequentially. A trap
 * inside fn is __builtin_trap() and ends the process, on a worker as anywhere else.
 * Build flags: -DCLEVER_RT_SEQUENTIAL (no threads at all). -DCLEVER_RT_FORCE_PTHREAD is
 * accepted and changes nothing (the pool is the only implementation on every OS).
 * Environment: CLEVER_THREADS=N; CLEVER_SLACK=K, the tasks a deque keeps before its owner
 * stops forking (default 8). */
#include "clever_rt.h"

#include <stdlib.h>

#ifndef CLEVER_RT_SEQUENTIAL

#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <unistd.h>

typedef void (*clv_thunk)(void *ctx, uint64_t lo, uint64_t hi);

typedef struct clv_task {
  clv_thunk fn;
  void *ctx;
  uint64_t lo, hi, grain;
  _Atomic int done; /* set (release) by the thread that stole and ran it */
} clv_task;

#define CLV_DEQ 1024u /* a power of two; the slack keeps a deque far below it */

typedef struct {
  _Atomic int64_t top;
  char pad0[56];
  _Atomic int64_t bottom;
  char pad1[56];
  _Atomic(clv_task *) buf[CLV_DEQ];
  uint64_t rng; /* victim choice; touched by the owner only */
  char pad2[120];
} clv_worker;

static unsigned clv_threads = 1;
static int64_t clv_slack = 8;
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
  const char *k = getenv("CLEVER_SLACK");
  if (k && *k) {
    char *end;
    long v = strtol(k, &end, 10);
    if (*end == 0 && v > 0 && v < (long)CLV_DEQ / 2) clv_slack = v;
  }
}

unsigned clv_rt_threads(void) {
  pthread_once(&clv_threads_once, clv_read_threads);
  return clv_threads;
}

static clv_worker *clv_pool = 0;  /* clv_threads deques; [0] is the root's */
static unsigned clv_npool = 0;    /* deques in use (1 + workers started) */
static uint64_t clv_g8 = 8;       /* threads * 8: count / clv_g8 is the grain */
static pthread_once_t clv_pool_once = PTHREAD_ONCE_INIT;
static pthread_mutex_t clv_root = PTHREAD_MUTEX_INITIALIZER; /* one root at a time */
static pthread_mutex_t clv_mu = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t clv_wake = PTHREAD_COND_INITIALIZER;
static _Atomic int clv_active = 0; /* a root is running */
static _Atomic unsigned clv_parked = 0;

/* the pool thread this is, or 0 (a host thread outside a root call) */
static _Thread_local clv_worker *clv_self = 0;

static inline void clv_relax(void) {
#if defined(__aarch64__)
  __asm__ __volatile__("yield");
#elif defined(__x86_64__) || defined(__i386__)
  __asm__ __volatile__("pause");
#endif
}

/* ---- the deque: push and pop by the owner, steal by anyone ---- */

static inline int64_t clv_size(clv_worker *w) {
  int64_t b = atomic_load_explicit(&w->bottom, memory_order_relaxed);
  int64_t t = atomic_load_explicit(&w->top, memory_order_relaxed);
  return b - t;
}

static inline int clv_push(clv_worker *w, clv_task *x) {
  int64_t b = atomic_load_explicit(&w->bottom, memory_order_relaxed);
  int64_t t = atomic_load_explicit(&w->top, memory_order_acquire);
  if (b - t >= (int64_t)CLV_DEQ) return 0;
  atomic_store_explicit(&w->buf[b & (CLV_DEQ - 1)], x, memory_order_relaxed);
  atomic_store_explicit(&w->bottom, b + 1, memory_order_seq_cst);
  return 1;
}

static inline clv_task *clv_pop(clv_worker *w) {
  int64_t b = atomic_load_explicit(&w->bottom, memory_order_relaxed) - 1;
  atomic_store_explicit(&w->bottom, b, memory_order_seq_cst);
  int64_t t = atomic_load_explicit(&w->top, memory_order_seq_cst);
  if (t > b) {
    atomic_store_explicit(&w->bottom, b + 1, memory_order_relaxed);
    return 0;
  }
  clv_task *x = atomic_load_explicit(&w->buf[b & (CLV_DEQ - 1)], memory_order_relaxed);
  if (t == b) {
    /* the last task: race the thieves for it */
    if (!atomic_compare_exchange_strong_explicit(&w->top, &t, t + 1, memory_order_seq_cst,
                                                 memory_order_relaxed))
      x = 0;
    atomic_store_explicit(&w->bottom, b + 1, memory_order_relaxed);
  }
  return x;
}

static inline clv_task *clv_steal(clv_worker *v) {
  int64_t t = atomic_load_explicit(&v->top, memory_order_seq_cst);
  int64_t b = atomic_load_explicit(&v->bottom, memory_order_seq_cst);
  if (t >= b) return 0;
  clv_task *x = atomic_load_explicit(&v->buf[t & (CLV_DEQ - 1)], memory_order_relaxed);
  if (!atomic_compare_exchange_strong_explicit(&v->top, &t, t + 1, memory_order_seq_cst,
                                               memory_order_relaxed))
    return 0;
  return x;
}

static inline uint64_t clv_next(clv_worker *w) {
  uint64_t x = w->rng; /* xorshift64 */
  x ^= x << 13;
  x ^= x >> 7;
  x ^= x << 17;
  w->rng = x;
  return x;
}

/* one round over the other deques, from a random one */
static clv_task *clv_steal_any(clv_worker *w) {
  unsigned n = clv_npool;
  if (n <= 1) return 0;
  unsigned start = (unsigned)(clv_next(w) % n);
  for (unsigned k = 0; k < n; k++) {
    clv_worker *v = &clv_pool[(start + k) % n];
    if (v == w) continue;
    clv_task *x = clv_steal(v);
    if (x) return x;
  }
  return 0;
}

/* ---- running ranges ---- */

static void clv_join(clv_worker *w, clv_task *x);

/* run [lo, hi) of fn on worker w, forking upper halves while the deque has room */
static void clv_range(clv_worker *w, clv_thunk fn, void *ctx, uint64_t lo, uint64_t hi,
                      uint64_t grain) {
  while (hi - lo > grain) {
    if (clv_size(w) < clv_slack) {
      clv_task x;
      x.fn = fn;
      x.ctx = ctx;
      x.lo = lo + (hi - lo) / 2;
      x.hi = hi;
      x.grain = grain;
      atomic_init(&x.done, 0);
      if (clv_push(w, &x)) {
        clv_range(w, fn, ctx, lo, x.lo, grain);
        clv_join(w, &x);
        return;
      }
    }
    fn(ctx, lo, lo + grain);
    lo += grain;
  }
  if (lo < hi) fn(ctx, lo, hi);
}

static void clv_run_stolen(clv_worker *w, clv_task *x) {
  clv_range(w, x->fn, x->ctx, x->lo, x->hi, x->grain);
  atomic_store_explicit(&x->done, 1, memory_order_release);
}

/* x is the task w pushed last: take it back and run it here, or, if a thief has it, run
 * other tasks until it is done (the frame holding x must not return before). Every task
 * pushed after x was joined already, so the pop finds x unless x was stolen; a steal takes
 * the oldest task, so then the deque is empty. */
static void clv_join(clv_worker *w, clv_task *x) {
  clv_task *y = clv_pop(w);
  if (y == x) {
    clv_range(w, x->fn, x->ctx, x->lo, x->hi, x->grain);
    return;
  }
  unsigned spins = 0;
  while (!atomic_load_explicit(&x->done, memory_order_acquire)) {
    clv_task *z = clv_steal_any(w);
    if (z) {
      clv_run_stolen(w, z);
      spins = 0;
    } else if (++spins < 64) {
      clv_relax();
    } else {
      sched_yield();
    }
  }
}

static void *clv_worker_main(void *arg) {
  clv_worker *w = (clv_worker *)arg;
  clv_self = w;
  unsigned idle = 0;
  for (;;) {
    if (idle > 4096 && !atomic_load_explicit(&clv_active, memory_order_acquire)) {
      pthread_mutex_lock(&clv_mu);
      atomic_fetch_add(&clv_parked, 1);
      while (!atomic_load(&clv_active)) pthread_cond_wait(&clv_wake, &clv_mu);
      atomic_fetch_sub(&clv_parked, 1);
      pthread_mutex_unlock(&clv_mu);
      idle = 0;
    }
    clv_task *x = clv_steal_any(w);
    if (x) {
      clv_run_stolen(w, x);
      idle = 0;
    } else if (++idle % 64 != 0) {
      clv_relax();
    } else {
      sched_yield();
    }
  }
  return 0;
}

static void clv_start_pool(void) {
  unsigned t = clv_rt_threads();
  clv_g8 = (uint64_t)t * 8u;
  void *mem = 0;
  if (posix_memalign(&mem, 128, sizeof(clv_worker) * t) != 0) return;
  clv_pool = (clv_worker *)mem;
  for (unsigned k = 0; k < t; k++) {
    atomic_init(&clv_pool[k].top, 0);
    atomic_init(&clv_pool[k].bottom, 0);
    for (unsigned j = 0; j < CLV_DEQ; j++) atomic_init(&clv_pool[k].buf[j], 0);
    clv_pool[k].rng = 0x9E3779B97F4A7C15ull * (k + 1);
  }
  clv_npool = 1;
  pthread_attr_t a;
  pthread_attr_init(&a);
  pthread_attr_setdetachstate(&a, PTHREAD_CREATE_DETACHED);
  /* recursion runs on the workers too: give them a main-thread-sized stack */
  pthread_attr_setstacksize(&a, (size_t)64 << 20);
  for (unsigned k = 1; k < t; k++) {
    pthread_t th;
    if (pthread_create(&th, &a, clv_worker_main, &clv_pool[k]) != 0) break;
    clv_npool++;
  }
  pthread_attr_destroy(&a);
}

void clv_par_for(uint64_t count, void *ctx, void (*fn)(void *ctx, uint64_t lo, uint64_t hi)) {
  if (count <= 1) {
    fn(ctx, 0, count);
    return;
  }
  clv_worker *w = clv_self;
  if (w) {
    /* a nested call on a pool thread (the pool is up, so clv_g8 is set) */
    clv_range(w, fn, ctx, 0, count, count < clv_g8 ? 1 : count / clv_g8);
    return;
  }
  unsigned t = clv_rt_threads();
  uint64_t grain = count / ((uint64_t)t * 8u);
  if (grain == 0) grain = 1;
  if (t <= 1) {
    fn(ctx, 0, count);
    return;
  }
  pthread_once(&clv_pool_once, clv_start_pool);
  /* no pool, or another host thread holds it: run on this thread instead of waiting */
  if (clv_npool <= 1 || pthread_mutex_trylock(&clv_root) != 0) {
    fn(ctx, 0, count);
    return;
  }
  w = &clv_pool[0];
  clv_self = w;
  atomic_store_explicit(&clv_active, 1, memory_order_release);
  if (atomic_load(&clv_parked) != 0) {
    pthread_mutex_lock(&clv_mu);
    pthread_cond_broadcast(&clv_wake);
    pthread_mutex_unlock(&clv_mu);
  }
  clv_range(w, fn, ctx, 0, count, grain);
  atomic_store_explicit(&clv_active, 0, memory_order_release);
  clv_self = 0;
  pthread_mutex_unlock(&clv_root);
}

#else /* CLEVER_RT_SEQUENTIAL */

void clv_par_for(uint64_t count, void *ctx, void (*fn)(void *ctx, uint64_t lo, uint64_t hi)) {
  fn(ctx, 0, count);
}

unsigned clv_rt_threads(void) { return 1; }

#endif
