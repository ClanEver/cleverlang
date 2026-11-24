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
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#include "clever_rt.h"

#include <errno.h>
#include <fcntl.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <time.h>
#include <unistd.h>
#ifdef __linux__
#include <sys/epoll.h>
#include <sys/eventfd.h>
#else
#include <sys/event.h>
#endif

/* ---- shared OS reactor (kqueue/epoll) & min-heap timer wheel for clv_tasks_run ---- */

#define CLV_KEY_TAG_SHIFT 60u
#define CLV_KEY_VAL_MASK  (((uint64_t)1 << 60) - 1u)
#define CLV_KEY_TASK      1u
#define CLV_KEY_SCOPE     2u
#define CLV_KEY_CHAN      3u
#define CLV_KEY_CHANSPACE 4u
#define CLV_KEY_IOREAD    5u
#define CLV_KEY_IOWRITE   6u
#define CLV_KEY_TIMER     7u
#define CLV_WAKE_IDENT    0xC1E7E0u

static uint64_t clv_mono_ns(void) {
  struct timespec ts;
  if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return 0;
  uint64_t ns = (uint64_t)ts.tv_sec * 1000000000u + (uint64_t)ts.tv_nsec;
  return ns & CLV_KEY_VAL_MASK;
}

typedef struct {
  uint64_t deadline;
  uint64_t id;
} clv_timer_t;

typedef struct {
  clv_timer_t *v;
  uint64_t len, cap;
} clv_timer_heap;

static void clv_timer_push(clv_timer_heap *h, uint64_t deadline, uint64_t id) {
  if (h->len == h->cap) {
    if (h->cap > (uint64_t)(SIZE_MAX / (2 * sizeof *h->v))) abort();
    uint64_t nc = h->cap ? 2 * h->cap : 64;
    clv_timer_t *nv = realloc(h->v, (size_t)nc * sizeof *nv);
    if (!nv) abort();
    h->v = nv;
    h->cap = nc;
  }
  uint64_t i = h->len++;
  while (i > 0) {
    uint64_t p = (i - 1) >> 1;
    if (h->v[p].deadline <= deadline) break;
    h->v[i] = h->v[p];
    i = p;
  }
  h->v[i].deadline = deadline;
  h->v[i].id = id;
}

static clv_timer_t clv_timer_pop(clv_timer_heap *h) {
  clv_timer_t top = h->v[0];
  clv_timer_t last = h->v[--h->len];
  uint64_t i = 0;
  for (;;) {
    uint64_t l = (i << 1) + 1;
    if (l >= h->len) break;
    uint64_t r = l + 1;
    uint64_t c = (r < h->len && h->v[r].deadline < h->v[l].deadline) ? r : l;
    if (last.deadline <= h->v[c].deadline) break;
    h->v[i] = h->v[c];
    i = c;
  }
  if (h->len > 0) h->v[i] = last;
  return top;
}

typedef struct {
  uint64_t *rv;
  uint64_t rlen, rcap;
  uint64_t *wv;
  uint64_t wlen, wcap;
  uint8_t armed; /* bit 0: read armed, bit 1: write armed */
} clv_io_slot;

typedef struct {
  int fd;
  uint8_t mask; /* bit 0: readable/eof/err, bit 1: writable/eof/err */
} clv_io_ev;

static clv_io_slot *clv_io_slot_at(clv_io_slot **slots, uint64_t *cap, int fd) {
  if (fd < 0) return 0;
  uint64_t idx = (uint64_t)fd;
  if (idx >= *cap) {
    if (idx >= (uint64_t)(SIZE_MAX / sizeof(clv_io_slot))) abort();
    uint64_t nc = *cap ? *cap : 64;
    while (nc <= idx) {
      if (nc > (uint64_t)(SIZE_MAX / (2 * sizeof(clv_io_slot)))) { nc = idx + 1; break; }
      nc *= 2;
    }
    clv_io_slot *ns = realloc(*slots, (size_t)nc * sizeof(clv_io_slot));
    if (!ns) abort();
    __builtin_memset(ns + *cap, 0, (size_t)(nc - *cap) * sizeof(clv_io_slot));
    *slots = ns;
    *cap = nc;
  }
  return &(*slots)[idx];
}

static void clv_io_waiter_push(uint64_t **arr, uint64_t *len, uint64_t *cap, uint64_t id) {
  if (*len == *cap) {
    uint64_t nc = *cap ? 2 * (*cap) : 4;
    uint64_t *nv = realloc(*arr, (size_t)nc * sizeof(uint64_t));
    if (!nv) abort();
    *arr = nv;
    *cap = nc;
  }
  (*arr)[(*len)++] = id;
}

static void clv_io_slots_free(clv_io_slot *slots, uint64_t cap) {
  for (uint64_t i = 0; i < cap; i++) {
    free(slots[i].rv);
    free(slots[i].wv);
  }
  free(slots);
}

static int clv_reactor_open(int *rfd, int *wfd) {
  if (*rfd >= 0) return 1;
#ifdef __linux__
  int ep = epoll_create1(EPOLL_CLOEXEC);
  if (ep < 0) return 0;
  int efd = eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC);
  if (efd < 0) {
    close(ep);
    return 0;
  }
  struct epoll_event ev = {0};
  ev.events = EPOLLIN;
  ev.data.fd = efd;
  if (epoll_ctl(ep, EPOLL_CTL_ADD, efd, &ev) != 0) {
    close(efd);
    close(ep);
    return 0;
  }
  *rfd = ep;
  *wfd = efd;
  return 1;
#else
  int kq = kqueue();
  if (kq < 0) return 0;
  if (fcntl(kq, F_SETFD, FD_CLOEXEC) != 0) {
    close(kq);
    return 0;
  }
  struct kevent ch;
  EV_SET(&ch, CLV_WAKE_IDENT, EVFILT_USER, EV_ADD | EV_CLEAR, 0, 0, 0);
  if (kevent(kq, &ch, 1, 0, 0, 0) != 0) {
    close(kq);
    return 0;
  }
  *rfd = kq;
  *wfd = -1;
  return 1;
#endif
}

static void clv_reactor_wake(int rfd, int wfd) {
  if (rfd < 0) return;
#ifdef __linux__
  if (wfd >= 0) {
    uint64_t one = 1;
    ssize_t r = write(wfd, &one, sizeof one);
    (void)r;
  }
#else
  (void)wfd;
  struct kevent ch;
  EV_SET(&ch, CLV_WAKE_IDENT, EVFILT_USER, 0, NOTE_TRIGGER, 0, 0);
  (void)kevent(rfd, &ch, 1, 0, 0, 0);
#endif
}

static int clv_reactor_arm(int rfd, int fd, clv_io_slot *slot, int want_write) {
  if (rfd < 0 || fd < 0) return 0;
#ifdef __linux__
  uint8_t want = (uint8_t)(slot->armed | (want_write ? 2u : 1u));
  if (want == slot->armed) return 1;
  struct epoll_event ev = {0};
  ev.events = ((want & 1u) ? (EPOLLIN | EPOLLRDHUP) : 0u) |
              ((want & 2u) ? EPOLLOUT : 0u) | EPOLLONESHOT;
  ev.data.fd = fd;
  if (epoll_ctl(rfd, EPOLL_CTL_MOD, fd, &ev) != 0) {
    if (errno != ENOENT || epoll_ctl(rfd, EPOLL_CTL_ADD, fd, &ev) != 0) return 0;
  }
  slot->armed = want;
  return 1;
#else
  uint8_t bit = want_write ? 2u : 1u;
  if (slot->armed & bit) return 1;
  struct kevent ch;
  EV_SET(&ch, fd, want_write ? EVFILT_WRITE : EVFILT_READ, EV_ADD | EV_ENABLE | EV_ONESHOT, 0, 0, 0);
  if (kevent(rfd, &ch, 1, 0, 0, 0) != 0) return 0;
  slot->armed |= bit;
  return 1;
#endif
}

static int clv_reactor_wait(int rfd, int wfd, uint64_t deadline, clv_io_ev *out, int max_out, int nonblock) {
  if (rfd < 0 || max_out <= 0) return 0;
  if (max_out > 256) max_out = 256;
#ifdef __linux__
  struct epoll_event ev[256];
  int timeout = -1;
  if (nonblock) {
    timeout = 0;
  } else if (deadline != UINT64_MAX) {
    uint64_t now = clv_mono_ns();
    if (deadline <= now) {
      timeout = 0;
    } else {
      uint64_t rem_ns = deadline - now;
      uint64_t ms = (rem_ns + 999999u) / 1000000u;
      timeout = ms > (uint64_t)INT32_MAX ? INT32_MAX : (int)ms;
    }
  }
  int r;
  do r = epoll_wait(rfd, ev, max_out, timeout);
  while (r < 0 && errno == EINTR && !nonblock && deadline == UINT64_MAX);
  if (r <= 0) return 0;
  int n = 0;
  for (int i = 0; i < r; i++) {
    int fd = ev[i].data.fd;
    if (fd == wfd) {
      uint64_t tmp;
      ssize_t dr = read(wfd, &tmp, sizeof tmp);
      (void)dr;
      continue;
    }
    uint8_t m = 0;
    if (ev[i].events & (EPOLLIN | EPOLLRDHUP | EPOLLHUP | EPOLLERR)) m |= 1u;
    if (ev[i].events & (EPOLLOUT | EPOLLHUP | EPOLLERR)) m |= 2u;
    if (m) {
      out[n].fd = fd;
      out[n].mask = m;
      n++;
    }
  }
  return n;
#else
  (void)wfd;
  struct kevent ev[256];
  struct timespec ts, *tp = 0;
  if (nonblock) {
    ts.tv_sec = 0;
    ts.tv_nsec = 0;
    tp = &ts;
  } else if (deadline != UINT64_MAX) {
    uint64_t now = clv_mono_ns();
    if (deadline <= now) {
      ts.tv_sec = 0;
      ts.tv_nsec = 0;
    } else {
      uint64_t rem = deadline - now;
      ts.tv_sec = (time_t)(rem / 1000000000u);
      ts.tv_nsec = (long)(rem % 1000000000u);
    }
    tp = &ts;
  }
  int r;
  do r = kevent(rfd, 0, 0, ev, max_out, tp);
  while (r < 0 && errno == EINTR && !nonblock && deadline == UINT64_MAX);
  if (r <= 0) return 0;
  int n = 0;
  for (int i = 0; i < r; i++) {
    if (ev[i].filter == EVFILT_USER) continue;
    uint8_t m = 0;
    if (ev[i].filter == EVFILT_READ) m |= 1u;
    if (ev[i].filter == EVFILT_WRITE) m |= 2u;
    if (m) {
      out[n].fd = (int)ev[i].ident;
      out[n].mask = m;
      n++;
    }
  }
  return n;
#endif
}

#ifndef CLEVER_RT_SEQUENTIAL

#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <time.h>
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
static _Atomic unsigned clv_npool = 0; /* deques in use (1 + workers started) */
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
  unsigned n = atomic_load_explicit(&clv_npool, memory_order_acquire);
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
      atomic_fetch_add_explicit(&clv_parked, 1, memory_order_seq_cst);
      while (!atomic_load_explicit(&clv_active, memory_order_seq_cst))
        pthread_cond_wait(&clv_wake, &clv_mu);
      atomic_fetch_sub_explicit(&clv_parked, 1, memory_order_seq_cst);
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
  atomic_store_explicit(&clv_npool, 1, memory_order_release);
  pthread_attr_t a;
  pthread_attr_init(&a);
  pthread_attr_setdetachstate(&a, PTHREAD_CREATE_DETACHED);
  /* recursion runs on the workers too: give them a main-thread-sized stack */
  pthread_attr_setstacksize(&a, (size_t)64 << 20);
  unsigned started = 1;
  for (unsigned k = 1; k < t; k++) {
    pthread_t th;
    if (pthread_create(&th, &a, clv_worker_main, &clv_pool[k]) != 0) break;
    started++;
    atomic_store_explicit(&clv_npool, started, memory_order_release);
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
  if (atomic_load_explicit(&clv_npool, memory_order_acquire) <= 1 ||
      pthread_mutex_trylock(&clv_root) != 0) {
    fn(ctx, 0, count);
    return;
  }
  w = &clv_pool[0];
  clv_self = w;
  atomic_store_explicit(&clv_active, 1, memory_order_seq_cst);
  if (atomic_load_explicit(&clv_parked, memory_order_seq_cst) != 0) {
    pthread_mutex_lock(&clv_mu);
    pthread_cond_broadcast(&clv_wake);
    pthread_mutex_unlock(&clv_mu);
  }
  clv_range(w, fn, ctx, 0, count, grain);
  atomic_store_explicit(&clv_active, 0, memory_order_seq_cst);
  clv_self = 0;
  pthread_mutex_unlock(&clv_root);
}

/* ------------------------------------------------------------------------------------
 * Suspend tasks on several threads (SPEC-v3 §10.9 C5).
 *
 * The scheduler state `s` is the block of Flow/Executor.lean: the task table at s+24 (n
 * entries at s+8), an entry {frame, fn, scope, status} of 32 bytes, status 0 runnable,
 * 1 blocked, 2 done, 3 done and freed, 4 a channel. Every read or write of state several
 * tasks share happens in the generated code between clv_tasks_lock and clv_tasks_unlock
 * (Executor.lockFn), so one mutex orders it; a task's own frame is touched only by the
 * thread that polls it, and the next poll, possibly on another thread, starts after the
 * mutex hand-off.
 *
 * clv_tasks_run(s, dispatch) runs the table on the calling thread and CLEVER_THREADS - 1
 * more (default: the online CPUs) until task 0 is done. A thread takes a runnable task that
 * no thread is polling (the oldest in the ready queue), polls it outside
 * the mutex (dispatch: 0 done, 1 progressed, 2 no progress) and records the outcome as the
 * seeded scheduler does: done, runnable, or blocked. Unlike the seeded scheduler, which
 * wakes every blocked task on any progress, a task that blocks names what it waits on
 * (Executor.waitIdFn: a task's or scope's end, a channel, an actor's mailbox, a message's
 * answer), every change of such a thing is signalled (Executor.sigIdFn, and the runtime
 * itself for a task's end), and a signal wakes only the tasks waiting on it. A poll without
 * progress whose key was signalled after it looked leaves its task runnable, so a task is
 * blocked only while nothing it waits on has changed (a task that names no key falls back
 * to waking on any progress). When no task is runnable and none is being polled, the
 * run is the trap `deadlock` (__builtin_trap, as every trap). The runnable tasks wait in a
 * FIFO queue and the blocked ones on a list (each task is in one of them or being polled),
 * so a pick and a wake-up cost no scan of the table; a task added by a poll joins the
 * queue when the poll releases the mutex (`absorb`). A signal of a channel's element or
 * space key wakes one waiter, not all (Executor.keyChan); a task's end signals its scope's
 * key only when it was the scope's last task not done (counted per scope), so a parent
 * waiting at the end of a scope of n tasks is woken once, not n times.
 *
 * The helper threads are started on the first run and parked between runs; idle threads
 * spin on counters each unlock publishes (runnable tasks, polls running, stop), not on the
 * mutex, and all idle threads but one park (clv_tasks_idle). */

/* The task lock: test-and-test-and-set, yielding after a short spin. The sections it guards
 * are a few loads and stores, so a spin is cheaper than parking (a contended pthread mutex
 * on macOS hands off through the kernel). */
#ifndef CLV_LOCK_SPIN
#define CLV_LOCK_SPIN 64
#endif
#ifndef CLV_IDLE_YIELD
#define CLV_IDLE_YIELD 16
#endif
#ifndef CLV_IDLE_SPIN
#define CLV_IDLE_SPIN 256
#endif

static _Atomic int clv_tasks_mu;

void clv_tasks_lock(void *s) {
  (void)s;
  for (unsigned k = 0;; k++) {
    if (!atomic_load_explicit(&clv_tasks_mu, memory_order_relaxed) &&
        !atomic_exchange_explicit(&clv_tasks_mu, 1, memory_order_acquire))
      return;
    if (k < CLV_LOCK_SPIN) clv_relax();
    else sched_yield();
  }
}

typedef uint64_t (*clv_dispatch_fn)(uint64_t fn, uint8_t *frame, uint8_t *s);

typedef struct {
  uint64_t *v;
  uint64_t head, len, cap; /* a ring when used as the ready queue, a stack for blocked */
} clv_ids;

static void clv_ids_push(clv_ids *q, uint64_t id) {
  if (q->len == q->cap) {
    if (q->cap > (uint64_t)(SIZE_MAX / (2 * sizeof *q->v))) abort();
    uint64_t c = q->cap ? 2 * q->cap : 256;
    uint64_t *v = malloc((size_t)c * sizeof *v);
    if (!v) abort();
    for (uint64_t k = 0; k < q->len; k++) v[k] = q->v[(q->head + k) % (q->cap ? q->cap : 1)];
    free(q->v);
    q->v = v;
    q->head = 0;
    q->cap = c;
  }
  q->v[(q->head + q->len) % q->cap] = id;
  q->len++;
}

static uint64_t clv_ids_pop(clv_ids *q) {
  uint64_t id = q->v[q->head];
  q->head = (q->head + 1) % q->cap;
  q->len--;
  return id;
}

/* a map from wait keys (never 0) to counters: open addressing */
typedef struct {
  uint64_t *k, *v;
  uint64_t cap, len;
} clv_keymap;

static uint64_t *clv_keymap_slot(clv_keymap *m, uint64_t key) {
  uint64_t h = key * 0x9E3779B97F4A7C15u;
  for (uint64_t i = h >> 40;; i++) {
    uint64_t *k = &m->k[i & (m->cap - 1)];
    if (*k == key || *k == 0) return k;
  }
}

static uint64_t clv_keymap_get(clv_keymap *m, uint64_t key) {
  if (!m->cap) return 0;
  uint64_t *k = clv_keymap_slot(m, key);
  return *k == key ? m->v[k - m->k] : 0;
}

/* the counter of `key`, made 0 if new */
static uint64_t *clv_keymap_at(clv_keymap *m, uint64_t key) {
  if (m->len >= UINT64_MAX / 2) abort();
  if (2 * (m->len + 1) > m->cap) {
    if (m->cap > (uint64_t)(SIZE_MAX / (2 * sizeof(uint64_t)))) abort();
    clv_keymap o = *m;
    m->cap = o.cap ? 2 * o.cap : 256;
    m->k = calloc((size_t)m->cap, sizeof(uint64_t));
    m->v = calloc((size_t)m->cap, sizeof(uint64_t));
    if (!m->k || !m->v) abort();
    m->len = 0;
    for (uint64_t i = 0; i < o.cap; i++)
      if (o.k[i]) { uint64_t *k = clv_keymap_slot(m, o.k[i]); *k = o.k[i]; m->v[k - m->k] = o.v[i]; m->len++; }
    free(o.k);
    free(o.v);
  }
  uint64_t *k = clv_keymap_slot(m, key);
  if (*k == 0) { *k = key; m->v[k - m->k] = 0; m->len++; }
  return &m->v[k - m->k];
}

/* a counter per small id (task ids and scope ids are dense), made 0 when first used */
typedef struct {
  uint64_t *v;
  uint64_t cap;
} clv_dense;

static uint64_t *clv_dense_at(clv_dense *d, uint64_t i) {
  if (i >= d->cap) {
    if (i >= (uint64_t)(SIZE_MAX / sizeof(uint64_t))) abort();
    uint64_t c = d->cap ? d->cap : 256;
    while (c <= i) {
      if (c > (uint64_t)(SIZE_MAX / (2 * sizeof(uint64_t)))) {
        c = i + 1;
        break;
      }
      c *= 2;
    }
    uint64_t *v = realloc(d->v, (size_t)c * sizeof(uint64_t));
    if (!v) abort();
    __builtin_memset(v + d->cap, 0, (size_t)(c - d->cap) * sizeof(uint64_t));
    d->v = v;
    d->cap = c;
  }
  return &d->v[i];
}

typedef struct {
  uint8_t *s;
  clv_dispatch_fn dispatch;
  clv_ids ready, blocked;
  uint64_t *bkey; /* the key each blocked task waits on, parallel to `blocked`; 0: any */
  uint64_t bkeycap, nany; /* nany: blocked tasks with key 0 */
  clv_keymap sigs;  /* the last signal of each other wait key */
  clv_dense tsig, ssig; /* the last signal of each task's and each scope's end */
  clv_dense live;   /* scope id -> its tasks not done */
  clv_timer_heap timers; /* min-heap of pending keyTimer waiters */
  clv_io_slot *io_slots; /* fd-indexed I/O readiness waiters */
  uint64_t io_cap, nio;  /* nio: total tasks currently blocked on I/O */
  int reactor_fd, wake_fd;
  int reactor_polling;   /* 1 while a thread is inside kevent/epoll_wait */
  uint64_t reactor_deadline;
  uint64_t poll_ticks;
  uint64_t known, epoch, sigseq, running;
  int stop, multi; /* multi: other threads poll too */
  /* what an idle thread looks at without the lock, published by every unlock */
  _Atomic uint64_t avail, nrun;
  _Atomic int astop;
  _Atomic uint64_t searching; /* idle threads on their way to the lock */
  _Atomic unsigned sleepers;  /* idle threads parked on `pc` */
  _Atomic unsigned spinning;  /* idle threads not parked */
  pthread_mutex_t pm;
  pthread_cond_t pc;
} clv_tasks_t;

/* the poll running on this thread: its run, and the key it said it waits on */
static __thread clv_tasks_t *clv_tcur;
static __thread uint64_t clv_twait, clv_twait_seq;

static inline uint64_t clv_ld(const uint8_t *p) { uint64_t v; __builtin_memcpy(&v, p, 8); return v; }
static inline void clv_st(uint8_t *p, uint64_t v) { __builtin_memcpy(p, &v, 8); }
static inline uint8_t *clv_tbl(const uint8_t *s) { return (uint8_t *)(uintptr_t)clv_ld(s + 24); }

/* the tasks added since the last look (Executor.add makes them runnable; a channel's entry
 * already has status 4) join the ready queue and their scope's count */
static void clv_tasks_absorb(clv_tasks_t *t) {
  uint64_t n = clv_ld(t->s + 8);
  if (t->known == n) return;
  uint8_t *tbl = clv_tbl(t->s);
  for (; t->known < n; t->known++)
    if (clv_ld(tbl + 32 * t->known + 24) == 0) {
      clv_ids_push(&t->ready, t->known);
      (*clv_dense_at(&t->live, clv_ld(tbl + 32 * t->known + 16)))++;
    }
}

void clv_tasks_unlock(void *s) {
  (void)s;
  clv_tasks_t *t = clv_tcur;
  if (t && t->multi) {
    /* what the section added is queued before another thread looks (alone, the loop
     * itself absorbs it after the poll) */
    clv_tasks_absorb(t);
    atomic_store_explicit(&t->nrun, t->running, memory_order_release);
    atomic_store_explicit(&t->astop, t->stop, memory_order_release);
    atomic_store_explicit(&t->avail, t->ready.len, memory_order_release);
  }
  atomic_store_explicit(&clv_tasks_mu, 0, memory_order_release);
}

/* wait without the lock until a task is runnable, the run stops, or nothing runs (then
 * the caller looks under the lock: the run is over or deadlocked) */
static void clv_tasks_wake_parked(clv_tasks_t *t) {
  if (!atomic_load_explicit(&t->sleepers, memory_order_seq_cst)) return;
  pthread_mutex_lock(&t->pm);
  pthread_cond_signal(&t->pc);
  pthread_mutex_unlock(&t->pm);
}

static void clv_tasks_wake_all_parked(clv_tasks_t *t) {
  if (!atomic_load_explicit(&t->sleepers, memory_order_seq_cst)) return;
  pthread_mutex_lock(&t->pm);
  pthread_cond_broadcast(&t->pc);
  pthread_mutex_unlock(&t->pm);
}

/* Idle threads spin (on the published counters, not the lock), and all but one park. A
 * spinning thread on a hybrid CPU would hold a performance core that a thread with work
 * needs, and waking a parked thread is a system call, which the threads polling tasks must
 * not pay: so the last spinning thread never parks, and when it leaves to take a task it
 * wakes a parked one to spin in its place. */
static int clv_tasks_idle(clv_tasks_t *t) {
  int r;
  atomic_fetch_add_explicit(&t->spinning, 1, memory_order_seq_cst);
  for (unsigned k = 0;; k++) {
    uint64_t a = atomic_load_explicit(&t->avail, memory_order_acquire);
    if (a) {
      /* no more idle threads go for the lock than there are tasks to take */
      if (atomic_fetch_add_explicit(&t->searching, 1, memory_order_acq_rel) < a) { r = 1; break; }
      atomic_fetch_sub_explicit(&t->searching, 1, memory_order_acq_rel);
    } else if (atomic_load_explicit(&t->astop, memory_order_acquire) ||
               !atomic_load_explicit(&t->nrun, memory_order_acquire)) {
      r = 0;
      break;
    }
    if (k < CLV_IDLE_SPIN) clv_relax();
    else if (k < CLV_IDLE_SPIN + CLV_IDLE_YIELD) sched_yield();
    else {
      pthread_mutex_lock(&t->pm);
      atomic_fetch_add_explicit(&t->sleepers, 1, memory_order_seq_cst);
      unsigned prev_spin = atomic_fetch_sub_explicit(&t->spinning, 1, memory_order_seq_cst);
      int still_idle = !atomic_load_explicit(&t->avail, memory_order_acquire) &&
                       !atomic_load_explicit(&t->astop, memory_order_acquire) &&
                       atomic_load_explicit(&t->nrun, memory_order_acquire);
      if (prev_spin > 1 && still_idle) {
        pthread_cond_wait(&t->pc, &t->pm);
        k = 0;
        atomic_fetch_sub_explicit(&t->sleepers, 1, memory_order_seq_cst);
        atomic_fetch_add_explicit(&t->spinning, 1, memory_order_seq_cst);
        pthread_mutex_unlock(&t->pm);
      } else {
        atomic_fetch_sub_explicit(&t->sleepers, 1, memory_order_seq_cst);
        atomic_fetch_add_explicit(&t->spinning, 1, memory_order_seq_cst);
        pthread_mutex_unlock(&t->pm);
        if (still_idle) {
          /* the last spinning thread: stay up, a little slower */
          struct timespec ts = {0, 2000};
          nanosleep(&ts, 0);
        } else {
          k = 0;
        }
      }
    }
  }
  if (atomic_fetch_sub_explicit(&t->spinning, 1, memory_order_seq_cst) == 1 && r)
    clv_tasks_wake_parked(t);
  return r;
}

/* make the blocked tasks waiting on `key` (every blocked one when key == 0, and those
 * that wait on nothing in particular whatever the key) runnable */
static uint64_t clv_tasks_wake(clv_tasks_t *t, uint64_t key) {
  uint8_t *tbl = clv_tbl(t->s);
  uint64_t w = 0, k = 0;
  for (uint64_t i = 0; i < t->blocked.len; i++) {
    uint64_t id = t->blocked.v[i], bk = t->bkey[i];
    if (key == 0 || bk == 0 || bk == key) {
      clv_st(tbl + 32 * id + 24, 0);
      clv_ids_push(&t->ready, id);
      w++;
    } else {
      t->blocked.v[k] = id;
      t->bkey[k++] = bk;
    }
  }
  t->blocked.len = k;
  t->nany = 0;
  return w;
}

/* the last signal of `key`: tasks' and scopes' ends in dense arrays, the rest hashed */
static uint64_t clv_sig_get(clv_tasks_t *t, uint64_t key) {
  uint64_t tag = key >> 60, i = key & (((uint64_t)1 << 60) - 1);
  if (tag == 1) return i < t->tsig.cap ? t->tsig.v[i] : 0;
  if (tag == 2) return i < t->ssig.cap ? t->ssig.v[i] : 0;
  return clv_keymap_get(&t->sigs, key);
}

static uint64_t *clv_sig_at(clv_tasks_t *t, uint64_t key) {
  uint64_t tag = key >> 60, i = key & (((uint64_t)1 << 60) - 1);
  if (tag == 1) return clv_dense_at(&t->tsig, i);
  if (tag == 2) return clv_dense_at(&t->ssig, i);
  return clv_keymap_at(&t->sigs, key);
}

/* called by the generated code with the mutex held */
void clv_tasks_wait_key(uint64_t key) {
  clv_tasks_t *t = clv_tcur;
  if (!t) return;
  clv_twait = key;
  clv_twait_seq = clv_sig_get(t, key);
}

/* a channel's element and space keys (Executor.keyChan, keyChanSpace): every task waiting
 * on one is the same kind of waiter (a receiver, a sender) and one element or slot serves
 * one of them, so a signal wakes the one waiting longest (and those that wait on nothing
 * in particular). A woken task that finds the element taken meanwhile blocks again; an
 * element is never left with all its receivers blocked: each send woke one, which either
 * takes an element or finds that another task took one. */
static void clv_tasks_wake_one(clv_tasks_t *t, uint64_t key) {
  uint8_t *tbl = clv_tbl(t->s);
  uint64_t k = 0;
  int woke = 0;
  for (uint64_t i = 0; i < t->blocked.len; i++) {
    uint64_t id = t->blocked.v[i], bk = t->bkey[i];
    if (bk == 0 || (bk == key && !woke)) {
      woke |= bk == key;
      clv_st(tbl + 32 * id + 24, 0);
      clv_ids_push(&t->ready, id);
    } else {
      t->blocked.v[k] = id;
      t->bkey[k++] = bk;
    }
  }
  t->blocked.len = k;
  t->nany = 0;
}

void clv_tasks_signal(uint64_t key) {
  clv_tasks_t *t = clv_tcur;
  if (!t) return;
  *clv_sig_at(t, key) = ++t->sigseq;
  if (!t->blocked.len) return;
  uint64_t tag = key >> 60;
  if (tag == 3 || tag == 4) clv_tasks_wake_one(t, key);
  else clv_tasks_wake(t, key);
}

/* Wake only tasks with key == 0 (`nany`); never collides with any tagged wait key. */
static void clv_tasks_wake_any(clv_tasks_t *t) {
  uint8_t *tbl = clv_tbl(t->s);
  uint64_t k = 0;
  for (uint64_t i = 0; i < t->blocked.len; i++) {
    uint64_t id = t->blocked.v[i], bk = t->bkey[i];
    if (bk == 0) {
      clv_st(tbl + 32 * id + 24, 0);
      clv_ids_push(&t->ready, id);
    } else {
      t->blocked.v[k] = id;
      t->bkey[k++] = bk;
    }
  }
  t->blocked.len = k;
  t->nany = 0;
}

static uint64_t clv_tasks_fire_timers(clv_tasks_t *t, uint64_t now) {
  uint8_t *tbl = clv_tbl(t->s);
  uint64_t woke = 0;
  while (t->timers.len > 0 && t->timers.v[0].deadline <= now) {
    clv_timer_t tm = clv_timer_pop(&t->timers);
    clv_st(tbl + 32 * tm.id + 24, 0);
    clv_ids_push(&t->ready, tm.id);
    woke++;
  }
  return woke;
}

static void clv_tasks_deliver_io(clv_tasks_t *t, const clv_io_ev *evs, int nev) {
  if (nev <= 0) return;
  uint8_t *tbl = clv_tbl(t->s);
  for (int i = 0; i < nev; i++) {
    int fd = evs[i].fd;
    if (fd < 0 || (uint64_t)fd >= t->io_cap) continue;
    clv_io_slot *slot = &t->io_slots[fd];
    uint8_t m = evs[i].mask;
#ifdef __linux__
    /* EPOLLONESHOT disarmed both directions on delivery. */
    slot->armed = 0;
#else
    if (m & 1u) slot->armed &= (uint8_t)~1u;
    if (m & 2u) slot->armed &= (uint8_t)~2u;
#endif
    if (m & 1u) {
      for (uint64_t j = 0; j < slot->rlen; j++) {
        uint64_t id = slot->rv[j];
        clv_st(tbl + 32 * id + 24, 0);
        clv_ids_push(&t->ready, id);
      }
      t->nio -= slot->rlen;
      slot->rlen = 0;
    }
    if (m & 2u) {
      for (uint64_t j = 0; j < slot->wlen; j++) {
        uint64_t id = slot->wv[j];
        clv_st(tbl + 32 * id + 24, 0);
        clv_ids_push(&t->ready, id);
      }
      t->nio -= slot->wlen;
      slot->wlen = 0;
    }
#ifdef __linux__
    /* Full-duplex: if the other direction still has waiters, re-arm EPOLLONESHOT. */
    if (slot->rlen > 0 && !clv_reactor_arm(t->reactor_fd, fd, slot, 0)) {
      for (uint64_t j = 0; j < slot->rlen; j++) {
        uint64_t id = slot->rv[j];
        clv_st(tbl + 32 * id + 24, 0);
        clv_ids_push(&t->ready, id);
      }
      t->nio -= slot->rlen;
      slot->rlen = 0;
    }
    if (slot->wlen > 0 && !clv_reactor_arm(t->reactor_fd, fd, slot, 1)) {
      for (uint64_t j = 0; j < slot->wlen; j++) {
        uint64_t id = slot->wv[j];
        clv_st(tbl + 32 * id + 24, 0);
        clv_ids_push(&t->ready, id);
      }
      t->nio -= slot->wlen;
      slot->wlen = 0;
    }
#endif
  }
}

static void clv_tasks_loop(clv_tasks_t *t) {
  clv_tcur = t;
  clv_tasks_lock(t->s);
  for (;;) {
    if (t->stop) break;
    clv_tasks_absorb(t);
    if (clv_ld(clv_tbl(t->s) + 24) >= 2) { /* task 0, the entry, is done */
      t->stop = 1;
      if (t->reactor_polling) clv_reactor_wake(t->reactor_fd, t->wake_fd);
      break;
    }
    /* Periodic non-blocking reactor & timer tick to prevent I/O starvation under CPU load. */
    if (t->ready.len > 0 && (++t->poll_ticks & 63u) == 0 &&
        (t->nio > 0 || t->timers.len > 0) && !t->reactor_polling) {
      if (t->timers.len > 0) clv_tasks_fire_timers(t, clv_mono_ns());
      if (t->nio > 0 && t->reactor_fd >= 0) {
        t->reactor_polling = 1;
        t->running++;
        int rfd = t->reactor_fd, wfd = t->wake_fd;
        clv_tasks_unlock(t->s);
        clv_io_ev evs[256];
        int nev = clv_reactor_wait(rfd, wfd, UINT64_MAX, evs, 256, 1);
        clv_tasks_lock(t->s);
        t->reactor_polling = 0;
        t->running--;
        clv_tasks_deliver_io(t, evs, nev);
        if (t->ready.len > 1) clv_tasks_wake_all_parked(t);
      }
    }
    if (t->ready.len == 0) {
      if (t->timers.len > 0 && clv_tasks_fire_timers(t, clv_mono_ns()) > 0) continue;
      if (t->nio == 0 && t->timers.len == 0) {
        if (t->running == 0) __builtin_trap(); /* true deadlock */
        clv_tasks_unlock(t->s);
        int searching = clv_tasks_idle(t);
        clv_tasks_lock(t->s);
        if (searching) atomic_fetch_sub_explicit(&t->searching, 1, memory_order_acq_rel);
        continue;
      }
      if (!t->reactor_polling) {
        if (!clv_reactor_open(&t->reactor_fd, &t->wake_fd)) abort();
        t->reactor_polling = 1;
        t->running++;
        uint64_t dl = t->timers.len > 0 ? t->timers.v[0].deadline : UINT64_MAX;
        t->reactor_deadline = dl;
        int rfd = t->reactor_fd, wfd = t->wake_fd;
        clv_tasks_unlock(t->s);
        clv_io_ev evs[256];
        int nev = clv_reactor_wait(rfd, wfd, dl, evs, 256, 0);
        clv_tasks_lock(t->s);
        t->reactor_polling = 0;
        t->running--;
        clv_tasks_deliver_io(t, evs, nev);
        if (t->timers.len > 0) clv_tasks_fire_timers(t, clv_mono_ns());
        if (t->ready.len > 1) clv_tasks_wake_all_parked(t);
        continue;
      }
      clv_tasks_unlock(t->s);
      int searching = clv_tasks_idle(t);
      clv_tasks_lock(t->s);
      if (searching) atomic_fetch_sub_explicit(&t->searching, 1, memory_order_acq_rel);
      continue;
    }
    uint64_t id = clv_ids_pop(&t->ready);
    uint8_t *tbl = clv_tbl(t->s);
    t->running++;
    uint64_t epoch = t->epoch;
    uint8_t *frame = (uint8_t *)(uintptr_t)clv_ld(tbl + 32 * id);
    uint64_t fn = clv_ld(tbl + 32 * id + 8);
    clv_twait = 0;
    clv_tasks_unlock(t->s);
    uint64_t res = t->dispatch(fn, frame, t->s);
    clv_tasks_lock(t->s);
    t->running--;
    tbl = clv_tbl(t->s); /* the poll may have grown the table */
    if (res == 2 || res == 3) {
      if (res == 3) {
        t->epoch++;
        if (t->nany) clv_tasks_wake_any(t);
      }
      uint64_t tag = clv_twait >> CLV_KEY_TAG_SHIFT;
      if (tag == CLV_KEY_TIMER) {
        uint64_t dl = clv_twait & CLV_KEY_VAL_MASK;
        if (dl == 0 || dl <= clv_mono_ns()) {
          clv_ids_push(&t->ready, id);
        } else {
          clv_st(tbl + 32 * id + 24, 1);
          clv_timer_push(&t->timers, dl, id);
          if (t->reactor_polling && dl < t->reactor_deadline) {
            t->reactor_deadline = dl;
            clv_reactor_wake(t->reactor_fd, t->wake_fd);
          }
        }
      } else if (tag == CLV_KEY_IOREAD || tag == CLV_KEY_IOWRITE) {
        int fd = (int)(clv_twait & CLV_KEY_VAL_MASK);
        int want_write = (tag == CLV_KEY_IOWRITE);
        clv_io_slot *slot = clv_reactor_open(&t->reactor_fd, &t->wake_fd)
          ? clv_io_slot_at(&t->io_slots, &t->io_cap, fd) : 0;
        if (!slot || !clv_reactor_arm(t->reactor_fd, fd, slot, want_write)) {
          /* Closed/invalid fd: wake immediately so caller observes error instead of hanging. */
          clv_ids_push(&t->ready, id);
        } else {
          clv_st(tbl + 32 * id + 24, 1);
          if (want_write) clv_io_waiter_push(&slot->wv, &slot->wlen, &slot->wcap, id);
          else clv_io_waiter_push(&slot->rv, &slot->rlen, &slot->rcap, id);
          t->nio++;
        }
      } else {
        /* blocked, unless what it waits on changed after it looked (or, waiting on nothing
         * in particular, anything progressed meanwhile) */
        int changed = clv_twait ? clv_sig_get(t, clv_twait) != clv_twait_seq
                                : t->epoch != epoch;
        if (changed) {
          clv_ids_push(&t->ready, id);
        } else {
          clv_st(tbl + 32 * id + 24, 1);
          if (t->blocked.len == t->bkeycap) {
            if (t->bkeycap > (uint64_t)(SIZE_MAX / (2 * sizeof(uint64_t)))) abort();
            uint64_t nc = t->bkeycap ? 2 * t->bkeycap : 256;
            uint64_t *nb = realloc(t->bkey, (size_t)nc * sizeof(uint64_t));
            if (!nb) abort();
            t->bkey = nb;
            t->bkeycap = nc;
          }
          t->bkey[t->blocked.len] = clv_twait;
          if (!clv_twait) t->nany++;
          clv_ids_push(&t->blocked, id);
        }
      }
    } else {
      t->epoch++;
      if (res == 0) {
        clv_st(tbl + 32 * id + 24, 2);
        /* a finished task: its awaiters may go on, and its scope's end once it was the
         * scope's last task not done (what scopeDone looks for) */
        clv_tasks_signal(((uint64_t)1 << 60) + id);
        uint64_t sc = clv_ld(tbl + 32 * id + 16);
        uint64_t *live = clv_dense_at(&t->live, sc);
        if (--*live == 0) clv_tasks_signal(((uint64_t)2 << 60) + sc);
      } else {
        clv_ids_push(&t->ready, id);
      }
      /* tasks that wait on nothing in particular wake on any progress */
      if (t->nany) clv_tasks_wake_any(t);
    }
  }
  clv_tasks_unlock(t->s);
  clv_tcur = 0;
  pthread_mutex_lock(&t->pm);
  pthread_cond_broadcast(&t->pc);
  pthread_mutex_unlock(&t->pm);
}

/* The helper threads, started on the first run with more than one thread and parked on a
 * condition variable between runs, so a run costs no thread creation. One run at a time
 * uses them; a run on another host thread meanwhile runs on its own thread alone. */
static pthread_mutex_t clv_tq_mu = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t clv_tq_go = PTHREAD_COND_INITIALIZER;   /* a run started */
static pthread_cond_t clv_tq_out = PTHREAD_COND_INITIALIZER;  /* the last helper left it */
static pthread_mutex_t clv_tq_root = PTHREAD_MUTEX_INITIALIZER;
static pthread_once_t clv_tq_once = PTHREAD_ONCE_INIT;
static clv_tasks_t *clv_tq_run; /* the run helpers may join, under clv_tq_mu */
static uint64_t clv_tq_gen;
static unsigned clv_tq_inside;

static void *clv_tq_main(void *arg) {
  (void)arg;
  uint64_t seen = 0;
  pthread_mutex_lock(&clv_tq_mu);
  for (;;) {
    while (!clv_tq_run || clv_tq_gen == seen) pthread_cond_wait(&clv_tq_go, &clv_tq_mu);
    seen = clv_tq_gen;
    clv_tasks_t *t = clv_tq_run;
    clv_tq_inside++;
    pthread_mutex_unlock(&clv_tq_mu);
    clv_tasks_loop(t);
    pthread_mutex_lock(&clv_tq_mu);
    if (--clv_tq_inside == 0) pthread_cond_signal(&clv_tq_out);
  }
  return 0;
}

static void clv_tq_start(void) {
  unsigned n = clv_rt_threads();
  pthread_attr_t a;
  pthread_attr_init(&a);
  pthread_attr_setdetachstate(&a, PTHREAD_CREATE_DETACHED);
  pthread_attr_setstacksize(&a, (size_t)64 << 20);
  for (unsigned k = 1; k < n; k++) {
    pthread_t th;
    if (pthread_create(&th, &a, clv_tq_main, 0) != 0) break;
  }
  pthread_attr_destroy(&a);
}

void clv_tasks_run(uint8_t *s, clv_dispatch_fn dispatch) {
  clv_tasks_t t;
  __builtin_memset(&t, 0, sizeof t);
  t.s = s;
  t.dispatch = dispatch;
  t.reactor_fd = -1;
  t.wake_fd = -1;
  t.reactor_deadline = UINT64_MAX;
  atomic_init(&t.avail, 0);
  atomic_init(&t.nrun, 1);
  atomic_init(&t.astop, 0);
  atomic_init(&t.searching, 0);
  atomic_init(&t.sleepers, 0);
  atomic_init(&t.spinning, 0);
  pthread_mutex_init(&t.pm, 0);
  pthread_cond_init(&t.pc, 0);
  int pooled = clv_rt_threads() > 1 && pthread_mutex_trylock(&clv_tq_root) == 0;
  t.multi = pooled;
  if (pooled) {
    pthread_once(&clv_tq_once, clv_tq_start);
    pthread_mutex_lock(&clv_tq_mu);
    clv_tq_run = &t;
    clv_tq_gen++;
    pthread_cond_broadcast(&clv_tq_go);
    pthread_mutex_unlock(&clv_tq_mu);
  }
  clv_tasks_loop(&t);
  if (pooled) {
    pthread_mutex_lock(&clv_tq_mu);
    clv_tq_run = 0;
    while (clv_tq_inside) pthread_cond_wait(&clv_tq_out, &clv_tq_mu);
    pthread_mutex_unlock(&clv_tq_mu);
    pthread_mutex_unlock(&clv_tq_root);
  }
  if (t.wake_fd >= 0) close(t.wake_fd);
  if (t.reactor_fd >= 0) close(t.reactor_fd);
  clv_io_slots_free(t.io_slots, t.io_cap);
  free(t.timers.v);
  free(t.ready.v);
  free(t.blocked.v);
  free(t.bkey);
  free(t.sigs.k);
  free(t.sigs.v);
  free(t.live.v);
  free(t.tsig.v);
  free(t.ssig.v);
  pthread_cond_destroy(&t.pc);
  pthread_mutex_destroy(&t.pm);
}

#else /* CLEVER_RT_SEQUENTIAL */

void clv_par_for(uint64_t count, void *ctx, void (*fn)(void *ctx, uint64_t lo, uint64_t hi)) {
  fn(ctx, 0, count);
}

unsigned clv_rt_threads(void) { return 1; }

typedef uint64_t (*clv_dispatch_fn)(uint64_t fn, uint8_t *frame, uint8_t *s);

typedef struct {
  uint64_t *v;
  uint64_t head, len, cap;
} clv_seq_ids;

static void clv_seq_ids_push(clv_seq_ids *q, uint64_t id) {
  if (q->len == q->cap) {
    if (q->cap > (uint64_t)(SIZE_MAX / (2 * sizeof *q->v))) abort();
    uint64_t c = q->cap ? 2 * q->cap : 256;
    uint64_t *v = malloc((size_t)c * sizeof *v);
    if (!v) abort();
    for (uint64_t k = 0; k < q->len; k++) v[k] = q->v[(q->head + k) % (q->cap ? q->cap : 1)];
    free(q->v);
    q->v = v;
    q->head = 0;
    q->cap = c;
  }
  q->v[(q->head + q->len) % q->cap] = id;
  q->len++;
}

static uint64_t clv_seq_ids_pop(clv_seq_ids *q) {
  uint64_t id = q->v[q->head];
  q->head = (q->head + 1) % q->cap;
  q->len--;
  return id;
}

typedef struct {
  uint64_t *k, *v;
  uint64_t cap, len;
} clv_seq_keymap;

static uint64_t *clv_seq_keymap_slot(clv_seq_keymap *m, uint64_t key) {
  uint64_t h = key * 0x9E3779B97F4A7C15u;
  for (uint64_t i = h >> 40;; i++) {
    uint64_t *k = &m->k[i & (m->cap - 1)];
    if (*k == key || *k == 0) return k;
  }
}

static uint64_t clv_seq_keymap_get(clv_seq_keymap *m, uint64_t key) {
  if (!m->cap) return 0;
  uint64_t *k = clv_seq_keymap_slot(m, key);
  return *k == key ? m->v[k - m->k] : 0;
}

static uint64_t *clv_seq_keymap_at(clv_seq_keymap *m, uint64_t key) {
  if (m->len >= UINT64_MAX / 2) abort();
  if (2 * (m->len + 1) > m->cap) {
    if (m->cap > (uint64_t)(SIZE_MAX / (2 * sizeof(uint64_t)))) abort();
    clv_seq_keymap o = *m;
    m->cap = o.cap ? 2 * o.cap : 256;
    m->k = calloc((size_t)m->cap, sizeof(uint64_t));
    m->v = calloc((size_t)m->cap, sizeof(uint64_t));
    if (!m->k || !m->v) abort();
    m->len = 0;
    for (uint64_t i = 0; i < o.cap; i++)
      if (o.k[i]) {
        uint64_t *k = clv_seq_keymap_slot(m, o.k[i]);
        *k = o.k[i];
        m->v[k - m->k] = o.v[i];
        m->len++;
      }
    free(o.k);
    free(o.v);
  }
  uint64_t *k = clv_seq_keymap_slot(m, key);
  if (*k == 0) { *k = key; m->v[k - m->k] = 0; m->len++; }
  return &m->v[k - m->k];
}

typedef struct {
  uint64_t *v;
  uint64_t cap;
} clv_seq_dense;

static uint64_t *clv_seq_dense_at(clv_seq_dense *d, uint64_t i) {
  if (i >= d->cap) {
    if (i >= (uint64_t)(SIZE_MAX / sizeof(uint64_t))) abort();
    uint64_t c = d->cap ? d->cap : 256;
    while (c <= i) {
      if (c > (uint64_t)(SIZE_MAX / (2 * sizeof(uint64_t)))) {
        c = i + 1;
        break;
      }
      c *= 2;
    }
    uint64_t *v = realloc(d->v, (size_t)c * sizeof(uint64_t));
    if (!v) abort();
    __builtin_memset(v + d->cap, 0, (size_t)(c - d->cap) * sizeof(uint64_t));
    d->v = v;
    d->cap = c;
  }
  return &d->v[i];
}

typedef struct {
  uint8_t *s;
  clv_dispatch_fn dispatch;
  clv_seq_ids ready, blocked;
  uint64_t *bkey;
  uint64_t bkeycap, nany;
  clv_seq_keymap sigs;
  clv_seq_dense tsig, ssig, live;
  clv_timer_heap timers;
  clv_io_slot *io_slots;
  uint64_t io_cap, nio;
  int reactor_fd, wake_fd;
  uint64_t known, epoch, sigseq;
} clv_seq_tasks_t;

static clv_seq_tasks_t *clv_seq_tcur;
static uint64_t clv_seq_twait, clv_seq_twait_seq;

static inline uint64_t clv_seq_ld(const uint8_t *p) { uint64_t v; __builtin_memcpy(&v, p, 8); return v; }
static inline void clv_seq_st(uint8_t *p, uint64_t v) { __builtin_memcpy(p, &v, 8); }
static inline uint8_t *clv_seq_tbl(const uint8_t *s) { return (uint8_t *)(uintptr_t)clv_seq_ld(s + 24); }

static uint64_t clv_seq_sig_get(clv_seq_tasks_t *t, uint64_t key) {
  uint64_t tag = key >> 60, i = key & (((uint64_t)1 << 60) - 1);
  if (tag == 1) return i < t->tsig.cap ? t->tsig.v[i] : 0;
  if (tag == 2) return i < t->ssig.cap ? t->ssig.v[i] : 0;
  return clv_seq_keymap_get(&t->sigs, key);
}

static uint64_t *clv_seq_sig_at(clv_seq_tasks_t *t, uint64_t key) {
  uint64_t tag = key >> 60, i = key & (((uint64_t)1 << 60) - 1);
  if (tag == 1) return clv_seq_dense_at(&t->tsig, i);
  if (tag == 2) return clv_seq_dense_at(&t->ssig, i);
  return clv_seq_keymap_at(&t->sigs, key);
}

static void clv_seq_absorb(clv_seq_tasks_t *t) {
  uint64_t n = clv_seq_ld(t->s + 8);
  if (t->known == n) return;
  uint8_t *tbl = clv_seq_tbl(t->s);
  for (; t->known < n; t->known++)
    if (clv_seq_ld(tbl + 32 * t->known + 24) == 0) {
      clv_seq_ids_push(&t->ready, t->known);
      (*clv_seq_dense_at(&t->live, clv_seq_ld(tbl + 32 * t->known + 16)))++;
    }
}

static void clv_seq_wake(clv_seq_tasks_t *t, uint64_t key) {
  uint8_t *tbl = clv_seq_tbl(t->s);
  uint64_t k = 0;
  for (uint64_t i = 0; i < t->blocked.len; i++) {
    uint64_t id = t->blocked.v[i], bk = t->bkey[i];
    if (key == 0 || bk == 0 || bk == key) {
      clv_seq_st(tbl + 32 * id + 24, 0);
      clv_seq_ids_push(&t->ready, id);
    } else {
      t->blocked.v[k] = id;
      t->bkey[k++] = bk;
    }
  }
  t->blocked.len = k;
  t->nany = 0;
}

static void clv_seq_wake_one(clv_seq_tasks_t *t, uint64_t key) {
  uint8_t *tbl = clv_seq_tbl(t->s);
  uint64_t k = 0;
  int woke = 0;
  for (uint64_t i = 0; i < t->blocked.len; i++) {
    uint64_t id = t->blocked.v[i], bk = t->bkey[i];
    if (bk == 0 || (bk == key && !woke)) {
      woke |= bk == key;
      clv_seq_st(tbl + 32 * id + 24, 0);
      clv_seq_ids_push(&t->ready, id);
    } else {
      t->blocked.v[k] = id;
      t->bkey[k++] = bk;
    }
  }
  t->blocked.len = k;
  t->nany = 0;
}

void clv_tasks_lock(void *s) { (void)s; }
void clv_tasks_unlock(void *s) { (void)s; }

void clv_tasks_wait_key(uint64_t key) {
  clv_seq_tasks_t *t = clv_seq_tcur;
  if (!t) return;
  clv_seq_twait = key;
  clv_seq_twait_seq = clv_seq_sig_get(t, key);
}

void clv_tasks_signal(uint64_t key) {
  clv_seq_tasks_t *t = clv_seq_tcur;
  if (!t) return;
  *clv_seq_sig_at(t, key) = ++t->sigseq;
  if (!t->blocked.len) return;
  uint64_t tag = key >> 60;
  if (tag == 3 || tag == 4) clv_seq_wake_one(t, key);
  else clv_seq_wake(t, key);
}

static void clv_seq_wake_any(clv_seq_tasks_t *t) {
  uint8_t *tbl = clv_seq_tbl(t->s);
  uint64_t k = 0;
  for (uint64_t i = 0; i < t->blocked.len; i++) {
    uint64_t id = t->blocked.v[i], bk = t->bkey[i];
    if (bk == 0) {
      clv_seq_st(tbl + 32 * id + 24, 0);
      clv_seq_ids_push(&t->ready, id);
    } else {
      t->blocked.v[k] = id;
      t->bkey[k++] = bk;
    }
  }
  t->blocked.len = k;
  t->nany = 0;
}

static uint64_t clv_seq_fire_timers(clv_seq_tasks_t *t, uint64_t now) {
  uint8_t *tbl = clv_seq_tbl(t->s);
  uint64_t woke = 0;
  while (t->timers.len > 0 && t->timers.v[0].deadline <= now) {
    clv_timer_t tm = clv_timer_pop(&t->timers);
    clv_seq_st(tbl + 32 * tm.id + 24, 0);
    clv_seq_ids_push(&t->ready, tm.id);
    woke++;
  }
  return woke;
}

static void clv_seq_deliver_io(clv_seq_tasks_t *t, const clv_io_ev *evs, int nev) {
  if (nev <= 0) return;
  uint8_t *tbl = clv_seq_tbl(t->s);
  for (int i = 0; i < nev; i++) {
    int fd = evs[i].fd;
    if (fd < 0 || (uint64_t)fd >= t->io_cap) continue;
    clv_io_slot *slot = &t->io_slots[fd];
    uint8_t m = evs[i].mask;
#ifdef __linux__
    slot->armed = 0;
#else
    if (m & 1u) slot->armed &= (uint8_t)~1u;
    if (m & 2u) slot->armed &= (uint8_t)~2u;
#endif
    if (m & 1u) {
      for (uint64_t j = 0; j < slot->rlen; j++) {
        uint64_t id = slot->rv[j];
        clv_seq_st(tbl + 32 * id + 24, 0);
        clv_seq_ids_push(&t->ready, id);
      }
      t->nio -= slot->rlen;
      slot->rlen = 0;
    }
    if (m & 2u) {
      for (uint64_t j = 0; j < slot->wlen; j++) {
        uint64_t id = slot->wv[j];
        clv_seq_st(tbl + 32 * id + 24, 0);
        clv_seq_ids_push(&t->ready, id);
      }
      t->nio -= slot->wlen;
      slot->wlen = 0;
    }
#ifdef __linux__
    if (slot->rlen > 0 && !clv_reactor_arm(t->reactor_fd, fd, slot, 0)) {
      for (uint64_t j = 0; j < slot->rlen; j++) {
        uint64_t id = slot->rv[j];
        clv_seq_st(tbl + 32 * id + 24, 0);
        clv_seq_ids_push(&t->ready, id);
      }
      t->nio -= slot->rlen;
      slot->rlen = 0;
    }
    if (slot->wlen > 0 && !clv_reactor_arm(t->reactor_fd, fd, slot, 1)) {
      for (uint64_t j = 0; j < slot->wlen; j++) {
        uint64_t id = slot->wv[j];
        clv_seq_st(tbl + 32 * id + 24, 0);
        clv_seq_ids_push(&t->ready, id);
      }
      t->nio -= slot->wlen;
      slot->wlen = 0;
    }
#endif
  }
}

void clv_tasks_run(uint8_t *s, clv_dispatch_fn dispatch) {
  clv_seq_tasks_t t;
  __builtin_memset(&t, 0, sizeof t);
  t.s = s;
  t.dispatch = dispatch;
  t.reactor_fd = -1;
  t.wake_fd = -1;
  clv_seq_tasks_t *prev = clv_seq_tcur;
  clv_seq_tcur = &t;
  for (;;) {
    clv_seq_absorb(&t);
    if (clv_seq_ld(clv_seq_tbl(t.s) + 24) >= 2) break;
    if (t.ready.len == 0) {
      if (t.timers.len > 0 && clv_seq_fire_timers(&t, clv_mono_ns()) > 0) continue;
      if (t.nio == 0 && t.timers.len == 0) __builtin_trap(); /* deadlock */
      if (!clv_reactor_open(&t.reactor_fd, &t.wake_fd)) abort();
      uint64_t dl = t.timers.len > 0 ? t.timers.v[0].deadline : UINT64_MAX;
      clv_io_ev evs[256];
      int nev = clv_reactor_wait(t.reactor_fd, t.wake_fd, dl, evs, 256, 0);
      clv_seq_deliver_io(&t, evs, nev);
      if (t.timers.len > 0) clv_seq_fire_timers(&t, clv_mono_ns());
      continue;
    }
    uint64_t id = clv_seq_ids_pop(&t.ready);
    uint8_t *tbl = clv_seq_tbl(t.s);
    uint64_t epoch = t.epoch;
    uint8_t *frame = (uint8_t *)(uintptr_t)clv_seq_ld(tbl + 32 * id);
    uint64_t fn = clv_seq_ld(tbl + 32 * id + 8);
    clv_seq_twait = 0;
    uint64_t res = t.dispatch(fn, frame, t.s);
    tbl = clv_seq_tbl(t.s);
    if (res == 2 || res == 3) {
      if (res == 3) {
        t.epoch++;
        if (t.nany) clv_seq_wake_any(&t);
      }
      uint64_t tag = clv_seq_twait >> CLV_KEY_TAG_SHIFT;
      if (tag == CLV_KEY_TIMER) {
        uint64_t dl = clv_seq_twait & CLV_KEY_VAL_MASK;
        if (dl == 0 || dl <= clv_mono_ns()) {
          clv_seq_ids_push(&t.ready, id);
        } else {
          clv_seq_st(tbl + 32 * id + 24, 1);
          clv_timer_push(&t.timers, dl, id);
        }
      } else if (tag == CLV_KEY_IOREAD || tag == CLV_KEY_IOWRITE) {
        int fd = (int)(clv_seq_twait & CLV_KEY_VAL_MASK);
        int want_write = (tag == CLV_KEY_IOWRITE);
        clv_io_slot *slot = clv_reactor_open(&t.reactor_fd, &t.wake_fd)
          ? clv_io_slot_at(&t.io_slots, &t.io_cap, fd) : 0;
        if (!slot || !clv_reactor_arm(t.reactor_fd, fd, slot, want_write)) {
          clv_seq_ids_push(&t.ready, id);
        } else {
          clv_seq_st(tbl + 32 * id + 24, 1);
          if (want_write) clv_io_waiter_push(&slot->wv, &slot->wlen, &slot->wcap, id);
          else clv_io_waiter_push(&slot->rv, &slot->rlen, &slot->rcap, id);
          t.nio++;
        }
      } else {
        int changed = clv_seq_twait ? clv_seq_sig_get(&t, clv_seq_twait) != clv_seq_twait_seq
                                    : t.epoch != epoch;
        if (changed) {
          clv_seq_ids_push(&t.ready, id);
        } else {
          clv_seq_st(tbl + 32 * id + 24, 1);
          if (t.blocked.len == t.bkeycap) {
            if (t.bkeycap > (uint64_t)(SIZE_MAX / (2 * sizeof(uint64_t)))) abort();
            uint64_t nc = t.bkeycap ? 2 * t.bkeycap : 256;
            uint64_t *nb = realloc(t.bkey, (size_t)nc * sizeof(uint64_t));
            if (!nb) abort();
            t.bkey = nb;
            t.bkeycap = nc;
          }
          t.bkey[t.blocked.len] = clv_seq_twait;
          if (!clv_seq_twait) t.nany++;
          clv_seq_ids_push(&t.blocked, id);
        }
      }
    } else {
      t.epoch++;
      if (res == 0) {
        clv_seq_st(tbl + 32 * id + 24, 2);
        clv_tasks_signal(((uint64_t)1 << 60) + id);
        uint64_t sc = clv_seq_ld(tbl + 32 * id + 16);
        uint64_t *live = clv_seq_dense_at(&t.live, sc);
        if (--*live == 0) clv_tasks_signal(((uint64_t)2 << 60) + sc);
      } else {
        clv_seq_ids_push(&t.ready, id);
      }
      if (t.nany) clv_seq_wake_any(&t);
    }
  }
  clv_seq_tcur = prev;
  if (t.wake_fd >= 0) close(t.wake_fd);
  if (t.reactor_fd >= 0) close(t.reactor_fd);
  clv_io_slots_free(t.io_slots, t.io_cap);
  free(t.timers.v);
  free(t.ready.v);
  free(t.blocked.v);
  free(t.bkey);
  free(t.sigs.k);
  free(t.sigs.v);
  free(t.live.v);
  free(t.tsig.v);
  free(t.ssig.v);
}

#endif
