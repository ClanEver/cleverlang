/* Clever runtime: the CPU launch of `par for` (SPEC-v1 §10.4). C11, no dependencies beyond
 * the C library, pthreads and, on macOS, libdispatch.
 *
 * A module compiled by `clever c` that uses `par for` declares `clv_par_for` itself and
 * must be linked with runtime/clever_rt.c; every other module is self-contained. */
#ifndef CLEVER_RT_H
#define CLEVER_RT_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Run fn(ctx, lo, hi) over a partition of 0 .. count-1 into ranges [lo, hi), possibly on
 * several threads at once, and return when every range has run. fn must be safe to call
 * concurrently on disjoint ranges; the code `clever c` emits for a `par for` is.
 *
 * Runs fn(ctx, 0, count) on the calling thread when count <= 1, when called from inside
 * a range of another clv_par_for, when CLEVER_THREADS=1, when another thread is using the
 * pool, or in a build with -DCLEVER_RT_SEQUENTIAL. */
void clv_par_for(uint64_t count, void *ctx, void (*fn)(void *ctx, uint64_t lo, uint64_t hi));

/* The number of threads clv_par_for plans for: CLEVER_THREADS if it is set to a positive
 * number, the number of online CPUs otherwise (1 in a sequential build). */
unsigned clv_rt_threads(void);

/* Multi-core (or sequential under -DCLEVER_RT_SEQUENTIAL) suspend-task executor
 * (SPEC-v3 §10.9 C5). */
void clv_tasks_lock(void *s);
void clv_tasks_unlock(void *s);
void clv_tasks_wait_key(uint64_t key);
void clv_tasks_signal(uint64_t key);
void clv_tasks_fd_closed(int fd);
void clv_tasks_run(uint8_t *s, uint64_t (*dispatch)(uint64_t fn, uint8_t *frame, uint8_t *s));

#ifdef __cplusplus
}
#endif

#endif
