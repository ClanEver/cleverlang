/* Clever heap runtime (SPEC-v3 §2.4, §2.5): the two primitives `Inst.halloc` and
 * `Inst.hfree`. Everything else about heap values (reference counts, copy-on-write, growth,
 * drops) is ordinary code that Lower generates, so this file is all a backend needs.
 *
 * The C backend prints this file into every translation unit that allocates, after
 * `#define CLV_HEAP_LIMIT <bytes>` (the program's `@limits(heap = ..)`, default 64 MiB).
 *
 * Accounting. `clv_heap_used` is the abstract `heapUsed` of SPEC-v3 §2.4: a block of `s`
 * bytes costs `alignUp(s, 16) + 16`, whatever the real allocator spends. An allocation that
 * would take it above CLV_HEAP_LIMIT is the trap `out of memory` (`__builtin_trap()`), at
 * exactly the allocation where the interpreter traps. A real allocation failure below the
 * limit is a runtime abort (an undersized host), never a trap.
 *
 * Native: calloc/free, with the block size in a 16-byte prefix (for the accounting at
 * free). wasm32 (freestanding): size-class free lists (powers of two from 32 bytes) over a
 * region that starts at the end of linear memory at the first allocation and grows with
 * `memory.grow`, so buffers a host placed above `__heap_base` before calling in are never
 * reused. Blocks are 16-byte aligned and zero-filled.
 */
#ifndef CLV_HEAP_LIMIT
#define CLV_HEAP_LIMIT (UINT64_C(64) << 20)
#endif

static uint64_t clv_heap_used;

static inline __attribute__((unused)) uint64_t clv_heap_cost(uint64_t s) {
  return ((s + 15u) & ~(uint64_t)15u) + 16u;
}

#if defined(__wasm32__)

static uintptr_t clv_heap_top, clv_heap_end;
static uint8_t *clv_heap_free[32];

static __attribute__((noinline)) void clv_heap_abort(void) { __builtin_trap(); }

static __attribute__((unused)) uint8_t *clv_halloc(uint64_t size, uint32_t align) {
  (void)align;
  if (size > CLV_HEAP_LIMIT || clv_heap_used + clv_heap_cost(size) > CLV_HEAP_LIMIT)
    __builtin_trap();
  clv_heap_used += clv_heap_cost(size);
  uint64_t total = size + 16u;
  unsigned k = 5;
  while (((uint64_t)1 << k) < total) k++;
  if (k >= 32) clv_heap_abort();
  uint8_t *blk = clv_heap_free[k];
  if (blk) {
    clv_heap_free[k] = *(uint8_t **)(blk + 16);
    __builtin_memset(blk, 0, (size_t)1 << k);
  } else {
    if (clv_heap_top == 0) {
      clv_heap_top = clv_heap_end = (uintptr_t)__builtin_wasm_memory_size(0) * 65536u;
    }
    uintptr_t need = (uintptr_t)1 << k;
    if (clv_heap_end - clv_heap_top < need) {
      uintptr_t pages = (need - (clv_heap_end - clv_heap_top) + 65535u) / 65536u;
      if (__builtin_wasm_memory_grow(0, pages) == (uintptr_t)-1) clv_heap_abort();
      clv_heap_end += pages * 65536u;
    }
    blk = (uint8_t *)clv_heap_top;
    clv_heap_top += need;
  }
  /* prefix: the size class, then the requested size (for the accounting at free) */
  *(uint32_t *)blk = k;
  __builtin_memcpy(blk + 8, &size, 8);
  return blk + 16;
}

static __attribute__((unused)) void clv_hfree(uint8_t *p) {
  uint8_t *blk = p - 16;
  unsigned k = *(uint32_t *)blk;
  uint64_t size;
  __builtin_memcpy(&size, blk + 8, 8);
  clv_heap_used -= clv_heap_cost(size);
  *(uint8_t **)(blk + 16) = clv_heap_free[k];
  clv_heap_free[k] = blk;
}

#else

#include <stdlib.h>

/* A module whose suspend tasks run on several threads (SPEC-v3 §10.9 C5; the C backend
 * defines CLV_HEAP_TASKS for it, CLEVER_SIM turns it off) counts with atomic operations:
 * the check and the addition are one compare-and-swap, so the limit holds; which
 * allocation of which task crosses it then depends on the schedule (§10.2). */
#if defined(CLV_HEAP_TASKS) && !defined(CLEVER_SIM) && !defined(CLEVER_RT_SEQUENTIAL)
#define CLV_HEAP_ATOMIC 1
#endif

static __attribute__((unused)) uint8_t *clv_halloc(uint64_t size, uint32_t align) {
  (void)align;
  if (size > CLV_HEAP_LIMIT) __builtin_trap();
#ifdef CLV_HEAP_ATOMIC
  uint64_t old = __atomic_load_n(&clv_heap_used, __ATOMIC_RELAXED);
  do {
    if (old + clv_heap_cost(size) > CLV_HEAP_LIMIT) __builtin_trap();
  } while (!__atomic_compare_exchange_n(&clv_heap_used, &old, old + clv_heap_cost(size), 1,
                                        __ATOMIC_RELAXED, __ATOMIC_RELAXED));
#else
  if (clv_heap_used + clv_heap_cost(size) > CLV_HEAP_LIMIT) __builtin_trap();
  clv_heap_used += clv_heap_cost(size);
#endif
  uint8_t *raw = (uint8_t *)calloc(1, (size_t)size + 16u);
  if (!raw) abort();
  __builtin_memcpy(raw, &size, 8);
  return raw + 16;
}

static __attribute__((unused)) void clv_hfree(uint8_t *p) {
  uint64_t size;
  __builtin_memcpy(&size, p - 16, 8);
#ifdef CLV_HEAP_ATOMIC
  __atomic_fetch_sub(&clv_heap_used, clv_heap_cost(size), __ATOMIC_RELAXED);
#else
  clv_heap_used -= clv_heap_cost(size);
#endif
  free(p - 16);
}

#endif
