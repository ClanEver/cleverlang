/* Clever heap runtime for long-running hosts (SPEC-v3 §2.4): printed instead of
 * runtime/clever_heap.h into a unit built with `--trap=return` or `--heap=host`, after
 * `#define CLV_HEAP_LIMIT <bytes>` and the trap flag of the unit (`clv_trap_set`,
 * `CLV_STATUS_OUT_OF_MEMORY`, defined by the C backend when CLV_TRAP_RETURN is set).
 *
 * The accounting is the one of clever_heap.h: a block of `s` bytes costs
 * `alignUp(s, 16) + 16`, and an allocation that would take `clv_heap_used` above the limit
 * is the trap `out of memory`, at the same allocation as everywhere else. With
 * CLV_TRAP_RETURN that trap sets the trap flag and returns NULL (the generated code returns
 * from every function after the call); otherwise it is `__builtin_trap()`.
 *
 * `clv_heap_reset()` frees every live block and sets `clv_heap_used` back to 0, its value
 * right after initialisation (no block is allocated before the first call); `clv_reset()`
 * calls it. So the `out of memory` point of a request never depends on earlier requests that
 * trapped.
 *
 * Allocators:
 * - wasm32 with the builtin heap (`--trap=return` alone): the size-class free lists of
 *   clever_heap.h over memory grown with `memory.grow`, from the end of linear memory at the
 *   first allocation; a reset empties the free lists and starts again at that point.
 * - `--heap=host` (wasm32 only, Substrate): every block comes from the host's
 *   `ext_allocator_malloc_version_1` and goes back with `ext_allocator_free_version_1`
 *   (imports of module `env`); live blocks are kept on a doubly linked list in a 32-byte
 *   prefix (size, previous, next), which a reset walks.
 * - native C: calloc/free, with the same list.
 * A real allocation failure below the limit is a runtime abort (an undersized host), never a
 * trap.
 *
 * `clv_hrealloc(p, size)` (`Inst.hrealloc`) is the one of clever_heap.h: the block resized,
 * its new bytes unspecified (0xA5 under `-DCLEVER_HEAP_POISON`), counted and trapping
 * exactly as `halloc(size)` then `hfree(p)`; `p = 0` is a fresh block, nothing cleared. The
 * builtin wasm32 heap keeps a block where it is while it fits its power of two; the native
 * list reallocates and relinks; `--heap=host` (no realloc import) allocates, copies and frees.
 */
#ifndef CLV_HEAP_LIMIT
#define CLV_HEAP_LIMIT (UINT64_C(64) << 20)
#endif

#ifdef CLV_TRAP_RETURN
#define CLV_HEAP_OOM() do { clv_trap_set(CLV_STATUS_OUT_OF_MEMORY); return 0; } while (0)
#else
#define CLV_HEAP_OOM() __builtin_trap()
#endif

#ifdef CLEVER_HEAP_POISON
#define CLV_POISON(p, n) __builtin_memset((p), 0xA5, (size_t)(n))
#else
#define CLV_POISON(p, n) ((void)0)
#endif

static uint64_t clv_heap_used;

static inline __attribute__((unused)) uint64_t clv_heap_cost(uint64_t s) {
  return ((s + 15u) & ~(uint64_t)15u) + 16u;
}

#if defined(__wasm32__) && !defined(CLV_HEAP_HOST)

static uintptr_t clv_heap_start, clv_heap_top, clv_heap_end;
static uint8_t *clv_heap_free[32];

static __attribute__((noinline)) void clv_heap_abort(void) { __builtin_trap(); }

/* A block of `size` bytes (not counted here): zero-filled when `zero`, else unspecified. */
static uint8_t *clv_wblock(uint64_t size, int zero) {
  uint64_t total = size + 16u;
  unsigned k = 5;
  while (((uint64_t)1 << k) < total) k++;
  if (k >= 32) clv_heap_abort();
  uint8_t *blk = clv_heap_free[k];
  if (blk) {
    clv_heap_free[k] = *(uint8_t **)(blk + 16);
    if (zero) __builtin_memset(blk, 0, (size_t)1 << k);
    else CLV_POISON(blk + 16, ((size_t)1 << k) - 16u);
  } else {
    if (clv_heap_top == 0) {
      clv_heap_start = clv_heap_top = clv_heap_end =
        (uintptr_t)__builtin_wasm_memory_size(0) * 65536u;
    }
    uintptr_t need = (uintptr_t)1 << k;
    if (clv_heap_end - clv_heap_top < need) {
      uintptr_t pages = (need - (clv_heap_end - clv_heap_top) + 65535u) / 65536u;
      if (__builtin_wasm_memory_grow(0, pages) == (uintptr_t)-1) clv_heap_abort();
      clv_heap_end += pages * 65536u;
    }
    blk = (uint8_t *)clv_heap_top;
    clv_heap_top += need;
    /* memory reused after a reset is not fresh: clear it */
    if (zero) __builtin_memset(blk, 0, (size_t)need);
    else CLV_POISON(blk + 16, need - 16u);
  }
  *(uint32_t *)blk = k;
  __builtin_memcpy(blk + 8, &size, 8);
  return blk + 16;
}

static __attribute__((unused)) uint8_t *clv_halloc(uint64_t size, uint32_t align) {
  (void)align;
  if (size > CLV_HEAP_LIMIT || clv_heap_used + clv_heap_cost(size) > CLV_HEAP_LIMIT)
    CLV_HEAP_OOM();
  clv_heap_used += clv_heap_cost(size);
  return clv_wblock(size, 1);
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

static __attribute__((unused)) uint8_t *clv_hrealloc(uint8_t *p, uint64_t size) {
  if (size > CLV_HEAP_LIMIT || clv_heap_used + clv_heap_cost(size) > CLV_HEAP_LIMIT)
    CLV_HEAP_OOM();
  if (!p) {
    clv_heap_used += clv_heap_cost(size);
    return clv_wblock(size, 0);
  }
  uint8_t *blk = p - 16;
  unsigned k = *(uint32_t *)blk;
  uint64_t old;
  __builtin_memcpy(&old, blk + 8, 8);
  clv_heap_used = clv_heap_used + clv_heap_cost(size) - clv_heap_cost(old);
  if (size + 16u <= ((uint64_t)1 << k)) {
    __builtin_memcpy(blk + 8, &size, 8);
    if (size > old) CLV_POISON(p + old, size - old);
    return p;
  }
  uint8_t *n = clv_wblock(size, 0);
  __builtin_memcpy(n, p, (size_t)(old < size ? old : size));
  *(uint8_t **)(blk + 16) = clv_heap_free[k];
  clv_heap_free[k] = blk;
  return n;
}

static __attribute__((unused)) void clv_heap_reset(void) {
  for (unsigned k = 0; k < 32; k++) clv_heap_free[k] = 0;
  clv_heap_top = clv_heap_start;
  clv_heap_used = 0;
}

#else

#if defined(CLV_HEAP_HOST)
#if !defined(__wasm32__)
#error "Clever: --heap=host is for wasm32 (the Substrate allocator imports)"
#endif
__attribute__((import_module("env"), import_name("ext_allocator_malloc_version_1")))
extern uint32_t clv_host_malloc(uint32_t size);
__attribute__((import_module("env"), import_name("ext_allocator_free_version_1")))
extern void clv_host_free(uint32_t ptr);
/* `n` bytes from the host: zero-filled when `zero` */
static inline uint8_t *clv_raw_alloc(uint64_t n, int zero) {
  if (n > UINT32_MAX) return 0;
  uint8_t *p = (uint8_t *)(uintptr_t)clv_host_malloc((uint32_t)n);
  if (p && zero) __builtin_memset(p, 0, (size_t)n);
  return p;
}
static inline void clv_raw_free(uint8_t *p) { clv_host_free((uint32_t)(uintptr_t)p); }
/* `n` bytes holding the first `keep` of `p` (freed): no realloc import, so a copy */
static inline uint8_t *clv_raw_realloc(uint8_t *p, uint64_t keep, uint64_t n) {
  uint8_t *q = clv_raw_alloc(n, 0);
  if (!q) return 0;
  __builtin_memcpy(q, p, (size_t)keep);
  clv_raw_free(p);
  return q;
}
#else
#include <stdlib.h>
static inline uint8_t *clv_raw_alloc(uint64_t n, int zero) {
  return (uint8_t *)(zero ? calloc(1, (size_t)n) : malloc((size_t)n));
}
static inline void clv_raw_free(uint8_t *p) { free(p); }
static inline uint8_t *clv_raw_realloc(uint8_t *p, uint64_t keep, uint64_t n) {
  (void)keep;
  return (uint8_t *)realloc(p, (size_t)n);
}
#endif

/* The live blocks: a doubly linked list through the 32-byte prefix {size, prev, next, 0}. */
static uint8_t *clv_heap_live;

static inline uint8_t *clv_blk_get(uint8_t *b, unsigned k) {
  uint64_t v;
  __builtin_memcpy(&v, b + 8 * k, 8);
  return (uint8_t *)(uintptr_t)v;
}
static inline void clv_blk_set(uint8_t *b, unsigned k, uint8_t *p) {
  uint64_t v = (uint64_t)(uintptr_t)p;
  __builtin_memcpy(b + 8 * k, &v, 8);
}

static __attribute__((unused)) uint8_t *clv_halloc(uint64_t size, uint32_t align) {
  (void)align;
  if (size > CLV_HEAP_LIMIT || clv_heap_used + clv_heap_cost(size) > CLV_HEAP_LIMIT)
    CLV_HEAP_OOM();
  uint8_t *raw = clv_raw_alloc(size + 32u, 1);
  if (!raw) __builtin_trap();  /* a real allocation failure below the limit: undersized host */
  clv_heap_used += clv_heap_cost(size);
  __builtin_memcpy(raw, &size, 8);
  clv_blk_set(raw, 1, 0);
  clv_blk_set(raw, 2, clv_heap_live);
  if (clv_heap_live) clv_blk_set(clv_heap_live, 1, raw);
  clv_heap_live = raw;
  return raw + 32;
}

static __attribute__((unused)) void clv_hfree(uint8_t *p) {
  uint8_t *raw = p - 32;
  uint64_t size;
  __builtin_memcpy(&size, raw, 8);
  clv_heap_used -= clv_heap_cost(size);
  uint8_t *prev = clv_blk_get(raw, 1), *next = clv_blk_get(raw, 2);
  if (prev) clv_blk_set(prev, 2, next); else clv_heap_live = next;
  if (next) clv_blk_set(next, 1, prev);
  clv_raw_free(raw);
}

static __attribute__((unused)) uint8_t *clv_hrealloc(uint8_t *p, uint64_t size) {
  if (size > CLV_HEAP_LIMIT || clv_heap_used + clv_heap_cost(size) > CLV_HEAP_LIMIT)
    CLV_HEAP_OOM();
  if (!p) {
    uint8_t *raw = clv_raw_alloc(size + 32u, 0);
    if (!raw) __builtin_trap();  /* a real allocation failure below the limit */
    clv_heap_used += clv_heap_cost(size);
    __builtin_memcpy(raw, &size, 8);
    clv_blk_set(raw, 1, 0);
    clv_blk_set(raw, 2, clv_heap_live);
    if (clv_heap_live) clv_blk_set(clv_heap_live, 1, raw);
    clv_heap_live = raw;
    CLV_POISON(raw + 32, size);
    return raw + 32;
  }
  uint8_t *raw = p - 32;
  uint64_t old;
  __builtin_memcpy(&old, raw, 8);
  uint8_t *nr = clv_raw_realloc(raw, (old < size ? old : size) + 32u, size + 32u);
  if (!nr) __builtin_trap();
  clv_heap_used = clv_heap_used + clv_heap_cost(size) - clv_heap_cost(old);
  __builtin_memcpy(nr, &size, 8);
  /* the block may have moved: its neighbours point at the new place */
  uint8_t *prev = clv_blk_get(nr, 1), *next = clv_blk_get(nr, 2);
  if (prev) clv_blk_set(prev, 2, nr); else clv_heap_live = nr;
  if (next) clv_blk_set(next, 1, nr);
  if (size > old) CLV_POISON(nr + 32 + old, size - old);
  return nr + 32;
}

static __attribute__((unused)) void clv_heap_reset(void) {
  uint8_t *b = clv_heap_live;
  while (b) {
    uint8_t *next = clv_blk_get(b, 2);
    clv_raw_free(b);
    b = next;
  }
  clv_heap_live = 0;
  clv_heap_used = 0;
}

#endif
