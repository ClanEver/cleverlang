/* Clever heap runtime (SPEC-v3 §2.4, §2.5): the primitives `Inst.halloc`, `Inst.hfree`
 * and `Inst.hrealloc`. Everything else about heap values (reference counts, copy-on-write,
 * growth, drops) is ordinary code that Lower generates, so this file is all a backend needs.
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
 * Native: blocks of up to 512 bytes come from size-class slabs (below); larger blocks, and
 * every block of a unit whose tasks run on several threads, from calloc/malloc/realloc/free
 * with the block size in a 16-byte prefix (for the accounting at free). wasm32
 * (freestanding): size-class free lists (powers of two from 32 bytes) over a region that
 * starts at the end of linear memory at the first allocation and grows with `memory.grow`,
 * so buffers a host placed above `__heap_base` before calling in are never reused. Blocks
 * are 16-byte aligned; `clv_halloc`'s are zero-filled.
 *
 * `clv_hrealloc(p, size)` is `Inst.hrealloc` (SPEC-v3 §2.4, "Uninitialized capacity"): a
 * block of `size` bytes holding the first min(size, old size) bytes of `p`, the other bytes
 * unspecified (never cleared), and `p` released; `p = 0` gives a fresh block whose bytes are
 * all unspecified (malloc). The limit check is `halloc`'s with the old block still counted,
 * so it traps exactly where `halloc(size)` then `hfree(p)` would; then the counter moves by
 * cost(size) - cost(old). Native: `realloc` for a malloc'd block (or, for growth to 1 MiB
 * or more once a block that large was freed, malloc + copy + free: see clv_hrealloc); a
 * slab block stays where it is while the size keeps its class, else moves (copy) to the
 * right one. wasm32: a block
 * stays where it is while it fits its power of two.
 *
 * Poison. With `-DCLEVER_HEAP_POISON` every unspecified byte is 0xA5 instead (fresh,
 * reused and grown regions of `hrealloc`, and the slack of a zero-filled slab block past
 * its requested size, which a growth within the class hands out): tests/run.sh runs the heap and std programs so
 * against the interpreter (whose unspecified bytes are zero), so any reader of memory that
 * nothing wrote shows up as a difference.
 */
#ifndef CLV_HEAP_LIMIT
#define CLV_HEAP_LIMIT (UINT64_C(64) << 20)
#endif

#ifdef CLEVER_HEAP_POISON
#define CLV_POISON(p, n) __builtin_memset((p), 0xA5, (size_t)(n))
#else
#define CLV_POISON(p, n) ((void)0)
#endif
/* the bytes of a zero-filled slab block past its requested size: unspecified (a later
 * `hrealloc` within the class hands them out), so poisoned too */
#define CLV_POISON_SLACK(b, size, cls) CLV_POISON((b) + (size), (cls) - (size))

static uint64_t clv_heap_used;

static inline __attribute__((unused)) uint64_t clv_heap_cost(uint64_t s) {
  return ((s + 15u) & ~(uint64_t)15u) + 16u;
}

#if defined(__wasm32__)

static uintptr_t clv_heap_top, clv_heap_end;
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
      clv_heap_top = clv_heap_end = (uintptr_t)__builtin_wasm_memory_size(0) * 65536u;
    }
    uintptr_t need = (uintptr_t)1 << k;
    if (clv_heap_end - clv_heap_top < need) {
      uintptr_t pages = (need - (clv_heap_end - clv_heap_top) + 65535u) / 65536u;
      if (__builtin_wasm_memory_grow(0, pages) == (uintptr_t)-1) clv_heap_abort();
      clv_heap_end += pages * 65536u;
    }
    /* fresh memory: zero */
    blk = (uint8_t *)clv_heap_top;
    clv_heap_top += need;
    if (!zero) CLV_POISON(blk + 16, need - 16u);
  }
  /* prefix: the size class, then the requested size (for the accounting at free) */
  *(uint32_t *)blk = k;
  __builtin_memcpy(blk + 8, &size, 8);
  return blk + 16;
}

static __attribute__((unused)) uint8_t *clv_halloc(uint64_t size, uint32_t align) {
  (void)align;
  if (size > CLV_HEAP_LIMIT || clv_heap_used + clv_heap_cost(size) > CLV_HEAP_LIMIT)
    __builtin_trap();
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
    __builtin_trap();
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

#else

#include <stdlib.h>

/* A module whose suspend tasks run on several threads (SPEC-v3 §10.9 C5; the C backend
 * defines CLV_HEAP_TASKS for it, CLEVER_SIM turns it off) counts with atomic operations:
 * the check and the addition are one compare-and-swap, so the limit holds; which
 * allocation of which task crosses it then depends on the schedule (§10.2). */
#if defined(CLV_HEAP_TASKS) && !defined(CLEVER_SIM) && !defined(CLEVER_RT_SEQUENTIAL)
#define CLV_HEAP_ATOMIC 1
#endif

/* Slabs (SPEC-v3 §2.4, "Allocators"). A block of 1 to 512 bytes is in class
 * c = (size - 1) / 16 and takes exactly 16 (c + 1) bytes: no prefix, since the class
 * gives the accounting at free (cost(size) = 16 (c + 1) + 16 for every size of the class).
 * At the first such allocation the unit reserves (PROT_NONE, no backing store) one span of
 * 2^k >= CLV_HEAP_LIMIT bytes per class, so a block's class is its offset in the reservation
 * shifted right by k; a class never needs more than its span, since its live blocks cost
 * more than they take and the class reuses its freed blocks first. A class bumps through
 * its span, made readable and writable 1 MiB at a time, and keeps its freed blocks on a
 * list threaded through their first word; a reused block is zeroed again (by `halloc`). Not with tasks
 * on several threads (CLV_HEAP_ATOMIC: the lists are not shared), nor under AddressSanitizer
 * or MemorySanitizer (calloc's blocks keep their redzones and checks), nor when the reservation
 * fails or would exceed 2^44 bytes (a heap limit above 512 GiB) or the host has no
 * anonymous mmap: then every block comes from calloc. The slabs never return memory to the
 * system; the accounting is unchanged. */
#if defined(__SANITIZE_ADDRESS__)
#define CLV_HEAP_NO_SLABS 1
#elif defined(__has_feature)
#if __has_feature(address_sanitizer) || __has_feature(memory_sanitizer)
#define CLV_HEAP_NO_SLABS 1
#endif
#endif
#if !defined(CLV_HEAP_ATOMIC) && !defined(CLV_HEAP_NO_SLABS) && defined(__has_include)
#if __has_include(<sys/mman.h>)
#include <sys/mman.h>
#if defined(MAP_ANON) || defined(MAP_ANONYMOUS)
#define CLV_HEAP_SLABS 1
#endif
#endif
#endif

#ifdef CLV_HEAP_SLABS
#ifndef MAP_ANON
#define MAP_ANON MAP_ANONYMOUS
#endif
#ifndef MAP_NORESERVE
#define MAP_NORESERVE 0
#endif
#define CLV_SLAB_CLASSES 32u
#define CLV_SLAB_STEP ((uint64_t)1 << 20)
static uint8_t *clv_slab_base;   /* the reservation: CLV_SLAB_CLASSES spans of 2^shift */
static uint64_t clv_slab_size;   /* its size; 0 until reserved (or when unavailable) */
static unsigned clv_slab_shift;
static int clv_slab_tried;
static uint8_t *clv_slab_top[CLV_SLAB_CLASSES], *clv_slab_lim[CLV_SLAB_CLASSES];
static uint8_t *clv_slab_free[CLV_SLAB_CLASSES];

/* The bump pointer of class c reached its mapped limit: reserve on first use, map the next
 * step, and take a block; 0 means calloc instead. */
static __attribute__((noinline)) uint8_t *clv_slab_refill(unsigned c) {
  if (!clv_slab_tried) {
    clv_slab_tried = 1;
    unsigned sh = 20;
    while (((uint64_t)1 << sh) < (uint64_t)CLV_HEAP_LIMIT) sh++;
    if (sh <= 39) {
      void *m = mmap(0, (size_t)CLV_SLAB_CLASSES << sh, PROT_NONE,
                     MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
      if (m != MAP_FAILED) {
        clv_slab_base = (uint8_t *)m;
        clv_slab_shift = sh;
        clv_slab_size = (uint64_t)CLV_SLAB_CLASSES << sh;
        for (unsigned k = 0; k < CLV_SLAB_CLASSES; k++)
          clv_slab_top[k] = clv_slab_lim[k] = clv_slab_base + ((uint64_t)k << sh);
      }
    }
  }
  if (clv_slab_size == 0) return 0;
  uint64_t need = (uint64_t)(c + 1) * 16u;
  uint8_t *end = clv_slab_base + ((uint64_t)(c + 1) << clv_slab_shift);
  uint64_t step = (uint64_t)(end - clv_slab_lim[c]);
  if (step > CLV_SLAB_STEP) step = CLV_SLAB_STEP;
  if ((uint64_t)(clv_slab_lim[c] + step - clv_slab_top[c]) < need) return 0;
  if (mprotect(clv_slab_lim[c], (size_t)step, PROT_READ | PROT_WRITE) != 0) return 0;
  clv_slab_lim[c] += step;
  uint8_t *b = clv_slab_top[c];
  clv_slab_top[c] = b + need;
  return b;
}
#endif

/* Count a block of `size` bytes in place of one that cost `refund` (0: none): the trap
 * `out of memory` when the counter plus cost(size) exceeds the limit (the old block still
 * counted), else counter += cost(size) - refund. The caller checked size <= limit. */
static inline __attribute__((unused)) void clv_heap_charge(uint64_t size, uint64_t refund) {
#ifdef CLV_HEAP_ATOMIC
  uint64_t old = __atomic_load_n(&clv_heap_used, __ATOMIC_RELAXED);
  do {
    if (old + clv_heap_cost(size) > CLV_HEAP_LIMIT) __builtin_trap();
  } while (!__atomic_compare_exchange_n(&clv_heap_used, &old,
                                        old + clv_heap_cost(size) - refund, 1,
                                        __ATOMIC_RELAXED, __ATOMIC_RELAXED));
#else
  if (clv_heap_used + clv_heap_cost(size) > CLV_HEAP_LIMIT) __builtin_trap();
  clv_heap_used = clv_heap_used + clv_heap_cost(size) - refund;
#endif
}

/* A block of `size` bytes (counted by the caller): zero-filled when `zero`, else
 * unspecified. */
static inline __attribute__((unused)) uint8_t *clv_hblock(uint64_t size, int zero) {
#ifdef CLV_HEAP_SLABS
  if (size - 1u < 16u * CLV_SLAB_CLASSES) {
    unsigned c = (unsigned)((size - 1u) >> 4);
    uint8_t *b = clv_slab_free[c];
    if (b) {
      clv_slab_free[c] = *(uint8_t **)(void *)b;
      if (zero) {
        __builtin_memset(b, 0, (size_t)(c + 1) * 16u);
        CLV_POISON_SLACK(b, size, (c + 1) * 16u);
      } else CLV_POISON(b, (size_t)(c + 1) * 16u);
      return b;
    }
    /* a block the bump pointer has not passed yet is fresh mapped memory: zero */
    b = clv_slab_top[c];
    if ((uint64_t)(clv_slab_lim[c] - b) >= (uint64_t)(c + 1) * 16u) {
      clv_slab_top[c] = b + (c + 1) * 16u;
      if (!zero) CLV_POISON(b, (size_t)(c + 1) * 16u);
      else CLV_POISON_SLACK(b, size, (c + 1) * 16u);
      return b;
    }
    b = clv_slab_refill(c);
    if (b) {
      if (!zero) CLV_POISON(b, (size_t)(c + 1) * 16u);
      else CLV_POISON_SLACK(b, size, (c + 1) * 16u);
      return b;
    }
  }
#endif
  uint8_t *raw = (uint8_t *)(zero ? calloc(1, (size_t)size + 16u) : malloc((size_t)size + 16u));
  if (!raw) abort();
  __builtin_memcpy(raw, &size, 8);
  if (!zero) CLV_POISON(raw + 16, size);
  return raw + 16;
}

static __attribute__((unused)) uint8_t *clv_halloc(uint64_t size, uint32_t align) {
  (void)align;
  if (size > CLV_HEAP_LIMIT) __builtin_trap();
  clv_heap_charge(size, 0);
  return clv_hblock(size, 1);
}

/* The largest malloc'd block freed so far, once it is CLV_BIG_COPY bytes or more: growth up
 * to that size copies instead of calling realloc (clv_hrealloc). */
#define CLV_BIG_COPY (UINT64_C(1) << 20)
static uint64_t clv_big_freed;

static __attribute__((unused)) void clv_hfree(uint8_t *p) {
#ifdef CLV_HEAP_SLABS
  uint64_t off = (uint64_t)((uintptr_t)p - (uintptr_t)clv_slab_base);
  if (off < clv_slab_size) {
    unsigned c = (unsigned)(off >> clv_slab_shift);
    clv_heap_used -= (uint64_t)(c + 1) * 16u + 16u;
    *(uint8_t **)(void *)p = clv_slab_free[c];
    clv_slab_free[c] = p;
    return;
  }
#endif
  uint64_t size;
  __builtin_memcpy(&size, p - 16, 8);
#ifdef CLV_HEAP_ATOMIC
  __atomic_fetch_sub(&clv_heap_used, clv_heap_cost(size), __ATOMIC_RELAXED);
#else
  clv_heap_used -= clv_heap_cost(size);
#endif
  free(p - 16);
  if (size >= CLV_BIG_COPY && size > __atomic_load_n(&clv_big_freed, __ATOMIC_RELAXED))
    __atomic_store_n(&clv_big_freed, size, __ATOMIC_RELAXED);
}

/* `Inst.hrealloc` (the comment at the top). */
static __attribute__((unused)) uint8_t *clv_hrealloc(uint8_t *p, uint64_t size) {
  if (size > CLV_HEAP_LIMIT) __builtin_trap();
  if (!p) {
    clv_heap_charge(size, 0);
    return clv_hblock(size, 0);
  }
#ifdef CLV_HEAP_SLABS
  uint64_t off = (uint64_t)((uintptr_t)p - (uintptr_t)clv_slab_base);
  if (off < clv_slab_size) {
    unsigned c = (unsigned)(off >> clv_slab_shift);
    uint64_t have = (uint64_t)(c + 1) * 16u;
    clv_heap_charge(size, have + 16u);
    /* the same class: the block has the room already (all sizes of a class cost the same) */
    if (size - 1u < 16u * CLV_SLAB_CLASSES && (unsigned)((size - 1u) >> 4) == c) return p;
    uint8_t *n = clv_hblock(size, 0);
    __builtin_memcpy(n, p, (size_t)(have < size ? have : size));
    *(uint8_t **)(void *)p = clv_slab_free[c];
    clv_slab_free[c] = p;
    return n;
  }
#endif
  uint64_t old;
  __builtin_memcpy(&old, p - 16, 8);
  clv_heap_charge(size, clv_heap_cost(old));
  /* Large growth. realloc extends a block in place where it can (no copy), but on macOS
   * the extension is fresh pages, each a zero-fill fault; malloc hands out a freed block of
   * the size whose pages are still mapped. So: realloc until this process has freed a block
   * at least this large, then malloc and copy (docs/perf/HASHMAP.md, "Buf growth"). */
  uint8_t *raw;
  if (size > old && size >= CLV_BIG_COPY &&
      size <= __atomic_load_n(&clv_big_freed, __ATOMIC_RELAXED)) {
    raw = (uint8_t *)malloc((size_t)size + 16u);
    if (raw) {
      __builtin_memcpy(raw, p - 16, (size_t)old + 16u);
      free(p - 16);
    }
  } else raw = (uint8_t *)realloc(p - 16, (size_t)size + 16u);
  if (!raw) abort();
  __builtin_memcpy(raw, &size, 8);
  if (size > old) CLV_POISON(raw + 16 + old, size - old);
  return raw + 16;
}
#endif
