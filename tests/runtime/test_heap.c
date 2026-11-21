/* Alignment, OOM limit overflow, slab shift UB, and multithreaded stress tests
 * for runtime/clever_heap.h and runtime/clever_heap_host.h.
 *
 * Modes (via -D):
 *   TEST_MODE_STD:   clever_heap.h with 4 MiB limit (alignment, realloc, poison)
 *   TEST_MODE_MAX:   clever_heap.h with CLV_HEAP_LIMIT=UINT64_MAX (overflow & 1ULL<<64 UB)
 *   TEST_MODE_HOST:  clever_heap_host.h with CLV_TRAP_RETURN (alignment, OOM, reset, MT stress)
 */
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#include <assert.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#if defined(TEST_MODE_HOST)
#define CLV_HEAP_LIMIT (UINT64_C(4) << 20)
#define CLV_TRAP_RETURN 1
#define CLV_STATUS_OUT_OF_MEMORY 11u
static _Atomic uint32_t g_trap_status;
static void clv_trap_set(uint32_t code) {
  atomic_store_explicit(&g_trap_status, code, memory_order_release);
}
#include "../../runtime/clever_heap_host.h"

static void *host_mt_worker(void *arg) {
  uint32_t tid = (uint32_t)(uintptr_t)arg;
  const uint32_t aligns[] = {1, 8, 16, 32, 64, 128, 256, 512, 4096};
  for (int iter = 0; iter < 400; iter++) {
    uint32_t al = aligns[(iter + tid) % (sizeof aligns / sizeof aligns[0])];
    uint64_t sz = (uint64_t)((iter * 37 + tid * 13) % 512);
    uint8_t *p = clv_halloc(sz, al);
    assert(p != NULL);
    uint32_t want_al = al <= 16 ? 16 : al;
    assert(((uintptr_t)p % want_al) == 0);
    for (uint64_t j = 0; j < sz; j++) assert(p[j] == 0);
    if (sz) memset(p, (int)(tid + 1), (size_t)sz);
    uint64_t sz2 = sz + 128;
    p = clv_hrealloc(p, sz2);
    assert(p != NULL);
    assert(((uintptr_t)p % want_al) == 0);
    for (uint64_t j = 0; j < sz; j++) assert(p[j] == (uint8_t)(tid + 1));
    clv_hfree(p);
  }
  return NULL;
}

int main(void) {
  /* Alignment tests */
  const uint32_t aligns[] = {0, 1, 8, 16, 24, 32, 64, 128, 256, 512, 4096};
  for (size_t i = 0; i < sizeof aligns / sizeof aligns[0]; i++) {
    uint32_t al = aligns[i];
    uint32_t want = al <= 16 ? 16 : (al == 24 ? 32 : al);
    uint8_t *p = clv_halloc(77, al);
    assert(p != NULL);
    assert(((uintptr_t)p % want) == 0);
    for (int k = 0; k < 77; k++) assert(p[k] == 0);
    memset(p, 0x5C, 77);
    p = clv_hrealloc(p, 200);
    assert(p != NULL);
    assert(((uintptr_t)p % want) == 0);
    for (int k = 0; k < 77; k++) assert(p[k] == 0x5C);
    clv_hfree(p);
  }
  assert(clv_heap_used == 0);

  /* OOM overflow edge cases */
  uint64_t bad_sizes[] = {
    UINT64_MAX, UINT64_MAX - 1, UINT64_MAX - 15, UINT64_MAX - 16, UINT64_MAX - 31,
    CLV_HEAP_LIMIT, CLV_HEAP_LIMIT - 15
  };
  for (size_t i = 0; i < sizeof bad_sizes / sizeof bad_sizes[0]; i++) {
    atomic_store(&g_trap_status, 0);
    assert(clv_halloc(bad_sizes[i], 16) == NULL);
    assert(atomic_load(&g_trap_status) == CLV_STATUS_OUT_OF_MEMORY);
  }

  /* Allocate near limit, verify cost > CLV_HEAP_LIMIT - used triggers OOM, then reset */
  uint8_t *big = clv_halloc(CLV_HEAP_LIMIT - 1024, 64);
  assert(big != NULL && ((uintptr_t)big % 64) == 0);
  atomic_store(&g_trap_status, 0);
  assert(clv_halloc(2048, 16) == NULL);
  assert(atomic_load(&g_trap_status) == CLV_STATUS_OUT_OF_MEMORY);
  /* Leave big + another aligned block live and verify clv_heap_reset frees all cleanly */
  uint8_t *small = clv_halloc(64, 4096);
  assert(small != NULL && ((uintptr_t)small % 4096) == 0);
  clv_heap_reset();
  assert(clv_heap_used == 0);

  /* Multithreaded stress under TSan/ASan */
  pthread_t th[6];
  for (uintptr_t k = 0; k < 6; k++)
    assert(pthread_create(&th[k], NULL, host_mt_worker, (void *)k) == 0);
  for (int k = 0; k < 6; k++) pthread_join(th[k], NULL);
  assert(clv_heap_used == 0);
  clv_heap_reset();
  puts("test_heap (HOST): ALL OK");
  return 0;
}

#elif defined(TEST_MODE_MAX)
#define CLV_HEAP_LIMIT UINT64_MAX
#include "../../runtime/clever_heap.h"

int main(void) {
  uint64_t cost = 0;
  /* Overflow edge cases for clv_heap_cost_checked with CLV_HEAP_LIMIT == UINT64_MAX */
  assert(!clv_heap_cost_checked(UINT64_MAX, &cost));
  assert(!clv_heap_cost_checked(UINT64_MAX - 1, &cost));
  assert(!clv_heap_cost_checked(UINT64_MAX - 16, &cost));
  assert(!clv_heap_cost_checked(UINT64_MAX - 30, &cost));
  assert(clv_heap_cost_checked(UINT64_MAX - 31, &cost));
  assert(cost == UINT64_MAX - 15);

  /* Allocate enough small blocks in one class to cross CLV_SLAB_WARM and exercise
   * clv_slab_refill's sh loop with CLV_HEAP_LIMIT == UINT64_MAX (previously 1ULL << 64 UB). */
  uint8_t *small[48];
  for (int i = 0; i < 48; i++) {
    small[i] = clv_halloc(32, 16);
    assert(small[i] != NULL);
    small[i][0] = (uint8_t)i;
  }
  small[0] = clv_hrealloc(small[0], 96);
  assert(small[0] != NULL && small[0][0] == 0);
  small[47] = clv_hrealloc(small[47], 600);
  assert(small[47] != NULL && small[47][0] == 47);
  uint8_t *q = clv_halloc(128, 256);
  assert(q != NULL && ((uintptr_t)q % 256) == 0);
  clv_hfree(q);
  for (int i = 0; i < 48; i++) clv_hfree(small[i]);
  assert(clv_heap_used == 0);
  puts("test_heap (MAX): ALL OK");
  return 0;
}

#else /* TEST_MODE_STD */
#define CLV_HEAP_LIMIT (UINT64_C(4) << 20)
#include "../../runtime/clever_heap.h"

static void check_buf_growth_chain(void) {
  /* Mimics Buf<U8>/Buf<U64> cold-start growth: 64 -> 96 -> 160 -> 288 -> 544 -> 1056 */
  const uint64_t sizes[] = {64, 96, 160, 288, 544, 1056};
  uint8_t *p = clv_hrealloc(NULL, sizes[0]);
  assert(p != NULL && ((uintptr_t)p % 16) == 0);
#ifdef CLEVER_HEAP_POISON
  for (uint64_t k = 0; k < sizes[0]; k++) assert(p[k] == 0xA5);
#endif
  memset(p, 0x42, (size_t)sizes[0]);
  for (size_t s = 1; s < sizeof sizes / sizeof sizes[0]; s++) {
    uint64_t prev = sizes[s - 1];
    uint64_t next = sizes[s];
    p = clv_hrealloc(p, next);
    assert(p != NULL && ((uintptr_t)p % 16) == 0);
    for (uint64_t k = 0; k < prev; k++) assert(p[k] == 0x42);
#ifdef CLEVER_HEAP_POISON
    for (uint64_t k = prev; k < next; k++) assert(p[k] == 0xA5);
#endif
    memset(p + prev, 0x42, (size_t)(next - prev));
  }
  clv_hfree(p);
}

int main(void) {
  /* Cold-start Buf growth should stay on malloc/realloc without activating slabs. */
  for (int i = 0; i < 8; i++) check_buf_growth_chain();
#ifdef CLV_HEAP_SLABS
  assert(clv_slab_size == 0);
#endif
  assert(clv_heap_used == 0);

  const uint32_t aligns[] = {0, 1, 8, 16, 24, 32, 64, 128, 256, 512, 4096};
  for (size_t i = 0; i < sizeof aligns / sizeof aligns[0]; i++) {
    uint32_t al = aligns[i];
    uint32_t want = al <= 16 ? 16 : (al == 24 ? 32 : al);
    uint8_t *p = clv_halloc(100, al);
    assert(p != NULL);
    assert(((uintptr_t)p % want) == 0);
    for (int k = 0; k < 100; k++) assert(p[k] == 0);
    memset(p, 0x3A, 100);

    /* Grow and verify alignment + content preserved (and poison if enabled) */
    p = clv_hrealloc(p, 600);
    assert(p != NULL);
    assert(((uintptr_t)p % want) == 0);
    for (int k = 0; k < 100; k++) assert(p[k] == 0x3A);
#ifdef CLEVER_HEAP_POISON
    for (int k = 100; k < 600; k++) assert(p[k] == 0xA5);
#endif
    /* Shrink */
    p = clv_hrealloc(p, 40);
    assert(p != NULL);
    assert(((uintptr_t)p % want) == 0);
    for (int k = 0; k < 40; k++) assert(p[k] == 0x3A);
    clv_hfree(p);
  }
  /* Zero-size allocation */
  uint8_t *z = clv_halloc(0, 64);
  assert(z != NULL && ((uintptr_t)z % 64) == 0);
  clv_hfree(z);

  /* Lazy slab activation & mixed malloc/slab coexistence in the same size class (class 2: 33..48 B). */
  enum { MIX_N = 96 };
  uint8_t *mix[MIX_N];
  for (int i = 0; i < MIX_N; i++) {
    mix[i] = clv_halloc(35, 16);
    assert(mix[i] != NULL && ((uintptr_t)mix[i] % 16) == 0);
    for (int k = 0; k < 35; k++) assert(mix[i][k] == 0);
    memset(mix[i], (int)(0x10 + (i & 0x3F)), 35);
  }
#ifdef CLV_HEAP_SLABS
  assert(clv_slab_size > 0);
  /* Early pre-warm blocks live outside the slab; post-warm blocks live inside class 2. */
  assert((uint64_t)((uintptr_t)mix[0] - (uintptr_t)clv_slab_base) >= clv_slab_size);
  assert((uint64_t)((uintptr_t)mix[MIX_N - 1] - (uintptr_t)clv_slab_base) < clv_slab_size);
  /* An untouched class (class 30) must never have been mprotected. */
  assert(clv_slab_top[30] == clv_slab_lim[30]);
#endif
  /* Grow one pre-slab block and one post-slab block within class 2 (slack poison),
   * then into cold class 5 (malloc fallback), then past 512 B, then shrink to 0. */
  int probe_idx[2] = {0, MIX_N - 1};
  for (int t = 0; t < 2; t++) {
    int idx = probe_idx[t];
    uint8_t fill = (uint8_t)(0x10 + (idx & 0x3F));
    mix[idx] = clv_hrealloc(mix[idx], 45);
    assert(mix[idx] != NULL);
    for (int k = 0; k < 35; k++) assert(mix[idx][k] == fill);
#ifdef CLEVER_HEAP_POISON
    for (int k = 35; k < 45; k++) assert(mix[idx][k] == 0xA5);
#endif
    mix[idx] = clv_hrealloc(mix[idx], 96);
    assert(mix[idx] != NULL);
    for (int k = 0; k < 35; k++) assert(mix[idx][k] == fill);
#ifdef CLEVER_HEAP_POISON
    for (int k = 35; k < 96; k++) assert(mix[idx][k] == 0xA5);
#endif
    mix[idx] = clv_hrealloc(mix[idx], 600);
    assert(mix[idx] != NULL);
    for (int k = 0; k < 35; k++) assert(mix[idx][k] == fill);
#ifdef CLEVER_HEAP_POISON
    for (int k = 35; k < 600; k++) assert(mix[idx][k] == 0xA5);
#endif
    mix[idx] = clv_hrealloc(mix[idx], 0);
    assert(mix[idx] != NULL);
  }
  /* Free interleaved pre-slab and post-slab blocks in reverse order and verify reuse. */
  for (int i = MIX_N - 1; i >= 0; i--) clv_hfree(mix[i]);
  assert(clv_heap_used == 0);

  /* Post-activation slab free-list reuse across warm class 2 (both halloc and hrealloc(NULL)). */
  uint8_t *reuse[64];
  for (int i = 0; i < 64; i++) {
    reuse[i] = clv_halloc(40, 16);
    assert(reuse[i] != NULL);
    for (int k = 0; k < 40; k++) assert(reuse[i][k] == 0);
    reuse[i][0] = (uint8_t)(0x80 + i);
  }
  for (int i = 0; i < 64; i++) clv_hfree(reuse[i]);
  for (int i = 0; i < 64; i++) {
    reuse[i] = clv_hrealloc(NULL, 40);
    assert(reuse[i] != NULL);
#ifdef CLEVER_HEAP_POISON
    for (int k = 0; k < 40; k++) assert(reuse[i][k] == 0xA5);
#endif
  }
  for (int i = 0; i < 64; i++) clv_hfree(reuse[i]);

  /* Slab reuse test across all 32 size classes (exercises strict-aliasing-free free list) */
  uint8_t *ptrs[64];
  for (int i = 0; i < 64; i++) {
    ptrs[i] = clv_halloc((uint64_t)(1 + (i % 32) * 16), 16);
    assert(ptrs[i] != NULL);
    ptrs[i][0] = (uint8_t)i;
  }
  for (int i = 0; i < 64; i++) clv_hfree(ptrs[i]);
  for (int i = 0; i < 64; i++) {
    ptrs[i] = clv_halloc((uint64_t)(1 + (i % 32) * 16), 16);
    assert(ptrs[i] != NULL && ptrs[i][0] == 0);
  }
  for (int i = 0; i < 64; i++) clv_hfree(ptrs[i]);
  assert(clv_heap_used == 0);

  puts("test_heap (STD): ALL OK");
  return 0;
}
#endif
