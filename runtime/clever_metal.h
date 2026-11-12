/* Clever Metal runtime (SPEC-v1 §10.5): launches the MSL kernels that `clever metal`
 * embeds in its C output. The generated launch stubs declare these types and
 * `clv_metal_launch` themselves, so generated C never includes this header; it is for
 * hosts that want the statistics or the page-aligned allocator.
 *
 * Build: clang out.c runtime/clever_metal.m -fobjc-arc -framework Metal -framework Foundation
 *
 * Trusted, not verified: this file, the Metal compiler and the GPU driver.
 */
#ifndef CLEVER_METAL_H
#define CLEVER_METAL_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* One kernel: the name of its MSL `kernel` function, its source, the runtime's cache
 * (the compiled pipeline; 0 until the first launch) and, from `clever metal` without
 * --msl-source, the kernel compiled ahead of time (`lib_len` bytes of .metallib; then the
 * source is not compiled). */
typedef struct {
  const char *name; const char *source; void *state;
  const unsigned char *lib; uint64_t lib_len;
} clv_metal_kernel;

/* One chunk source: `count * stride` bytes at `ptr`; `writable` if the kernel may write.
 * With `stride == 0`, captured read-only memory (SPEC-v3 §5.3): `bytes` bytes at `ptr`,
 * the same for every thread. */
typedef struct { void *ptr; uint64_t stride; int writable; uint64_t bytes; } clv_metal_buf;

/* Run `k` with one GPU thread per index 0 .. count-1 and wait for it. Buffer `j` is bound
 * at index j; `caps` (ncaps 64-bit words: caps[0] is the index of the first thread, set by
 * the runtime; then the captured scalars) at index nbufs; a trap word at nbufs + 1.
 *
 * A buffer whose address is page-aligned is shared with the GPU without a copy
 * (`newBufferWithBytesNoCopy`; its last page is shared whole). Any other buffer is copied
 * in, and copied back if writable.
 *
 * Does not return if: there is no Metal device, the kernel does not compile, or the GPU
 * reports an error (a message on stderr, then abort()); or a thread trapped
 * (__builtin_trap(), like any Clever trap; buffer contents are then unspecified). */
void clv_metal_launch(clv_metal_kernel *k, uint64_t count,
                      const clv_metal_buf *bufs, uint32_t nbufs,
                      uint64_t *caps, uint32_t ncaps);

/* 1 if a Metal device is available. Never aborts. */
int clv_metal_available(void);

/* Page-aligned zeroed memory for buffers that should be shared without a copy. It is
 * mapped for the GPU once, at allocation: a launch on memory inside it binds that mapping
 * (memory from elsewhere is wrapped, or copied, at every launch). Free it only with
 * clv_metal_free. */
void *clv_metal_alloc(size_t bytes);
void clv_metal_free(void *p, size_t bytes);

/* Totals since the last reset, in seconds, for benchmarks. `compile_s`: MSL compilation
 * and pipeline creation (once per kernel). `wrap_s`: creating buffers, including copies
 * in. `gpu_s`: commit to completion. `copyback_s`: copies out. */
typedef struct {
  uint64_t launches, copied_bytes, shared_bytes;
  double compile_s, wrap_s, gpu_s, copyback_s;
} clv_metal_stats;
void clv_metal_get_stats(clv_metal_stats *out);
void clv_metal_reset_stats(void);

#ifdef __cplusplus
}
#endif
#endif
