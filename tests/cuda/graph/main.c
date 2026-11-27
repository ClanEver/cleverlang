/* Launch graphs (runtime/clever_cuda.h, clv_cuda_graph_*): record a step while it runs, replay
 * it after changing only device memory, and compare every result with the host's. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "clever_cuda.h"

/* graph.clvr's step; an F32 argument travels as its bits */
void step(float *y, uint64_t y_n, float *z, uint64_t z_n, const float *x, uint64_t x_n,
          const uint64_t *sel, uint64_t sel_n, uint32_t a);

static uint32_t bits(float f) { uint32_t u; memcpy(&u, &f, sizeof u); return u; }

enum { N = 1000, ROWS = 4 };
static int fails = 0;

static void check(const char *what, const float *z, const float *x, uint64_t row, float a) {
  int bad = 0;
  for (int i = 0; i < N; i++) {
    float y0 = x[row * N + i] * a, y1 = x[row * N + (i + 1) % N] * a;
    float want = y0 + y1;
    if (memcmp(&want, &z[i], sizeof want) != 0) bad++;
  }
  printf("  %-44s %s\n", what, bad ? "FAIL" : "ok");
  fails += bad != 0;
}

int main(void) {
  if (!clv_cuda_available()) { printf("graph: no CUDA device, skipped\n"); return 0; }
  float *x = clv_cuda_device_alloc(sizeof(float) * N * ROWS);
  float *y = clv_cuda_device_alloc(sizeof(float) * N), *z = clv_cuda_device_alloc(sizeof(float) * N);
  uint64_t *sel = clv_cuda_device_alloc(sizeof(uint64_t));
  for (int i = 0; i < N * ROWS; i++) x[i] = (float)((i * 7919) % 1009) / 64.0f - 7.0f;
  clv_cuda_device_prefetch(x, sizeof(float) * N * ROWS);

  uint64_t r = 0;
  clv_cuda_device_write(sel, &r, sizeof r);
  step(y, N, z, N, x, N * ROWS, sel, 1, bits(1.5f));
  check("launched (row 0)", z, x, 0, 1.5f);

  r = 1;
  clv_cuda_device_write(sel, &r, sizeof r);
  clv_cuda_graph_begin();
  step(y, N, z, N, x, N * ROWS, sel, 1, bits(1.5f));
  clv_cuda_graph *g1 = clv_cuda_graph_end();
  check("recorded while running (row 1)", z, x, 1, 1.5f);

  r = 2;
  clv_cuda_device_write(sel, &r, sizeof r);
  clv_cuda_graph_begin();
  step(y, N, z, N, x, N * ROWS, sel, 1, bits(1.5f));
  clv_cuda_graph *g2 = clv_cuda_graph_end();
  check("recorded again (row 2)", z, x, 2, 1.5f);
  int same = clv_cuda_graph_same(g1, g2);
  printf("  %-44s %s\n", "same launches, other device data: same", same ? "ok" : "FAIL");
  fails += !same;
  /* a kernel is one launch, or two when its last block is partial */
  uint64_t nl = clv_cuda_graph_launches(g2);
  printf("  %-44s %s (%llu launches)\n", "both kernels recorded", nl >= 2 && nl <= 4 ? "ok" : "FAIL",
         (unsigned long long)nl);
  fails += nl < 2 || nl > 4;

  r = 3;
  clv_cuda_device_write(sel, &r, sizeof r);
  clv_cuda_graph_launch(g2);
  clv_cuda_sync();
  check("replayed after a device write (row 3)", z, x, 3, 1.5f);
  for (uint64_t k = 0; k < ROWS; k++) {
    clv_cuda_device_write(sel, &k, sizeof k);
    clv_cuda_graph_launch(g1);
  }
  clv_cuda_sync();
  check("four replays queued, the last one wins", z, x, ROWS - 1, 1.5f);

  clv_cuda_graph_begin();
  step(y, N, z, N, x, N * ROWS, sel, 1, bits(-0.25f));
  clv_cuda_graph *g3 = clv_cuda_graph_end();
  int differ = !clv_cuda_graph_same(g1, g3);
  printf("  %-44s %s\n", "another scalar argument: not the same", differ ? "ok" : "FAIL");
  fails += !differ;

  clv_cuda_graph_free(g1);
  clv_cuda_graph_free(g2);
  clv_cuda_graph_free(g3);
  printf("graph: %s\n", fails ? "FAIL" : "ok");
  return fails != 0;
}
