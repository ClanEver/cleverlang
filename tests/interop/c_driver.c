/* SPEC-v3 §4.8: a C host of tests/interop/interop.clvr, written against the header that
 * `clever header` prints (its _Static_asserts check the layouts when this file compiles).
 * Every expected value is computed here by hand; prints `c: N checks ok` or the first
 * failure. */
#include "interop.h"
#include <stdio.h>
#include <string.h>

static int checks;
#define CHECK(c) do { if (!(c)) { printf("c: check failed at line %d: %s\n", __LINE__, #c); return 1; } checks++; } while (0)

int main(void) {
  struct Point p = { 3, 4 };
  CHECK(norm1(&p) == 7);
  struct Point q = { 5, 6 }, r;
  scale(&r, &q, 10);
  CHECK(r.x == 50 && r.y == 60);
  struct Mixed m;
  memset(&m, 0, sizeof m);
  m.flag = true; m.small = 255; m.wide = (unsigned __int128)1 << 100;
  m.p.x = 1; m.p.y = 2; m.arr[0] = 10; m.arr[1] = 20; m.arr[2] = 30; m.s = -5;
  bump(&m);
  CHECK(!m.flag && m.small == 0 && m.wide == (unsigned __int128)1 << 101);
  CHECK(m.p.x == 2 && m.p.y == 1 && m.arr[0] == 30 && m.arr[1] == 20 && m.arr[2] == 10 && m.s == -6);
  uint32_t xs[5] = { 1, 2, 3, 4, 0xFFFFFFFFu };
  CHECK(total(xs, 5) == 10 + 0xFFFFFFFFull);
  CHECK(total(xs, 0) == 0);
  unsigned __int128 w = widen(((unsigned __int128)1 << 64) + 1, 3);
  CHECK((uint64_t)(w >> 64) == 3 && (uint64_t)w == 3);
  CHECK(negate(-9) == 9 && negate(INT64_MAX) == -INT64_MAX);
  struct clv_ret_u64_u64 dm = divmod(17, 5);
  CHECK(dm.r0 == 3 && dm.r1 == 2);
  clv_block *b = clv_bytes_new(6);
  memcpy(clv_bytes_data(b), "banana", 6);
  CHECK(clv_bytes_len(b) == 6);
  CHECK(count(b, 'a') == 3);   /* b now belongs to Clever */
  clv_block *rb = ramp(300);
  CHECK(clv_bytes_len(rb) == 300);
  CHECK(clv_bytes_data(rb)[0] == 0 && clv_bytes_data(rb)[255] == 255 && clv_bytes_data(rb)[299] == 43);
  clv_drop(rb);
  printf("c: %d checks ok\n", checks);
  return 0;
}
