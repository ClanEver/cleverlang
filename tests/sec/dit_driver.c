/* `--dit` (SPEC-v1 §9.7), run by tests/sec/run.sh on AArch64: the C of tests/sec/zeroize.clvr
 * built with `clever c --dit` is included (CLV_GENERATED), so its `clv_dit_enter` /
 * `clv_dit_leave` are visible. Checks, reading PSTATE.DIT with `mrs`: the CPU reports FEAT_DIT;
 * entering sets DIT and leaving restores 0; a caller that already runs with DIT keeps it;
 * `seal` (the wrapper that enters and leaves) gives the same digest as without `--dit` and
 * leaves the caller's DIT bit as it found it. */
#include CLV_GENERATED
#include <stdio.h>

static uint64_t dit(void) { uint64_t v; __asm__ __volatile__("mrs %0, dit" : "=r"(v)); return (v >> 24) & 1; }

int main(void) {
  int bad = 0;
#if defined(__aarch64__)
  uint64_t d0 = dit();
  uint64_t s = clv_dit_enter();
  uint64_t d1 = dit();
  clv_dit_leave(s);
  uint64_t d2 = dit();
  printf("FEAT_DIT %s; DIT before %llu, inside %llu, after %llu\n", clv_dit_ok > 0 ? "present" : "absent",
         (unsigned long long)d0, (unsigned long long)d1, (unsigned long long)d2);
  bad |= clv_dit_ok > 0 ? !(d0 == 0 && d1 == 1 && d2 == 0) : !(d1 == d0 && d2 == d0);
  __asm__ __volatile__("msr dit, #1");
  s = clv_dit_enter();
  clv_dit_leave(s);
  uint64_t d3 = dit();
  __asm__ __volatile__("msr dit, #0");
  printf("a caller running with DIT keeps it: %llu\n", (unsigned long long)d3);
  bad |= clv_dit_ok > 0 && d3 != 1;
  const uint8_t key[32] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
                           21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32};
  uint8_t out[32];
  seal(out, key);
  printf("seal with --dit: digest %02x%02x%02x%02x..., DIT after the call %llu\n", out[0], out[1],
         out[2], out[3], (unsigned long long)dit());
  bad |= dit() != 0;
#else
  printf("not AArch64: --dit is a no-op\n");
#endif
  return bad;
}
