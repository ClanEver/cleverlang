/* Exhaustive check of the 8-digit word conversions of lib/std/json.clvr (and
 * Clever/Prelude/json.clvr's jsonWordOf8Digits), transcribed operation by operation:
 * for every x < 10^8, jsonDigits8(x) is the ASCII text "%08d" of x, first digit in the lowest
 * byte, and jsonEightValue of that word gives x back. A transcription, so this tests the
 * formulas, not the Clever source (SPEC-v3 §17.5).
 *   clang -O2 bench/jsonstd/digits8_check.c -o /tmp/d8 && /tmp/d8 */
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static uint64_t digits8(uint64_t x) {
  uint64_t hi = x / 10000, v4 = hi | ((x - hi * 10000) << 32);
  uint64_t h = ((v4 * 10486) >> 20) & 0x0000007F0000007FULL;
  uint64_t v2 = h | ((v4 - 100 * h) << 16);
  uint64_t t = ((v2 * 103) >> 10) & 0x000F000F000F000FULL;
  return (t | ((v2 - 10 * t) << 8)) | 0x3030303030303030ULL;
}

static uint64_t eight_value(uint64_t x) {
  uint64_t a = (((x & 0x0F0F0F0F0F0F0F0FULL) * 2561) >> 8) & 0x00FF00FF00FF00FFULL;
  uint64_t c = ((a * 6553601) >> 16) & 0x0000FFFF0000FFFFULL;
  return (c * 42949672960001ULL) >> 32;
}

int main(void) {
  char buf[16];
  for (uint64_t x = 0; x < 100000000; x++) {
    uint64_t w = digits8(x);
    snprintf(buf, sizeof buf, "%08llu", (unsigned long long)x);
    if (memcmp(&w, buf, 8) != 0 || eight_value(w) != x) {
      printf("bad %llu\n", (unsigned long long)x);
      return 1;
    }
  }
  puts("all 10^8 values ok");
  return 0;
}
