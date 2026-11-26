// tests/layout/model.py's recurrences in C, for depths Python takes minutes for.
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
  uint64_t n = argc > 1 ? strtoull(argv[1], 0, 10) : 0;
  uint64_t acc = 7, k;
  for (k = n; k; k--) acc = (n - k) % 2 ? acc ^ k : acc + k;
  printf("cycle %" PRIu64 "\n", n % 2 ? acc ^ 1 : acc);
  uint64_t a = 1, b = 2;
  for (k = n; k; k--) { if ((n - k) % 2) b ^= a; else a += k; }
  printf("unitCycle %" PRIu64 "\n", a * 31 + b);
  const uint8_t code[5] = {0, 1, 2, 1, 0};
  uint64_t pc = 0, fuel = n;
  acc = 1;
  for (;;) {
    if (fuel-- == 0) break;
    uint64_t at = pc < 5 ? pc : 0;
    if (fuel-- == 0) break;
    acc = code[at] == 0 ? acc + 1 : code[at] == 1 ? acc * 3 : acc ^ at;
    pc = at + 1;
  }
  printf("interpret %" PRIu64 "\n", acc);
  acc = 1;
  for (k = n; k; k--) acc = acc * 5 + k;
  printf("selfCall %" PRIu64 "\n", acc);
  printf("trapCycle %" PRIu64 "\n", (uint64_t)(n % 2 ? 20 : 10) / 2 + 1);
  uint64_t s = 18;
  for (k = 0; k < 9; k++) s = s * 3 + 9;
  printf("handles %" PRIu64 "\n", s);
  return 0;
}
