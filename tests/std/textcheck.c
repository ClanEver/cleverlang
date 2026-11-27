/* tests/std/textcheck.clvr's exports, run natively: `textcheck quick [SCALE]` (tests/std/run.sh;
 * SCALE times as many random inputs), `textcheck all` (adds every positive F32 and every
 * 8-digit block) or `textcheck digits` (only the 8-digit blocks: every x below 10^8 through
 * the integer formatter and through both lanes of the vector digits) or `textcheck fmt64 N`
 * (only the one-product F64 digits against Schubfach's, N doubles). Prints each check
 * with the number of inputs that disagree with the reference; exits 1 if any does. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

uint64_t fmt64Random(uint64_t seed, uint64_t n);
uint64_t fmt64Edges(uint64_t n);
uint64_t fmt64Fast(uint64_t seed, uint64_t n);
uint64_t fmt64At(uint64_t seed, uint64_t n);
uint64_t jsonNumText(uint64_t seed, uint64_t n);
uint64_t fixedRef(uint64_t seed, uint64_t n);
uint64_t fmt32Range(uint64_t lo, uint64_t hi);
uint64_t parseRandom(uint64_t seed, uint64_t n);
uint64_t parseTies(uint64_t seed, uint64_t n);
uint64_t parseClinger(uint64_t seed, uint64_t n);
uint64_t utf8Random(uint64_t seed, uint64_t n);
uint64_t parseTexts(uint64_t seed, uint64_t n);
uint64_t parseLong(uint64_t seed, uint64_t n);
uint64_t b64Corrupt(uint64_t seed, uint64_t n);
uint64_t parseInts(uint64_t seed, uint64_t n);
uint64_t parseIntsIn(uint64_t seed, uint64_t n);
uint64_t parseFloatsIn(uint64_t seed, uint64_t n);
uint64_t digits16Range(uint64_t lo, uint64_t hi);
uint64_t decRange(uint64_t lo, uint64_t hi);
uint64_t decRandom(uint64_t seed, uint64_t n);
uint64_t piecesRandom(uint64_t seed, uint64_t n);

static int fails = 0;
static void report(const char *what, uint64_t n, uint64_t bad) {
  printf("%-28s %12" PRIu64 " inputs, %" PRIu64 " differ\n", what, n, bad);
  if (bad) fails = 1;
}

int main(int argc, char **argv) {
  int all = argc > 1 && !strcmp(argv[1], "all");
  if (argc > 2 && !strcmp(argv[1], "fmt64")) {
    /* only the one-product digits against Schubfach's: `textcheck fmt64 N` */
    uint64_t k = strtoull(argv[2], 0, 10);
    report("fmt64 product vs Schubfach", k, fmt64Fast(15, k));
    return fails;
  }
  if (argc > 1 && !strcmp(argv[1], "digits")) {
    report("decimal every x < 10^8", 100000000, decRange(0, 100000000));
    report("16 digits, every a < 10^8", 100000000, digits16Range(0, 100000000));
    return fails;
  }
  uint64_t scale = argc > 2 ? strtoull(argv[2], 0, 10) : 1;
  uint64_t n = 200000 * scale;
  report("fmt64 random", n, fmt64Random(1, n));
  report("fmt64 edges (x 2 x 16)", 2 * 16 * (2047 + 308), fmt64Edges(16));
  report("fmt64 product vs Schubfach", 10 * n, fmt64Fast(14, 10 * n));
  report("fmt64 in place vs appended", 4 * n, fmt64At(16, 2 * n));
  report("JSON number vs F64.toStr", 2 * n, jsonNumText(17, n));
  report("toFixed vs big integers", 2 * n, fixedRef(18, n));
  report("fmt32 subnormals + low", 1 << 24, fmt32Range(0, 1 << 24));
  report("parse random", n, parseRandom(2, n));
  report("parse ties", n, parseTies(3, n));
  report("parse Clinger range", n + 4 * 49, parseClinger(9, n));
  report("utf8 random", n, utf8Random(4, n));
  report("parse texts", n, parseTexts(5, n));
  report("parse floats in a buffer", 5 * n, parseFloatsIn(13, 5 * n));
  report("parse long D.000 vs D", n, parseLong(10, n));
  report("parse ints", n, parseInts(6, n));
  report("parse ints in a buffer", 5 * n, parseIntsIn(12, 5 * n));
  report("decimal random", 2 * n, decRandom(7, n));
  report("decimal 0 .. 10^6", 1000000, decRange(0, 1000000));
  report("16 digits, a below 10^6", 1000000, digits16Range(0, 1000000));
  report("16 digits, a from 9.9 10^7", 1000000, digits16Range(99000000, 100000000));
  report("replace / split / lines", n, piecesRandom(8, n));
  report("base64 one byte changed", n, b64Corrupt(11, n));
  if (all) {
    report("decimal every x < 10^8", 100000000, decRange(0, 100000000));
    report("16 digits, every a < 10^8", 100000000, digits16Range(0, 100000000));
    report("fmt32 every positive", 0x7f800000ull, fmt32Range(0, 0x7f800000ull));
  }
  return fails;
}
