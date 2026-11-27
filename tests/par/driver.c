/* tests/par/run.sh: hash the leaves of the sizes on the command line with
 * examples/par_hash.clvr and print one FNV-1a-64 of the digests per size.
 * Leaf byte k of a message of n bytes with seed s is ((k * 2654435761 + s) >> 13) & 255,
 * the formula tests/par/check.py uses. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

void hashLeaves(uint8_t *out, uint64_t out_len, const uint8_t *leaves, uint64_t leaves_len);

int main(int argc, char **argv) {
  for (int a = 1; a + 1 < argc; a += 2) {
    uint64_t n = strtoull(argv[a], 0, 10), s = strtoull(argv[a + 1], 0, 10);
    uint64_t m = n / 64 * 32;
    uint8_t *leaves = malloc(n ? n : 1), *out = malloc(m ? m : 1);
    for (uint64_t k = 0; k < n; k++) leaves[k] = (uint8_t)(((k * 2654435761u + s) >> 13) & 255);
    for (uint64_t k = 0; k < m; k++) out[k] = 0xA5;
    hashLeaves(out, m, leaves, n);
    uint64_t h = 0xcbf29ce484222325u;
    for (uint64_t k = 0; k < m; k++) h = (h ^ out[k]) * 0x100000001b3u;
    printf("%" PRIu64 " %016" PRIx64 "\n", n, h);
    free(leaves);
    free(out);
  }
  return 0;
}
