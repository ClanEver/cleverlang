/* One Vesta MSM (lib/crypto/vesta.clvr) for deterministic measurements: check executions
   (with the counting instrumentation of msm_census.py) and instruction counts (icount.c).
   Usage: msm_census DATA n c [skip]
   DATA: 8n canonical base limbs (x, y) then 4n scalar limbs, little-endian u64.
   Prints the affine result limbs. With ICOUNT_MARK set, raises SIGUSR1 right before and
   right after the MSM so a tracer can count only that region; with `skip` the MSM is not
   run (the setup alone, for a whole-process difference on systems without a tracer). */
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
uint64_t vesta_msm_scratch_len(uint64_t, uint64_t);
_Bool vesta_msm(uint64_t*, const uint64_t*, uint64_t, const uint64_t*, uint64_t, uint64_t*,
                uint64_t, uint64_t, uint64_t);
void vesta_to_mont(uint64_t*, uint64_t, uint64_t);
/* defined by the counting instrumentation of msm_census.py: counts only the MSM */
__attribute__((weak)) void clv_census_reset(void);
int main(int argc, char** argv) {
  if (argc < 4) { fprintf(stderr, "usage: %s DATA n c [skip]\n", argv[0]); return 2; }
  uint64_t n = strtoull(argv[2], 0, 10), c = strtoull(argv[3], 0, 10);
  int skip = argc > 4;
  uint64_t* p = malloc(64 * n); uint64_t* s = malloc(32 * n);
  FILE* f = fopen(argv[1], "rb");
  if (!f || fread(p, 8, 8 * n, f) != 8 * n || fread(s, 8, 4 * n, f) != 4 * n) {
    fprintf(stderr, "cannot read %s\n", argv[1]); return 2;
  }
  fclose(f);
  vesta_to_mont(p, 8 * n, n);
  uint64_t L = vesta_msm_scratch_len(n, c);
  uint64_t* sc = calloc(L, 8);
  uint64_t out[8] = {0};
  int mark = getenv("ICOUNT_MARK") != 0;
  if (clv_census_reset) clv_census_reset();
  if (mark) raise(SIGUSR1);
  _Bool id = skip ? 1 : vesta_msm(out, p, 8 * n, s, 4 * n, sc, L, n, c);
  if (mark) raise(SIGUSR1);
  printf("%d", (int)id);
  for (int i = 0; i < 8; i++) printf(" %llu", (unsigned long long)out[i]);
  printf("\n");
  return 0;
}
