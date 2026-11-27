/* Weak stand-ins for every Clever export bench/crypto/pasta/one.c references, so that one.c
   links with one Clever object: lib/crypto/pasta.clvr for the field rows, vesta.clvr for the
   MSM rows (since packages, vesta.clvr's C no longer carries pasta.clvr's exports), and
   vesta.clvr of older checkouts, which lack the threaded and fixed-base MSMs.
   bench/scoreboard.py links this file into every one.c binary; the object's definitions
   override the stand-ins, and a row only calls functions its object defines, so the
   stand-ins never run. */
#include <stdint.h>
#include <stdlib.h>

#define WEAK __attribute__((weak))
#define FIELD(f)                                                                          \
  WEAK void f##_mul_chain(uint64_t* x, const uint64_t* y, uint32_t n) { (void)x; (void)y; (void)n; abort(); } \
  WEAK void f##_sq_chain(uint64_t* x, uint32_t n) { (void)x; (void)n; abort(); }           \
  WEAK void f##_mul_tput(uint64_t* x, const uint64_t* y, uint32_t n) { (void)x; (void)y; (void)n; abort(); }
FIELD(fp)
FIELD(fq)
WEAK uint64_t vesta_msm_scratch_len(uint64_t n, uint64_t c) { (void)n; (void)c; abort(); }
WEAK _Bool vesta_msm(uint64_t* o, const uint64_t* b, uint64_t bl, const uint64_t* k, uint64_t kl,
                     uint64_t* s, uint64_t sl, uint64_t n, uint64_t c) {
  (void)o; (void)b; (void)bl; (void)k; (void)kl; (void)s; (void)sl; (void)n; (void)c; abort();
}
WEAK void vesta_to_mont(uint64_t* p, uint64_t l, uint64_t n) { (void)p; (void)l; (void)n; abort(); }
WEAK uint64_t vesta_fixed_table_len(uint64_t n, uint64_t c) { (void)n; (void)c; abort(); }
WEAK uint64_t vesta_fixed_scratch_len(uint64_t n, uint64_t c) { (void)n; (void)c; abort(); }
WEAK void vesta_prepare(uint64_t* t, uint64_t tl, const uint64_t* b, uint64_t bl, uint64_t* s,
                        uint64_t sl, uint64_t n, uint64_t c) {
  (void)t; (void)tl; (void)b; (void)bl; (void)s; (void)sl; (void)n; (void)c; abort();
}
WEAK _Bool vesta_msm_fixed(uint64_t* o, const uint64_t* t, uint64_t tl, const uint64_t* k,
                           uint64_t kl, uint64_t* s, uint64_t sl, uint64_t n, uint64_t c) {
  (void)o; (void)t; (void)tl; (void)k; (void)kl; (void)s; (void)sl; (void)n; (void)c; abort();
}
WEAK uint64_t vesta_msm_par_scratch_len(uint64_t n, uint64_t c, uint64_t tp, uint64_t wp) {
  (void)n; (void)c; (void)tp; (void)wp; abort();
}
WEAK _Bool vesta_msm_par(uint64_t* o, const uint64_t* b, uint64_t bl, const uint64_t* k,
                         uint64_t kl, uint64_t* pre, uint64_t pl, uint64_t* s, uint64_t sl,
                         uint64_t n, uint64_t c, uint64_t tp, uint64_t wp) {
  (void)o; (void)b; (void)bl; (void)k; (void)kl; (void)pre; (void)pl; (void)s; (void)sl;
  (void)n; (void)c; (void)tp; (void)wp; abort();
}
WEAK uint64_t vesta_msm_fixed_par_scratch_len(uint64_t n, uint64_t c, uint64_t tp) {
  (void)n; (void)c; (void)tp; abort();
}
WEAK _Bool vesta_msm_fixed_par(uint64_t* o, const uint64_t* t, uint64_t tl, const uint64_t* k,
                               uint64_t kl, uint64_t* s, uint64_t sl, uint64_t n, uint64_t c,
                               uint64_t tp) {
  (void)o; (void)t; (void)tl; (void)k; (void)kl; (void)s; (void)sl; (void)n; (void)c; (void)tp;
  abort();
}
