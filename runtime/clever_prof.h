/* Measurement runtime of `clever profile` and of the counting build (SPEC-v2 §7.1, §7.3).

   A driver may bracket its region of interest:

       #include "clever_prof.h"
       clv_prof_begin();   // discard what was measured so far, start measuring
       ... calls into the Clever exports ...
       clv_prof_end();     // stop; the report covers only the bracketed region

   Without the calls, the whole process is measured. Linked into any driver, the functions
   do nothing unless `clever profile` asks for a report (environment CLEVER_PROF_OUT) or the
   program is a counting build (`clever c --count-checks`), whose counters they reset and
   freeze. They may be called once per process. */
#ifndef CLEVER_PROF_H
#define CLEVER_PROF_H
#ifdef __cplusplus
extern "C" {
#endif
void clv_prof_begin(void);
void clv_prof_end(void);
#ifdef __cplusplus
}
#endif
#endif
