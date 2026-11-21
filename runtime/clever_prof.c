/* Measurement runtime of `clever profile` (SPEC-v2 §7.1) and region hooks of the counting
   build (§7.3). See clever_prof.h for the driver interface.

   Active only when the environment names a report file (CLEVER_PROF_OUT, set by
   tools/profile.py); then, for the process or the region between clv_prof_begin() and
   clv_prof_end():

   * hardware counters where the platform has them: on Linux perf_event_open, user-space
     `instructions` and `cycles` plus the `task-clock` software counter, each reported with
     the reason when it cannot be opened (no PMU in a VM: ENOENT; perf_event_paranoid > 2:
     EACCES); on macOS proc_pid_rusage(RUSAGE_INFO_V4) ri_instructions / ri_cycles;
   * samples of the interrupted program counter from a SIGPROF handler driven by
     setitimer(ITIMER_PROF) at CLEVER_PROF_HZ (default 1000);
   * the region's wall time.

   At exit it writes one JSON object to CLEVER_PROF_OUT. Program counters are symbolized by
   tools/profile.py; the report carries the runtime address of clv_prof_begin so that the
   tool can relate them to the binary's symbol table (PIE / ASLR slide), and for each
   distinct program counter the object file dladdr() names, so samples in shared libraries
   are attributed to the library.

   Builds with clang or gcc as C11 on Linux and macOS (aarch64, x86_64); elsewhere the
   samples are empty and the counters say why. */
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#include "clever_prof.h"

#include <dlfcn.h>
#include <errno.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/time.h>
#include <time.h>
#if defined(__APPLE__)
#include <sys/ucontext.h> /* <ucontext.h> needs _XOPEN_SOURCE there */
#else
#include <ucontext.h>
#endif
#include <unistd.h>

#if defined(__linux__)
#include <linux/perf_event.h>
#include <sys/ioctl.h>
#include <sys/syscall.h>
#elif defined(__APPLE__)
#include <libproc.h>
#include <sys/resource.h>
#endif

/* The counting build defines these (strong symbols win over these weak no-ops). */
__attribute__((weak)) void clv_counts_reset(void) {}
__attribute__((weak)) void clv_counts_freeze(void) {}

#define CLV_MAX_SAMPLES (1u << 20)
static uintptr_t clv_samples[CLV_MAX_SAMPLES];
static _Atomic size_t clv_nsamples, clv_dropped;
static _Atomic int clv_sampling;
static int clv_on, clv_region, clv_running, clv_done;
static long clv_hz = 1000;
static const char *clv_out;
static struct timespec clv_t0;
static double clv_wall_ns;

static uintptr_t clv_pc(void *ucv) {
  ucontext_t *uc = (ucontext_t *)ucv;
#if defined(__linux__) && defined(__aarch64__)
  return (uintptr_t)uc->uc_mcontext.pc;
#elif defined(__linux__) && defined(__x86_64__)
  return (uintptr_t)uc->uc_mcontext.gregs[REG_RIP];
#elif defined(__APPLE__) && defined(__aarch64__)
#ifdef __darwin_arm_thread_state64_get_pc
  return (uintptr_t)__darwin_arm_thread_state64_get_pc(uc->uc_mcontext->__ss);
#else
  return (uintptr_t)uc->uc_mcontext->__ss.__pc;
#endif
#elif defined(__APPLE__) && defined(__x86_64__)
  return (uintptr_t)uc->uc_mcontext->__ss.__rip;
#else
  (void)uc;
  return 0;
#endif
}

static void clv_on_sigprof(int sig, siginfo_t *si, void *uc) {
  (void)sig; (void)si;
  if (!atomic_load_explicit(&clv_sampling, memory_order_acquire)) return;
  size_t n = atomic_load_explicit(&clv_nsamples, memory_order_relaxed);
  for (;;) {
    if (n >= CLV_MAX_SAMPLES) {
      atomic_fetch_add_explicit(&clv_dropped, 1, memory_order_relaxed);
      return;
    }
    if (atomic_compare_exchange_weak_explicit(&clv_nsamples, &n, n + 1,
                                              memory_order_acq_rel,
                                              memory_order_relaxed)) {
      clv_samples[n] = clv_pc(uc);
      return;
    }
  }
}

/* ---- hardware counters ---- */

enum { CLV_NCOUNTERS = 3 };
static const char *const clv_counter_names[CLV_NCOUNTERS] = {"instructions", "cycles", "task-clock-ns"};
static int clv_have[CLV_NCOUNTERS];
static unsigned long long clv_value[CLV_NCOUNTERS];
static char clv_why[CLV_NCOUNTERS][160];

#if defined(__linux__)
static int clv_fd[CLV_NCOUNTERS] = {-1, -1, -1};

static void clv_counters_open(void) {
  static const struct { uint32_t type; uint64_t config; } ev[CLV_NCOUNTERS] = {
    {PERF_TYPE_HARDWARE, PERF_COUNT_HW_INSTRUCTIONS},
    {PERF_TYPE_HARDWARE, PERF_COUNT_HW_CPU_CYCLES},
    {PERF_TYPE_SOFTWARE, PERF_COUNT_SW_TASK_CLOCK}};
  int paranoid = -9;
  FILE *f = fopen("/proc/sys/kernel/perf_event_paranoid", "r");
  if (f) { if (fscanf(f, "%d", &paranoid) != 1) paranoid = -9; fclose(f); }
  for (int i = 0; i < CLV_NCOUNTERS; i++) {
    struct perf_event_attr a;
    memset(&a, 0, sizeof a);
    a.size = sizeof a;
    a.type = ev[i].type;
    a.config = ev[i].config;
    a.disabled = 1;
    a.exclude_kernel = 1;
    a.exclude_hv = 1;
    int fd = (int)syscall(SYS_perf_event_open, &a, 0, -1, -1, 0);
    if (fd < 0) {
      int e = errno;
      const char *hint = e == ENOENT || e == EOPNOTSUPP ? "no such event: no hardware PMU (a VM?)"
                       : e == EACCES || e == EPERM ? "not permitted: perf_event_paranoid too high"
                       : e == ENOSYS ? "perf_event_open not available" : "cannot open";
      snprintf(clv_why[i], sizeof clv_why[i], "perf_event_open: %s (%s; perf_event_paranoid=%d)",
               strerror(e), hint, paranoid);
    } else {
      clv_fd[i] = fd;
      clv_have[i] = 1;
    }
  }
}
static void clv_counters_start(void) {
  for (int i = 0; i < CLV_NCOUNTERS; i++)
    if (clv_fd[i] >= 0) { ioctl(clv_fd[i], PERF_EVENT_IOC_RESET, 0); ioctl(clv_fd[i], PERF_EVENT_IOC_ENABLE, 0); }
}
static void clv_counters_stop(void) {
  for (int i = 0; i < CLV_NCOUNTERS; i++) {
    if (clv_fd[i] < 0) continue;
    ioctl(clv_fd[i], PERF_EVENT_IOC_DISABLE, 0);
    unsigned long long v = 0;
    if (read(clv_fd[i], &v, sizeof v) != (ssize_t)sizeof v) {
      clv_have[i] = 0;
      snprintf(clv_why[i], sizeof clv_why[i], "read: %s", strerror(errno));
    }
    clv_value[i] = v;
  }
}
#elif defined(__APPLE__)
static struct rusage_info_v4 clv_ri0;
static int clv_ri_ok;
static void clv_counters_open(void) {
  clv_ri_ok = 1;
  snprintf(clv_why[2], sizeof clv_why[2], "no task-clock on macOS (see user/system CPU time)");
}
static int clv_ri(struct rusage_info_v4 *ri) {
  return proc_pid_rusage(getpid(), RUSAGE_INFO_V4, (rusage_info_t *)ri) == 0;
}
static void clv_counters_start(void) {
  if (!clv_ri(&clv_ri0)) {
    clv_ri_ok = 0;
    snprintf(clv_why[0], sizeof clv_why[0], "proc_pid_rusage: %s", strerror(errno));
    snprintf(clv_why[1], sizeof clv_why[1], "proc_pid_rusage: %s", strerror(errno));
  }
}
static void clv_counters_stop(void) {
  struct rusage_info_v4 ri;
  if (!clv_ri_ok || !clv_ri(&ri)) return;
  clv_value[0] = ri.ri_instructions - clv_ri0.ri_instructions;
  clv_value[1] = ri.ri_cycles - clv_ri0.ri_cycles;
  clv_have[0] = clv_have[1] = 1;
}
#else
static void clv_counters_open(void) {
  for (int i = 0; i < CLV_NCOUNTERS; i++)
    snprintf(clv_why[i], sizeof clv_why[i], "no counter interface on this system");
}
static void clv_counters_start(void) {}
static void clv_counters_stop(void) {}
#endif

/* ---- start / stop ---- */

static void clv_timer(long usec) {
  struct itimerval it;
  memset(&it, 0, sizeof it);
  it.it_interval.tv_sec = usec / 1000000;
  it.it_interval.tv_usec = usec % 1000000;
  it.it_value.tv_sec = usec / 1000000;
  it.it_value.tv_usec = usec % 1000000;
  setitimer(ITIMER_PROF, &it, 0);
}

static void clv_start(void) {
  atomic_store_explicit(&clv_nsamples, 0, memory_order_relaxed);
  atomic_store_explicit(&clv_dropped, 0, memory_order_relaxed);
  clv_counters_start();
  clock_gettime(CLOCK_MONOTONIC, &clv_t0);
  atomic_store_explicit(&clv_sampling, 1, memory_order_release);
  long hz = clv_hz > 0 ? clv_hz : 1000;
  long usec = 1000000 / hz;
  clv_timer(usec > 0 ? usec : 1);
  clv_running = 1;
}

static void clv_stop(void) {
  if (!clv_running) return;
  clv_timer(0);
  atomic_store_explicit(&clv_sampling, 0, memory_order_release);
  struct timespec t1;
  clock_gettime(CLOCK_MONOTONIC, &t1);
  clv_counters_stop();
  clv_wall_ns = (double)(t1.tv_sec - clv_t0.tv_sec) * 1e9 + (double)(t1.tv_nsec - clv_t0.tv_nsec);
  clv_running = 0;
}

void clv_prof_begin(void) {
  clv_counts_reset();
  if (!clv_on || clv_done) return;
  clv_stop();
  clv_region = 1;
  clv_start();
}

void clv_prof_end(void) {
  clv_counts_freeze();
  if (!clv_on || clv_done) return;
  clv_stop();
  clv_done = 1;
}

/* ---- report ---- */

static void clv_json_str(FILE *f, const char *s) {
  fputc('"', f);
  for (; s && *s; s++) {
    unsigned char c = (unsigned char)*s;
    if (c == '"' || c == '\\') fprintf(f, "\\%c", c);
    else if (c < 32) fprintf(f, "\\u%04x", c);
    else fputc(c, f);
  }
  fputc('"', f);
}

static int clv_cmp_pc(const void *a, const void *b) {
  uintptr_t x = *(const uintptr_t *)a, y = *(const uintptr_t *)b;
  return x < y ? -1 : x > y;
}

static void clv_report(void) {
  clv_stop();
  FILE *f = fopen(clv_out, "w");
  if (!f) { perror(clv_out); return; }
  size_t n = atomic_load_explicit(&clv_nsamples, memory_order_acquire);
  if (n > CLV_MAX_SAMPLES) n = CLV_MAX_SAMPLES;
  if (n > 1) qsort(clv_samples, n, sizeof clv_samples[0], clv_cmp_pc);
  size_t dropped = atomic_load_explicit(&clv_dropped, memory_order_acquire);
  Dl_info self;
  memset(&self, 0, sizeof self);
  dladdr((void *)&clv_prof_begin, &self);
  fprintf(f, "{\"region\": %s, \"hz\": %ld, \"wall_ns\": %.0f,\n", clv_region ? "true" : "false",
          clv_hz, clv_wall_ns);
  fprintf(f, " \"anchor\": \"%#llx\", \"self\": ", (unsigned long long)(uintptr_t)&clv_prof_begin);
  clv_json_str(f, self.dli_fname);
  fprintf(f, ",\n \"counters\": {");
  for (int i = 0; i < CLV_NCOUNTERS; i++) {
    fprintf(f, "%s\"%s\": ", i ? ", " : "", clv_counter_names[i]);
    if (clv_have[i]) fprintf(f, "{\"value\": %llu}", clv_value[i]);
    else { fprintf(f, "{\"error\": "); clv_json_str(f, clv_why[i]); fprintf(f, "}"); }
  }
  fprintf(f, "},\n \"samples\": %zu, \"dropped\": %zu,\n \"pcs\": [", n, dropped);
  int first = 1;
  for (size_t i = 0; i < n;) {
    size_t j = i;
    while (j < n && clv_samples[j] == clv_samples[i]) j++;
    Dl_info d;
    memset(&d, 0, sizeof d);
    int ok = dladdr((void *)clv_samples[i], &d);
    int inself = ok && d.dli_fbase == self.dli_fbase;
    fprintf(f, "%s\n  [\"%#llx\", %zu, ", first ? "" : ",", (unsigned long long)clv_samples[i], j - i);
    if (inself) fprintf(f, "null, null");
    else {
      clv_json_str(f, ok ? d.dli_fname : "?");
      fprintf(f, ", ");
      if (ok && d.dli_sname) clv_json_str(f, d.dli_sname); else fprintf(f, "null");
    }
    fprintf(f, "]");
    first = 0;
    i = j;
  }
  fprintf(f, "]}\n");
  fclose(f);
}

__attribute__((constructor)) static void clv_prof_init(void) {
  clv_out = getenv("CLEVER_PROF_OUT");
  if (!clv_out || !*clv_out) return;
  clv_on = 1;
  const char *hz = getenv("CLEVER_PROF_HZ");
  if (hz && *hz) clv_hz = strtol(hz, 0, 10);
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = clv_on_sigprof;
  sa.sa_flags = SA_SIGINFO | SA_RESTART;
  sigemptyset(&sa.sa_mask);
  sigaction(SIGPROF, &sa, 0);
  clv_counters_open();
  atexit(clv_report);
  clv_start();
}
