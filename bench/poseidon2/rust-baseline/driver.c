/* Native timing driver for bench/poseidon2/rust-baseline/bench.sh.
 *
 * Calls FN(n) (a `uint64_t FN(uint32_t)` symbol: Clever's emitted C, or the
 * Rust staticlib) once untimed as a warm-up, then REPS timed times, printing
 * one line per timed call:
 *
 *   RUN <xor> <elapsed ns>
 *
 * Usage: driver N REPS        (FN is fixed at compile time with -DFN=name)
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

#ifndef FN
#error "compile with -DFN=<symbol>"
#endif

uint64_t FN(uint32_t n);

static uint64_t now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000u + (uint64_t)ts.tv_nsec;
}

int main(int argc, char **argv) {
  if (argc != 3) {
    fprintf(stderr, "usage: %s N REPS\n", argv[0]);
    return 2;
  }
  uint32_t n = (uint32_t)strtoul(argv[1], NULL, 10);
  int reps = atoi(argv[2]);
  /* Results go through a volatile so no call can be dropped or merged. */
  volatile uint64_t sink = FN(n);
  for (int i = 0; i < reps; i++) {
    uint64_t t0 = now_ns();
    sink = FN(n);
    uint64_t t1 = now_ns();
    printf("RUN %" PRIu64 " %" PRIu64 "\n", (uint64_t)sink, t1 - t0);
  }
  return 0;
}
