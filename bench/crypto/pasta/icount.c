/* Count the user-space instructions a program executes between two SIGUSR1 it raises
   (Linux: ptrace single-stepping; deterministic, slow: about a microsecond per
   instruction). Without a PMU in the VM this stands in for `perf stat -e instructions`.
   Usage: ICOUNT_MARK=1 icount PROGRAM ARGS...   prints `instructions N` on stderr.
   Other systems: prints a message and exits 3 (msm_census.py then uses the
   whole-process counter of `/usr/bin/time -l` with and without the MSM). */
#include <stdio.h>
#ifndef __linux__
int main(void) { fprintf(stderr, "icount: needs Linux ptrace\n"); return 3; }
#else
#include <signal.h>
#include <stdint.h>
#include <sys/ptrace.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>
int main(int argc, char** argv) {
  if (argc < 2) { fprintf(stderr, "usage: icount PROGRAM ARGS...\n"); return 2; }
  pid_t pid = fork();
  if (pid == 0) {
    ptrace(PTRACE_TRACEME, 0, 0, 0);
    execvp(argv[1], argv + 1);
    perror("execvp");
    _exit(127);
  }
  int st;
  waitpid(pid, &st, 0);                    /* stopped at exec */
  int phase = 0;                           /* 0: before, 1: counting, 2: after */
  uint64_t n = 0;
  int sig = 0;
  for (;;) {
    ptrace(phase == 1 ? PTRACE_SINGLESTEP : PTRACE_CONT, pid, 0, (void*)(intptr_t)sig);
    if (waitpid(pid, &st, 0) < 0) { perror("waitpid"); return 2; }
    if (WIFEXITED(st) || WIFSIGNALED(st)) break;
    sig = 0;
    if (!WIFSTOPPED(st)) continue;
    int s = WSTOPSIG(st);
    if (s == SIGUSR1) { phase++; continue; }
    if (s == SIGTRAP) { if (phase == 1) n++; continue; }
    sig = s;                               /* deliver any other signal */
  }
  if (phase < 2) { fprintf(stderr, "icount: saw %d of 2 SIGUSR1 marks\n", phase); return 2; }
  fprintf(stderr, "instructions %llu\n", (unsigned long long)n);
  return WIFEXITED(st) ? WEXITSTATUS(st) : 1;
}
#endif
