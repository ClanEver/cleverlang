/* driver MODE FN N: call export FN of stack.clvr with N and print the result.
   MODE main: on the main thread; a number: on a thread with a stack of that many bytes;
   foreign: on a stack the thread does not know (ucontext), 1 MiB (exit 3
   where the C library has none).
   Built with -DTRAP_RETURN for a --trap=return build: then prints the status of the call, the
   status of a second call, and the status and result of FN(9) after clv_reset. */
#if defined(__APPLE__)
#define _XOPEN_SOURCE 700
#define _DARWIN_C_SOURCE 1
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
#else
#define _GNU_SOURCE 1
#endif
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

/* musl has no ucontext */
#if !defined(__linux__) || defined(__GLIBC__)
#define FOREIGN 1
#include <ucontext.h>
static ucontext_t back, ctx;
#endif

#ifdef TRAP_RETURN
typedef uint32_t (*fn)(uint64_t, uint64_t *);
uint32_t self(uint64_t, uint64_t *), mutual(uint64_t, uint64_t *), frames(uint64_t, uint64_t *),
    reserve(uint64_t, uint64_t *), direct(uint64_t, uint64_t *), inPar(uint64_t, uint64_t *),
    flat(uint64_t, uint64_t *);
void clv_reset(void);
#else
typedef uint64_t (*fn)(uint64_t);
uint64_t self(uint64_t), mutual(uint64_t), frames(uint64_t), reserve(uint64_t), direct(uint64_t),
    inPar(uint64_t), flat(uint64_t);
#endif

static const struct { const char *name; fn f; } fns[] = {
  {"self", self}, {"mutual", mutual}, {"frames", frames}, {"reserve", reserve},
  {"direct", direct}, {"inPar", inPar}, {"flat", flat}};
static fn f;
static uint64_t n;

static void call(void) {
#ifdef TRAP_RETURN
  uint64_t r = 0;
  unsigned a = f(n, &r), b = f(9, &r);
  clv_reset();
  unsigned c = f(9, &r);
  printf("%u %u %u %llu\n", a, b, c, (unsigned long long)r);
#else
  printf("%llu\n", (unsigned long long)f(n));
#endif
  fflush(stdout);
}
static void *thread(void *p) { (void)p; call(); return 0; }

int main(int argc, char **argv) {
  if (argc < 4) return 2;
  for (size_t k = 0; k < sizeof fns / sizeof *fns; k++) if (!strcmp(argv[2], fns[k].name)) f = fns[k].f;
  n = strtoull(argv[3], 0, 10);
  if (!f) return 2;
  if (!strcmp(argv[1], "main")) { call(); return 0; }
  if (!strcmp(argv[1], "foreign")) {
#ifdef FOREIGN
    size_t size = (size_t)1 << 20;
    void *stack = mmap(0, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (stack == MAP_FAILED || getcontext(&ctx)) return 2;
    ctx.uc_stack.ss_sp = stack;
    ctx.uc_stack.ss_size = size;
    ctx.uc_link = &back;
    makecontext(&ctx, call, 0);
    return swapcontext(&back, &ctx) ? 2 : 0;
#else
    return 3;
#endif
  }
  pthread_attr_t a;
  pthread_t t;
  pthread_attr_init(&a);
  if (pthread_attr_setstacksize(&a, strtoull(argv[1], 0, 10)) || pthread_create(&t, &a, thread, 0)) return 2;
  pthread_join(t, 0);
  return 0;
}
