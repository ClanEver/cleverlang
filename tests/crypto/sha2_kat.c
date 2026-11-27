/* Known-answer driver for lib/crypto/sha256.clvr and sha512.clvr on the C path
   (tests/crypto/sha2_kat.py builds it with -DDLEN=32|64 -DCTXLEN=104|200 and the export
   names -DONESHOT, -DSPEC, -DPORTABLE, -DINIT, -DUPDATE, -DFINAL, and feeds it the vectors on stdin).

   Input lines:
     M <hex message or '-'> <hex digest>     one-shot, specification-style, portable and
                                             streaming (five ways of cutting the message)
                                             must all give the digest
     C <hex seed> <hex digest> x 100         NIST SHAVS Monte Carlo test: 100 checkpoints
                                             of 1000 chained hashes each
   Prints `ok <messages> <monte checkpoints>` or the first mismatch, exit 1. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void ONESHOT(uint8_t *out, const uint8_t *msg, uint64_t len);
void SPEC(uint8_t *out, const uint8_t *msg, uint64_t len);
void PORTABLE(uint8_t *out, const uint8_t *msg, uint64_t len);
void INIT(uint8_t *ctx);
void UPDATE(uint8_t *ctx, const uint8_t *msg, uint64_t len);
void FINAL(const uint8_t *ctx, uint8_t *out);

static size_t unhex(const char *s, uint8_t *out) {
  size_t n = 0;
  if (s[0] == '-') return 0;
  for (; s[0] && s[1]; s += 2) {
    unsigned v;
    sscanf(s, "%2x", &v);
    out[n++] = (uint8_t)v;
  }
  return n;
}

static int fail(const char *what, size_t len) {
  printf("FAIL %s, message of %zu bytes\n", what, len);
  return 1;
}

/* Streaming with the message cut in pieces of `step(k)` bytes; the digest is also taken
   half way, which must not disturb the context. */
static int stream(const uint8_t *msg, size_t len, const uint8_t *want, int how) {
  uint8_t ctx[CTXLEN], out[DLEN], scratch[DLEN];
  uint64_t x = 0x243f6a8885a308d3ULL ^ len;
  size_t off = 0, k = 0;
  memset(ctx, 0xA5, sizeof ctx);
  INIT(ctx);
  while (off < len) {
    size_t n;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    switch (how) {
      case 0: n = 1; break;                              /* byte at a time */
      case 1: n = (size_t)(x % (3 * DLEN * 2)); break;   /* random, up to three blocks */
      case 2: n = DLEN * 2; break;                       /* whole blocks */
      case 3: n = k == 0 ? 1 : DLEN * 2; break;          /* one byte, then block-sized */
      default: n = DLEN * 2 - 1; break;                  /* one short of a block */
    }
    if (n > len - off) n = len - off;
    UPDATE(ctx, msg + off, n);
    off += n;
    if (k++ == 2) FINAL(ctx, scratch);
  }
  FINAL(ctx, out);
  return memcmp(out, want, DLEN) != 0;
}

int main(void) {
  size_t cap = 1 << 20, nmsg = 0, nmonte = 0;
  char *line = malloc(cap), *tok;
  uint8_t *msg = malloc(cap / 2), want[DLEN], out[DLEN];
  while (fgets(line, (int)cap, stdin)) {
    char kind = line[0];
    tok = strtok(line + 1, " \n");
    if (kind == 'M') {
      size_t len = unhex(tok, msg);
      unhex(strtok(NULL, " \n"), want);
      memset(out, 0x5A, DLEN);
      ONESHOT(out, msg, len);
      if (memcmp(out, want, DLEN)) return fail("one-shot", len);
      memset(out, 0x5A, DLEN);
      SPEC(out, msg, len);
      if (memcmp(out, want, DLEN)) return fail("specification-style", len);
      memset(out, 0x5A, DLEN);
      PORTABLE(out, msg, len);
      if (memcmp(out, want, DLEN)) return fail("portable", len);
      for (int how = 0; how < 5; how++)
        if (stream(msg, len, want, how)) return fail("streaming", len);
      nmsg++;
    } else if (kind == 'C') {
      uint8_t md[3][DLEN], m[3 * DLEN];
      unhex(tok, md[2]);
      for (int j = 0; j < 100; j++) {
        memcpy(md[0], md[2], DLEN);
        memcpy(md[1], md[2], DLEN);
        for (int i = 3; i < 1003; i++) {
          memcpy(m, md[0], DLEN); memcpy(m + DLEN, md[1], DLEN); memcpy(m + 2 * DLEN, md[2], DLEN);
          memcpy(md[0], md[1], DLEN); memcpy(md[1], md[2], DLEN);
          ONESHOT(md[2], m, 3 * DLEN);
        }
        unhex(strtok(NULL, " \n"), want);
        if (memcmp(md[2], want, DLEN)) { printf("FAIL Monte Carlo checkpoint %d\n", j); return 1; }
        nmonte++;
      }
    }
  }
  printf("ok %zu %zu\n", nmsg, nmonte);
  free(msg);
  free(line);
  return 0;
}
