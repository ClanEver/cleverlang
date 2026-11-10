/* OpenSSL's SHA-256 / SHA-512 (ARMv8 assembly, CPU features detected at run time) behind
   the benchmark driver's signature. Optional baseline: bench.py links it when it finds a
   static libcrypto, or on Linux the system's shared one. Some Linux systems ship the
   library without its headers; the two one-shot functions are then declared here, with
   the prototypes of OpenSSL 3's <openssl/sha.h>. */
#include <stddef.h>
#include <stdint.h>
#if __has_include(<openssl/sha.h>)
#include <openssl/sha.h>
#else
unsigned char *SHA256(const unsigned char *d, size_t n, unsigned char *md);
unsigned char *SHA512(const unsigned char *d, size_t n, unsigned char *md);
#endif

void ossl_sha256(uint8_t *out, const uint8_t *msg, uint64_t len) { SHA256(msg, (size_t)len, out); }
void ossl_sha512(uint8_t *out, const uint8_t *msg, uint64_t len) { SHA512(msg, (size_t)len, out); }
