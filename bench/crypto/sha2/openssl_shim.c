/* OpenSSL's SHA-256 / SHA-512 (ARMv8 assembly, CPU features detected at run time) behind
   the benchmark driver's signature. Optional baseline: bench.py links it when it finds a
   static libcrypto. */
#include <stdint.h>
#include <openssl/sha.h>

void ossl_sha256(uint8_t *out, const uint8_t *msg, uint64_t len) { SHA256(msg, (size_t)len, out); }
void ossl_sha512(uint8_t *out, const uint8_t *msg, uint64_t len) { SHA512(msg, (size_t)len, out); }
