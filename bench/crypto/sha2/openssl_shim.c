/* OpenSSL's SHA-256 / SHA-512 (ARMv8 assembly, CPU features detected at run time) behind
   the benchmark driver's signature. Optional baseline: bench.py links it when it finds a
   static libcrypto, or on Linux the system's shared one.

   The digest is fetched once and one context is reused, as a program that hashes many
   messages does with OpenSSL 3. The one-shot SHA256() / SHA512() fetch the digest from the
   provider on every call, about 100 ns, which at 64 B is most of the time and made OpenSSL
   look 3x slower than it is (an audit found this; SHA*_Init/Update/Final measured the same
   as this within 1%). Some Linux systems ship the library without its headers; the
   functions are then declared here, with the prototypes of OpenSSL 3's <openssl/evp.h>. */
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#if __has_include(<openssl/evp.h>)
#include <openssl/evp.h>
#else
typedef struct evp_md_st EVP_MD;
typedef struct evp_md_ctx_st EVP_MD_CTX;
typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;
typedef struct engine_st ENGINE;
EVP_MD_CTX *EVP_MD_CTX_new(void);
EVP_MD *EVP_MD_fetch(OSSL_LIB_CTX *ctx, const char *algorithm, const char *properties);
int EVP_DigestInit_ex(EVP_MD_CTX *ctx, const EVP_MD *type, ENGINE *impl);
int EVP_DigestUpdate(EVP_MD_CTX *ctx, const void *d, size_t cnt);
int EVP_DigestFinal_ex(EVP_MD_CTX *ctx, unsigned char *md, unsigned int *s);
#endif

static EVP_MD_CTX *ctx;
static EVP_MD *md256, *md512;

static void digest(EVP_MD **md, const char *name, uint8_t *out, const uint8_t *msg, uint64_t len) {
  if (!ctx) ctx = EVP_MD_CTX_new();
  if (!*md) *md = EVP_MD_fetch(NULL, name, NULL);
  if (!ctx || !*md || !EVP_DigestInit_ex(ctx, *md, NULL) ||
      !EVP_DigestUpdate(ctx, msg, (size_t)len) || !EVP_DigestFinal_ex(ctx, out, NULL))
    abort();
}

void ossl_sha256(uint8_t *out, const uint8_t *msg, uint64_t len) { digest(&md256, "SHA256", out, msg, len); }
void ossl_sha512(uint8_t *out, const uint8_t *msg, uint64_t len) { digest(&md512, "SHA512", out, msg, len); }
