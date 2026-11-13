#include "simdutf.h"
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <sys/mman.h>
#include <unistd.h>

extern "C" bool utf8_validate(const uint8_t *, uint64_t);
using Validate = bool (*)(const uint8_t *, uint64_t);
static bool competitor(const uint8_t *s, uint64_t n) {
  return simdutf::validate_utf8(reinterpret_cast<const char *>(s), n);
}
// Independent scalar decoder: decode code points, then enforce minimal width,
// scalar-value range, and exclusion of UTF-16 surrogates.
static bool reference(const uint8_t *s, size_t n) {
  size_t i = 0;
  while (i < n) {
    uint32_t cp = s[i++], minimum = 0;
    unsigned remaining = 0;
    if (cp < 128) continue;
    if (cp >= 0xc2 && cp <= 0xdf) { cp &= 31; minimum = 0x80; remaining = 1; }
    else if (cp >= 0xe0 && cp <= 0xef) { cp &= 15; minimum = 0x800; remaining = 2; }
    else if (cp >= 0xf0 && cp <= 0xf4) { cp &= 7; minimum = 0x10000; remaining = 3; }
    else return false;
    if (n-i < remaining) return false;
    while (remaining--) {
      if ((s[i] & 0xc0) != 0x80) return false;
      cp = (cp << 6) | (s[i++] & 63);
    }
    if (cp < minimum || cp > 0x10ffff || (cp >= 0xd800 && cp <= 0xdfff)) return false;
  }
  return true;
}
static uint64_t state = 0x7934ab517cd06219ULL;
static uint64_t random_word() {
  state ^= state << 13; state ^= state >> 7; state ^= state << 17; return state;
}
static unsigned encode(uint32_t cp, uint8_t *p) {
  if (cp < 0x80) { p[0] = uint8_t(cp); return 1; }
  if (cp < 0x800) { p[0] = uint8_t(0xc0 | (cp >> 6)); p[1] = uint8_t(0x80 | (cp & 63)); return 2; }
  if (cp < 0x10000) {
    p[0] = uint8_t(0xe0 | (cp >> 12)); p[1] = uint8_t(0x80 | ((cp >> 6) & 63));
    p[2] = uint8_t(0x80 | (cp & 63)); return 3;
  }
  p[0] = uint8_t(0xf0 | (cp >> 18)); p[1] = uint8_t(0x80 | ((cp >> 12) & 63));
  p[2] = uint8_t(0x80 | ((cp >> 6) & 63)); p[3] = uint8_t(0x80 | (cp & 63)); return 4;
}
static std::vector<uint8_t> corpus(const std::string &kind, size_t n) {
  std::vector<uint8_t> v(n, 'a');
  size_t i = 0;
  while (i < n) {
    auto r = random_word(); uint32_t cp;
    if (kind == "ascii" || kind == "invalid-end") cp = 32 + r % 95;
    else if (kind == "latin") cp = 0x80 + r % 0x780;
    else if (kind == "cjk") cp = 0x4e00 + r % 9000;
    else if (kind == "emoji") cp = 0x1f300 + r % 0x500;
    else if (kind == "mixed") {
      switch (r % 5) {
      case 0: case 1: cp = 32 + (r >> 8) % 95; break;
      case 2: cp = 0x80 + (r >> 8) % 0x780; break;
      case 3: cp = 0x4e00 + (r >> 8) % 9000; break;
      default: cp = 0x1f300 + (r >> 8) % 0x500; break;
      }
    } else if (kind == "sparse") cp = i % 251 == 0 ? 0x20ac : 32 + r % 95;
    else { std::fprintf(stderr, "unknown corpus\n"); std::exit(2); }
    uint8_t bytes[4]; auto width = encode(cp, bytes);
    if (width > n-i) break; // remaining prefilled ASCII bytes keep the corpus valid
    std::memcpy(v.data()+i, bytes, width); i += width;
  }
  if (kind == "invalid-end" && n) v.back() = 0xff;
  return v;
}
static size_t checks = 0;
static void check(const uint8_t *p, size_t n) {
  bool expected = reference(p,n);
  bool ours = utf8_validate(p,n), theirs = competitor(p,n);
  if (ours != expected || theirs != expected) {
    std::fprintf(stderr, "FAIL len=%zu expected=%d clever=%d simdutf=%d bytes=", n, expected, ours, theirs);
    for (size_t i = 0; i < std::min(n,size_t(96)); ++i) std::fprintf(stderr, "%02x", p[i]);
    std::fprintf(stderr, "\n"); std::exit(1);
  }
  ++checks;
}
static void validate() {
  uint8_t small[4] = {};
  check(small,0);
  for (unsigned a = 0; a < 256; ++a) {
    small[0] = uint8_t(a); check(small,1);
    for (unsigned b = 0; b < 256; ++b) {
      small[1] = uint8_t(b); check(small,2);
      for (unsigned c = 0; c < 256; ++c) { small[2] = uint8_t(c); check(small,3); }
    }
  }
  std::puts("PASS every byte string of length 0..3"); std::fflush(stdout);
  for (uint32_t cp = 0; cp <= 0x10ffff; ++cp) {
    if (cp >= 0xd800 && cp <= 0xdfff) continue;
    auto width = encode(cp,small); check(small,width);
  }
  // Boundary scalars, illegal scalar values, all lead/continuation classes,
  // every split across SIMD/block boundaries, and every possible truncation.
  std::vector<uint8_t> v(256,'a');
  const uint32_t points[] = {0,0x7f,0x80,0x7ff,0x800,0xd7ff,0xd800,0xdfff,0xe000,
                            0xffff,0x10000,0x10ffff,0x110000};
  for (size_t offset = 0; offset < 128; ++offset) {
    for (auto cp : points) {
      std::fill(v.begin(),v.end(),'a'); auto width = encode(cp,v.data()+offset);
      for (size_t end = offset; end <= offset+width+1; ++end) check(v.data(),end);
      check(v.data(),v.size());
      for (unsigned pos = 0; pos < width; ++pos) {
        auto old = v[offset+pos];
        for (unsigned b = 0; b < 256; ++b) { v[offset+pos] = uint8_t(b); check(v.data(),v.size()); }
        v[offset+pos] = old;
      }
    }
  }
  for (size_t n = 0; n <= 4096; ++n) {
    auto valid = corpus("mixed",n);
    for (size_t align = 0; align < 16; ++align) {
      std::vector<uint8_t> storage(n+align+1);
      std::copy(valid.begin(),valid.end(),storage.begin()+align);
      check(storage.data()+align,n);
      if (n) { storage[align+random_word()%n] = uint8_t(random_word()); check(storage.data()+align,n); }
    }
  }
  for (int k = 0; k < 20000; ++k) {
    size_t n = random_word()%1025; std::vector<uint8_t> bytes(n+1);
    for (auto &b : bytes) b = uint8_t(random_word()); check(bytes.data(),n);
  }
  size_t page = size_t(sysconf(_SC_PAGESIZE));
  auto mem = static_cast<uint8_t *>(mmap(nullptr,2*page,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANON,-1,0));
  if (mem == MAP_FAILED || mprotect(mem+page,page,PROT_NONE)) std::exit(2);
  for (size_t n = 0; n <= 1024; ++n) {
    auto data = corpus("mixed",n); std::copy(data.begin(),data.end(),mem+page-n);
    check(mem+page-n,n);
    if (n) { mem[page-1]=0xff; check(mem+page-n,n); }
  }
  munmap(mem,2*page);
  std::printf("PASS %zu cases: scalar oracle = Clever = simdutf; includes guard pages and all Unicode scalars\n",checks);
}
int main(int argc,char **argv) {
  competitor(reinterpret_cast<const uint8_t *>(""),0); // initialize runtime dispatch
  if (argc==2 && std::string(argv[1])=="check") { validate(); return 0; }
  if (argc==2 && std::string(argv[1])=="info") {
    std::puts(std::string(simdutf::get_active_implementation()->name()).c_str()); return 0;
  }
  if (argc!=5) return 2;
  std::string impl=argv[1], kind=argv[2];
  if (impl!="clever" && impl!="simdutf") return 2;
  size_t n=std::strtoull(argv[3],nullptr,10), iters=std::strtoull(argv[4],nullptr,10);
  auto data=corpus(kind,n); bool expected=reference(data.data(),n);
  Validate f=impl=="clever" ? utf8_validate : competitor;
  for (int i=0;i<100;++i) if (f(data.data(),n)!=expected) return 1;
  auto start=std::chrono::steady_clock::now(); uint64_t count=0;
  for (size_t i=0;i<iters;++i) count+=f(data.data(),n);
  auto end=std::chrono::steady_clock::now();
  if (count!=(expected ? iters : 0)) return 1;
  uint64_t checksum=0; for (auto b:data) checksum=checksum*31+b;
  double ns=std::chrono::duration<double,std::nano>(end-start).count()/iters;
  std::printf("%.6f %llu %d\n",ns,static_cast<unsigned long long>(checksum),expected);
}
