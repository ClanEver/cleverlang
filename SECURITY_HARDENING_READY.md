# SECURITY_HARDENING_READY — `feat/security-hardening`

Branch `feat/security-hardening`, from `main` @ `01b3f6b4`. Not pushed. Every block below is
verbatim output of a command run on this branch, on this machine. The baseline compiler for the
"before" receipts is the `clever` binary built from `01b3f6b4` (copied out of the main checkout,
unmodified). Caveats are stated where they apply and gathered at the end.

```
$ git log --oneline main..HEAD
b12d937d fix(wasm-direct): one or two lane moves keep simd128 (tests/wasm_direct gen)
eb5a0566 fix(secrets): stack scrub without alloca; asm expectations read secret bodies
e8fa4894 fix(wasm-direct): keep tbl16 as i8x16.swizzle; check_tbl16 passes without SKIP_TBL16
b425c4ea feat(sandbox): --sandbox, the kernel enforces the capabilities main can exercise
0976b4e9 feat(secrets): clever secrets --verify-bin, the AArch64 code of secret functions
e90d3743 feat(secrets): erase the stack of secret computations by default; --dit (SPEC-v1 §9.7)
dfcbacae test(trust): hash invariance reads fmt.clv.txt, the tracked file
eb7aff34 fix(recursion): a recursive group of partial funs needs no measure (SPEC-v3 §4.2)
5cd52b82 fix(ownership): generic code shares borrowed heap values (keyList/valueList/toBuf use after free)

$ clang --version | head -1
Apple clang version 21.0.0 (clang-2100.3.34.2)
$ sw_vers -productVersion; sysctl -n machdep.cpu.brand_string
27.3
Apple M5 Max
```

## Summary

| # | Deliverable | Result |
|---|---|---|
| 1 | Use after free of generic borrowed values (`keyList`/`valueList`/`toBuf`) | **Fixed at the root** (`Core.Mono.shareBorrowedReads`): in generic code a borrowed heap `&K` read as a value is a second reference, the rule SPEC-v3 §2.13 already had for elements. Regression test on interp/C/wasm/JS plus ASan+UBSan with `clv_heap_used == 0`. The stdlib needed no change, only a comment |
| 2 | Recursive `partial fun` rejected | **Fixed** (`Recursion.check`): direct and mutual recursion among `partial fun`s accepted. Total funs, laws, contracts and `@noabort(strict)` still reject it |
| 3 | Erasure of secrets + DIT | **Default on.** Every entry of a secret computation zeroes the stack its call used (`memset_s` + barrier). Survives `-O1..-Os`; stack scan finds 0 of 64 key words (control: 64 of 64). `--dit` sets/restores PSTATE.DIT on the M5 Max |
| 4 | `clever secrets --verify-bin` | **New**, also `clever trust --verify-bin`. PASS on x25519, chacha20poly1305, aes and an ed25519 secret-scalar export at -O1/-O2/-O3/-Os. ed25519.clvr and safegcd.clvr have no secret code in their C (said explicitly). FAIL on a `udiv` and on stripped barriers, as it must |
| 5 | `--sandbox` from capabilities | **New** for `clever c --exe`, `clever build`, `sandbox = true`. macOS Seatbelt and Linux Landlock+seccomp, both **run** here (Linux 7.2 in a container). EPERM/EACCES matrix below; fail-closed |
| B | `check_tbl16.py` without `SKIP_TBL16` | **Fixed** (wasm --direct keeps `i8x16.swizzle`); `tests/sec/run.sh` passes in full |

Required suites, after the last commit:

```
$ lake build clever
Build completed successfully (462 jobs).
$ tests/run.sh            (fast tier, the default)
154/154 programs passed on all targets (interp-w32) in 95.8s
947/947 programs passed on all targets (interp, c, wasm, js) in 257.9s
41/41 sections passed (24 skipped, tier fast, 4 jobs) in 258.0s
tests/run.sh --tier fast: PASS in 258s wall (--jobs 10)
tests/run.sh  2803.89s user 236.66s system 1166% cpu 4:20.68 total
exit=0
$ tests/buildsys/run.sh
ok   conflict: a public-API clash names both hashes and the [override] that resolves it
ok   split units: 12 builds (--dev, --release, --asan) agree with the single unit, ASan+UBSan clean
ok   cache: cached = --no-cache C, one edit -> 1 unit (6/7 cached, Flow 97/100), no-op 37 ms
ok   invalidation: signature, effect, generic, line shift: cached = --no-cache C; repeated --no-cache builds identical
ok   freestanding: one object, 0 undefined symbols
buildsys: all passed
$ tests/sec/run.sh        (in full: tbl16 included, no SKIP_TBL16)
tests/sec: all checks passed
$ tests/sandbox/run.sh    (SANDBOX_LINUX=1: also tests/sandbox/linux.sh)
tests/sandbox: all checks passed
$ tests/trust/check.sh
golden trust reports: 61 compared
environment rows: size, compiler and clang identities checked
legalization lemmas: 13 names resolved
budget: enforced on c and wasm
$ tests/effects/check.sh
effects: 18 checks agree
```

Commits (`git log --oneline main..HEAD`):

```
b12d937d fix(wasm-direct): one or two lane moves keep simd128 (tests/wasm_direct gen)
eb5a0566 fix(secrets): stack scrub without alloca; asm expectations read secret bodies
e8fa4894 fix(wasm-direct): keep tbl16 as i8x16.swizzle; check_tbl16 passes without SKIP_TBL16
b425c4ea feat(sandbox): --sandbox, the kernel enforces the capabilities main can exercise
0976b4e9 feat(secrets): clever secrets --verify-bin, the AArch64 code of secret functions
e90d3743 feat(secrets): erase the stack of secret computations by default; --dit (SPEC-v1 §9.7)
dfcbacae test(trust): hash invariance reads fmt.clv.txt, the tracked file
eb7aff34 fix(recursion): a recursive group of partial funs needs no measure (SPEC-v3 §4.2)
5cd52b82 fix(ownership): generic code shares borrowed heap values (keyList/valueList/toBuf use after free)

```

---

## 1. Use after free in safe code: generic borrowed values

**Root cause.** For a concrete heap type, Elab rejects moving out of a borrowed variable
(``cannot move `x` out of a borrowed parameter``). In a generic body the type of `k: &K` is the
type parameter `K`, and `heapTyE (tvar K)` is false, so the move passed. Mono then substituted
`K := Bytes`, and Lower read `.var t n .ref` as a plain handle copy: no `clv$buf$share`, no reset.
`forEach { k, v -> b.push(k) }` stored the map's own handle in the list, and dropping the list
freed the map's keys. The same applied to `val y = k`, `return k`, `Some(k)`, `Box(k)`,
`b[i] = k`, `m.set(k, k)`, `&mut K` reads, closure parameters and records with heap fields.

**Rule (SPEC-v3 §2.13, amended).** Generic code already reads *elements* by sharing. Now a
**borrowed** variable read as a value at a heap type, in an instance of a generic function or a
copy of a generic template, is `x.share()` (handles and heap enums `clv$buf$share`d, heap records
rebuilt from shares of their heap fields). The positions are exactly those `Moves` treats as moves
of an owned variable. Receivers, `when` subjects, indexed arrays and expression statements are
read in place and stay as they are. Monomorphic code is untouched, since Elab already rejects
these moves there. `lib/std/hashmap.clvr` needed no code change; only a comment was added.

Before (main) and after:

```
$ clever-main@01b3f6b4 run tests/cases/heap_generic_borrow_share.clvr keyValueLists 5
tests/cases/heap_generic_borrow_share.clvr: Interp: in `clv$buf$drop`: invalid memory load of 8 bytes at address 4611686039902224384 (stack top 2656)
$ clever-main@01b3f6b4 run tests/cases/heap_generic_borrow_share.clvr setToBuf 5
tests/cases/heap_generic_borrow_share.clvr: Interp: in `clv$buf$drop`: invalid memory load of 8 bytes at address 4611686035607257088 (stack top 2592)
$ clever-main@01b3f6b4 run tests/cases/heap_generic_borrow_share.clvr nested 5
tests/cases/heap_generic_borrow_share.clvr: Interp: in `sumAll`: invalid memory load of 8 bytes at address 4611686048492158984 (stack top 2712)
$ clever-main@01b3f6b4 run tests/cases/heap_generic_borrow_share.clvr closures 5
tests/cases/heap_generic_borrow_share.clvr: Interp: in `clv$buf$drop`: invalid memory load of 8 bytes at address 4611686018427387904 (stack top 2680)

$ clever run tests/cases/heap_generic_borrow_share.clvr keyValueLists 5   (interp / --target c / wasm / js)
5077748 5077748 5077748 5077748 
$ clever run tests/cases/heap_generic_borrow_share.clvr setToBuf 5   (interp / --target c / wasm / js)
49840 49840 49840 49840 
$ clever run tests/cases/heap_generic_borrow_share.clvr nested 5   (interp / --target c / wasm / js)
46072 46072 46072 46072 
$ clever run tests/cases/heap_generic_borrow_share.clvr closures 5   (interp / --target c / wasm / js)
53150 53150 53150 53150 
$ clever run tests/cases/heap_generic_borrow_share.clvr audit 3   (interp / --target c / wasm / js)
179 179 179 179 

$ tests/heap/borrow_share/run.sh
ok   keyValueLists(5) = 5077748, 3 calls, clv_heap_used == 0 after each
ok   keyValueLists(0) = 3051765, 3 calls, clv_heap_used == 0 after each
ok   setToBuf(5) = 49840, 3 calls, clv_heap_used == 0 after each
ok   nested(5) = 46072, 3 calls, clv_heap_used == 0 after each
ok   closures(5) = 53150, 3 calls, clv_heap_used == 0 after each
ok   audit(3) = 179, 3 calls, clv_heap_used == 0 after each
ok   keyValueLists(5) = 5077748, 3 calls, clv_heap_used == 0 after each
ok   keyValueLists(0) = 3051765, 3 calls, clv_heap_used == 0 after each
ok   setToBuf(5) = 49840, 3 calls, clv_heap_used == 0 after each
ok   nested(5) = 46072, 3 calls, clv_heap_used == 0 after each
ok   closures(5) = 53150, 3 calls, clv_heap_used == 0 after each
ok   audit(3) = 179, 3 calls, clv_heap_used == 0 after each
heap borrow-share: generic borrowed reads are second references (C -O2, ASan+UBSan, clv_heap_used == 0)
```

ASan on main's C for the same test (driver `tests/heap/borrow_share/driver.c`, `-fsanitize=address,undefined`):

```
==58882==ERROR: AddressSanitizer: heap-use-after-free on address 0x607000000420 at pc 0x000104fb19b8 bp 0x00016ae99470 sp 0x00016ae99468
    #0 0x000104fb19b4 in clv_ld64 bs_old.c:129
    #1 0x000104fb19b4 in clv_f81_clv_hrel_0 bs_old.c:31854
    #2 0x000104f673b0 in clv_f82_clv_hdrop_0 bs_old.c:31885
    #3 0x000104f673b0 in keyValueLists bs_old.c:3780
    #0 0x000105931368 in free+0x7c (libclang_rt.asan_osx_dynamic.dylib:arm64e+0x41368)
    #1 0x000104f6f750 in clv_hfree bs_old.c:663
    #2 0x000104fb17b8 in clv_f81_clv_hrel_0 bs_old.c:31860
```

Coverage of `tests/cases/heap_generic_borrow_share.clvr`: `keyList`/`valueList` dropped repeatedly
while the map is mutated; `HashSet<Bytes>.toBuf()`; `HashMap<Bytes, Buf<Bytes>>`;
`HashMap<String, WithBytes(U64, Bytes, String)>`; generic templates whose lambda gets `&K` and pushes
it into a captured `&mut Buf<K>`; and generic `val`/result/`Option`/record/enum/`Ok`/`b[i] = x`/
`HashMap.set`/`if` arms/`&mut` reads (`audit`). Caveat: macOS ASan has no leak detector, so leaks are
checked by `clv_heap_used == 0` and by the interpreter's own leak and double-free check.

## 2. Recursive `partial fun`

```
$ cat out/hard/partial.clvr
partial fun f(x: U64): U64 = if (x == 0u64) { 0u64 } else { f(x - 1u64) }
export partial fun g(x: U64): U64 = f(x)
$ clever-main@01b3f6b4 check out/hard/partial.clvr
out/hard/partial.clvr:1:61: `f` calls itself; a recursive function needs a structural argument or `decreases (..)`, or must be a `partial fun` (SPEC-v3 §3.7)
$ clever check out/hard/partial.clvr
ok: 2 functions, 0 laws

$ python3 tools/difftest.py --tier full --no-cache partial_recursion err_partial_rec
------------------------------------------------------------------------------------------------------------------------------------------
tests/cases/err_partial_rec_law.clvr    ok 1/1        -             -             -             -             -             -           
tests/cases/err_partial_rec_logic.clvr  ok 1/1        -             -             -             -             -             -           
tests/cases/err_partial_rec_mixed.clvr  ok 1/1        -             -             -             -             -             -           
tests/cases/err_partial_rec_total.clvr  ok 1/1        -             -             -             -             -             -           
tests/cases/partial_recursion.clvr      ok 1/1        ok 6/6        ok 6/6        ok 12/12      ok 6/6        ok 6/6        ok 6/6      
------------------------------------------------------------------------------------------------------------------------------------------
5/5 programs passed on all targets (interp, interp-spec, c, wasm, js, lean) in 0.8s
$ clever check tests/cases/err_partial_rec_law.clvr
tests/cases/err_partial_rec_law.clvr:4:23: law downZero is logic and cannot call partial fun down
$ clever check tests/cases/err_partial_rec_logic.clvr
tests/cases/err_partial_rec_logic.clvr:4:29: fun f is logic and cannot call partial fun down
$ clever check tests/cases/err_partial_rec_mixed.clvr
tests/cases/err_partial_rec_mixed.clvr:4:56: fun pong is logic and cannot call partial fun ping
$ clever check tests/cases/err_partial_rec_total.clvr
tests/cases/err_partial_rec_total.clvr:2:56: `down` calls itself; a recursive function needs a structural argument or `decreases (..)`, or must be a `partial fun` (SPEC-v3 §3.7)
$ clever c tests/effects/noabort_partial_recursion.clvr --require-noabort -o /dev/null
tests/effects/noabort_partial_recursion.clvr: --require-noabort: an `@noabort` obligation failed:
noabort     down: FAILED (strict: allocates: no, check points: 1, host calls: 0; recursive: down)
exit=1
```

`Recursion.check` exempts an SCC whose members are **all** `partial fun` (inline, `@hw` and
`par(gpu)` restrictions are kept, and a given `decreases` is still checked). A mixed SCC reports the
§4.2 error at the edge from logic into program, so a total fun cannot become recursive-partial by
sharing a cycle. Such recursion stays a stack check point, so `@noabort(strict)` fails on it, as
shown above. `partial_recursion` (direct, Collatz, mutual, generic, heap argument) passes on interp,
interp-spec, C, wasm, JS and the Lean model.

## 3. Erasure of secrets and DIT

**Design.** Lower records the functions that handle secret data (`Module.secretFns`: a secret
parameter, result or binding, inferred labels included, or a record with a `Secret` field). Every
**entry** of a secret computation (exported, or called from public code) is printed as `clv_s_NAME`
(noinline, hidden linkage) behind a wrapper `NAME` that calls it and then `clv_stack_scrub(N)`.
The scrub is 4 KiB frames, each calling the next (not a tail call), together covering `N` bytes
below the caller's stack pointer, where every frame, buffer and spilled register of the call was.
Each frame is zeroed with `clv_zeroize` = `memset_s` (Apple) / `explicit_bzero` (glibc ≥ 2.25, BSD,
musl) / `__builtin_memset` (freestanding, wasm32), followed by
`__asm__ volatile("" : : "r"(p) : "memory")`. `N` is the frame estimate of the deepest path,
clamped to [4 KiB, 64 KiB], and on wasm32 also to the room left on its 64 KiB stack. A program
without secrets prints byte-identical C.

*Why not per-local erasure at each return:* I tried that first. It cost **26%** on x25519, because
the barrier pins its 99 field-element buffers to memory and blocks SROA. The boundary scrub covers
more (spills, callee frames) at about 4.4%:

```
$ x25519 cost (M5 Max, 2000 calls best of 7, interleaved)
x x25519: 13.84 us/op (k0=ae)
xn x25519: 13.25 us/op (k0=ae)
x x25519: 13.86 us/op (k0=ae)
xn x25519: 13.25 us/op (k0=ae)
x x25519: 13.92 us/op (k0=ae)
xn x25519: 13.36 us/op (k0=ae)
```

**Label-erasure property.** `tests/sec/run.sh` test 1 compares the labelled copy with
`--no-zeroize-secrets` (the labels alone still change nothing). It also checks that the default
build is byte-identical for code without secrets, and that the secret copy gets the wrappers:

```
== labels do not change the generated code
ok   clever c: byte-identical (22268 bytes)
ok   clever wasm-c: byte-identical (23059 bytes)
ok   clever c: the AES kernels on secrets are byte-identical
ok   clever wasm-c: the AES kernels on secrets are byte-identical
...
== secret erasure (default; --no-zeroize-secrets turns it off)
ok   clever c: same C without secrets; 6 secret entries erase their stack by default
ok   clever wasm-c: same C without secrets; 6 secret entries erase their stack by default
ok   -O1: --no-zeroize-secrets build: 64 words of the expanded key left in the 65536 bytes; default build: 0 words of the expanded key left in the 65536 bytes
ok   -O2: --no-zeroize-secrets build: 64 words of the expanded key left in the 65536 bytes; default build: 0 words of the expanded key left in the 65536 bytes
ok   -O3: --no-zeroize-secrets build: 64 words of the expanded key left in the 65536 bytes; default build: 0 words of the expanded key left in the 65536 bytes
ok   -Os: --no-zeroize-secrets build: 64 words of the expanded key left in the 65536 bytes; default build: 0 words of the expanded key left in the 65536 bytes
ok   lib/crypto/ed25519.clvr: no exported function handles secret data, no erasure emitted
ok   tests/sec/zeroize.clvr -O3: 1 call(s) of clv_stack_scrub survive; it calls memset_s/explicit_bzero
ok   lib/crypto/x25519.clvr -O3: 6 call(s) of clv_stack_scrub survive; it calls memset_s/explicit_bzero
ok   tests/sec/ed25519_secret.clvr -O3: 2 call(s) of clv_stack_scrub survive; it calls memset_s/explicit_bzero
== --dit
ok   FEAT_DIT present; DIT before 0, inside 1, after 0
ok   a caller running with DIT keeps it: 1
ok   seal with --dit: digest 5825b08c..., DIT after the call 0
ok   x25519 --dit: RFC 7748 x25519_iter(1000) = 684cf59b...; msr dit, #1 in the object
ok   ed25519 edMulSecret --dit: [k]B matches the reference (x = b3df30aa...)
== clever secrets --verify-bin (the AArch64 code of every secret function, -O1 -O2 -O3 -Os)
ok   lib/crypto/x25519.clvr: PASS (17 function x level rows)
ok   lib/crypto/ed25519.clvr: PASS (0 function x level rows)
ok   lib/crypto/chacha20poly1305.clvr: PASS (13 function x level rows)
ok   lib/crypto/aes.clvr: PASS (20 function x level rows)
ok   lib/crypto/safegcd.clvr: PASS (0 function x level rows)
ok   tests/sec/ed25519_secret.clvr: PASS (13 function x level rows)
ok   tests/sec/zeroize.clvr: PASS (4 function x level rows)
ok   tests/cases/sec_basic.clvr: PASS (80 function x level rows)
ok   tests/cases/sec_agg.clvr: PASS (56 function x level rows)
ok   tests/cases/sec_hw.clvr: PASS (40 function x level rows)
ok   --json --dit: 3 entries set DIT and call the scrub
ok   tests/sec/verify_bin_div.clvr: FAIL as it must (udiv	x8, x8, x1)
ok   sec_agg.clvr with the barriers stripped: FAIL as it must (2 functions lost their barriers)
```

The stack-scan driver (`tests/sec/zeroize_driver.c`) reads the stack below the caller after
`seal` (`tests/sec/zeroize.clvr`, a 64-word `Array<Secret<U64>, 64>` holding an expanded key).
The control build leaves all 64 words; the default build leaves none, at every level.

**`-O3` arm64 disassembly: the erasure and `msr dit, #1` survive** (`clever c lib/crypto/x25519.clvr --dit`, `clang -O3 -c`, `objdump -dr`):

```
0000000000003c60 <_x25519>:
    3c60:      	stp	x22, x21, [sp, #-0x30]!
    3c64:      	stp	x20, x19, [sp, #0x10]
    3c68:      	stp	x29, x30, [sp, #0x20]
    3c6c:      	add	x29, sp, #0x20
    3c70:      	adrp	x8, 0x3000 <ltmp0+0x3000>
		0000000000003c70:  ARM64_RELOC_PAGE21	_clv_dit_ok
    3c74:      	ldr	w8, [x8]
		0000000000003c74:  ARM64_RELOC_PAGEOFF12	_clv_dit_ok
    3c78:      	tbnz	w8, #0x1f, 0x3cac <_x25519+0x4c>
    3c7c:      	cbz	w8, 0x3cd0 <_x25519+0x70>
    3c80:      	mrs	x19, DIT
    3c84:      	msr	DIT, #0x1
    3c88:      	bl	0x3c88 <_x25519+0x28>
		0000000000003c88:  ARM64_RELOC_BRANCH26	_clv_s_x25519
    3c8c:      	mov	w0, #0x10000            ; =65536
    3c90:      	bl	0x3c90 <_x25519+0x30>
		0000000000003c90:  ARM64_RELOC_BRANCH26	_clv_stack_scrub
    3c94:      	tbnz	w19, #0x18, 0x3c9c <_x25519+0x3c>
    3c98:      	msr	DIT, #0x0
    3c9c:      	ldp	x29, x30, [sp, #0x20]
    3ca0:      	ldp	x20, x19, [sp, #0x10]
    3ca4:      	ldp	x22, x21, [sp], #0x30
    3ca8:      	ret
    3cac:      	mov	x20, x2
    3cb0:      	mov	x21, x1
    3cb4:      	mov	x19, x0
    3cb8:      	bl	0x3cb8 <_x25519+0x58>
		0000000000003cb8:  ARM64_RELOC_BRANCH26	_clv_dit_probe
    3cbc:      	mov	x1, x21
    3cc0:      	mov	x2, x20
    3cc4:      	mov	x8, x0
    3cc8:      	mov	x0, x19
    3ccc:      	cbnz	w8, 0x3c80 <_x25519+0x20>
    3cd0:      	bl	0x3cd0 <_x25519+0x70>
		0000000000003cd0:  ARM64_RELOC_BRANCH26	_clv_s_x25519
    3cd4:      	mov	w0, #0x10000            ; =65536
    3cd8:      	ldp	x29, x30, [sp, #0x20]
    3cdc:      	ldp	x20, x19, [sp, #0x10]
    3ce0:      	ldp	x22, x21, [sp], #0x30
    3ce4:      	b	0x3ce4 <_x25519+0x84>
		0000000000003ce4:  ARM64_RELOC_BRANCH26	_clv_stack_scrub
```
```
$ objdump -d (clv_stack_scrub)
0000000000003ce8 <_clv_stack_scrub>:
    3ce8:      	stp	x20, x19, [sp, #-0x20]!
    3cec:      	stp	x29, x30, [sp, #0x10]
    3cf0:      	add	x29, sp, #0x10
    3cf4:      	mov	w9, #0x1010             ; =4112
    3cf8:      	adrp	x16, 0x3000 <ltmp0+0x3000>
		0000000000003cf8:  ARM64_RELOC_GOT_LOAD_PAGE21	___chkstk_darwin
    3cfc:      	ldr	x16, [x16]
		0000000000003cfc:  ARM64_RELOC_GOT_LOAD_PAGEOFF12	___chkstk_darwin
    3d00:      	blr	x16
    3d04:      	sub	sp, sp, #0x1, lsl #12   ; =0x1000
    3d08:      	sub	sp, sp, #0x10
    3d0c:      	adrp	x8, 0x3000 <ltmp0+0x3000>
		0000000000003d0c:  ARM64_RELOC_GOT_LOAD_PAGE21	___stack_chk_guard
    3d10:      	ldr	x8, [x8]
		0000000000003d10:  ARM64_RELOC_GOT_LOAD_PAGEOFF12	___stack_chk_guard
    3d14:      	ldr	x8, [x8]
    3d18:      	stur	x8, [x29, #-0x18]
    3d1c:      	subs	x0, x0, #0x1, lsl #12   ; =0x1000
    3d20:      	b.ls	0x3d28 <_clv_stack_scrub+0x40>
    3d24:      	bl	0x3ce8 <_clv_stack_scrub>
    3d28:      	add	x19, sp, #0x8
    3d2c:      	add	x0, sp, #0x8
    3d30:      	mov	w1, #0x1000             ; =4096
    3d34:      	mov	w2, #0x0                ; =0
    3d38:      	mov	w3, #0x1000             ; =4096
    3d3c:      	bl	0x3d3c <_clv_stack_scrub+0x54>
		0000000000003d3c:  ARM64_RELOC_BRANCH26	_memset_s
    3d40:      	ldur	x8, [x29, #-0x18]
    3d44:      	adrp	x9, 0x3000 <ltmp0+0x3000>
		0000000000003d44:  ARM64_RELOC_GOT_LOAD_PAGE21	___stack_chk_guard
    3d48:      	ldr	x9, [x9]
		0000000000003d48:  ARM64_RELOC_GOT_LOAD_PAGEOFF12	___stack_chk_guard
    3d4c:      	ldr	x9, [x9]
    3d50:      	cmp	x9, x8
    3d54:      	b.ne	0x3d6c <_clv_stack_scrub+0x84>
    3d58:      	add	sp, sp, #0x1, lsl #12   ; =0x1000
    3d5c:      	add	sp, sp, #0x10
    3d60:      	ldp	x29, x30, [sp, #0x10]
    3d64:      	ldp	x20, x19, [sp], #0x20
```

ed25519's secret scalar multiplication. `lib/crypto/ed25519.clvr` exports only verification, so its
secret code never reaches C; it is audited through `tests/sec/ed25519_secret.clvr`, and `[k]B`
matches an independent Python reference:

```
$ clever c tests/sec/ed25519_secret.clvr; clang -O3 -S (edScalarMulBase wrapper)
_edScalarMulBase:                       ; @edScalarMulBase
	.cfi_startproc
	stp	x29, x30, [sp, #-16]!           ; 16-byte Folded Spill
	mov	x29, sp
	.cfi_def_cfa w29, 16
	.cfi_offset w30, -8
	.cfi_offset w29, -16
	bl	_clv_s_edScalarMulBase
	mov	w0, #65536                      ; =0x10000
	ldp	x29, x30, [sp], #16             ; 16-byte Folded Reload
	b	_clv_stack_scrub
```

**DIT on this M5 Max** (`tests/sec/dit_driver.c` reads PSTATE.DIT with `mrs`); x25519 built with
`--dit` gives RFC 7748's 1000-iteration value:

```
== --dit
ok   FEAT_DIT present; DIT before 0, inside 1, after 0
ok   a caller running with DIT keeps it: 1
ok   seal with --dit: digest 5825b08c..., DIT after the call 0
ok   x25519 --dit: RFC 7748 x25519_iter(1000) = 684cf59b...; msr dit, #1 in the object
ok   ed25519 edMulSecret --dit: [k]B matches the reference (x = b3df30aa...)
```

## 4. `clever secrets --verify-bin`

`Clever/Sec/VerifyBin.lean`. For each level, the functions that handle secret data and are still
present in `$CC -S` output are checked. Any `udiv`/`sdiv` is a FAIL. Conditional branches are
classified as loop back edges, the stack protector's canary check (`ssp`), or other forward
branches; a forward branch is a FAIL where every input is secret (no slice or heap parameter) and
listed otherwise. Fewer barriers in the code than the checker inserted is a FAIL. The erasure must
be called (wrapper → `clv_stack_scrub` → `memset_s`), and with `--dit` there must be an
`msr dit, #1`. Text and `--json` output; exit 1 on FAIL. It also works on a package directory and
as `clever trust --verify-bin`. Production crypto at -O1/-O2/-O3/-Os:

```
$ clever secrets lib/crypto/x25519.clvr --verify-bin --opt O1,O2,O3,Os
verify-bin lib/crypto/x25519.clvr: 25 functions handle secret data; 9 in the C, 16 inlined into their callers or unreachable from the exports
  function                opt  insts  branches(back/fwd/ssp)  div  barriers(code/checker)  csel  erasure  verdict
  Inv.updateDeSecret      -O1  185    0 (0/0/0)               0    0/0                     0     -        PASS
  x25519                  -O1  3794   13 (12/0/1)             0    77/0                    120   scrub    PASS
  x25519_base             -O1  36     1 (0/0/1)               0    0/0                     0     scrub    PASS
  x25519_iter             -O1  49     3 (1/1/1)               0    0/0                     0     scrub    PASS
  Inv.updateDeSecret      -O2  185    0 (0/0/0)               0    0/0                     0     -        PASS
  x25519                  -O2  3864   13 (12/0/1)             0    77/0                    120   scrub    PASS
  x25519_base             -O2  35     1 (0/0/1)               0    0/0                     0     scrub    PASS
  x25519_iter             -O2  46     3 (1/1/1)               0    0/0                     0     scrub    PASS
  Inv.updateDeSecret      -O3  185    0 (0/0/0)               0    0/0                     0     -        PASS
  x25519                  -O3  3864   13 (12/0/1)             0    77/0                    120   scrub    PASS
  x25519_base             -O3  35     1 (0/0/1)               0    0/0                     0     scrub    PASS
  x25519_iter             -O3  46     3 (1/1/1)               0    0/0                     0     scrub    PASS
  Inv.updateDeSecret      -Os  183    0 (0/0/0)               0    0/0                     0     -        PASS
  x25519                  -Os  3402   3 (2/0/1)               0    77/0                    120   scrub    PASS
  x25519_base             -Os  35     1 (0/0/1)               0    0/0                     0     scrub    PASS
  x25519_iter             -Os  46     3 (1/1/1)               0    0/0                     0     scrub    PASS
  crypto::gcdStepsSecret  -Os  36     1 (1/0/0)               0    0/0                     0     -        PASS
verdict: PASS — AArch64 code from clang at O1, O2, O3, Os; back = loop back edges (the checker's public loop bounds), fwd = other forward branches (a FAIL where every parameter is secret, listed otherwise), ssp = the stack protector's canary check
exit=0

$ clever secrets lib/crypto/ed25519.clvr --verify-bin --opt O1,O2,O3,Os
verify-bin lib/crypto/ed25519.clvr: 21 functions handle secret data; 0 in the C, 21 inlined into their callers or unreachable from the exports
  nothing to check: no function that handles secret data is in this build's code (inlined everywhere, or unreachable from the exports)
verdict: PASS — AArch64 code from clang at O1, O2, O3, Os; back = loop back edges (the checker's public loop bounds), fwd = other forward branches (a FAIL where every parameter is secret, listed otherwise), ssp = the stack protector's canary check
exit=0

$ clever secrets lib/crypto/chacha20poly1305.clvr --verify-bin --opt O1,O2,O3,Os
verify-bin lib/crypto/chacha20poly1305.clvr: 19 functions handle secret data; 4 in the C, 15 inlined into their callers or unreachable from the exports
  function               opt  insts  branches(back/fwd/ssp)  div  barriers(code/checker)  csel  erasure  verdict
  polyPadded             -O1  114    4 (1/2/1)               0    4/0                     5     -        PASS
  chacha20poly1305_seal  -O1  2618   31 (14/16/1)            0    28/0                    35    scrub    PASS
  chacha20poly1305_open  -O1  1049   16 (6/9/1)              0    4/0                     5     scrub    PASS
  polyPadded             -O2  114    4 (1/2/1)               0    4/0                     5     -        PASS
  chacha20poly1305_seal  -O2  2862   63 (16/46/1)            0    28/0                    35    scrub    PASS
  chacha20poly1305_open  -O2  1152   34 (7/26/1)             0    4/0                     6     scrub    PASS
  polyPadded             -O3  115    4 (1/2/1)               0    4/0                     5     -        PASS
  chacha20poly1305_seal  -O3  2870   63 (16/46/1)            0    28/0                    35    scrub    PASS
  chacha20poly1305_open  -O3  1152   34 (7/26/1)             0    4/0                     6     scrub    PASS
  xorPart                -Os  45     10 (2/8/0)              0    0/0                     0     -        PASS
  polyPadded             -Os  114    4 (1/2/1)               0    4/0                     5     -        PASS
  chacha20poly1305_seal  -Os  2637   17 (10/6/1)             0    28/0                    33    scrub    PASS
  chacha20poly1305_open  -Os  1048   10 (4/5/1)              0    4/0                     5     scrub    PASS
verdict: PASS — AArch64 code from clang at O1, O2, O3, Os; back = loop back edges (the checker's public loop bounds), fwd = other forward branches (a FAIL where every parameter is secret, listed otherwise), ssp = the stack protector's canary check
exit=0

$ clever secrets lib/crypto/aes.clvr --verify-bin --opt O1,O2,O3,Os
verify-bin lib/crypto/aes.clvr: 10 functions handle secret data; 5 in the C, 5 inlined into their callers or unreachable from the exports
  function           opt  insts  branches(back/fwd/ssp)  div  barriers(code/checker)  csel  erasure  verdict
  aes128_expand      -O1  118    0 (0/0/0)               0    0/0                     0     scrub    PASS
  aes128_expand_dec  -O1  22     0 (0/0/0)               0    0/0                     0     scrub    PASS
  aes128_encrypt     -O1  29     0 (0/0/0)               0    0/0                     0     scrub    PASS
  aes128_decrypt     -O1  29     0 (0/0/0)               0    0/0                     0     scrub    PASS
  aes128_ctr32       -O1  596    6 (1/4/1)               0    0/0                     0     scrub    PASS
  aes128_expand      -O2  118    0 (0/0/0)               0    0/0                     0     scrub    PASS
  aes128_expand_dec  -O2  22     0 (0/0/0)               0    0/0                     0     scrub    PASS
  aes128_encrypt     -O2  29     0 (0/0/0)               0    0/0                     0     scrub    PASS
  aes128_decrypt     -O2  29     0 (0/0/0)               0    0/0                     0     scrub    PASS
  aes128_ctr32       -O2  595    6 (1/4/1)               0    0/0                     0     scrub    PASS
  aes128_expand      -O3  118    0 (0/0/0)               0    0/0                     0     scrub    PASS
  aes128_expand_dec  -O3  22     0 (0/0/0)               0    0/0                     0     scrub    PASS
  aes128_encrypt     -O3  29     0 (0/0/0)               0    0/0                     0     scrub    PASS
  aes128_decrypt     -O3  29     0 (0/0/0)               0    0/0                     0     scrub    PASS
  aes128_ctr32       -O3  595    6 (1/4/1)               0    0/0                     0     scrub    PASS
  aes128_expand      -Os  118    0 (0/0/0)               0    0/0                     0     scrub    PASS
  aes128_expand_dec  -Os  22     0 (0/0/0)               0    0/0                     0     scrub    PASS
  aes128_encrypt     -Os  29     0 (0/0/0)               0    0/0                     0     scrub    PASS
  aes128_decrypt     -Os  29     0 (0/0/0)               0    0/0                     0     scrub    PASS
  aes128_ctr32       -Os  595    6 (1/4/1)               0    0/0                     0     scrub    PASS
verdict: PASS — AArch64 code from clang at O1, O2, O3, Os; back = loop back edges (the checker's public loop bounds), fwd = other forward branches (a FAIL where every parameter is secret, listed otherwise), ssp = the stack protector's canary check
exit=0

$ clever secrets lib/crypto/safegcd.clvr --verify-bin --opt O1,O2,O3,Os
verify-bin lib/crypto/safegcd.clvr: 4 functions handle secret data; 0 in the C, 4 inlined into their callers or unreachable from the exports
  nothing to check: no function that handles secret data is in this build's code (inlined everywhere, or unreachable from the exports)
verdict: PASS — AArch64 code from clang at O1, O2, O3, Os; back = loop back edges (the checker's public loop bounds), fwd = other forward branches (a FAIL where every parameter is secret, listed otherwise), ssp = the stack protector's canary check
exit=0

$ clever secrets tests/sec/ed25519_secret.clvr --verify-bin --opt O1,O2,O3,Os
verify-bin tests/sec/ed25519_secret.clvr: 14 functions handle secret data; 6 in the C, 8 inlined into their callers or unreachable from the exports
  function                     opt  insts  branches(back/fwd/ssp)  div  barriers(code/checker)  csel  erasure  verdict
  edScalarMulBase              -O1  6043   2 (1/0/1)               0    64/0                    16    scrub    PASS
  crypto::feSqNSecret          -O1  183    1 (1/0/0)               0    0/0                     0     -        PASS
  crypto::edAddCompleteSecret  -O1  1482   0 (0/0/0)               0    0/0                     0     -        PASS
  edScalarMulBase              -O2  5609   2 (1/0/1)               0    64/0                    16    scrub    PASS
  crypto::feSqNSecret          -O2  183    1 (1/0/0)               0    0/0                     0     -        PASS
  crypto::edAddCompleteSecret  -O2  1482   0 (0/0/0)               0    0/0                     0     -        PASS
  edScalarMulBase              -O3  5609   2 (1/0/1)               0    64/0                    16    scrub    PASS
  crypto::feSqNSecret          -O3  183    1 (1/0/0)               0    0/0                     0     -        PASS
  crypto::edAddCompleteSecret  -O3  1482   0 (0/0/0)               0    0/0                     0     -        PASS
  edScalarMulBase              -Os  5590   2 (1/0/1)               0    64/0                    16    scrub    PASS
  crypto::feSqNSecret          -Os  183    1 (1/0/0)               0    0/0                     0     -        PASS
  crypto::feToBytesSecret      -Os  36     0 (0/0/0)               0    0/0                     0     -        PASS
  crypto::edAddCompleteSecret  -Os  1482   0 (0/0/0)               0    0/0                     0     -        PASS
verdict: PASS — AArch64 code from clang at O1, O2, O3, Os; back = loop back edges (the checker's public loop bounds), fwd = other forward branches (a FAIL where every parameter is secret, listed otherwise), ssp = the stack protector's canary check
exit=0
```

DIT, the negative case and the control (the tool must fail where it should), the updated trust
lines, and the new trust-report rows (the 50 crypto goldens change by exactly this one line each):

```
$ clever secrets lib/crypto/x25519.clvr --verify-bin --dit
verify-bin lib/crypto/x25519.clvr: 25 functions handle secret data; 9 in the C, 16 inlined into their callers or unreachable from the exports
  function            opt  insts  branches(back/fwd/ssp)  div  barriers(code/checker)  csel  erasure  verdict
  Inv.updateDeSecret  -O3  185    0 (0/0/0)               0    0/0                     0     -        PASS
  x25519              -O3  3864   13 (12/0/1)             0    77/0                    120   scrub+dit  PASS
  x25519_base         -O3  53     5 (1/3/1)               0    3/0                     0     scrub+dit  PASS
  x25519_iter         -O3  67     7 (3/3/1)               0    3/0                     0     scrub+dit  PASS
verdict: PASS — AArch64 code from clang at O3; back = loop back edges (the checker's public loop bounds), fwd = other forward branches (a FAIL where every parameter is secret, listed otherwise), ssp = the stack protector's canary check
exit=0

$ clever secrets tests/sec/verify_bin_div.clvr --verify-bin
verify-bin tests/sec/verify_bin_div.clvr: 1 functions handle secret data; 1 in the C, 0 inlined into their callers or unreachable from the exports
  function  opt  insts  branches(back/fwd/ssp)  div  barriers(code/checker)  csel  erasure  verdict
  scaled    -O3  7      1 (0/1/0)               1    0/0                     0     scrub    FAIL
      FAIL: 1 division instruction(s): udiv	x8, x8, x1
verdict: FAIL (1) — AArch64 code from clang at O3; back = loop back edges (the checker's public loop bounds), fwd = other forward branches (a FAIL where every parameter is secret, listed otherwise), ssp = the stack protector's canary check
exit=1

$ clever secrets tests/cases/sec_agg.clvr --verify-bin --control strip-barriers
verify-bin tests/cases/sec_agg.clvr: 14 functions handle secret data; 14 in the C, 0 inlined into their callers or unreachable from the exports
  function     opt  insts  branches(back/fwd/ssp)  div  barriers(code/checker)  csel  erasure  verdict
  pick         -O3  3      0 (0/0/0)               0    0/1                     1     scrub    FAIL
      FAIL: the checker inserted 1 barrier(s); the code has none
  cswapN       -O3  34     7 (2/5/0)               0    0/1                     0     scrub    FAIL
      FAIL: the checker inserted 1 barrier(s); the code has none
verdict: FAIL (2) — AArch64 code from clang at O3; back = loop back edges (the checker's public loop bounds), fwd = other forward branches (a FAIL where every parameter is secret, listed otherwise), ssp = the stack protector's canary check


$ clever secrets lib/crypto/x25519.clvr
checked     no branch, address or trap depends on a secret in the reference semantics (the checker is tested, not proven)
tested      on the test programs: the arm64 and wasm code has no secret-dependent branch (tests/sec/run.sh)
checkable   this program's AArch64 code: `clever secrets F --verify-bin` (no division, no forward branch where every input is secret, barriers and erasure present; a check of one build, not a proof about clang)
assumed     clang keeps the property (the ctBool barrier makes the mask opaque; it is not a proof about clang)
erased      by default the stack an entry of a secret computation used is zeroed when it returns (memset_s/explicit_bzero behind a barrier, up to 64 KiB; tested by a stack scan in tests/sec/run.sh); --no-zeroize-secrets turns it off (SPEC-v1 §9.7)
assumed     the CPU's multiply, shift and vector instructions take data-independent time; with --dit the entries set the ARMv8.4 DIT bit where the CPU has FEAT_DIT, and then Arm's list of DIT instructions is what is relied on
not claimed speculation; cache state left by earlier code; secrets left in registers, in caller-owned memory, in frames deeper than the erased region, or by a trap that aborts

$ clever trust lib/crypto/x25519.clvr --no-env --dit | grep -E "secret erasure|DIT"
           secret erasure           3 entries of secret computations zero up to 64 KiB of the stack they used when they return (clv_stack_scrub: memset_s / explicit_bzero behind a barrier; not registers, caller memory or deeper frames); machine code: `clever secrets F --verify-bin`
           DIT                      3 entries set PSTATE.DIT where the CPU has FEAT_DIT; Arm's list of data-independent-time instructions is relied on
```

Control of the barrier itself (`check_ct.py`, its control marker fixed: it never matched the
generated text, so the control had never run): `control: without the barrier clang -O3 branches on the secret bit in cswapN: cbz w0, LBB27_10`.

## 5. `--sandbox`: capabilities enforced by the kernel

`main` in Clever always receives the whole `Io` (SPEC-v3 §4.5), so its *signature* grants
everything. The static fact used instead is the set of capability classes whose runtime symbols
are reachable from `main` in the build (`Backend/Sandbox.lean`, `capsOf`). That set is finer than
the signature and sound for the same reason the type system is: unreachable members cannot run.
There is no `Proc` capability in Clever, so fork and exec are always denied. `clever.toml`
`caps = [...]` was not added for bins; the existing `caps` key bounds dependencies, not bins.

```
$ clever c tests/sandbox/fsnet.clvr --exe --print-sandbox
capabilities this build can exercise (host calls reachable from main): Fs, Net, Out
macOS Seatbelt profile (ROOT = realpath($CLEVER_ROOT), default `.`):
(version 1)
(deny default)
(allow sysctl-read (sysctl-name "hw.optional.arm.FEAT_DIT"))
(allow file-read* file-write* (subpath "ROOT"))
(allow network*)
(allow system-socket)
(allow mach-lookup (global-name "com.apple.dnssd.service"))
(allow network-outbound (literal "/private/var/run/mDNSResponder"))
(allow file-read* (literal "/private/etc/hosts") (literal "/private/etc/services") (literal "/private/etc/resolv.conf") (literal "/private/var/run/resolv.conf"))
Linux: Landlock handles every file right of the running ABI, allows them (but EXECUTE) beneath $CLEVER_ROOT; resolver files readable; TCP not restricted; no_new_privs; seccomp: execve, execveat, fork, vfork, clone without CLONE_THREAD -> EPERM, clone3 -> ENOSYS
```

Adversarial matrix. `probe.c` runs via `atexit`, inside the sandbox, using only loopback
addresses; the control is the same binaries without `--sandbox`:

```
$ tests/sandbox/run.sh
== kernel enforcement (macOS 27.3 Seatbelt)
ok   pure (Out): fib(90) = 2880067194370816120 | open_outside=EPERM create_root=EPERM socket=ok bind=EPERM connect=EPERM fork=EPERM exec=EPERM
ok   fs (Fs, Out): read back: sandboxed hello | open_outside=EPERM create_root=ok socket=ok bind=EPERM connect=EPERM fork=EPERM exec=EPERM
ok   net (Net, Out): echoed: ping over loopback | open_outside=EPERM create_root=EPERM socket=ok bind=ok connect=ok(ECONNREFUSED) fork=EPERM exec=EPERM
ok   fsnet (Fs, Net, Out): stored 22 | open_outside=EPERM create_root=ok socket=ok bind=ok connect=ok(ECONNREFUSED) fork=EPERM exec=EPERM
ok   control: without --sandbox the probe succeeds in all four (open, create, bind, connect, fork, exec)
ok   fail-closed: exit 70 before main (clever: --sandbox: cannot resolve the Fs root: out/sandbox/no-such-dir; not running without the kernel sandbox)
ok   clever build: --sandbox and sandbox = true install the sandbox (sandbox_init linked), a plain [[bin]] does not
ok   clever trust --sandbox:  kernel sandbox Fs, Out: what main's reachable code can call; the executable installs it before main (macOS Se...
ok   linux pure: open_outside=EACCES create_root=EACCES socket=EPERM bind=no-socket connect=EPERM fork=EPERM exec=EPERM
ok   linux fs: open_outside=EACCES create_root=ok socket=EPERM bind=no-socket connect=EPERM fork=EPERM exec=EPERM
ok   linux net: open_outside=EACCES create_root=EACCES socket=ok bind=ok connect=ok(ECONNREFUSED) fork=EPERM exec=EPERM
ok   linux fsnet: open_outside=EACCES create_root=ok socket=ok bind=ok connect=ok(ECONNREFUSED) fork=EPERM exec=EPERM
ok   linux pure-open: open_outside=ok create_root=ok socket=ok bind=ok connect=ok(ECONNREFUSED) fork=ok
ok   linux fs-open: open_outside=ok create_root=ok socket=ok bind=ok connect=ok(ECONNREFUSED) fork=ok
ok   linux net-open: open_outside=ok create_root=ok socket=ok bind=ok connect=ok(ECONNREFUSED) fork=ok
ok   linux fsnet-open: open_outside=ok create_root=ok socket=ok bind=ok connect=ok(ECONNREFUSED) fork=ok
ok   linux fail-closed: exit 70 before main
kernel: Linux 7.2.12-orbstack-00394-gbecdd6130068
tests/sandbox/linux.sh: all checks passed
tests/sandbox: all checks passed
exit=0
```

## Bonus: `check_tbl16.py` and the wasm `--direct` suite

`keepVecFns` scalarized functions where lane moves outnumber half the vector operations, so a
one-lane `tbl16` lookup lost its `i8x16.swizzle`. `tbl16` now counts as the 16 operations it
replaces, and one or two lane moves (no chain) keep simd128. The latter also fixes
`tests/wasm_direct/gen.py --quick`, which failed on main too. wasm-direct differential: 947/947.

```
== tbl16 on every lowering: values, branches, data-dependent addresses
ok   code   arm64 TBL: 5 functions at -O1 -O2 -O3 -Os
ok   values arm64 TBL: 64 tables x 256 indices x 16 lanes, -O0 and -O1 -O2 -O3 -Os
ok   code   arm64 portable: 5 functions at -O1 -O2 -O3 -Os
ok   values arm64 portable: 64 tables x 256 indices x 16 lanes, -O0 and -O1 -O2 -O3 -Os
ok   code   x86-64 PSHUFB: 5 functions at -O1 -O2 -O3 -Os
ok   values x86-64 PSHUFB: 64 tables x 256 indices x 16 lanes, -O0 and -O1 -O2 -O3 -Os
ok   code   x86-64 no SSSE3: 5 functions at -O1 -O2 -O3 -Os
ok   values x86-64 no SSSE3: 64 tables x 256 indices x 16 lanes, -O0 and -O1 -O2 -O3 -Os
ok   code   x86-64 AVX2 portable: 5 functions at -O1 -O2 -O3 -Os
     values of x86-64 AVX2 portable not run on this machine
ok   code   wasm (LLVM, SIMD)
ok   code   wasm (LLVM) without SIMD -O1
ok   code   wasm (LLVM) without SIMD -O2
ok   code   wasm (LLVM) without SIMD -O3
ok   code   wasm (LLVM) without SIMD -Os
ok   code   wasm --direct (SIMD)
ok   code   wasm --direct without SIMD
ok   values wasm --direct
ok   values wasm --direct without SIMD
ok   code   JS
ok   control arm64 portable: lookup16 is found to read its table or branch (5 places)
ok   control x86-64 AVX2 portable: lookup16 is found to read its table or branch (5 places)
ok   control wasm --direct without SIMD (512 places)
ok   control JS (336 places)
tests/sec: all checks passed
```

## Caveats (what is not claimed)

- **Erasure** covers the stack that an entry's call used, up to `N` (≤ 64 KiB). It does not cover
  registers still holding secrets after the return, memory owned by the caller (arguments,
  results), deeper frames, a trap that aborts the process, the frame of a `@musttail` entry, copies
  the OS makes (swap, core dumps), or erasure at each inner scope's exit (the frame is erased once,
  when control leaves the secret computation). `Buf<Secret<T>>` does not exist (rejected by
  SPEC-v3 §2.13), so there are no heap secrets to erase. With `--trap=return`, an early return
  still passes through the wrapper.
- An exported secret function called from another secret function goes through its wrapper, so the
  scrub (and DIT) runs again: correct, a little redundant (visible in `x25519_base` with `--dit`).
- **DIT** relies on Arm's list of DIT instructions. Timing was not measured. FEAT_DIT is probed via
  sysctl/HWCAP and is a no-op without it.
- **verify-bin** reads clang's assembly of this build; it is not a proof about clang. It cannot tell
  which register a branch tests, so forward branches in functions with public inputs (slices, public
  counts) are listed, not judged. Back edges rely on the checker's public loop bounds. AArch64 only.
- **Sandbox (macOS):** Seatbelt does not mediate `socket(AF_INET)` itself; bind, connect and sendto
  on it fail with EPERM. `sandbox_init` is a deprecated (still working) API. Descriptors opened
  before `main` (stdio) stay usable. A custom `cap class` linked with `--caps=host` gets no kernel
  permission of its own. **Linux** was run in a container (OrbStack, kernel 7.2.12, gcc/musl,
  arm64), not on bare metal. Landlock path errors are EACCES; seccomp gives EPERM. Other platforms
  refuse to run (exit 70).
- During development one probe made a real TCP connect to 1.1.1.1:80 (handshake only, nothing
  sent). The committed probes use only loopback.
- Also fixed because they blocked the required suites: `tests/trust/hash/check.sh` referenced
  `fmt.clvr.txt` (the file is `fmt.clv.txt`), and `tests/wasm_direct/gen.py` failed on main (see
  bonus). `tests/run.sh --tier full` was not run; its `tests/sec` section was run directly, in full.
