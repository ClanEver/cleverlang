# tools/torture — 5-backend differential compiler fuzzer and shrinker

```
python3 tools/torture/gen.py SEED [--profile mix|heap|arith|ctl] [-o p.clvr --calls calls.txt]
python3 tools/torture/run.py --seeds 0:500 --jobs 6            # campaign
python3 tools/torture/run.py --file p.clvr --calls calls.txt   # one program, every target
python3 tools/torture/run.py --shrink out/torture/fail/SEED    # minimise a failure
```

`tools/fuzz/` (the v0 scalar fuzzer with an independent Python model, and the v2 shape
profiles) checks arithmetic and the optimizer's fact engine. This tool goes after what that
one does not generate: heap values and ownership, ADTs, `Option`/`Result` control flow, and
the interplay of all of them with branches, loops and early exits. It has no model of its
own: the reference is the interpreter (`--interp=check`, so the fast and the reference
interpreters are also compared with each other), and every program prints a checksum.

## The generator (`gen.py`)

Deterministic per seed (`random.Random(seed)`; `GEN_VERSION` names the generator a campaign
used). A program is a fixed prelude (records, enums with heap payloads, `Option`/`Result`
helpers with `?` chains, recursion with fuel, generics) plus 0–3 random scalar helpers and 1–3
`export fun eK(scalars...): U64` entry points, each called with 5 argument tuples drawn
from boundary values. Each entry mixes every value it computes into an FNV-1a checksum `h`.

| area | what is generated |
|---|---|
| scalars | every width `U8..U128`, `I8..I128`, `Bool`; wrapping and checked `+ - *`, `/ %`, shifts (masked and occasionally unmasked), `rotl`/`rotr`, `~`, unary `-`, `toT` / `truncT` / `checkedT`, `if` / `select` expressions, `mulWide`, `mulHi`, compound assignment |
| heap kinds | `Bytes`, `Buf<U64>`, `String`, `Buf<P>` (plain records), `Buf<Bytes>`, `Map<U64, U64>`, a record holding `Bytes` + `String`, an enum with heap payloads, `Bytes?`, `Msg?`, a recursive `List` |
| ownership | `val`/`var` bindings, moves into owning helpers (`eatB(x)`), move-then-reassign inside loops, reassignment (drops the old value), `.share()` + a write on either side (copy-on-write), `&` and `&mut` helper borrows, `.copy(tag = ..)` of a heap record |
| temporaries | heap temporaries in `&&` / `\|\|` right operands, `if` arms, `when` arms, `while` conditions, `?:` (with `return` / `break` on null), `?.`, `!!`, `?` propagation through `Option` and `Result`, method calls on `Map`/`Set` temporaries, generics instantiated at heap and map types |
| control flow | nested `if`/`else`, `for` with small bounds, `while` with explicit fuel measures, `break`, early `return` from nested blocks and from `when` arms, `when` with smart casts |
| other | arrays (`[e; n]`, literals, masked and possibly-out-of-range indices), tuples, records, `@inline(always)`, a `@noabort` function with guarded traps, `@limits(heap = ..)`, fork-join `par(..)` and `par for` over array / `Buf` chunks |

Ownership validity is tracked: a moved variable is dead for the rest of its scope, a move
inside a loop reassigns in the same statement, smart casts use `val` bindings. Generated
programs are checked to be accepted by `clever check` (a rejection is reported as `reject`:
either a generator bug or a front-end bug). Termination is by construction (bounded `for`,
fuel-measured `while`, fuel-bounded recursion). About 30% of calls trap on purpose; every
target must trap on exactly the same calls.

## The targets (`run.py`)

| target | what |
|---|---|
| `ref` | `clever run --calls --interp=check`: the reference interpreter (`Flow.Interp`) after the fast one's whole result was compared with it; the interpreter itself reports leaks and double frees |
| `iopt` | `clever run --target c`: the interpreter on the optimized Flow the C backend prints (trap reasons compared) |
| `iw32` | `clever run --target js`: the interpreter on the Flow legalized for w32 (trap reasons compared) |
| `csan` | `clever c --tv=strict` + clang `-O0 -g -fsanitize=address,undefined -fno-sanitize-recover=all`; after every returning call `clv_heap_used == 0` |
| `copt` | the same C at clang `-O3 -Wall -Werror` (difftest's rule for optimized C), also leak-checked |
| `cnoopt` | `clever c --no-opt` + clang `-O1`, leak-checked |
| `wasm` | `clever wasm --direct` + `wasm-validate` (Wasm 2.0) + Node (`tools/wasm_run.mjs`) |
| `js` | `clever js` (w32) + Node; trap reasons compared |
| `noabort` | `clever c --require-noabort` on programs with a `@noabort` function (build must succeed) |

The C harness is appended to the emitted C (one translation unit, so it reads the runtime's
`clv_heap_used`); each call runs in a forked child, and only the `__builtin_trap` signal
counts as a trap. A campaign runs on a snapshot copy of the compiler (`out/torture/bin/`),
so rebuilding during a campaign is safe.

Failure kinds: `ice` (internal error / crash of `clever`), `reject` (`clever check` refused a
generated program), `tv-reject` (`--tv=strict`), `diverge` (value or trap differs from `ref`),
`interp-error`, `sanitizer`, `leak`, `cc` (the emitted C does not compile cleanly),
`wasm-validate`, `build`, `node`, `noabort-reject`. Failing seeds are saved to
`out/torture/fail/SEED/` with `report.json`; each campaign writes
`out/torture/campaign_LO_HI.jsonl` (one line per seed) and `summary_LO_HI.json`.

## The shrinker (`run.py --shrink`)

Line-level delta debugging on the program text, keeping a candidate only when the failure
keeps its fine signature (kind, target, and the message class: the clang warning flag, the
internal error text without names): first one failing call, then brace blocks largest first
(functions, loops, branches), single lines, block unwrapping (keep the body), and
parenthesised sub-expressions replaced by one of their operands or a small constant. Only
`ref` and the failing target run per candidate. Output: `p.min.clvr` and `p.min.calls`
next to the input. Seed 92 (bug 3 below) went from 330 lines to 19 in 739 candidate runs.

## Not covered (yet)

Floats, `Vec` lanes, slices and views (`sub`, `records`), `lanes for`, capabilities and
effects, `unsafe`, tasks/actors/channels, GPU targets, traits beyond the prelude generics,
`requires`/`ensures` contracts and laws, string APIs beyond templates / `==` / `.len`,
package imports (`std.*`), closures. Leaks are checked on the interpreter and the three C
builds, not inside the wasm / JS instances (no host-visible heap counter there). Trap
*reasons* are compared on `iopt`, `iw32` and `js` only (C and wasm report only that a trap
happened).

## Results so far (2026-11-28)

Five compiler bugs found and fixed, each with a regression test:

| Commit | Fix |
|---|---|
| `d1021a67` | elaborator: methods and `.len` on Map/Set temporaries |
| `3be6e586` | Lean model: name Map/Set type arguments by their representation |
| `fd6001a5` | C: print nothing for a `mov` of a local into itself (`-Wself-assign`) |
| `246b02b7` | elaborator: read through heap fields of temporary records |
| `51d82ae9` | validator: fold `a + 0` to the constant a path pins (a false rejection under `--tv=strict`) |

One false rejection is open: `known/tv_loop_dead_arm_write.clvr` (seed 338). A write in a dead
arm inside a `while` makes the loop walker of the translation validator reject a correct
optimization. Under `--tv=strict` it is a compile error; under the default `--tv=on` the
function falls back to unoptimized code. The fix belongs in `loopRound`/`loopBoth`, which are
inside the proven fragment, so it waits for those proofs to be reworked.

As a check of the fuzzer, on the compiler built just before the 2026-11-27 fix `7db9a290`,
48 of 300 generated programs exposed that bug and the shrinker reduced one to the exact
`false && mkOpt(true, a2) == null` shape.

Campaigns on the fixed compilers: 1,705 programs, 16,995 calls and 13,623 backend-program runs,
with no divergence, sanitizer report or leak on any target. That is short of the 2,000–5,000
seed goal; the last campaign stopped at seed 10135 when the machine ran out of memory. To
continue it: `python3 tools/torture/run.py --seeds 10136:14000 --jobs 6`.
