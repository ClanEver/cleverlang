# Clever Zero tests

The interpreter (`Clever/Flow/Interp.lean`) is the reference semantics. Every backend must
agree with it bit for bit, so most tests are **differential**: one `.clv` program, many
targets, one expected output.

## Layout (planned)

```
tests/
  README.md
  cases/                 one directory entry per test program
    NAME.clv             the program
    NAME.expect          expected `clever run` output, one block per call (see below)
    NAME.err             (instead of .expect) expected compile error: a substring of
                         `clever check` stderr; the test passes if compilation fails with it
  run.sh                 differential runner (planned)
  harness/               C and Node drivers that call exported functions (planned)
```

### `.expect` format

Each call is a header line followed by the exact stdout of `clever run`:

```
>>> add 1 2
3
>>> add 18446744073709551615 1
trap: overflow
>>> permute [0,1,2,3,4,5,6,7,8,9,10,11]
()
s = [ ...12 values... ]
```

`>>> fn args...` uses the `clever run` argument syntax (`Clever/Driver.lean`: integers in
decimal/hex, `true`/`false`, `[..]` arrays, `R(..)` records; each argument one shell word).
Output lines follow `Interp.RunResult.render`: the return value, then `name = value` for every
`&mut` parameter; or `trap: <reason>` (exit code 3).

## Differential runner (planned: `tests/run.sh`)

For every `cases/NAME.clv`:

1. `clever check` must succeed (or, for `.err` cases, fail with the expected message).
2. **interp**: run each `>>>` call with `clever run` and compare with `.expect` exactly.
3. **C**: `clever c NAME.clv -o out/NAME.c`, compile with a generated harness
   (`clang -std=c11 -O2`), run each call; a trap must abort (non-zero signal), otherwise the
   printed values must match the interpreter.
4. **wasm**: `clever wasm NAME.clv -o out/NAME.wasm`, run each call with Node 24
   (`WebAssembly.instantiate`, `unreachable` ⇒ trap), compare.
5. **lean**: `clever lean NAME.clv -o out/NAME/Model.lean`, build it with `lean`; laws must
   check; `#eval` of each call must print the same output.

Traps compare only as "trapped" across native targets (the reason is interpreter-only).
Generated files go to `out/` (git-ignored).

## Bit-exact reference programs

- `examples/goldilocks.clv`, `examples/u128.clv`: small hand-checked vectors in `cases/`.
- `examples/poseidon2.clv`: chained permutations compared against
  `ref/poseidon2_perm_vectors.txt` (and the native oracle
  `~/.cache/quantus-m5/oracle-target/release/quantus-oracle perm N`).
