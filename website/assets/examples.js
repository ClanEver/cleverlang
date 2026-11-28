// Playground examples. Every source and every "break it" mutation below is compiled by
// tests/playground.test.mjs with the bundled cleverc.wasm; `expect` is the diagnostic it must
// produce. The same sources were cross-checked with the full Lean `clever` (check,
// --require-noabort, secrets, --print-sandbox) when this file was written.

export const EXAMPLES = [
  {
    id: 'ownership',
    title: 'Hello & Ownership',
    file: 'hello.clvr',
    blurb: {
      eli5: 'Every value has exactly one owner. Lending it out is fine; using it after you gave it away is caught before the program ever runs.',
      dev: 'Second-class borrows: & and &mut pass down calls and never escape, so there are no lifetime annotations. Moves are checked; heap values are reference-counted with copy-on-write.',
      expert: 'Borrows are second-class (not storable, not returnable), giving state-passing semantics: a &mut parameter is equivalent to threading the value in and out. Use-after-move is a static error.',
    },
    source: `// Ownership without lifetimes: borrows (&, &mut) pass down a call
// and are never stored or returned, so there is nothing to annotate.

data Account(val name: Bytes, val balance: U64)

fun total(xs: &Buf<U64>): U64 {
  var s = 0u64
  for (i in 0u64 until xs.len) { s = s + xs[i] }  // checked add, checked index
  s
}

fun deposit(acc: &mut Account, amount: U64) {
  acc = Account(acc.name.share(), acc.balance + amount)
}

partial fun main(io: Io): U8 {
  var xs = Buf<U64>()
  xs.push(40u64)
  xs.push(2u64)
  var acc = Account(b"alice", 0u64)
  deposit(acc, total(xs))
  val moved = acc          // ownership moves here
  // acc.balance           // uncomment: \`acc\` was moved
  io.out.println(b"hello from cleverc.wasm")
  if (moved.balance == 42u64) { 0u8 } else { 1u8 }
}
`,
    breaks: [
      { label: 'Use after move', find: '  // acc.balance           // uncomment: `acc` was moved', replace: '  val b2 = acc.balance', expect: /`acc` was moved at 22:15/ },
    ],
  },
  {
    id: 'noabort',
    title: '@noabort Bounds Proof',
    file: 'frame.clvr',
    blurb: {
      eli5: 'This function promises it can never crash, no matter what bytes a stranger sends it. The guard on line 8 is what makes the promise true.',
      dev: '@noabort(strict) means: after optimization, zero trap sites may remain. Bounds and overflow checks are present by default and removed only when facts prove them dead.',
      expert: 'Guards become interval facts in Flow IR; the remaining obligations go to a linear engine whose refutations are Farkas certificates checked by a Lean-proven checker. --require-noabort fails the build on any surviving site.',
    },
    source: `// @noabort(strict): this function must contain zero trap sites.
// Every index is guarded, so no bounds check survives.
// The full \`clever c --require-noabort\` audit proves it; cleverc
// type-checks it here and emits the C.

@noabort(strict)
export fun frameLen(buf: &Bytes, off: U64): U64 =
  if (off < buf.len && buf.len - off >= 2u64) {
    (buf[off].toU64() << 8u64) | buf[off + 1u64].toU64()
  } else {
    0u64
  }

// Try: delete \`&& buf.len - off >= 2u64\`.
// clever: noabort frameLen: FAILED (index out of bounds at 9:34)
`,
    breaks: [
      {
        label: 'Remove the guard',
        find: ' && buf.len - off >= 2u64',
        replace: '',
        expect: null, // cleverc accepts it: the 0-trap audit belongs to the full compiler
        recorded: {
          cmd: 'clever c frame.clvr --require-noabort',
          out: 'frame.clvr: --require-noabort: an `@noabort` obligation failed:\nnoabort     frameLen: FAILED (sites frameLen: index out of bounds at 9:34)',
        },
      },
      { label: 'Type error', find: '    0u64\n  }', replace: '    0u32\n  }', expect: /mismatch|expected|U32/i },
    ],
  },
  {
    id: 'secret',
    title: 'Secret<T> Constant-Time',
    file: 'ct.clvr',
    blurb: {
      eli5: 'Some numbers are secrets, like a key. The compiler makes sure a secret can never change how long the program takes, which is how attackers usually steal them.',
      dev: 'Secret<T> is a type label. Branching, indexing, dividing or trapping on a secret is a type error; you use masks and select() instead. The stack a secret computation used is erased on return by default.',
      expert: 'Information-flow typing with no implicit declassification: secret-dependent control flow, addresses and traps are rejected. clever secrets --verify-bin then audits the AArch64 code clang actually produced.',
    },
    source: `// Secret<T>: values that must never steer a branch, an index,
// a trap, or leave as public data. The type checker enforces it.

// Constant-time select: a mask, never a branch on the secret bit.
export fun pick(bit: Secret<U64>, a: Secret<U64>, b: Secret<U64>): Secret<U64> {
  val mask = 0u64 -% bit
  (a & mask) | (b & ~mask)
}

export fun ctEq(a: Secret<U64>, b: Secret<U64>): Secret<U64> {
  val d = a ^ b
  ((d | (0u64 -% d)) >> 63u64) ^ 1u64
}

// Uncomment to see the checker refuse a leak:
// export fun leak(k: Secret<U64>): U64 = k
`,
    breaks: [
      { label: 'Branch on a secret', find: '(a & mask) | (b & ~mask)', replace: 'if (bit == 1u64) { a } else { b }', expect: /no secret control flow/ },
      { label: 'Leak a secret', find: '// export fun leak(k: Secret<U64>): U64 = k', replace: 'export fun leak(k: Secret<U64>): U64 = k', expect: /no leak by typing/ },
    ],
  },
  {
    id: 'simd',
    title: 'SIMD Vec<U32, 4>',
    file: 'simd.clvr',
    blurb: {
      eli5: 'Modern chips can do four additions at once. Clever lets you write that directly, and it still checks every type.',
      dev: 'Portable SIMD as a value type: Vec<T, N> lowers to lane loops that clang vectorizes to NEON, SSE/AVX or wasm simd128. No intrinsics, no unsafe.',
      expert: 'Vec<T, N> has a total semantics in the reference interpreter and the Lean model, so lane code is provable like scalar code; the C lowering is a struct of lanes clang turns into vector instructions.',
    },
    source: `// SIMD without intrinsics: Vec<U32, 4> lowers to a lane loop that
// clang turns into NEON / SSE / wasm simd128.

fun quarter(a: Vec<U32, 4>, b: Vec<U32, 4>): Vec<U32, 4> {
  val s = a +% b
  rotl(s ^ b, 7)
}

export fun mix(out: &mut Bytes, inp: &Bytes) {
  val a = Vec<U32, 4>.loadLe(inp, 0)
  val b = Vec<U32, 4>.loadLe(inp, 16)
  quarter(a, b).storeLe(out, 0)
  Vec<U32, 4>.splat(7u32).storeLe(out, 16)
}
`,
    breaks: [
      { label: 'Mix lane types', find: '  val b = Vec<U32, 4>.loadLe(inp, 16)', replace: '  val b = Vec<U64, 2>.loadLe(inp, 16)', expect: /type mismatch: expected Vec<U32, 4>, found Vec<U64, 2>/ },
    ],
  },
  {
    id: 'caps',
    title: 'Pure Code & Capabilities',
    file: 'caps.clvr',
    blurb: {
      eli5: 'A function can only touch files or the internet if it is handed the key. checksum gets no keys, so it can only do math.',
      dev: 'No ambient authority: Io is split into capabilities (Fs, Net, Clock, Rng, …) passed as parameters. --sandbox turns what main can reach into a Seatbelt / Landlock+seccomp policy.',
      expert: 'Capabilities are affine values; effects are visible in signatures. The kernel sandbox is derived from the capability classes whose host symbols are reachable from main, which is finer than the signature.',
    },
    source: `// Capabilities: a function can only touch the world through the
// capabilities it is handed. \`checksum\` gets none, so it is pure:
// it cannot open a file, a socket, or read the clock.

fun checksum(msg: &Bytes): U64 {
  var h = 0xcbf2_9ce4_8422_2325u64
  for (i in 0u64 until msg.len) {
    h = (h ^ msg[i].toU64()) *% 0x100_0000_01b3u64
  }
  h
}

// \`save\` gets exactly one capability: the file system.
fun save(fs: &mut Fs, msg: &Bytes): Bool {
  val h = fs.open(b"out.bin", 1)
  if (h == 0u64) { return false }
  fs.write(h, msg)
  fs.close(h)
  true
}

partial fun main(io: Io): U8 {
  val (out, err, inp, fs, clock, rng, net, args) = io
  val msg = b"clever"
  if (checksum(msg) == 0u64) { return 1u8 }
  if (save(fs, msg)) { 0u8 } else { 2u8 }
}
// With \`clever c --exe --sandbox\`, the kernel then denies everything
// main cannot reach: here, Net, fork and exec.
`,
    breaks: [
      { label: 'Write a file from pure code', find: '  var h = 0xcbf2_9ce4_8422_2325u64\n', replace: '  var h = 0xcbf2_9ce4_8422_2325u64\n  save(fs, msg)\n', expect: /unknown name `fs`/ },
    ],
  },
];
