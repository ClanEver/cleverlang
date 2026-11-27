// Snapshot tests of the TextMate grammar: each test/grammar/*.clv(s) file is tokenized with
// vscode-textmate (the engine VS Code uses) and compared with test/grammar/<file>.snap.
//
//   node scripts/grammar-test.mjs            compare (exit 1 on a difference)
//   node scripts/grammar-test.mjs --update   rewrite the snapshots
//
// Snapshot format: each source line as `>text`, then one line per token that has a scope
// besides `source.clever`: `#` plus spaces up to the token's column, `^` under each of its
// characters, and its scopes (outermost first, `source.clever` left out).

import { readFileSync, writeFileSync, readdirSync, existsSync } from "node:fs";
import { createRequire } from "node:module";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const require = createRequire(import.meta.url);
const vsctm = require("vscode-textmate");
const oniguruma = require("vscode-oniguruma");

const root = join(dirname(fileURLToPath(import.meta.url)), "..");
const dir = join(root, "test", "grammar");
const update = process.argv.includes("--update");

const wasm = readFileSync(join(dirname(require.resolve("vscode-oniguruma")), "onig.wasm")).buffer;
await oniguruma.loadWASM(wasm);
const registry = new vsctm.Registry({
  onigLib: Promise.resolve({
    createOnigScanner: (p) => new oniguruma.OnigScanner(p),
    createOnigString: (s) => new oniguruma.OnigString(s),
  }),
  loadGrammar: async (scope) => {
    if (scope !== "source.clever") return null; // `source.lean4` is not installed here
    const p = join(root, "syntaxes", "clever.tmLanguage.json");
    return vsctm.parseRawGrammar(readFileSync(p, "utf8"), p);
  },
});
const grammar = await registry.loadGrammar("source.clever");

export function snapshot(text) {
  const out = [];
  let stack = vsctm.INITIAL;
  for (const line of text.split("\n")) {
    const r = grammar.tokenizeLine(line, stack);
    stack = r.ruleStack;
    out.push(">" + line);
    for (const t of r.tokens) {
      const scopes = t.scopes.filter((s) => s !== "source.clever");
      const end = Math.min(t.endIndex, line.length);
      if (scopes.length === 0 || end <= t.startIndex) continue;
      if (line.slice(t.startIndex, end).trim() === "" && scopes.every((s) => s.startsWith("meta."))) continue;
      out.push("#" + " ".repeat(t.startIndex) + "^".repeat(end - t.startIndex) + " " + scopes.join(" "));
    }
  }
  return out.join("\n") + "\n";
}

const files = readdirSync(dir).filter((f) => f.endsWith(".clvr") || f.endsWith(".clv") || f.endsWith(".clvs")).sort();
let failed = 0;
for (const f of files) {
  const snapPath = join(dir, f + ".snap");
  const got = snapshot(readFileSync(join(dir, f), "utf8"));
  if (update) {
    writeFileSync(snapPath, got);
    console.log(`updated ${f}.snap`);
    continue;
  }
  if (!existsSync(snapPath)) {
    console.log(`FAIL ${f}: no snapshot (run npm run test:update)`);
    failed++;
    continue;
  }
  const want = readFileSync(snapPath, "utf8");
  if (got === want) {
    console.log(`ok   ${f} (${got.split("\n").length - 1} snapshot lines)`);
    continue;
  }
  failed++;
  const g = got.split("\n"), w = want.split("\n");
  let i = 0;
  while (i < g.length && i < w.length && g[i] === w[i]) i++;
  console.log(`FAIL ${f}: first difference at snapshot line ${i + 1}`);
  console.log(`  expected: ${w[i] ?? "<end>"}`);
  console.log(`  got:      ${g[i] ?? "<end>"}`);
}
if (!update) {
  console.log(`grammar snapshots: ${files.length - failed}/${files.length} match`);
  process.exit(failed ? 1 : 0);
}
