// End-to-end check of the extension in a VS Code extension development host:
//
//   node scripts/integration.mjs [path/to/VS Code executable]
//
// Starts VS Code with a fresh user-data and extensions directory (nothing is installed into
// your VS Code), loads this extension from the source tree, runs test/integration/index.js
// against tests/lsp/features.clvr of the repository and prints its checks. It opens a window
// while it runs, so it is not part of `npm test` or tests/run.sh.

import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, existsSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const ext = resolve(dirname(fileURLToPath(import.meta.url)), "..");
const repo = resolve(ext, "..", "..");
const exe = process.argv[2] ?? (process.platform === "darwin"
  ? "/Applications/Visual Studio Code.app/Contents/MacOS/Code" : "code");
if (process.platform === "darwin" && !existsSync(exe)) {
  console.log(`integration: ${exe} not found, skipped`);
  process.exit(0);
}
const tmp = mkdtempSync(join(tmpdir(), "clever-vscode-"));
const report = join(tmp, "report.json");
const r = spawnSync(exe, [
  repo,
  `--extensionDevelopmentPath=${ext}`,
  `--extensionTestsPath=${join(ext, "test", "integration", "index.js")}`,
  `--user-data-dir=${join(tmp, "user")}`,
  `--extensions-dir=${join(tmp, "extensions")}`,
  "--disable-workspace-trust", "--skip-welcome", "--skip-release-notes", "--disable-telemetry",
  "--new-window",
], { env: { ...process.env, CLEVER_REPO: repo, CLEVER_REPORT: report, ELECTRON_RUN_AS_NODE: "" }, stdio: "inherit", timeout: 240000 });
let results = [];
try { results = JSON.parse(readFileSync(report, "utf8")); } catch { console.log(`integration: no report (exit ${r.status})`); }
rmSync(tmp, { recursive: true, force: true });
let failed = results.length === 0 ? 1 : 0;
for (const c of results) {
  console.log(`${c.ok ? "ok  " : "FAIL"} ${c.name}${c.detail ? `: ${c.detail}` : ""}`);
  if (!c.ok) failed++;
}
console.log(`integration: ${results.length - failed}/${results.length} checks pass`);
process.exit(failed ? 1 : 0);
