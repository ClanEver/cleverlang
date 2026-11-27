// The Clever extension: the `clever lsp` client, commands that run the CLI on the current
// file, CodeLens above laws and exports, and a status bar item.

import * as cp from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import * as vscode from "vscode";
import {
  LanguageClient,
  LanguageClientOptions,
  ServerOptions,
  State,
  Trace,
} from "vscode-languageclient/node";

let client: LanguageClient | undefined;
let output: vscode.OutputChannel;
let status: vscode.StatusBarItem;
let terminal: vscode.Terminal | undefined;

const LANGS = ["clever", "clever-script"];

// ---- locating the binary -------------------------------------------------------------------

function isExecutable(p: string): boolean {
  try {
    fs.accessSync(p, fs.constants.X_OK);
    return fs.statSync(p).isFile();
  } catch {
    return false;
  }
}

function onPath(name: string): string | undefined {
  const exts = process.platform === "win32" ? (process.env.PATHEXT ?? ".EXE").split(";") : [""];
  for (const dir of (process.env.PATH ?? "").split(path.delimiter)) {
    if (!dir) continue;
    for (const ext of exts) {
      const p = path.join(dir, name + ext);
      if (isExecutable(p)) return p;
    }
  }
  return undefined;
}

function workspaceFolderFor(uri?: vscode.Uri): vscode.WorkspaceFolder | undefined {
  if (uri) {
    const f = vscode.workspace.getWorkspaceFolder(uri);
    if (f) return f;
  }
  return vscode.workspace.workspaceFolders?.[0];
}

/** The `clever` binary: the `clever.path` setting, else `clever` on PATH, else the
 * workspace's `.lake/build/bin/clever` (a checkout of the compiler). */
export function resolveClever(uri?: vscode.Uri): string | undefined {
  const folder = workspaceFolderFor(uri);
  const setting = vscode.workspace.getConfiguration("clever", uri).get<string>("path", "").trim();
  if (setting) {
    let p = setting.replace(/\$\{workspaceFolder\}/g, folder?.uri.fsPath ?? "");
    if (p.startsWith("~/")) p = path.join(process.env.HOME ?? "", p.slice(2));
    if (!path.isAbsolute(p) && folder) {
      const rel = path.join(folder.uri.fsPath, p);
      if (isExecutable(rel)) return rel;
    }
    if (isExecutable(p)) return p;
    const found = onPath(p);
    if (found) return found;
    output.appendLine(`clever.path is set to "${setting}", which is not an executable file`);
  }
  const fromPath = onPath("clever");
  if (fromPath) return fromPath;
  for (const f of vscode.workspace.workspaceFolders ?? []) {
    const p = path.join(f.uri.fsPath, ".lake", "build", "bin", "clever");
    if (isExecutable(p)) return p;
  }
  return undefined;
}

async function missingBinary(): Promise<void> {
  const pick = await vscode.window.showErrorMessage(
    "Clever: no `clever` binary found (the `clever.path` setting, `clever` on PATH, or `.lake/build/bin/clever` in the workspace). Build it with `lake build clever`.",
    "Open Settings",
  );
  if (pick) vscode.commands.executeCommand("workbench.action.openSettings", "clever.path");
}

// ---- the language server -------------------------------------------------------------------

async function startClient(context: vscode.ExtensionContext): Promise<void> {
  if (!vscode.workspace.getConfiguration("clever").get<boolean>("lsp.enabled", true)) {
    setStatus("off");
    return;
  }
  const bin = resolveClever();
  if (!bin) {
    setStatus("missing");
    return;
  }
  const cwd = workspaceFolderFor()?.uri.fsPath;
  const serverOptions: ServerOptions = {
    run: { command: bin, args: ["lsp"], options: { cwd } },
    debug: { command: bin, args: ["lsp"], options: { cwd } },
  };
  const clientOptions: LanguageClientOptions = {
    // scripts (`.clvs`) mix statements and declarations, which `clever lsp` does not analyse
    documentSelector: [{ scheme: "file", language: "clever" }, { scheme: "untitled", language: "clever" }],
    synchronize: { fileEvents: vscode.workspace.createFileSystemWatcher("**/*.proofs.json") },
  };
  client = new LanguageClient("clever", "Clever Language Server", serverOptions, clientOptions);
  client.onDidChangeState((e) => {
    if (e.newState === State.Running) setStatus("running", bin);
    else if (e.newState === State.Stopped) setStatus("stopped", bin);
    else setStatus("starting", bin);
  });
  output.appendLine(`starting ${bin} lsp (cwd ${cwd ?? process.cwd()})`);
  try {
    await client.start();
    const trace = vscode.workspace.getConfiguration("clever").get<string>("lsp.trace", "off");
    await client.setTrace(Trace.fromString(trace));
  } catch (e) {
    output.appendLine(`clever lsp failed to start: ${e}`);
    setStatus("stopped", bin);
  }
  context.subscriptions.push({ dispose: () => void client?.stop() });
}

async function restartClient(context: vscode.ExtensionContext): Promise<void> {
  if (client) {
    const c = client;
    client = undefined;
    try { await c.stop(); } catch { /* already stopped */ }
  }
  await startClient(context);
}

function setStatus(state: "running" | "starting" | "stopped" | "missing" | "off", bin?: string): void {
  const icon = { running: "$(check)", starting: "$(sync~spin)", stopped: "$(error)", missing: "$(warning)", off: "$(circle-slash)" }[state];
  status.text = `${icon} Clever`;
  status.tooltip = {
    running: `clever lsp is running (${bin})`,
    starting: "clever lsp is starting",
    stopped: "clever lsp stopped: click for the log",
    missing: "no `clever` binary found: set `clever.path`",
    off: "clever lsp is disabled (`clever.lsp.enabled`)",
  }[state];
  status.command = state === "missing"
    ? { title: "Settings", command: "workbench.action.openSettings", arguments: ["clever.path"] }
    : "clever.showOutput";
}

// ---- running the CLI -----------------------------------------------------------------------

function quote(a: string): string {
  return /^[A-Za-z0-9_./:=@%+-]+$/.test(a) ? a : `'${a.replace(/'/g, `'\\''`)}'`;
}

async function currentFile(langs = LANGS): Promise<vscode.TextDocument | undefined> {
  const ed = vscode.window.activeTextEditor;
  if (!ed || !langs.includes(ed.document.languageId)) {
    vscode.window.showWarningMessage("Clever: open a Clever file (.clvr) first.");
    return undefined;
  }
  if (ed.document.isUntitled) {
    vscode.window.showWarningMessage("Clever: save the file first.");
    return undefined;
  }
  if (ed.document.isDirty) await ed.document.save();
  return ed.document;
}

/** Run `clever args...` in the shared "Clever" terminal (streaming output). */
function runInTerminal(doc: vscode.TextDocument, args: string[]): void {
  const bin = resolveClever(doc.uri);
  if (!bin) { void missingBinary(); return; }
  const cwd = workspaceFolderFor(doc.uri)?.uri.fsPath ?? path.dirname(doc.uri.fsPath);
  if (!terminal || terminal.exitStatus !== undefined) {
    terminal = vscode.window.createTerminal({ name: "Clever", cwd });
  }
  terminal.show(true);
  terminal.sendText(`cd ${quote(cwd)} && ${[bin, ...args].map(quote).join(" ")}`);
}

/** Run `clever args...` and collect stdout (stderr goes to the log on failure). */
function runCaptured(doc: vscode.TextDocument, args: string[]): Promise<{ code: number; out: string; err: string }> {
  return new Promise((resolve) => {
    const bin = resolveClever(doc.uri);
    if (!bin) { void missingBinary(); resolve({ code: -1, out: "", err: "no clever binary" }); return; }
    const cwd = workspaceFolderFor(doc.uri)?.uri.fsPath ?? path.dirname(doc.uri.fsPath);
    output.appendLine(`$ ${[bin, ...args].map(quote).join(" ")}`);
    cp.execFile(bin, args, { cwd, maxBuffer: 256 * 1024 * 1024 }, (error, stdout, stderr) => {
      const code = error ? (typeof error.code === "number" ? error.code : 1) : 0;
      if (stderr) output.appendLine(stderr.trimEnd());
      resolve({ code, out: stdout, err: stderr });
    });
  });
}

function rel(doc: vscode.TextDocument): string {
  const folder = workspaceFolderFor(doc.uri);
  return folder ? path.relative(folder.uri.fsPath, doc.uri.fsPath) || doc.uri.fsPath : doc.uri.fsPath;
}

/** Top-level functions of the document a user may run: `export fun` and `fun main(io: Io)`. */
function runnable(doc: vscode.TextDocument): { name: string; params: string; line: number }[] {
  const out: { name: string; params: string; line: number }[] = [];
  const re = /^(?:export\s+(?:partial\s+|suspend\s+)?fun|fun(?=\s+main\s*\())\s+([A-Za-z_]\w*)\s*\(([^)]*)\)/;
  for (let i = 0; i < doc.lineCount; i++) {
    const m = re.exec(doc.lineAt(i).text);
    if (m) out.push({ name: m[1], params: m[2].trim(), line: i });
  }
  return out;
}

async function cmdRun(fn?: string): Promise<void> {
  const doc = await currentFile();
  if (!doc) return;
  if (doc.languageId === "clever-script") { runInTerminal(doc, ["script", rel(doc)]); return; }
  const fns = runnable(doc);
  let name = fn;
  if (!name) {
    if (fns.length === 0) {
      vscode.window.showWarningMessage("Clever: this file has no `export fun` or `fun main(io: Io)` to run.");
      return;
    }
    const pick = await vscode.window.showQuickPick(
      fns.map((f) => ({ label: f.name, description: `(${f.params})` })),
      { placeHolder: "Function to run" },
    );
    if (!pick) return;
    name = pick.label;
  }
  const f = fns.find((x) => x.name === name);
  const args: string[] = [];
  const isMain = name === "main" && /:\s*Io\b/.test(f?.params ?? "");
  if (f && f.params && !isMain) {
    const given = await vscode.window.showInputBox({
      prompt: `Arguments of ${name}(${f.params}), separated by spaces`,
      placeHolder: "1 2",
    });
    if (given === undefined) return;
    args.push(...given.split(/\s+/).filter((s) => s.length > 0));
  }
  runInTerminal(doc, ["run", rel(doc), name, ...args]);
}

async function cmdTestLaws(law?: string): Promise<void> {
  const doc = await currentFile();
  if (!doc) return;
  if (doc.languageId === "clever-script") { runInTerminal(doc, ["script", "--test", rel(doc)]); return; }
  const n = vscode.workspace.getConfiguration("clever", doc.uri).get<number>("test.count", 1000);
  const args = ["test", rel(doc)];
  if (typeof law === "string") args.push("--law", law);
  if (n !== 1000) args.push("--n", String(n));
  runInTerminal(doc, args);
}

async function cmdProve(): Promise<void> {
  const doc = await currentFile(["clever"]);
  if (doc) runInTerminal(doc, ["prove", rel(doc)]);
}

async function showText(title: string, text: string, language: string): Promise<void> {
  const d = await vscode.workspace.openTextDocument({ content: text, language });
  await vscode.window.showTextDocument(d, { viewColumn: vscode.ViewColumn.Beside, preview: true });
  output.appendLine(`opened ${title}`);
}

async function cmdTrust(): Promise<void> {
  const doc = await currentFile(["clever"]);
  if (!doc) return;
  await vscode.window.withProgress(
    { location: vscode.ProgressLocation.Window, title: "Clever: trust report" },
    async () => {
      const r = await runCaptured(doc, ["trust", rel(doc)]);
      if (r.code !== 0 && !r.out) { reportFailure("trust", r.err); return; }
      await showText("trust report", `clever trust ${rel(doc)}\n\n${r.out}`, "plaintext");
    },
  );
}

async function cmdShowC(): Promise<void> {
  const doc = await currentFile(["clever"]);
  if (!doc) return;
  await vscode.window.withProgress(
    { location: vscode.ProgressLocation.Window, title: "Clever: generating C" },
    async () => {
      const r = await runCaptured(doc, ["c", rel(doc)]);
      if (r.code !== 0) { reportFailure("c", r.err); return; }
      await showText("generated C", r.out, "c");
    },
  );
}

async function cmdCheck(): Promise<void> {
  const doc = await currentFile(["clever"]);
  if (doc) runInTerminal(doc, ["check", rel(doc)]);
}

function reportFailure(what: string, err: string): void {
  const first = err.trim().split("\n")[0] ?? "";
  vscode.window.showErrorMessage(`clever ${what} failed: ${first}`, "Show Log").then((p) => {
    if (p) output.show(true);
  });
}

async function cmdFormat(): Promise<void> {
  const ed = vscode.window.activeTextEditor;
  if (!ed || !LANGS.includes(ed.document.languageId)) return;
  await vscode.commands.executeCommand("editor.action.formatDocument");
}

/** `clever fmt --stdout` on the document's text, for when the language server is off. */
class CliFormatter implements vscode.DocumentFormattingEditProvider {
  async provideDocumentFormattingEdits(doc: vscode.TextDocument): Promise<vscode.TextEdit[]> {
    if (client && client.state === State.Running && doc.languageId === "clever") return [];
    const bin = resolveClever(doc.uri);
    if (!bin) return [];
    const tmp = path.join(os.tmpdir(), `clever-fmt-${process.pid}${path.extname(doc.fileName) || ".clvr"}`);
    fs.writeFileSync(tmp, doc.getText());
    try {
      const out = cp.execFileSync(bin, ["fmt", "--stdout", tmp], { encoding: "utf8" });
      const all = new vscode.Range(doc.positionAt(0), doc.positionAt(doc.getText().length));
      return out === doc.getText() ? [] : [vscode.TextEdit.replace(all, out)];
    } catch (e: any) {
      vscode.window.setStatusBarMessage(`clever fmt: ${String(e.stderr ?? e).split("\n")[0]}`, 5000);
      return [];
    } finally {
      try { fs.unlinkSync(tmp); } catch { /* gone */ }
    }
  }
}

// ---- CodeLens ------------------------------------------------------------------------------

class CleverLenses implements vscode.CodeLensProvider {
  private changed = new vscode.EventEmitter<void>();
  readonly onDidChangeCodeLenses = this.changed.event;
  refresh(): void { this.changed.fire(); }

  provideCodeLenses(doc: vscode.TextDocument): vscode.CodeLens[] {
    if (!vscode.workspace.getConfiguration("clever", doc.uri).get<boolean>("codeLens.enabled", true)) return [];
    const lenses: vscode.CodeLens[] = [];
    const lawRe = /^\s*(?:(?:private|internal|transparent)\s+)?law\s+([A-Za-z_]\w*)/;
    for (let i = 0; i < doc.lineCount; i++) {
      const text = doc.lineAt(i).text;
      const m = lawRe.exec(text);
      if (!m) continue;
      const range = new vscode.Range(i, 0, i, text.length);
      // the law's own lines: its header plus the lines indented below it
      let proved = /\bproof\s+by\b/.test(text);
      for (let j = i + 1; j < doc.lineCount && !proved; j++) {
        const t = doc.lineAt(j).text;
        if (t.trim() === "") continue;
        if (!/^\s/.test(t)) break;
        if (/^\s*proof\s+by\b/.test(t)) proved = true;
      }
      lenses.push(new vscode.CodeLens(range, { title: "$(beaker) Test", command: "clever.testLaws", arguments: [m[1]] }));
      if (proved) lenses.push(new vscode.CodeLens(range, { title: "$(verified) Prove", command: "clever.prove" }));
    }
    if (doc.languageId === "clever") {
      for (const f of runnable(doc)) {
        const range = new vscode.Range(f.line, 0, f.line, doc.lineAt(f.line).text.length);
        lenses.push(new vscode.CodeLens(range, { title: "$(play) Run", command: "clever.run", arguments: [f.name] }));
      }
    }
    return lenses;
  }
}

// ---- activation ----------------------------------------------------------------------------

export async function activate(context: vscode.ExtensionContext): Promise<void> {
  output = vscode.window.createOutputChannel("Clever");
  status = vscode.window.createStatusBarItem(vscode.StatusBarAlignment.Left, 10);
  status.name = "Clever";
  context.subscriptions.push(output, status);
  const showStatus = () => {
    const ed = vscode.window.activeTextEditor;
    if (ed && LANGS.includes(ed.document.languageId)) status.show(); else status.hide();
  };
  setStatus("starting");
  showStatus();

  const lenses = new CleverLenses();
  context.subscriptions.push(
    vscode.window.onDidChangeActiveTextEditor(showStatus),
    vscode.languages.registerCodeLensProvider(LANGS.map((language) => ({ language })), lenses),
    vscode.languages.registerDocumentFormattingEditProvider(
      [{ language: "clever-script" }],
      new CliFormatter(),
    ),
    vscode.commands.registerCommand("clever.run", (fn?: string) => cmdRun(typeof fn === "string" ? fn : undefined)),
    vscode.commands.registerCommand("clever.testLaws", (law?: string) => cmdTestLaws(typeof law === "string" ? law : undefined)),
    vscode.commands.registerCommand("clever.prove", cmdProve),
    vscode.commands.registerCommand("clever.trust", cmdTrust),
    vscode.commands.registerCommand("clever.format", cmdFormat),
    vscode.commands.registerCommand("clever.showC", cmdShowC),
    vscode.commands.registerCommand("clever.check", cmdCheck),
    vscode.commands.registerCommand("clever.showOutput", () => output.show(true)),
    vscode.commands.registerCommand("clever.restartServer", () => restartClient(context)),
    vscode.window.onDidCloseTerminal((t) => { if (t === terminal) terminal = undefined; }),
    vscode.workspace.onDidChangeConfiguration((e) => {
      if (e.affectsConfiguration("clever.path") || e.affectsConfiguration("clever.lsp")) void restartClient(context);
      if (e.affectsConfiguration("clever.codeLens")) lenses.refresh();
    }),
  );

  await startClient(context);
  if (!client) {
    // no server (disabled or no binary yet): the CLI formatter covers `.clvr` files too
    context.subscriptions.push(
      vscode.languages.registerDocumentFormattingEditProvider([{ language: "clever" }], new CliFormatter()),
    );
  }
}

export async function deactivate(): Promise<void> {
  if (client) await client.stop();
}
