#!/usr/bin/env python3
"""
Automated doc-test runner for CleverLang Markdown documentation.

Extracts fenced code blocks tagged with `clever` from README.md and docs/book/*.md
and verifies them with `.lake/build/bin/clever`:

  ```clever                -> runs `clever check` (must exit 0)
  ```clever check          -> runs `clever check` (must exit 0)
  ```clever prove          -> runs `clever check` AND `clever prove` (must exit 0,
                              and every law must be proven — no failed/unproven)
  ```clever compile-fail   -> runs `clever check` (must exit non-zero)
  ```clever no-check       -> skipped (counted and reported; avoid unless necessary)

Also verifies that every relative Markdown link across the public docs resolves
to an existing file or directory in the repository.

Usage:
  python3 tools/check_docs.py
  python3 tools/check_docs.py --clever path/to/clever
  python3 tools/check_docs.py --links-only
  python3 tools/check_docs.py README.md docs/book/01-quickstart.md
"""

from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_CLEVER = ROOT / ".lake" / "build" / "bin" / "clever"

DEFAULT_DOC_FILES = [
    ROOT / "README.md",
    ROOT / "docs" / "book",
]

DEFAULT_LINK_FILES = [
    ROOT / "README.md",
    ROOT / "SECURITY.md",
    ROOT / "CHANGELOG.md",
    ROOT / "CONTRIBUTING.md",
    ROOT / "docs" / "README.md",
    ROOT / "docs" / "book",
]

FENCE_OPEN_RE = re.compile(r"^([ \t]*)(`{3,}|~{3,})[ \t]*([^\n]*)$")
LINK_RE = re.compile(r"!?\[[^\]]*\]\(([^)]+)\)")


@dataclass
class Snippet:
    path: Path
    line: int
    mode: str  # "check", "prove", "compile-fail", "no-check"
    code: str


def expand_markdown_files(items: list[Path]) -> list[Path]:
    files: list[Path] = []
    for item in items:
        p = item if item.is_absolute() else (ROOT / item)
        if p.is_dir():
            files.extend(sorted(p.glob("*.md")))
        elif p.is_file():
            files.append(p)
        else:
            raise FileNotFoundError(f"path not found: {item}")
    return files


def extract_snippets(md_path: Path) -> list[Snippet]:
    snippets: list[Snippet] = []
    lines = md_path.read_text(encoding="utf-8").splitlines()
    i = 0
    while i < len(lines):
        m = FENCE_OPEN_RE.match(lines[i])
        if not m:
            i += 1
            continue
        fence = m.group(2)
        fence_char = fence[0]
        fence_len = len(fence)
        info = m.group(3).strip()
        start_line = i + 1  # 1-based line number of opening fence
        body: list[str] = []
        i += 1
        while i < len(lines):
            stripped = lines[i].lstrip(" \t")
            if stripped.startswith(fence_char * fence_len) and stripped.strip(fence_char).strip() == "":
                i += 1
                break
            body.append(lines[i])
            i += 1

        tokens = [t for t in re.split(r"[\s,]+", info) if t]
        if not tokens or tokens[0] != "clever":
            continue

        tags = set(tokens[1:])
        if "no-check" in tags or "ignore" in tags:
            mode = "no-check"
        elif "compile-fail" in tags or "compile_fail" in tags or "error" in tags:
            mode = "compile-fail"
        elif "prove" in tags:
            mode = "prove"
        else:
            mode = "check"

        snippets.append(
            Snippet(
                path=md_path,
                line=start_line,
                mode=mode,
                code="\n".join(body) + "\n",
            )
        )
    return snippets


def check_links(md_files: list[Path]) -> list[str]:
    errors: list[str] = []
    for md_path in md_files:
        text = md_path.read_text(encoding="utf-8")
        # Strip fenced code blocks before scanning links
        lines = text.splitlines()
        in_fence = False
        fence_char = ""
        fence_len = 0
        for lineno, line in enumerate(lines, start=1):
            if not in_fence:
                m = FENCE_OPEN_RE.match(line)
                if m:
                    in_fence = True
                    fence_char = m.group(2)[0]
                    fence_len = len(m.group(2))
                    continue
            else:
                stripped = line.lstrip(" \t")
                if stripped.startswith(fence_char * fence_len) and stripped.strip(fence_char).strip() == "":
                    in_fence = False
                continue

            # Strip inline code spans so `[a](b)` in backticks is not treated as a link
            cleaned = re.sub(r"`[^`]*`", "", line)
            for match in LINK_RE.finditer(cleaned):
                raw_target = match.group(1).strip()
                # Strip optional title `path "title"`
                target = raw_target.split()[0]
                if (
                    not target
                    or target.startswith("#")
                    or target.startswith("http://")
                    or target.startswith("https://")
                    or target.startswith("mailto:")
                ):
                    continue
                target_path = target.split("#", 1)[0]
                if not target_path:
                    continue
                resolved = (md_path.parent / target_path).resolve()
                if not resolved.exists():
                    rel_md = md_path.relative_to(ROOT)
                    errors.append(f"{rel_md}:{lineno}: broken link -> {target}")
    return errors


def run_snippet(clever: Path, snippet: Snippet, tmpdir: Path, idx: int, env: dict[str, str]) -> tuple[bool, str]:
    rel = snippet.path.relative_to(ROOT)
    label = f"{rel}:{snippet.line} [{snippet.mode}]"
    if snippet.mode == "no-check":
        return True, f"SKIP  {label}"

    clv_file = tmpdir / f"doc_{idx:03d}.clvr"
    clv_file.write_text(snippet.code, encoding="utf-8")

    res = subprocess.run(
        [str(clever), "check", str(clv_file)],
        capture_output=True,
        text=True,
        cwd=str(ROOT),
        env=env,
        timeout=60,
    )

    if snippet.mode == "compile-fail":
        if res.returncode != 0:
            return True, f"PASS  {label} (rejected as expected)"
        return False, f"FAIL  {label}: expected compile error, but `clever check` succeeded\n{res.stdout}"

    if res.returncode != 0:
        msg = (res.stderr or res.stdout).strip()
        return False, f"FAIL  {label}: `clever check` exited {res.returncode}\n{msg}"

    if snippet.mode == "prove":
        prove_cache = tmpdir / f"cache_{idx:03d}"
        prove_cache.mkdir(exist_ok=True)
        pres = subprocess.run(
            [str(clever), "prove", str(clv_file), "--cache", str(prove_cache)],
            capture_output=True,
            text=True,
            cwd=str(ROOT),
            env=env,
            timeout=180,
        )
        out = (pres.stdout + "\n" + pres.stderr).strip()
        if pres.returncode != 0:
            return False, f"FAIL  {label}: `clever prove` exited {pres.returncode}\n{out}"
        bad_lines = [
            ln for ln in out.splitlines()
            if re.search(r"\b(failed|unproven)\b", ln)
        ]
        if bad_lines:
            return False, f"FAIL  {label}: unproven/failed law(s):\n" + "\n".join(bad_lines)
        return True, f"PASS  {label} (checked + proven)"

    return True, f"PASS  {label}"


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify CleverLang documentation snippets and links.")
    parser.add_argument("files", nargs="*", help="Markdown files or directories to doc-test (default: README.md, docs/book/)")
    parser.add_argument("--clever", type=Path, default=DEFAULT_CLEVER, help="Path to the `clever` binary")
    parser.add_argument("--links-only", action="store_true", help="Only verify relative Markdown links")
    parser.add_argument("--no-links", action="store_true", help="Skip relative Markdown link verification")
    args = parser.parse_args()

    failed = False

    if not args.no_links:
        link_targets = [Path(f) for f in args.files] if args.files else DEFAULT_LINK_FILES
        link_files = expand_markdown_files(link_targets)
        link_errors = check_links(link_files)
        if link_errors:
            failed = True
            print(f"Link check FAILED ({len(link_errors)} broken link(s)):")
            for err in link_errors:
                print(f"  {err}")
        else:
            print(f"Links: PASS ({len(link_files)} markdown files checked)")

    if args.links_only:
        return 1 if failed else 0

    clever = args.clever if args.clever.is_absolute() else (ROOT / args.clever)
    if not clever.is_file():
        print(f"error: clever binary not found at {clever} (run `lake build` first)", file=sys.stderr)
        return 2

    doc_targets = [Path(f) for f in args.files] if args.files else DEFAULT_DOC_FILES
    doc_files = expand_markdown_files(doc_targets)

    snippets: list[Snippet] = []
    for md in doc_files:
        snippets.extend(extract_snippets(md))

    if not snippets:
        print("error: no ```clever snippets found to test", file=sys.stderr)
        return 1

    env = os.environ.copy()
    extra_bins: list[str] = []
    elan_bin = Path.home() / ".elan" / "bin"
    if elan_bin.is_dir():
        extra_bins.append(str(elan_bin))
    tc_file = ROOT / "lean-toolchain"
    if tc_file.is_file():
        tc = tc_file.read_text(encoding="utf-8").strip().replace("/", "--").replace(":", "---")
        tc_bin = Path.home() / ".elan" / "toolchains" / tc / "bin"
        if tc_bin.is_dir():
            extra_bins.append(str(tc_bin))
    if extra_bins:
        env["PATH"] = ":".join(extra_bins) + ":" + env.get("PATH", "")

    passed = 0
    skipped = 0
    failures: list[str] = []

    with tempfile.TemporaryDirectory(prefix="clever-doctest-") as td:
        tmpdir = Path(td)
        for idx, snip in enumerate(snippets):
            ok, msg = run_snippet(clever, snip, tmpdir, idx, env)
            print(msg)
            if not ok:
                failed = True
                failures.append(msg)
            elif snip.mode == "no-check":
                skipped += 1
            else:
                passed += 1

    total_run = passed + len(failures)
    print(f"\nDoc-tests: {passed}/{total_run} passed ({skipped} skipped, {len(failures)} failed)")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
