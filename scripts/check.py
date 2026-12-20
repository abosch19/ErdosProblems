#!/usr/bin/env python3
"""Check repository links and reproduce the finite experiments. No third-party packages."""

from __future__ import annotations

import difflib
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
PROBLEM = ROOT / "problems" / "243"
CHECKS = PROBLEM / "checks"


def check_links() -> None:
    pages = [*ROOT.glob("*.md"), *PROBLEM.glob("*.md")]
    for folder in ("lean", "checks", "notes"):
        pages.extend((PROBLEM / folder).glob("*.md"))
    if not (ROOT / "README.md").is_file():
        raise SystemExit("Missing root README.md")
    link_count = 0
    targets = set()
    for page in sorted(pages):
        for link in re.findall(r"\[[^\]\n]*\]\(([^)\n]+)\)", page.read_text(encoding="utf-8")):
            url = urlsplit(link)
            if url.scheme or not url.path:
                continue
            path = (page.parent / unquote(url.path)).resolve()
            if ROOT not in path.parents or not path.exists():
                raise SystemExit(f"Invalid local link in {page.relative_to(ROOT)}: {link}")
            targets.add(path)
            link_count += 1
    for note in (PROBLEM / "notes").glob("erdos-*.md"):
        if note not in targets:
            raise SystemExit(f"Unlinked note: {note.name}")
    print(f"OK  {link_count} local links in {len(pages)} Markdown files.", flush=True)


def check_experiments() -> None:
    results = []
    scripts = sorted(CHECKS.glob("verificar-*.py"))
    if not scripts:
        raise SystemExit("No finite checks found.")
    for script in scripts:
        run = subprocess.run(
            [sys.executable, "-I", "-B", "-X", "utf8", str(script)],
            cwd=CHECKS, stdout=subprocess.PIPE, text=True, encoding="utf-8", check=True,
        )
        results.extend([f"=== {script.name}\n", run.stdout])
        print(f"OK  {script.name}", flush=True)
    expected = (CHECKS / "expected.txt").read_text(encoding="utf-8")
    actual = "".join(results)
    if actual != expected:
        difference = difflib.unified_diff(
            expected.splitlines(True), actual.splitlines(True),
            fromfile="expected.txt", tofile="actual",
        )
        raise SystemExit("".join(difference))
    print(f"OK  All {len(scripts)} finite checks match expected.txt.")


if __name__ == "__main__":
    check_links()
    check_experiments()
