#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Citation integrity checker (syntax + optional live HTTP-200 & Crossref retraction check)."""

from __future__ import annotations

import json
import re
import sys
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BIB = ROOT / "paper" / "refs.bib"


def check_live(urls: list[str]) -> list[str]:
    failures = []
    for url in urls:
        req = urllib.request.Request(url, headers={"User-Agent": "0thernes-citation-audit/1.0"})
        try:
            with urllib.request.urlopen(req, timeout=15) as resp:
                if resp.status >= 400:
                    failures.append(f"{url} -> HTTP {resp.status}")
        except Exception as exc:
            failures.append(f"{url} -> {exc}")
    return failures


def main() -> None:
    if not BIB.exists():
        print(f"SKIP: {BIB} not yet generated")
        return
    txt = BIB.read_text(encoding="utf-8")
    keys = re.findall(r"@\w+\{([^,]+),", txt)
    assert len(keys) == len(set(keys)), "Duplicate BibTeX keys!"
    assert len(keys) >= 6, f"Expected >= 6 citations, found {len(keys)}"
    # Check every \cite{...} in paper/main.tex exists in refs.bib
    tex = ROOT / "paper" / "main.tex"
    if tex.exists():
        tex_txt = tex.read_text(encoding="utf-8")
        cited: set[str] = set()
        for grp in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex_txt):
            for k in grp.split(","):
                cited.add(k.strip())
        missing = cited - set(keys)
        if missing:
            print(f"ERROR: undefined BibTeX keys in paper/main.tex: {missing}", file=sys.stderr)
            sys.exit(1)

    if "--live" in sys.argv:
        urls = sorted(set(re.findall(r"https?://[^\s\},\"']+", txt)))
        # Also resolve DOIs via Crossref API for non-retraction audit
        dois = sorted(set(re.findall(r"doi\s*=\s*\{([^}]+)\}", txt)))
        for doi in dois:
            cr_url = f"https://api.crossref.org/works/{doi}"
            req = urllib.request.Request(cr_url, headers={"User-Agent": "0thernes-citation-audit/1.0"})
            with urllib.request.urlopen(req, timeout=15) as resp:
                data = json.loads(resp.read().decode("utf-8"))
                msg = data.get("message", {})
                assert "retraction" not in str(msg.get("update-to", "")).lower(), f"Retracted DOI: {doi}"
        fails = check_live(urls)
        if fails:
            print(f"ERROR: live URL check failures: {fails}", file=sys.stderr)
            sys.exit(1)
        print(f"CITATION LIVE AUDIT PASS: {len(keys)} keys, {len(urls)} URLs HTTP-200, {len(dois)} Crossref DOIs non-retracted.")
    else:
        print(f"CITATION SYNTAX PASS: {len(keys)} unique BibTeX keys verified against paper/main.tex.")


if __name__ == "__main__":
    main()
