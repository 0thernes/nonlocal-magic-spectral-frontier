#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Anti-drift & Playbook v1.3 #4 check:
1. Audits results/lean_axioms.txt for ZERO forbidden axioms (sorryAx, _native,
   Lean.ofReduceBool, Lean.trustCompiler, custom axioms) and >= 39 audited theorems.
2. Verifies README.md contains the EXACT verbatim #print axioms output block
   between <!-- AXIOMS:START --> and <!-- AXIOMS:END --> with zero drift.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_TOKENS = ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler", "_native")
EXPECTED_THEOREMS = 53


def _extract_axiom_lines(text: str) -> list[str]:
    merged: list[str] = []
    for raw in text.splitlines():
        if raw.startswith(" ") and merged:
            merged[-1] = merged[-1] + " " + raw.strip()
        else:
            s = raw.strip()
            if s:
                merged.append(s)
    return [
        ln
        for ln in merged
        if "depends on axioms:" in ln or "does not depend on any axioms" in ln
    ]


def main() -> None:
    ax_path = ROOT / "results" / "lean_axioms.txt"
    readme_path = ROOT / "README.md"
    if not ax_path.exists():
        print(f"ERROR: missing {ax_path}", file=sys.stderr)
        sys.exit(1)
    text = ax_path.read_text(encoding="utf-8")
    for bad_tok in FORBIDDEN_TOKENS:
        if bad_tok in text:
            print(f"ERROR: forbidden axiom token {bad_tok!r} in results/lean_axioms.txt!", file=sys.stderr)
            sys.exit(1)
    lines = _extract_axiom_lines(text)
    if len(lines) < EXPECTED_THEOREMS:
        print(f"ERROR: expected >= {EXPECTED_THEOREMS} audited theorems, found {len(lines)}", file=sys.stderr)
        sys.exit(1)
    for ln in lines:
        m = re.search(r"depends on axioms: \[(.*?)\]", ln)
        if m:
            used = {x.strip() for x in m.group(1).split(",") if x.strip()}
            bad = used - ALLOWED
            if bad:
                print(f"ERROR: disallowed axioms {bad} in: {ln}", file=sys.stderr)
                sys.exit(1)

    if not readme_path.exists():
        print(f"ERROR: missing {readme_path}", file=sys.stderr)
        sys.exit(1)
    readme = readme_path.read_text(encoding="utf-8")
    m_block = re.search(r"<!-- AXIOMS:START -->(.*?)<!-- AXIOMS:END -->", readme, flags=re.DOTALL)
    if not m_block:
        print("ERROR: README.md missing <!-- AXIOMS:START --> ... <!-- AXIOMS:END --> verbatim block!", file=sys.stderr)
        sys.exit(1)
    readme_lines = _extract_axiom_lines(m_block.group(1))
    if readme_lines != lines:
        print(
            f"ERROR: README.md verbatim #print axioms block drifted from results/lean_axioms.txt "
            f"(README has {len(readme_lines)} lines, results/lean_axioms.txt has {len(lines)} lines)!",
            file=sys.stderr,
        )
        sys.exit(1)

    print(
        f"AXIOM AUDIT PASS: {len(lines)} theorems strictly within {sorted(ALLOWED)} "
        "(zero sorryAx, zero native_decide, zero _native; README.md verbatim match)."
    )


if __name__ == "__main__":
    main()
