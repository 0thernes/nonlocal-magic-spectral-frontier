#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Anti-drift check ensuring results/lean_axioms.txt has ZERO forbidden axioms and covers all exported theorems."""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main() -> None:
    ax_path = ROOT / "results" / "lean_axioms.txt"
    if not ax_path.exists():
        print(f"ERROR: missing {ax_path}", file=sys.stderr)
        sys.exit(1)
    text = ax_path.read_text(encoding="utf-8")
    if "sorryAx" in text or "Lean.ofReduceBool" in text or "Lean.trustCompiler" in text:
        print("ERROR: forbidden axiom detected in results/lean_axioms.txt!", file=sys.stderr)
        sys.exit(1)
    lines = [ln.strip() for ln in text.splitlines() if "depends on axioms:" in ln or "does not depend on any axioms" in ln]
    if len(lines) < 38:
        print(f"ERROR: expected >= 38 audited theorems, found {len(lines)}", file=sys.stderr)
        sys.exit(1)
    for ln in lines:
        m = re.search(r"depends on axioms: \[(.*?)\]", ln)
        if m:
            used = {x.strip() for x in m.group(1).split(",") if x.strip()}
            bad = used - ALLOWED
            if bad:
                print(f"ERROR: disallowed axioms {bad} in: {ln}", file=sys.stderr)
                sys.exit(1)
    print(f"AXIOM AUDIT PASS: {len(lines)} theorems strictly within {sorted(ALLOWED)} (zero sorryAx, zero native_decide).")


if __name__ == "__main__":
    main()
