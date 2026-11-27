<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# `v1.1.0` Hardening Cycle 3 Final Freeze & Clean-Clone Sign-Off

**Date:** 2026-11-27
**Release Target:** `v1.1.0` (`nonlocal-magic-spectral-frontier`, archive ID `0TH-2026-027`)

## Cycle 3 Final Checklist

1. **Line-Ending & Hygiene Zero-Defect Gate:** Fixed `Path.write_text` CRLF emission on Windows in `scripts/run_preregistered_study.py` and `scripts/run_differential.py` via explicit `write_bytes(...encode("utf-8"))`; verified **0 CRLF** across all first-party text files, **0 hype words**, **0 stale numbers**, **0 broken links**, and **0 unintended corporate-affiliation occurrences**.
2. **Cryptographic Manifest & Timestamp Refresh:** Re-generated LF-normalized `data/MANIFEST.sha256` (including `data/preregistered_per_seed.csv`) and `MANIFEST.sha256` (including `PREREGISTRATION.md`, `tests/golden/core_observables.json`, updated frozen `v1.1.0` PDF, clean-room `arxiv_submission.tar.gz`, 39-theorem `lean_axioms.txt`, six-kernel audit, differential report, and 10-seed study JSON), minted fresh DigiCert RFC 3161 `.tsr` and 3-calendar OpenTimestamps `.ots` proofs, and passed `scripts/stamp_timestamps.py --verify`.
3. **Repository Index & Build Standard Audit:** Regenerated `INDEX.md` covering every tracked file and verified `Audit-Repo.ps1` = **100.0% structure (75/75), 100.0% completion (75/75), 100.0% core (32/32)** with 0 warnings.
4. **Cold Clean-Clone Replication (`A03`, `B01`):** Cloned the committed `main` HEAD into an isolated clean directory and verified `examples/quickstart_demo.py`, `ruff check`, `mypy --strict`, `pytest -v tests/test_all.py` (20/20 PASS), `scripts/check_readme_axioms.py` (39/39 verbatim PASS), and `scripts/stamp_timestamps.py --verify`.
5. **Release, CI, SLSA & Archive Sync:** Direct push to `main` (Build Standard Hard Rules R1–R8), 100% green GitHub Actions CI (including bubblewrap-sandboxed 6-kernel Lean 4.35.0 + live tamper-rejection + CBMC + ASan/UBSan + 100k fuzz + C++20 `-O0/-O3` + 3-OS Rust & Python + zero-warning Tectonic + SLSA provenance), unsigned tag `v1.1.0` + GitHub Release, Software Heritage archival snapshot, and `0thernes/0thernes-research-archive` `0TH-2026-027` update with 61/61 tests PASS.
