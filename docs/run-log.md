# Verified Local Run Log

All verification commands below were executed live on the ReFS Dev Drive (`Z:\[Vibe Coded (AI)]\ANTIGRAVITY\nonlocal-magic-spectral-frontier`) on **2026-11-27**.

## Environment Snapshot

- **OS:** Windows 11 (x86-64)
- **Lean 4 / Lake:** `leanprover/lean4:v4.35.0` (zero Mathlib)
- **Rust / Cargo:** `rustc 1.94.1` (zero external crates)
- **GCC / G++:** `16.1.0` (MinGW-W64)
- **NASM:** `2.16.03`
- **Zig:** `0.17.0`
- **Node.js:** `v25.8.2`
- **Python:** `3.9.13` (`numpy`, `scipy`, `mpmath`, `sympy`, `matplotlib`, `pyyaml`, `pytest`, `hypothesis`)
- **Tectonic:** `tectonic` CLI v2 (`C:\Users\Alexa\.local\bin\tectonic.exe`)
- **OpenSSL:** `3.x`

## Observed Verification Receipts

| Stage | Command | Outcome | Artifact |
| :--- | :--- | :--- | :--- |
| Lean Full Build | `lake build --wfail && lake build PalomarChallenge` | **PASS** (25 jobs, 0 warnings, 0 errors; `CertF2/F3/F123/F4_K3_Part1/2` 7.3s parallel; `PalomarSolution` 21s) | `lean/.lake/` |
| Axiom Audit | `lake env lean VerifyAxioms.lean` + `check_readme_axioms.py` | **PASS** (38/38 theorems strictly within `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero `native_decide`) | `results/lean_axioms.txt` |
| Standalone Checker | `lake env leanchecker --fresh Solution` & `PalomarSolution` | **PASS** (exit 0 on both modules) | stdout verified |
| Six-Kernel Comparator | `lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox` | **PASS** (`Lean paranoid`, `lean4lean` 3,927 decls, `nanoda`, `con-leche` 3,930 decls, `con-ron` 3,930 decls, `Lean default`: `Your solution is okay!`) | `results/six_kernel_audit.txt` |
| Nine-Engine Parity | `python scripts/run_differential.py --require-all` | **PASS** (9/9 engines bit-for-bit parity on all integer/Fano-7/prime/numerical metrics) | `results/differential_report.json` |
| Pre-Registered Study | `python scripts/run_preregistered_study.py` | **PASS** (H1: 0/5,000 viols; H2: max viol `2.66e-15`; H3: 500/500 Haar beats at $p=5,7$; Holm-Bonferroni $p=4.00\times 10^{-4}$) | `results/preregistered_study.json` |
| Build Standard Tests | `pytest -v tests/test_all.py` | **PASS** (16/16 passed in 1.03s, covering B05–B21) | `tests/test_all.py` |
| Live Citation Audit | `python scripts/check_citations.py --live` | **PASS** (14 unique keys, 3 URLs HTTP-200, 10 Crossref DOIs non-retracted) | `paper/refs.bib` |
| AMS-LaTeX Paper PDF | `tectonic -X compile main.tex --outdir build` | **PASS** (13 pages, 317,109 bytes, **0 warnings, 0.00pt overfulls, 0 underfulls**) | `dist/Donahue_2026_nonlocal_magic_spectral_frontier.pdf` |
| Clean-Room arXiv Tarball | Unpacked `dist/arxiv_submission.tar.gz` into isolated temp dir & compiled | **PASS** (131,123 bytes tarball -> 317,109 bytes PDF, exit 0) | `dist/arxiv_submission.tar.gz` |
