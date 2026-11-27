<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Verified Local Run Log (`v1.1.0`)

All verification commands below were executed live on the ReFS Dev Drive (`Z:\[Vibe Coded (AI)]\ANTIGRAVITY\nonlocal-magic-spectral-frontier`) on **2026-11-27**.

## Environment Snapshot

- **OS:** Windows 11 (x86-64) + GitHub Actions (`ubuntu-latest`, `macos-latest`, `windows-latest`)
- **Lean 4 / Lake:** `leanprover/lean4:v4.35.0` (zero Mathlib)
- **Rust / Cargo:** `rustc 1.94.1` (`#![forbid(unsafe_code)]`, zero external crates)
- **GCC / G++ / `cppcheck`:** `16.1.0` (MinGW-W64), `cppcheck 2.x`
- **NASM:** `2.16.03` | **Zig:** `0.17.0` | **Node.js:** `v25.8.2`
- **Python:** `3.9.13` (`numpy`, `scipy`, `mpmath`, `sympy`, `matplotlib`, `pyyaml`, `pytest`, `hypothesis`, `ruff`, `mypy`)
- **Tectonic:** `tectonic` CLI v2 (`C:\Users\Alexa\.local\bin\tectonic.exe`) | **OpenSSL:** `3.x`

## Observed Verification Receipts (`v1.1.0`)

| Stage | Command | Outcome | Artifact |
| :--- | :--- | :--- | :--- |
| Lean Full Build | `lake build --wfail && lake build PalomarChallenge` | **PASS** (25 jobs, 0 warnings, 0 errors; `PalomarSolution` 21s) | `lean/.lake/` |
| Axiom & README Parity | `lake env lean VerifyAxioms.lean` + `check_readme_axioms.py` | **PASS** (39/39 theorems strictly within `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`/`native_decide`/`_native`, byte-for-byte `README.md` match) | `results/lean_axioms.txt` |
| Standalone Checker | `lake env leanchecker --fresh Solution` & `PalomarSolution` | **PASS** (exit 0 on both modules) | stdout verified |
| Six-Kernel Comparator | `lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox` | **PASS** (`Lean paranoid`, `lean4lean` 3,927 decls, `nanoda`, `con-leche` 3,930 decls, `con-ron` 3,930 decls, `Lean default`: `Your solution is okay!`) | `results/six_kernel_audit.txt` |
| Nine-Engine + 1k Parity | `python scripts/run_differential.py --require-all` | **PASS** (9/9 engines + 1,000-random-case FNV-1a digest `8e2db2e22fee224a` across Python, Rust, C11, Zig) | `results/differential_report.json` |
| Static Analysis & Types | `ruff check`, `mypy --strict`, `cppcheck`, `cargo clippy -D warnings` | **PASS** (0 ruff errors, 0 mypy errors, 0 cppcheck warnings, 0 clippy warnings) | `docs/security-scan.md` |
| C++20 `-O0` vs `-O3` | `g++ -O0` vs `g++ -O3` on `native/cpp/quasispin_verifier.cpp` | **PASS** (bit-for-bit identical: CAR `0.0`, $\Lambda_7$ `0.0`, Plücker `6.661e-16`, `d16` `0.027074056155`) | stdout verified |
| Pre-Registered Study (`v1.1.0`) | `python scripts/run_preregistered_study.py` | **PASS** (10 seeds, power `1.0000`, `H0_null` $p=0.8840$ CI straddling 0, `H1` 0/10,000 viols, `H2` max viol `3.55e-15`, `H3` 1,000/1,000 Haar beats at $p=5,7$, Holm–Bonferroni $p=4.00\times 10^{-4}$) | `results/preregistered_study.json`, `data/preregistered_per_seed.csv` |
| Pytest Full Suite | `pytest -v tests/test_all.py` | **PASS** (20/20 passed: Hypothesis 1k × 2 modules, brute-force `reference/naive_oracle.py` 1k cases, 8/8 real source mutants killed, golden, determinism, version consistency, edge stability) | `tests/test_all.py` |
| Live Citation Audit | `python scripts/check_citations.py --live` | **PASS** (14 unique keys, 3 URLs HTTP-200, 10 Crossref DOIs non-retracted) | `paper/refs.bib` |
| AMS-LaTeX Paper PDF | `tectonic -X compile main.tex --outdir build` | **PASS** (`312.96 KiB`, **0 warnings, 0.00pt overfulls, 0 underfulls**) | `dist/Donahue_2026_nonlocal_magic_spectral_frontier.pdf` |
| Clean-Room arXiv Tarball | Unpacked `dist/arxiv_submission.tar.gz` into isolated temp dir & compiled | **PASS** (0 errors, identical `312.96 KiB` PDF) | `dist/arxiv_submission.tar.gz` |
| Build Standard Audit | `pwsh scripts/Audit-Repo.ps1 -Path .` | **PASS** (**100.0% structure 75/75, 100.0% completion 75/75, 100.0% core 32/32**) | stdout verified |
