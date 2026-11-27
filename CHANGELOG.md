<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Changelog

All notable changes to `nonlocal-magic-spectral-frontier` are documented here following [Keep a Changelog](https://keepachangelog.com/en/1.1.0/) and Semantic Versioning (`VERSION`).

## [Unreleased]

## [1.1.0] - 2026-11-27
### Added
- **Non-Trivial Pillar II Non-Vacuity Witness (`lean/NonlocalMagic/NonVacuity.lean`):** Added `pillar2_nontrivial_nonvacuous_witness` at `fano7CertAt 40` (monomial `(1,2,4,5)`, strictly positive `cb_val = 2`, non-empty duals `[(5,12),(35,12)]`), expanding `VerifyAxioms.lean` to **39 audited declarations**.
- **Naive Brute-Force Reference Oracle (`reference/naive_oracle.py`, Build Standard `B12`):** Literal nested-loop reference implementations for `F2`, `F3`, `F123`, `F4`, `N_CB`, `B56`, and Pillar IV Weyl–Heisenberg purity, cross-checked against `oracle.py` across 1,000 seeded random inputs (`0/1,000` mismatches).
- **1,000-Random-Case Cross-Language Parity Digest (`B11`):** Portable deterministic LCG + 64-bit FNV-1a sweep across 1,000 random 10-bit 8-rank vectors (4,000 exact 128-bit observables) matching bit-for-bit across Python, Rust 1.94, ISO C11, and Zig 0.17.
- **CBMC Bounded Model Checking (`native/c/cbmc_harness.c`, Build Standard `B25`):** Symbolic verification of `nm_u128_add`, `nm_u128_mul_u64`, `nm_u128_cmp`, `nm_f2_auto`, `nm_f3_auto`, and `nm_b20`, run live in CI alongside `cppcheck` and C++20 `-O0` vs `-O3` numerical stability (`B20`).
- **Genuine Property-Based & Mutation Testing (`tests/test_all.py`, `B10` & `B13`):** Real Hypothesis `@given(..., max_examples=1000)` suites covering both core Python modules (`oracle.py` and `eshkol_eval.py`), plus an 8-mutant source-code AST/in-memory mutation runner proving 8/8 (100%) mutants killed, plus golden snapshots (`tests/golden/core_observables.json`), determinism checks (`B03`), version consistency (`A08`), and README usage/failure-path execution (`A04`).
- **Playbook v1.3 Governance & Documentation:** Embedded verbatim 39-theorem `#print axioms` proof block in `README.md` (with strict CI anti-drift check in `scripts/check_readme_axioms.py` banning `_native` / `sorryAx` / `Lean.ofReduceBool`), real run-generated figure PNG in `README.md` (`A05`), `docs/literature-search.md`, `docs/security-scan.md`, `docs/reviews/ten_pass_review.md`, EAR/ITAR 15 CFR 734.8 self-screen in `docs/threat-model.md`, and `.github/ISSUE_TEMPLATE/replication.yml`.

### Fixed
- **Pre-Registration Alignment & True-Null Control (`R1-001`):** Disclosed the `v1.0.0` drafting mismatch in `DEVIATIONS.md` / `ERRATA.md`, aligned `PREREGISTRATION.md` 1-to-1 with `scripts/run_preregistered_study.py` (SHA-256 locked, exact non-squares `(5,2)` and `(7,3)`), expanded to 10 seeds (`202601..202610`), added true-null negative control `H0_null`, added Monte Carlo power analysis, and exported raw per-seed CSV `data/preregistered_per_seed.csv`.
- **Statement-Fidelity Documentation Drift (`R1-007`):** Fixed `docs/statement-fidelity.md` to match the exact `r = s = (43,43,43,43), n = 6` witness proved in `NonVacuity.lean`.
- **Static Analysis & Strict Typing (`R1-008`):** Fixed all `mypy --strict` errors (including `eshkol_eval.py` mutable default closure argument `B006`) and all `ruff` lint warnings across `python/`, `reference/`, `scripts/`, `tests/`, `examples/`, and `paper/scripts/`.
- **Academic Tone Audit (`R1-006`):** Removed promotional terms (`breakthrough`, `shatters`) across manuscript, `README.md`, `CITATION.cff`, `lean/formalization.yaml`, `docs/`, and `llms*.txt`.

## [1.0.0] - 2026-11-26
### Added
- **Zero-Mathlib Lean 4.35.0 Formalization (`lean/`):** Complete machine-checked proofs across Pillars I–IV (`Pillar1_UniversalGap.lean`, `Pillar2_Rank7Fano.lean`, `Pillar3_Rank2Majorization.lean`, `Pillar4_QuditCubicMUB.lean`, `NonVacuity.lean`, `AdversarialTests.lean`, `VerifyAxioms.lean`, `Challenge.lean`, `Solution.lean`, `PalomarChallenge.lean`, `PalomarSolution.lean`, `comparator.json`, `palomar_comparator.json`, `formalization.yaml`), verified across 6 independent kernels with zero `sorry` in proofs, zero `native_decide`, and zero custom axioms.
- **Multi-Language Differential Verification Stack:** Strict ISO C11 (`native/c/`), C++20 (`native/cpp/`), x86-64 NASM (`native/asm/`), Zig 0.17.0 (`native/zig/`), `#![forbid(unsafe_code)]` Rust 1.94.1 (`native/rust/`), Eshkol AD (`eshkol/`), pinned Moonlab/QGTL/QRNG (`quantum/` + `third_party/`), and Python exact oracle + differential/property/metamorphic/mutation suite (`python/`, `tests/`, `scripts/`).
- **Publication-Grade AMS-LaTeX White Paper (`paper/`, `dist/`):** Tectonic-compiled manuscript (`0.00pt` overfulls, 0 warnings), reproducible vector PDF figures, and clean-room verified `dist/arxiv_submission.tar.gz`.
- **Interactive Blueprint & Observatory (`docs/site/`):** WCAG 2.2 AA GitHub Pages site with searchable Lean proof DAG and live interactive Nonlocal Magic & Two-Qudit Pareto explorer.
- **3-Cycle Hardening & Cryptographic Preservation:** Full audit trail (`HARDENING_LOG.md`, `INDEX.md`, `docs/reviews/`), `MANIFEST.sha256`, DigiCert RFC 3161 `.tsr`, OpenTimestamps `.ots`, and SLSA provenance CI.

### Fixed
- Named regression fixes recorded in `HARDENING_LOG.md` (`H-001`–`H-024`) and pinned by `tests/test_all.py` (`test_B07_regression_H002_*` through `test_B07_regression_H005_*` and `test_B06_eshkol_dos_guards` for `H-008`).
