<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Changelog

All notable changes to `nonlocal-magic-spectral-frontier` are documented here following [Keep a Changelog](https://keepachangelog.com/en/1.1.0/) and Semantic Versioning (`VERSION`).

## [1.0.0] - 2026-11-26
### Added
- **Zero-Mathlib Lean 4.35.0 Formalization (`lean/`):** Complete machine-checked proofs across Pillars I–IV (`Pillar1_UniversalGap.lean`, `Pillar2_Rank7Fano.lean`, `Pillar3_Rank2Majorization.lean`, `Pillar4_QuditCubicMUB.lean`, `NonVacuity.lean`, `AdversarialTests.lean`, `VerifyAxioms.lean`, `Challenge.lean`, `Solution.lean`, `PalomarChallenge.lean`, `PalomarSolution.lean`, `comparator.json`, `palomar_comparator.json`, `formalization.yaml`), verified across 6 independent kernels with zero `sorry` in proofs, zero `native_decide`, and zero custom axioms.
- **Multi-Language Differential Verification Stack:** Strict ISO C11 (`native/c/`), C++20 (`native/cpp/`), x86-64 NASM (`native/asm/`), Zig 0.17.0 (`native/zig/`), `#![forbid(unsafe_code)]` Rust 1.94.1 (`native/rust/`), Eshkol AD (`eshkol/`), pinned Moonlab/QGTL/QRNG (`quantum/` + `third_party/`), and Python exact oracle + differential/property/metamorphic/mutation suite (`python/`, `tests/`, `scripts/`).
- **Publication-Grade AMS-LaTeX White Paper (`paper/`, `dist/`):** Tectonic-compiled manuscript (`0.00pt` overfulls, 0 warnings), reproducible vector PDF figures, and clean-room verified `dist/arxiv_submission.tar.gz`.
- **Interactive Blueprint & Observatory (`docs/site/`):** WCAG 2.2 AA GitHub Pages site with searchable Lean proof DAG and live interactive Nonlocal Magic & Two-Qudit Pareto explorer.
- **3-Cycle Hardening & Cryptographic Preservation:** Full audit trail (`HARDENING_LOG.md`, `INDEX.md`, `docs/reviews/`), `MANIFEST.sha256`, DigiCert RFC 3161 `.tsr`, OpenTimestamps `.ots`, and SLSA provenance CI.
