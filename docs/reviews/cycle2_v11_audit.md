<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# `v1.1.0` Hardening Cycle 1 & Cycle 2 Audit Transcript

**Date:** 2026-11-27
**Standards Audited Against:** Build Standard for LLMs `v1.2.0` (90 items, Hard Rules R1–R8, 10 finding classes) & Defensible Independent AI Research Playbook `v1.3` (43-item Gold Standard Checklist, 10-Pass Review, Palomar Registry rules).

## Cycle 1 Anti-Gaming Findings & Resolutions (`R1-001` – `R1-010`)
1. **`R1-001` (`conflict`, CRITICAL):** Caught `v1.0.0` `PREREGISTRATION.md` mismatch vs `scripts/run_preregistered_study.py` + `p=7, nu=2` quadratic-residue typo. Permanently disclosed in `DEVIATIONS.md` & `ERRATA.md`; aligned 1-to-1 with embedded `preregistration_sha256`, 10 seeds (`202601..202610`), true-null negative control `H0_null` (`mean=+0.000315`, CI `[-0.003944, +0.004524]`, `p=0.8840`), Monte Carlo power (`1.0000`), and raw `data/preregistered_per_seed.csv`.
2. **`R1-002` (`hole`):** Embedded verbatim 39-theorem `#print axioms` block in `README.md` (`<!-- AXIOMS:START --> ... <!-- AXIOMS:END -->`) and enforced exact byte-for-byte parity + `_native` ban in `scripts/check_readme_axioms.py`.
3. **`R1-003` (`hole`):** Replaced 200-case `random.Random` loop with real Hypothesis `@given(..., max_examples=1000)` on BOTH `oracle.py` and `eshkol_eval.py`.
4. **`R1-004` (`hole`):** Replaced static assertions with an 8-mutant source-code mutation suite mutating `oracle.py` and `eshkol_eval.py` (**8/8 = 100% killed**).
5. **`R1-005` (`gap`):** Created literal brute-force `reference/naive_oracle.py` (`0/1,000` mismatches vs `oracle.py`) and 1,000-random-case cross-language FNV-1a parity sweep (`8e2db2e22fee224a`) matching bit-for-bit across Python, Rust, ISO C11, and Zig (`9/9` engines).
6. **`R1-006` (`issue`):** Purged promotional hype terms (`breakthrough`, `shatters`) across all manuscript, docs, YAML, CFF, and Lean docstrings.
7. **`R1-007` (`error`):** Fixed stale `pillar1_nonvacuous_witness` description in `docs/statement-fidelity.md` (`r=s=(43,43,43,43), n=6`) and added strictly positive-objective `pillar2_nontrivial_nonvacuous_witness` (`fano7CertAt 40`, `cb_val = 2`, non-empty duals), audited in `VerifyAxioms.lean` (39/39 theorems).
8. **`R1-008` (`issue`):** Cleared all 56 real `ruff` lint findings (including `B006` mutable closure default) and all 6 `mypy --strict` errors to **0 errors / 0 warnings**; enforced in CI.
9. **`R1-009` (`gap`):** Authored `docs/literature-search.md`, `docs/reviews/ten_pass_review.md`, `docs/security-scan.md`, EAR/ITAR 15 CFR 734.8 self-screen (`docs/threat-model.md`), `tests/golden/core_observables.json`, `.github/ISSUE_TEMPLATE/replication.yml`, `A05` run-generated README figure PNG, `A02` live CI badge, `B41` README limitations table, `A04`/`A08`/`B03` tests, and `@./AGENTS.md` in `GEMINI.md`.
10. **`R1-010` (`gap`):** Built live CBMC bounded model checking harness `native/c/cbmc_harness.c` (`B25: done`), `cppcheck` (0 warnings across 6 C/C++ files), C++20 `-O0` vs `-O3` numerical stability check (bit-identical), and report-only `bandit` in CI.

## Cycle 2 Hostile Audit Findings & Resolutions (`R2-001` – `R2-005`)
1. **`R2-001` (`issue`):** `csv.DictWriter` emitted CRLF into `data/preregistered_per_seed.csv` -> fixed with `lineterminator="\n"`.
2. **`R2-002` (`error`):** Bare `#` in `\id{...}` macro arguments in `paper/main.tex` -> escaped via `\texttt{\#...}`; Tectonic built `312.96 KiB` PDF with **0 warnings, 0.00pt overfulls** and clean-room arXiv tarball compiled cleanly.
3. **`R2-003` (`bug`):** Caught mismatched C++20 JSON key names in `.github/workflows/ci.yml` (`d8_max_plucker_err` / `d16_probe_max_pair5`) before push.
4. **`R2-004` (`bug`):** Real mutation suite caught an equivalent `AGL(3,2)` symmetry mutant (`[7,6,5,4]`) -> tightened to non-symmetric `H-005` permutation (`[5,4,6,7]`) and valid depth-80 expression -> **20/20 pytest PASS (8/8 mutants killed)**.
5. **`R2-005` (`issue`):** Hostile full-tree regex audit caught 6 residual `Shatter`/`BREAKTHROUGH` tokens in Lean docstrings & `emit_lean_universal.py` -> purged and rebuilt cleanly.

## Cycle 2 Exit Verdict
- `ruff`: **0 errors** | `mypy --strict`: **0 errors** | `cppcheck`: **0 warnings** | `pytest`: **20/20 PASS** | `check_readme_axioms.py`: **39/39 verbatim PASS** | `check_citations.py --live`: **14 keys, 3 URLs HTTP-200, 10 Crossref DOIs non-retracted** | Tectonic PDF + clean-room arXiv tarball: **0 warnings, 0.00pt overfulls** | `Audit-Repo.ps1`: **100.0% (75/75), 32/32 core** | Hostile scan across 152 first-party files: **0 CRLF, 0 hype words, 0 stale numbers, 0 broken links**.
