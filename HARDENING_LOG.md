<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Comprehensive Multi-Cycle Hardening Log (`v1.0.0` + `v1.1.0` + `v2.0.0`)

Every defect discovered across **three full hardening cycles for `v1.0.0`** (`H-001`–`H-024`), **three full anti-gaming red-team hardening cycles for `v1.1.0`** (`R1-001`–`R3-001`), and the **`v2.0.0` four-pillar scientific-expansion & Palomar-integrity audit** (`V2-001`–`V2-008`) — auditing every folder, file, line, context, token, and syntax against `INDEX.md`, Build Standard v1.2.0, and Defensible Independent AI Research Playbook v1.3 — is classified across all **10 canonical finding classes** (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`) and tracked to verified closure.

## 2026-11-28 · Statement scope and negative-control repair

**Conflict.** The metadata attributed operator closure, state-level purity and a lower physical gap to algebraic targets. The metadata, claims and errata now give their exact scope. **Bug.** The CI mutation named nonexistent rank-vector arguments. The negative control now strengthens one coefficient in the real target, checks the diagnostic naming the changed theorem, and restores the source. The regression test checks the mutation against the actual challenge file.

## Summary by Finding Class (`v1.0.0` + `v1.1.0` + `v2.0.0` Combined)

| Class | `v1.0.0` | `v1.1.0` | `v2.0.0` | Total Found | Resolved | Open | Examples |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `bug` | 7 | 2 | 3 | 12 | 12 | 0 | `H-001`–`H-024`, `R2-003`, `R2-004`, `V2-002`, `V2-003`, `V2-008` |
| `error` | 1 | 2 | 1 | 4 | 4 | 0 | `H-018`, `R1-007`, `R2-002`, `V2-004` |
| `issue` | 4 | 4 | 2 | 10 | 10 | 0 | `H-010`–`H-016`, `R1-006`, `R1-008`, `V2-005`, `V2-006` |
| `problem` | 1 | 1 | 0 | 2 | 2 | 0 | `H-021`, `R3-001` |
| `concern` | 1 | 0 | 0 | 1 | 1 | 0 | `H-019` |
| `dilemma` | 1 | 0 | 0 | 1 | 1 | 0 | `H-020` |
| `conflict` | 5 | 1 | 1 | 7 | 7 | 0 | `H-009`–`H-022`, `R1-001`, `V2-001` |
| `gap` | 1 | 3 | 1 | 5 | 5 | 0 | `H-017`, `R1-005`, `R1-009`, `R1-010`, `V2-007` |
| `hole` | 2 | 3 | 0 | 5 | 5 | 0 | `H-002`, `H-004`, `R1-002`, `R1-003`, `R1-004` |
| `blindspot` | 1 | 0 | 0 | 1 | 1 | 0 | `H-007` |
| **Total** | **24** | **16** | **8** | **48** | **48** | **0** | **100% closed across all hardening cycles + live CI** |

## `v2.0.0` Four-Pillar Expansion & Palomar-Integrity Hardening Ledger (`V2-001` – `V2-008`)

| ID | Cycle | Class | Location | Defect Description | Verified Fix & Regression |
| :--- | :---: | :--- | :--- | :--- | :--- |
| `V2-001` | `v2.0` | `conflict` | `lean/formalization.yaml` | Four background `sources.authors` entries (`arXiv:2609.13106`, `arXiv:2607.07197`, Alltop 1980, Klappenecker–Rötteler 2004) accidentally listed the repo author instead of the true historical paper authors, and `main_results.axioms` drifted from live `#print axioms` | Corrected all four `sources.authors` entries to exact bibliographic authors from `paper/refs.bib` and matched every `main_results.axioms` list to live 53-theorem `VerifyAxioms.lean` output |
| `V2-002` | `v2.0` | `bug` | `scripts/check_readme_axioms.py` | Long Lean 4 theorem names (`t1g_exact_j1_decoupling_and_record_lb`, `t4d_prime_power_cubic_and_stationarity`) wrap `#print axioms` output across continuation lines, breaking single-line regex checks | Updated `_extract_axiom_lines` to merge indented continuation lines before axiom & README parity checks across all 53 declarations |
| `V2-003` | `v2.0` | `bug` | `scripts/emit_lean_universal.py`, `Pillar1_UniversalGap.lean` | Constant-folding mismatch on nested multiplication ratios (`5*(5*x) = 25*x`) under `K4 = 7/3` emitter | Rewrote ratio reduction steps using explicit `ac_rfl` + `omega`; verified `lake build --wfail` (0 warnings, 3,927 leaves) and 6-kernel Comparator acceptance |
| `V2-004` | `v2.0` | `error` | `lean/Challenge.lean`, `Solution.lean`, `PalomarChallenge.lean` | Record lower-bound ratio for `r = 179,844,069` initially differed in trailing digit between `Pillar1_Theory.lean` (`2299135466980 / 1000000000000`) and interface stubs | Aligned all challenge/solution interfaces to exact 13-digit ratio `2299135466980 * N4 < 1000000000000 * r^4` (`c1 >= 1.201091473356` bits, 0 axioms on Palomar) |
| `V2-005` | `v2.0` | `issue` | `lean/NonlocalMagic/Pillar1_Theory.lean`, `native/rust/src/main.rs` | Unused hypothesis `_hQ23` triggered Lean `--wfail`, and constant assertions in `verify_pillar4_f25()` triggered `clippy::eq_op` / `assertions_on_constants` | Fixed to 0 Lean warnings under `--wfail` and 0 Rust warnings under `cargo clippy --all-targets -- -D warnings` |
| `V2-006` | `v2.0` | `issue` | `paper/main.tex` | Escaped `\_` inside `\id{...}` (`\nolinkurl`) would render literal backslashes | Audited and stripped all `\_` inside `\id{...}`; verified clean Tectonic build with 0 warnings and `0.00pt` overfulls |
| `V2-007` | `v2.0` | `gap` | `lean/NonlocalMagic/NonVacuity.lean` | New `v2.0.0` universal theorems (`thm_fano7_operator_reduction`, `thm_multi_copy_kronecker_karamata`, `FinFieldCharGe5` / `F25`) required concrete anti-vacuity witnesses | Added 3 concrete witnesses (`pillar2_operator_reduction_nonvacuous`, `pillar3_kronecker_nonvacuous` with `powerConvex 3`, `pillar4_f25_nonvacuous`), bringing audited total to 53/53 |
| `V2-008` | `v2.0` | `bug` | `lean/NonlocalMagic/Pillar1_CertF4_K3_Part1/2.lean` | Stale `v1.1.0` `K4 = 3` certificate shards superseded by `Pillar1_CertF4_K7_3_Part1/2.lean` (`K4 = 7/3` implies `K4 = 3` directly by `omega`) | Removed dead `K3` certificate shards (while preserving `t1_universal_gap_log2_three` as a direct corollary) so zero dead Lean modules remain |

## `v1.1.0` Hostile Anti-Gaming Hardening Ledger (`R1-001` – `R2-005`)

| ID | Cycle | Class | Location | Defect Description | Verified Fix & Regression |
| :--- | :---: | :--- | :--- | :--- | :--- |
| `R1-001` | `v1.1` C1 | `conflict` | `PREREGISTRATION.md` vs `scripts/run_preregistered_study.py` | `v1.0.0` pre-registration draft specified unexecuted exploratory experiments, different seeds (`20261126..20261130`), and a typo writing $\nu=2$ for $p=7$ (where $2 \equiv 3^2 \pmod 7$ is a square) | Permanently disclosed in `DEVIATIONS.md` & `ERRATA.md`; aligned 1-to-1 with SHA-256 lock (`preregistration_sha256`), exact non-squares `(5,2)` & `(7,3)`, 10 seeds (`202601..202610`), true-null negative control `H0_null` (`p=0.8840`), Monte Carlo power (`1.0000`), and `data/preregistered_per_seed.csv` |
| `R1-002` | `v1.1` C1 | `hole` | `README.md`, `scripts/check_readme_axioms.py` | `README.md` lacked the verbatim `#print axioms` 5-second proof block (Playbook #4), and `check_readme_axioms.py` neither checked `README.md` nor banned Lean 4.29+ `_native` axioms | Embedded exact 39-theorem verbatim `#print axioms` block inside `<!-- AXIOMS:START --> ... <!-- AXIOMS:END -->` and enforced byte-for-byte parity + `_native` ban in CI |
| `R1-003` | `v1.1` C1 | `hole` | `tests/test_all.py` (`B10`) | Pseudo-property `random.Random` 200-iteration loop instead of real Hypothesis (`>= 1,000` cases per core module) | Replaced with genuine `@given` Hypothesis (`max_examples=1000, derandomize=True`) on BOTH `oracle.py` and `eshkol_eval.py` |
| `R1-004` | `v1.1` C1 | `hole` | `tests/test_all.py` (`B13`) | Static mathematical assertions instead of mutating production code | Implemented real in-memory source-code mutation runner injecting 8 surgical code mutations across `oracle.py` and `eshkol_eval.py` (**8/8 = 100% killed**, including catching an equivalent `AGL(3,2)` symmetry mutant!) |
| `R1-005` | `v1.1` C1 | `gap` | `reference/`, `scripts/run_differential.py` (`B11`, `B12`) | Missing naive brute-force reference oracle and missing 1,000-random-input cross-engine parity sweep | Created literal nested-loop `reference/naive_oracle.py` (`0/1,000` mismatches vs `oracle.py`), plus portable 1,000-case FNV-1a sweep (`8e2db2e22fee224a`) matching bit-for-bit across Python, Rust, C11, and Zig (`engines_executed == 9`) |
| `R1-006` | `v1.1` C1 | `issue` | `paper/main.tex`, `README.md`, `docs/`, `lean/` | Promotional hype words (`breakthrough`, `shatters`) violated Playbook §5.6 tone discipline | Purged globally across manuscript, docs, YAML, CFF, and Lean docstrings; verified `0` hype hits across 152 first-party files |
| `R1-007` | `v1.1` C1 | `error` | `docs/statement-fidelity.md`, `lean/NonlocalMagic/NonVacuity.lean` | Described `pillar1_nonvacuous_witness` with stale `(13,19,23,29)` instead of actual `r=s=(43,43,43,43), n=6`; `pillar2_nonvacuous_witness` only instantiated `cb_val = 0` | Corrected `docs/statement-fidelity.md` and added `pillar2_nontrivial_nonvacuous_witness` (`fano7CertAt 40`, `(1,2,4,5)`, `cb_val = 2`, non-empty duals), audited in `VerifyAxioms.lean` (39 theorems) |
| `R1-008` | `v1.1` C1 | `issue` | `python/`, `scripts/`, `tests/`, `paper/scripts/` | 56 real `ruff` findings (including `B006` mutable closure default in `eshkol_eval.py`) and 6 `mypy --strict` errors | Fixed all to **0 `ruff` errors** and **0 `mypy --strict` errors**; enforced in `justfile` and 3-OS CI `python-matrix` |
| `R1-009` | `v1.1` C1 | `gap` | `docs/`, `.github/`, `tests/` | Missing `docs/literature-search.md`, `docs/reviews/ten_pass_review.md`, `docs/security-scan.md`, EAR/ITAR self-screen, SWHID in `CITATION.cff`, `## [Unreleased]` in `CHANGELOG.md`, `tests/golden/core_observables.json`, `A08`/`B03`/`A04` tests, `A05` README PNG, `A02` CI badge, `B41` README table, `replication.yml`, `@./AGENTS.md` in `GEMINI.md` | Created and verified all artifacts; `Audit-Repo.ps1` = **100.0% (75/75), 32/32 core** |
| `R1-010` | `v1.1` C1 | `gap` | `native/c/cbmc_harness.c`, `.github/workflows/ci.yml` (`B25`, `B35`) | `B25` bounded model checking was `n/a`; no CI `bandit`/`cppcheck` or C++20 `-O0/-O3` parity check | Added live CBMC harness verifying `nm_u128`, `nm_f2_auto`, `nm_f3_auto`, `nm_b20` symbolically (`B25: done`), `cppcheck` (0 warnings), C++20 `-O0` vs `-O3` check, and report-only `bandit` in CI |
| `R2-001` | `v1.1` C2 | `issue` | `scripts/run_preregistered_study.py` | Python `csv.DictWriter` emitted CRLF (`\r\n`) by default into `data/preregistered_per_seed.csv` | Passed explicit `lineterminator="\n"` and `newline=""`; verified 0 CRLF across all 152 first-party files |
| `R2-002` | `v1.1` C2 | `error` | `paper/main.tex` | Bare `#` inside `\id{#print axioms}` and `\id{#![forbid(unsafe_code)]}` triggered TeX parameter error | Escaped via `\texttt{\#print axioms}` and `\texttt{\#![forbid(unsafe\_code)]}`; Tectonic compiles cleanly with **0 warnings, 0.00pt overfulls** |
| `R2-003` | `v1.1` C2 | `bug` | `.github/workflows/ci.yml` | C++20 `-O0` vs `-O3` CI assertion referenced `plucker_err` / `d16_probe_max` instead of actual JSON keys `d8_max_plucker_err` / `d16_probe_max_pair5` | Caught live during local `-O0`/`-O3` execution before pushing; fixed to exact JSON keys |
| `R2-004` | `v1.1` C2 | `bug` | `tests/test_all.py` (`test_B13_*`) | Initial Mutant 4 (`[4,5,6,7] -> [7,6,5,4]`) was an exact `AGL(3,2)` symmetry (`y -> y^u^v` equivalent mutant), and Mutant 8 used syntactically non-callable `(((1)))` | Replaced with non-symmetric `H-005` permutation (`[5,4,6,7]`), unique-minimum `b20_exact` witness `[100,1,5,2]`, and valid depth-80 expression `(+ 0 ... 1)`; verified **8/8 (100%) mutants killed** |
| `R2-005` | `v1.1` C2 | `issue` | `lean/Challenge.lean`, `Pillar1_Theory.lean`, `Pillar1_UniversalGap.lean`, `emit_lean_universal.py` | Hostile Cycle 2 scan caught 6 residual `Shatter`/`BREAKTHROUGH` tokens in Lean docstrings & emitter | Replaced with sober wording and re-verified `lake build --wfail`; hostile scan reports **0 hits** |
| `R3-001` | `v1.1` C3 CI | `problem` | `native/c/cbmc_harness.c`, `.github/workflows/ci.yml` | Monolithic `--unwind 66` + arbitrary 64×64-bit symbolic multiplier commutativity triggered SAT CNF OOM on Ubuntu CI runner | Split into 3 linear-SAT `--function` entrypoints (`cbmc_u128_arith`, `cbmc_pillar4_sound`, `cbmc_exor_and_b20`) with explicit timeouts, verifying all properties symbolically in seconds |

## `v1.0.0` Original Three-Cycle Hardening Ledger (`H-001` – `H-024`)

| ID | Cycle | Class | Location | Defect Description | Verified Fix & Regression |
| :--- | :---: | :--- | :--- | :--- | :--- |
| `H-001` | 1 | `bug` | `native/asm/asm_driver.c` | Expected stale $E_\oplus(21), E_\oplus(43)$ values against WHT output | Verified exact recurrence `6585`, `56965`; 100% parity across Lean/Python/Rust/C11/Zig/NASM |
| `H-002` | 1 | `hole` | Pillar III ($M \ge 2$) | 3-kink concavity envelope fails for $M \ge 2$ blocks | Proved counterexample `[5,5,4,2,2,2]` ($14 > 13$ at $k=3$) in Lean (`p3_h002_concavity_counterexample`) + `test_B07_regression_H002_*` |
| `H-003` | 1 | `bug` | Pillar I (`F123`) | Missing 7th constraint $w_1\oplus w_2\oplus w_3 < q_3$ gave `69` vs exact `65` at `(3,4,7)` | Enforced exact 7-constraint 21-state minimal automaton (`K123=21/10`), Lean `t1f_h003_exact_f123_separation` + `test_B07_regression_H003_*` |
| `H-004` | 1 | `hole` | Pillar I (dyadic boxes) | Closed `[l, u]` boxes risk overlap/gap holes under scaling | Proved half-open `[l, u)` box soundness in `checkTree2/3/4_sound` + `test_B07_regression_H004_*` |
| `H-005` | 1 | `bug` | `native/c/magic_core.c`, `native/zig/` | Reversed `s` variable ordering gave `N_CB = 71,201` vs canonical `71,227` | Fixed to canonical `{r0,r1,r2,s0,r3,s1,s2,s3}` ordering; 9/9 engines match `71,227` + `test_B07_regression_H005_*` |
| `H-006` | 1 | `bug` | `scripts/run_preregistered_study.py` | `wh_magic_2qudit` divided by $D^2=p^4$ instead of $D=p^2$ | Fixed to `p**2` + strict `abs(m2_cubic - m2_exact) < 1e-12` assertion (`err <= 8.88e-16`) |
| `H-007` | 1 | `blindspot` | `scripts/run_differential.py` | Underscore binary typo silently skipped Rust & Zig (`7/9` engines) | Fixed hyphenated `nonlocal-magic-verifier`, built Zig release, added `--require-all` gate (9/9 engines) |
| `H-008` | 1 | `bug` | `python/nonlocal_magic/eshkol_eval.py` | Lexical closure captured static `depth = 0`, hitting Python `RecursionError` | Added live `self.call_depth` counter with `try/finally` guard; `test_B06_eshkol_dos_guards` passes |
| `H-009` | 1 | `conflict` | `paper/main.tex` | Listed legacy checker names instead of Lean 4.35.0 `--paranoid` kernels | Updated to exact 6 live-verified kernels (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) |
| `H-010` | 1 | `issue` | `CLAUDE.md` | Missing `@AGENTS.md` directive required by Build Standard `A32` | Added `@AGENTS.md` import directive |
| `H-011` | 1 | `issue` | `.github/ISSUE_TEMPLATE/config.yml` | Retained unexpanded owner/repo template placeholders | Replaced with exact `0thernes/nonlocal-magic-spectral-frontier` URLs |
| `H-012` | 1 | `conflict` | `docs/adr/` | Duplicate `0001-*` and `0002-*` ADR filenames | Consolidated cleanly into `0001`, `0002`, `0003` and updated `docs/adr/README.md` |
| `H-013` | 1 | `issue` | 16 first-party files | Mixed CRLF line endings | Normalized all first-party text/code files to LF (`\n`) |
| `H-014` | 1 | `conflict` | `lean/formalization.yaml` | Placeholder author `"Two-Qudit Magic Collaboration"` for `arXiv:2607.07197` | Verified exact authors via live arXiv API (`Knipfer, Roman, Matcheva, Matchev`) |
| `H-015` | 1 | `conflict` | `llms-full.txt`, `CITATION.cff` | Stale pre-hardening numbers (`3,219` leaves, `nu=2` for all primes) | Rewrote both to match verified `K4=3` (`2,769` leaves), general non-square $\nu$, and `H-002` |
| `H-016` | 1 | `issue` | `justfile`, `AGENTS.md` | Referenced nonexistent `build_native.py` and old `--verify-all` flag | Rewrote `justfile` with exact verified commands + `sanitize:` and `reproduce:` targets |
| `H-017` | 2 | `gap` | `lean/NonlocalMagic/Pillar1_CertF4_K4.lean` | Orphaned unreferenced legacy `K4 = 4` certificate module | Removed dead file; re-verified `lake build --wfail` clean |
| `H-018` | 2 | `error` | `scripts/build_blueprint.py` | Python 3.10+ `Path.write_text(..., newline="\n")` failed on Python 3.9 | Switched to `Path.open("w", encoding="utf-8", newline="\n")` |
| `H-019` | 2 | `concern` | `paper/main.tex`, `paper/refs.bib` | 6 BibTeX warnings + 4 overfull `\hbox` lines (`5.68pt`–`34.85pt`) | Converted preprints to `@misc`, added `\nolinkurl`/`\leavevmode`/ragged tables -> **0 warnings, 0.00pt overfulls** |
| `H-020` | 2 | `dilemma` | `lean/lakefile.toml` vs `PalomarChallenge.lean` | `lake check --paranoid` bans `sorry` in `defaultTargets` while Comparator needs `sorry` challenge | Kept `PalomarChallenge` outside `defaultTargets` as explicit `[[lean_lib]]` |
| `H-021` | 2 | `problem` | `paper/scripts/generate_figures.py` | Matplotlib mathtext rejected `\le`/`\ge` | Replaced with `\leq`/`\geq`; all 4 vector PDF figures generated cleanly |
| `H-022` | 3 | `conflict` | `DEVIATIONS.md`, `docs/adr/README.md` | `DEVIATIONS.md` out of sync with `repo.yaml` `n/a` list | Synced `DEVIATIONS.md` 1-to-1 with `repo.yaml` |
| `H-023` | CI | `bug` | `.github/workflows/ci.yml`, `justfile`, `REPLICATION.md` | Wrong `third_party/qgtl` & `quantum_rng` source paths broke CI step | Corrected to exact `third_party/qgtl/src/quantum_geometric/distributed/differential_geometry.c`, `-Ithird_party/qgtl/stub`, and `third_party/quantum_rng/src/quantum_rng/quantum_rng.c` |
| `H-024` | CI | `bug` | `.github/workflows/ci.yml` | Tamper-rejection script mutated docstring comment instead of theorem body | Targeted exact theorem-body token `≤ 3 * N_CB n` -> `≤ 2 * N_CB n` so comparator rejects tampered theorem |

Detailed per-cycle review transcripts live in [`docs/reviews/`](docs/reviews/) (`cycle1_audit.md`–`cycle3_audit.md`, `cycle2_v11_audit.md`, `cycle3_v11_audit.md`, and `ten_pass_review.md`).
