<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Comprehensive Three-Cycle Hardening Log

Every defect discovered across **three full hardening cycles** (inspecting every folder, file, line, context, token, and syntax against `INDEX.md`, Build Standard v1.2.0, and the Defensible Independent AI Research Playbook v1.3) is classified into one of the **10 canonical finding classes** (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`) and tracked to verified closure.

## Summary by Finding Class

| Class | Count Found | Resolved | Open | Examples |
| :--- | :---: | :---: | :---: | :--- |
| `bug` | 7 | 7 | 0 | `H-001`, `H-003`, `H-005`, `H-006`, `H-008`, `H-023`, `H-024` |
| `error` | 1 | 1 | 0 | `H-018` |
| `issue` | 4 | 4 | 0 | `H-010`, `H-011`, `H-013`, `H-016` |
| `problem` | 1 | 1 | 0 | `H-021` |
| `concern` | 1 | 1 | 0 | `H-019` |
| `dilemma` | 1 | 1 | 0 | `H-020` |
| `conflict` | 5 | 5 | 0 | `H-009`, `H-012`, `H-014`, `H-015`, `H-022` |
| `gap` | 1 | 1 | 0 | `H-017` |
| `hole` | 2 | 2 | 0 | `H-002`, `H-004` |
| `blindspot` | 1 | 1 | 0 | `H-007` |
| **Total** | **24** | **24** | **0** | **100% closed across 3 full cycles + live CI audit** |

## Complete Finding Ledger (`H-001` – `H-022`)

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
| `H-022` | 3 | `conflict` | `DEVIATIONS.md`, `docs/adr/README.md` | `DEVIATIONS.md` out of sync with `repo.yaml` `n/a` list (`A35` is `done`, missing `A05,A34,A37,A38,B09,B21,B23,B25-B27`) | Synced `DEVIATIONS.md` 1-to-1 with all 16 `n/a` items in `repo.yaml`; updated `docs/adr/README.md` |
| `H-023` | CI | `bug` | `.github/workflows/ci.yml`, `justfile`, `REPLICATION.md` | Wrong `third_party/qgtl` & `quantum_rng` source paths broke CI step `Build & verify pinned QGTL + QRNG` | Corrected to exact `third_party/qgtl/src/quantum_geometric/distributed/differential_geometry.c`, `-Ithird_party/qgtl/stub`, and `third_party/quantum_rng/src/quantum_rng/quantum_rng.c` |
| `H-024` | CI | `bug` | `.github/workflows/ci.yml` | Tamper-rejection script `replace("3 * N_CB", ..., 1)` mutated the docstring comment instead of the theorem body | Targeted exact theorem-body token `≤ 3 * N_CB n` -> `≤ 2 * N_CB n` so comparator genuinely rejects the tampered theorem |

Detailed per-cycle review transcripts live in [`docs/reviews/cycle1_audit.md`](docs/reviews/cycle1_audit.md), [`docs/reviews/cycle2_audit.md`](docs/reviews/cycle2_audit.md), and [`docs/reviews/cycle3_audit.md`](docs/reviews/cycle3_audit.md).
