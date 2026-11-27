# Hardening Cycle 1 Audit Report (Structural, Build Standard & Consistency Sweep)

- **Date:** 2026-11-27
- **Scope:** Full-repository baseline pass across all 156 first-party files, `scripts/Audit-Repo.ps1` (Build Standard v1.2.0 90-item check), placeholder scan, affiliation/identity audit, CRLF/LF hygiene, and Lean axiom/token screening.
- **Methodology:** Automated full-tree inspection plus manual line-by-line review of all configuration, agent entry points, and metadata manifests.

## Findings Discovered & Resolved in Cycle 1

| ID | Class | Location | Finding | Resolution |
| :--- | :--- | :--- | :--- | :--- |
| `H-001` | `bug` | `native/asm/asm_driver.c` | Early WHT driver expected wrong reference constants for $E_\oplus(21), E_\oplus(43)$ | Verified exact recurrence `E_xor(21)=6585`, `E_xor(43)=56965`; NASM WHT bit-for-bit matched Python/Rust/C11/Zig |
| `H-002` | `hole` | Pillar III ($M \ge 2$) | Naive 3-kink Lorenz concavity envelope is insufficient for $M \ge 2$ blocks | Found explicit counterexample `[5,5,4,2,2,2]` ($14 > 13$ at $k=3$), formalized in `AdversarialTests.lean` & `PalomarChallenge.lean`, added regression `test_B07_regression_H002_*` |
| `H-003` | `bug` | Pillar I (`F123`) | Omitting the 7th constraint $w_1 \oplus w_2 \oplus w_3 < q_3$ yields unsound surrogate (`69` vs `65` at `(3,4,7)`) | Enforced exact 7-constraint `F123` (21-state minimal automaton, $K_{123}=21/10$), proved separation in Lean `t1f_h003_exact_f123_separation`, added regression `test_B07_regression_H003_*` |
| `H-004` | `hole` | Pillar I (dyadic boxes) | Closed `[l, u]` intervals risk overlap/boundary-gap holes on continuous dyadic scaling | Switched all trees to half-open `[l, u)` boxes and proved soundness in `checkTree2/3/4_sound`, added regression `test_B07_regression_H004_*` |
| `H-005` | `bug` | `native/c/magic_core.c`, `native/zig/` | Reversed `s` variable ordering gave `N_CB = 71,201` instead of canonical `71,227` (caught live by Rust/Python differential test) | Aligned all engines to canonical `{r0,r1,r2,s0,r3,s1,s2,s3}` ordering; 9/9 engines now match `71,227`, added regression `test_B07_regression_H005_*` |
| `H-006` | `bug` | `scripts/run_preregistered_study.py` | `wh_magic_2qudit` divided by $D^2 = p^4$ instead of $D = p^2$, shifting $M_2$ by $+2\ln p$ | Fixed denominator to `p**2` and added exact assertion `abs(m2_cubic - m2_exact) < 1e-12` (`err = 8.88e-16` at $p=5$, `4.44e-16` at $p=7$) |
| `H-007` | `blindspot` | `scripts/run_differential.py` | Looked for underscored `nonlocal_magic_verifier` instead of hyphenated `nonlocal-magic-verifier`, silently skipping Rust & Zig (`7/9` engines) | Fixed binary name, built Zig `ReleaseFast`, and added `--require-all` asserting all 9/9 engines execute and pass |
| `H-008` | `bug` | `python/nonlocal_magic/eshkol_eval.py` | Lexical closure captured static `depth = 0`, allowing recursive Eshkol programs to hit Python `RecursionError` before `EshkolSecurityError` (caught live by `test_B06_eshkol_dos_guards`) | Added live `self.call_depth` counter with `try/finally` decrement and strict `MAX_EXPR_DEPTH` enforcement; `test_B06_eshkol_dos_guards` passes |
| `H-009` | `conflict` | `paper/main.tex` | Listed legacy checker names (`tc`, `checker-lean`) instead of Lean 4.35.0's actual `--paranoid` kernels | Updated to exact six kernels verified live in `results/six_kernel_audit.txt`: `Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron` |
| `H-010` | `issue` | `CLAUDE.md` | Missing `@AGENTS.md` import directive flagged by `Audit-Repo.ps1` (`A32`) | Added `@AGENTS.md` directive at top of `CLAUDE.md` |
| `H-011` | `issue` | `.github/ISSUE_TEMPLATE/config.yml` | Template copy retained unexpanded owner/repo placeholders | Replaced with exact `0thernes/nonlocal-magic-spectral-frontier` URLs |
| `H-012` | `conflict` | `docs/adr/` | Duplicate `0001-*` and `0002-*` ADR filenames | Consolidated cleanly into `0001`, `0002`, and `0003-myhill-nerode-minimal-automata.md` |
| `H-013` | `issue` | 16 first-party files | Mixed CRLF line endings in `.lean` and config files | Normalized all first-party text/code files to LF (`\n`) |
| `H-014` | `conflict` | `lean/formalization.yaml` | Placeholder author `"Two-Qudit Magic Collaboration"` for `arXiv:2607.07197` | Verified exact authors via live arXiv API (`Marco Knipfer`, `Alexander Roman`, `Katia Matcheva`, `Konstantin T. Matchev`) and updated `formalization.yaml` & `paper/refs.bib` |
| `H-015` | `conflict` | `llms-full.txt`, `CITATION.cff` | Retained pre-hardening draft numbers (`3,219` leaves, `|Psi_cubic(p,2)>`, naive 3-kink reduction) | Rewrote both to match final verified Lean 4 (`K4 = 3`, `2,769` leaves, general non-square $\nu$, Finding `H-002` obstruction) |
| `H-016` | `issue` | `AGENTS.md`, `justfile` | `justfile` referenced nonexistent `scripts/build_native.py` and old `--verify-all` flag | Replaced `justfile` with exact verified commands + `sanitize:` and `reproduce:` targets; synced `AGENTS.md` |

## Cycle 1 Exit Status
All 16 findings above resolved and verified before advancing to Cycle 2.
