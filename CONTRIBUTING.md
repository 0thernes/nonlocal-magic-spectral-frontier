<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Contributing

Contributions, independent replications, bug reports, and mathematical critiques are welcome.

## Workflow & Standards
- This repository follows the **Build Standard for LLMs v1.2.0** (see [docs/build-standard.md](docs/build-standard.md)) and the **Defensible Independent AI Research Playbook v1.3**.
- Changes are committed directly to `main`; CI runs automatically and reports results without blocking pushes.
- Every finding reported or fixed must be classified under one of the 10 finding classes (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`) and recorded in `HARDENING_LOG.md`.
- Every fixed `bug` must include a named regression test.

## Formal Proof Rules
- Lean 4 toolchain is pinned to `leanprover/lean4:v4.35.0` with **zero Mathlib dependencies** (`autoImplicit = false`).
- Every `.lean` file must start with `module`, compile cleanly under `lake build --wfail`, and introduce zero `sorry` (outside explicit challenge stub files), zero `admit`, zero `native_decide`, and zero custom axioms (`VerifyAxioms.lean` audits strict membership in `[propext, Classical.choice, Quot.sound]`).

## Licensing of Contributions
By contributing code you agree to license it under **Apache-2.0** (`LICENSE`). By contributing documentation, manuscript text, figures, or datasets you agree to license them under **CC-BY-4.0** (`LICENSE-DOCS`).
