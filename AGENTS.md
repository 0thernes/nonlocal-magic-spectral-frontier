<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# AGENTS.md — Canonical Agent Instructions

This repository (`nonlocal-magic-spectral-frontier`) implements and formally verifies four interconnected theorems in nonlocal stabilizer Rényi entropy (`arXiv:2609.13106v2`) and two-qudit maximal magic (`arXiv:2607.07197v1`).

## Non-Negotiable Rules (Build Standard for LLMs v1.2.0)

1. **Direct push to `main` (R1–R5):** Never add branch protection, pull-request templates, git hooks, commit signing, tag signing, or bot-PR configs (Dependabot, Renovate, CodeRabbit, Copilot). CI is strictly informational.
2. **Evidence before claims (R6–R8):** Every theorem, bound, runtime, and pass count in `README.md`, `CLAIMS.md`, and `paper/main.tex` must trace directly to a reproducible command output, Lean 4 kernel receipt, or committed certificate. Never fabricate citations, DOIs, or peer review.
3. **10 Finding Classes:** Classify every defect discovered during review or hardening into exactly one of: `bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`. Log it in `HARDENING_LOG.md` and add a named regression test for every fixed `bug`.
4. **Epistemic Tagging:** Always separate `[LEAN-6K]` (Lean 4.35.0 6-kernel verified), `[PAPER-PROOF]` (human-audited reduction in `paper/main.tex`), `[EXACT-COMP]` (exact integer/rational verification in Rust/C11/Zig/NASM/Python), `[NUMERICAL]` (floating-point / QGTL / Moonlab / Eshkol checks), and `[OPEN]` (conjectures).
5. **Identity & Licensing:** Author is `Alexander Stephen Donahue` (`Alexander S. Donahue`), ORCID `0009-0006-8168-9648`, affiliation `Independent Researcher, Spokane, WA, USA`. Code is `Apache-2.0`; manuscripts/docs/data are `CC-BY-4.0`; vendored `third_party/` libraries retain their original `MIT` licenses.

## Canonical Layout & Entry Points

- `lean/` — Zero-Mathlib Lean 4.35.0 formalization (`module` headers on every file, `autoImplicit = false`, 0 `sorry` in proofs, 0 `native_decide`, 0 custom axioms). Run: `cd lean && lake build --wfail && lake env lean VerifyAxioms.lean && lake env leanchecker --fresh Solution`.
- `native/c/` — Strict ISO C11 (`-Wall -Wextra -Wpedantic -Wconversion -Werror`) + ASan/UBSan + fuzz harness.
- `native/cpp/` — Strict C++20 exterior-algebra / quasispin / Pair-5-Blossom verifier.
- `native/asm/` — x86-64 NASM Walsh–Hadamard & XOR-quadruple kernels (Windows x64 & SysV ABIs).
- `native/zig/` — Zero-dependency Zig 0.17.0 exact certificate & Jacobsthal verifier.
- `native/rust/` — `#![forbid(unsafe_code)]` Rust 1.94.1 exhaustive sweeps, exact branch-and-bound certifier, and finite-field cubic verifier.
- `eshkol/` — Eshkol dual-number automatic differentiation modules on the bipartite Schmidt/magic manifold.
- `quantum/` + `third_party/` — Pinned Moonlab, QGTL, and quantum_rng (MIT) pure-state Pauli-spectrum and quantum geometric tensor simulators.
- `python/` + `tests/` + `scripts/` — Exact `fractions.Fraction` / `mpmath` oracle, 9-engine differential tests, mutation suite, citation checker, and pre-registered statistical analysis.
- `paper/` — AMS-LaTeX white paper compiled with Tectonic (`0.00pt` overfulls, 0 warnings).
- `docs/site/` — Interactive WCAG 2.2 AA Lean Blueprint DAG & Nonlocal Magic Observatory (GitHub Pages).

## Verification Commands

See `justfile` for one-word entry points (`just reproduce`, `just lean`, `just rust`, `just zig`, `just c`, `just sanitize`, `just test`, `just differential`, `just study`, `just paper`, `just blueprint`, `just audit`).
For full standard reference, see [docs/build-standard.md](docs/build-standard.md).
