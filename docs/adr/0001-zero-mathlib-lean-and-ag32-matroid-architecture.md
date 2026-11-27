<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# ADR 0001: Zero-Mathlib Lean 4.35.0 & Exact AG(3,2) Matroid Reduction

- **Status:** Accepted (2026-11-26)
- **Author:** Alexander Stephen Donahue

## Context
Formalizing universal bounds on nonlocal stabilizer Rényi entropy (`arXiv:2609.13106v2`), Fano-7 LP duality, 2-qubit Pauli majorization, and finite-field cubic-trace Weyl–Heisenberg amplitudes (`arXiv:2607.07197v1`) requires both a minimal trusted computing base (compatible with all 6 independent Lean 4.35.0 paranoid proof kernels and Palomar Registry) and zero statement-fidelity drift.

## Decision
1. **Zero Mathlib dependency:** Pin `leanprover/lean4:v4.35.0` with `autoImplicit = false`, `module` headers on every file, zero `native_decide`, zero `sorry` in proof modules, and zero custom axioms (`VerifyAxioms.lean` asserts strict containment in `[propext, Classical.choice, Quot.sound]`).
2. **Exact $\mathrm{AG}(3,2)$ Matroid Reduction + Zero-Hole Dyadic Tree:** Rather than proving finite toy cases or using floating-point rounding, formalize the exact 56-basis matroid elimination from $(\mathbf{r}, \mathbf{s}) \in \mathbb{N}_+^8$ to $F_4(a_0, a_1, a_2, a_3)$, exact Super-Collapse gap tails ($e_j - e_{j-1} \ge D + 1$), and exact common-power-of-2 dyadic subdivision trees (with ZERO mid-tree gap collapse).
3. **Standalone Palomar Challenge & Comparator Parity:** Provide concise, human-readable `Challenge.lean` and `PalomarChallenge.lean` ($\le 1,000$ lines) checked by `lake comparator --paranoid` and a CI negative tamper-rejection test.

## Consequences
- Clean builds complete in seconds without downloading gigabytes of `.olean` caches.
- All 6 independent proof kernels (`lean`, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) replay every exported theorem independently.
