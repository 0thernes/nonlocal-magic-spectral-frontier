<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Pre-Registration of Empirical & Numerical Hypotheses (`B32`)

**Date:** 2026-11-26 (frozen prior to running confirmatory multi-seed statistical scripts in `scripts/run_preregistered_study.py`).
**Author:** Alexander Stephen Donahue (ORCID `0009-0006-8168-9648`).

## Scope Distinction
- **Exact & Formal Claims (Pillars I–IV theorems):** Deterministic mathematical theorems proved in zero-Mathlib Lean 4.35.0 (`[LEAN-6K]`) or exact integer arithmetic (`[EXACT-COMP]`). These do not rely on statistical inference.
- **Confirmatory Numerical Hypotheses (Open Conjectural Extensions):** Statistical and adversarial checks testing the three explicitly open conjectural boundaries beyond our proved theorems.

## Pre-Registered Hypotheses & Stopping Rules

| ID | Hypothesis | Null / Falsification Criterion | Seeds & Sample Budget | Statistical Test & Correction |
|---|---|---|---|---|
| **H1** | Pair-5-Blossom operator inequality $\widehat{M}^{(5)} \preceq 2q\mathbb{1}_{\Lambda^5 R}$ holds at $d = 16$ ($n = 4$) across Haar-random $U(16)$ frames and adversarial optimization. | Any single feasible frame with $\lambda_{\max}(\widehat{M}^{(5)}/q) > 2 + 10^{-8}$. | 5 independent seeds (`20261126`..`20261130`), $N = 250$ Haar frames ($50$/seed) + 20 adversarial multi-start L-BFGS-B runs. | Exact binomial upper 95% Clopper–Pearson bound on violation rate + bootstrap 95% CI (10,000 resamples) on spectral margin $2 - \lambda_{\max}$ + Holm–Bonferroni across `{H1, H2, H3}`. |
| **H2** | Rank-2 Kink-2 Pauli majorization $\max_{|S|=D}\sum_S c_P^2 \le \frac{D}{2}(1 + \max(s^2, t^2))$ holds for $2+2$ qubits ($D = 16$) across Haar-random rank-2 states and adversarial Powell restarts. | Any single state with excess $> 10^{-8}$. | 5 independent seeds (`20261126`..`20261130`), $N = 500$ Haar states ($100$/seed) + 20 adversarial Powell runs across $\theta \in \{\pi/6, \pi/4, \pi/3, 0.35\pi\}$. | Paired exact sign/permutation test comparing CB vs. random local-unitary Pauli top-16 sums + bootstrap 95% CI (10,000 resamples) + Holm–Bonferroni. |
| **H3** | Finite-field cubic-trace states $|\Psi_{\mathrm{cubic}}(p, 2)\rangle$ ($p \in \{5, 7\}$) are strict local maxima of $M_2$ on $\mathbb{C}^p \otimes \mathbb{C}^p$ (zero ascent directions under tangent probes and perturbed L-BFGS-B). | Any state in a neighborhood of $|\Psi_{\mathrm{cubic}}(p, 2)\rangle$ with $M_2 > \ln(p^4/(2p^2-1)) + 10^{-8}$. | 5 independent seeds (`20261126`..`20261130`), $N = 300$ tangent perturbations per prime ($p = 5, 7$) + 15 perturbed L-BFGS-B restarts. | Exact paired permutation test ($M_2(\Psi_{\mathrm{cubic}}) - M_2(\Psi_{\mathrm{pert}})$) + bootstrap 95% CI (10,000 resamples) + Holm–Bonferroni ($\alpha_{\mathrm{FWER}} = 0.05$). |

## Deviation Policy
Any deviation from the sample sizes, seeds, or tests above will be recorded explicitly in `results/preregistered_study.json` and `ERRATA.md`.
