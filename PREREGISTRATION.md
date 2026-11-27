<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Pre-Registration of Empirical & Statistical Validation Study (`B32`)

- **Protocol Version:** `v1.1.0` (2026-11-27; supersedes the unexecuted `v1.0.0` draft — see [Amendment & Deviation Log](#amendment--deviation-log) and [`DEVIATIONS.md`](DEVIATIONS.md))
- **Author:** Alexander Stephen Donahue (ORCID `0009-0006-8168-9648`)
- **Execution Script:** [`scripts/run_preregistered_study.py`](scripts/run_preregistered_study.py)
- **Raw Output Artifacts:** `results/preregistered_study.json` (with embedded SHA-256 of this document and hardware/toolchain metadata) and `data/preregistered_per_seed.csv` (raw per-seed rows, `B28`)

## Scope Distinction

1. **Exact & Formal Theorems (Pillars I–IV):** Deterministic mathematical theorems proved in zero-Mathlib Lean 4.35.0 (`[LEAN-6K]`) or exact integer arithmetic (`[EXACT-COMP]`). These theorems do **not** depend on statistical inference.
2. **Empirical Validation Study (This Protocol):** Multi-seed seeded Monte Carlo study quantifying empirical effect sizes, violation-rate upper bounds, true-null negative control calibration, and comparative performance against Haar-random ensembles across 10 independent seeds (`202601` through `202610`).

## Pre-Registered Hypotheses, Controls & Stopping Rules

Family-wise Type I error rate is fixed at $\alpha_{\mathrm{FWER}} = 0.05$ across the four primary confirmatory tests `{H1, H2, H3_p5, H3_p7}` using Holm–Bonferroni step-down correction. The negative control `H0_null` is tested separately at nominal $\alpha = 0.05$ to verify the permutation test does **not** falsely reject a true null.

| ID | Role | Exact Operational Hypothesis | Falsification / Failure Criterion | Seeds & Sample Budget | Test, CI & Correction |
|---|---|---|---|---|---|
| **`H0_null`** | **True-Null Negative Control** | Difference in two-qudit stabilizer Rényi-2 entropy $M_2(A) - M_2(B)$ between two independent identically distributed Haar-random $p=5$ ensembles has zero mean ($\Delta = 0$). | Two-sided paired sign-flip permutation $p < 0.01$ (would signal broken test calibration or RNG leak). | 10 seeds (`202601..202610`), $N = 100$ independent pairs/seed ($1{,}000$ total pairs). | Paired sign-flip permutation ($B = 10{,}000$, Phipson–Smyth $(b+1)/(B+1)$) + bootstrap 95% CI (must straddle $0$). |
| **`H1`** | **Confirmatory (Pillar I)** | For random 8-rank vectors $(r, s) \in [1, 256]^8$, the exact ratio $B_{20}(r,s)/N_{\mathrm{CB}}(r,s)$ exhibits $0$ violations above $3$ and $0$ violations above $2.5$, and achieves a strictly tighter margin than Sierant's $16\times$ bound ($\mathbb{E}[16 - B_{20}/N_{\mathrm{CB}}] > 0$). | Any single trial with $B_{20} > 3 N_{\mathrm{CB}}$ or $2 B_{20} > 5 N_{\mathrm{CB}}$, or Holm-adjusted $p \ge 0.05$. | 10 seeds (`202601..202610`), $1{,}000$ trials/seed ($N = 10{,}000$ total trials). | Exact Clopper–Pearson 95% upper bound on violation probability ($1 - 0.05^{1/10000} \approx 2.995 \times 10^{-4}$), 10,000-resample bootstrap 95% CI, paired sign-flip test + Holm–Bonferroni. |
| **`H2`** | **Confirmatory (Pillar III)** | For Haar-random local $SO(3) \times SO(3)$ rotations of $1+1$-qubit Schmidt-rank-2 states ($\theta \sim \mathrm{Unif}(0.05, \pi/2 - 0.05)$), all 16 Lorenz partial sums satisfy $\max_k (S_k - S_k^{\mathrm{CB}}) \le 10^{-12}$, and $M_\alpha(|\psi\rangle) - M_\alpha(\mathrm{CB}) > 0$ for $\alpha \in \{2, 3, 4\}$. | Any trial with Lorenz excess $> 10^{-12}$ or negative $M_\alpha$ excess $< -10^{-12}$, or Holm-adjusted $p \ge 0.05$. | 10 seeds (`202601..202610`), $500$ trials/seed ($N = 5{,}000$ total trials). | Clopper–Pearson 95% upper bound ($1 - 0.05^{1/5000} \approx 5.99 \times 10^{-4}$), bootstrap 95% CI, paired sign-flip test on $M_2$ excess + Holm–Bonferroni. |
| **`H3_p5` & `H3_p7`** | **Confirmatory (Pillar IV)** | Explicit cubic-trace states $|\Psi_{\mathrm{cubic}}(p, \nu)\rangle$ with exact quadratic non-residues $(p,\nu) \in \{(5, 2), (7, 3)\}$ match the exact analytical value $M_2 = \ln(p^4/(2p^2-1))$ to $< 10^{-12}$ and strictly exceed Haar-random two-qudit states in $\mathbb{C}^p \otimes \mathbb{C}^p$. | Exact analytic error $\ge 10^{-12}$, any Haar sample exceeding $M_2(|\Psi_{\mathrm{cubic}}\rangle)$, or Holm-adjusted $p \ge 0.05$. | 10 seeds (`202601..202610`), $100$ Haar draws/seed per prime ($N = 1{,}000$ draws for $p=5$, $N = 1{,}000$ draws for $p=7$). | Paired sign-flip permutation test ($M_2^{\mathrm{cubic}} - M_2^{\mathrm{Haar}}$), bootstrap 95% CI (10,000 resamples), Holm–Bonferroni. |

## Statistical Power Justification (Pre-Run)

At $N = 1{,}000$ (smallest primary arm, `H3_p5` and `H3_p7`) and conservative Bonferroni threshold $\alpha/4 = 0.0125$, a two-sided paired test achieves $> 99.9\%$ statistical power for any standardized effect size $d \ge 0.20$ (exact power is verified numerically via Monte Carlo in `scripts/run_preregistered_study.py`). The `H1` sample size $N = 10{,}000$ provides an exact one-sided 95% Clopper–Pearson upper bound of $p_{\text{viol}} < 3.0 \times 10^{-4}$ given zero observed violations.

## Amendment & Deviation Log

- **`v1.0.0 -> v1.1.0` (2026-11-27, caught in hostile Cycle 1 audit `R1-001`):** The initial `v1.0.0` draft of `PREREGISTRATION.md` described different exploratory experiments (with seeds `20261126..20261130`) than what `scripts/run_preregistered_study.py` actually ran (seeds `202601..202605`), and contained a typo writing $|\Psi_{\mathrm{cubic}}(p, 2)\rangle$ for $p = 7$ (where $2 \equiv 3^2 \pmod 7$ is a quadratic **residue**, not a non-square; the correct non-square used in Lean and Python is $\nu = 3$). Rather than silently rewriting history, this `v1.0.0` drafting mismatch is permanently disclosed here and in [`DEVIATIONS.md`](DEVIATIONS.md) / [`ERRATA.md`](ERRATA.md), and `v1.1.0` aligns `PREREGISTRATION.md` and `scripts/run_preregistered_study.py` 1-to-1 with an embedded SHA-256 lock (`preregistration_sha256`), 10 independent seeds, a true-null negative control `H0_null`, Monte Carlo power verification, and per-seed raw CSV export.
