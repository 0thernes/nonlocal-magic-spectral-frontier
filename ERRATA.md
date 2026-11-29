<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Errata

This file records every post-publication or pre-release correction, scope adjustment, or withdrawal transparently.

## Scope of the verified statements

The Lean inequality bounds the integer rank functional B20 relative to the XOR count N_CB. Both are unnormalized. In Sierant’s operator comparison the common factor 1/d² cancels. Nonnegative Schmidt-weight sums and a logarithm give an upper estimate for the physical entropy gap. A large value of B20/N_CB supplies a lower witness for this auxiliary ratio alone. The tight interval near 1.2011 bits describes the logarithm of the best rank-bound factor. [Physical normalization, Eqs. 83–87](https://arxiv.org/html/2609.13106v2) · [Definitions and inequalities](lean/PalomarChallenge.lean)

At d = 8 the checked implication assumes both the scalar commutator relation and bSum = 0, and deduces mHat = 2q. A CAR operator identity on the exterior power requires the separate operator argument. The cubic-trace targets prove Hessian congruences, multiplicity identities and a dominance inequality. Obtaining a physical purity or Schmidt spectrum uses the complex character-sum argument. The target called stationarity checks scalar arithmetic. A vanishing projective gradient requires a differential argument. Global optimality remains open. [Compared statements](lean/PalomarChallenge.lean) · [Proof implementations](lean/PalomarSolution.lean)

## Previous corrections

- **2026-11-27 (`v1.0.0 -> v1.1.0` hardening release):**
  1. **Pre-registration alignment (`R1-001`):** Disclosed and corrected a `v1.0.0` drafting mismatch between `PREREGISTRATION.md` (which had described unexecuted exploratory hypotheses with seeds `20261126..20261130` and a typo writing $\nu=2$ for $p=7$) and `scripts/run_preregistered_study.py` (which correctly used non-squares $(5,2)$ and $(7,3)$ on seeds `202601..202605`). Upgraded to `v1.1.0` with 1-to-1 SHA-256-locked alignment, 10 seeds (`202601..202610`), true-null negative control `H0_null`, power analysis, and `data/preregistered_per_seed.csv`.
  2. **Statement-fidelity documentation typo (`R1-007`):** Corrected `docs/statement-fidelity.md` where `pillar1_nonvacuous_witness` was described with `r=(13,19,23,29), s=(17,21,27,31), n=5`; the actual Lean theorem in `NonVacuity.lean` instantiates `r = s = (43,43,43,43), n = 6`. Also added `pillar2_nontrivial_nonvacuous_witness` (`fano7CertAt 40`, `cb_val = 2`, non-empty duals), raising the audited Lean suite to 39 declarations.
  3. **Tone & verification hardening (`R1-002`–`R1-010`):** Removed promotional wording (`breakthrough`, `shatters`), pasted verbatim `#print axioms` into `README.md` with CI anti-drift verification, replaced pseudo-property/static-mutation checks with genuine 1,000-case Hypothesis tests, an 8-mutant source-code mutation suite, a brute-force `reference/naive_oracle.py`, a 1,000-case cross-language FNV-1a parity sweep across Python/Rust/C11/Zig, and a live CBMC bounded model checking harness (`native/c/cbmc_harness.c`).
- **2026-11-26 (Pre-release `v1.0.0` audit):**
  - Removed mid-tree gap collapse in Pillar I branch-and-bound (`H-001`) in favor of a strictly zero-hole root Super-Collapse tail theorem combined with exact common-power-of-2 scaling.
  - Confirmed explicitly that the Pair-5-Blossom operator bound ($\widehat{M}^{(5)} \preceq 2q\mathbb{1}$) is proved unconditionally at $d = 8$ ($3+3$ qubits) via the fermionic quasispin CAR identity, while $n \ge 4$ ($d \ge 16$) remains `[OPEN]`.
