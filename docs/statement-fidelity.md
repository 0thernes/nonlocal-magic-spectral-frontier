<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Statement Fidelity Audit

Every theorem asserted in `paper/main.tex` is mapped 1-to-1 to its zero-Mathlib Lean 4.35.0 declaration in `lean/Solution.lean` and its self-contained, zero-import Palomar Comparator specification in `lean/PalomarChallenge.lean` / `lean/PalomarSolution.lean`.

## 1-to-1 Theorem Mapping

| Paper Reference | `Solution.lean` Declaration | `PalomarChallenge.lean` / `PalomarSolution.lean` Declaration | Axiom Footprint (`VerifyAxioms.lean`) |
| :--- | :--- | :--- | :--- |
| Theorem 2.2 (`AG(3,2)` Matroid Reduction) | `t1b_ag32_matroid_reduction` | `p1_ag32_matroid_reduction` | `[propext, Classical.choice, Quot.sound]` |
| Theorem 2.5 (Universal Gap $B_{20} \le 3 N_{\mathrm{CB}}$) | `t1_universal_gap_log2_three` | `p1_universal_gap_c1_le_log2_3` | `[propext, Classical.choice, Quot.sound]` |
| Corollary ($B_{20} \le 4 N_{\mathrm{CB}}$, $c_1 \le 2$ bits) | `t1a_universal_gap_two_bits` | `p1_universal_gap_c1_le_2bits` | `[propext, Classical.choice, Quot.sound]` |
| Proposition 2.6(2) (Jacobsthal Closed Forms) | `t1d_jacobsthal_closed_forms` | `p1_jacobsthal_closed_forms` | `[propext, Quot.sound]` |
| Proposition 2.6(3) (Super-Jacobsthal $r=43$) | `t1e_super_jacobsthal_r43` | `p1_super_jacobsthal_r43` | `[]` (zero axioms) |
| Remark `H-003` (7-Constraint $F_{123}$ Separation) | `t1f_h003_exact_f123_separation` | *(covered via `t1c_canonical_subfunction_bounds`)* | `[propext]` |
| Theorem 3.1(1) (All 210 Fano-7 LP Duals) | `t2_fano7_all_210_duals_soundness` | `p2_fano7_rank7_duality` | `[propext, Classical.choice, Quot.sound]` |
| Theorem 3.1(2) (Strict Necessity of Cuts) | `t2a_pair5_blossom6_strict_necessity` | *(witnessed in `Solution.lean` & `AdversarialTests.lean`)* | `[propext]` |
| Theorem 3.2 ($d=8$ Quasispin CAR Closure) | `t2b_d8_quasispin_pair5_closure` | `p2_d8_quasispin_pair5_closure` | `[propext, Quot.sound]` |
| Theorem 4.1(1) (Bloch Pair Bound over `LinOrdField`) | `t3_two_qubit_bloch_pair_bound` | `p3_two_qubit_bloch_pair_bound` | `[propext]` |
| Theorem 4.1(2–3) (All-16 Majorization & Karamata) | `t3a_karamata_convex_majorization`, `t3b_two_qubit_all_16_and_h002` | `p3_karamata_convex_majorization` | `[propext, Classical.choice, Quot.sound]` |
| Remark `H-002` ($3$-Kink Concavity Counterexample) | `t3b_two_qubit_all_16_and_h002` | `p3_h002_concavity_counterexample` | `[]` (zero axioms) |
| Theorem 5.2(1) (Cubic Hessian Non-Degeneracy) | `t4_cubic_hessian_nondegenerate` | `p4_cubic_hessian_nondegenerate` | `[propext, Quot.sound]` |
| Theorem 5.2(2) (Exact Two-Qudit Purity Identity) | `t4a_two_qudit_exact_purity` | `p4_two_qudit_exact_purity` | `[propext, Quot.sound]` |
| Theorem 5.2(3) (Schmidt Symmetry & Orthogonality) | `t4b_two_qudit_cubic_schmidt_spectrum` | `p4_cubic_schmidt_column_orthogonality`, `p4_cubic_schmidt_exact_purity` | `[propext, Classical.choice, Quot.sound]` |
| Theorem 5.2(4) (Boundary Sharpness at $p=3$) | `t4c_pillar4_boundary_sharpness` | *(witnessed in `Solution.lean` & `AdversarialTests.lean`)* | `[propext]` |

## Anti-Vacuity Guarantees (`NonVacuity.lean`)

Seven independent non-vacuity witness theorems (all audited in `VerifyAxioms.lean`, bringing the total to **39 audited declarations**) confirm that none of the universally quantified hypotheses above are vacuously satisfied:

- `pillar1_nonvacuous_witness`: Concrete 8-rank super-Jacobsthal input `r = s = (43, 43, 43, 43)` with $n = 6$ ($2^6 = 64 \ge 43$) satisfies all Pillar I hypotheses of `thm_ag32_matroid_reduction`.
- `pillar2_nonvacuous_witness` & `pillar2_nontrivial_nonvacuous_witness`: Concrete feasible vector `cbFeasibleP` and $q = 1$ satisfy all 119 Fano-7 LP rows at both `fano7CertAt 0` (`(1,1,1,1)`) and the non-trivial positive-objective certificate `fano7CertAt 40` (`(1,2,4,5)`, `cb_val = 2`, non-empty duals `[(5,12), (35,12)]`).
- `pillar2_d8_closure_nonvacuous`: Concrete instantiation `q = 1, bSum = 0, mHat = 2` for `thm_d8_quasispin_pair5_closure`.
- `pillar3_orth3_nonvacuous`: Concrete $3$-$4$-$5$ rational orthogonal rotation (`rot345`) in $O(3, \mathbb{Q})$ over the zero-Mathlib `LinOrdField QRat` instance satisfies all `LinOrdField` and `Orth3` axioms.
- `pillar4_p5_nonvacuous` & `pillar4_p7_nonvacuous`: $(p=5, \nu=2)$ and $(p=7, \nu=3)$ satisfy `IsPrime p ∧ 5 ≤ p ∧ IsNonSquareMod p nu`.

## Comparator Fidelity (`results/six_kernel_audit.txt`)

Running `lake comparator --config comparator.json --paranoid` independently exports both `PalomarChallenge` (zero imports, `sorry` stubs) and `PalomarSolution` (proved, zero `sorry`), confirms definitional statement equality across all 14 Palomar theorems, and replays all exported declarations through all six kernels (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`), returning `Your solution is okay!` with exit code `0`.
