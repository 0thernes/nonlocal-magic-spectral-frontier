module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

import Solution
import PalomarSolution

/-!
# Strict Axiom Allowlist Audit (`VerifyAxioms.lean` — v2.0.0, 53 Exported Theorems)

Every exported theorem across `NonlocalMagic.Solution` (23 theorems), `NonlocalMagic.Palomar`
(20 self-contained Palomar Comparator theorems), and `NonlocalMagic.NonVacuity` (10 concrete
non-vacuity witnesses) MUST depend ONLY on a subset of the three standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]`.
Zero `sorryAx`, zero `Lean.ofReduceBool` / `native_decide`, zero custom axioms.
-/

#print axioms NonlocalMagic.Solution.t1_universal_gap_log2_seven_thirds
#print axioms NonlocalMagic.Solution.t1_universal_gap_log2_three
#print axioms NonlocalMagic.Solution.t1a_universal_gap_two_bits
#print axioms NonlocalMagic.Solution.t1b_ag32_matroid_reduction
#print axioms NonlocalMagic.Solution.t1c_canonical_subfunction_bounds
#print axioms NonlocalMagic.Solution.t1d_jacobsthal_closed_forms
#print axioms NonlocalMagic.Solution.t1e_super_jacobsthal_r43
#print axioms NonlocalMagic.Solution.t1f_h003_exact_f123_separation
#print axioms NonlocalMagic.Solution.t1g_exact_j1_decoupling_and_record_lb
#print axioms NonlocalMagic.Solution.t2_fano7_all_210_duals_soundness
#print axioms NonlocalMagic.Solution.t2a_pair5_blossom6_strict_necessity
#print axioms NonlocalMagic.Solution.t2b_d8_quasispin_pair5_closure
#print axioms NonlocalMagic.Solution.t2c_fano7_operator_reduction_and_d8_dichotomy
#print axioms NonlocalMagic.Solution.t3_two_qubit_bloch_pair_bound
#print axioms NonlocalMagic.Solution.t3a_karamata_convex_majorization
#print axioms NonlocalMagic.Solution.t3b_two_qubit_all_16_and_h002
#print axioms NonlocalMagic.Solution.t3c_multi_copy_kronecker_karamata
#print axioms NonlocalMagic.Solution.t4_cubic_hessian_nondegenerate
#print axioms NonlocalMagic.Solution.t4a_two_qudit_exact_purity
#print axioms NonlocalMagic.Solution.t4b_two_qudit_cubic_schmidt_spectrum
#print axioms NonlocalMagic.Solution.t4c_pillar4_boundary_sharpness
#print axioms NonlocalMagic.Solution.t4d_prime_power_cubic_and_stationarity
#print axioms NonlocalMagic.Solution.prove_all_four_pillars

#print axioms NonlocalMagic.Palomar.p1_universal_gap_c1_le_log2_7_3
#print axioms NonlocalMagic.Palomar.p1_universal_gap_c1_le_log2_3
#print axioms NonlocalMagic.Palomar.p1_universal_gap_c1_le_2bits
#print axioms NonlocalMagic.Palomar.p1_ag32_matroid_reduction
#print axioms NonlocalMagic.Palomar.p1_exact_j1_decoupling
#print axioms NonlocalMagic.Palomar.p1_jacobsthal_closed_forms
#print axioms NonlocalMagic.Palomar.p1_super_jacobsthal_r43
#print axioms NonlocalMagic.Palomar.p1_super_jacobsthal_r179844069
#print axioms NonlocalMagic.Palomar.p2_fano7_rank7_duality
#print axioms NonlocalMagic.Palomar.p2_d8_quasispin_pair5_closure
#print axioms NonlocalMagic.Palomar.p2_d8_quasispin_sign_dichotomy
#print axioms NonlocalMagic.Palomar.p3_two_qubit_bloch_pair_bound
#print axioms NonlocalMagic.Palomar.p3_karamata_convex_majorization
#print axioms NonlocalMagic.Palomar.p3_kronecker_karamata_majorization
#print axioms NonlocalMagic.Palomar.p3_h002_concavity_counterexample
#print axioms NonlocalMagic.Palomar.p4_cubic_hessian_nondegenerate
#print axioms NonlocalMagic.Palomar.p4_two_qudit_exact_purity
#print axioms NonlocalMagic.Palomar.p4_cubic_schmidt_column_orthogonality
#print axioms NonlocalMagic.Palomar.p4_cubic_schmidt_exact_purity
#print axioms NonlocalMagic.Palomar.p4_prime_power_dominance_and_stationarity

#print axioms NonlocalMagic.NonVacuity.pillar1_nonvacuous_witness
#print axioms NonlocalMagic.NonVacuity.pillar2_nonvacuous_witness
#print axioms NonlocalMagic.NonVacuity.pillar2_nontrivial_nonvacuous_witness
#print axioms NonlocalMagic.NonVacuity.pillar2_d8_closure_nonvacuous
#print axioms NonlocalMagic.NonVacuity.pillar2_operator_reduction_nonvacuous
#print axioms NonlocalMagic.NonVacuity.pillar3_orth3_nonvacuous
#print axioms NonlocalMagic.NonVacuity.pillar3_kronecker_nonvacuous
#print axioms NonlocalMagic.NonVacuity.pillar4_p5_nonvacuous
#print axioms NonlocalMagic.NonVacuity.pillar4_p7_nonvacuous
#print axioms NonlocalMagic.NonVacuity.pillar4_f25_nonvacuous
