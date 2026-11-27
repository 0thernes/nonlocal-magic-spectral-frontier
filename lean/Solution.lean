-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

public import NonlocalMagic
public import Challenge

/-!
# Formal Solution Proofs (`Solution.lean`)

Zero-`sorry`, zero-Mathlib kernel-checked proofs of every specification in `Challenge.lean`.
-/

namespace NonlocalMagic.Solution

open NonlocalMagic.Challenge
open NonlocalMagic.Pillar1
open NonlocalMagic.Pillar2
open NonlocalMagic.Pillar3
open NonlocalMagic.Pillar4
open NonlocalMagic.NonVacuity
open NonlocalMagic.AdversarialTests

public theorem t1_universal_gap_log2_three : T1_UniversalGapLog2Three :=
  thm_universal_gap_c1_le_log2_3

public theorem t1a_universal_gap_two_bits : T1a_UniversalGapTwoBits :=
  thm_universal_gap_c1_le_2bits

public theorem t1b_ag32_matroid_reduction : T1b_AG32MatroidReduction :=
  thm_ag32_matroid_reduction

public theorem t1c_canonical_subfunction_bounds : T1c_CanonicalSubfunctionBounds :=
  ⟨thm_F2_universal_3_2, thm_F3_universal_2, thm_F123_universal_21_10, thm_F4_universal_3⟩

public theorem t1d_jacobsthal_closed_forms : T1d_JacobsthalClosedForms :=
  ⟨thm_jacobsthal_E_xor_closed, thm_jacobsthal_N4_closed⟩

public theorem t1e_super_jacobsthal_r43 : T1e_SuperJacobsthalR43 :=
  ⟨thm_super_jacobsthal_r43.1, thm_pillar1_r43_super_jacobsthal_auto.1,
   by rw [← thm_pillar1_r43_super_jacobsthal_auto.1]; exact thm_pillar1_r43_super_jacobsthal_auto.2⟩

public theorem t1f_h003_exact_f123_separation : T1f_H003ExactF123Separation :=
  ⟨thm_H003_f123_seventh_constraint_witness.1,
   thm_H003_f123_seventh_constraint_witness.2.1,
   thm_H003_f123_seventh_constraint_witness.2.2.1,
   thm_H003_f123_exceeds_2_witness.1,
   thm_H003_f123_exceeds_2_witness.2⟩

public theorem t2_fano7_all_210_duals_soundness : T2_Fano7All210DualsSoundness :=
  ⟨thm_fano7_all_210_duals_valid,
   fun p q hp hfeas i hi => fano7_dual_soundness p q hp hfeas (fano7CertAt i) (thm_fano7_all_210_duals_valid i hi)⟩

public theorem t2a_pair5_blossom6_strict_necessity : T2a_Pair5Blossom6StrictNecessity :=
  ⟨thm_pair5_strictly_necessary, thm_blossom6_strictly_necessary⟩

public theorem t2b_d8_quasispin_pair5_closure : T2b_D8QuasispinPair5Closure :=
  thm_d8_quasispin_pair5_closure

public theorem t3_two_qubit_bloch_pair_bound : T3_TwoQubitBlochPairBound :=
  fun _ _ OA OB _ _ hst i1 j1 i2 j2 hne =>
    blochT_any_two_le OA OB hst i1 j1 i2 j2 (fun heq => by cases heq; rcases hne with h | h <;> exact h rfl)

public theorem t3a_karamata_convex_majorization : T3a_KaramataConvexMajorization :=
  fun _ _ C n x y hx hy ha hp he => thm_karamata_convex C n x y hx hy ha hp he

public theorem t3b_two_qubit_all_16_and_h002 : T3b_TwoQubitAll16AndH002 :=
  ⟨fun _ _ s t hst => two_qubit_all_16_majorization_bounds s t hst, thm_H002_concavity_counterexample⟩

public theorem t4_cubic_hessian_nondegenerate : T4_CubicHessianNonDegenerate :=
  fun {_} hp hp5 {_} hnu {_ _ _ _} ha hl0 hl1 => thm_cubic_hessian_nondegenerate hp hp5 hnu ha hl0 hl1

public theorem t4a_two_qudit_exact_purity : T4a_TwoQuditExactPurity :=
  thm_two_qudit_exact_purity_identity

public theorem t4b_two_qudit_cubic_schmidt_spectrum : T4b_TwoQuditCubicSchmidtSpectrum :=
  ⟨thm_cubic_schmidt_column_symmetry,
   fun {_} hp hp5 {_} hnu {_ _} hx hy hne => thm_cubic_schmidt_column_orthogonality hp hp5 hnu hx hy hne,
   thm_cubic_schmidt_exact_purity⟩

public theorem t4c_pillar4_boundary_sharpness : T4c_Pillar4BoundarySharpness :=
  ⟨thm_pillar4_p3_degeneracy, thm_pillar4_square_nu_degeneracy⟩

public theorem prove_all_four_pillars :
    T1_UniversalGapLog2Three ∧ T1a_UniversalGapTwoBits ∧ T1b_AG32MatroidReduction ∧
    T1c_CanonicalSubfunctionBounds ∧ T1d_JacobsthalClosedForms ∧ T1e_SuperJacobsthalR43 ∧
    T1f_H003ExactF123Separation ∧ T2_Fano7All210DualsSoundness ∧
    T2a_Pair5Blossom6StrictNecessity ∧ T2b_D8QuasispinPair5Closure ∧
    T3_TwoQubitBlochPairBound ∧ T3a_KaramataConvexMajorization ∧
    T3b_TwoQubitAll16AndH002 ∧ T4_CubicHessianNonDegenerate ∧
    T4a_TwoQuditExactPurity ∧ T4b_TwoQuditCubicSchmidtSpectrum ∧
    T4c_Pillar4BoundarySharpness :=
  ⟨t1_universal_gap_log2_three, t1a_universal_gap_two_bits, t1b_ag32_matroid_reduction,
   t1c_canonical_subfunction_bounds, t1d_jacobsthal_closed_forms, t1e_super_jacobsthal_r43,
   t1f_h003_exact_f123_separation, t2_fano7_all_210_duals_soundness,
   t2a_pair5_blossom6_strict_necessity, t2b_d8_quasispin_pair5_closure,
   t3_two_qubit_bloch_pair_bound, t3a_karamata_convex_majorization,
   t3b_two_qubit_all_16_and_h002, t4_cubic_hessian_nondegenerate,
   t4a_two_qudit_exact_purity, t4b_two_qudit_cubic_schmidt_spectrum,
   t4c_pillar4_boundary_sharpness⟩

end NonlocalMagic.Solution
