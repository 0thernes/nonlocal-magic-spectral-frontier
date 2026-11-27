-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

public import NonlocalMagic.Pillar1_Theory
public import NonlocalMagic.Pillar4_QuditCubicMUB

/-!
# NonlocalMagic.AdversarialTests

Machine-checked boundary refutations, sharpness witnesses, and formalized hardening
findings (`H-002`, `H-003`, Pillar IV sharpness at `p = 3` and square `ν`):
1. `thm_H002_concavity_counterexample`: Exact counterexample showing that for `M = 2`
   (`n_A + n_B ≥ 3`), bounding only the three kinks `(M, 2M, 3M)` does NOT prevent an
   intermediate partial sum (`k = 3`) from bulging above the computational-basis Lorenz curve!
2. `thm_H003_f123_seventh_constraint_witness`: Exact witness `(3, 4, 7)` showing the 6-constraint
   `F123` (`69`) strictly exceeds the exact 7-constraint `F123 3 3 4 7 = F4 3 1 3 4 7 = 65`!
3. `thm_H003_f123_exceeds_2_witness`: Exact witness `(22, 22, 22)` proving `F123` ratio exceeds `2`
   (`22³ / F123(22,22,22) = 10648 / 5272 = 2.019727... > 2`), proving `K123 = 2` is FALSE and
   justifying our sharp `K123 = 21/10` certificate!
4. `thm_pillar4_p3_degeneracy` & `thm_pillar4_square_nu_degeneracy`: Exact sharpness witnesses
   showing BOTH `5 ≤ p` AND `IsNonSquareMod p ν` in Pillar IV cannot be weakened!
5. `thm_pillar1_jacobsthal_and_r43_lower_bound`: Exact witness `r = 43` proving the true all-`N`
   constant `K*` strictly exceeds the Jacobsthal limit `85/37 ≈ 2.297297`!
-/

namespace NonlocalMagic.AdversarialTests

open NonlocalMagic.Pillar1
open NonlocalMagic.Pillar4

/-- **Finding `H-002` Formal Counterexample:** At `M = 2`, `m = 3/5` (scaled by `5` to integers),
    the sorted sequence `x = [5, 5, 4, 2, 2, 2]` satisfies:
    - `0 ≤ x_i ≤ 5` (bounded by `1`) and sorted non-increasing,
    - total sum `20 = 2 * M * 5`,
    - Kink-2 bound `x0 + x1 + x2 + x3 = 16 ≤ 16 = M * (5 + 3)`,
    - YET at intermediate index `k = 3`, `x0 + x1 + x2 = 14 > 13 = M * 5 + 3` (`2.8 > 2.6`)! -/
public theorem thm_H002_concavity_counterexample :
    ∃ x0 x1 x2 x3 x4 x5 : Nat,
      x0 ≤ 5 ∧ x5 ≤ x4 ∧ x4 ≤ x3 ∧ x3 ≤ x2 ∧ x2 ≤ x1 ∧ x1 ≤ x0 ∧
      x0 + x1 + x2 + x3 + x4 + x5 = 20 ∧
      x0 + x1 + x2 + x3 ≤ 16 ∧
      13 < x0 + x1 + x2 :=
  ⟨5, 5, 4, 2, 2, 2, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide⟩

/-- Naive 6-constraint `F123` (missing the 7th constraint `w1 ⊕ w2 ⊕ w3 < q3` — Finding `H-003`). -/
@[expose] public def F123_naive6 (n q1 q2 q3 : Nat) : Nat :=
  let d := 2 ^ n
  sumRange d fun w1 => sumRange d fun w2 => sumRange d fun w3 =>
    ind (decide (w1 < q1 ∧ w2 < q2 ∧ w3 < q3 ∧
                 (w1 ^^^ w2) < q2 ∧ (w1 ^^^ w3) < q3 ∧ (w2 ^^^ w3) < q3))

/-- **Finding `H-003` Witness 1:** At `(3, 4, 7)`, naive 6-constraint gives `69` while exact
    7-constraint `F123 3 3 4 7 = F4 3 1 3 4 7 = 65` (distinguished e.g. by `(w1, w2, w3) = (1, 2, 4)`
    whose 3-way XOR `1 ⊕ 2 ⊕ 4 = 7 ≮ 7`)! -/
public theorem thm_H003_f123_seventh_constraint_witness :
    F123_naive6 3 3 4 7 = 69 ∧ F123 3 3 4 7 = 65 ∧ F4 3 1 3 4 7 = 65 ∧
    (1 < 3 ∧ 2 < 4 ∧ 4 < 7 ∧ (1 ^^^ 2) < 4 ∧ (1 ^^^ 4) < 7 ∧ (2 ^^^ 4) < 7 ∧ ¬((1 ^^^ 2 ^^^ 4) < 7)) := by
  decide

/-- **Finding `H-003` Witness 2:** At `(22, 22, 22)`, exact 7-constraint `F123_auto 22 22 22 = 5272`,
    so `22³ = 10648 > 10544 = 2 * 5272` (`ratio = 2.019727... > 2`), proving `K123 = 2` is FALSE! -/
public theorem thm_H003_f123_exceeds_2_witness :
    F123_auto 22 22 22 = 5272 ∧ 2 * F123_auto 22 22 22 < 22 * 22 * 22 := by
  decide

/-- **Pillar IV Sharpness 1 (`5 ≤ p` is sharp):** At `p = 3`, `hessLin0 = 6*(a0*h0 + ν*a1*h1) ≡ 0 (mod 3)`
    and `hessLin1 = 6*ν*(a1*h0 + a0*h1) ≡ 0 (mod 3)` for EVERY nonzero `(h0, h1)`, so the cubic
    Hessian is identically degenerate in characteristic `3`! -/
public theorem thm_pillar4_p3_degeneracy :
    ∃ a0 a1 h0 h1 : Int, ¬((3 : Int) ∣ a0 ∧ (3 : Int) ∣ a1) ∧
      (3 : Int) ∣ hessLin0 2 a0 a1 h0 h1 ∧ (3 : Int) ∣ hessLin1 2 a0 a1 h0 h1 ∧
      ¬((3 : Int) ∣ h0 ∧ (3 : Int) ∣ h1) :=
  ⟨1, 0, 1, 0, by decide, by decide, by decide, by decide⟩

/-- **Pillar IV Sharpness 2 (`IsNonSquareMod p ν` is sharp):** At `p = 5` and square `ν = 1`,
    `(a0, a1) = (1, 1)` has nonzero kernel vector `(h0, h1) = (1, -1)` in the Hessian! -/
public theorem thm_pillar4_square_nu_degeneracy :
    ∃ a0 a1 h0 h1 : Int, ¬((5 : Int) ∣ a0 ∧ (5 : Int) ∣ a1) ∧
      (5 : Int) ∣ hessLin0 1 a0 a1 h0 h1 ∧ (5 : Int) ∣ hessLin1 1 a0 a1 h0 h1 ∧
      ¬((5 : Int) ∣ h0 ∧ (5 : Int) ∣ h1) :=
  ⟨1, 1, 1, -1, by decide, by decide, by decide, by decide⟩

/-- **Pillar I Sharpness (`r = 43` Super-Jacobsthal Lower Bound):**
    `F4_auto 43 43 43 43 = 1487389`, and `37 * 43⁴ = 126495637 > 126428065 = 85 * F4_auto 43 43 43 43`,
    proving the true all-`N` multiplicative constant `K*` strictly exceeds `85/37 ≈ 2.297297`! -/
public theorem thm_pillar1_r43_super_jacobsthal_auto :
    F4_auto 43 43 43 43 = 1487389 ∧ 85 * F4_auto 43 43 43 43 < 37 * 43 ^ 4 := by
  decide

end NonlocalMagic.AdversarialTests
