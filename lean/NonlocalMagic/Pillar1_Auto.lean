-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

public import NonlocalMagic.Pillar1_Theory

/-!
# NonlocalMagic.Pillar1_Auto

Zero-Mathlib exact soundness proofs bridging the literal `sumRange` definitions
(`F2`, `F3`, `F123`, `F4`) to:
1. Exact ambient-dimension independence (`F2/F3/F123/F4_dim_indep`).
2. Exact 2-power scaling (`F3_scale2`, `F123_scale2`, and `2^k` scaling for all four).
3. Remaining exact Super-Collapse gap tail bounds (`F3_super_collapse_j2/j1`,
   `F123_super_collapse_j3/j2`).
4. Exact bit-automaton soundness (`Trie8` invariant theorem `runAuto8_eq` and
   `F2/F3/F123/F4_auto_eq_F*`).
5. Generic zero-hole dyadic branch-and-bound tree checkers (`DTree2`, `DTree3`, `DTree4`)
   and their exact universal soundness theorems over all `n` and all integer tuples!
-/

namespace NonlocalMagic.Pillar1

/-! ## Exact Ambient-Dimension Independence -/

private theorem sumRange_eq_zero {n : Nat} (f : Nat → Nat)
    (hz : ∀ i, i < n → f i = 0) : sumRange n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih (fun i hi => hz i (Nat.lt_succ_of_lt hi)), hz k (Nat.lt_succ_self k)]

public theorem sumRange_eq_of_zero_above {m n : Nat} (hmn : m ≤ n) (f : Nat → Nat)
    (hz : ∀ i, m ≤ i → i < n → f i = 0) : sumRange n f = sumRange m f := by
  have hsp := sumRange_split m (n - m) f
  rw [Nat.add_sub_cancel' hmn] at hsp
  rw [hsp, sumRange_eq_zero (fun j => f (m + j)) (fun j hj => hz (m + j) (Nat.le_add_right m j) (by omega)), Nat.add_zero]

public theorem F2_dim_indep {m n u2 u3 : Nat} (hmn : m ≤ n) (h2 : u2 ≤ 2 ^ m) (h3 : u3 ≤ 2 ^ m) :
    F2 n u2 u3 = F2 m u2 u3 := by
  have hpow : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hmn
  unfold F2
  rw [sumRange_eq_of_zero_above hpow]
  · apply sumRange_congr; intro w2 _
    rw [sumRange_eq_of_zero_above hpow]
    intro w3 hw3 _; have hn : ¬(w3 < u3) := by omega
    simp [ind, hn]
  · intro w2 hw2 _
    apply sumRange_eq_zero; intro w3 _
    have hn : ¬(w2 < u2) := by omega
    simp [ind, hn]

public theorem F3_dim_indep {m n a0 a1 a2 : Nat} (hmn : m ≤ n)
    (h0 : a0 ≤ 2 ^ m) (h1 : a1 ≤ 2 ^ m) (h2 : a2 ≤ 2 ^ m) :
    F3 n a0 a1 a2 = F3 m a0 a1 a2 := by
  have hpow : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hmn
  unfold F3
  rw [sumRange_eq_of_zero_above hpow]
  · apply sumRange_congr; intro w0 _
    rw [sumRange_eq_of_zero_above hpow]
    · apply sumRange_congr; intro w1 _
      rw [sumRange_eq_of_zero_above hpow]
      intro w2 hw2 _; have hn : ¬(w2 < a2) := by omega
      simp [ind, hn]
    · intro w1 hw1 _
      apply sumRange_eq_zero; intro w2 _
      have hn : ¬(w1 < a1) := by omega
      simp [ind, hn]
  · intro w0 hw0 _
    apply sumRange_eq_zero; intro w1 _
    apply sumRange_eq_zero; intro w2 _
    have hn : ¬(w0 < a0) := by omega
    simp [ind, hn]

public theorem F123_dim_indep {m n q1 q2 q3 : Nat} (hmn : m ≤ n)
    (h1 : q1 ≤ 2 ^ m) (h2 : q2 ≤ 2 ^ m) (h3 : q3 ≤ 2 ^ m) :
    F123 n q1 q2 q3 = F123 m q1 q2 q3 := by
  have hpow : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hmn
  unfold F123
  rw [sumRange_eq_of_zero_above hpow]
  · apply sumRange_congr; intro w1 _
    rw [sumRange_eq_of_zero_above hpow]
    · apply sumRange_congr; intro w2 _
      rw [sumRange_eq_of_zero_above hpow]
      intro w3 hw3 _; have hn : ¬(w3 < q3) := by omega
      simp [ind, hn]
    · intro w2 hw2 _
      apply sumRange_eq_zero; intro w3 _
      have hn : ¬(w2 < q2) := by omega
      simp [ind, hn]
  · intro w1 hw1 _
    apply sumRange_eq_zero; intro w2 _
    apply sumRange_eq_zero; intro w3 _
    have hn : ¬(w1 < q1) := by omega
    simp [ind, hn]

public theorem F4_dim_indep {m n a0 a1 a2 a3 : Nat} (hmn : m ≤ n)
    (h0 : a0 ≤ 2 ^ m) (h1 : a1 ≤ 2 ^ m) (h2 : a2 ≤ 2 ^ m) (h3 : a3 ≤ 2 ^ m) :
    F4 n a0 a1 a2 a3 = F4 m a0 a1 a2 a3 := by
  have hpow : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hmn
  unfold F4
  rw [sumRange_eq_of_zero_above hpow]
  · apply sumRange_congr; intro w0 _
    rw [sumRange_eq_of_zero_above hpow]
    · apply sumRange_congr; intro w1 _
      rw [sumRange_eq_of_zero_above hpow]
      · apply sumRange_congr; intro w2 _
        rw [sumRange_eq_of_zero_above hpow]
        intro w3 hw3 _; have hn : ¬(w3 < a3) := by omega
        simp [ind, hn]
      · intro w2 hw2 _
        apply sumRange_eq_zero; intro w3 _
        have hn : ¬(w2 < a2) := by omega
        simp [ind, hn]
    · intro w1 hw1 _
      apply sumRange_eq_zero; intro w2 _
      apply sumRange_eq_zero; intro w3 _
      have hn : ¬(w1 < a1) := by omega
      simp [ind, hn]
  · intro w0 hw0 _
    apply sumRange_eq_zero; intro w1 _
    apply sumRange_eq_zero; intro w2 _
    apply sumRange_eq_zero; intro w3 _
    have hn : ¬(w0 < a0) := by omega
    simp [ind, hn]

/-! ## Exact 2-Scaling for `F3` & `F123`, plus `2^k`-Power Scaling for All Four -/

private theorem xor2_split {xa xb ra rb : Nat} (hra : ra < 2) (hrb : rb < 2) :
    (xa * 2 + ra) ^^^ (xb * 2 + rb) = (xa ^^^ xb) * 2 + (ra ^^^ rb) ∧ (ra ^^^ rb) < 2 := by
  refine ⟨?_, Nat.xor_lt_two_pow (n := 1) hra hrb⟩
  simpa [Nat.mul_comm] using xor_mul_two_add xa xb hra hrb

private theorem xor3_split {xa xb xc ra rb rc : Nat} (hra : ra < 2) (hrb : rb < 2) (hrc : rc < 2) :
    (xa * 2 + ra) ^^^ (xb * 2 + rb) ^^^ (xc * 2 + rc) =
      (xa ^^^ xb ^^^ xc) * 2 + (ra ^^^ rb ^^^ rc) ∧ (ra ^^^ rb ^^^ rc) < 2 := by
  obtain ⟨e1, h1⟩ := xor2_split (xa := xa) (xb := xb) hra hrb
  obtain ⟨e2, h2⟩ := xor2_split (xa := xa ^^^ xb) (xb := xc) h1 hrc
  exact ⟨by rw [e1, e2], h2⟩

public theorem F3_scale2 (n a0 a1 a2 : Nat) :
    F3 (n + 1) (2 * a0) (2 * a1) (2 * a2) = 8 * F3 n a0 a1 a2 := by
  unfold F3
  have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
  rw [hpow, sumRange_mul (2 ^ n) 2]
  have s0 : ∀ q0, q0 < 2 ^ n →
      (sumRange 2 fun r0 => sumRange (2 ^ n * 2) fun w1 => sumRange (2 ^ n * 2) fun w2 =>
        ind (decide (q0 * 2 + r0 < 2 * a0 ∧ w1 < 2 * a1 ∧ w2 < 2 * a2 ∧ ((q0 * 2 + r0) ^^^ w1 ^^^ w2) < 2 * a2))) =
      8 * (sumRange (2 ^ n) fun q1 => sumRange (2 ^ n) fun q2 =>
        ind (decide (q0 < a0 ∧ q1 < a1 ∧ q2 < a2 ∧ (q0 ^^^ q1 ^^^ q2) < a2))) := by
    intro q0 _
    have h0 : ∀ r0, r0 < 2 →
        (sumRange (2 ^ n * 2) fun w1 => sumRange (2 ^ n * 2) fun w2 =>
          ind (decide (q0 * 2 + r0 < 2 * a0 ∧ w1 < 2 * a1 ∧ w2 < 2 * a2 ∧ ((q0 * 2 + r0) ^^^ w1 ^^^ w2) < 2 * a2))) =
        4 * (sumRange (2 ^ n) fun q1 => sumRange (2 ^ n) fun q2 =>
          ind (decide (q0 < a0 ∧ q1 < a1 ∧ q2 < a2 ∧ (q0 ^^^ q1 ^^^ q2) < a2))) := by
      intro r0 hr0
      rw [sumRange_mul (2 ^ n) 2]
      have h1 : ∀ q1, q1 < 2 ^ n →
          (sumRange 2 fun r1 => sumRange (2 ^ n * 2) fun w2 =>
            ind (decide (q0 * 2 + r0 < 2 * a0 ∧ q1 * 2 + r1 < 2 * a1 ∧ w2 < 2 * a2 ∧ ((q0 * 2 + r0) ^^^ (q1 * 2 + r1) ^^^ w2) < 2 * a2))) =
          4 * (sumRange (2 ^ n) fun q2 => ind (decide (q0 < a0 ∧ q1 < a1 ∧ q2 < a2 ∧ (q0 ^^^ q1 ^^^ q2) < a2))) := by
        intro q1 _
        have h1r : ∀ r1, r1 < 2 →
            (sumRange (2 ^ n * 2) fun w2 =>
              ind (decide (q0 * 2 + r0 < 2 * a0 ∧ q1 * 2 + r1 < 2 * a1 ∧ w2 < 2 * a2 ∧ ((q0 * 2 + r0) ^^^ (q1 * 2 + r1) ^^^ w2) < 2 * a2))) =
            2 * (sumRange (2 ^ n) fun q2 => ind (decide (q0 < a0 ∧ q1 < a1 ∧ q2 < a2 ∧ (q0 ^^^ q1 ^^^ q2) < a2))) := by
          intro r1 hr1
          rw [sumRange_mul (2 ^ n) 2]
          have h2 : ∀ q2, q2 < 2 ^ n →
              (sumRange 2 fun r2 =>
                ind (decide (q0 * 2 + r0 < 2 * a0 ∧ q1 * 2 + r1 < 2 * a1 ∧ q2 * 2 + r2 < 2 * a2 ∧
                  ((q0 * 2 + r0) ^^^ (q1 * 2 + r1) ^^^ (q2 * 2 + r2)) < 2 * a2))) =
              2 * ind (decide (q0 < a0 ∧ q1 < a1 ∧ q2 < a2 ∧ (q0 ^^^ q1 ^^^ q2) < a2)) := by
            intro q2 _
            have h2r : ∀ r2, r2 < 2 →
                ind (decide (q0 * 2 + r0 < 2 * a0 ∧ q1 * 2 + r1 < 2 * a1 ∧ q2 * 2 + r2 < 2 * a2 ∧
                  ((q0 * 2 + r0) ^^^ (q1 * 2 + r1) ^^^ (q2 * 2 + r2)) < 2 * a2)) =
                ind (decide (q0 < a0 ∧ q1 < a1 ∧ q2 < a2 ∧ (q0 ^^^ q1 ^^^ q2) < a2)) := by
              intro r2 hr2
              obtain ⟨ex, hrx⟩ := xor3_split (xa := q0) (xb := q1) (xc := q2) hr0 hr1 hr2
              rw [ex]; congr 1; apply decide_eq_decide.mpr; omega
            rw [sumRange_congr 2 _ _ h2r, sumRange_const]
          rw [sumRange_congr (2 ^ n) _ _ h2, sumRange_mul_left]
        rw [sumRange_congr 2 _ _ h1r, sumRange_const]; omega
      rw [sumRange_congr (2 ^ n) _ _ h1, sumRange_mul_left]
    rw [sumRange_congr 2 _ _ h0, sumRange_const]; omega
  rw [sumRange_congr (2 ^ n) _ _ s0, sumRange_mul_left]

public theorem F123_scale2 (n q1 q2 q3 : Nat) :
    F123 (n + 1) (2 * q1) (2 * q2) (2 * q3) = 8 * F123 n q1 q2 q3 := by
  unfold F123
  have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
  rw [hpow, sumRange_mul (2 ^ n) 2]
  have s1 : ∀ x1, x1 < 2 ^ n →
      (sumRange 2 fun r1 => sumRange (2 ^ n * 2) fun w2 => sumRange (2 ^ n * 2) fun w3 =>
        ind (decide (x1 * 2 + r1 < 2 * q1 ∧ w2 < 2 * q2 ∧ w3 < 2 * q3 ∧
          ((x1 * 2 + r1) ^^^ w2) < 2 * q2 ∧ ((x1 * 2 + r1) ^^^ w3) < 2 * q3 ∧
          (w2 ^^^ w3) < 2 * q3 ∧ ((x1 * 2 + r1) ^^^ w2 ^^^ w3) < 2 * q3))) =
      8 * (sumRange (2 ^ n) fun x2 => sumRange (2 ^ n) fun x3 =>
        ind (decide (x1 < q1 ∧ x2 < q2 ∧ x3 < q3 ∧
          (x1 ^^^ x2) < q2 ∧ (x1 ^^^ x3) < q3 ∧ (x2 ^^^ x3) < q3 ∧ (x1 ^^^ x2 ^^^ x3) < q3))) := by
    intro x1 _
    have h1 : ∀ r1, r1 < 2 →
        (sumRange (2 ^ n * 2) fun w2 => sumRange (2 ^ n * 2) fun w3 =>
          ind (decide (x1 * 2 + r1 < 2 * q1 ∧ w2 < 2 * q2 ∧ w3 < 2 * q3 ∧
            ((x1 * 2 + r1) ^^^ w2) < 2 * q2 ∧ ((x1 * 2 + r1) ^^^ w3) < 2 * q3 ∧
            (w2 ^^^ w3) < 2 * q3 ∧ ((x1 * 2 + r1) ^^^ w2 ^^^ w3) < 2 * q3))) =
        4 * (sumRange (2 ^ n) fun x2 => sumRange (2 ^ n) fun x3 =>
          ind (decide (x1 < q1 ∧ x2 < q2 ∧ x3 < q3 ∧
            (x1 ^^^ x2) < q2 ∧ (x1 ^^^ x3) < q3 ∧ (x2 ^^^ x3) < q3 ∧ (x1 ^^^ x2 ^^^ x3) < q3))) := by
      intro r1 hr1
      rw [sumRange_mul (2 ^ n) 2]
      have h2 : ∀ x2, x2 < 2 ^ n →
          (sumRange 2 fun r2 => sumRange (2 ^ n * 2) fun w3 =>
            ind (decide (x1 * 2 + r1 < 2 * q1 ∧ x2 * 2 + r2 < 2 * q2 ∧ w3 < 2 * q3 ∧
              ((x1 * 2 + r1) ^^^ (x2 * 2 + r2)) < 2 * q2 ∧ ((x1 * 2 + r1) ^^^ w3) < 2 * q3 ∧
              ((x2 * 2 + r2) ^^^ w3) < 2 * q3 ∧ ((x1 * 2 + r1) ^^^ (x2 * 2 + r2) ^^^ w3) < 2 * q3))) =
          4 * (sumRange (2 ^ n) fun x3 =>
            ind (decide (x1 < q1 ∧ x2 < q2 ∧ x3 < q3 ∧
              (x1 ^^^ x2) < q2 ∧ (x1 ^^^ x3) < q3 ∧ (x2 ^^^ x3) < q3 ∧ (x1 ^^^ x2 ^^^ x3) < q3))) := by
        intro x2 _
        have h2r : ∀ r2, r2 < 2 →
            (sumRange (2 ^ n * 2) fun w3 =>
              ind (decide (x1 * 2 + r1 < 2 * q1 ∧ x2 * 2 + r2 < 2 * q2 ∧ w3 < 2 * q3 ∧
                ((x1 * 2 + r1) ^^^ (x2 * 2 + r2)) < 2 * q2 ∧ ((x1 * 2 + r1) ^^^ w3) < 2 * q3 ∧
                ((x2 * 2 + r2) ^^^ w3) < 2 * q3 ∧ ((x1 * 2 + r1) ^^^ (x2 * 2 + r2) ^^^ w3) < 2 * q3))) =
            2 * (sumRange (2 ^ n) fun x3 =>
              ind (decide (x1 < q1 ∧ x2 < q2 ∧ x3 < q3 ∧
                (x1 ^^^ x2) < q2 ∧ (x1 ^^^ x3) < q3 ∧ (x2 ^^^ x3) < q3 ∧ (x1 ^^^ x2 ^^^ x3) < q3))) := by
          intro r2 hr2
          rw [sumRange_mul (2 ^ n) 2]
          have h3 : ∀ x3, x3 < 2 ^ n →
              (sumRange 2 fun r3 =>
                ind (decide (x1 * 2 + r1 < 2 * q1 ∧ x2 * 2 + r2 < 2 * q2 ∧ x3 * 2 + r3 < 2 * q3 ∧
                  ((x1 * 2 + r1) ^^^ (x2 * 2 + r2)) < 2 * q2 ∧ ((x1 * 2 + r1) ^^^ (x3 * 2 + r3)) < 2 * q3 ∧
                  ((x2 * 2 + r2) ^^^ (x3 * 2 + r3)) < 2 * q3 ∧ ((x1 * 2 + r1) ^^^ (x2 * 2 + r2) ^^^ (x3 * 2 + r3)) < 2 * q3))) =
              2 * ind (decide (x1 < q1 ∧ x2 < q2 ∧ x3 < q3 ∧
                (x1 ^^^ x2) < q2 ∧ (x1 ^^^ x3) < q3 ∧ (x2 ^^^ x3) < q3 ∧ (x1 ^^^ x2 ^^^ x3) < q3)) := by
            intro x3 _
            have h3r : ∀ r3, r3 < 2 →
                ind (decide (x1 * 2 + r1 < 2 * q1 ∧ x2 * 2 + r2 < 2 * q2 ∧ x3 * 2 + r3 < 2 * q3 ∧
                  ((x1 * 2 + r1) ^^^ (x2 * 2 + r2)) < 2 * q2 ∧ ((x1 * 2 + r1) ^^^ (x3 * 2 + r3)) < 2 * q3 ∧
                  ((x2 * 2 + r2) ^^^ (x3 * 2 + r3)) < 2 * q3 ∧ ((x1 * 2 + r1) ^^^ (x2 * 2 + r2) ^^^ (x3 * 2 + r3)) < 2 * q3)) =
                ind (decide (x1 < q1 ∧ x2 < q2 ∧ x3 < q3 ∧
                  (x1 ^^^ x2) < q2 ∧ (x1 ^^^ x3) < q3 ∧ (x2 ^^^ x3) < q3 ∧ (x1 ^^^ x2 ^^^ x3) < q3)) := by
              intro r3 hr3
              obtain ⟨e123, h123⟩ := xor3_split (xa := x1) (xb := x2) (xc := x3) hr1 hr2 hr3
              obtain ⟨e12, h12⟩ := xor2_split (xa := x1) (xb := x2) hr1 hr2
              obtain ⟨e13, h13⟩ := xor2_split (xa := x1) (xb := x3) hr1 hr3
              obtain ⟨e23, h23⟩ := xor2_split (xa := x2) (xb := x3) hr2 hr3
              rw [e123, e12, e13, e23]; congr 1; apply decide_eq_decide.mpr; omega
            rw [sumRange_congr 2 _ _ h3r, sumRange_const]
          rw [sumRange_congr (2 ^ n) _ _ h3, sumRange_mul_left]
        rw [sumRange_congr 2 _ _ h2r, sumRange_const]; omega
      rw [sumRange_congr (2 ^ n) _ _ h2, sumRange_mul_left]
    rw [sumRange_congr 2 _ _ h1, sumRange_const]; omega
  rw [sumRange_congr (2 ^ n) _ _ s1, sumRange_mul_left]

public theorem F2_scale_pow2 (k n u2 u3 : Nat) :
    F2 (n + k) (u2 * 2 ^ k) (u3 * 2 ^ k) = (2 ^ k) ^ 2 * F2 n u2 u3 := by
  induction k with
  | zero => simp
  | succ j ih =>
    have e2 : u2 * 2 ^ (j + 1) = 2 * (u2 * 2 ^ j) := by rw [Nat.pow_succ 2 j]; ac_rfl
    have e3 : u3 * 2 ^ (j + 1) = 2 * (u3 * 2 ^ j) := by rw [Nat.pow_succ 2 j]; ac_rfl
    have ep : (2 ^ (j + 1)) ^ 2 = 4 * (2 ^ j) ^ 2 := by
      rw [Nat.pow_succ 2 j, Nat.mul_pow]; change (2 ^ j) ^ 2 * 4 = 4 * (2 ^ j) ^ 2; exact Nat.mul_comm _ _
    rw [← Nat.add_assoc, e2, e3, F2_scale2, ih, ep, Nat.mul_assoc]

public theorem F3_scale_pow2 (k n a0 a1 a2 : Nat) :
    F3 (n + k) (a0 * 2 ^ k) (a1 * 2 ^ k) (a2 * 2 ^ k) = (2 ^ k) ^ 3 * F3 n a0 a1 a2 := by
  induction k with
  | zero => simp
  | succ j ih =>
    have e0 : a0 * 2 ^ (j + 1) = 2 * (a0 * 2 ^ j) := by rw [Nat.pow_succ 2 j]; ac_rfl
    have e1 : a1 * 2 ^ (j + 1) = 2 * (a1 * 2 ^ j) := by rw [Nat.pow_succ 2 j]; ac_rfl
    have e2 : a2 * 2 ^ (j + 1) = 2 * (a2 * 2 ^ j) := by rw [Nat.pow_succ 2 j]; ac_rfl
    have ep : (2 ^ (j + 1)) ^ 3 = 8 * (2 ^ j) ^ 3 := by
      rw [Nat.pow_succ 2 j, Nat.mul_pow]; change (2 ^ j) ^ 3 * 8 = 8 * (2 ^ j) ^ 3; exact Nat.mul_comm _ _
    rw [← Nat.add_assoc, e0, e1, e2, F3_scale2, ih, ep, Nat.mul_assoc]

public theorem F123_scale_pow2 (k n q1 q2 q3 : Nat) :
    F123 (n + k) (q1 * 2 ^ k) (q2 * 2 ^ k) (q3 * 2 ^ k) = (2 ^ k) ^ 3 * F123 n q1 q2 q3 := by
  induction k with
  | zero => simp
  | succ j ih =>
    have e1 : q1 * 2 ^ (j + 1) = 2 * (q1 * 2 ^ j) := by rw [Nat.pow_succ 2 j]; ac_rfl
    have e2 : q2 * 2 ^ (j + 1) = 2 * (q2 * 2 ^ j) := by rw [Nat.pow_succ 2 j]; ac_rfl
    have e3 : q3 * 2 ^ (j + 1) = 2 * (q3 * 2 ^ j) := by rw [Nat.pow_succ 2 j]; ac_rfl
    have ep : (2 ^ (j + 1)) ^ 3 = 8 * (2 ^ j) ^ 3 := by
      rw [Nat.pow_succ 2 j, Nat.mul_pow]; change (2 ^ j) ^ 3 * 8 = 8 * (2 ^ j) ^ 3; exact Nat.mul_comm _ _
    rw [← Nat.add_assoc, e1, e2, e3, F123_scale2, ih, ep, Nat.mul_assoc]

public theorem F4_scale_pow2 (k n a0 a1 a2 a3 : Nat) :
    F4 (n + k) (a0 * 2 ^ k) (a1 * 2 ^ k) (a2 * 2 ^ k) (a3 * 2 ^ k) = (2 ^ k) ^ 4 * F4 n a0 a1 a2 a3 := by
  induction k with
  | zero => simp
  | succ j ih =>
    have e0 : a0 * 2 ^ (j + 1) = 2 * (a0 * 2 ^ j) := by rw [Nat.pow_succ 2 j]; ac_rfl
    have e1 : a1 * 2 ^ (j + 1) = 2 * (a1 * 2 ^ j) := by rw [Nat.pow_succ 2 j]; ac_rfl
    have e2 : a2 * 2 ^ (j + 1) = 2 * (a2 * 2 ^ j) := by rw [Nat.pow_succ 2 j]; ac_rfl
    have e3 : a3 * 2 ^ (j + 1) = 2 * (a3 * 2 ^ j) := by rw [Nat.pow_succ 2 j]; ac_rfl
    have ep : (2 ^ (j + 1)) ^ 4 = 16 * (2 ^ j) ^ 4 := by
      rw [Nat.pow_succ 2 j, Nat.mul_pow]; change (2 ^ j) ^ 4 * 16 = 16 * (2 ^ j) ^ 4; exact Nat.mul_comm _ _
    rw [← Nat.add_assoc, e0, e1, e2, e3, F4_scale2, ih, ep, Nat.mul_assoc]

/-! ## Remaining Exact Super-Collapse Tail Bounds (`F3` & `F123`) -/

public theorem F3_super_collapse_j2 {n t a0 a1 a2 q2 : Nat}
    (h01 : a0 ≤ a1) (ha1 : a1 ≤ 2 ^ t) (ha2 : q2 * 2 ^ t ≤ a2) (hd : q2 * 2 ^ t ≤ 2 ^ n) (htn : t ≤ n) :
    a0 * a1 * (q2 * 2 ^ t) ≤ F3 n a0 a1 a2 := by
  have h2t_n : 2 ^ t ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) htn
  have ha0_n : a0 ≤ 2 ^ n := Nat.le_trans (Nat.le_trans h01 ha1) h2t_n
  have ha1_n : a1 ≤ 2 ^ n := Nat.le_trans ha1 h2t_n
  unfold F3
  calc a0 * a1 * (q2 * 2 ^ t)
      = a0 * (a1 * (q2 * 2 ^ t)) := by rw [Nat.mul_assoc]
    _ = sumRange a0 (fun _ => sumRange a1 (fun _ => sumRange (q2 * 2 ^ t) (fun _ => 1))) := by
        simp only [sumRange_const, Nat.mul_one]
    _ ≤ sumRange a0 (fun w0 => sumRange a1 (fun w1 => sumRange (q2 * 2 ^ t) fun w2 =>
          ind (decide (w0 < a0 ∧ w1 < a1 ∧ w2 < a2 ∧ (w0 ^^^ w1 ^^^ w2) < a2)))) := by
        apply sumRange_mono; intro w0 hw0
        apply sumRange_mono; intro w1 hw1
        apply sumRange_mono; intro w2 hw2
        have hw01 : w0 ^^^ w1 < 2 ^ t := xor_lt_pow2 (Nat.lt_of_lt_of_le hw0 (Nat.le_trans h01 ha1)) (Nat.lt_of_lt_of_le hw1 ha1)
        have hrem : w2 % 2 ^ t < 2 ^ t := Nat.mod_lt w2 (Nat.two_pow_pos t)
        have hw2_sp : w2 = (w2 / 2 ^ t) * 2 ^ t + w2 % 2 ^ t := by rw [Nat.mul_comm]; exact (Nat.div_add_mod w2 (2 ^ t)).symm
        have hq : w2 / 2 ^ t < q2 := (xor_lt_mul_pow2_iff hrem q2).mp (by rw [← hw2_sp]; exact hw2)
        have hxor : (w0 ^^^ w1) ^^^ w2 = (w2 / 2 ^ t) * 2 ^ t + ((w0 ^^^ w1) ^^^ (w2 % 2 ^ t)) := by
          have hz : w0 ^^^ w1 = 0 * 2 ^ t + (w0 ^^^ w1) := by simp
          conv => lhs; rw [hz, hw2_sp]
          rw [xor_mul_pow2_add t 0 (w2 / 2 ^ t) hw01 hrem, Nat.zero_xor]
        have hlt : w0 ^^^ w1 ^^^ w2 < a2 := by
          rw [hxor]; exact Nat.lt_of_lt_of_le ((xor_lt_mul_pow2_iff (xor_lt_pow2 hw01 hrem) q2).mpr hq) ha2
        have hc : w0 < a0 ∧ w1 < a1 ∧ w2 < a2 ∧ (w0 ^^^ w1 ^^^ w2) < a2 := ⟨hw0, hw1, Nat.lt_of_lt_of_le hw2 ha2, hlt⟩
        simp [ind, hc]
    _ ≤ _ := by
        refine Nat.le_trans ?_ (sumRange_mono_bound ha0_n _)
        apply sumRange_mono; intro w0 _
        refine Nat.le_trans ?_ (sumRange_mono_bound ha1_n _)
        apply sumRange_mono; intro w1 _
        exact sumRange_mono_bound hd _

public theorem F3_super_collapse_j1 {n m t a0 a1 a2 q1 q2 : Nat}
    (ha0 : a0 ≤ 2 ^ t) (ha1 : q1 * 2 ^ t ≤ a1) (ha2 : q2 * 2 ^ t ≤ a2) (hmt : m + t ≤ n) :
    a0 * (2 ^ t) ^ 2 * F2 m q1 q2 ≤ F3 n a0 a1 a2 := by
  have h2m2t : 2 ^ m * 2 ^ t ≤ 2 ^ n := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hmt
  have h2t_n : 2 ^ t ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  have ha0_n : a0 ≤ 2 ^ n := Nat.le_trans ha0 h2t_n
  unfold F3 F2
  have hinner : ∀ w0, w0 < a0 →
      (2 ^ t) ^ 2 * (sumRange (2 ^ m) fun hi1 => sumRange (2 ^ m) fun hi2 =>
        ind (decide (hi1 < q1 ∧ hi2 < q2 ∧ (hi1 ^^^ hi2) < q2))) ≤
      sumRange (2 ^ n) fun w1 => sumRange (2 ^ n) fun w2 =>
        ind (decide (w0 < a0 ∧ w1 < a1 ∧ w2 < a2 ∧ (w0 ^^^ w1 ^^^ w2) < a2)) := by
    intro w0 hw0
    have hw0t : w0 < 2 ^ t := Nat.lt_of_lt_of_le hw0 ha0
    refine Nat.le_trans ?_ (sumRange_mono_bound h2m2t _)
    rw [sumRange_mul (2 ^ m) (2 ^ t), ← sumRange_mul_left]
    apply sumRange_mono; intro hi1 _
    have hrow : ∀ lo1, lo1 < 2 ^ t →
        2 ^ t * (sumRange (2 ^ m) fun hi2 => ind (decide (hi1 < q1 ∧ hi2 < q2 ∧ (hi1 ^^^ hi2) < q2))) ≤
        sumRange (2 ^ n) fun w2 =>
          ind (decide (w0 < a0 ∧ hi1 * 2 ^ t + lo1 < a1 ∧ w2 < a2 ∧ (w0 ^^^ (hi1 * 2 ^ t + lo1) ^^^ w2) < a2)) := by
      intro lo1 hlo1
      refine Nat.le_trans ?_ (sumRange_mono_bound h2m2t _)
      rw [sumRange_mul (2 ^ m) (2 ^ t), ← sumRange_mul_left]
      apply sumRange_mono; intro hi2 _
      rw [← sumRange_const (2 ^ t)]
      apply sumRange_mono; intro lo2 hlo2
      unfold ind
      by_cases hc : hi1 < q1 ∧ hi2 < q2 ∧ (hi1 ^^^ hi2) < q2
      · have hlt1 : hi1 * 2 ^ t + lo1 < a1 := Nat.lt_of_lt_of_le ((xor_lt_mul_pow2_iff hlo1 q1).mpr hc.1) ha1
        have hlt2 : ∀ q r, q < q2 → r < 2 ^ t → q * 2 ^ t + r < a2 := fun q r hq hr =>
          Nat.lt_of_lt_of_le ((xor_lt_mul_pow2_iff hr q2).mpr hq) ha2
        have e01 : w0 ^^^ (hi1 * 2 ^ t + lo1) = hi1 * 2 ^ t + (w0 ^^^ lo1) := by
          have hz : w0 = 0 * 2 ^ t + w0 := by simp
          conv => lhs; rw [hz]
          rw [xor_mul_pow2_add t 0 hi1 hw0t hlo1, Nat.zero_xor]
        have e012 : w0 ^^^ (hi1 * 2 ^ t + lo1) ^^^ (hi2 * 2 ^ t + lo2) =
            (hi1 ^^^ hi2) * 2 ^ t + ((w0 ^^^ lo1) ^^^ lo2) := by
          rw [e01, xor_mul_pow2_add t hi1 hi2 (xor_lt_pow2 hw0t hlo1) hlo2]
        have hcond : w0 < a0 ∧ hi1 * 2 ^ t + lo1 < a1 ∧ hi2 * 2 ^ t + lo2 < a2 ∧
            (w0 ^^^ (hi1 * 2 ^ t + lo1) ^^^ (hi2 * 2 ^ t + lo2)) < a2 :=
          ⟨hw0, hlt1, hlt2 hi2 lo2 hc.2.1 hlo2,
           by rw [e012]; exact hlt2 (hi1 ^^^ hi2) _ hc.2.2 (xor_lt_pow2 (xor_lt_pow2 hw0t hlo1) hlo2)⟩
        simp [hc, hcond]
      · simp [hc]
    calc (2 ^ t) ^ 2 * _
        = 2 ^ t * (2 ^ t * _) := by rw [Nat.pow_two, Nat.mul_assoc]
      _ = sumRange (2 ^ t) (fun _ => 2 ^ t * _) := (sumRange_const (2 ^ t) _).symm
      _ ≤ _ := sumRange_mono (2 ^ t) _ _ hrow
  calc a0 * (2 ^ t) ^ 2 * _
      = a0 * ((2 ^ t) ^ 2 * _) := by rw [Nat.mul_assoc]
    _ = sumRange a0 (fun _ => (2 ^ t) ^ 2 * _) := (sumRange_const a0 _).symm
    _ ≤ sumRange a0 (fun w0 => sumRange (2 ^ n) fun w1 => sumRange (2 ^ n) fun w2 =>
          ind (decide (w0 < a0 ∧ w1 < a1 ∧ w2 < a2 ∧ (w0 ^^^ w1 ^^^ w2) < a2))) := sumRange_mono a0 _ _ hinner
    _ ≤ _ := sumRange_mono_bound ha0_n _

public theorem F123_super_collapse_j3 {n t q1 q2 q3 r3 : Nat}
    (hq3 : r3 * 2 ^ t ≤ q3) (hd : r3 * 2 ^ t ≤ 2 ^ n) (htn : t ≤ n) :
    r3 * 2 ^ t * F2 t q1 q2 ≤ F123 n q1 q2 q3 := by
  have h2t_n : 2 ^ t ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) htn
  unfold F2 F123
  rw [Nat.mul_comm, ← sumRange_mul_right]
  refine Nat.le_trans ?_ (sumRange_mono_bound h2t_n _)
  apply sumRange_mono; intro w1 hw1
  rw [← sumRange_mul_right]
  refine Nat.le_trans ?_ (sumRange_mono_bound h2t_n _)
  apply sumRange_mono; intro w2 hw2
  refine Nat.le_trans ?_ (sumRange_mono_bound hd _)
  rw [Nat.mul_comm _ (r3 * 2 ^ t), ← sumRange_const (r3 * 2 ^ t)]
  apply sumRange_mono; intro w3 hw3
  unfold ind
  by_cases hc : w1 < q1 ∧ w2 < q2 ∧ (w1 ^^^ w2) < q2
  · have hlt_q3 : ∀ z, z < 2 ^ t → z ^^^ w3 < q3 := by
      intro z hzt
      have hrem : w3 % 2 ^ t < 2 ^ t := Nat.mod_lt w3 (Nat.two_pow_pos t)
      have hw3_sp : w3 = (w3 / 2 ^ t) * 2 ^ t + w3 % 2 ^ t := by rw [Nat.mul_comm]; exact (Nat.div_add_mod w3 (2 ^ t)).symm
      have hq : w3 / 2 ^ t < r3 := (xor_lt_mul_pow2_iff hrem r3).mp (by rw [← hw3_sp]; exact hw3)
      have hxor : z ^^^ w3 = (w3 / 2 ^ t) * 2 ^ t + (z ^^^ (w3 % 2 ^ t)) := by
        have hz : z = 0 * 2 ^ t + z := by simp
        conv => lhs; rw [hz, hw3_sp]
        rw [xor_mul_pow2_add t 0 (w3 / 2 ^ t) hzt hrem, Nat.zero_xor]
      rw [hxor]; exact Nat.lt_of_lt_of_le ((xor_lt_mul_pow2_iff (xor_lt_pow2 hzt hrem) r3).mpr hq) hq3
    have hcond : w1 < q1 ∧ w2 < q2 ∧ w3 < q3 ∧ (w1 ^^^ w2) < q2 ∧
        (w1 ^^^ w3) < q3 ∧ (w2 ^^^ w3) < q3 ∧ (w1 ^^^ w2 ^^^ w3) < q3 :=
      ⟨hc.1, hc.2.1, Nat.lt_of_lt_of_le hw3 hq3, hc.2.2,
       hlt_q3 w1 hw1, hlt_q3 w2 hw2, hlt_q3 (w1 ^^^ w2) (xor_lt_pow2 hw1 hw2)⟩
    simp [hc, hcond]
  · simp [hc]

public theorem F123_super_collapse_j2 {n m t q1 q2 q3 r2 r3 : Nat}
    (hq1 : q1 ≤ 2 ^ t) (hq2 : r2 * 2 ^ t ≤ q2) (hq3 : r3 * 2 ^ t ≤ q3) (hmt : m + t ≤ n) :
    q1 * (2 ^ t) ^ 2 * F2 m r2 r3 ≤ F123 n q1 q2 q3 := by
  have h2m2t : 2 ^ m * 2 ^ t ≤ 2 ^ n := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hmt
  have h2t_n : 2 ^ t ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  have hq1_n : q1 ≤ 2 ^ n := Nat.le_trans hq1 h2t_n
  unfold F123 F2
  have hinner : ∀ w1, w1 < q1 →
      (2 ^ t) ^ 2 * (sumRange (2 ^ m) fun hi2 => sumRange (2 ^ m) fun hi3 =>
        ind (decide (hi2 < r2 ∧ hi3 < r3 ∧ (hi2 ^^^ hi3) < r3))) ≤
      sumRange (2 ^ n) fun w2 => sumRange (2 ^ n) fun w3 =>
        ind (decide (w1 < q1 ∧ w2 < q2 ∧ w3 < q3 ∧ (w1 ^^^ w2) < q2 ∧
          (w1 ^^^ w3) < q3 ∧ (w2 ^^^ w3) < q3 ∧ (w1 ^^^ w2 ^^^ w3) < q3)) := by
    intro w1 hw1
    have hw1t : w1 < 2 ^ t := Nat.lt_of_lt_of_le hw1 hq1
    refine Nat.le_trans ?_ (sumRange_mono_bound h2m2t _)
    rw [sumRange_mul (2 ^ m) (2 ^ t), ← sumRange_mul_left]
    apply sumRange_mono; intro hi2 _
    have hrow : ∀ lo2, lo2 < 2 ^ t →
        2 ^ t * (sumRange (2 ^ m) fun hi3 => ind (decide (hi2 < r2 ∧ hi3 < r3 ∧ (hi2 ^^^ hi3) < r3))) ≤
        sumRange (2 ^ n) fun w3 =>
          ind (decide (w1 < q1 ∧ hi2 * 2 ^ t + lo2 < q2 ∧ w3 < q3 ∧
            (w1 ^^^ (hi2 * 2 ^ t + lo2)) < q2 ∧ (w1 ^^^ w3) < q3 ∧
            ((hi2 * 2 ^ t + lo2) ^^^ w3) < q3 ∧ (w1 ^^^ (hi2 * 2 ^ t + lo2) ^^^ w3) < q3)) := by
      intro lo2 hlo2
      refine Nat.le_trans ?_ (sumRange_mono_bound h2m2t _)
      rw [sumRange_mul (2 ^ m) (2 ^ t), ← sumRange_mul_left]
      apply sumRange_mono; intro hi3 _
      rw [← sumRange_const (2 ^ t)]
      apply sumRange_mono; intro lo3 hlo3
      unfold ind
      by_cases hc : hi2 < r2 ∧ hi3 < r3 ∧ (hi2 ^^^ hi3) < r3
      · have hlt2 : ∀ r, r < 2 ^ t → hi2 * 2 ^ t + r < q2 := fun r hr =>
          Nat.lt_of_lt_of_le ((xor_lt_mul_pow2_iff hr r2).mpr hc.1) hq2
        have hlt3 : ∀ q r, q < r3 → r < 2 ^ t → q * 2 ^ t + r < q3 := fun q r hq hr =>
          Nat.lt_of_lt_of_le ((xor_lt_mul_pow2_iff hr r3).mpr hq) hq3
        have e12 : w1 ^^^ (hi2 * 2 ^ t + lo2) = hi2 * 2 ^ t + (w1 ^^^ lo2) := by
          have hz : w1 = 0 * 2 ^ t + w1 := by simp
          conv => lhs; rw [hz]
          rw [xor_mul_pow2_add t 0 hi2 hw1t hlo2, Nat.zero_xor]
        have e13 : w1 ^^^ (hi3 * 2 ^ t + lo3) = hi3 * 2 ^ t + (w1 ^^^ lo3) := by
          have hz : w1 = 0 * 2 ^ t + w1 := by simp
          conv => lhs; rw [hz]
          rw [xor_mul_pow2_add t 0 hi3 hw1t hlo3, Nat.zero_xor]
        have e23 : (hi2 * 2 ^ t + lo2) ^^^ (hi3 * 2 ^ t + lo3) = (hi2 ^^^ hi3) * 2 ^ t + (lo2 ^^^ lo3) :=
          xor_mul_pow2_add t hi2 hi3 hlo2 hlo3
        have e123 : w1 ^^^ (hi2 * 2 ^ t + lo2) ^^^ (hi3 * 2 ^ t + lo3) =
            (hi2 ^^^ hi3) * 2 ^ t + ((w1 ^^^ lo2) ^^^ lo3) := by
          rw [e12, xor_mul_pow2_add t hi2 hi3 (xor_lt_pow2 hw1t hlo2) hlo3]
        have hcond : w1 < q1 ∧ hi2 * 2 ^ t + lo2 < q2 ∧ hi3 * 2 ^ t + lo3 < q3 ∧
            (w1 ^^^ (hi2 * 2 ^ t + lo2)) < q2 ∧ (w1 ^^^ (hi3 * 2 ^ t + lo3)) < q3 ∧
            ((hi2 * 2 ^ t + lo2) ^^^ (hi3 * 2 ^ t + lo3)) < q3 ∧
            (w1 ^^^ (hi2 * 2 ^ t + lo2) ^^^ (hi3 * 2 ^ t + lo3)) < q3 :=
          ⟨hw1, hlt2 lo2 hlo2, hlt3 hi3 lo3 hc.2.1 hlo3,
           by rw [e12]; exact hlt2 _ (xor_lt_pow2 hw1t hlo2),
           by rw [e13]; exact hlt3 hi3 _ hc.2.1 (xor_lt_pow2 hw1t hlo3),
           by rw [e23]; exact hlt3 (hi2 ^^^ hi3) _ hc.2.2 (xor_lt_pow2 hlo2 hlo3),
           by rw [e123]; exact hlt3 (hi2 ^^^ hi3) _ hc.2.2 (xor_lt_pow2 (xor_lt_pow2 hw1t hlo2) hlo3)⟩
        simp [hc, hcond]
      · simp [hc]
    calc (2 ^ t) ^ 2 * _
        = 2 ^ t * (2 ^ t * _) := by rw [Nat.pow_two, Nat.mul_assoc]
      _ = sumRange (2 ^ t) (fun _ => 2 ^ t * _) := (sumRange_const (2 ^ t) _).symm
      _ ≤ _ := sumRange_mono (2 ^ t) _ _ hrow
  calc q1 * (2 ^ t) ^ 2 * _
      = q1 * ((2 ^ t) ^ 2 * _) := by rw [Nat.mul_assoc]
    _ = sumRange q1 (fun _ => (2 ^ t) ^ 2 * _) := (sumRange_const q1 _).symm
    _ ≤ sumRange q1 (fun w1 => sumRange (2 ^ n) fun w2 => sumRange (2 ^ n) fun w3 =>
          ind (decide (w1 < q1 ∧ w2 < q2 ∧ w3 < q3 ∧ (w1 ^^^ w2) < q2 ∧
            (w1 ^^^ w3) < q3 ∧ (w2 ^^^ w3) < q3 ∧ (w1 ^^^ w2 ^^^ w3) < q3))) := sumRange_mono q1 _ _ hinner
    _ ≤ _ := sumRange_mono_bound hq1_n _

/-! ## Exact `Trie8` Automaton Invariant & Soundness for `F2`, `F3`, `F123`, `F4` -/

private theorem bitLenAux_lt (fuel n : Nat) (hn : n < 2 ^ fuel) : n < 2 ^ bitLenAux fuel n := by
  induction fuel generalizing n with
  | zero =>
    have h0 : n = 0 := by omega
    subst h0; simp [bitLenAux]
  | succ f ih =>
    cases n with
    | zero => simp [bitLenAux]
    | succ k =>
      simp only [bitLenAux]
      have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ]; omega
      have hdiv : (k + 1) / 2 < 2 ^ f := by omega
      have hrec := ih ((k + 1) / 2) hdiv
      have hpow2 : 2 ^ (1 + bitLenAux f ((k + 1) / 2)) = 2 * 2 ^ bitLenAux f ((k + 1) / 2) := by
        rw [Nat.add_comm, Nat.pow_succ]; omega
      omega

public theorem bitLen_lt {n : Nat} (hn : n < 2 ^ 64) : n < 2 ^ bitLen n :=
  bitLenAux_lt 64 n hn

private def Trie8.WF : Nat → Trie8 → Prop
  | _, .zero => True
  | d, .val _ => d = 8
  | d, .node l r => d < 8 ∧ Trie8.WF (d + 1) l ∧ Trie8.WF (d + 1) r

@[expose] public def sumOM (omList : List Mask8) (mz cb : Mask8) (g : Mask8 → Nat) : Nat :=
  match omList with
  | [] => 0
  | om :: oms => (if mz.disjoint om then g (Mask8.nextState mz cb om) else 0) + sumOM oms mz cb g

private def evalTrie (g : Mask8 → Nat) : Nat → Mask8 → Trie8 → Nat
  | _, _, .zero => 0
  | _, cur, .val cnt => cnt * g cur
  | 0, cur, .node l r =>
    evalTrie g 1 { cur with b0 := false } l + evalTrie g 1 { cur with b0 := true } r
  | 1, cur, .node l r =>
    evalTrie g 2 { cur with b1 := false } l + evalTrie g 2 { cur with b1 := true } r
  | 2, cur, .node l r =>
    evalTrie g 3 { cur with b2 := false } l + evalTrie g 3 { cur with b2 := true } r
  | 3, cur, .node l r =>
    evalTrie g 4 { cur with b3 := false } l + evalTrie g 4 { cur with b3 := true } r
  | 4, cur, .node l r =>
    evalTrie g 5 { cur with b4 := false } l + evalTrie g 5 { cur with b4 := true } r
  | 5, cur, .node l r =>
    evalTrie g 6 { cur with b5 := false } l + evalTrie g 6 { cur with b5 := true } r
  | 6, cur, .node l r =>
    evalTrie g 7 { cur with b6 := false } l + evalTrie g 7 { cur with b6 := true } r
  | 7, cur, .node l r =>
    evalTrie g 8 { cur with b7 := false } l + evalTrie g 8 { cur with b7 := true } r
  | _, _, _ => 0

private theorem WF_mkNode {d : Nat} (hd : d < 8) (b : Bool) {t : Trie8} (ht : Trie8.WF (d + 1) t) :
    Trie8.WF d (Trie8.mkNode b t) := by
  cases b
  · exact ⟨hd, ht, trivial⟩
  · exact ⟨hd, trivial, ht⟩

private theorem WF_singleton (m : Mask8) (v : Nat) : Trie8.WF 0 (Trie8.singleton m v) := by
  unfold Trie8.singleton
  exact WF_mkNode (by decide) _ (WF_mkNode (by decide) _ (WF_mkNode (by decide) _
    (WF_mkNode (by decide) _ (WF_mkNode (by decide) _ (WF_mkNode (by decide) _
      (WF_mkNode (by decide) _ (WF_mkNode (by decide) _ rfl)))))))

private theorem WF_add {d : Nat} {t1 t2 : Trie8} (h1 : Trie8.WF d t1) (h2 : Trie8.WF d t2) :
    Trie8.WF d (Trie8.add t1 t2) := by
  induction t1 generalizing d t2 with
  | zero => exact h2
  | val a =>
    cases t2 with
    | zero => exact h1
    | val b => exact h1
    | node _ _ => exact h1
  | node l1 r1 ihl ihr =>
    cases t2 with
    | zero => exact h1
    | val _ => exact h1
    | node l2 r2 => exact ⟨h1.1, ihl h1.2.1 h2.2.1, ihr h1.2.2 h2.2.2⟩

private theorem WF_applyMasksTrie (mz cb : Mask8) (cnt : Nat) (omList : List Mask8) :
    Trie8.WF 0 (applyMasksTrie mz cb cnt omList) := by
  induction omList with
  | nil => trivial
  | cons om oms ih =>
    simp only [applyMasksTrie]
    split
    · exact WF_add (WF_singleton _ _) ih
    · exact ih

private theorem WF_stepTrieGo (omList : List Mask8) (bMask : Mask8) (d : Nat) (cur : Mask8)
    (t : Trie8) (ht : Trie8.WF d t) :
    Trie8.WF 0 (stepTrieGo omList bMask d cur t) := by
  induction t generalizing d cur with
  | zero => trivial
  | val cnt => exact WF_applyMasksTrie _ _ _ _
  | node l r ihl ihr =>
    obtain ⟨hd, hl, hr⟩ := ht
    match d, hd with
    | 0, _ => exact WF_add (ihl 1 _ hl) (ihr 1 _ hr)
    | 1, _ => exact WF_add (ihl 2 _ hl) (ihr 2 _ hr)
    | 2, _ => exact WF_add (ihl 3 _ hl) (ihr 3 _ hr)
    | 3, _ => exact WF_add (ihl 4 _ hl) (ihr 4 _ hr)
    | 4, _ => exact WF_add (ihl 5 _ hl) (ihr 5 _ hr)
    | 5, _ => exact WF_add (ihl 6 _ hl) (ihr 6 _ hr)
    | 6, _ => exact WF_add (ihl 7 _ hl) (ihr 7 _ hr)
    | 7, _ => exact WF_add (ihl 8 _ hl) (ihr 8 _ hr)

private theorem evalTrie_add (g : Mask8 → Nat) (d : Nat) (cur : Mask8) {t1 t2 : Trie8}
    (h1 : Trie8.WF d t1) (h2 : Trie8.WF d t2) :
    evalTrie g d cur (Trie8.add t1 t2) = evalTrie g d cur t1 + evalTrie g d cur t2 := by
  induction t1 generalizing d cur t2 with
  | zero => simp [Trie8.add, evalTrie]
  | val a =>
    cases t2 with
    | zero => simp [Trie8.add, evalTrie]
    | val b => simp only [Trie8.add, evalTrie, Nat.add_mul]
    | node _ _ => have : d = 8 := h1; have : d < 8 := h2.1; omega
  | node l1 r1 ihl ihr =>
    cases t2 with
    | zero => simp [Trie8.add, evalTrie]
    | val _ => have : d < 8 := h1.1; have : d = 8 := h2; omega
    | node l2 r2 =>
      obtain ⟨hd, hl1, hr1⟩ := h1
      obtain ⟨_, hl2, hr2⟩ := h2
      match d, hd with
      | 0, _ => simp only [Trie8.add, evalTrie, ihl 1 _ hl1 hl2, ihr 1 _ hr1 hr2]; omega
      | 1, _ => simp only [Trie8.add, evalTrie, ihl 2 _ hl1 hl2, ihr 2 _ hr1 hr2]; omega
      | 2, _ => simp only [Trie8.add, evalTrie, ihl 3 _ hl1 hl2, ihr 3 _ hr1 hr2]; omega
      | 3, _ => simp only [Trie8.add, evalTrie, ihl 4 _ hl1 hl2, ihr 4 _ hr1 hr2]; omega
      | 4, _ => simp only [Trie8.add, evalTrie, ihl 5 _ hl1 hl2, ihr 5 _ hr1 hr2]; omega
      | 5, _ => simp only [Trie8.add, evalTrie, ihl 6 _ hl1 hl2, ihr 6 _ hr1 hr2]; omega
      | 6, _ => simp only [Trie8.add, evalTrie, ihl 7 _ hl1 hl2, ihr 7 _ hr1 hr2]; omega
      | 7, _ => simp only [Trie8.add, evalTrie, ihl 8 _ hl1 hl2, ihr 8 _ hr1 hr2]; omega

private theorem evalTrie_singleton (g : Mask8 → Nat) (m : Mask8) (v : Nat) :
    evalTrie g 0 Mask8.allFalse (Trie8.singleton m v) = v * g m := by
  have mk0 : ∀ b c t, evalTrie g 0 c (Trie8.mkNode b t) = evalTrie g 1 { c with b0 := b } t := fun b c t => by cases b <;> simp [Trie8.mkNode, evalTrie]
  have mk1 : ∀ b c t, evalTrie g 1 c (Trie8.mkNode b t) = evalTrie g 2 { c with b1 := b } t := fun b c t => by cases b <;> simp [Trie8.mkNode, evalTrie]
  have mk2 : ∀ b c t, evalTrie g 2 c (Trie8.mkNode b t) = evalTrie g 3 { c with b2 := b } t := fun b c t => by cases b <;> simp [Trie8.mkNode, evalTrie]
  have mk3 : ∀ b c t, evalTrie g 3 c (Trie8.mkNode b t) = evalTrie g 4 { c with b3 := b } t := fun b c t => by cases b <;> simp [Trie8.mkNode, evalTrie]
  have mk4 : ∀ b c t, evalTrie g 4 c (Trie8.mkNode b t) = evalTrie g 5 { c with b4 := b } t := fun b c t => by cases b <;> simp [Trie8.mkNode, evalTrie]
  have mk5 : ∀ b c t, evalTrie g 5 c (Trie8.mkNode b t) = evalTrie g 6 { c with b5 := b } t := fun b c t => by cases b <;> simp [Trie8.mkNode, evalTrie]
  have mk6 : ∀ b c t, evalTrie g 6 c (Trie8.mkNode b t) = evalTrie g 7 { c with b6 := b } t := fun b c t => by cases b <;> simp [Trie8.mkNode, evalTrie]
  have mk7 : ∀ b c t, evalTrie g 7 c (Trie8.mkNode b t) = evalTrie g 8 { c with b7 := b } t := fun b c t => by cases b <;> simp [Trie8.mkNode, evalTrie]
  unfold Trie8.singleton
  rw [mk0, mk1, mk2, mk3, mk4, mk5, mk6, mk7]
  cases m; rfl

private theorem evalTrie_applyMasksTrie (g : Mask8 → Nat) (mz cb : Mask8) (cnt : Nat) (omList : List Mask8) :
    evalTrie g 0 Mask8.allFalse (applyMasksTrie mz cb cnt omList) = cnt * sumOM omList mz cb g := by
  induction omList with
  | nil => simp [applyMasksTrie, evalTrie, sumOM]
  | cons om oms ih =>
    simp only [applyMasksTrie, sumOM]
    cases h : mz.disjoint om
    · simp only [Bool.false_eq_true, ite_false, Nat.zero_add]; exact ih
    · simp only [ite_true]
      rw [evalTrie_add g 0 Mask8.allFalse (WF_singleton _ _) (WF_applyMasksTrie _ _ _ _),
          evalTrie_singleton, ih, Nat.mul_add]

private theorem evalTrie_stepTrieGo (omList : List Mask8) (bMask : Mask8) (f_hi f_lo : Mask8 → Nat)
    (hstep : ∀ t, f_hi t = sumOM omList (Mask8.mustZero t bMask) (Mask8.canBranch t bMask) f_lo)
    (d : Nat) (cur : Mask8) (tr : Trie8) (htr : Trie8.WF d tr) :
    evalTrie f_lo 0 Mask8.allFalse (stepTrieGo omList bMask d cur tr) = evalTrie f_hi d cur tr := by
  induction tr generalizing d cur with
  | zero => simp [stepTrieGo, evalTrie]
  | val cnt =>
    simp only [stepTrieGo, evalTrie]
    rw [evalTrie_applyMasksTrie, ← hstep cur]
  | node l r ihl ihr =>
    obtain ⟨hd, hl, hr⟩ := htr
    match d, hd with
    | 0, _ =>
      simp only [stepTrieGo, evalTrie]
      rw [evalTrie_add f_lo 0 Mask8.allFalse (WF_stepTrieGo _ _ _ _ _ hl) (WF_stepTrieGo _ _ _ _ _ hr),
          ihl 1 _ hl, ihr 1 _ hr]
    | 1, _ =>
      simp only [stepTrieGo, evalTrie]
      rw [evalTrie_add f_lo 0 Mask8.allFalse (WF_stepTrieGo _ _ _ _ _ hl) (WF_stepTrieGo _ _ _ _ _ hr),
          ihl 2 _ hl, ihr 2 _ hr]
    | 2, _ =>
      simp only [stepTrieGo, evalTrie]
      rw [evalTrie_add f_lo 0 Mask8.allFalse (WF_stepTrieGo _ _ _ _ _ hl) (WF_stepTrieGo _ _ _ _ _ hr),
          ihl 3 _ hl, ihr 3 _ hr]
    | 3, _ =>
      simp only [stepTrieGo, evalTrie]
      rw [evalTrie_add f_lo 0 Mask8.allFalse (WF_stepTrieGo _ _ _ _ _ hl) (WF_stepTrieGo _ _ _ _ _ hr),
          ihl 4 _ hl, ihr 4 _ hr]
    | 4, _ =>
      simp only [stepTrieGo, evalTrie]
      rw [evalTrie_add f_lo 0 Mask8.allFalse (WF_stepTrieGo _ _ _ _ _ hl) (WF_stepTrieGo _ _ _ _ _ hr),
          ihl 5 _ hl, ihr 5 _ hr]
    | 5, _ =>
      simp only [stepTrieGo, evalTrie]
      rw [evalTrie_add f_lo 0 Mask8.allFalse (WF_stepTrieGo _ _ _ _ _ hl) (WF_stepTrieGo _ _ _ _ _ hr),
          ihl 6 _ hl, ihr 6 _ hr]
    | 6, _ =>
      simp only [stepTrieGo, evalTrie]
      rw [evalTrie_add f_lo 0 Mask8.allFalse (WF_stepTrieGo _ _ _ _ _ hl) (WF_stepTrieGo _ _ _ _ _ hr),
          ihl 7 _ hl, ihr 7 _ hr]
    | 7, _ =>
      simp only [stepTrieGo, evalTrie]
      rw [evalTrie_add f_lo 0 Mask8.allFalse (WF_stepTrieGo _ _ _ _ _ hl) (WF_stepTrieGo _ _ _ _ _ hr),
          ihl 8 _ hl, ihr 8 _ hr]

private theorem evalTrie_zero_when_nonzero (g : Mask8 → Nat)
    (hg : ∀ m, g m = if m.isZero then 1 else 0)
    (d : Nat) (cur : Mask8) (tr : Trie8) (htr : Trie8.WF d tr)
    (hbad : (d ≥ 1 ∧ cur.b0 = true) ∨ (d ≥ 2 ∧ cur.b1 = true) ∨ (d ≥ 3 ∧ cur.b2 = true) ∨
            (d ≥ 4 ∧ cur.b3 = true) ∨ (d ≥ 5 ∧ cur.b4 = true) ∨ (d ≥ 6 ∧ cur.b5 = true) ∨
            (d ≥ 7 ∧ cur.b6 = true) ∨ (d ≥ 8 ∧ cur.b7 = true)) :
    evalTrie g d cur tr = 0 := by
  induction tr generalizing d cur with
  | zero => rfl
  | val cnt =>
    have hd : d = 8 := htr
    simp only [evalTrie, hg]
    have hnz : cur.isZero = false := by
      unfold Mask8.isZero
      rcases hbad with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
    simp [hnz]
  | node l r ihl ihr =>
    obtain ⟨hd, hl, hr⟩ := htr
    match d, hd with
    | 0, _ => omega
    | 1, _ =>
      have hb0 : cur.b0 = true := by rcases hbad with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | omega
      simp only [evalTrie]
      rw [ihl 2 { cur with b1 := false } hl (Or.inl ⟨by decide, hb0⟩), ihr 2 { cur with b1 := true } hr (Or.inl ⟨by decide, hb0⟩)]
    | 2, _ =>
      simp only [evalTrie]
      rcases hbad with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · rw [ihl 3 { cur with b2 := false } hl (Or.inl ⟨by decide, h⟩), ihr 3 { cur with b2 := true } hr (Or.inl ⟨by decide, h⟩)]
      · rw [ihl 3 { cur with b2 := false } hl (Or.inr (Or.inl ⟨by decide, h⟩)), ihr 3 { cur with b2 := true } hr (Or.inr (Or.inl ⟨by decide, h⟩))]
      all_goals omega
    | 3, _ =>
      simp only [evalTrie]
      rcases hbad with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · rw [ihl 4 { cur with b3 := false } hl (Or.inl ⟨by decide, h⟩), ihr 4 { cur with b3 := true } hr (Or.inl ⟨by decide, h⟩)]
      · rw [ihl 4 { cur with b3 := false } hl (Or.inr (Or.inl ⟨by decide, h⟩)), ihr 4 { cur with b3 := true } hr (Or.inr (Or.inl ⟨by decide, h⟩))]
      · rw [ihl 4 { cur with b3 := false } hl (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩))), ihr 4 { cur with b3 := true } hr (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩)))]
      all_goals omega
    | 4, _ =>
      simp only [evalTrie]
      rcases hbad with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · rw [ihl 5 { cur with b4 := false } hl (Or.inl ⟨by decide, h⟩), ihr 5 { cur with b4 := true } hr (Or.inl ⟨by decide, h⟩)]
      · rw [ihl 5 { cur with b4 := false } hl (Or.inr (Or.inl ⟨by decide, h⟩)), ihr 5 { cur with b4 := true } hr (Or.inr (Or.inl ⟨by decide, h⟩))]
      · rw [ihl 5 { cur with b4 := false } hl (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩))), ihr 5 { cur with b4 := true } hr (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩)))]
      · rw [ihl 5 { cur with b4 := false } hl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩)))), ihr 5 { cur with b4 := true } hr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩))))]
      all_goals omega
    | 5, _ =>
      simp only [evalTrie]
      rcases hbad with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · rw [ihl 6 { cur with b5 := false } hl (Or.inl ⟨by decide, h⟩), ihr 6 { cur with b5 := true } hr (Or.inl ⟨by decide, h⟩)]
      · rw [ihl 6 { cur with b5 := false } hl (Or.inr (Or.inl ⟨by decide, h⟩)), ihr 6 { cur with b5 := true } hr (Or.inr (Or.inl ⟨by decide, h⟩))]
      · rw [ihl 6 { cur with b5 := false } hl (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩))), ihr 6 { cur with b5 := true } hr (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩)))]
      · rw [ihl 6 { cur with b5 := false } hl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩)))), ihr 6 { cur with b5 := true } hr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩))))]
      · rw [ihl 6 { cur with b5 := false } hl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩))))), ihr 6 { cur with b5 := true } hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩)))))]
      all_goals omega
    | 6, _ =>
      simp only [evalTrie]
      rcases hbad with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · rw [ihl 7 { cur with b6 := false } hl (Or.inl ⟨by decide, h⟩), ihr 7 { cur with b6 := true } hr (Or.inl ⟨by decide, h⟩)]
      · rw [ihl 7 { cur with b6 := false } hl (Or.inr (Or.inl ⟨by decide, h⟩)), ihr 7 { cur with b6 := true } hr (Or.inr (Or.inl ⟨by decide, h⟩))]
      · rw [ihl 7 { cur with b6 := false } hl (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩))), ihr 7 { cur with b6 := true } hr (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩)))]
      · rw [ihl 7 { cur with b6 := false } hl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩)))), ihr 7 { cur with b6 := true } hr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩))))]
      · rw [ihl 7 { cur with b6 := false } hl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩))))), ihr 7 { cur with b6 := true } hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩)))))]
      · rw [ihl 7 { cur with b6 := false } hl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩)))))), ihr 7 { cur with b6 := true } hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩))))))]
      all_goals omega
    | 7, _ =>
      simp only [evalTrie]
      rcases hbad with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · rw [ihl 8 { cur with b7 := false } hl (Or.inl ⟨by decide, h⟩), ihr 8 { cur with b7 := true } hr (Or.inl ⟨by decide, h⟩)]
      · rw [ihl 8 { cur with b7 := false } hl (Or.inr (Or.inl ⟨by decide, h⟩)), ihr 8 { cur with b7 := true } hr (Or.inr (Or.inl ⟨by decide, h⟩))]
      · rw [ihl 8 { cur with b7 := false } hl (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩))), ihr 8 { cur with b7 := true } hr (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩)))]
      · rw [ihl 8 { cur with b7 := false } hl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩)))), ihr 8 { cur with b7 := true } hr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩))))]
      · rw [ihl 8 { cur with b7 := false } hl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩))))), ihr 8 { cur with b7 := true } hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩)))))]
      · rw [ihl 8 { cur with b7 := false } hl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩)))))), ihr 8 { cur with b7 := true } hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩))))))]
      · rw [ihl 8 { cur with b7 := false } hl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩))))))), ihr 8 { cur with b7 := true } hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, h⟩)))))))]
      all_goals omega

private theorem evalTrie_lookupZero_aux (g : Mask8 → Nat) (hg : ∀ m, g m = if m.isZero then 1 else 0)
    (d : Nat) (tr : Trie8) (htr : Trie8.WF d tr) :
    evalTrie g d Mask8.allFalse tr = Trie8.lookupZero tr := by
  induction tr generalizing d with
  | zero => rfl
  | val cnt =>
    have h0 : Mask8.allFalse.isZero = true := rfl
    simp [evalTrie, Trie8.lookupZero, hg, h0]
  | node l r ihl ihr =>
    obtain ⟨hd, hl, hr⟩ := htr
    have hall : ∀ x : Bool, x = false → ({ Mask8.allFalse with b0 := x } : Mask8) = Mask8.allFalse := by
      intro x hx; subst hx; rfl
    match d, hd with
    | 0, _ =>
      have hr0 := evalTrie_zero_when_nonzero g hg 1 { Mask8.allFalse with b0 := true } r hr (Or.inl ⟨by decide, rfl⟩)
      simp only [evalTrie, Trie8.lookupZero, hr0, Nat.add_zero]
      exact ihl 1 hl
    | 1, _ =>
      have hr0 := evalTrie_zero_when_nonzero g hg 2 { Mask8.allFalse with b1 := true } r hr (Or.inr (Or.inl ⟨by decide, rfl⟩))
      simp only [evalTrie, Trie8.lookupZero, hr0, Nat.add_zero]
      exact ihl 2 hl
    | 2, _ =>
      have hr0 := evalTrie_zero_when_nonzero g hg 3 { Mask8.allFalse with b2 := true } r hr (Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩)))
      simp only [evalTrie, Trie8.lookupZero, hr0, Nat.add_zero]
      exact ihl 3 hl
    | 3, _ =>
      have hr0 := evalTrie_zero_when_nonzero g hg 4 { Mask8.allFalse with b3 := true } r hr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩))))
      simp only [evalTrie, Trie8.lookupZero, hr0, Nat.add_zero]
      exact ihl 4 hl
    | 4, _ =>
      have hr0 := evalTrie_zero_when_nonzero g hg 5 { Mask8.allFalse with b4 := true } r hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩)))))
      simp only [evalTrie, Trie8.lookupZero, hr0, Nat.add_zero]
      exact ihl 5 hl
    | 5, _ =>
      have hr0 := evalTrie_zero_when_nonzero g hg 6 { Mask8.allFalse with b5 := true } r hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩))))))
      simp only [evalTrie, Trie8.lookupZero, hr0, Nat.add_zero]
      exact ihl 6 hl
    | 6, _ =>
      have hr0 := evalTrie_zero_when_nonzero g hg 7 { Mask8.allFalse with b6 := true } r hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩)))))))
      simp only [evalTrie, Trie8.lookupZero, hr0, Nat.add_zero]
      exact ihl 7 hl
    | 7, _ =>
      have hr0 := evalTrie_zero_when_nonzero g hg 8 { Mask8.allFalse with b7 := true } r hr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by decide, rfl⟩)))))))
      simp only [evalTrie, Trie8.lookupZero, hr0, Nat.add_zero]
      exact ihl 8 hl

/-- Master Trie8 Automaton Soundness Theorem! -/
public theorem runAuto8_eq (omList : List Mask8) (initMask : Mask8)
    (x0 x1 x2 x3 x4 x5 x6 x7 nbits : Nat) (f : Nat → Mask8 → Nat)
    (hbase : ∀ t, f 0 t = if t.isZero then 1 else 0)
    (hstep : ∀ k t, f (k + 1) t =
      sumOM omList (Mask8.mustZero t (bitMask8 k x0 x1 x2 x3 x4 x5 x6 x7))
                   (Mask8.canBranch t (bitMask8 k x0 x1 x2 x3 x4 x5 x6 x7)) (f k)) :
    runAuto8 omList initMask x0 x1 x2 x3 x4 x5 x6 x7 nbits = f nbits initMask := by
  have hgo : ∀ k tr, Trie8.WF 0 tr →
      Trie8.lookupZero (runAutoGo8 omList x0 x1 x2 x3 x4 x5 x6 x7 k tr) = evalTrie (f k) 0 Mask8.allFalse tr := by
    intro k
    induction k with
    | zero =>
      intro tr htr
      simp only [runAutoGo8]
      exact (evalTrie_lookupZero_aux (f 0) hbase 0 tr htr).symm
    | succ j ih =>
      intro tr htr
      simp only [runAutoGo8]
      rw [ih _ (WF_stepTrieGo _ _ 0 Mask8.allFalse tr htr)]
      exact evalTrie_stepTrieGo omList _ (f (j + 1)) (f j) (hstep j) 0 Mask8.allFalse tr htr
  unfold runAuto8
  rw [hgo nbits (Trie8.singleton initMask 1) (WF_singleton initMask 1), evalTrie_singleton, Nat.one_mul]

/-- Exact 1-bit splitting identity for a single tight constraint `¬t ∨ w < x % 2^(k+1)`. -/
private theorem bit_cond_step {k w x : Nat} {t om : Bool} (hw : w < 2 ^ k) :
    ((t = false ∨ (if om then 1 else 0) * 2 ^ k + w < x % (2 ^ (k + 1))) ↔
     (!(t && !(getBitNat x k) && om) = true ∧
      (((t && !(getBitNat x k)) || ((t && getBitNat x k) && om)) = false ∨ w < x % (2 ^ k)))) := by
  have hsplit : x % (2 ^ (k + 1)) = (if getBitNat x k then 1 else 0) * 2 ^ k + x % (2 ^ k) := by
    unfold getBitNat
    have hp : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have hdiv : x % (2 ^ k * 2) = (x / 2 ^ k % 2) * 2 ^ k + x % 2 ^ k := by
      have h1 := Nat.div_add_mod x (2 ^ k)
      have h2 := Nat.div_add_mod (x / 2 ^ k) 2
      have hlt : x % 2 ^ k < 2 ^ k := Nat.mod_lt x (Nat.two_pow_pos k)
      have hrem : (x / 2 ^ k % 2) * 2 ^ k + x % 2 ^ k < 2 ^ k * 2 := by
        have hm2 : x / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
        have hm1 : x / 2 ^ k % 2 ≤ 1 := Nat.le_of_lt_succ hm2
        have hmul : (x / 2 ^ k % 2) * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ hm1
        omega
      have heq : x = (x / 2 ^ k / 2) * (2 ^ k * 2) + ((x / 2 ^ k % 2) * 2 ^ k + x % 2 ^ k) := by
        calc x = 2 ^ k * (x / 2 ^ k) + x % 2 ^ k := (Nat.div_add_mod x (2 ^ k)).symm
          _ = 2 ^ k * (2 * (x / 2 ^ k / 2) + x / 2 ^ k % 2) + x % 2 ^ k := by rw [h2]
          _ = 2 ^ k * (2 * (x / 2 ^ k / 2)) + 2 ^ k * (x / 2 ^ k % 2) + x % 2 ^ k := by rw [Nat.mul_add]
          _ = (x / 2 ^ k / 2) * (2 ^ k * 2) + ((x / 2 ^ k % 2) * 2 ^ k + x % 2 ^ k) := by
              rw [Nat.add_assoc]; congr 1
              · ac_rfl
              · rw [Nat.mul_comm]
      conv => lhs; rw [heq]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem]
    rw [hp, hdiv]
    have hm2 : x / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by decide)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm2) with h0 | h1
    · have hz : x / 2 ^ k % 2 = 0 := by omega
      simp [hz]
    · simp [h1]
  have hrm : x % (2 ^ k) < 2 ^ k := Nat.mod_lt x (Nat.two_pow_pos k)
  rw [hsplit]
  cases t <;> cases hb : getBitNat x k <;> cases om <;> simp <;> omega

private theorem getBitNat_zero (k : Nat) : getBitNat 0 k = false := by
  unfold getBitNat; simp

private theorem ind_and_guard (g : Bool) (P : Prop) [Decidable P] :
    ind (decide (g = true ∧ P)) = if g then ind (decide P) else 0 := by
  cases g <;> simp [ind]

private theorem xor_hi_lo {k a b : Nat} {ta tb : Bool} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    ((if ta then 1 else 0) * 2 ^ k + a) ^^^ ((if tb then 1 else 0) * 2 ^ k + b) =
      (if xor ta tb then 1 else 0) * 2 ^ k + (a ^^^ b) := by
  rw [xor_mul_pow2_add k _ _ ha hb]
  cases ta <;> cases tb <;> rfl

private theorem xor3_hi_lo {k a b c : Nat} {ta tb tc : Bool}
    (ha : a < 2 ^ k) (hb : b < 2 ^ k) (hc : c < 2 ^ k) :
    ((if ta then 1 else 0) * 2 ^ k + a) ^^^ ((if tb then 1 else 0) * 2 ^ k + b) ^^^ ((if tc then 1 else 0) * 2 ^ k + c) =
      (if xor (xor ta tb) tc then 1 else 0) * 2 ^ k + (a ^^^ b ^^^ c) := by
  rw [xor_hi_lo ha hb, xor_hi_lo (xor_lt_pow2 ha hb) hc]

private theorem bx_ff : xor false false = false := rfl
private theorem bx_ft : xor false true = true := rfl
private theorem bx_tf : xor true false = true := rfl
private theorem bx_tt : xor true true = false := rfl

private theorem sumRange_split_pow2 (k : Nat) (f : Nat → Nat) :
    sumRange (2 ^ (k + 1)) f =
      sumRange (2 ^ k) (fun r => f ((if false then 1 else 0) * 2 ^ k + r)) +
      sumRange (2 ^ k) (fun r => f ((if true then 1 else 0) * 2 ^ k + r)) := by
  have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
  rw [hp, sumRange_split]; simp

/-- Generalized tight-mask sum for `F2`. -/
private def G2 (x0 x1 x2 : Nat) (k : Nat) (t : Mask8) : Nat :=
  if t.b3 || t.b4 || t.b5 || t.b6 || t.b7 then 0 else
  sumRange (2 ^ k) fun w0 => sumRange (2 ^ k) fun w1 =>
    ind (decide ((t.b0 = false ∨ w0 < x0 % 2 ^ k) ∧
                 (t.b1 = false ∨ w1 < x1 % 2 ^ k) ∧
                 (t.b2 = false ∨ (w0 ^^^ w1) < x2 % 2 ^ k)))

public theorem F2_auto_eq_F2 {n u2 u3 : Nat} (h23 : u2 ≤ u3) (h3n : u3 ≤ 2 ^ n) (h3lt : u3 < 2 ^ 64) :
    F2_auto u2 u3 = F2 n u2 u3 := by
  have hbl : u3 < 2 ^ bitLen u3 := bitLen_lt h3lt
  have h2bl : u2 < 2 ^ bitLen u3 := Nat.lt_of_le_of_lt h23 hbl
  have hbase : ∀ t, G2 u2 u3 u3 0 t = if t.isZero then 1 else 0 := by
    intro ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
    unfold G2 Mask8.isZero
    simp only [Nat.pow_zero, Nat.mod_one, sumRange, Nat.zero_add, Nat.not_lt_zero, or_false, ind]
    cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;>
      cases b0 <;> cases b1 <;> cases b2 <;> simp
  have hstep : ∀ k t, G2 u2 u3 u3 (k + 1) t =
      sumOM f2OMList (Mask8.mustZero t (bitMask8 k u2 u3 u3 0 0 0 0 0))
                     (Mask8.canBranch t (bitMask8 k u2 u3 u3 0 0 0 0 0)) (G2 u2 u3 u3 k) := by
    intro k t
    by_cases hhi : (t.b3 || t.b4 || t.b5 || t.b6 || t.b7) = true
    · have hL : G2 u2 u3 u3 (k + 1) t = 0 := by simp [G2, hhi]
      rw [hL]
      have hterm : ∀ om : Mask8, G2 u2 u3 u3 k (Mask8.nextState (Mask8.mustZero t (bitMask8 k u2 u3 u3 0 0 0 0 0))
          (Mask8.canBranch t (bitMask8 k u2 u3 u3 0 0 0 0 0)) om) = 0 := by
        intro om; unfold G2; simp only [Mask8.nextState, Mask8.mustZero, bitMask8, getBitNat_zero, Bool.not_false, Bool.and_true]
        have hor : ∀ y3 y4 y5 y6 y7 : Bool, ((t.b3 || y3) || (t.b4 || y4) || (t.b5 || y5) || (t.b6 || y6) || (t.b7 || y7)) = true := by
          intro y3 y4 y5 y6 y7; revert hhi; cases t.b3 <;> cases t.b4 <;> cases t.b5 <;> cases t.b6 <;> cases t.b7 <;> simp
        simp [hor]
      simp [f2OMList, sumOM, hterm]
    · have hhi' : t.b3 = false ∧ t.b4 = false ∧ t.b5 = false ∧ t.b6 = false ∧ t.b7 = false := by
        revert hhi; cases t.b3 <;> cases t.b4 <;> cases t.b5 <;> cases t.b6 <;> cases t.b7 <;> simp
      have hcell : ∀ (ta tb : Bool),
          (sumRange (2 ^ k) fun r0 => sumRange (2 ^ k) fun r1 =>
            ind (decide ((t.b0 = false ∨ (if ta then 1 else 0) * 2 ^ k + r0 < u2 % 2 ^ (k + 1)) ∧
                         (t.b1 = false ∨ (if tb then 1 else 0) * 2 ^ k + r1 < u3 % 2 ^ (k + 1)) ∧
                         (t.b2 = false ∨ (((if ta then 1 else 0) * 2 ^ k + r0) ^^^ ((if tb then 1 else 0) * 2 ^ k + r1)) < u3 % 2 ^ (k + 1))))) =
          if (Mask8.mustZero t (bitMask8 k u2 u3 u3 0 0 0 0 0)).disjoint (mkM ta tb (xor ta tb) false false false false false) then
            G2 u2 u3 u3 k (Mask8.nextState (Mask8.mustZero t (bitMask8 k u2 u3 u3 0 0 0 0 0))
              (Mask8.canBranch t (bitMask8 k u2 u3 u3 0 0 0 0 0)) (mkM ta tb (xor ta tb) false false false false false))
          else 0 := by
        intro ta tb
        generalize hom : mkM ta tb (xor ta tb) false false false false false = om
        generalize hmz : Mask8.mustZero t (bitMask8 k u2 u3 u3 0 0 0 0 0) = mz
        generalize hcb : Mask8.canBranch t (bitMask8 k u2 u3 u3 0 0 0 0 0) = cb
        have hns_hi : ((Mask8.nextState mz cb om).b3 || (Mask8.nextState mz cb om).b4 ||
            (Mask8.nextState mz cb om).b5 || (Mask8.nextState mz cb om).b6 || (Mask8.nextState mz cb om).b7) = false := by
          rw [← hmz, ← hcb, ← hom]; simp [Mask8.nextState, Mask8.mustZero, Mask8.canBranch, hhi']
        have hdisj : mz.disjoint om = (!(t.b0 && !(getBitNat u2 k) && ta) && !(t.b1 && !(getBitNat u3 k) && tb) && !(t.b2 && !(getBitNat u3 k) && xor ta tb)) := by
          rw [← hmz, ← hom]; simp [Mask8.disjoint, mkM, Mask8.mustZero, bitMask8, Bool.and_assoc]
        have hterm : ∀ r0, r0 < 2 ^ k → ∀ r1, r1 < 2 ^ k →
            ind (decide ((t.b0 = false ∨ (if ta then 1 else 0) * 2 ^ k + r0 < u2 % 2 ^ (k + 1)) ∧
                         (t.b1 = false ∨ (if tb then 1 else 0) * 2 ^ k + r1 < u3 % 2 ^ (k + 1)) ∧
                         (t.b2 = false ∨ (((if ta then 1 else 0) * 2 ^ k + r0) ^^^ ((if tb then 1 else 0) * 2 ^ k + r1)) < u3 % 2 ^ (k + 1)))) =
            if mz.disjoint om then
              ind (decide (((Mask8.nextState mz cb om).b0 = false ∨ r0 < u2 % 2 ^ k) ∧
                           ((Mask8.nextState mz cb om).b1 = false ∨ r1 < u3 % 2 ^ k) ∧
                           ((Mask8.nextState mz cb om).b2 = false ∨ (r0 ^^^ r1) < u3 % 2 ^ k)))
            else 0 := by
          intro r0 hr0 r1 hr1
          rw [xor_hi_lo hr0 hr1, ← ind_and_guard]
          congr 1; apply decide_eq_decide.mpr
          rw [bit_cond_step hr0, bit_cond_step hr1, bit_cond_step (xor_lt_pow2 hr0 hr1), hdisj, ← hmz, ← hcb, ← hom]
          simp only [Mask8.nextState, mkM, Mask8.mustZero, Mask8.canBranch, bitMask8, Bool.and_eq_true]
          exact ⟨fun ⟨⟨g0, p0⟩, ⟨g1, p1⟩, ⟨g2, p2⟩⟩ => ⟨⟨⟨g0, g1⟩, g2⟩, p0, p1, p2⟩,
                 fun ⟨⟨⟨g0, g1⟩, g2⟩, p0, p1, p2⟩ => ⟨⟨g0, p0⟩, ⟨g1, p1⟩, ⟨g2, p2⟩⟩⟩
        cases hd : mz.disjoint om
        · simp only [Bool.false_eq_true, ite_false]
          apply sumRange_eq_zero; intro r0 hr0; apply sumRange_eq_zero; intro r1 hr1
          simpa [hd] using hterm r0 hr0 r1 hr1
        · simp only [ite_true, G2, hns_hi, Bool.false_eq_true, ite_false]
          apply sumRange_congr; intro r0 hr0; apply sumRange_congr; intro r1 hr1
          simpa [hd] using hterm r0 hr0 r1 hr1
      simp only [G2, hhi'.1, hhi'.2.1, hhi'.2.2.1, hhi'.2.2.2.1, hhi'.2.2.2.2, Bool.or_false, Bool.false_eq_true, ite_false]
      have split2 : ∀ P : Nat → Nat → Nat,
          (sumRange (2 ^ (k + 1)) fun w0 => sumRange (2 ^ (k + 1)) fun w1 => P w0 w1) =
          (sumRange (2 ^ k) fun r0 => sumRange (2 ^ k) fun r1 => P ((if false then 1 else 0) * 2 ^ k + r0) ((if false then 1 else 0) * 2 ^ k + r1)) +
          (sumRange (2 ^ k) fun r0 => sumRange (2 ^ k) fun r1 => P ((if true then 1 else 0) * 2 ^ k + r0) ((if false then 1 else 0) * 2 ^ k + r1)) +
          (sumRange (2 ^ k) fun r0 => sumRange (2 ^ k) fun r1 => P ((if false then 1 else 0) * 2 ^ k + r0) ((if true then 1 else 0) * 2 ^ k + r1)) +
          (sumRange (2 ^ k) fun r0 => sumRange (2 ^ k) fun r1 => P ((if true then 1 else 0) * 2 ^ k + r0) ((if true then 1 else 0) * 2 ^ k + r1)) := by
        intro P; rw [sumRange_split_pow2]
        have s1 : ∀ x0, sumRange (2 ^ (k + 1)) (fun w1 => P x0 w1) =
            sumRange (2 ^ k) (fun r1 => P x0 ((if false then 1 else 0) * 2 ^ k + r1)) +
            sumRange (2 ^ k) (fun r1 => P x0 ((if true then 1 else 0) * 2 ^ k + r1)) := fun x0 => sumRange_split_pow2 k _
        simp only [s1, sumRange_add]; omega
      rw [split2]
      rw [hcell false false, hcell true false, hcell false true, hcell true true]
      simp only [f2OMList, sumOM, Nat.add_zero, bx_ff, bx_ft, bx_tf, bx_tt]
      omega
  have hauto := runAuto8_eq f2OMList (mkM true true true false false false false false) u2 u3 u3 0 0 0 0 0 (bitLen u3) (G2 u2 u3 u3) hbase hstep
  have hG2 : G2 u2 u3 u3 (bitLen u3) (mkM true true true false false false false false) = F2 (bitLen u3) u2 u3 := by
    unfold G2 F2 mkM
    simp only [Bool.or_false, Bool.false_eq_true, ite_false, Nat.mod_eq_of_lt h2bl, Nat.mod_eq_of_lt hbl]
    apply sumRange_congr; intro w2 _; apply sumRange_congr; intro w3 _
    simp
  have hdim : F2 (bitLen u3) u2 u3 = F2 n u2 u3 := by
    let M := Nat.max n (bitLen u3)
    have h1 : F2 M u2 u3 = F2 (bitLen u3) u2 u3 := F2_dim_indep (Nat.le_max_right _ _) (Nat.le_of_lt h2bl) (Nat.le_of_lt hbl)
    have h2 : F2 M u2 u3 = F2 n u2 u3 := F2_dim_indep (Nat.le_max_left _ _) (Nat.le_trans h23 h3n) h3n
    rw [← h1, h2]
  unfold F2_auto; rw [hauto, hG2, hdim]

/-- Generalized tight-mask sum for `F3`. -/
private def G3 (x0 x1 x2 x3 : Nat) (k : Nat) (t : Mask8) : Nat :=
  if t.b4 || t.b5 || t.b6 || t.b7 then 0 else
  sumRange (2 ^ k) fun w0 => sumRange (2 ^ k) fun w1 => sumRange (2 ^ k) fun w2 =>
    ind (decide ((t.b0 = false ∨ w0 < x0 % 2 ^ k) ∧
                 (t.b1 = false ∨ w1 < x1 % 2 ^ k) ∧
                 (t.b2 = false ∨ w2 < x2 % 2 ^ k) ∧
                 (t.b3 = false ∨ (w0 ^^^ w1 ^^^ w2) < x3 % 2 ^ k)))

public theorem F3_auto_eq_F3 {n a0 a1 a2 : Nat} (h01 : a0 ≤ a1) (h12 : a1 ≤ a2) (h2n : a2 ≤ 2 ^ n) (h2lt : a2 < 2 ^ 64) :
    F3_auto a0 a1 a2 = F3 n a0 a1 a2 := by
  have hbl : a2 < 2 ^ bitLen a2 := bitLen_lt h2lt
  have h1bl : a1 < 2 ^ bitLen a2 := Nat.lt_of_le_of_lt h12 hbl
  have h0bl : a0 < 2 ^ bitLen a2 := Nat.lt_of_le_of_lt h01 h1bl
  have hbase : ∀ t, G3 a0 a1 a2 a2 0 t = if t.isZero then 1 else 0 := by
    intro ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
    unfold G3 Mask8.isZero
    simp only [Nat.pow_zero, Nat.mod_one, sumRange, Nat.zero_add, Nat.not_lt_zero, or_false, ind]
    cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;>
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp
  have hstep : ∀ k t, G3 a0 a1 a2 a2 (k + 1) t =
      sumOM f3OMList (Mask8.mustZero t (bitMask8 k a0 a1 a2 a2 0 0 0 0))
                     (Mask8.canBranch t (bitMask8 k a0 a1 a2 a2 0 0 0 0)) (G3 a0 a1 a2 a2 k) := by
    intro k t
    by_cases hhi : (t.b4 || t.b5 || t.b6 || t.b7) = true
    · have hL : G3 a0 a1 a2 a2 (k + 1) t = 0 := by simp [G3, hhi]
      rw [hL]
      have hterm : ∀ om : Mask8, G3 a0 a1 a2 a2 k (Mask8.nextState (Mask8.mustZero t (bitMask8 k a0 a1 a2 a2 0 0 0 0))
          (Mask8.canBranch t (bitMask8 k a0 a1 a2 a2 0 0 0 0)) om) = 0 := by
        intro om; unfold G3; simp only [Mask8.nextState, Mask8.mustZero, bitMask8, getBitNat_zero, Bool.not_false, Bool.and_true]
        have hor : ∀ y4 y5 y6 y7 : Bool, ((t.b4 || y4) || (t.b5 || y5) || (t.b6 || y6) || (t.b7 || y7)) = true := by
          intro y4 y5 y6 y7; revert hhi; cases t.b4 <;> cases t.b5 <;> cases t.b6 <;> cases t.b7 <;> simp
        simp [hor]
      simp [f3OMList, sumOM, hterm]
    · have hhi' : t.b4 = false ∧ t.b5 = false ∧ t.b6 = false ∧ t.b7 = false := by
        revert hhi; cases t.b4 <;> cases t.b5 <;> cases t.b6 <;> cases t.b7 <;> simp
      have hcell : ∀ (t0 t1 t2 : Bool),
          (sumRange (2 ^ k) fun r0 => sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 =>
            ind (decide ((t.b0 = false ∨ (if t0 then 1 else 0) * 2 ^ k + r0 < a0 % 2 ^ (k + 1)) ∧
                         (t.b1 = false ∨ (if t1 then 1 else 0) * 2 ^ k + r1 < a1 % 2 ^ (k + 1)) ∧
                         (t.b2 = false ∨ (if t2 then 1 else 0) * 2 ^ k + r2 < a2 % 2 ^ (k + 1)) ∧
                         (t.b3 = false ∨ (((if t0 then 1 else 0) * 2 ^ k + r0) ^^^ ((if t1 then 1 else 0) * 2 ^ k + r1) ^^^ ((if t2 then 1 else 0) * 2 ^ k + r2)) < a2 % 2 ^ (k + 1))))) =
          if (Mask8.mustZero t (bitMask8 k a0 a1 a2 a2 0 0 0 0)).disjoint (mkM t0 t1 t2 (xor (xor t0 t1) t2) false false false false) then
            G3 a0 a1 a2 a2 k (Mask8.nextState (Mask8.mustZero t (bitMask8 k a0 a1 a2 a2 0 0 0 0))
              (Mask8.canBranch t (bitMask8 k a0 a1 a2 a2 0 0 0 0)) (mkM t0 t1 t2 (xor (xor t0 t1) t2) false false false false))
          else 0 := by
        intro t0 t1 t2
        generalize hom : mkM t0 t1 t2 (xor (xor t0 t1) t2) false false false false = om
        generalize hmz : Mask8.mustZero t (bitMask8 k a0 a1 a2 a2 0 0 0 0) = mz
        generalize hcb : Mask8.canBranch t (bitMask8 k a0 a1 a2 a2 0 0 0 0) = cb
        have hns_hi : ((Mask8.nextState mz cb om).b4 || (Mask8.nextState mz cb om).b5 ||
            (Mask8.nextState mz cb om).b6 || (Mask8.nextState mz cb om).b7) = false := by
          rw [← hmz, ← hcb, ← hom]; simp [Mask8.nextState, Mask8.mustZero, Mask8.canBranch, hhi']
        have hdisj : mz.disjoint om = (!(t.b0 && !(getBitNat a0 k) && t0) && !(t.b1 && !(getBitNat a1 k) && t1) &&
            !(t.b2 && !(getBitNat a2 k) && t2) && !(t.b3 && !(getBitNat a2 k) && xor (xor t0 t1) t2)) := by
          rw [← hmz, ← hom]; simp [Mask8.disjoint, mkM, Mask8.mustZero, bitMask8, Bool.and_assoc]
        have hterm : ∀ r0, r0 < 2 ^ k → ∀ r1, r1 < 2 ^ k → ∀ r2, r2 < 2 ^ k →
            ind (decide ((t.b0 = false ∨ (if t0 then 1 else 0) * 2 ^ k + r0 < a0 % 2 ^ (k + 1)) ∧
                         (t.b1 = false ∨ (if t1 then 1 else 0) * 2 ^ k + r1 < a1 % 2 ^ (k + 1)) ∧
                         (t.b2 = false ∨ (if t2 then 1 else 0) * 2 ^ k + r2 < a2 % 2 ^ (k + 1)) ∧
                         (t.b3 = false ∨ (((if t0 then 1 else 0) * 2 ^ k + r0) ^^^ ((if t1 then 1 else 0) * 2 ^ k + r1) ^^^ ((if t2 then 1 else 0) * 2 ^ k + r2)) < a2 % 2 ^ (k + 1)))) =
            if mz.disjoint om then
              ind (decide (((Mask8.nextState mz cb om).b0 = false ∨ r0 < a0 % 2 ^ k) ∧
                           ((Mask8.nextState mz cb om).b1 = false ∨ r1 < a1 % 2 ^ k) ∧
                           ((Mask8.nextState mz cb om).b2 = false ∨ r2 < a2 % 2 ^ k) ∧
                           ((Mask8.nextState mz cb om).b3 = false ∨ (r0 ^^^ r1 ^^^ r2) < a2 % 2 ^ k)))
            else 0 := by
          intro r0 hr0 r1 hr1 r2 hr2
          rw [xor3_hi_lo hr0 hr1 hr2, ← ind_and_guard]
          congr 1; apply decide_eq_decide.mpr
          rw [bit_cond_step hr0, bit_cond_step hr1, bit_cond_step hr2, bit_cond_step (xor_lt_pow2 (xor_lt_pow2 hr0 hr1) hr2), hdisj, ← hmz, ← hcb, ← hom]
          simp only [Mask8.nextState, mkM, Mask8.mustZero, Mask8.canBranch, bitMask8, Bool.and_eq_true]
          exact ⟨fun ⟨⟨g0, p0⟩, ⟨g1, p1⟩, ⟨g2, p2⟩, ⟨g3, p3⟩⟩ => ⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, p0, p1, p2, p3⟩,
                 fun ⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, p0, p1, p2, p3⟩ => ⟨⟨g0, p0⟩, ⟨g1, p1⟩, ⟨g2, p2⟩, ⟨g3, p3⟩⟩⟩
        cases hd : mz.disjoint om
        · simp only [Bool.false_eq_true, ite_false]
          apply sumRange_eq_zero; intro r0 hr0; apply sumRange_eq_zero; intro r1 hr1; apply sumRange_eq_zero; intro r2 hr2
          simpa [hd] using hterm r0 hr0 r1 hr1 r2 hr2
        · simp only [ite_true, G3, hns_hi, Bool.false_eq_true, ite_false]
          apply sumRange_congr; intro r0 hr0; apply sumRange_congr; intro r1 hr1; apply sumRange_congr; intro r2 hr2
          simpa [hd] using hterm r0 hr0 r1 hr1 r2 hr2
      simp only [G3, hhi'.1, hhi'.2.1, hhi'.2.2.1, hhi'.2.2.2, Bool.or_false, Bool.false_eq_true, ite_false]
      have split3 : ∀ P : Nat → Nat → Nat → Nat,
          (sumRange (2 ^ (k + 1)) fun w0 => sumRange (2 ^ (k + 1)) fun w1 => sumRange (2 ^ (k + 1)) fun w2 => P w0 w1 w2) =
          (sumRange (2 ^ k) fun r0 => sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => P ((if false then 1 else 0) * 2 ^ k + r0) ((if false then 1 else 0) * 2 ^ k + r1) ((if false then 1 else 0) * 2 ^ k + r2)) +
          (sumRange (2 ^ k) fun r0 => sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => P ((if true then 1 else 0) * 2 ^ k + r0) ((if false then 1 else 0) * 2 ^ k + r1) ((if false then 1 else 0) * 2 ^ k + r2)) +
          (sumRange (2 ^ k) fun r0 => sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => P ((if false then 1 else 0) * 2 ^ k + r0) ((if true then 1 else 0) * 2 ^ k + r1) ((if false then 1 else 0) * 2 ^ k + r2)) +
          (sumRange (2 ^ k) fun r0 => sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => P ((if true then 1 else 0) * 2 ^ k + r0) ((if true then 1 else 0) * 2 ^ k + r1) ((if false then 1 else 0) * 2 ^ k + r2)) +
          (sumRange (2 ^ k) fun r0 => sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => P ((if false then 1 else 0) * 2 ^ k + r0) ((if false then 1 else 0) * 2 ^ k + r1) ((if true then 1 else 0) * 2 ^ k + r2)) +
          (sumRange (2 ^ k) fun r0 => sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => P ((if true then 1 else 0) * 2 ^ k + r0) ((if false then 1 else 0) * 2 ^ k + r1) ((if true then 1 else 0) * 2 ^ k + r2)) +
          (sumRange (2 ^ k) fun r0 => sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => P ((if false then 1 else 0) * 2 ^ k + r0) ((if true then 1 else 0) * 2 ^ k + r1) ((if true then 1 else 0) * 2 ^ k + r2)) +
          (sumRange (2 ^ k) fun r0 => sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => P ((if true then 1 else 0) * 2 ^ k + r0) ((if true then 1 else 0) * 2 ^ k + r1) ((if true then 1 else 0) * 2 ^ k + r2)) := by
        intro P
        rw [sumRange_split_pow2]
        have s1 : ∀ x0, (sumRange (2 ^ (k + 1)) fun w1 => sumRange (2 ^ (k + 1)) fun w2 => P x0 w1 w2) =
            (sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => P x0 ((if false then 1 else 0) * 2 ^ k + r1) ((if false then 1 else 0) * 2 ^ k + r2)) +
            (sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => P x0 ((if false then 1 else 0) * 2 ^ k + r1) ((if true then 1 else 0) * 2 ^ k + r2)) +
            ((sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => P x0 ((if true then 1 else 0) * 2 ^ k + r1) ((if false then 1 else 0) * 2 ^ k + r2)) +
             (sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => P x0 ((if true then 1 else 0) * 2 ^ k + r1) ((if true then 1 else 0) * 2 ^ k + r2))) := by
          intro x0; rw [sumRange_split_pow2]
          have s2 : ∀ x1, sumRange (2 ^ (k + 1)) (fun w2 => P x0 x1 w2) =
              sumRange (2 ^ k) (fun r2 => P x0 x1 ((if false then 1 else 0) * 2 ^ k + r2)) +
              sumRange (2 ^ k) (fun r2 => P x0 x1 ((if true then 1 else 0) * 2 ^ k + r2)) := fun x1 => sumRange_split_pow2 k _
          simp only [s2, sumRange_add]
        simp only [s1, sumRange_add]; omega
      rw [split3]
      rw [hcell false false false, hcell true false false, hcell false true false, hcell true true false,
          hcell false false true, hcell true false true, hcell false true true, hcell true true true]
      simp only [f3OMList, sumOM, Nat.add_zero, bx_ff, bx_ft, bx_tf, bx_tt]
      omega
  have hauto := runAuto8_eq f3OMList (mkM true true true true false false false false) a0 a1 a2 a2 0 0 0 0 (bitLen a2) (G3 a0 a1 a2 a2) hbase hstep
  have hG3 : G3 a0 a1 a2 a2 (bitLen a2) (mkM true true true true false false false false) = F3 (bitLen a2) a0 a1 a2 := by
    unfold G3 F3 mkM
    simp only [Bool.or_false, Bool.false_eq_true, ite_false, Nat.mod_eq_of_lt h0bl, Nat.mod_eq_of_lt h1bl, Nat.mod_eq_of_lt hbl]
    apply sumRange_congr; intro w0 _; apply sumRange_congr; intro w1 _; apply sumRange_congr; intro w2 _
    simp
  have hdim : F3 (bitLen a2) a0 a1 a2 = F3 n a0 a1 a2 := by
    let M := Nat.max n (bitLen a2)
    have h1 := F3_dim_indep (Nat.le_max_right n (bitLen a2)) (Nat.le_of_lt h0bl) (Nat.le_of_lt h1bl) (Nat.le_of_lt hbl)
    have h2 := F3_dim_indep (Nat.le_max_left n (bitLen a2)) (Nat.le_trans (Nat.le_trans h01 h12) h2n) (Nat.le_trans h12 h2n) h2n
    rw [← h1, h2]
  unfold F3_auto; rw [hauto, hG3, hdim]

/-- Generalized tight-mask sum for exact 7-constraint `F123`. -/
private def G123 (q1 q2 q3 : Nat) (k : Nat) (t : Mask8) : Nat :=
  if t.b7 then 0 else
  sumRange (2 ^ k) fun w1 => sumRange (2 ^ k) fun w2 => sumRange (2 ^ k) fun w3 =>
    ind (decide ((t.b0 = false ∨ w1 < q1 % 2 ^ k) ∧
                 (t.b1 = false ∨ w2 < q2 % 2 ^ k) ∧
                 (t.b2 = false ∨ w3 < q3 % 2 ^ k) ∧
                 (t.b3 = false ∨ (w1 ^^^ w2) < q2 % 2 ^ k) ∧
                 (t.b4 = false ∨ (w1 ^^^ w3) < q3 % 2 ^ k) ∧
                 (t.b5 = false ∨ (w2 ^^^ w3) < q3 % 2 ^ k) ∧
                 (t.b6 = false ∨ (w1 ^^^ w2 ^^^ w3) < q3 % 2 ^ k)))

public theorem F123_auto_eq_F123 {n q1 q2 q3 : Nat} (h12 : q1 ≤ q2) (h23 : q2 ≤ q3) (h3n : q3 ≤ 2 ^ n) (h3lt : q3 < 2 ^ 64) :
    F123_auto q1 q2 q3 = F123 n q1 q2 q3 := by
  have hbl : q3 < 2 ^ bitLen q3 := bitLen_lt h3lt
  have h2bl : q2 < 2 ^ bitLen q3 := Nat.lt_of_le_of_lt h23 hbl
  have h1bl : q1 < 2 ^ bitLen q3 := Nat.lt_of_le_of_lt h12 h2bl
  have hbase : ∀ t, G123 q1 q2 q3 0 t = if t.isZero then 1 else 0 := by
    intro ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
    unfold G123 Mask8.isZero
    simp only [Nat.pow_zero, Nat.mod_one, sumRange, Nat.zero_add, Nat.not_lt_zero, or_false, ind]
    cases b7
    · simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.and_true]
      have hiff : (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false) ↔
                  ((!b0 && !b1 && !b2 && !b3 && !b4 && !b5 && !b6) = true) := by
        simp only [Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩,
               fun ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩
      by_cases hc : b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false
      · simp [hc]
      · have hf : (!b0 && !b1 && !b2 && !b3 && !b4 && !b5 && !b6) ≠ true := fun ht => hc (hiff.mpr ht)
        simp [hc, hf]
    · simp
  have hstep : ∀ k t, G123 q1 q2 q3 (k + 1) t =
      sumOM f123OMList (Mask8.mustZero t (bitMask8 k q1 q2 q3 q2 q3 q3 q3 0))
                       (Mask8.canBranch t (bitMask8 k q1 q2 q3 q2 q3 q3 q3 0)) (G123 q1 q2 q3 k) := by
    intro k t
    by_cases hhi : t.b7 = true
    · have hL : G123 q1 q2 q3 (k + 1) t = 0 := by simp [G123, hhi]
      rw [hL]
      have hterm : ∀ om : Mask8, G123 q1 q2 q3 k (Mask8.nextState (Mask8.mustZero t (bitMask8 k q1 q2 q3 q2 q3 q3 q3 0))
          (Mask8.canBranch t (bitMask8 k q1 q2 q3 q2 q3 q3 q3 0)) om) = 0 := by
        intro om; unfold G123
        simp [Mask8.nextState, Mask8.mustZero, bitMask8, getBitNat_zero, hhi]
      simp [f123OMList, sumOM, hterm]
    · have hhi' : t.b7 = false := by cases ht7 : t.b7 <;> simp_all
      have hcell : ∀ (t1 t2 t3 : Bool),
          (sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 =>
            ind (decide ((t.b0 = false ∨ (if t1 then 1 else 0) * 2 ^ k + r1 < q1 % 2 ^ (k + 1)) ∧
                         (t.b1 = false ∨ (if t2 then 1 else 0) * 2 ^ k + r2 < q2 % 2 ^ (k + 1)) ∧
                         (t.b2 = false ∨ (if t3 then 1 else 0) * 2 ^ k + r3 < q3 % 2 ^ (k + 1)) ∧
                         (t.b3 = false ∨ (((if t1 then 1 else 0) * 2 ^ k + r1) ^^^ ((if t2 then 1 else 0) * 2 ^ k + r2)) < q2 % 2 ^ (k + 1)) ∧
                         (t.b4 = false ∨ (((if t1 then 1 else 0) * 2 ^ k + r1) ^^^ ((if t3 then 1 else 0) * 2 ^ k + r3)) < q3 % 2 ^ (k + 1)) ∧
                         (t.b5 = false ∨ (((if t2 then 1 else 0) * 2 ^ k + r2) ^^^ ((if t3 then 1 else 0) * 2 ^ k + r3)) < q3 % 2 ^ (k + 1)) ∧
                         (t.b6 = false ∨ (((if t1 then 1 else 0) * 2 ^ k + r1) ^^^ ((if t2 then 1 else 0) * 2 ^ k + r2) ^^^ ((if t3 then 1 else 0) * 2 ^ k + r3)) < q3 % 2 ^ (k + 1))))) =
          if (Mask8.mustZero t (bitMask8 k q1 q2 q3 q2 q3 q3 q3 0)).disjoint (mkM t1 t2 t3 (xor t1 t2) (xor t1 t3) (xor t2 t3) (xor (xor t1 t2) t3) false) then
            G123 q1 q2 q3 k (Mask8.nextState (Mask8.mustZero t (bitMask8 k q1 q2 q3 q2 q3 q3 q3 0))
              (Mask8.canBranch t (bitMask8 k q1 q2 q3 q2 q3 q3 q3 0)) (mkM t1 t2 t3 (xor t1 t2) (xor t1 t3) (xor t2 t3) (xor (xor t1 t2) t3) false))
          else 0 := by
        intro t1 t2 t3
        generalize hom : mkM t1 t2 t3 (xor t1 t2) (xor t1 t3) (xor t2 t3) (xor (xor t1 t2) t3) false = om
        generalize hmz : Mask8.mustZero t (bitMask8 k q1 q2 q3 q2 q3 q3 q3 0) = mz
        generalize hcb : Mask8.canBranch t (bitMask8 k q1 q2 q3 q2 q3 q3 q3 0) = cb
        have hns_hi : (Mask8.nextState mz cb om).b7 = false := by
          rw [← hmz, ← hcb, ← hom]; simp [Mask8.nextState, Mask8.mustZero, Mask8.canBranch, hhi']
        have hdisj : mz.disjoint om = (!(t.b0 && !(getBitNat q1 k) && t1) && !(t.b1 && !(getBitNat q2 k) && t2) &&
            !(t.b2 && !(getBitNat q3 k) && t3) && !(t.b3 && !(getBitNat q2 k) && xor t1 t2) &&
            !(t.b4 && !(getBitNat q3 k) && xor t1 t3) && !(t.b5 && !(getBitNat q3 k) && xor t2 t3) &&
            !(t.b6 && !(getBitNat q3 k) && xor (xor t1 t2) t3)) := by
          rw [← hmz, ← hom]; simp [Mask8.disjoint, mkM, Mask8.mustZero, bitMask8, Bool.and_assoc]
        have hterm : ∀ r1, r1 < 2 ^ k → ∀ r2, r2 < 2 ^ k → ∀ r3, r3 < 2 ^ k →
            ind (decide ((t.b0 = false ∨ (if t1 then 1 else 0) * 2 ^ k + r1 < q1 % 2 ^ (k + 1)) ∧
                         (t.b1 = false ∨ (if t2 then 1 else 0) * 2 ^ k + r2 < q2 % 2 ^ (k + 1)) ∧
                         (t.b2 = false ∨ (if t3 then 1 else 0) * 2 ^ k + r3 < q3 % 2 ^ (k + 1)) ∧
                         (t.b3 = false ∨ (((if t1 then 1 else 0) * 2 ^ k + r1) ^^^ ((if t2 then 1 else 0) * 2 ^ k + r2)) < q2 % 2 ^ (k + 1)) ∧
                         (t.b4 = false ∨ (((if t1 then 1 else 0) * 2 ^ k + r1) ^^^ ((if t3 then 1 else 0) * 2 ^ k + r3)) < q3 % 2 ^ (k + 1)) ∧
                         (t.b5 = false ∨ (((if t2 then 1 else 0) * 2 ^ k + r2) ^^^ ((if t3 then 1 else 0) * 2 ^ k + r3)) < q3 % 2 ^ (k + 1)) ∧
                         (t.b6 = false ∨ (((if t1 then 1 else 0) * 2 ^ k + r1) ^^^ ((if t2 then 1 else 0) * 2 ^ k + r2) ^^^ ((if t3 then 1 else 0) * 2 ^ k + r3)) < q3 % 2 ^ (k + 1)))) =
            if mz.disjoint om then
              ind (decide (((Mask8.nextState mz cb om).b0 = false ∨ r1 < q1 % 2 ^ k) ∧
                           ((Mask8.nextState mz cb om).b1 = false ∨ r2 < q2 % 2 ^ k) ∧
                           ((Mask8.nextState mz cb om).b2 = false ∨ r3 < q3 % 2 ^ k) ∧
                           ((Mask8.nextState mz cb om).b3 = false ∨ (r1 ^^^ r2) < q2 % 2 ^ k) ∧
                           ((Mask8.nextState mz cb om).b4 = false ∨ (r1 ^^^ r3) < q3 % 2 ^ k) ∧
                           ((Mask8.nextState mz cb om).b5 = false ∨ (r2 ^^^ r3) < q3 % 2 ^ k) ∧
                           ((Mask8.nextState mz cb om).b6 = false ∨ (r1 ^^^ r2 ^^^ r3) < q3 % 2 ^ k)))
            else 0 := by
          intro r1 hr1 r2 hr2 r3 hr3
          rw [xor3_hi_lo hr1 hr2 hr3, xor_hi_lo hr1 hr2, xor_hi_lo hr1 hr3, xor_hi_lo hr2 hr3, ← ind_and_guard]
          congr 1; apply decide_eq_decide.mpr
          rw [bit_cond_step hr1, bit_cond_step hr2, bit_cond_step hr3,
              bit_cond_step (xor_lt_pow2 hr1 hr2), bit_cond_step (xor_lt_pow2 hr1 hr3),
              bit_cond_step (xor_lt_pow2 hr2 hr3), bit_cond_step (xor_lt_pow2 (xor_lt_pow2 hr1 hr2) hr3), hdisj, ← hmz, ← hcb, ← hom]
          simp only [Mask8.nextState, mkM, Mask8.mustZero, Mask8.canBranch, bitMask8, Bool.and_eq_true]
          exact ⟨fun ⟨⟨g0, p0⟩, ⟨g1, p1⟩, ⟨g2, p2⟩, ⟨g3, p3⟩, ⟨g4, p4⟩, ⟨g5, p5⟩, ⟨g6, p6⟩⟩ =>
                   ⟨⟨⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, p0, p1, p2, p3, p4, p5, p6⟩,
                 fun ⟨⟨⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, p0, p1, p2, p3, p4, p5, p6⟩ =>
                   ⟨⟨g0, p0⟩, ⟨g1, p1⟩, ⟨g2, p2⟩, ⟨g3, p3⟩, ⟨g4, p4⟩, ⟨g5, p5⟩, ⟨g6, p6⟩⟩⟩
        cases hd : mz.disjoint om
        · simp only [Bool.false_eq_true, ite_false]
          apply sumRange_eq_zero; intro r1 hr1; apply sumRange_eq_zero; intro r2 hr2; apply sumRange_eq_zero; intro r3 hr3
          simpa [hd] using hterm r1 hr1 r2 hr2 r3 hr3
        · simp only [ite_true, G123, hns_hi, Bool.false_eq_true, ite_false]
          apply sumRange_congr; intro r1 hr1; apply sumRange_congr; intro r2 hr2; apply sumRange_congr; intro r3 hr3
          simpa [hd] using hterm r1 hr1 r2 hr2 r3 hr3
      simp only [G123, hhi', Bool.false_eq_true, ite_false]
      have split3 : ∀ P : Nat → Nat → Nat → Nat,
          (sumRange (2 ^ (k + 1)) fun w1 => sumRange (2 ^ (k + 1)) fun w2 => sumRange (2 ^ (k + 1)) fun w3 => P w1 w2 w3) =
          (sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 => P ((if false then 1 else 0) * 2 ^ k + r1) ((if false then 1 else 0) * 2 ^ k + r2) ((if false then 1 else 0) * 2 ^ k + r3)) +
          (sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 => P ((if true then 1 else 0) * 2 ^ k + r1) ((if false then 1 else 0) * 2 ^ k + r2) ((if false then 1 else 0) * 2 ^ k + r3)) +
          (sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 => P ((if false then 1 else 0) * 2 ^ k + r1) ((if true then 1 else 0) * 2 ^ k + r2) ((if false then 1 else 0) * 2 ^ k + r3)) +
          (sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 => P ((if true then 1 else 0) * 2 ^ k + r1) ((if true then 1 else 0) * 2 ^ k + r2) ((if false then 1 else 0) * 2 ^ k + r3)) +
          (sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 => P ((if false then 1 else 0) * 2 ^ k + r1) ((if false then 1 else 0) * 2 ^ k + r2) ((if true then 1 else 0) * 2 ^ k + r3)) +
          (sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 => P ((if true then 1 else 0) * 2 ^ k + r1) ((if false then 1 else 0) * 2 ^ k + r2) ((if true then 1 else 0) * 2 ^ k + r3)) +
          (sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 => P ((if false then 1 else 0) * 2 ^ k + r1) ((if true then 1 else 0) * 2 ^ k + r2) ((if true then 1 else 0) * 2 ^ k + r3)) +
          (sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 => P ((if true then 1 else 0) * 2 ^ k + r1) ((if true then 1 else 0) * 2 ^ k + r2) ((if true then 1 else 0) * 2 ^ k + r3)) := by
        intro P
        rw [sumRange_split_pow2]
        have s1 : ∀ x1, (sumRange (2 ^ (k + 1)) fun w2 => sumRange (2 ^ (k + 1)) fun w3 => P x1 w2 w3) =
            (sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 => P x1 ((if false then 1 else 0) * 2 ^ k + r2) ((if false then 1 else 0) * 2 ^ k + r3)) +
            (sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 => P x1 ((if false then 1 else 0) * 2 ^ k + r2) ((if true then 1 else 0) * 2 ^ k + r3)) +
            ((sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 => P x1 ((if true then 1 else 0) * 2 ^ k + r2) ((if false then 1 else 0) * 2 ^ k + r3)) +
             (sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 => P x1 ((if true then 1 else 0) * 2 ^ k + r2) ((if true then 1 else 0) * 2 ^ k + r3))) := by
          intro x1; rw [sumRange_split_pow2]
          have s2 : ∀ x2, sumRange (2 ^ (k + 1)) (fun w3 => P x1 x2 w3) =
              sumRange (2 ^ k) (fun r3 => P x1 x2 ((if false then 1 else 0) * 2 ^ k + r3)) +
              sumRange (2 ^ k) (fun r3 => P x1 x2 ((if true then 1 else 0) * 2 ^ k + r3)) := fun x2 => sumRange_split_pow2 k _
          simp only [s2, sumRange_add]
        simp only [s1, sumRange_add]; omega
      rw [split3]
      rw [hcell false false false, hcell true false false, hcell false true false, hcell true true false,
          hcell false false true, hcell true false true, hcell false true true, hcell true true true]
      simp only [f123OMList, sumOM, Nat.add_zero, bx_ff, bx_ft, bx_tf, bx_tt]
      omega
  have hauto := runAuto8_eq f123OMList (mkM true true true true true true true false) q1 q2 q3 q2 q3 q3 q3 0 (bitLen q3) (G123 q1 q2 q3) hbase hstep
  have hG123 : G123 q1 q2 q3 (bitLen q3) (mkM true true true true true true true false) = F123 (bitLen q3) q1 q2 q3 := by
    unfold G123 F123 mkM
    simp only [Bool.false_eq_true, ite_false, Nat.mod_eq_of_lt h1bl, Nat.mod_eq_of_lt h2bl, Nat.mod_eq_of_lt hbl]
    apply sumRange_congr; intro w1 _; apply sumRange_congr; intro w2 _; apply sumRange_congr; intro w3 _
    simp
  have hdim : F123 (bitLen q3) q1 q2 q3 = F123 n q1 q2 q3 := by
    let M := Nat.max n (bitLen q3)
    have h1 := F123_dim_indep (Nat.le_max_right n (bitLen q3)) (Nat.le_of_lt h1bl) (Nat.le_of_lt h2bl) (Nat.le_of_lt hbl)
    have h2 := F123_dim_indep (Nat.le_max_left n (bitLen q3)) (Nat.le_trans (Nat.le_trans h12 h23) h3n) (Nat.le_trans h23 h3n) h3n
    rw [← h1, h2]
  unfold F123_auto; rw [hauto, hG123, hdim]

/-- Generalized tight-mask sum for canonical 4-variable functional `F4`. -/
private def G4 (a0 a1 a2 a3 : Nat) (k : Nat) (t : Mask8) : Nat :=
  sumRange (2 ^ k) fun w0 => sumRange (2 ^ k) fun w1 => sumRange (2 ^ k) fun w2 => sumRange (2 ^ k) fun w3 =>
    ind (decide ((t.b0 = false ∨ w0 < a0 % 2 ^ k) ∧
                 (t.b1 = false ∨ w1 < a1 % 2 ^ k) ∧
                 (t.b2 = false ∨ w2 < a2 % 2 ^ k) ∧
                 (t.b3 = false ∨ w3 < a3 % 2 ^ k) ∧
                 (t.b4 = false ∨ (w0 ^^^ w1 ^^^ w2) < a2 % 2 ^ k) ∧
                 (t.b5 = false ∨ (w0 ^^^ w1 ^^^ w3) < a3 % 2 ^ k) ∧
                 (t.b6 = false ∨ (w0 ^^^ w2 ^^^ w3) < a3 % 2 ^ k) ∧
                 (t.b7 = false ∨ (w1 ^^^ w2 ^^^ w3) < a3 % 2 ^ k)))

public theorem F4_auto_eq_F4 {n a0 a1 a2 a3 : Nat}
    (h01 : a0 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (h3n : a3 ≤ 2 ^ n) (h3lt : a3 < 2 ^ 64) :
    F4_auto a0 a1 a2 a3 = F4 n a0 a1 a2 a3 := by
  have hbl : a3 < 2 ^ bitLen a3 := bitLen_lt h3lt
  have h2bl : a2 < 2 ^ bitLen a3 := Nat.lt_of_le_of_lt h23 hbl
  have h1bl : a1 < 2 ^ bitLen a3 := Nat.lt_of_le_of_lt h12 h2bl
  have h0bl : a0 < 2 ^ bitLen a3 := Nat.lt_of_le_of_lt h01 h1bl
  have hbase : ∀ t, G4 a0 a1 a2 a3 0 t = if t.isZero then 1 else 0 := by
    intro ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
    unfold G4 Mask8.isZero
    simp only [Nat.pow_zero, Nat.mod_one, sumRange, Nat.zero_add, Nat.not_lt_zero, or_false, ind]
    have hiff : (b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false) ↔
                ((!b0 && !b1 && !b2 && !b3 && !b4 && !b5 && !b6 && !b7) = true) := by
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩,
             fun ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩ => ⟨a, b, c, d, e, f, g, h⟩⟩
    by_cases hc : b0 = false ∧ b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧ b5 = false ∧ b6 = false ∧ b7 = false
    · simp [hc]
    · have hf : (!b0 && !b1 && !b2 && !b3 && !b4 && !b5 && !b6 && !b7) ≠ true := fun ht => hc (hiff.mpr ht)
      simp [hc, hf]
  have hstep : ∀ k t, G4 a0 a1 a2 a3 (k + 1) t =
      sumOM f4OMList (Mask8.mustZero t (bitMask8 k a0 a1 a2 a3 a2 a3 a3 a3))
                     (Mask8.canBranch t (bitMask8 k a0 a1 a2 a3 a2 a3 a3 a3)) (G4 a0 a1 a2 a3 k) := by
    intro k t
    have hcell : ∀ (t0 t1 t2 t3 : Bool),
        (sumRange (2 ^ k) fun r0 => sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 =>
          ind (decide ((t.b0 = false ∨ (if t0 then 1 else 0) * 2 ^ k + r0 < a0 % 2 ^ (k + 1)) ∧
                       (t.b1 = false ∨ (if t1 then 1 else 0) * 2 ^ k + r1 < a1 % 2 ^ (k + 1)) ∧
                       (t.b2 = false ∨ (if t2 then 1 else 0) * 2 ^ k + r2 < a2 % 2 ^ (k + 1)) ∧
                       (t.b3 = false ∨ (if t3 then 1 else 0) * 2 ^ k + r3 < a3 % 2 ^ (k + 1)) ∧
                       (t.b4 = false ∨ (((if t0 then 1 else 0) * 2 ^ k + r0) ^^^ ((if t1 then 1 else 0) * 2 ^ k + r1) ^^^ ((if t2 then 1 else 0) * 2 ^ k + r2)) < a2 % 2 ^ (k + 1)) ∧
                       (t.b5 = false ∨ (((if t0 then 1 else 0) * 2 ^ k + r0) ^^^ ((if t1 then 1 else 0) * 2 ^ k + r1) ^^^ ((if t3 then 1 else 0) * 2 ^ k + r3)) < a3 % 2 ^ (k + 1)) ∧
                       (t.b6 = false ∨ (((if t0 then 1 else 0) * 2 ^ k + r0) ^^^ ((if t2 then 1 else 0) * 2 ^ k + r2) ^^^ ((if t3 then 1 else 0) * 2 ^ k + r3)) < a3 % 2 ^ (k + 1)) ∧
                       (t.b7 = false ∨ (((if t1 then 1 else 0) * 2 ^ k + r1) ^^^ ((if t2 then 1 else 0) * 2 ^ k + r2) ^^^ ((if t3 then 1 else 0) * 2 ^ k + r3)) < a3 % 2 ^ (k + 1))))) =
        if (Mask8.mustZero t (bitMask8 k a0 a1 a2 a3 a2 a3 a3 a3)).disjoint (mkM t0 t1 t2 t3 (xor (xor t0 t1) t2) (xor (xor t0 t1) t3) (xor (xor t0 t2) t3) (xor (xor t1 t2) t3)) then
          G4 a0 a1 a2 a3 k (Mask8.nextState (Mask8.mustZero t (bitMask8 k a0 a1 a2 a3 a2 a3 a3 a3))
            (Mask8.canBranch t (bitMask8 k a0 a1 a2 a3 a2 a3 a3 a3)) (mkM t0 t1 t2 t3 (xor (xor t0 t1) t2) (xor (xor t0 t1) t3) (xor (xor t0 t2) t3) (xor (xor t1 t2) t3)))
        else 0 := by
      intro t0 t1 t2 t3
      generalize hom : mkM t0 t1 t2 t3 (xor (xor t0 t1) t2) (xor (xor t0 t1) t3) (xor (xor t0 t2) t3) (xor (xor t1 t2) t3) = om
      generalize hmz : Mask8.mustZero t (bitMask8 k a0 a1 a2 a3 a2 a3 a3 a3) = mz
      generalize hcb : Mask8.canBranch t (bitMask8 k a0 a1 a2 a3 a2 a3 a3 a3) = cb
      have hdisj : mz.disjoint om = (!(t.b0 && !(getBitNat a0 k) && t0) && !(t.b1 && !(getBitNat a1 k) && t1) &&
          !(t.b2 && !(getBitNat a2 k) && t2) && !(t.b3 && !(getBitNat a3 k) && t3) &&
          !(t.b4 && !(getBitNat a2 k) && xor (xor t0 t1) t2) && !(t.b5 && !(getBitNat a3 k) && xor (xor t0 t1) t3) &&
          !(t.b6 && !(getBitNat a3 k) && xor (xor t0 t2) t3) && !(t.b7 && !(getBitNat a3 k) && xor (xor t1 t2) t3)) := by
        rw [← hmz, ← hom]; simp [Mask8.disjoint, mkM, Mask8.mustZero, bitMask8, Bool.and_assoc]
      have hterm : ∀ r0, r0 < 2 ^ k → ∀ r1, r1 < 2 ^ k → ∀ r2, r2 < 2 ^ k → ∀ r3, r3 < 2 ^ k →
          ind (decide ((t.b0 = false ∨ (if t0 then 1 else 0) * 2 ^ k + r0 < a0 % 2 ^ (k + 1)) ∧
                       (t.b1 = false ∨ (if t1 then 1 else 0) * 2 ^ k + r1 < a1 % 2 ^ (k + 1)) ∧
                       (t.b2 = false ∨ (if t2 then 1 else 0) * 2 ^ k + r2 < a2 % 2 ^ (k + 1)) ∧
                       (t.b3 = false ∨ (if t3 then 1 else 0) * 2 ^ k + r3 < a3 % 2 ^ (k + 1)) ∧
                       (t.b4 = false ∨ (((if t0 then 1 else 0) * 2 ^ k + r0) ^^^ ((if t1 then 1 else 0) * 2 ^ k + r1) ^^^ ((if t2 then 1 else 0) * 2 ^ k + r2)) < a2 % 2 ^ (k + 1)) ∧
                       (t.b5 = false ∨ (((if t0 then 1 else 0) * 2 ^ k + r0) ^^^ ((if t1 then 1 else 0) * 2 ^ k + r1) ^^^ ((if t3 then 1 else 0) * 2 ^ k + r3)) < a3 % 2 ^ (k + 1)) ∧
                       (t.b6 = false ∨ (((if t0 then 1 else 0) * 2 ^ k + r0) ^^^ ((if t2 then 1 else 0) * 2 ^ k + r2) ^^^ ((if t3 then 1 else 0) * 2 ^ k + r3)) < a3 % 2 ^ (k + 1)) ∧
                       (t.b7 = false ∨ (((if t1 then 1 else 0) * 2 ^ k + r1) ^^^ ((if t2 then 1 else 0) * 2 ^ k + r2) ^^^ ((if t3 then 1 else 0) * 2 ^ k + r3)) < a3 % 2 ^ (k + 1)))) =
          if mz.disjoint om then
            ind (decide (((Mask8.nextState mz cb om).b0 = false ∨ r0 < a0 % 2 ^ k) ∧
                         ((Mask8.nextState mz cb om).b1 = false ∨ r1 < a1 % 2 ^ k) ∧
                         ((Mask8.nextState mz cb om).b2 = false ∨ r2 < a2 % 2 ^ k) ∧
                         ((Mask8.nextState mz cb om).b3 = false ∨ r3 < a3 % 2 ^ k) ∧
                         ((Mask8.nextState mz cb om).b4 = false ∨ (r0 ^^^ r1 ^^^ r2) < a2 % 2 ^ k) ∧
                         ((Mask8.nextState mz cb om).b5 = false ∨ (r0 ^^^ r1 ^^^ r3) < a3 % 2 ^ k) ∧
                         ((Mask8.nextState mz cb om).b6 = false ∨ (r0 ^^^ r2 ^^^ r3) < a3 % 2 ^ k) ∧
                         ((Mask8.nextState mz cb om).b7 = false ∨ (r1 ^^^ r2 ^^^ r3) < a3 % 2 ^ k)))
          else 0 := by
        intro r0 hr0 r1 hr1 r2 hr2 r3 hr3
        rw [xor3_hi_lo hr0 hr1 hr2, xor3_hi_lo hr0 hr1 hr3, xor3_hi_lo hr0 hr2 hr3, xor3_hi_lo hr1 hr2 hr3, ← ind_and_guard]
        congr 1; apply decide_eq_decide.mpr
        rw [bit_cond_step hr0, bit_cond_step hr1, bit_cond_step hr2, bit_cond_step hr3,
            bit_cond_step (xor_lt_pow2 (xor_lt_pow2 hr0 hr1) hr2),
            bit_cond_step (xor_lt_pow2 (xor_lt_pow2 hr0 hr1) hr3),
            bit_cond_step (xor_lt_pow2 (xor_lt_pow2 hr0 hr2) hr3),
            bit_cond_step (xor_lt_pow2 (xor_lt_pow2 hr1 hr2) hr3), hdisj, ← hmz, ← hcb, ← hom]
        simp only [Mask8.nextState, mkM, Mask8.mustZero, Mask8.canBranch, bitMask8, Bool.and_eq_true]
        exact ⟨fun ⟨⟨g0, p0⟩, ⟨g1, p1⟩, ⟨g2, p2⟩, ⟨g3, p3⟩, ⟨g4, p4⟩, ⟨g5, p5⟩, ⟨g6, p6⟩, ⟨g7, p7⟩⟩ =>
                 ⟨⟨⟨⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, p0, p1, p2, p3, p4, p5, p6, p7⟩,
               fun ⟨⟨⟨⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, p0, p1, p2, p3, p4, p5, p6, p7⟩ =>
                 ⟨⟨g0, p0⟩, ⟨g1, p1⟩, ⟨g2, p2⟩, ⟨g3, p3⟩, ⟨g4, p4⟩, ⟨g5, p5⟩, ⟨g6, p6⟩, ⟨g7, p7⟩⟩⟩
      cases hd : mz.disjoint om
      · simp only [Bool.false_eq_true, ite_false]
        apply sumRange_eq_zero; intro r0 hr0; apply sumRange_eq_zero; intro r1 hr1
        apply sumRange_eq_zero; intro r2 hr2; apply sumRange_eq_zero; intro r3 hr3
        simpa [hd] using hterm r0 hr0 r1 hr1 r2 hr2 r3 hr3
      · simp only [ite_true, G4]
        apply sumRange_congr; intro r0 hr0; apply sumRange_congr; intro r1 hr1
        apply sumRange_congr; intro r2 hr2; apply sumRange_congr; intro r3 hr3
        simpa [hd] using hterm r0 hr0 r1 hr1 r2 hr2 r3 hr3
    conv => lhs; unfold G4
    have split4 : ∀ P : Nat → Nat → Nat → Nat → Nat,
        (sumRange (2 ^ (k + 1)) fun w0 => sumRange (2 ^ (k + 1)) fun w1 => sumRange (2 ^ (k + 1)) fun w2 => sumRange (2 ^ (k + 1)) fun w3 => P w0 w1 w2 w3) =
        let S := fun t0 t1 t2 t3 => sumRange (2 ^ k) fun r0 => sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 =>
          P ((if t0 then 1 else 0) * 2 ^ k + r0) ((if t1 then 1 else 0) * 2 ^ k + r1) ((if t2 then 1 else 0) * 2 ^ k + r2) ((if t3 then 1 else 0) * 2 ^ k + r3)
        S false false false false + S true false false false + S false true false false + S true true false false +
        S false false true false + S true false true false + S false true true false + S true true true false +
        S false false false true + S true false false true + S false true false true + S true true false true +
        S false false true true + S true false true true + S false true true true + S true true true true := by
      intro P
      rw [sumRange_split_pow2]
      have s1 : ∀ x0, (sumRange (2 ^ (k + 1)) fun w1 => sumRange (2 ^ (k + 1)) fun w2 => sumRange (2 ^ (k + 1)) fun w3 => P x0 w1 w2 w3) =
          (sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 => P x0 ((if false then 1 else 0) * 2 ^ k + r1) ((if false then 1 else 0) * 2 ^ k + r2) ((if false then 1 else 0) * 2 ^ k + r3)) +
          (sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 => P x0 ((if false then 1 else 0) * 2 ^ k + r1) ((if false then 1 else 0) * 2 ^ k + r2) ((if true then 1 else 0) * 2 ^ k + r3)) +
          (sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 => P x0 ((if false then 1 else 0) * 2 ^ k + r1) ((if true then 1 else 0) * 2 ^ k + r2) ((if false then 1 else 0) * 2 ^ k + r3)) +
          (sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 => P x0 ((if false then 1 else 0) * 2 ^ k + r1) ((if true then 1 else 0) * 2 ^ k + r2) ((if true then 1 else 0) * 2 ^ k + r3)) +
          ((sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 => P x0 ((if true then 1 else 0) * 2 ^ k + r1) ((if false then 1 else 0) * 2 ^ k + r2) ((if false then 1 else 0) * 2 ^ k + r3)) +
           (sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 => P x0 ((if true then 1 else 0) * 2 ^ k + r1) ((if false then 1 else 0) * 2 ^ k + r2) ((if true then 1 else 0) * 2 ^ k + r3)) +
           (sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 => P x0 ((if true then 1 else 0) * 2 ^ k + r1) ((if true then 1 else 0) * 2 ^ k + r2) ((if false then 1 else 0) * 2 ^ k + r3)) +
           (sumRange (2 ^ k) fun r1 => sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 => P x0 ((if true then 1 else 0) * 2 ^ k + r1) ((if true then 1 else 0) * 2 ^ k + r2) ((if true then 1 else 0) * 2 ^ k + r3))) := by
        intro x0; rw [sumRange_split_pow2]
        have s2 : ∀ x1, (sumRange (2 ^ (k + 1)) fun w2 => sumRange (2 ^ (k + 1)) fun w3 => P x0 x1 w2 w3) =
            (sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 => P x0 x1 ((if false then 1 else 0) * 2 ^ k + r2) ((if false then 1 else 0) * 2 ^ k + r3)) +
            (sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 => P x0 x1 ((if false then 1 else 0) * 2 ^ k + r2) ((if true then 1 else 0) * 2 ^ k + r3)) +
            ((sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 => P x0 x1 ((if true then 1 else 0) * 2 ^ k + r2) ((if false then 1 else 0) * 2 ^ k + r3)) +
             (sumRange (2 ^ k) fun r2 => sumRange (2 ^ k) fun r3 => P x0 x1 ((if true then 1 else 0) * 2 ^ k + r2) ((if true then 1 else 0) * 2 ^ k + r3))) := by
          intro x1; rw [sumRange_split_pow2]
          have s3 : ∀ x2, sumRange (2 ^ (k + 1)) (fun w3 => P x0 x1 x2 w3) =
              sumRange (2 ^ k) (fun r3 => P x0 x1 x2 ((if false then 1 else 0) * 2 ^ k + r3)) +
              sumRange (2 ^ k) (fun r3 => P x0 x1 x2 ((if true then 1 else 0) * 2 ^ k + r3)) := fun x2 => sumRange_split_pow2 k _
          simp only [s3, sumRange_add]
        simp only [s2, sumRange_add]; omega
      simp only [s1, sumRange_add]; omega
    rw [split4]; dsimp only
    rw [hcell false false false false, hcell true false false false, hcell false true false false, hcell true true false false,
        hcell false false true false, hcell true false true false, hcell false true true false, hcell true true true false,
        hcell false false false true, hcell true false false true, hcell false true false true, hcell true true false true,
        hcell false false true true, hcell true false true true, hcell false true true true, hcell true true true true]
    simp only [f4OMList, sumOM, Nat.add_zero, bx_ff, bx_ft, bx_tf, bx_tt]
    omega
  have hauto := runAuto8_eq f4OMList (mkM true true true true true true true true) a0 a1 a2 a3 a2 a3 a3 a3 (bitLen a3) (G4 a0 a1 a2 a3) hbase hstep
  have hG4 : G4 a0 a1 a2 a3 (bitLen a3) (mkM true true true true true true true true) = F4 (bitLen a3) a0 a1 a2 a3 := by
    unfold G4 F4 mkM
    simp only [Nat.mod_eq_of_lt h0bl, Nat.mod_eq_of_lt h1bl, Nat.mod_eq_of_lt h2bl, Nat.mod_eq_of_lt hbl]
    apply sumRange_congr; intro w0 _; apply sumRange_congr; intro w1 _; apply sumRange_congr; intro w2 _; apply sumRange_congr; intro w3 _
    simp
  have hdim : F4 (bitLen a3) a0 a1 a2 a3 = F4 n a0 a1 a2 a3 := by
    let M := Nat.max n (bitLen a3)
    have h1 := F4_dim_indep (Nat.le_max_right n (bitLen a3)) (Nat.le_of_lt h0bl) (Nat.le_of_lt h1bl) (Nat.le_of_lt h2bl) (Nat.le_of_lt hbl)
    have h2 := F4_dim_indep (Nat.le_max_left n (bitLen a3)) (Nat.le_trans (Nat.le_trans h01 h12) (Nat.le_trans h23 h3n)) (Nat.le_trans h12 (Nat.le_trans h23 h3n)) (Nat.le_trans h23 h3n) h3n
    rw [← h1, h2]
  unfold F4_auto; rw [hauto, hG4, hdim]

/-! ## Generic Zero-Hole Dyadic Branch-and-Bound Tree Checkers & Soundness -/

public inductive DTree where
  | empty : DTree
  | leaf : DTree
  | shr1 (child : DTree) : DTree
  | split (k mid : Nat) (dbl : Bool) (left right : DTree) : DTree

@[expose] public def checkTree2 (evalFn : Nat → Nat → Nat) (Kn Kd l0 l1 u0 u1 : Nat) : DTree → Bool
  | .empty => decide (u0 ≤ l0 ∨ u1 ≤ l1)
  | .leaf =>
    decide (l0 ≤ l1 ∧ l1 < 2 ^ 32 ∧ Kd * u0 * u1 ≤ Kn * evalFn l0 l1)
  | .shr1 child =>
    decide (l0 % 2 = 0 ∧ l1 % 2 = 0 ∧ u0 % 2 = 0 ∧ u1 % 2 = 0) &&
    checkTree2 evalFn Kn Kd (l0 / 2) (l1 / 2) (u0 / 2) (u1 / 2) child
  | .split k mid dbl left right =>
    let (l0, l1, u0, u1) := if dbl then (2 * l0, 2 * l1, 2 * u0, 2 * u1) else (l0, l1, u0, u1)
    let ul0 := if 0 ≤ k then Nat.min u0 mid else u0
    let ul1 := if 1 ≤ k then Nat.min u1 mid else u1
    let lr0 := if k ≤ 0 then Nat.max l0 mid else l0
    let lr1 := if k ≤ 1 then Nat.max l1 mid else l1
    decide (k < 2) && checkTree2 evalFn Kn Kd l0 l1 ul0 ul1 left && checkTree2 evalFn Kn Kd lr0 lr1 u0 u1 right

public theorem checkTree2_sound {evalFn : Nat → Nat → Nat}
    (heval : ∀ {n a0 a1}, a0 ≤ a1 → a1 ≤ 2 ^ n → a1 < 2 ^ 64 → evalFn a0 a1 = F2 n a0 a1)
    {Kn Kd : Nat} (t : DTree) :
    ∀ {n l0 l1 u0 u1 x0 x1 s p : Nat},
      checkTree2 evalFn Kn Kd l0 l1 u0 u1 t = true →
      x0 ≤ x1 → x1 ≤ 2 ^ n →
      l0 * 2 ^ s ≤ x0 * 2 ^ p → x0 * 2 ^ p < u0 * 2 ^ s →
      l1 * 2 ^ s ≤ x1 * 2 ^ p → x1 * 2 ^ p < u1 * 2 ^ s →
      Kd * x0 * x1 ≤ Kn * F2 n x0 x1 := by
  induction t with
  | empty =>
    intro _ l0 l1 u0 u1 x0 x1 s p hchk _ _ hl0 hu0 hl1 hu1
    simp only [checkTree2, decide_eq_true_eq] at hchk
    rcases hchk with h | h
    · have : u0 * 2 ^ s ≤ l0 * 2 ^ s := Nat.mul_le_mul_right _ h; omega
    · have : u1 * 2 ^ s ≤ l1 * 2 ^ s := Nat.mul_le_mul_right _ h; omega
  | leaf =>
    intro n l0 l1 u0 u1 x0 x1 s p hchk h01 h1n hl0 hu0 hl1 hu1
    simp only [checkTree2, decide_eq_true_eq] at hchk
    obtain ⟨hl01, hl1_32, hleaf⟩ := hchk
    have hl1_64 : l1 < 2 ^ 64 := Nat.lt_trans hl1_32 (by decide)
    let N := Nat.max n (bitLen l1)
    have hN_n : n ≤ N := Nat.le_max_left _ _
    have hN_l : bitLen l1 ≤ N := Nat.le_max_right _ _
    have hbl : l1 < 2 ^ bitLen l1 := bitLen_lt hl1_64
    have hl1_N : l1 ≤ 2 ^ N := Nat.le_trans (Nat.le_of_lt hbl) (Nat.pow_le_pow_right (by decide) hN_l)
    have hx1_N : x1 ≤ 2 ^ N := Nat.le_trans h1n (Nat.pow_le_pow_right (by decide) hN_n)
    have hauto : evalFn l0 l1 = F2 N l0 l1 := heval hl01 hl1_N hl1_64
    have hFn : F2 N x0 x1 = F2 n x0 x1 := F2_dim_indep hN_n (Nat.le_trans h01 h1n) h1n
    have hscale_l : (2 ^ s) ^ 2 * F2 N l0 l1 = F2 (N + s + p) (l0 * 2 ^ s) (l1 * 2 ^ s) := by
      have h1 := F2_scale_pow2 s N l0 l1
      have h2 := F2_dim_indep (m := N + s) (n := N + s + p) (Nat.le_add_right _ _)
        (by rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.le_trans hl01 hl1_N))
        (by rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ hl1_N)
      rw [h2, ← h1]
    have hscale_x : (2 ^ p) ^ 2 * F2 n x0 x1 = F2 (N + s + p) (x0 * 2 ^ p) (x1 * 2 ^ p) := by
      have h1 := F2_scale_pow2 p (N + s) x0 x1
      have h2 := F2_dim_indep (m := N) (n := N + s) (Nat.le_add_right _ _) (Nat.le_trans h01 hx1_N) hx1_N
      rw [← hFn, ← h2, ← h1]
    have hmono : (2 ^ s) ^ 2 * evalFn l0 l1 ≤ (2 ^ p) ^ 2 * F2 n x0 x1 := by
      rw [hauto, hscale_l, hscale_x]; exact F2_mono hl0 hl1
    have hprod : (2 ^ p) ^ 2 * (Kd * x0 * x1) ≤ (2 ^ s) ^ 2 * (Kd * u0 * u1) := by
      have hm := Nat.mul_le_mul (Nat.le_of_lt hu0) (Nat.le_of_lt hu1)
      have hmk := Nat.mul_le_mul_left Kd hm
      have el : Kd * (x0 * 2 ^ p * (x1 * 2 ^ p)) = (2 ^ p) ^ 2 * (Kd * x0 * x1) := by rw [Nat.pow_two]; ac_rfl
      have er : Kd * (u0 * 2 ^ s * (u1 * 2 ^ s)) = (2 ^ s) ^ 2 * (Kd * u0 * u1) := by rw [Nat.pow_two]; ac_rfl
      rw [← el, ← er]; exact hmk
    have hcomb : (2 ^ p) ^ 2 * (Kd * x0 * x1) ≤ (2 ^ p) ^ 2 * (Kn * F2 n x0 x1) := by
      calc (2 ^ p) ^ 2 * (Kd * x0 * x1)
          ≤ (2 ^ s) ^ 2 * (Kd * u0 * u1) := hprod
        _ ≤ (2 ^ s) ^ 2 * (Kn * evalFn l0 l1) := Nat.mul_le_mul_left _ hleaf
        _ = Kn * ((2 ^ s) ^ 2 * evalFn l0 l1) := by ac_rfl
        _ ≤ Kn * ((2 ^ p) ^ 2 * F2 n x0 x1) := Nat.mul_le_mul_left _ hmono
        _ = (2 ^ p) ^ 2 * (Kn * F2 n x0 x1) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (Nat.two_pow_pos p))
  | shr1 child ih =>
    intro n l0 l1 u0 u1 x0 x1 s p hchk h01 h1n hl0 hu0 hl1 hu1
    simp only [checkTree2, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨e0, e1, eu0, eu1⟩, hc⟩ := hchk
    have hs : ∀ a, a % 2 = 0 → a / 2 * 2 ^ (s + 1) = a * 2 ^ s := fun a ha => by
      have h2 : a / 2 * 2 = a := by omega
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ s) 2, ← Nat.mul_assoc, h2]
    exact ih hc h01 h1n
      (by rw [hs l0 e0]; exact hl0) (by rw [hs u0 eu0]; exact hu0)
      (by rw [hs l1 e1]; exact hl1) (by rw [hs u1 eu1]; exact hu1)
  | split k mid dbl left right ihl ihr =>
    intro n l0 l1 u0 u1 x0 x1 s p hchk h01 h1n hl0 hu0 hl1 hu1
    simp only [checkTree2, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hmain : ∀ l0' l1' u0' u1' p',
        (k < 2 ∧ checkTree2 evalFn Kn Kd l0' l1' (if 0 ≤ k then Nat.min u0' mid else u0') (if 1 ≤ k then Nat.min u1' mid else u1') left = true) ∧
        checkTree2 evalFn Kn Kd (if k ≤ 0 then Nat.max l0' mid else l0') (if k ≤ 1 then Nat.max l1' mid else l1') u0' u1' right = true →
        l0' * 2 ^ s ≤ x0 * 2 ^ p' → x0 * 2 ^ p' < u0' * 2 ^ s →
        l1' * 2 ^ s ≤ x1 * 2 ^ p' → x1 * 2 ^ p' < u1' * 2 ^ s →
        Kd * x0 * x1 ≤ Kn * F2 n x0 x1 := by
      intro l0' l1' u0' u1' p' ⟨⟨hk, okL⟩, okR⟩ al0 au0 al1 au1
      have h01p : x0 * 2 ^ p' ≤ x1 * 2 ^ p' := Nat.mul_le_mul_right _ h01
      have min_lt : ∀ a b y, y < a * 2 ^ s → y < b * 2 ^ s → y < Nat.min a b * 2 ^ s := fun a b y h1 h2 => by
        by_cases h : a ≤ b <;> simp [Nat.min_def, h] <;> assumption
      have max_le : ∀ a b y, a * 2 ^ s ≤ y → b * 2 ^ s ≤ y → Nat.max a b * 2 ^ s ≤ y := fun a b y h1 h2 => by
        by_cases h : a ≤ b <;> simp [Nat.max_def, h] <;> assumption
      match k, hk with
      | 0, _ =>
        rcases Nat.lt_or_ge (x0 * 2 ^ p') (mid * 2 ^ s) with hL | hR
        · exact ihl okL h01 h1n al0 (min_lt u0' mid _ au0 hL) al1 au1
        · exact ihr okR h01 h1n (max_le l0' mid _ al0 hR) au0 (max_le l1' mid _ al1 (Nat.le_trans hR h01p)) au1
      | 1, _ =>
        rcases Nat.lt_or_ge (x1 * 2 ^ p') (mid * 2 ^ s) with hL | hR
        · exact ihl okL h01 h1n al0 (min_lt u0' mid _ au0 (Nat.lt_of_le_of_lt h01p hL)) al1 (min_lt u1' mid _ au1 hL)
        · exact ihr okR h01 h1n al0 au0 (max_le l1' mid _ al1 hR) au1
    cases dbl with
    | false => exact hmain l0 l1 u0 u1 p hchk hl0 hu0 hl1 hu1
    | true =>
      have hd_le : ∀ a b, a * 2 ^ s ≤ b * 2 ^ p → 2 * a * 2 ^ s ≤ b * 2 ^ (p + 1) := fun a b h => by
        have e1 : 2 * a * 2 ^ s = 2 * (a * 2 ^ s) := by ac_rfl
        have e2 : b * 2 ^ (p + 1) = 2 * (b * 2 ^ p) := by rw [Nat.pow_succ]; ac_rfl
        rw [e1, e2]; exact Nat.mul_le_mul_left 2 h
      have hd_lt : ∀ a b, a * 2 ^ p < b * 2 ^ s → a * 2 ^ (p + 1) < 2 * b * 2 ^ s := fun a b h => by
        have e1 : a * 2 ^ (p + 1) = 2 * (a * 2 ^ p) := by rw [Nat.pow_succ]; ac_rfl
        have e2 : 2 * b * 2 ^ s = 2 * (b * 2 ^ s) := by ac_rfl
        rw [e1, e2]; omega
      exact hmain (2 * l0) (2 * l1) (2 * u0) (2 * u1) (p + 1) hchk
        (hd_le l0 x0 hl0) (hd_lt x0 u0 hu0) (hd_le l1 x1 hl1) (hd_lt x1 u1 hu1)

@[expose] public def checkTree3 (evalFn : Nat → Nat → Nat → Nat) (Kn Kd l0 l1 l2 u0 u1 u2 : Nat) : DTree → Bool
  | .empty => decide (u0 ≤ l0 ∨ u1 ≤ l1 ∨ u2 ≤ l2)
  | .leaf =>
    decide (l0 ≤ l1 ∧ l1 ≤ l2 ∧ l2 < 2 ^ 32 ∧ Kd * u0 * u1 * u2 ≤ Kn * evalFn l0 l1 l2)
  | .shr1 child =>
    decide (l0 % 2 = 0 ∧ l1 % 2 = 0 ∧ l2 % 2 = 0 ∧ u0 % 2 = 0 ∧ u1 % 2 = 0 ∧ u2 % 2 = 0) &&
    checkTree3 evalFn Kn Kd (l0 / 2) (l1 / 2) (l2 / 2) (u0 / 2) (u1 / 2) (u2 / 2) child
  | .split k mid dbl left right =>
    let (l0, l1, l2, u0, u1, u2) :=
      if dbl then (2 * l0, 2 * l1, 2 * l2, 2 * u0, 2 * u1, 2 * u2) else (l0, l1, l2, u0, u1, u2)
    let ul0 := if 0 ≤ k then Nat.min u0 mid else u0
    let ul1 := if 1 ≤ k then Nat.min u1 mid else u1
    let ul2 := if 2 ≤ k then Nat.min u2 mid else u2
    let lr0 := if k ≤ 0 then Nat.max l0 mid else l0
    let lr1 := if k ≤ 1 then Nat.max l1 mid else l1
    let lr2 := if k ≤ 2 then Nat.max l2 mid else l2
    decide (k < 3) && checkTree3 evalFn Kn Kd l0 l1 l2 ul0 ul1 ul2 left && checkTree3 evalFn Kn Kd lr0 lr1 lr2 u0 u1 u2 right

public theorem checkTree3_sound_gen
    {evalFn : Nat → Nat → Nat → Nat} {F : Nat → Nat → Nat → Nat → Nat}
    (hmono : ∀ {n a0 a1 a2 b0 b1 b2}, a0 ≤ b0 → a1 ≤ b1 → a2 ≤ b2 → F n a0 a1 a2 ≤ F n b0 b1 b2)
    (hdim : ∀ {m n a0 a1 a2}, m ≤ n → a0 ≤ 2 ^ m → a1 ≤ 2 ^ m → a2 ≤ 2 ^ m → F n a0 a1 a2 = F m a0 a1 a2)
    (hscale : ∀ k n a0 a1 a2, F (n + k) (a0 * 2 ^ k) (a1 * 2 ^ k) (a2 * 2 ^ k) = (2 ^ k) ^ 3 * F n a0 a1 a2)
    (hauto : ∀ {n a0 a1 a2}, a0 ≤ a1 → a1 ≤ a2 → a2 ≤ 2 ^ n → a2 < 2 ^ 64 → evalFn a0 a1 a2 = F n a0 a1 a2)
    {Kn Kd : Nat} (t : DTree) :
    ∀ {n l0 l1 l2 u0 u1 u2 x0 x1 x2 s p : Nat},
      checkTree3 evalFn Kn Kd l0 l1 l2 u0 u1 u2 t = true →
      x0 ≤ x1 → x1 ≤ x2 → x2 ≤ 2 ^ n →
      l0 * 2 ^ s ≤ x0 * 2 ^ p → x0 * 2 ^ p < u0 * 2 ^ s →
      l1 * 2 ^ s ≤ x1 * 2 ^ p → x1 * 2 ^ p < u1 * 2 ^ s →
      l2 * 2 ^ s ≤ x2 * 2 ^ p → x2 * 2 ^ p < u2 * 2 ^ s →
      Kd * x0 * x1 * x2 ≤ Kn * F n x0 x1 x2 := by
  induction t with
  | empty =>
    intro _ l0 l1 l2 u0 u1 u2 x0 x1 x2 s p hchk _ _ _ hl0 hu0 hl1 hu1 hl2 hu2
    simp only [checkTree3, decide_eq_true_eq] at hchk
    rcases hchk with h | h | h
    · have : u0 * 2 ^ s ≤ l0 * 2 ^ s := Nat.mul_le_mul_right _ h; omega
    · have : u1 * 2 ^ s ≤ l1 * 2 ^ s := Nat.mul_le_mul_right _ h; omega
    · have : u2 * 2 ^ s ≤ l2 * 2 ^ s := Nat.mul_le_mul_right _ h; omega
  | leaf =>
    intro n l0 l1 l2 u0 u1 u2 x0 x1 x2 s p hchk h01 h12 h2n hl0 hu0 hl1 hu1 hl2 hu2
    simp only [checkTree3, decide_eq_true_eq] at hchk
    obtain ⟨hl01, hl12, hl2_32, hleaf⟩ := hchk
    have hl2_64 : l2 < 2 ^ 64 := Nat.lt_trans hl2_32 (by decide)
    let N := Nat.max n (bitLen l2)
    have hN_n : n ≤ N := Nat.le_max_left _ _
    have hN_l : bitLen l2 ≤ N := Nat.le_max_right _ _
    have hbl : l2 < 2 ^ bitLen l2 := bitLen_lt hl2_64
    have hl2_N : l2 ≤ 2 ^ N := Nat.le_trans (Nat.le_of_lt hbl) (Nat.pow_le_pow_right (by decide) hN_l)
    have hx2_N : x2 ≤ 2 ^ N := Nat.le_trans h2n (Nat.pow_le_pow_right (by decide) hN_n)
    have hae : evalFn l0 l1 l2 = F N l0 l1 l2 := hauto hl01 hl12 hl2_N hl2_64
    have hFn : F N x0 x1 x2 = F n x0 x1 x2 := hdim hN_n (Nat.le_trans (Nat.le_trans h01 h12) h2n) (Nat.le_trans h12 h2n) h2n
    have hscale_l : (2 ^ s) ^ 3 * F N l0 l1 l2 = F (N + s + p) (l0 * 2 ^ s) (l1 * 2 ^ s) (l2 * 2 ^ s) := by
      have h1 := hscale s N l0 l1 l2
      have h2 := hdim (m := N + s) (n := N + s + p) (Nat.le_add_right _ _)
        (by rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_trans hl01 hl12) hl2_N))
        (by rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.le_trans hl12 hl2_N))
        (by rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ hl2_N)
      rw [h2, ← h1]
    have hscale_x : (2 ^ p) ^ 3 * F n x0 x1 x2 = F (N + s + p) (x0 * 2 ^ p) (x1 * 2 ^ p) (x2 * 2 ^ p) := by
      have h1 := hscale p (N + s) x0 x1 x2
      have h2 := hdim (m := N) (n := N + s) (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_trans h01 h12) hx2_N) (Nat.le_trans h12 hx2_N) hx2_N
      rw [← hFn, ← h2, ← h1]
    have hmo : (2 ^ s) ^ 3 * evalFn l0 l1 l2 ≤ (2 ^ p) ^ 3 * F n x0 x1 x2 := by
      rw [hae, hscale_l, hscale_x]; exact hmono hl0 hl1 hl2
    have hprod : (2 ^ p) ^ 3 * (Kd * x0 * x1 * x2) ≤ (2 ^ s) ^ 3 * (Kd * u0 * u1 * u2) := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_lt hu0) (Nat.le_of_lt hu1)) (Nat.le_of_lt hu2)
      have hmk := Nat.mul_le_mul_left Kd hm
      have el : Kd * (x0 * 2 ^ p * (x1 * 2 ^ p) * (x2 * 2 ^ p)) = (2 ^ p) ^ 3 * (Kd * x0 * x1 * x2) := by
        rw [Nat.pow_succ, Nat.pow_two]; ac_rfl
      have er : Kd * (u0 * 2 ^ s * (u1 * 2 ^ s) * (u2 * 2 ^ s)) = (2 ^ s) ^ 3 * (Kd * u0 * u1 * u2) := by
        rw [Nat.pow_succ, Nat.pow_two]; ac_rfl
      rw [← el, ← er]; exact hmk
    have hcomb : (2 ^ p) ^ 3 * (Kd * x0 * x1 * x2) ≤ (2 ^ p) ^ 3 * (Kn * F n x0 x1 x2) := by
      calc (2 ^ p) ^ 3 * (Kd * x0 * x1 * x2)
          ≤ (2 ^ s) ^ 3 * (Kd * u0 * u1 * u2) := hprod
        _ ≤ (2 ^ s) ^ 3 * (Kn * evalFn l0 l1 l2) := Nat.mul_le_mul_left _ hleaf
        _ = Kn * ((2 ^ s) ^ 3 * evalFn l0 l1 l2) := by ac_rfl
        _ ≤ Kn * ((2 ^ p) ^ 3 * F n x0 x1 x2) := Nat.mul_le_mul_left _ hmo
        _ = (2 ^ p) ^ 3 * (Kn * F n x0 x1 x2) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (Nat.two_pow_pos p))
  | shr1 child ih =>
    intro n l0 l1 l2 u0 u1 u2 x0 x1 x2 s p hchk h01 h12 h2n hl0 hu0 hl1 hu1 hl2 hu2
    simp only [checkTree3, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨e0, e1, e2, eu0, eu1, eu2⟩, hc⟩ := hchk
    have hs : ∀ a, a % 2 = 0 → a / 2 * 2 ^ (s + 1) = a * 2 ^ s := fun a ha => by
      have h2 : a / 2 * 2 = a := by omega
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ s) 2, ← Nat.mul_assoc, h2]
    exact ih hc h01 h12 h2n
      (by rw [hs l0 e0]; exact hl0) (by rw [hs u0 eu0]; exact hu0)
      (by rw [hs l1 e1]; exact hl1) (by rw [hs u1 eu1]; exact hu1)
      (by rw [hs l2 e2]; exact hl2) (by rw [hs u2 eu2]; exact hu2)
  | split k mid dbl left right ihl ihr =>
    intro n l0 l1 l2 u0 u1 u2 x0 x1 x2 s p hchk h01 h12 h2n hl0 hu0 hl1 hu1 hl2 hu2
    simp only [checkTree3, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hmain : ∀ l0' l1' l2' u0' u1' u2' p',
        (k < 3 ∧ checkTree3 evalFn Kn Kd l0' l1' l2' (if 0 ≤ k then Nat.min u0' mid else u0') (if 1 ≤ k then Nat.min u1' mid else u1') (if 2 ≤ k then Nat.min u2' mid else u2') left = true) ∧
        checkTree3 evalFn Kn Kd (if k ≤ 0 then Nat.max l0' mid else l0') (if k ≤ 1 then Nat.max l1' mid else l1') (if k ≤ 2 then Nat.max l2' mid else l2') u0' u1' u2' right = true →
        l0' * 2 ^ s ≤ x0 * 2 ^ p' → x0 * 2 ^ p' < u0' * 2 ^ s →
        l1' * 2 ^ s ≤ x1 * 2 ^ p' → x1 * 2 ^ p' < u1' * 2 ^ s →
        l2' * 2 ^ s ≤ x2 * 2 ^ p' → x2 * 2 ^ p' < u2' * 2 ^ s →
        Kd * x0 * x1 * x2 ≤ Kn * F n x0 x1 x2 := by
      intro l0' l1' l2' u0' u1' u2' p' ⟨⟨hk, okL⟩, okR⟩ al0 au0 al1 au1 al2 au2
      have h01p : x0 * 2 ^ p' ≤ x1 * 2 ^ p' := Nat.mul_le_mul_right _ h01
      have h12p : x1 * 2 ^ p' ≤ x2 * 2 ^ p' := Nat.mul_le_mul_right _ h12
      have min_lt : ∀ a b y, y < a * 2 ^ s → y < b * 2 ^ s → y < Nat.min a b * 2 ^ s := fun a b y h1 h2 => by
        by_cases h : a ≤ b <;> simp [Nat.min_def, h] <;> assumption
      have max_le : ∀ a b y, a * 2 ^ s ≤ y → b * 2 ^ s ≤ y → Nat.max a b * 2 ^ s ≤ y := fun a b y h1 h2 => by
        by_cases h : a ≤ b <;> simp [Nat.max_def, h] <;> assumption
      match k, hk with
      | 0, _ =>
        rcases Nat.lt_or_ge (x0 * 2 ^ p') (mid * 2 ^ s) with hL | hR
        · exact ihl okL h01 h12 h2n al0 (min_lt u0' mid _ au0 hL) al1 au1 al2 au2
        · exact ihr okR h01 h12 h2n (max_le l0' mid _ al0 hR) au0 (max_le l1' mid _ al1 (Nat.le_trans hR h01p)) au1 (max_le l2' mid _ al2 (Nat.le_trans hR (Nat.le_trans h01p h12p))) au2
      | 1, _ =>
        rcases Nat.lt_or_ge (x1 * 2 ^ p') (mid * 2 ^ s) with hL | hR
        · exact ihl okL h01 h12 h2n al0 (min_lt u0' mid _ au0 (Nat.lt_of_le_of_lt h01p hL)) al1 (min_lt u1' mid _ au1 hL) al2 au2
        · exact ihr okR h01 h12 h2n al0 au0 (max_le l1' mid _ al1 hR) au1 (max_le l2' mid _ al2 (Nat.le_trans hR h12p)) au2
      | 2, _ =>
        rcases Nat.lt_or_ge (x2 * 2 ^ p') (mid * 2 ^ s) with hL | hR
        · exact ihl okL h01 h12 h2n al0 (min_lt u0' mid _ au0 (Nat.lt_of_le_of_lt (Nat.le_trans h01p h12p) hL)) al1 (min_lt u1' mid _ au1 (Nat.lt_of_le_of_lt h12p hL)) al2 (min_lt u2' mid _ au2 hL)
        · exact ihr okR h01 h12 h2n al0 au0 al1 au1 (max_le l2' mid _ al2 hR) au2
    cases dbl with
    | false => exact hmain l0 l1 l2 u0 u1 u2 p hchk hl0 hu0 hl1 hu1 hl2 hu2
    | true =>
      have hd_le : ∀ a b, a * 2 ^ s ≤ b * 2 ^ p → 2 * a * 2 ^ s ≤ b * 2 ^ (p + 1) := fun a b h => by
        have e1 : 2 * a * 2 ^ s = 2 * (a * 2 ^ s) := by ac_rfl
        have e2 : b * 2 ^ (p + 1) = 2 * (b * 2 ^ p) := by rw [Nat.pow_succ]; ac_rfl
        rw [e1, e2]; exact Nat.mul_le_mul_left 2 h
      have hd_lt : ∀ a b, a * 2 ^ p < b * 2 ^ s → a * 2 ^ (p + 1) < 2 * b * 2 ^ s := fun a b h => by
        have e1 : a * 2 ^ (p + 1) = 2 * (a * 2 ^ p) := by rw [Nat.pow_succ]; ac_rfl
        have e2 : 2 * b * 2 ^ s = 2 * (b * 2 ^ s) := by ac_rfl
        rw [e1, e2]; omega
      exact hmain (2 * l0) (2 * l1) (2 * l2) (2 * u0) (2 * u1) (2 * u2) (p + 1) hchk
        (hd_le l0 x0 hl0) (hd_lt x0 u0 hu0) (hd_le l1 x1 hl1) (hd_lt x1 u1 hu1) (hd_le l2 x2 hl2) (hd_lt x2 u2 hu2)

@[expose] public def checkTree4 (evalFn : Nat → Nat → Nat → Nat → Nat) (Kn Kd l0 l1 l2 l3 u0 u1 u2 u3 : Nat) : DTree → Bool
  | .empty => decide (u0 ≤ l0 ∨ u1 ≤ l1 ∨ u2 ≤ l2 ∨ u3 ≤ l3)
  | .leaf =>
    decide (l0 ≤ l1 ∧ l1 ≤ l2 ∧ l2 ≤ l3 ∧ l3 < 2 ^ 32 ∧ Kd * u0 * u1 * u2 * u3 ≤ Kn * evalFn l0 l1 l2 l3)
  | .shr1 child =>
    decide (l0 % 2 = 0 ∧ l1 % 2 = 0 ∧ l2 % 2 = 0 ∧ l3 % 2 = 0 ∧
            u0 % 2 = 0 ∧ u1 % 2 = 0 ∧ u2 % 2 = 0 ∧ u3 % 2 = 0) &&
    checkTree4 evalFn Kn Kd (l0 / 2) (l1 / 2) (l2 / 2) (l3 / 2) (u0 / 2) (u1 / 2) (u2 / 2) (u3 / 2) child
  | .split k mid dbl left right =>
    let (l0, l1, l2, l3, u0, u1, u2, u3) :=
      if dbl then (2 * l0, 2 * l1, 2 * l2, 2 * l3, 2 * u0, 2 * u1, 2 * u2, 2 * u3)
      else (l0, l1, l2, l3, u0, u1, u2, u3)
    let ul0 := if 0 ≤ k then Nat.min u0 mid else u0
    let ul1 := if 1 ≤ k then Nat.min u1 mid else u1
    let ul2 := if 2 ≤ k then Nat.min u2 mid else u2
    let ul3 := if 3 ≤ k then Nat.min u3 mid else u3
    let lr0 := if k ≤ 0 then Nat.max l0 mid else l0
    let lr1 := if k ≤ 1 then Nat.max l1 mid else l1
    let lr2 := if k ≤ 2 then Nat.max l2 mid else l2
    let lr3 := if k ≤ 3 then Nat.max l3 mid else l3
    decide (k < 4) && checkTree4 evalFn Kn Kd l0 l1 l2 l3 ul0 ul1 ul2 ul3 left && checkTree4 evalFn Kn Kd lr0 lr1 lr2 lr3 u0 u1 u2 u3 right

public theorem checkTree4_sound {evalFn : Nat → Nat → Nat → Nat → Nat}
    (heval : ∀ {n a0 a1 a2 a3}, a0 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ 2 ^ n → a3 < 2 ^ 64 → evalFn a0 a1 a2 a3 = F4 n a0 a1 a2 a3)
    {Kn Kd : Nat} (t : DTree) :
    ∀ {n l0 l1 l2 l3 u0 u1 u2 u3 x0 x1 x2 x3 s p : Nat},
      checkTree4 evalFn Kn Kd l0 l1 l2 l3 u0 u1 u2 u3 t = true →
      x0 ≤ x1 → x1 ≤ x2 → x2 ≤ x3 → x3 ≤ 2 ^ n →
      l0 * 2 ^ s ≤ x0 * 2 ^ p → x0 * 2 ^ p < u0 * 2 ^ s →
      l1 * 2 ^ s ≤ x1 * 2 ^ p → x1 * 2 ^ p < u1 * 2 ^ s →
      l2 * 2 ^ s ≤ x2 * 2 ^ p → x2 * 2 ^ p < u2 * 2 ^ s →
      l3 * 2 ^ s ≤ x3 * 2 ^ p → x3 * 2 ^ p < u3 * 2 ^ s →
      Kd * x0 * x1 * x2 * x3 ≤ Kn * F4 n x0 x1 x2 x3 := by
  induction t with
  | empty =>
    intro _ l0 l1 l2 l3 u0 u1 u2 u3 x0 x1 x2 x3 s p hchk _ _ _ _ hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3
    simp only [checkTree4, decide_eq_true_eq] at hchk
    rcases hchk with h | h | h | h
    · have : u0 * 2 ^ s ≤ l0 * 2 ^ s := Nat.mul_le_mul_right _ h; omega
    · have : u1 * 2 ^ s ≤ l1 * 2 ^ s := Nat.mul_le_mul_right _ h; omega
    · have : u2 * 2 ^ s ≤ l2 * 2 ^ s := Nat.mul_le_mul_right _ h; omega
    · have : u3 * 2 ^ s ≤ l3 * 2 ^ s := Nat.mul_le_mul_right _ h; omega
  | leaf =>
    intro n l0 l1 l2 l3 u0 u1 u2 u3 x0 x1 x2 x3 s p hchk h01 h12 h23 h3n hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3
    simp only [checkTree4, decide_eq_true_eq] at hchk
    obtain ⟨hl01, hl12, hl23, hl3_32, hleaf⟩ := hchk
    have hl3_64 : l3 < 2 ^ 64 := Nat.lt_trans hl3_32 (by decide)
    let N := Nat.max n (bitLen l3)
    have hN_n : n ≤ N := Nat.le_max_left _ _
    have hN_l : bitLen l3 ≤ N := Nat.le_max_right _ _
    have hbl : l3 < 2 ^ bitLen l3 := bitLen_lt hl3_64
    have hl3_N : l3 ≤ 2 ^ N := Nat.le_trans (Nat.le_of_lt hbl) (Nat.pow_le_pow_right (by decide) hN_l)
    have hx3_N : x3 ≤ 2 ^ N := Nat.le_trans h3n (Nat.pow_le_pow_right (by decide) hN_n)
    have hae : evalFn l0 l1 l2 l3 = F4 N l0 l1 l2 l3 := heval hl01 hl12 hl23 hl3_N hl3_64
    have hFn : F4 N x0 x1 x2 x3 = F4 n x0 x1 x2 x3 :=
      F4_dim_indep hN_n (Nat.le_trans (Nat.le_trans h01 h12) (Nat.le_trans h23 h3n)) (Nat.le_trans h12 (Nat.le_trans h23 h3n)) (Nat.le_trans h23 h3n) h3n
    have hscale_l : (2 ^ s) ^ 4 * F4 N l0 l1 l2 l3 = F4 (N + s + p) (l0 * 2 ^ s) (l1 * 2 ^ s) (l2 * 2 ^ s) (l3 * 2 ^ s) := by
      have h1 := F4_scale_pow2 s N l0 l1 l2 l3
      have h2 := F4_dim_indep (m := N + s) (n := N + s + p) (Nat.le_add_right _ _)
        (by rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_trans hl01 hl12) (Nat.le_trans hl23 hl3_N)))
        (by rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.le_trans hl12 (Nat.le_trans hl23 hl3_N)))
        (by rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.le_trans hl23 hl3_N))
        (by rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ hl3_N)
      rw [h2, ← h1]
    have hscale_x : (2 ^ p) ^ 4 * F4 n x0 x1 x2 x3 = F4 (N + s + p) (x0 * 2 ^ p) (x1 * 2 ^ p) (x2 * 2 ^ p) (x3 * 2 ^ p) := by
      have h1 := F4_scale_pow2 p (N + s) x0 x1 x2 x3
      have h2 := F4_dim_indep (m := N) (n := N + s) (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_trans h01 h12) (Nat.le_trans h23 hx3_N))
        (Nat.le_trans h12 (Nat.le_trans h23 hx3_N))
        (Nat.le_trans h23 hx3_N) hx3_N
      rw [← hFn, ← h2, ← h1]
    have hmo : (2 ^ s) ^ 4 * evalFn l0 l1 l2 l3 ≤ (2 ^ p) ^ 4 * F4 n x0 x1 x2 x3 := by
      rw [hae, hscale_l, hscale_x]; exact F4_mono hl0 hl1 hl2 hl3
    have hprod : (2 ^ p) ^ 4 * (Kd * x0 * x1 * x2 * x3) ≤ (2 ^ s) ^ 4 * (Kd * u0 * u1 * u2 * u3) := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_lt hu0) (Nat.le_of_lt hu1)) (Nat.mul_le_mul (Nat.le_of_lt hu2) (Nat.le_of_lt hu3))
      have hmk := Nat.mul_le_mul_left Kd hm
      have el : Kd * (x0 * 2 ^ p * (x1 * 2 ^ p) * (x2 * 2 ^ p * (x3 * 2 ^ p))) = (2 ^ p) ^ 4 * (Kd * x0 * x1 * x2 * x3) := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_two]; ac_rfl
      have er : Kd * (u0 * 2 ^ s * (u1 * 2 ^ s) * (u2 * 2 ^ s * (u3 * 2 ^ s))) = (2 ^ s) ^ 4 * (Kd * u0 * u1 * u2 * u3) := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_two]; ac_rfl
      rw [← el, ← er]; exact hmk
    have hcomb : (2 ^ p) ^ 4 * (Kd * x0 * x1 * x2 * x3) ≤ (2 ^ p) ^ 4 * (Kn * F4 n x0 x1 x2 x3) := by
      calc (2 ^ p) ^ 4 * (Kd * x0 * x1 * x2 * x3)
          ≤ (2 ^ s) ^ 4 * (Kd * u0 * u1 * u2 * u3) := hprod
        _ ≤ (2 ^ s) ^ 4 * (Kn * evalFn l0 l1 l2 l3) := Nat.mul_le_mul_left _ hleaf
        _ = Kn * ((2 ^ s) ^ 4 * evalFn l0 l1 l2 l3) := by ac_rfl
        _ ≤ Kn * ((2 ^ p) ^ 4 * F4 n x0 x1 x2 x3) := Nat.mul_le_mul_left _ hmo
        _ = (2 ^ p) ^ 4 * (Kn * F4 n x0 x1 x2 x3) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (Nat.two_pow_pos p))
  | shr1 child ih =>
    intro n l0 l1 l2 l3 u0 u1 u2 u3 x0 x1 x2 x3 s p hchk h01 h12 h23 h3n hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3
    simp only [checkTree4, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨e0, e1, e2, e3, eu0, eu1, eu2, eu3⟩, hc⟩ := hchk
    have hs : ∀ a, a % 2 = 0 → a / 2 * 2 ^ (s + 1) = a * 2 ^ s := fun a ha => by
      have h2 : a / 2 * 2 = a := by omega
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ s) 2, ← Nat.mul_assoc, h2]
    exact ih hc h01 h12 h23 h3n
      (by rw [hs l0 e0]; exact hl0) (by rw [hs u0 eu0]; exact hu0)
      (by rw [hs l1 e1]; exact hl1) (by rw [hs u1 eu1]; exact hu1)
      (by rw [hs l2 e2]; exact hl2) (by rw [hs u2 eu2]; exact hu2)
      (by rw [hs l3 e3]; exact hl3) (by rw [hs u3 eu3]; exact hu3)
  | split k mid dbl left right ihl ihr =>
    intro n l0 l1 l2 l3 u0 u1 u2 u3 x0 x1 x2 x3 s p hchk h01 h12 h23 h3n hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3
    simp only [checkTree4, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hmain : ∀ l0' l1' l2' l3' u0' u1' u2' u3' p',
        (k < 4 ∧ checkTree4 evalFn Kn Kd l0' l1' l2' l3' (if 0 ≤ k then Nat.min u0' mid else u0') (if 1 ≤ k then Nat.min u1' mid else u1') (if 2 ≤ k then Nat.min u2' mid else u2') (if 3 ≤ k then Nat.min u3' mid else u3') left = true) ∧
        checkTree4 evalFn Kn Kd (if k ≤ 0 then Nat.max l0' mid else l0') (if k ≤ 1 then Nat.max l1' mid else l1') (if k ≤ 2 then Nat.max l2' mid else l2') (if k ≤ 3 then Nat.max l3' mid else l3') u0' u1' u2' u3' right = true →
        l0' * 2 ^ s ≤ x0 * 2 ^ p' → x0 * 2 ^ p' < u0' * 2 ^ s →
        l1' * 2 ^ s ≤ x1 * 2 ^ p' → x1 * 2 ^ p' < u1' * 2 ^ s →
        l2' * 2 ^ s ≤ x2 * 2 ^ p' → x2 * 2 ^ p' < u2' * 2 ^ s →
        l3' * 2 ^ s ≤ x3 * 2 ^ p' → x3 * 2 ^ p' < u3' * 2 ^ s →
        Kd * x0 * x1 * x2 * x3 ≤ Kn * F4 n x0 x1 x2 x3 := by
      intro l0' l1' l2' l3' u0' u1' u2' u3' p' ⟨⟨hk, okL⟩, okR⟩ al0 au0 al1 au1 al2 au2 al3 au3
      have h01p : x0 * 2 ^ p' ≤ x1 * 2 ^ p' := Nat.mul_le_mul_right _ h01
      have h12p : x1 * 2 ^ p' ≤ x2 * 2 ^ p' := Nat.mul_le_mul_right _ h12
      have h23p : x2 * 2 ^ p' ≤ x3 * 2 ^ p' := Nat.mul_le_mul_right _ h23
      have min_lt : ∀ a b y, y < a * 2 ^ s → y < b * 2 ^ s → y < Nat.min a b * 2 ^ s := fun a b y h1 h2 => by
        by_cases h : a ≤ b <;> simp [Nat.min_def, h] <;> assumption
      have max_le : ∀ a b y, a * 2 ^ s ≤ y → b * 2 ^ s ≤ y → Nat.max a b * 2 ^ s ≤ y := fun a b y h1 h2 => by
        by_cases h : a ≤ b <;> simp [Nat.max_def, h] <;> assumption
      match k, hk with
      | 0, _ =>
        rcases Nat.lt_or_ge (x0 * 2 ^ p') (mid * 2 ^ s) with hL | hR
        · exact ihl okL h01 h12 h23 h3n al0 (min_lt u0' mid _ au0 hL) al1 au1 al2 au2 al3 au3
        · exact ihr okR h01 h12 h23 h3n (max_le l0' mid _ al0 hR) au0 (max_le l1' mid _ al1 (Nat.le_trans hR h01p)) au1 (max_le l2' mid _ al2 (Nat.le_trans hR (Nat.le_trans h01p h12p))) au2 (max_le l3' mid _ al3 (Nat.le_trans hR (Nat.le_trans (Nat.le_trans h01p h12p) h23p))) au3
      | 1, _ =>
        rcases Nat.lt_or_ge (x1 * 2 ^ p') (mid * 2 ^ s) with hL | hR
        · exact ihl okL h01 h12 h23 h3n al0 (min_lt u0' mid _ au0 (Nat.lt_of_le_of_lt h01p hL)) al1 (min_lt u1' mid _ au1 hL) al2 au2 al3 au3
        · exact ihr okR h01 h12 h23 h3n al0 au0 (max_le l1' mid _ al1 hR) au1 (max_le l2' mid _ al2 (Nat.le_trans hR h12p)) au2 (max_le l3' mid _ al3 (Nat.le_trans hR (Nat.le_trans h12p h23p))) au3
      | 2, _ =>
        rcases Nat.lt_or_ge (x2 * 2 ^ p') (mid * 2 ^ s) with hL | hR
        · exact ihl okL h01 h12 h23 h3n al0 (min_lt u0' mid _ au0 (Nat.lt_of_le_of_lt (Nat.le_trans h01p h12p) hL)) al1 (min_lt u1' mid _ au1 (Nat.lt_of_le_of_lt h12p hL)) al2 (min_lt u2' mid _ au2 hL) al3 au3
        · exact ihr okR h01 h12 h23 h3n al0 au0 al1 au1 (max_le l2' mid _ al2 hR) au2 (max_le l3' mid _ al3 (Nat.le_trans hR h23p)) au3
      | 3, _ =>
        rcases Nat.lt_or_ge (x3 * 2 ^ p') (mid * 2 ^ s) with hL | hR
        · exact ihl okL h01 h12 h23 h3n al0 (min_lt u0' mid _ au0 (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_trans h01p h12p) h23p) hL)) al1 (min_lt u1' mid _ au1 (Nat.lt_of_le_of_lt (Nat.le_trans h12p h23p) hL)) al2 (min_lt u2' mid _ au2 (Nat.lt_of_le_of_lt h23p hL)) al3 (min_lt u3' mid _ au3 hL)
        · exact ihr okR h01 h12 h23 h3n al0 au0 al1 au1 al2 au2 (max_le l3' mid _ al3 hR) au3
    cases dbl with
    | false => exact hmain l0 l1 l2 l3 u0 u1 u2 u3 p hchk hl0 hu0 hl1 hu1 hl2 hu2 hl3 hu3
    | true =>
      have hd_le : ∀ a b, a * 2 ^ s ≤ b * 2 ^ p → 2 * a * 2 ^ s ≤ b * 2 ^ (p + 1) := fun a b h => by
        have e1 : 2 * a * 2 ^ s = 2 * (a * 2 ^ s) := by ac_rfl
        have e2 : b * 2 ^ (p + 1) = 2 * (b * 2 ^ p) := by rw [Nat.pow_succ]; ac_rfl
        rw [e1, e2]; exact Nat.mul_le_mul_left 2 h
      have hd_lt : ∀ a b, a * 2 ^ p < b * 2 ^ s → a * 2 ^ (p + 1) < 2 * b * 2 ^ s := fun a b h => by
        have e1 : a * 2 ^ (p + 1) = 2 * (a * 2 ^ p) := by rw [Nat.pow_succ]; ac_rfl
        have e2 : 2 * b * 2 ^ s = 2 * (b * 2 ^ s) := by ac_rfl
        rw [e1, e2]; omega
      exact hmain (2 * l0) (2 * l1) (2 * l2) (2 * l3) (2 * u0) (2 * u1) (2 * u2) (2 * u3) (p + 1) hchk
        (hd_le l0 x0 hl0) (hd_lt x0 u0 hu0) (hd_le l1 x1 hl1) (hd_lt x1 u1 hu1)
        (hd_le l2 x2 hl2) (hd_lt x2 u2 hu2) (hd_le l3 x3 hl3) (hd_lt x3 u3 hu3)

end NonlocalMagic.Pillar1
