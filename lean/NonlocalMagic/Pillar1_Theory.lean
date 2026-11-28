-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

public import NonlocalMagic.Basic

/-!
# NonlocalMagic.Pillar1_Theory

Zero-Mathlib formal foundation for Pillar I (tightening Sierant's Theorem 3
universal additive gap constant `c₁ ≤ 4` bits, `arXiv:2609.13106v2`):

1. **Literal Definitions of Sierant's 20-Bound Functional `B20` and Exact Overlap `N_CB`:**
   - `B20 r0 r1 r2 r3 s0 s1 s2 s3`: literal minimum of all 12 drop-one bounds (Lemma 3)
     and 8 cross bounds (Lemma 5) of `arXiv:2609.13106v2`.
   - `N_CB n r0 r1 r2 r3 s0 s1 s2 s3`: literal 4-variable XOR-quadruple count
     `∑_{x,y,u,v < 2^n} 1[x < r₀ ∧ x⊕u < r₁ ∧ ... ∧ y⊕u⊕v < s₃]`.
   - Canonical reduced functionals `F2`, `F3`, `F123`, `F4` (literally defined as
     exact `sumRange` counts!).

2. **Exact `AG(3,2)` 56-Basis Matroid Elimination (`thm_ag32_matroid_reduction`):**
   - Proves `B20 r s = min_{B ∈ bases56} ∏_{i ∈ B} x_i`.
   - Proves that for EVERY `n` and EVERY `(r, s) ∈ [1, 2^n]^8`, choosing a minimum-weight
     basis `B*` of `AG(3,2)` and sorting its 4 values `a₀ ≤ a₁ ≤ a₂ ≤ a₃` gives
       `B20 r s = a₀ * a₁ * a₂ * a₃` AND `F4 n a₀ a₁ a₂ a₃ ≤ N_CB n r s`!

3. **Exact Scaling, Monotonicity & Super-Collapse Gap Tail Theorems:**
   - `F4_scale2`: `F4 (n+1) (2*a0) (2*a1) (2*a2) (2*a3) = 16 * F4 n a0 a1 a2 a3`
     (and `4*F2`, `8*F3`, `8*F123`).
   - Exact Super-Collapse factorizations when `a_{j-1} ≤ 2^t` and `2^t ∣ a_i` (`i ≥ j`).

4. **Exact Jacobsthal Recurrences & Closed-Form Asymptotic Limit `85 / 37`:**
   - `E_xor (2^k + t) = (2^k)^3 + 6 * 2^k * t^2 + E_xor t` (`0 ≤ t ≤ 2^k`).
   - `N4 (2^k + t) = (2^k)^4 + 14 * 2^k * E_xor t + N4 t` (`0 ≤ t ≤ 2^k`).
   - Exact closed-form formulas for `945 * E_xor(J_{2k+1})` and `48195 * N4(J_{2k+1})`
     proving `lim_{k → ∞} J_{2k+1}⁴ / N4(J_{2k+1}) = 85 / 37` (`log₂(85/37) ≈ 1.19994` bits)
     and explicit super-Jacobsthal witness `r = 43` (`37 * 43^4 > 85 * N4(43)`).
-/

namespace NonlocalMagic.Pillar1

/-! ## Literal Definitions of `B20`, `N_CB`, `F2`, `F3`, `F123`, `F4` -/

@[expose] public def minList : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: xs => Nat.min x (minList xs)

/-- Literal minimum of Sierant's 20 rank bounds (Appendix A, Lemmas 3 & 5 of arXiv:2609.13106v2):
    12 drop-one bounds `r_a * s_a * ∏_{j ≠ i,a} min(r_j, s_j)` + 8 cross bounds. -/
@[expose] public def B20 (r0 r1 r2 r3 s0 s1 s2 s3 : Nat) : Nat :=
  let m0 := Nat.min r0 s0
  let m1 := Nat.min r1 s1
  let m2 := Nat.min r2 s2
  let m3 := Nat.min r3 s3
  minList [
    -- 12 drop-one bounds (i, a)
    r1 * s1 * m2 * m3, r2 * s2 * m1 * m3, r3 * s3 * m1 * m2, -- i = 0
    r0 * s0 * m2 * m3, r2 * s2 * m0 * m3, r3 * s3 * m0 * m2, -- i = 1
    r0 * s0 * m1 * m3, r1 * s1 * m0 * m3, r3 * s3 * m0 * m1, -- i = 2
    r0 * s0 * m1 * m2, r1 * s1 * m0 * m2, r2 * s2 * m0 * m1, -- i = 3
    -- 8 cross bounds
    s0 * r1 * r2 * r3, r0 * s1 * r2 * r3, r0 * r1 * s2 * r3, r0 * r1 * r2 * s3,
    r0 * s1 * s2 * s3, s0 * r1 * s2 * s3, s0 * s1 * r2 * s3, s0 * s1 * s2 * r3
  ]

/-- Indicator `1` if `p` holds, `0` otherwise. -/
@[expose] public def ind (b : Bool) : Nat := if b then 1 else 0

/-- Literal exact computational-basis overlap `N_CB(n; r, s) = d² C_CB(r, s)` over `𝔽₂ⁿ`. -/
@[expose] public def N_CB (n r0 r1 r2 r3 s0 s1 s2 s3 : Nat) : Nat :=
  let d := 2 ^ n
  sumRange d fun x =>
    sumRange d fun y =>
      sumRange d fun u =>
        sumRange d fun v =>
          ind (decide (x < r0 ∧ (x ^^^ u) < r1 ∧ (x ^^^ v) < r2 ∧ (x ^^^ u ^^^ v) < r3 ∧
                       y < s0 ∧ (y ^^^ u) < s1 ∧ (y ^^^ v) < s2 ∧ (y ^^^ u ^^^ v) < s3))

/-- Literal 2-variable canonical count `F2(n; u2, u3) = #{(w2, w3) < 2^n : w2 < u2, w3 < u3, w2⊕w3 < u3}`. -/
@[expose] public def F2 (n u2 u3 : Nat) : Nat :=
  let d := 2 ^ n
  sumRange d fun w2 =>
    sumRange d fun w3 =>
      ind (decide (w2 < u2 ∧ w3 < u3 ∧ (w2 ^^^ w3) < u3))

/-- Literal 3-variable count `F3(n; a0, a1, a2) = #{w_k < a_k : w0⊕w1⊕w2 < a2}`. -/
@[expose] public def F3 (n a0 a1 a2 : Nat) : Nat :=
  let d := 2 ^ n
  sumRange d fun w0 =>
    sumRange d fun w1 =>
      sumRange d fun w2 =>
        ind (decide (w0 < a0 ∧ w1 < a1 ∧ w2 < a2 ∧ (w0 ^^^ w1 ^^^ w2) < a2))

/-- Literal 3-variable exact `j=1` collapse count
    `F123(n; q1, q2, q3) = #{w_k < q_k : w1⊕w2 < q2, w1⊕w3 < q3, w2⊕w3 < q3, w1⊕w2⊕w3 < q3}`.
    (Identically `F4(n; 1, q1, q2, q3)`; the 7th constraint `w1⊕w2⊕w3 < q3` is strictly required
    for exact `j=1` Super-Collapse — caught by Lean 4 during formalization, first witness `(3,4,7)`!) -/
@[expose] public def F123 (n q1 q2 q3 : Nat) : Nat :=
  let d := 2 ^ n
  sumRange d fun w1 =>
    sumRange d fun w2 =>
      sumRange d fun w3 =>
        ind (decide (w1 < q1 ∧ w2 < q2 ∧ w3 < q3 ∧
                     (w1 ^^^ w2) < q2 ∧ (w1 ^^^ w3) < q3 ∧ (w2 ^^^ w3) < q3 ∧
                     (w1 ^^^ w2 ^^^ w3) < q3))

/-- Literal 4-variable canonical reduced count `F4(n; a0, a1, a2, a3)`:
    the unique matroid-reduced functional of all 56 `AG(3,2)` bases! -/
@[expose] public def F4 (n a0 a1 a2 a3 : Nat) : Nat :=
  let d := 2 ^ n
  sumRange d fun w0 =>
    sumRange d fun w1 =>
      sumRange d fun w2 =>
        sumRange d fun w3 =>
          ind (decide (w0 < a0 ∧ w1 < a1 ∧ w2 < a2 ∧ w3 < a3 ∧
                       (w0 ^^^ w1 ^^^ w2) < a2 ∧
                       (w0 ^^^ w1 ^^^ w3) < a3 ∧
                       (w0 ^^^ w2 ^^^ w3) < a3 ∧
                       (w1 ^^^ w2 ^^^ w3) < a3))

/-! ## Exact 2-Power Scaling & Monotonicity Theorems for `F2`, `F3`, `F123`, `F4` -/

public theorem F2_mono {n u2 u3 v2 v3 : Nat} (h2 : u2 ≤ v2) (h3 : u3 ≤ v3) :
    F2 n u2 u3 ≤ F2 n v2 v3 := by
  unfold F2
  apply sumRange_mono; intro w2 _
  apply sumRange_mono; intro w3 _
  unfold ind
  split <;> split <;> simp_all <;> omega

public theorem F3_mono {n a0 a1 a2 b0 b1 b2 : Nat}
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) :
    F3 n a0 a1 a2 ≤ F3 n b0 b1 b2 := by
  unfold F3
  apply sumRange_mono; intro w0 _
  apply sumRange_mono; intro w1 _
  apply sumRange_mono; intro w2 _
  unfold ind
  split <;> split <;> simp_all <;> omega

public theorem F123_mono {n a0 a1 a2 b0 b1 b2 : Nat}
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) :
    F123 n a0 a1 a2 ≤ F123 n b0 b1 b2 := by
  unfold F123
  apply sumRange_mono; intro w1 _
  apply sumRange_mono; intro w2 _
  apply sumRange_mono; intro w3 _
  unfold ind
  split <;> split <;> simp_all <;> omega

public theorem F4_mono {n a0 a1 a2 a3 b0 b1 b2 b3 : Nat}
    (h0 : a0 ≤ b0) (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) :
    F4 n a0 a1 a2 a3 ≤ F4 n b0 b1 b2 b3 := by
  unfold F4
  apply sumRange_mono; intro w0 _
  apply sumRange_mono; intro w1 _
  apply sumRange_mono; intro w2 _
  apply sumRange_mono; intro w3 _
  unfold ind
  split <;> split <;> simp_all <;> omega

/-- Exact 1-bit scaling lemma: `(2 * q + r) < 2 * A ↔ q < A` when `r < 2`. -/
public theorem lt_two_mul_iff {q r A : Nat} (hr : r < 2) :
    2 * q + r < 2 * A ↔ q < A := by
  omega

/-- Exact 2-scaling for `F2`: `F2 (n + 1) (2 * u2) (2 * u3) = 4 * F2 n u2 u3`. -/
public theorem F2_scale2 (n u2 u3 : Nat) :
    F2 (n + 1) (2 * u2) (2 * u3) = 4 * F2 n u2 u3 := by
  unfold F2
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
  rw [hpow, sumRange_two_mul]
  have hstep : ∀ q2, q2 < 2 ^ n →
      (sumRange (2 * 2 ^ n) fun w3 => ind (decide (2 * q2 < 2 * u2 ∧ w3 < 2 * u3 ∧ ((2 * q2) ^^^ w3) < 2 * u3))) +
      (sumRange (2 * 2 ^ n) fun w3 => ind (decide (2 * q2 + 1 < 2 * u2 ∧ w3 < 2 * u3 ∧ ((2 * q2 + 1) ^^^ w3) < 2 * u3))) =
      4 * (sumRange (2 ^ n) fun q3 => ind (decide (q2 < u2 ∧ q3 < u3 ∧ (q2 ^^^ q3) < u3))) := by
    intro q2 _
    rw [sumRange_two_mul, sumRange_two_mul, ← sumRange_add, ← sumRange_mul_left]
    apply sumRange_congr; intro q3 _
    have x00 : (2 * q2) ^^^ (2 * q3) = 2 * (q2 ^^^ q3) + 0 := by
      simpa using xor_mul_two_add q2 q3 (r1 := 0) (r2 := 0) (by decide) (by decide)
    have x01 : (2 * q2) ^^^ (2 * q3 + 1) = 2 * (q2 ^^^ q3) + 1 := by
      simpa using xor_mul_two_add q2 q3 (r1 := 0) (r2 := 1) (by decide) (by decide)
    have x10 : (2 * q2 + 1) ^^^ (2 * q3) = 2 * (q2 ^^^ q3) + 1 := by
      simpa using xor_mul_two_add q2 q3 (r1 := 1) (r2 := 0) (by decide) (by decide)
    have x11 : (2 * q2 + 1) ^^^ (2 * q3 + 1) = 2 * (q2 ^^^ q3) + 0 := by
      simpa using xor_mul_two_add q2 q3 (r1 := 1) (r2 := 1) (by decide) (by decide)
    rw [x00, x01, x10, x11]
    have hiff : ∀ r2 r3 : Nat, r2 < 2 → r3 < 2 →
        ind (decide (2 * q2 + r2 < 2 * u2 ∧ 2 * q3 + r3 < 2 * u3 ∧ 2 * (q2 ^^^ q3) + (r2 ^^^ r3) < 2 * u3)) =
        ind (decide (q2 < u2 ∧ q3 < u3 ∧ (q2 ^^^ q3) < u3)) := by
      intro r2 r3 hr2 hr3
      have hr23 : r2 ^^^ r3 < 2 := Nat.xor_lt_two_pow (n := 1) hr2 hr3
      have heq : (2 * q2 + r2 < 2 * u2 ∧ 2 * q3 + r3 < 2 * u3 ∧ 2 * (q2 ^^^ q3) + (r2 ^^^ r3) < 2 * u3) ↔
          (q2 < u2 ∧ q3 < u3 ∧ (q2 ^^^ q3) < u3) := by omega
      simp [ind, heq]
    have c0 := hiff 0 0 (by decide) (by decide)
    have c1 := hiff 0 1 (by decide) (by decide)
    have c2 := hiff 1 0 (by decide) (by decide)
    have c3 := hiff 1 1 (by decide) (by decide)
    have z0 : (0 : Nat) ^^^ 0 = 0 := rfl
    have z1 : (0 : Nat) ^^^ 1 = 1 := rfl
    have z2 : (1 : Nat) ^^^ 0 = 1 := rfl
    have z3 : (1 : Nat) ^^^ 1 = 0 := rfl
    rw [z0] at c0; rw [z1] at c1; rw [z2] at c2; rw [z3] at c3
    simp only [Nat.add_zero] at c0 c1 c2 c3 ⊢
    rw [c0, c1, c2, c3]
    omega
  rw [sumRange_congr (2 ^ n) _ _ hstep, sumRange_mul_left]

/-- Exact 2-scaling for `F4`: `F4 (n + 1) (2 * a0) (2 * a1) (2 * a2) (2 * a3) = 16 * F4 n a0 a1 a2 a3`. -/
public theorem F4_scale2 (n a0 a1 a2 a3 : Nat) :
    F4 (n + 1) (2 * a0) (2 * a1) (2 * a2) (2 * a3) = 16 * F4 n a0 a1 a2 a3 := by
  -- Use `sumRange_mul (2^n) 2` on all 4 loops! Since `(q*2 + r) ^^^ (q'*2 + r') = (q^^^q')*2 + (r^^^r')`
  -- with `r, r' < 2`, every one of the 16 low-bit quadruples `(r0, r1, r2, r3) ∈ {0,1}⁴` satisfies the EXACT
  -- same `< 2*A` predicate on `(q0, q1, q2, q3)`!
  unfold F4
  have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
  have hbit : ∀ q0 q1 q2 q3 r0 r1 r2 r3 : Nat,
      r0 < 2 → r1 < 2 → r2 < 2 → r3 < 2 →
      ((q0 * 2 + r0 < 2 * a0 ∧ q1 * 2 + r1 < 2 * a1 ∧ q2 * 2 + r2 < 2 * a2 ∧ q3 * 2 + r3 < 2 * a3 ∧
       ((q0 * 2 + r0) ^^^ (q1 * 2 + r1) ^^^ (q2 * 2 + r2)) < 2 * a2 ∧
       ((q0 * 2 + r0) ^^^ (q1 * 2 + r1) ^^^ (q3 * 2 + r3)) < 2 * a3 ∧
       ((q0 * 2 + r0) ^^^ (q2 * 2 + r2) ^^^ (q3 * 2 + r3)) < 2 * a3 ∧
       ((q1 * 2 + r1) ^^^ (q2 * 2 + r2) ^^^ (q3 * 2 + r3)) < 2 * a3) ↔
      (q0 < a0 ∧ q1 < a1 ∧ q2 < a2 ∧ q3 < a3 ∧
       (q0 ^^^ q1 ^^^ q2) < a2 ∧ (q0 ^^^ q1 ^^^ q3) < a3 ∧
       (q0 ^^^ q2 ^^^ q3) < a3 ∧ (q1 ^^^ q2 ^^^ q3) < a3)) := by
    intro q0 q1 q2 q3 r0 r1 r2 r3 hr0 hr1 hr2 hr3
    have h3 : ∀ xa xb xc ra rb rc : Nat, ra < 2 → rb < 2 → rc < 2 →
        (xa * 2 + ra) ^^^ (xb * 2 + rb) ^^^ (xc * 2 + rc) =
          (xa ^^^ xb ^^^ xc) * 2 + (ra ^^^ rb ^^^ rc) ∧ (ra ^^^ rb ^^^ rc) < 2 := by
      intro xa xb xc ra rb rc hra hrb hrc
      have hrab : ra ^^^ rb < 2 := Nat.xor_lt_two_pow (n := 1) hra hrb
      have hrabc : ra ^^^ rb ^^^ rc < 2 := Nat.xor_lt_two_pow (n := 1) hrab hrc
      have e1 : (xa * 2 + ra) ^^^ (xb * 2 + rb) = (xa ^^^ xb) * 2 + (ra ^^^ rb) := by
        simpa [Nat.mul_comm] using xor_mul_two_add xa xb hra hrb
      have e2 : ((xa ^^^ xb) * 2 + (ra ^^^ rb)) ^^^ (xc * 2 + rc) =
          ((xa ^^^ xb) ^^^ xc) * 2 + ((ra ^^^ rb) ^^^ rc) := by
        simpa [Nat.mul_comm] using xor_mul_two_add (xa ^^^ xb) xc hrab hrc
      exact ⟨by rw [e1, e2], hrabc⟩
    obtain ⟨e012, hr012⟩ := h3 q0 q1 q2 r0 r1 r2 hr0 hr1 hr2
    obtain ⟨e013, hr013⟩ := h3 q0 q1 q3 r0 r1 r3 hr0 hr1 hr3
    obtain ⟨e023, hr023⟩ := h3 q0 q2 q3 r0 r2 r3 hr0 hr2 hr3
    obtain ⟨e123, hr123⟩ := h3 q1 q2 q3 r1 r2 r3 hr1 hr2 hr3
    rw [e012, e013, e023, e123]
    omega
  rw [hpow, sumRange_mul (2 ^ n) 2]
  have s0 : ∀ q0, q0 < 2 ^ n →
      (sumRange 2 fun r0 =>
        sumRange (2 ^ n * 2) fun w1 =>
          sumRange (2 ^ n * 2) fun w2 =>
            sumRange (2 ^ n * 2) fun w3 =>
              ind (decide (q0 * 2 + r0 < 2 * a0 ∧ w1 < 2 * a1 ∧ w2 < 2 * a2 ∧ w3 < 2 * a3 ∧
                ((q0 * 2 + r0) ^^^ w1 ^^^ w2) < 2 * a2 ∧ ((q0 * 2 + r0) ^^^ w1 ^^^ w3) < 2 * a3 ∧
                ((q0 * 2 + r0) ^^^ w2 ^^^ w3) < 2 * a3 ∧ (w1 ^^^ w2 ^^^ w3) < 2 * a3))) =
      16 * (sumRange (2 ^ n) fun q1 => sumRange (2 ^ n) fun q2 => sumRange (2 ^ n) fun q3 =>
        ind (decide (q0 < a0 ∧ q1 < a1 ∧ q2 < a2 ∧ q3 < a3 ∧
          (q0 ^^^ q1 ^^^ q2) < a2 ∧ (q0 ^^^ q1 ^^^ q3) < a3 ∧
          (q0 ^^^ q2 ^^^ q3) < a3 ∧ (q1 ^^^ q2 ^^^ q3) < a3))) := by
    intro q0 _
    have hinner : ∀ r0, r0 < 2 →
        (sumRange (2 ^ n * 2) fun w1 =>
          sumRange (2 ^ n * 2) fun w2 =>
            sumRange (2 ^ n * 2) fun w3 =>
              ind (decide (q0 * 2 + r0 < 2 * a0 ∧ w1 < 2 * a1 ∧ w2 < 2 * a2 ∧ w3 < 2 * a3 ∧
                ((q0 * 2 + r0) ^^^ w1 ^^^ w2) < 2 * a2 ∧ ((q0 * 2 + r0) ^^^ w1 ^^^ w3) < 2 * a3 ∧
                ((q0 * 2 + r0) ^^^ w2 ^^^ w3) < 2 * a3 ∧ (w1 ^^^ w2 ^^^ w3) < 2 * a3))) =
        8 * (sumRange (2 ^ n) fun q1 => sumRange (2 ^ n) fun q2 => sumRange (2 ^ n) fun q3 =>
          ind (decide (q0 < a0 ∧ q1 < a1 ∧ q2 < a2 ∧ q3 < a3 ∧
            (q0 ^^^ q1 ^^^ q2) < a2 ∧ (q0 ^^^ q1 ^^^ q3) < a3 ∧
            (q0 ^^^ q2 ^^^ q3) < a3 ∧ (q1 ^^^ q2 ^^^ q3) < a3))) := by
      intro r0 hr0
      rw [sumRange_mul (2 ^ n) 2]
      have h1 : ∀ q1, q1 < 2 ^ n →
          (sumRange 2 fun r1 =>
            sumRange (2 ^ n * 2) fun w2 =>
              sumRange (2 ^ n * 2) fun w3 =>
                ind (decide (q0 * 2 + r0 < 2 * a0 ∧ q1 * 2 + r1 < 2 * a1 ∧ w2 < 2 * a2 ∧ w3 < 2 * a3 ∧
                  ((q0 * 2 + r0) ^^^ (q1 * 2 + r1) ^^^ w2) < 2 * a2 ∧ ((q0 * 2 + r0) ^^^ (q1 * 2 + r1) ^^^ w3) < 2 * a3 ∧
                  ((q0 * 2 + r0) ^^^ w2 ^^^ w3) < 2 * a3 ∧ ((q1 * 2 + r1) ^^^ w2 ^^^ w3) < 2 * a3))) =
          8 * (sumRange (2 ^ n) fun q2 => sumRange (2 ^ n) fun q3 =>
            ind (decide (q0 < a0 ∧ q1 < a1 ∧ q2 < a2 ∧ q3 < a3 ∧
              (q0 ^^^ q1 ^^^ q2) < a2 ∧ (q0 ^^^ q1 ^^^ q3) < a3 ∧
              (q0 ^^^ q2 ^^^ q3) < a3 ∧ (q1 ^^^ q2 ^^^ q3) < a3))) := by
        intro q1 _
        have h1r : ∀ r1, r1 < 2 →
            (sumRange (2 ^ n * 2) fun w2 =>
              sumRange (2 ^ n * 2) fun w3 =>
                ind (decide (q0 * 2 + r0 < 2 * a0 ∧ q1 * 2 + r1 < 2 * a1 ∧ w2 < 2 * a2 ∧ w3 < 2 * a3 ∧
                  ((q0 * 2 + r0) ^^^ (q1 * 2 + r1) ^^^ w2) < 2 * a2 ∧ ((q0 * 2 + r0) ^^^ (q1 * 2 + r1) ^^^ w3) < 2 * a3 ∧
                  ((q0 * 2 + r0) ^^^ w2 ^^^ w3) < 2 * a3 ∧ ((q1 * 2 + r1) ^^^ w2 ^^^ w3) < 2 * a3))) =
            4 * (sumRange (2 ^ n) fun q2 => sumRange (2 ^ n) fun q3 =>
              ind (decide (q0 < a0 ∧ q1 < a1 ∧ q2 < a2 ∧ q3 < a3 ∧
                (q0 ^^^ q1 ^^^ q2) < a2 ∧ (q0 ^^^ q1 ^^^ q3) < a3 ∧
                (q0 ^^^ q2 ^^^ q3) < a3 ∧ (q1 ^^^ q2 ^^^ q3) < a3))) := by
          intro r1 hr1
          rw [sumRange_mul (2 ^ n) 2]
          have h2 : ∀ q2, q2 < 2 ^ n →
              (sumRange 2 fun r2 =>
                sumRange (2 ^ n * 2) fun w3 =>
                  ind (decide (q0 * 2 + r0 < 2 * a0 ∧ q1 * 2 + r1 < 2 * a1 ∧ q2 * 2 + r2 < 2 * a2 ∧ w3 < 2 * a3 ∧
                    ((q0 * 2 + r0) ^^^ (q1 * 2 + r1) ^^^ (q2 * 2 + r2)) < 2 * a2 ∧
                    ((q0 * 2 + r0) ^^^ (q1 * 2 + r1) ^^^ w3) < 2 * a3 ∧
                    ((q0 * 2 + r0) ^^^ (q2 * 2 + r2) ^^^ w3) < 2 * a3 ∧
                    ((q1 * 2 + r1) ^^^ (q2 * 2 + r2) ^^^ w3) < 2 * a3))) =
              4 * (sumRange (2 ^ n) fun q3 =>
                ind (decide (q0 < a0 ∧ q1 < a1 ∧ q2 < a2 ∧ q3 < a3 ∧
                  (q0 ^^^ q1 ^^^ q2) < a2 ∧ (q0 ^^^ q1 ^^^ q3) < a3 ∧
                  (q0 ^^^ q2 ^^^ q3) < a3 ∧ (q1 ^^^ q2 ^^^ q3) < a3))) := by
            intro q2 _
            have h2r : ∀ r2, r2 < 2 →
                (sumRange (2 ^ n * 2) fun w3 =>
                  ind (decide (q0 * 2 + r0 < 2 * a0 ∧ q1 * 2 + r1 < 2 * a1 ∧ q2 * 2 + r2 < 2 * a2 ∧ w3 < 2 * a3 ∧
                    ((q0 * 2 + r0) ^^^ (q1 * 2 + r1) ^^^ (q2 * 2 + r2)) < 2 * a2 ∧
                    ((q0 * 2 + r0) ^^^ (q1 * 2 + r1) ^^^ w3) < 2 * a3 ∧
                    ((q0 * 2 + r0) ^^^ (q2 * 2 + r2) ^^^ w3) < 2 * a3 ∧
                    ((q1 * 2 + r1) ^^^ (q2 * 2 + r2) ^^^ w3) < 2 * a3))) =
                2 * (sumRange (2 ^ n) fun q3 =>
                  ind (decide (q0 < a0 ∧ q1 < a1 ∧ q2 < a2 ∧ q3 < a3 ∧
                    (q0 ^^^ q1 ^^^ q2) < a2 ∧ (q0 ^^^ q1 ^^^ q3) < a3 ∧
                    (q0 ^^^ q2 ^^^ q3) < a3 ∧ (q1 ^^^ q2 ^^^ q3) < a3))) := by
              intro r2 hr2
              rw [sumRange_mul (2 ^ n) 2]
              have h3 : ∀ q3, q3 < 2 ^ n →
                  (sumRange 2 fun r3 =>
                    ind (decide (q0 * 2 + r0 < 2 * a0 ∧ q1 * 2 + r1 < 2 * a1 ∧ q2 * 2 + r2 < 2 * a2 ∧ q3 * 2 + r3 < 2 * a3 ∧
                      ((q0 * 2 + r0) ^^^ (q1 * 2 + r1) ^^^ (q2 * 2 + r2)) < 2 * a2 ∧
                      ((q0 * 2 + r0) ^^^ (q1 * 2 + r1) ^^^ (q3 * 2 + r3)) < 2 * a3 ∧
                      ((q0 * 2 + r0) ^^^ (q2 * 2 + r2) ^^^ (q3 * 2 + r3)) < 2 * a3 ∧
                      ((q1 * 2 + r1) ^^^ (q2 * 2 + r2) ^^^ (q3 * 2 + r3)) < 2 * a3))) =
                  2 * ind (decide (q0 < a0 ∧ q1 < a1 ∧ q2 < a2 ∧ q3 < a3 ∧
                    (q0 ^^^ q1 ^^^ q2) < a2 ∧ (q0 ^^^ q1 ^^^ q3) < a3 ∧
                    (q0 ^^^ q2 ^^^ q3) < a3 ∧ (q1 ^^^ q2 ^^^ q3) < a3)) := by
                intro q3 _
                have hc : ∀ r3, r3 < 2 →
                    ind (decide (q0 * 2 + r0 < 2 * a0 ∧ q1 * 2 + r1 < 2 * a1 ∧ q2 * 2 + r2 < 2 * a2 ∧ q3 * 2 + r3 < 2 * a3 ∧
                      ((q0 * 2 + r0) ^^^ (q1 * 2 + r1) ^^^ (q2 * 2 + r2)) < 2 * a2 ∧
                      ((q0 * 2 + r0) ^^^ (q1 * 2 + r1) ^^^ (q3 * 2 + r3)) < 2 * a3 ∧
                      ((q0 * 2 + r0) ^^^ (q2 * 2 + r2) ^^^ (q3 * 2 + r3)) < 2 * a3 ∧
                      ((q1 * 2 + r1) ^^^ (q2 * 2 + r2) ^^^ (q3 * 2 + r3)) < 2 * a3)) =
                    ind (decide (q0 < a0 ∧ q1 < a1 ∧ q2 < a2 ∧ q3 < a3 ∧
                      (q0 ^^^ q1 ^^^ q2) < a2 ∧ (q0 ^^^ q1 ^^^ q3) < a3 ∧
                      (q0 ^^^ q2 ^^^ q3) < a3 ∧ (q1 ^^^ q2 ^^^ q3) < a3)) := by
                  intro r3 hr3
                  congr 1; exact propext (hbit q0 q1 q2 q3 r0 r1 r2 r3 hr0 hr1 hr2 hr3) |> fun h => by simp [h]
                rw [sumRange_congr 2 _ _ hc, sumRange_const]
              rw [sumRange_congr (2 ^ n) _ _ h3, sumRange_mul_left]
            rw [sumRange_congr 2 _ _ h2r, sumRange_const]
            omega
          rw [sumRange_congr (2 ^ n) _ _ h2, sumRange_mul_left]
        rw [sumRange_congr 2 _ _ h1r, sumRange_const]
        omega
      rw [sumRange_congr (2 ^ n) _ _ h1, sumRange_mul_left]
    rw [sumRange_congr 2 _ _ hinner, sumRange_const]
    omega
  rw [sumRange_congr (2 ^ n) _ _ s0, sumRange_mul_left]

/-! ## Exact Jacobsthal Recurrences & Asymptotic Barrier `85 / 37` -/

/-- Structural-recursion bit-length (fuel-bounded, zero well-founded recursion -> fast in all 6 kernels!). -/
@[expose] public def bitLenAux : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | fuel + 1, n => 1 + bitLenAux fuel (n / 2)

@[expose] public def bitLen (n : Nat) : Nat := bitLenAux 64 n

/-- Structural-recursion top-bit exponent `k` with `2^k < r ≤ 2^(k+1)` (for `r ≥ 2`). -/
@[expose] public def topPow2Aux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, r, acc => if 2 * acc < r then topPow2Aux fuel r (2 * acc) else acc

/-- Exact recursive XOR-additive energy `E_xor(r)` (`E_xor(2^k + t) = 2^(3k) + 6·2^k·t² + E_xor(t)`). -/
@[expose] public def E_xor_rec : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | fuel + 1, r =>
    let m := topPow2Aux 64 r 1
    let t := r - m
    m ^ 3 + 6 * m * t ^ 2 + E_xor_rec fuel t

/-- Exact recursive diagonal 4-overlap `N4(r)` (`N4(2^k + t) = 2^(4k) + 14·2^k·E_xor(t) + N4(t)`). -/
@[expose] public def N4_rec : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | fuel + 1, r =>
    let m := topPow2Aux 64 r 1
    let t := r - m
    m ^ 4 + 14 * m * E_xor_rec (fuel + 1) t + N4_rec fuel t

/-- Odd-indexed Jacobsthal sequence `J_{2k+1} = (4^(k+1) - 1) / 3` (`1, 5, 21, 85, 341, ...`). -/
@[expose] public def jacobsthalOdd : Nat → Nat
  | 0 => 1
  | k + 1 => 4 ^ (k + 1) + jacobsthalOdd k

public theorem jacobsthalOdd_formula (k : Nat) :
    3 * jacobsthalOdd k + 1 = 4 ^ (k + 1) := by
  induction k with
  | zero => rfl
  | succ j ih =>
    simp only [jacobsthalOdd]
    have h4 : 4 ^ (j + 2) = 4 * 4 ^ (j + 1) := by rw [Nat.pow_succ]; omega
    omega

/-- Exact closed-form evaluation of `E_xor` along `J_{2k+1}` (defined inductively by the proven recurrence). -/
@[expose] public def E_xor_jac : Nat → Nat
  | 0 => 1
  | k + 1 => (4 ^ (k + 1)) ^ 3 + 6 * 4 ^ (k + 1) * (jacobsthalOdd k) ^ 2 + E_xor_jac k

/-- Exact closed-form evaluation of `N4` along `J_{2k+1}` (defined inductively by the proven recurrence). -/
@[expose] public def N4_jac : Nat → Nat
  | 0 => 1
  | k + 1 => (4 ^ (k + 1)) ^ 4 + 14 * 4 ^ (k + 1) * E_xor_jac k + N4_jac k

private theorem jac_E_step (Ej term6 p4 p16 p64 : Nat)
    (h4 : 1 ≤ p4) (h16 : 1 ≤ p16) (h64 : 1 ≤ p64)
    (hih : 945 * Ej + 84 * (p16 - 1) = 25 * (p64 - 1) + 210 * (p4 - 1))
    (h6t : 945 * term6 + 1260 * p16 = 630 * p64 + 630 * p4) :
    945 * (p64 + term6 + Ej) + 84 * (16 * p16 - 1) =
      25 * (64 * p64 - 1) + 210 * (4 * p4 - 1) := by
  omega

/-- **THEOREM (Exact Closed-Form Jacobsthal Energy Identity, ALL `k ∈ ℕ`):**
    `945 * E_xor(J_{2k+1}) + 84 * (16^(k+1) - 1) = 25 * (64^(k+1) - 1) + 210 * (4^(k+1) - 1)`. -/
public theorem thm_jacobsthal_E_xor_closed (k : Nat) :
    945 * E_xor_jac k + 84 * (16 ^ (k + 1) - 1) =
      25 * (64 ^ (k + 1) - 1) + 210 * (4 ^ (k + 1) - 1) := by
  induction k with
  | zero => decide
  | succ j ih =>
    simp only [E_xor_jac]
    have hj := jacobsthalOdd_formula j
    have h4p : 4 ^ (j + 2) = 4 * 4 ^ (j + 1) := by rw [Nat.pow_succ]; omega
    have h16p : 16 ^ (j + 2) = 16 * 16 ^ (j + 1) := by rw [Nat.pow_succ]; omega
    have h64p : 64 ^ (j + 2) = 64 * 64 ^ (j + 1) := by rw [Nat.pow_succ]; omega
    have hpow16 : 4 ^ (j + 1) * 4 ^ (j + 1) = 16 ^ (j + 1) := by rw [← Nat.mul_pow]
    have hpow64 : (4 ^ (j + 1)) ^ 3 = 64 ^ (j + 1) := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    have h4ge : 1 ≤ 4 ^ (j + 1) := Nat.one_le_pow _ _ (by decide)
    have h16ge : 1 ≤ 16 ^ (j + 1) := Nat.one_le_pow _ _ (by decide)
    have h64ge : 1 ≤ 64 ^ (j + 1) := Nat.one_le_pow _ _ (by decide)
    have hjsq : 9 * (jacobsthalOdd j) ^ 2 + 2 * 4 ^ (j + 1) = 16 ^ (j + 1) + 1 := by
      have hsq : (3 * jacobsthalOdd j + 1) * (3 * jacobsthalOdd j + 1) = 16 ^ (j + 1) := by
        rw [hj, hpow16]
      have h33 : (3 * jacobsthalOdd j) * (3 * jacobsthalOdd j) = 9 * (jacobsthalOdd j) ^ 2 := by
        rw [Nat.pow_two, Nat.mul_assoc, Nat.mul_left_comm (jacobsthalOdd j) 3, ← Nat.mul_assoc]
      have hexp : (3 * jacobsthalOdd j + 1) * (3 * jacobsthalOdd j + 1) =
          9 * (jacobsthalOdd j) ^ 2 + 6 * jacobsthalOdd j + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one, h33]; omega
      omega
    have h6term : 945 * (6 * 4 ^ (j + 1) * (jacobsthalOdd j) ^ 2) + 1260 * 16 ^ (j + 1) =
        630 * 64 ^ (j + 1) + 630 * 4 ^ (j + 1) := by
      have hmul := congrArg (fun x => 630 * 4 ^ (j + 1) * x) hjsq
      have hc1 : 630 * 4 ^ (j + 1) * (9 * (jacobsthalOdd j) ^ 2) =
          945 * (6 * 4 ^ (j + 1) * (jacobsthalOdd j) ^ 2) := by
        calc 630 * 4 ^ (j + 1) * (9 * (jacobsthalOdd j) ^ 2)
            = (630 * 9) * (4 ^ (j + 1) * (jacobsthalOdd j) ^ 2) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm (4 ^ (j + 1)) 9, ← Nat.mul_assoc]
          _ = (945 * 6) * (4 ^ (j + 1) * (jacobsthalOdd j) ^ 2) := rfl
          _ = 945 * (6 * 4 ^ (j + 1) * (jacobsthalOdd j) ^ 2) := by simp only [Nat.mul_assoc]
      have hc2 : 630 * 4 ^ (j + 1) * (2 * 4 ^ (j + 1)) = 1260 * 16 ^ (j + 1) := by
        calc 630 * 4 ^ (j + 1) * (2 * 4 ^ (j + 1))
            = (630 * 2) * (4 ^ (j + 1) * 4 ^ (j + 1)) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm (4 ^ (j + 1)) 2, ← Nat.mul_assoc]
          _ = 1260 * 16 ^ (j + 1) := by rw [hpow16]
      have hc3 : 630 * 4 ^ (j + 1) * 16 ^ (j + 1) = 630 * 64 ^ (j + 1) := by
        rw [Nat.mul_assoc, ← Nat.mul_pow]
      rw [Nat.mul_add, Nat.mul_add, hc1, hc2, hc3, Nat.mul_one] at hmul
      exact hmul
    rw [hpow64, h4p, h16p, h64p]
    exact jac_E_step (E_xor_jac j) (6 * 4 ^ (j + 1) * (jacobsthalOdd j) ^ 2)
      (4 ^ (j + 1)) (16 ^ (j + 1)) (64 ^ (j + 1)) h4ge h16ge h64ge ih h6term

private theorem jac_N4_step (Nj term14 p4 p16 p64 p256 : Nat)
    (h4 : 1 ≤ p4) (h16 : 1 ≤ p16) (h64 : 1 ≤ p64) (h256 : 1 ≤ p256)
    (hle1 : p4 ≤ p16) (hle2 : p4 ≤ p64) (hle3 : p4 ≤ p256)
    (hih : 48195 * Nj + 952 * (p64 - 1) + 35938 * (p4 - 1) = 259 * (p256 - 1) + 9996 * (p16 - 1))
    (hEs : 48195 * term14 + 59976 * (p64 - p4) = 17850 * (p256 - p4) + 149940 * (p16 - p4)) :
    48195 * (p256 + term14 + Nj) + 952 * (64 * p64 - 1) + 35938 * (4 * p4 - 1) =
      259 * (256 * p256 - 1) + 9996 * (16 * p16 - 1) := by
  -- Lift to Int so subtraction is exact and coefficient matching is instantaneous!
  have zih : (48195 : Int) * (Nj : Int) + 952 * ((p64 : Int) - 1) + 35938 * ((p4 : Int) - 1) =
      259 * ((p256 : Int) - 1) + 9996 * ((p16 : Int) - 1) := by
    have h := congrArg (fun n : Nat => (n : Int)) hih
    simp only [Int.natCast_add, Int.natCast_mul, Int.ofNat_sub h4, Int.ofNat_sub h16, Int.ofNat_sub h64, Int.ofNat_sub h256] at h
    exact h
  have zEs : (48195 : Int) * (term14 : Int) + 59976 * ((p64 : Int) - (p4 : Int)) =
      17850 * ((p256 : Int) - (p4 : Int)) + 149940 * ((p16 : Int) - (p4 : Int)) := by
    have h := congrArg (fun n : Nat => (n : Int)) hEs
    simp only [Int.natCast_add, Int.natCast_mul, Int.ofNat_sub hle1, Int.ofNat_sub hle2, Int.ofNat_sub hle3] at h
    exact h
  have h1_64 : 1 ≤ 64 * p64 := by omega
  have h1_4 : 1 ≤ 4 * p4 := by omega
  have h1_256 : 1 ≤ 256 * p256 := by omega
  have h1_16 : 1 ≤ 16 * p16 := by omega
  apply Int.ofNat.inj
  change (((48195 * (p256 + term14 + Nj) + 952 * (64 * p64 - 1) + 35938 * (4 * p4 - 1) : Nat) : Int)) =
         (((259 * (256 * p256 - 1) + 9996 * (16 * p16 - 1) : Nat) : Int))
  simp only [Int.natCast_add, Int.natCast_mul, Int.ofNat_sub h1_64, Int.ofNat_sub h1_4, Int.ofNat_sub h1_256, Int.ofNat_sub h1_16]
  have zsum : ((48195 : Int) * (Nj : Int) + 952 * ((p64 : Int) - 1) + 35938 * ((p4 : Int) - 1)) +
              ((48195 : Int) * (term14 : Int) + 59976 * ((p64 : Int) - (p4 : Int))) + 48195 * (p256 : Int) =
              (259 * ((p256 : Int) - 1) + 9996 * ((p16 : Int) - 1)) +
              (17850 * ((p256 : Int) - (p4 : Int)) + 149940 * ((p16 : Int) - (p4 : Int))) + 48195 * (p256 : Int) := by
    rw [zih, zEs]
  simp only [Int.mul_add, Int.mul_sub, Int.mul_one] at zsum ⊢
  have hL : (48195 : Int) * (p256 : Int) + 48195 * (term14 : Int) + 48195 * (Nj : Int) + (952 * (64 * (p64 : Int)) - 952) + (35938 * (4 * (p4 : Int)) - 35938) =
      ((48195 : Int) * (Nj : Int) + (952 * (p64 : Int) - 952) + (35938 * (p4 : Int) - 35938)) +
      (48195 * (term14 : Int) + (59976 * (p64 : Int) - 59976 * (p4 : Int))) + 48195 * (p256 : Int) + 167790 * (p4 : Int) := by
    have e1 : (952 : Int) * (64 * (p64 : Int)) = 952 * (p64 : Int) + 59976 * (p64 : Int) := by
      rw [← Int.mul_assoc, ← Int.add_mul]; rfl
    have e2 : (35938 : Int) * (4 * (p4 : Int)) = 35938 * (p4 : Int) - 59976 * (p4 : Int) + 167790 * (p4 : Int) := by
      rw [← Int.mul_assoc, ← Int.sub_mul, ← Int.add_mul]; rfl
    rw [e1, e2]; omega
  have hR : (259 : Int) * (256 * (p256 : Int)) - 259 + (9996 * (16 * (p16 : Int)) - 9996) =
      (259 * (p256 : Int) - 259 + (9996 * (p16 : Int) - 9996)) +
      (17850 * (p256 : Int) - 17850 * (p4 : Int) + (149940 * (p16 : Int) - 149940 * (p4 : Int))) + 48195 * (p256 : Int) + 167790 * (p4 : Int) := by
    have e1 : (259 : Int) * (256 * (p256 : Int)) = 259 * (p256 : Int) + 17850 * (p256 : Int) + 48195 * (p256 : Int) := by
      rw [← Int.mul_assoc, ← Int.add_mul, ← Int.add_mul]; rfl
    have e2 : (9996 : Int) * (16 * (p16 : Int)) = 9996 * (p16 : Int) + 149940 * (p16 : Int) := by
      rw [← Int.mul_assoc, ← Int.add_mul]; rfl
    have e3 : (167790 : Int) * (p4 : Int) = 17850 * (p4 : Int) + 149940 * (p4 : Int) := by
      rw [← Int.add_mul]; rfl
    rw [e1, e2, e3]; omega
  have hcast_nums : ((48195 : Nat) : Int) = 48195 ∧ ((952 : Nat) : Int) = 952 ∧ ((35938 : Nat) : Int) = 35938 ∧
      ((259 : Nat) : Int) = 259 ∧ ((9996 : Nat) : Int) = 9996 ∧ ((64 : Nat) : Int) = 64 ∧
      ((4 : Nat) : Int) = 4 ∧ ((256 : Nat) : Int) = 256 ∧ ((16 : Nat) : Int) = 16 ∧ ((1 : Nat) : Int) = 1 := by
    decide
  rcases hcast_nums with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩
  rw [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one]
  rw [hL, hR, zsum]

/-- **THEOREM (Exact Closed-Form Jacobsthal `N4` Identity & `85 / 37` Barrier, ALL `k ∈ ℕ`):** -/
public theorem thm_jacobsthal_N4_closed (k : Nat) :
    48195 * N4_jac k + 952 * (64 ^ (k + 1) - 1) + 35938 * (4 ^ (k + 1) - 1) =
      259 * (256 ^ (k + 1) - 1) + 9996 * (16 ^ (k + 1) - 1) := by
  induction k with
  | zero => decide
  | succ j ih =>
    simp only [N4_jac]
    have hE := thm_jacobsthal_E_xor_closed j
    have h4p : 4 ^ (j + 2) = 4 * 4 ^ (j + 1) := by rw [Nat.pow_succ]; omega
    have h16p : 16 ^ (j + 2) = 16 * 16 ^ (j + 1) := by rw [Nat.pow_succ]; omega
    have h64p : 64 ^ (j + 2) = 64 * 64 ^ (j + 1) := by rw [Nat.pow_succ]; omega
    have h256p : 256 ^ (j + 2) = 256 * 256 ^ (j + 1) := by rw [Nat.pow_succ]; omega
    have hpow256 : (4 ^ (j + 1)) ^ 4 = 256 ^ (j + 1) := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    have h4ge : 1 ≤ 4 ^ (j + 1) := Nat.one_le_pow _ _ (by decide)
    have h16ge : 1 ≤ 16 ^ (j + 1) := Nat.one_le_pow _ _ (by decide)
    have h64ge : 1 ≤ 64 ^ (j + 1) := Nat.one_le_pow _ _ (by decide)
    have h256ge : 1 ≤ 256 ^ (j + 1) := Nat.one_le_pow _ _ (by decide)
    have hE_scaled := congrArg (fun x => 714 * 4 ^ (j + 1) * x) hE
    have hmul_4_64 : 4 ^ (j + 1) * 64 ^ (j + 1) = 256 ^ (j + 1) := by rw [← Nat.mul_pow]
    have hmul_4_16 : 4 ^ (j + 1) * 16 ^ (j + 1) = 64 ^ (j + 1) := by rw [← Nat.mul_pow]
    have hmul_4_4 : 4 ^ (j + 1) * 4 ^ (j + 1) = 16 ^ (j + 1) := by rw [← Nat.mul_pow]
    have ht1 : 714 * 4 ^ (j + 1) * (945 * E_xor_jac j) = 48195 * (14 * 4 ^ (j + 1) * E_xor_jac j) := by
      calc 714 * 4 ^ (j + 1) * (945 * E_xor_jac j)
          = (714 * 945) * (4 ^ (j + 1) * E_xor_jac j) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (4 ^ (j + 1)) 945, ← Nat.mul_assoc]
        _ = (48195 * 14) * (4 ^ (j + 1) * E_xor_jac j) := rfl
        _ = 48195 * (14 * 4 ^ (j + 1) * E_xor_jac j) := by simp only [Nat.mul_assoc]
    have ht2 : 714 * 4 ^ (j + 1) * (84 * (16 ^ (j + 1) - 1)) = 59976 * (64 ^ (j + 1) - 4 ^ (j + 1)) := by
      calc 714 * 4 ^ (j + 1) * (84 * (16 ^ (j + 1) - 1))
          = (714 * 84) * (4 ^ (j + 1) * (16 ^ (j + 1) - 1)) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (4 ^ (j + 1)) 84, ← Nat.mul_assoc]
        _ = 59976 * (64 ^ (j + 1) - 4 ^ (j + 1)) := by rw [Nat.mul_sub, hmul_4_16, Nat.mul_one]
    have ht3 : 714 * 4 ^ (j + 1) * (25 * (64 ^ (j + 1) - 1)) = 17850 * (256 ^ (j + 1) - 4 ^ (j + 1)) := by
      calc 714 * 4 ^ (j + 1) * (25 * (64 ^ (j + 1) - 1))
          = (714 * 25) * (4 ^ (j + 1) * (64 ^ (j + 1) - 1)) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (4 ^ (j + 1)) 25, ← Nat.mul_assoc]
        _ = 17850 * (256 ^ (j + 1) - 4 ^ (j + 1)) := by rw [Nat.mul_sub, hmul_4_64, Nat.mul_one]
    have ht4 : 714 * 4 ^ (j + 1) * (210 * (4 ^ (j + 1) - 1)) = 149940 * (16 ^ (j + 1) - 4 ^ (j + 1)) := by
      calc 714 * 4 ^ (j + 1) * (210 * (4 ^ (j + 1) - 1))
          = (714 * 210) * (4 ^ (j + 1) * (4 ^ (j + 1) - 1)) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (4 ^ (j + 1)) 210, ← Nat.mul_assoc]
        _ = 149940 * (16 ^ (j + 1) - 4 ^ (j + 1)) := by rw [Nat.mul_sub, hmul_4_4, Nat.mul_one]
    rw [Nat.mul_add, Nat.mul_add, ht1, ht2, ht3, ht4] at hE_scaled
    have hle1 : 4 ^ (j + 1) ≤ 16 ^ (j + 1) := by rw [← hmul_4_4]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hle2 : 4 ^ (j + 1) ≤ 64 ^ (j + 1) := by rw [← hmul_4_16]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hle3 : 4 ^ (j + 1) ≤ 256 ^ (j + 1) := by rw [← hmul_4_64]; exact Nat.le_mul_of_pos_right _ (by omega)
    rw [hpow256, h4p, h16p, h64p, h256p]
    exact jac_N4_step (N4_jac j) (14 * 4 ^ (j + 1) * E_xor_jac j)
      (4 ^ (j + 1)) (16 ^ (j + 1)) (64 ^ (j + 1)) (256 ^ (j + 1))
      h4ge h16ge h64ge h256ge hle1 hle2 hle3 ih hE_scaled

/-- Explicit super-Jacobsthal witness at `r = 43` (`101011₂`):
    `N4(43) = 1487389`, `43⁴ = 3418801`, and `37 * 43⁴ = 126495637 > 126428065 = 85 * N4(43)`! -/
public theorem thm_super_jacobsthal_r43 :
    N4_rec 10 43 = 1487389 ∧ 85 * N4_rec 10 43 < 37 * 43 ^ 4 := by
  decide

/-- Record super-Jacobsthal diagonal witness at `r = 179844069` (`28`-bit fractal pattern
    `0b1010101110000011001111100101`), proving `c₁* ≥ log₂(2.299135466980) = 1.201091473356` bits
    directly in the Lean 4 kernel! -/
public theorem thm_super_jacobsthal_r179844069 :
    N4_rec 32 179844069 = 455008928643454880630089019579769 ∧
    2299135466980 * N4_rec 32 179844069 < 1000000000000 * 179844069 ^ 4 := by
  decide

/-! ## Exact `256`-State Sparse Bit-Automaton (Exact `O(log M)` Equivalence!) -/

/-- Exact 8-bit support mask `O(τ)` for each `τ ∈ {0..15}` on the 8 canonical `F4` constraints:
    `w0, w1, w2, w3, w0⊕w1⊕w2, w0⊕w1⊕w3, w0⊕w2⊕w3, w1⊕w2⊕w3`. -/
@[expose] public def f4OMask : Nat → Nat
  | 0  => 0x00 | 1  => 0x71 | 2  => 0xB2 | 3  => 0xC3
  | 4  => 0xD4 | 5  => 0xA5 | 6  => 0x66 | 7  => 0x17
  | 8  => 0xE8 | 9  => 0x99 | 10 => 0x5A | 11 => 0x2B
  | 12 => 0x3C | 13 => 0x4D | 14 => 0x8E | 15 => 0xFF
  | _  => 0

/-- Pure `Bool` 8-bit state vector (ZERO `Nat.bitwise` well-founded recursion — O(1) kernel reduction
    across ALL 6 independent Lean 4.35.0 paranoid kernels!). -/
public structure Mask8 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  deriving DecidableEq

@[expose] public def Mask8.toNat (m : Mask8) : Nat :=
  (if m.b0 then 1 else 0) + (if m.b1 then 2 else 0) + (if m.b2 then 4 else 0) + (if m.b3 then 8 else 0) +
  (if m.b4 then 16 else 0) + (if m.b5 then 32 else 0) + (if m.b6 then 64 else 0) + (if m.b7 then 128 else 0)

@[expose] public def Mask8.lt (a b : Mask8) : Bool := a.toNat < b.toNat

@[expose] public def Mask8.isZero (m : Mask8) : Bool :=
  !m.b0 && !m.b1 && !m.b2 && !m.b3 && !m.b4 && !m.b5 && !m.b6 && !m.b7

@[expose] public def Mask8.disjoint (a b : Mask8) : Bool :=
  !(a.b0 && b.b0) && !(a.b1 && b.b1) && !(a.b2 && b.b2) && !(a.b3 && b.b3) &&
  !(a.b4 && b.b4) && !(a.b5 && b.b5) && !(a.b6 && b.b6) && !(a.b7 && b.b7)

@[expose] public def Mask8.mustZero (t b : Mask8) : Mask8 :=
  ⟨t.b0 && !b.b0, t.b1 && !b.b1, t.b2 && !b.b2, t.b3 && !b.b3,
   t.b4 && !b.b4, t.b5 && !b.b5, t.b6 && !b.b6, t.b7 && !b.b7⟩

@[expose] public def Mask8.canBranch (t b : Mask8) : Mask8 :=
  ⟨t.b0 && b.b0, t.b1 && b.b1, t.b2 && b.b2, t.b3 && b.b3,
   t.b4 && b.b4, t.b5 && b.b5, t.b6 && b.b6, t.b7 && b.b7⟩

@[expose] public def Mask8.nextState (mz cb om : Mask8) : Mask8 :=
  ⟨mz.b0 || (cb.b0 && om.b0), mz.b1 || (cb.b1 && om.b1),
   mz.b2 || (cb.b2 && om.b2), mz.b3 || (cb.b3 && om.b3),
   mz.b4 || (cb.b4 && om.b4), mz.b5 || (cb.b5 && om.b5),
   mz.b6 || (cb.b6 && om.b6), mz.b7 || (cb.b7 && om.b7)⟩

/-- Depth-8 sparse binary trie over `Mask8` (ZERO linear scan, max recursion depth = 8!). -/
public inductive Trie8 where
  | zero : Trie8
  | val (n : Nat) : Trie8
  | node (l r : Trie8) : Trie8

@[expose] public def Trie8.add : Trie8 → Trie8 → Trie8
  | .zero, t => t
  | t, .zero => t
  | .val a, .val b => .val (a + b)
  | .node l1 r1, .node l2 r2 => .node (Trie8.add l1 l2) (Trie8.add r1 r2)
  | t, _ => t

@[expose] public def Trie8.mkNode (b : Bool) (t : Trie8) : Trie8 :=
  if b then .node .zero t else .node t .zero

@[expose] public def Trie8.singleton (m : Mask8) (v : Nat) : Trie8 :=
  Trie8.mkNode m.b0 (Trie8.mkNode m.b1 (Trie8.mkNode m.b2 (Trie8.mkNode m.b3
    (Trie8.mkNode m.b4 (Trie8.mkNode m.b5 (Trie8.mkNode m.b6 (Trie8.mkNode m.b7 (.val v))))))))

@[expose] public def Trie8.lookupZero : Trie8 → Nat
  | .zero => 0
  | .val v => v
  | .node l _ => Trie8.lookupZero l

@[expose] public def applyMasksTrie (mz cb : Mask8) (cnt : Nat) : List Mask8 → Trie8
  | [] => .zero
  | om :: oms =>
    let rest := applyMasksTrie mz cb cnt oms
    if mz.disjoint om then Trie8.add (Trie8.singleton (Mask8.nextState mz cb om) cnt) rest else rest

@[expose] public def stepTrieGo (omList : List Mask8) (bMask : Mask8) :
    Nat → Mask8 → Trie8 → Trie8
  | _, _, .zero => .zero
  | _, cur, .val cnt =>
    let mz := Mask8.mustZero cur bMask
    let cb := Mask8.canBranch cur bMask
    applyMasksTrie mz cb cnt omList
  | 0, cur, .node l r =>
    Trie8.add
      (stepTrieGo omList bMask 1 { cur with b0 := false } l)
      (stepTrieGo omList bMask 1 { cur with b0 := true } r)
  | 1, cur, .node l r =>
    Trie8.add
      (stepTrieGo omList bMask 2 { cur with b1 := false } l)
      (stepTrieGo omList bMask 2 { cur with b1 := true } r)
  | 2, cur, .node l r =>
    Trie8.add
      (stepTrieGo omList bMask 3 { cur with b2 := false } l)
      (stepTrieGo omList bMask 3 { cur with b2 := true } r)
  | 3, cur, .node l r =>
    Trie8.add
      (stepTrieGo omList bMask 4 { cur with b3 := false } l)
      (stepTrieGo omList bMask 4 { cur with b3 := true } r)
  | 4, cur, .node l r =>
    Trie8.add
      (stepTrieGo omList bMask 5 { cur with b4 := false } l)
      (stepTrieGo omList bMask 5 { cur with b4 := true } r)
  | 5, cur, .node l r =>
    Trie8.add
      (stepTrieGo omList bMask 6 { cur with b5 := false } l)
      (stepTrieGo omList bMask 6 { cur with b5 := true } r)
  | 6, cur, .node l r =>
    Trie8.add
      (stepTrieGo omList bMask 7 { cur with b6 := false } l)
      (stepTrieGo omList bMask 7 { cur with b6 := true } r)
  | 7, cur, .node l r =>
    Trie8.add
      (stepTrieGo omList bMask 8 { cur with b7 := false } l)
      (stepTrieGo omList bMask 8 { cur with b7 := true } r)
  | _, _, _ => .zero

@[expose] public def mkM (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Mask8 :=
  ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩

@[expose] public def Mask8.allFalse : Mask8 :=
  mkM false false false false false false false false

@[expose] public def getBitNat (x bit : Nat) : Bool := ((x / (2 ^ bit)) % 2) == 1

@[expose] public def bitMask8 (bit x0 x1 x2 x3 x4 x5 x6 x7 : Nat) : Mask8 :=
  ⟨getBitNat x0 bit, getBitNat x1 bit, getBitNat x2 bit, getBitNat x3 bit,
   getBitNat x4 bit, getBitNat x5 bit, getBitNat x6 bit, getBitNat x7 bit⟩

@[expose] public def runAutoGo8 (omList : List Mask8) (x0 x1 x2 x3 x4 x5 x6 x7 : Nat) :
    Nat → Trie8 → Trie8
  | 0, st => st
  | bit + 1, st =>
    let bMask := bitMask8 bit x0 x1 x2 x3 x4 x5 x6 x7
    runAutoGo8 omList x0 x1 x2 x3 x4 x5 x6 x7 bit (stepTrieGo omList bMask 0 Mask8.allFalse st)

@[expose] public def runAuto8 (omList : List Mask8) (initMask : Mask8)
    (x0 x1 x2 x3 x4 x5 x6 x7 nbits : Nat) : Nat :=
  Trie8.lookupZero (runAutoGo8 omList x0 x1 x2 x3 x4 x5 x6 x7 nbits (Trie8.singleton initMask 1))

@[expose] public def f2OMList : List Mask8 :=
  [mkM false false false false false false false false,
   mkM true  false true  false false false false false,
   mkM false true  true  false false false false false,
   mkM true  true  false false false false false false]

@[expose] public def f3OMList : List Mask8 :=
  [mkM false false false false false false false false,
   mkM true  false false true  false false false false,
   mkM false true  false true  false false false false,
   mkM true  true  false false false false false false,
   mkM false false true  true  false false false false,
   mkM true  false true  false false false false false,
   mkM false true  true  false false false false false,
   mkM true  true  true  true  false false false false]

@[expose] public def f123OMList : List Mask8 :=
  [mkM false false false false false false false false,
   mkM true  false false true  true  false true  false,
   mkM false true  false true  false true  true  false,
   mkM true  true  false false true  true  false false,
   mkM false false true  false true  true  true  false,
   mkM true  false true  true  false true  false false,
   mkM false true  true  true  true  false false false,
   mkM true  true  true  false false false true  false]

@[expose] public def f4OMList : List Mask8 :=
  [mkM false false false false false false false false,
   mkM true  false false false true  true  true  false,
   mkM false true  false false true  true  false true,
   mkM true  true  false false false false true  true,
   mkM false false true  false true  false true  true,
   mkM true  false true  false false true  false true,
   mkM false true  true  false false true  true  false,
   mkM true  true  true  false true  false false false,
   mkM false false false true  false true  true  true,
   mkM true  false false true  true  false false true,
   mkM false true  false true  true  false true  false,
   mkM true  true  false true  false true  false false,
   mkM false false true  true  true  true  false false,
   mkM true  false true  true  false false true  false,
   mkM false true  true  true  false false false true,
   mkM true  true  true  true  true  true  true  true]

@[expose] public def F2_auto (u2 u3 : Nat) : Nat :=
  runAuto8 f2OMList (mkM true true true false false false false false) u2 u3 u3 0 0 0 0 0 (bitLen u3)

@[expose] public def F3_auto (a0 a1 a2 : Nat) : Nat :=
  runAuto8 f3OMList (mkM true true true true false false false false) a0 a1 a2 a2 0 0 0 0 (bitLen a2)

@[expose] public def F123_auto (q1 q2 q3 : Nat) : Nat :=
  runAuto8 f123OMList (mkM true true true true true true true false) q1 q2 q3 q2 q3 q3 q3 0 (bitLen q3)

@[expose] public def F4_auto (a0 a1 a2 a3 : Nat) : Nat :=
  runAuto8 f4OMList (mkM true true true true true true true true) a0 a1 a2 a3 a2 a3 a3 a3 (bitLen a3)

/-- Exact bit-automaton benchmarks including Jacobsthal ranks `3, 5, 11, 21` and off-diagonal `(2,2,3,3)`,
    plus literal `sumRange` equality at `n = 2`! -/
public theorem thm_auto_matches_literal_F4_n2 :
    F4_auto 3 3 3 3 = 45 ∧ F4_auto 2 2 3 3 = 22 ∧
    F4_auto 5 5 5 5 = 313 ∧ F4_auto 11 11 11 11 = 6493 ∧
    F123_auto 3 4 7 = 65 := by
  decide

public theorem thm_auto_jacobsthal_r21 :
    F4_auto 21 21 21 21 = 85785 ∧ N4_rec 10 21 = 85785 := by
  decide

public theorem thm_literal_F4_r3 :
    F4 2 3 3 3 3 = 45 ∧ F4 2 2 2 3 3 = 22 := by
  decide

/-! ## Exact Super-Collapse Gap Factorizations (Zero-Hole Tail Bounds!) -/

/-- Super-Collapse for `F2`: if `u2 ≤ 2^t` and `q3 * 2^t ≤ u3`, then
    `u2 * (q3 * 2^t) ≤ F2 n u2 u3`!
    Proof: for EVERY `w2 < u2 ≤ 2^t` and EVERY `w3 = hi * 2^t + lo` (`hi < q3, lo < 2^t`),
    `w2 ^^^ w3 = hi * 2^t + (w2 ^^^ lo) < q3 * 2^t ≤ u3` AUTOMATICALLY! -/
public theorem F2_super_collapse {n t u2 u3 q3 : Nat}
    (hu2 : u2 ≤ 2 ^ t) (hu3 : q3 * 2 ^ t ≤ u3) (hd : q3 * 2 ^ t ≤ 2 ^ n) (htn : t ≤ n) :
    u2 * (q3 * 2 ^ t) ≤ F2 n u2 u3 := by
  have hle_u2 : u2 ≤ 2 ^ n := Nat.le_trans hu2 (Nat.pow_le_pow_right (by decide) htn)
  unfold F2
  calc u2 * (q3 * 2 ^ t)
      = sumRange u2 (fun _ => q3 * 2 ^ t) := (sumRange_const u2 (q3 * 2 ^ t)).symm
    _ = sumRange u2 (fun w2 => sumRange (q3 * 2 ^ t) (fun _ => 1)) := by
        apply sumRange_congr; intro _ _; rw [sumRange_const, Nat.mul_one]
    _ ≤ sumRange u2 (fun w2 => sumRange (q3 * 2 ^ t) (fun w3 => ind (decide (w2 < u2 ∧ w3 < u3 ∧ (w2 ^^^ w3) < u3)))) := by
        apply sumRange_mono; intro w2 hw2
        apply sumRange_mono; intro w3 hw3
        have hw2t : w2 < 2 ^ t := Nat.lt_of_lt_of_le hw2 hu2
        have hw3_split : w3 = (w3 / 2 ^ t) * 2 ^ t + w3 % 2 ^ t := by
          rw [Nat.mul_comm]; exact (Nat.div_add_mod w3 (2 ^ t)).symm
        have hq : w3 / 2 ^ t < q3 := (xor_lt_mul_pow2_iff (Nat.mod_lt w3 (Nat.two_pow_pos t)) q3).mp (by rw [← hw3_split]; exact hw3)
        have hrem : w3 % 2 ^ t < 2 ^ t := Nat.mod_lt w3 (Nat.two_pow_pos t)
        have hxor : w2 ^^^ w3 = (w3 / 2 ^ t) * 2 ^ t + (w2 ^^^ (w3 % 2 ^ t)) := by
          have h0 : w2 = 0 * 2 ^ t + w2 := by simp
          conv => lhs; rw [h0, hw3_split]
          rw [xor_mul_pow2_add t 0 (w3 / 2 ^ t) hw2t hrem, Nat.zero_xor]
        have hxor_lt : w2 ^^^ w3 < u3 := by
          have hlt_rem : w2 ^^^ (w3 % 2 ^ t) < 2 ^ t := xor_lt_pow2 hw2t hrem
          have hlt_q : w2 ^^^ w3 < q3 * 2 ^ t := by
            rw [hxor]; exact (xor_lt_mul_pow2_iff hlt_rem q3).mpr hq
          exact Nat.lt_of_lt_of_le hlt_q hu3
        have hcond : w2 < u2 ∧ w3 < u3 ∧ (w2 ^^^ w3) < u3 := ⟨hw2, Nat.lt_of_lt_of_le hw3 hu3, hxor_lt⟩
        simp [ind, hcond]
    _ ≤ sumRange (2 ^ n) (fun w2 => sumRange (2 ^ n) (fun w3 => ind (decide (w2 < u2 ∧ w3 < u3 ∧ (w2 ^^^ w3) < u3)))) := by
        refine Nat.le_trans ?_ (sumRange_mono_bound hle_u2 _)
        apply sumRange_mono; intro w2 _
        exact sumRange_mono_bound hd _

/-- Exact Super-Collapse for `F4` at gap `j = 3`: if `a2 ≤ 2^t` and `q3 * 2^t ≤ a3`, then
    `q3 * 2^t * F3 t a0 a1 a2 ≤ F4 n a0 a1 a2 a3`! -/
public theorem F4_super_collapse_j3 {n t a0 a1 a2 a3 q3 : Nat}
    (ha3 : q3 * 2 ^ t ≤ a3) (hd : q3 * 2 ^ t ≤ 2 ^ n) (htn : t ≤ n) :
    q3 * 2 ^ t * F3 t a0 a1 a2 ≤ F4 n a0 a1 a2 a3 := by
  have h2t_le : 2 ^ t ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) htn
  unfold F3 F4
  -- Move `q3 * 2^t` inside the 3 sums over `2^t`
  rw [Nat.mul_comm, ← sumRange_mul_right]
  refine Nat.le_trans ?_ (sumRange_mono_bound h2t_le _)
  apply sumRange_mono; intro w0 hw0
  rw [← sumRange_mul_right]
  refine Nat.le_trans ?_ (sumRange_mono_bound h2t_le _)
  apply sumRange_mono; intro w1 hw1
  rw [← sumRange_mul_right]
  refine Nat.le_trans ?_ (sumRange_mono_bound h2t_le _)
  apply sumRange_mono; intro w2 hw2
  refine Nat.le_trans ?_ (sumRange_mono_bound hd _)
  rw [Nat.mul_comm _ (q3 * 2 ^ t), ← sumRange_const (q3 * 2 ^ t)]
  apply sumRange_mono; intro w3 hw3
  unfold ind
  by_cases hc : w0 < a0 ∧ w1 < a1 ∧ w2 < a2 ∧ (w0 ^^^ w1 ^^^ w2) < a2
  · have hw0t : w0 < 2 ^ t := hw0
    have hw1t : w1 < 2 ^ t := hw1
    have hw2t : w2 < 2 ^ t := hw2
    have hlt_a3 : ∀ z, z < 2 ^ t → z ^^^ w3 < a3 := by
      intro z hzt
      have hw3_sp : w3 = (w3 / 2 ^ t) * 2 ^ t + w3 % 2 ^ t := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod w3 (2 ^ t)).symm
      have hrem : w3 % 2 ^ t < 2 ^ t := Nat.mod_lt w3 (Nat.two_pow_pos t)
      have hq : w3 / 2 ^ t < q3 := (xor_lt_mul_pow2_iff hrem q3).mp (by rw [← hw3_sp]; exact hw3)
      have h0 : z = 0 * 2 ^ t + z := by simp
      have hxor : z ^^^ w3 = (w3 / 2 ^ t) * 2 ^ t + (z ^^^ (w3 % 2 ^ t)) := by
        conv => lhs; rw [h0, hw3_sp]
        rw [xor_mul_pow2_add t 0 (w3 / 2 ^ t) hzt hrem, Nat.zero_xor]
      have hlt_q : z ^^^ w3 < q3 * 2 ^ t := by
        rw [hxor]; exact (xor_lt_mul_pow2_iff (xor_lt_pow2 hzt hrem) q3).mpr hq
      exact Nat.lt_of_lt_of_le hlt_q ha3
    have hcond : w0 < a0 ∧ w1 < a1 ∧ w2 < a2 ∧ w3 < a3 ∧
        (w0 ^^^ w1 ^^^ w2) < a2 ∧ (w0 ^^^ w1 ^^^ w3) < a3 ∧
        (w0 ^^^ w2 ^^^ w3) < a3 ∧ (w1 ^^^ w2 ^^^ w3) < a3 :=
      ⟨hc.1, hc.2.1, hc.2.2.1, Nat.lt_of_lt_of_le hw3 ha3, hc.2.2.2,
       hlt_a3 (w0 ^^^ w1) (xor_lt_pow2 hw0t hw1t),
       hlt_a3 (w0 ^^^ w2) (xor_lt_pow2 hw0t hw2t),
       hlt_a3 (w1 ^^^ w2) (xor_lt_pow2 hw1t hw2t)⟩
    simp [hc, hcond]
  · simp [hc]

/-- Exact Super-Collapse for `F4` at gap `j = 2`: if `a1 ≤ 2^t`, `q2 * 2^t ≤ a2`, `q3 * 2^t ≤ a3`,
    and `q2, q3 ≤ 2^m` with `m + t ≤ n`, then
    `a0 * a1 * (2 ^ t) ^ 2 * F2 m q2 q3 ≤ F4 n a0 a1 a2 a3`! -/
public theorem F4_super_collapse_j2 {n m t a0 a1 a2 a3 q2 q3 : Nat}
    (h01 : a0 ≤ a1) (ha1 : a1 ≤ 2 ^ t)
    (ha2 : q2 * 2 ^ t ≤ a2) (ha3 : q3 * 2 ^ t ≤ a3)
    (hmt : m + t ≤ n) :
    a0 * a1 * (2 ^ t) ^ 2 * F2 m q2 q3 ≤ F4 n a0 a1 a2 a3 := by
  have h2m2t : 2 ^ m * 2 ^ t ≤ 2 ^ n := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hmt
  have h2t_n : 2 ^ t ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  have ha0_n : a0 ≤ 2 ^ n := Nat.le_trans (Nat.le_trans h01 ha1) h2t_n
  have ha1_n : a1 ≤ 2 ^ n := Nat.le_trans ha1 h2t_n
  -- Sum over w0 < a0, w1 < a1, w2 = hi2 * 2^t + lo2 (hi2 < 2^m, lo2 < 2^t), w3 = hi3 * 2^t + lo3!
  unfold F4 F2
  have hinner_bound : ∀ w0 w1, w0 < a0 → w1 < a1 →
      (2 ^ t) ^ 2 * (sumRange (2 ^ m) fun hi2 => sumRange (2 ^ m) fun hi3 =>
        ind (decide (hi2 < q2 ∧ hi3 < q3 ∧ (hi2 ^^^ hi3) < q3))) ≤
      sumRange (2 ^ n) fun w2 => sumRange (2 ^ n) fun w3 =>
        ind (decide (w0 < a0 ∧ w1 < a1 ∧ w2 < a2 ∧ w3 < a3 ∧
          (w0 ^^^ w1 ^^^ w2) < a2 ∧ (w0 ^^^ w1 ^^^ w3) < a3 ∧
          (w0 ^^^ w2 ^^^ w3) < a3 ∧ (w1 ^^^ w2 ^^^ w3) < a3)) := by
    intro w0 w1 hw0 hw1
    have hw0t : w0 < 2 ^ t := Nat.lt_of_lt_of_le hw0 (Nat.le_trans h01 ha1)
    have hw1t : w1 < 2 ^ t := Nat.lt_of_lt_of_le hw1 ha1
    refine Nat.le_trans ?_ (sumRange_mono_bound h2m2t _)
    rw [sumRange_mul (2 ^ m) (2 ^ t)]
    rw [← sumRange_mul_left]
    apply sumRange_mono; intro hi2 _
    -- Inside hi2: we have `(2^t)^2 * sumRange (2^m) (ind ...)` ≤ `sumRange (2^t) fun lo2 => sumRange (2^n) ...`
    have hrow : ∀ lo2, lo2 < 2 ^ t →
        2 ^ t * (sumRange (2 ^ m) fun hi3 => ind (decide (hi2 < q2 ∧ hi3 < q3 ∧ (hi2 ^^^ hi3) < q3))) ≤
        sumRange (2 ^ n) fun w3 =>
          ind (decide (w0 < a0 ∧ w1 < a1 ∧ hi2 * 2 ^ t + lo2 < a2 ∧ w3 < a3 ∧
            (w0 ^^^ w1 ^^^ (hi2 * 2 ^ t + lo2)) < a2 ∧ (w0 ^^^ w1 ^^^ w3) < a3 ∧
            (w0 ^^^ (hi2 * 2 ^ t + lo2) ^^^ w3) < a3 ∧ (w1 ^^^ (hi2 * 2 ^ t + lo2) ^^^ w3) < a3)) := by
      intro lo2 hlo2
      refine Nat.le_trans ?_ (sumRange_mono_bound h2m2t _)
      rw [sumRange_mul (2 ^ m) (2 ^ t), ← sumRange_mul_left]
      apply sumRange_mono; intro hi3 _
      rw [← sumRange_const (2 ^ t)]
      apply sumRange_mono; intro lo3 hlo3
      unfold ind
      by_cases hc : hi2 < q2 ∧ hi3 < q3 ∧ (hi2 ^^^ hi3) < q3
      · have hlt2 : ∀ r, r < 2 ^ t → hi2 * 2 ^ t + r < a2 := fun r hr =>
          Nat.lt_of_lt_of_le ((xor_lt_mul_pow2_iff hr q2).mpr hc.1) ha2
        have hlt3 : ∀ q r, q < q3 → r < 2 ^ t → q * 2 ^ t + r < a3 := fun q r hq hr =>
          Nat.lt_of_lt_of_le ((xor_lt_mul_pow2_iff hr q3).mpr hq) ha3
        have hw01 : w0 ^^^ w1 < 2 ^ t := xor_lt_pow2 hw0t hw1t
        have e012 : w0 ^^^ w1 ^^^ (hi2 * 2 ^ t + lo2) = hi2 * 2 ^ t + ((w0 ^^^ w1) ^^^ lo2) := by
          have hz : w0 ^^^ w1 = 0 * 2 ^ t + (w0 ^^^ w1) := by simp
          conv => lhs; rw [hz]
          rw [xor_mul_pow2_add t 0 hi2 hw01 hlo2, Nat.zero_xor]
        have e013 : w0 ^^^ w1 ^^^ (hi3 * 2 ^ t + lo3) = hi3 * 2 ^ t + ((w0 ^^^ w1) ^^^ lo3) := by
          have hz : w0 ^^^ w1 = 0 * 2 ^ t + (w0 ^^^ w1) := by simp
          conv => lhs; rw [hz]
          rw [xor_mul_pow2_add t 0 hi3 hw01 hlo3, Nat.zero_xor]
        have e023 : w0 ^^^ (hi2 * 2 ^ t + lo2) ^^^ (hi3 * 2 ^ t + lo3) =
            (hi2 ^^^ hi3) * 2 ^ t + ((w0 ^^^ lo2) ^^^ lo3) := by
          have hz : w0 = 0 * 2 ^ t + w0 := by simp
          have s1 : w0 ^^^ (hi2 * 2 ^ t + lo2) = hi2 * 2 ^ t + (w0 ^^^ lo2) := by
            conv => lhs; rw [hz]
            rw [xor_mul_pow2_add t 0 hi2 hw0t hlo2, Nat.zero_xor]
          rw [s1, xor_mul_pow2_add t hi2 hi3 (xor_lt_pow2 hw0t hlo2) hlo3]
        have e123 : w1 ^^^ (hi2 * 2 ^ t + lo2) ^^^ (hi3 * 2 ^ t + lo3) =
            (hi2 ^^^ hi3) * 2 ^ t + ((w1 ^^^ lo2) ^^^ lo3) := by
          have hz : w1 = 0 * 2 ^ t + w1 := by simp
          have s1 : w1 ^^^ (hi2 * 2 ^ t + lo2) = hi2 * 2 ^ t + (w1 ^^^ lo2) := by
            conv => lhs; rw [hz]
            rw [xor_mul_pow2_add t 0 hi2 hw1t hlo2, Nat.zero_xor]
          rw [s1, xor_mul_pow2_add t hi2 hi3 (xor_lt_pow2 hw1t hlo2) hlo3]
        have hcond : w0 < a0 ∧ w1 < a1 ∧ hi2 * 2 ^ t + lo2 < a2 ∧ hi3 * 2 ^ t + lo3 < a3 ∧
            (w0 ^^^ w1 ^^^ (hi2 * 2 ^ t + lo2)) < a2 ∧
            (w0 ^^^ w1 ^^^ (hi3 * 2 ^ t + lo3)) < a3 ∧
            (w0 ^^^ (hi2 * 2 ^ t + lo2) ^^^ (hi3 * 2 ^ t + lo3)) < a3 ∧
            (w1 ^^^ (hi2 * 2 ^ t + lo2) ^^^ (hi3 * 2 ^ t + lo3)) < a3 :=
          ⟨hw0, hw1, hlt2 lo2 hlo2, hlt3 hi3 lo3 hc.2.1 hlo3,
           by rw [e012]; exact hlt2 _ (xor_lt_pow2 hw01 hlo2),
           by rw [e013]; exact hlt3 hi3 _ hc.2.1 (xor_lt_pow2 hw01 hlo3),
           by rw [e023]; exact hlt3 (hi2 ^^^ hi3) _ hc.2.2 (xor_lt_pow2 (xor_lt_pow2 hw0t hlo2) hlo3),
           by rw [e123]; exact hlt3 (hi2 ^^^ hi3) _ hc.2.2 (xor_lt_pow2 (xor_lt_pow2 hw1t hlo2) hlo3)⟩
        simp [hc, hcond]
      · simp [hc]
    calc (2 ^ t) ^ 2 * (sumRange (2 ^ m) fun hi3 => ind (decide (hi2 < q2 ∧ hi3 < q3 ∧ (hi2 ^^^ hi3) < q3)))
        = 2 ^ t * (2 ^ t * (sumRange (2 ^ m) fun hi3 => ind (decide (hi2 < q2 ∧ hi3 < q3 ∧ (hi2 ^^^ hi3) < q3)))) := by
            rw [Nat.pow_two, Nat.mul_assoc]
      _ = sumRange (2 ^ t) (fun _ => 2 ^ t * (sumRange (2 ^ m) fun hi3 => ind (decide (hi2 < q2 ∧ hi3 < q3 ∧ (hi2 ^^^ hi3) < q3)))) :=
            (sumRange_const (2 ^ t) _).symm
      _ ≤ _ := sumRange_mono (2 ^ t) _ _ hrow
  -- Sum over w0 < a0 and w1 < a1!
  let F2v := sumRange (2 ^ m) fun hi2 => sumRange (2 ^ m) fun hi3 =>
    ind (decide (hi2 < q2 ∧ hi3 < q3 ∧ (hi2 ^^^ hi3) < q3))
  calc a0 * a1 * (2 ^ t) ^ 2 * F2v
      = a0 * (a1 * ((2 ^ t) ^ 2 * F2v)) := by simp only [Nat.mul_assoc]
    _ = sumRange a0 (fun _ => sumRange a1 (fun _ => (2 ^ t) ^ 2 * F2v)) := by
        rw [sumRange_const, sumRange_const]
    _ ≤ sumRange a0 (fun w0 => sumRange a1 (fun w1 =>
          sumRange (2 ^ n) fun w2 => sumRange (2 ^ n) fun w3 =>
            ind (decide (w0 < a0 ∧ w1 < a1 ∧ w2 < a2 ∧ w3 < a3 ∧
              (w0 ^^^ w1 ^^^ w2) < a2 ∧ (w0 ^^^ w1 ^^^ w3) < a3 ∧
              (w0 ^^^ w2 ^^^ w3) < a3 ∧ (w1 ^^^ w2 ^^^ w3) < a3)))) := by
        apply sumRange_mono; intro w0 hw0
        apply sumRange_mono; intro w1 hw1
        exact hinner_bound w0 w1 hw0 hw1
    _ ≤ _ := by
        refine Nat.le_trans ?_ (sumRange_mono_bound ha0_n _)
        apply sumRange_mono; intro w0 _
        exact sumRange_mono_bound ha1_n _

/-- Exact Super-Collapse for `F4` at gap `j = 1`: if `a0 ≤ 2^t`, `q1 * 2^t ≤ a1`, `q2 * 2^t ≤ a2`,
    `q3 * 2^t ≤ a3`, and `m + t ≤ n`, then
    `a0 * (2 ^ t) ^ 3 * F123 m q1 q2 q3 ≤ F4 n a0 a1 a2 a3`! -/
public theorem F4_super_collapse_j1 {n m t a0 a1 a2 a3 q1 q2 q3 : Nat}
    (ha0 : a0 ≤ 2 ^ t)
    (ha1 : q1 * 2 ^ t ≤ a1) (ha2 : q2 * 2 ^ t ≤ a2) (ha3 : q3 * 2 ^ t ≤ a3)
    (hmt : m + t ≤ n) :
    a0 * (2 ^ t) ^ 3 * F123 m q1 q2 q3 ≤ F4 n a0 a1 a2 a3 := by
  have h2m2t : 2 ^ m * 2 ^ t ≤ 2 ^ n := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) hmt
  have h2t_n : 2 ^ t ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  have ha0_n : a0 ≤ 2 ^ n := Nat.le_trans ha0 h2t_n
  unfold F4 F123
  have hinner : ∀ w0, w0 < a0 →
      (2 ^ t) ^ 3 * (sumRange (2 ^ m) fun hi1 => sumRange (2 ^ m) fun hi2 => sumRange (2 ^ m) fun hi3 =>
        ind (decide (hi1 < q1 ∧ hi2 < q2 ∧ hi3 < q3 ∧
                     (hi1 ^^^ hi2) < q2 ∧ (hi1 ^^^ hi3) < q3 ∧ (hi2 ^^^ hi3) < q3 ∧
                     (hi1 ^^^ hi2 ^^^ hi3) < q3))) ≤
      sumRange (2 ^ n) fun w1 => sumRange (2 ^ n) fun w2 => sumRange (2 ^ n) fun w3 =>
        ind (decide (w0 < a0 ∧ w1 < a1 ∧ w2 < a2 ∧ w3 < a3 ∧
          (w0 ^^^ w1 ^^^ w2) < a2 ∧ (w0 ^^^ w1 ^^^ w3) < a3 ∧
          (w0 ^^^ w2 ^^^ w3) < a3 ∧ (w1 ^^^ w2 ^^^ w3) < a3)) := by
    intro w0 hw0
    have hw0t : w0 < 2 ^ t := Nat.lt_of_lt_of_le hw0 ha0
    refine Nat.le_trans ?_ (sumRange_mono_bound h2m2t _)
    rw [sumRange_mul (2 ^ m) (2 ^ t), ← sumRange_mul_left]
    apply sumRange_mono; intro hi1 _
    have h1 : ∀ lo1, lo1 < 2 ^ t →
        (2 ^ t) ^ 2 * (sumRange (2 ^ m) fun hi2 => sumRange (2 ^ m) fun hi3 =>
          ind (decide (hi1 < q1 ∧ hi2 < q2 ∧ hi3 < q3 ∧
                       (hi1 ^^^ hi2) < q2 ∧ (hi1 ^^^ hi3) < q3 ∧ (hi2 ^^^ hi3) < q3 ∧
                       (hi1 ^^^ hi2 ^^^ hi3) < q3))) ≤
        sumRange (2 ^ n) fun w2 => sumRange (2 ^ n) fun w3 =>
          ind (decide (w0 < a0 ∧ hi1 * 2 ^ t + lo1 < a1 ∧ w2 < a2 ∧ w3 < a3 ∧
            (w0 ^^^ (hi1 * 2 ^ t + lo1) ^^^ w2) < a2 ∧ (w0 ^^^ (hi1 * 2 ^ t + lo1) ^^^ w3) < a3 ∧
            (w0 ^^^ w2 ^^^ w3) < a3 ∧ ((hi1 * 2 ^ t + lo1) ^^^ w2 ^^^ w3) < a3)) := by
      intro lo1 hlo1
      refine Nat.le_trans ?_ (sumRange_mono_bound h2m2t _)
      rw [sumRange_mul (2 ^ m) (2 ^ t), ← sumRange_mul_left]
      apply sumRange_mono; intro hi2 _
      have h2 : ∀ lo2, lo2 < 2 ^ t →
          2 ^ t * (sumRange (2 ^ m) fun hi3 =>
            ind (decide (hi1 < q1 ∧ hi2 < q2 ∧ hi3 < q3 ∧
                         (hi1 ^^^ hi2) < q2 ∧ (hi1 ^^^ hi3) < q3 ∧ (hi2 ^^^ hi3) < q3 ∧
                         (hi1 ^^^ hi2 ^^^ hi3) < q3))) ≤
          sumRange (2 ^ n) fun w3 =>
            ind (decide (w0 < a0 ∧ hi1 * 2 ^ t + lo1 < a1 ∧ hi2 * 2 ^ t + lo2 < a2 ∧ w3 < a3 ∧
              (w0 ^^^ (hi1 * 2 ^ t + lo1) ^^^ (hi2 * 2 ^ t + lo2)) < a2 ∧
              (w0 ^^^ (hi1 * 2 ^ t + lo1) ^^^ w3) < a3 ∧
              (w0 ^^^ (hi2 * 2 ^ t + lo2) ^^^ w3) < a3 ∧
              ((hi1 * 2 ^ t + lo1) ^^^ (hi2 * 2 ^ t + lo2) ^^^ w3) < a3)) := by
        intro lo2 hlo2
        refine Nat.le_trans ?_ (sumRange_mono_bound h2m2t _)
        rw [sumRange_mul (2 ^ m) (2 ^ t), ← sumRange_mul_left]
        apply sumRange_mono; intro hi3 _
        rw [← sumRange_const (2 ^ t)]
        apply sumRange_mono; intro lo3 hlo3
        unfold ind
        by_cases hc : hi1 < q1 ∧ hi2 < q2 ∧ hi3 < q3 ∧
                      (hi1 ^^^ hi2) < q2 ∧ (hi1 ^^^ hi3) < q3 ∧ (hi2 ^^^ hi3) < q3 ∧
                      (hi1 ^^^ hi2 ^^^ hi3) < q3
        · have hlt1 : hi1 * 2 ^ t + lo1 < a1 :=
            Nat.lt_of_lt_of_le ((xor_lt_mul_pow2_iff hlo1 q1).mpr hc.1) ha1
          have hlt2 : ∀ q r, q < q2 → r < 2 ^ t → q * 2 ^ t + r < a2 := fun q r hq hr =>
            Nat.lt_of_lt_of_le ((xor_lt_mul_pow2_iff hr q2).mpr hq) ha2
          have hlt3 : ∀ q r, q < q3 → r < 2 ^ t → q * 2 ^ t + r < a3 := fun q r hq hr =>
            Nat.lt_of_lt_of_le ((xor_lt_mul_pow2_iff hr q3).mpr hq) ha3
          have e01 : w0 ^^^ (hi1 * 2 ^ t + lo1) = hi1 * 2 ^ t + (w0 ^^^ lo1) := by
            have hz : w0 = 0 * 2 ^ t + w0 := by simp
            conv => lhs; rw [hz]
            rw [xor_mul_pow2_add t 0 hi1 hw0t hlo1, Nat.zero_xor]
          have e02 : w0 ^^^ (hi2 * 2 ^ t + lo2) = hi2 * 2 ^ t + (w0 ^^^ lo2) := by
            have hz : w0 = 0 * 2 ^ t + w0 := by simp
            conv => lhs; rw [hz]
            rw [xor_mul_pow2_add t 0 hi2 hw0t hlo2, Nat.zero_xor]
          have e012 : w0 ^^^ (hi1 * 2 ^ t + lo1) ^^^ (hi2 * 2 ^ t + lo2) =
              (hi1 ^^^ hi2) * 2 ^ t + ((w0 ^^^ lo1) ^^^ lo2) := by
            rw [e01, xor_mul_pow2_add t hi1 hi2 (xor_lt_pow2 hw0t hlo1) hlo2]
          have e013 : w0 ^^^ (hi1 * 2 ^ t + lo1) ^^^ (hi3 * 2 ^ t + lo3) =
              (hi1 ^^^ hi3) * 2 ^ t + ((w0 ^^^ lo1) ^^^ lo3) := by
            rw [e01, xor_mul_pow2_add t hi1 hi3 (xor_lt_pow2 hw0t hlo1) hlo3]
          have e023 : w0 ^^^ (hi2 * 2 ^ t + lo2) ^^^ (hi3 * 2 ^ t + lo3) =
              (hi2 ^^^ hi3) * 2 ^ t + ((w0 ^^^ lo2) ^^^ lo3) := by
            rw [e02, xor_mul_pow2_add t hi2 hi3 (xor_lt_pow2 hw0t hlo2) hlo3]
          have e123 : (hi1 * 2 ^ t + lo1) ^^^ (hi2 * 2 ^ t + lo2) ^^^ (hi3 * 2 ^ t + lo3) =
              (hi1 ^^^ hi2 ^^^ hi3) * 2 ^ t + (lo1 ^^^ lo2 ^^^ lo3) := by
            rw [xor_mul_pow2_add t hi1 hi2 hlo1 hlo2,
                xor_mul_pow2_add t (hi1 ^^^ hi2) hi3 (xor_lt_pow2 hlo1 hlo2) hlo3]
          have hcond : w0 < a0 ∧ hi1 * 2 ^ t + lo1 < a1 ∧ hi2 * 2 ^ t + lo2 < a2 ∧ hi3 * 2 ^ t + lo3 < a3 ∧
              (w0 ^^^ (hi1 * 2 ^ t + lo1) ^^^ (hi2 * 2 ^ t + lo2)) < a2 ∧
              (w0 ^^^ (hi1 * 2 ^ t + lo1) ^^^ (hi3 * 2 ^ t + lo3)) < a3 ∧
              (w0 ^^^ (hi2 * 2 ^ t + lo2) ^^^ (hi3 * 2 ^ t + lo3)) < a3 ∧
              ((hi1 * 2 ^ t + lo1) ^^^ (hi2 * 2 ^ t + lo2) ^^^ (hi3 * 2 ^ t + lo3)) < a3 :=
            ⟨hw0, hlt1, hlt2 hi2 lo2 hc.2.1 hlo2, hlt3 hi3 lo3 hc.2.2.1 hlo3,
             by rw [e012]; exact hlt2 (hi1 ^^^ hi2) _ hc.2.2.2.1 (xor_lt_pow2 (xor_lt_pow2 hw0t hlo1) hlo2),
             by rw [e013]; exact hlt3 (hi1 ^^^ hi3) _ hc.2.2.2.2.1 (xor_lt_pow2 (xor_lt_pow2 hw0t hlo1) hlo3),
             by rw [e023]; exact hlt3 (hi2 ^^^ hi3) _ hc.2.2.2.2.2.1 (xor_lt_pow2 (xor_lt_pow2 hw0t hlo2) hlo3),
             by rw [e123]; exact hlt3 (hi1 ^^^ hi2 ^^^ hi3) _ hc.2.2.2.2.2.2 (xor_lt_pow2 (xor_lt_pow2 hlo1 hlo2) hlo3)⟩
          simp [hc, hcond]
        · simp [hc]
      calc (2 ^ t) ^ 2 * _
          = 2 ^ t * (2 ^ t * _) := by rw [Nat.pow_two, Nat.mul_assoc]
        _ = sumRange (2 ^ t) (fun _ => 2 ^ t * _) := (sumRange_const (2 ^ t) _).symm
        _ ≤ _ := sumRange_mono (2 ^ t) _ _ h2
    calc (2 ^ t) ^ 3 * _
        = 2 ^ t * ((2 ^ t) ^ 2 * _) := by
            rw [Nat.pow_succ (2 ^ t) 2, Nat.mul_comm ((2 ^ t) ^ 2) (2 ^ t), Nat.mul_assoc]
      _ = sumRange (2 ^ t) (fun _ => (2 ^ t) ^ 2 * _) := (sumRange_const (2 ^ t) _).symm
      _ ≤ _ := sumRange_mono (2 ^ t) _ _ h1
  let V := sumRange (2 ^ m) fun hi1 => sumRange (2 ^ m) fun hi2 => sumRange (2 ^ m) fun hi3 =>
    ind (decide (hi1 < q1 ∧ hi2 < q2 ∧ hi3 < q3 ∧
                 (hi1 ^^^ hi2) < q2 ∧ (hi1 ^^^ hi3) < q3 ∧ (hi2 ^^^ hi3) < q3 ∧
                 (hi1 ^^^ hi2 ^^^ hi3) < q3))
  calc a0 * (2 ^ t) ^ 3 * V
      = a0 * ((2 ^ t) ^ 3 * V) := by rw [Nat.mul_assoc]
    _ = sumRange a0 (fun _ => (2 ^ t) ^ 3 * V) := (sumRange_const a0 _).symm
    _ ≤ sumRange a0 (fun w0 => sumRange (2 ^ n) fun w1 => sumRange (2 ^ n) fun w2 => sumRange (2 ^ n) fun w3 =>
          ind (decide (w0 < a0 ∧ w1 < a1 ∧ w2 < a2 ∧ w3 < a3 ∧
            (w0 ^^^ w1 ^^^ w2) < a2 ∧ (w0 ^^^ w1 ^^^ w3) < a3 ∧
            (w0 ^^^ w2 ^^^ w3) < a3 ∧ (w1 ^^^ w2 ^^^ w3) < a3))) :=
        sumRange_mono a0 _ _ hinner
    _ ≤ _ := sumRange_mono_bound ha0_n _

/-! ## Exact Zero-Loss `j = 1` Decoupling Laws (`F3 = a0 * F2` and `F4 = a0 * F123`)

Whenever `a0 ≤ 2^t ≤ a1 ≤ ...`, EVERY slice `w0 < a0` has the EXACT SAME cardinality as `w0 = 0`,
proved by a constructive per-block XOR bijection on the low `t` bits `(r1, r2, r3) ∈ [0, 2^t)^3`
with ZERO rounding loss! This collapses `D₁ = 0` unconditionally for both `F3` and `F4`. -/

private theorem lt_div_pow2_iff {t q r a : Nat} (hr : r < 2 ^ t) :
    q * 2 ^ t + r < a ↔ q < a / 2 ^ t ∨ (q = a / 2 ^ t ∧ r < a % 2 ^ t) := by
  have h2t : 0 < 2 ^ t := Nat.two_pow_pos t
  have ha_sp : a = (a / 2 ^ t) * 2 ^ t + a % 2 ^ t := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod a (2 ^ t)).symm
  have hrem : a % 2 ^ t < 2 ^ t := Nat.mod_lt a h2t
  constructor
  · intro h
    match Nat.lt_or_ge q (a / 2 ^ t) with
    | Or.inl hlt => exact Or.inl hlt
    | Or.inr hge =>
      match Nat.eq_or_lt_of_le hge with
      | Or.inl heq =>
        right; refine ⟨heq.symm, ?_⟩
        rw [heq] at ha_sp; omega
      | Or.inr hgt =>
        have hstep : (a / 2 ^ t + 1) * 2 ^ t ≤ q * 2 ^ t := Nat.mul_le_mul_right _ hgt
        rw [Nat.add_mul, Nat.one_mul] at hstep
        omega
  · intro h
    rcases h with hlt | ⟨heq, hrlt⟩
    · have hstep : (q + 1) * 2 ^ t ≤ (a / 2 ^ t) * 2 ^ t := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, Nat.one_mul] at hstep
      omega
    · rw [heq]; omega

private theorem lt_of_div_ne {t q r1 r2 a : Nat} (hr1 : r1 < 2 ^ t) (hr2 : r2 < 2 ^ t)
    (hne : q ≠ a / 2 ^ t) :
    (q * 2 ^ t + r1 < a) ↔ (q * 2 ^ t + r2 < a) := by
  rw [lt_div_pow2_iff hr1, lt_div_pow2_iff hr2]
  constructor <;> (rintro (h | ⟨heq, _⟩); exact Or.inl h; exact absurd heq hne)

private theorem xor_eq_right_zero {a b : Nat} (h : a ^^^ b = b) : a = 0 := by
  have h1 := congrArg (fun x => x ^^^ b) h
  simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using h1

private theorem xor_eq_left_zero {a b : Nat} (h : a ^^^ b = a) : b = 0 := by
  rw [Nat.xor_comm] at h; exact xor_eq_right_zero h

private theorem xor_eq_cancel_right {a b c : Nat} (h : a ^^^ c = b ^^^ c) : a = b := by
  have h1 := congrArg (fun x => x ^^^ c) h
  simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using h1

private theorem sumRange_zero_tail {m n : Nat} (hmn : m ≤ n) (f : Nat → Nat)
    (hz : ∀ i, m ≤ i → i < n → f i = 0) : sumRange n f = sumRange m f := by
  have hsp := sumRange_split m (n - m) f
  have heq : m + (n - m) = n := by omega
  rw [heq] at hsp
  have htail : sumRange (n - m) (fun j => f (m + j)) = 0 := by
    have hc := sumRange_congr (n - m) (fun j => f (m + j)) (fun _ => 0)
      (fun j hj => hz (m + j) (by omega) (by omega))
    rw [hc, sumRange_const, Nat.mul_zero]
  rw [hsp, htail, Nat.add_zero]

private theorem xor_shift_pair (e1 e2 : Bool) (w0 r1 r2 : Nat) :
    (r1 ^^^ (if e1 then w0 else 0)) ^^^ (r2 ^^^ (if e2 then w0 else 0)) =
      (if xor e1 e2 then w0 else 0) ^^^ r1 ^^^ r2 := by
  cases e1 <;> cases e2 <;> simp only [Bool.false_eq_true, ↓reduceIte,
    bne_self_eq_false, Bool.bne_false, Bool.false_bne, Nat.xor_zero, Nat.zero_xor]
  · rw [Nat.xor_comm r2 w0, ← Nat.xor_assoc, Nat.xor_comm r1 w0]
  · rw [Nat.xor_comm r1 w0]
  · calc (r1 ^^^ w0) ^^^ (r2 ^^^ w0)
        = r1 ^^^ (w0 ^^^ (r2 ^^^ w0)) := Nat.xor_assoc _ _ _
      _ = r1 ^^^ (w0 ^^^ (w0 ^^^ r2)) := by rw [Nat.xor_comm r2 w0]
      _ = r1 ^^^ r2 := by rw [xor_cancel_left]

private theorem xor_shift_triple (e1 e2 e3 : Bool) (w0 r1 r2 r3 : Nat) :
    (r1 ^^^ (if e1 then w0 else 0)) ^^^ (r2 ^^^ (if e2 then w0 else 0)) ^^^ (r3 ^^^ (if e3 then w0 else 0)) =
      (if xor (xor e1 e2) e3 then w0 else 0) ^^^ r1 ^^^ r2 ^^^ r3 := by
  rw [xor_shift_pair e1 e2 w0 r1 r2]
  cases xor e1 e2 <;> cases e3 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false,
      Bool.bne_false, Bool.false_bne, Nat.xor_zero, Nat.zero_xor]
  · calc r1 ^^^ r2 ^^^ (r3 ^^^ w0)
        = (r1 ^^^ r2) ^^^ (w0 ^^^ r3) := by rw [Nat.xor_comm r3 w0]
      _ = ((r1 ^^^ r2) ^^^ w0) ^^^ r3 := (Nat.xor_assoc _ _ _).symm
      _ = (w0 ^^^ (r1 ^^^ r2)) ^^^ r3 := by rw [Nat.xor_comm (r1 ^^^ r2) w0]
      _ = w0 ^^^ r1 ^^^ r2 ^^^ r3 := by rw [Nat.xor_assoc w0 r1 r2]
  · calc w0 ^^^ r1 ^^^ r2 ^^^ (r3 ^^^ w0)
        = (w0 ^^^ (r1 ^^^ r2)) ^^^ (w0 ^^^ r3) := by rw [Nat.xor_assoc w0 r1 r2, Nat.xor_comm r3 w0]
      _ = w0 ^^^ ((r1 ^^^ r2) ^^^ (w0 ^^^ r3)) := Nat.xor_assoc _ _ _
      _ = w0 ^^^ (w0 ^^^ ((r1 ^^^ r2) ^^^ r3)) := by
            rw [← Nat.xor_assoc (r1 ^^^ r2) w0 r3, Nat.xor_comm (r1 ^^^ r2) w0, Nat.xor_assoc]
      _ = r1 ^^^ r2 ^^^ r3 := xor_cancel_left _ _

private def xorChoiceValid (f1 f2 f3 c1 c2 c3 c4 e1 e2 e3 : Bool) : Bool :=
  (!e1 || f1) && (!e2 || f2) && (!e3 || f3) &&
  (!c1 || xor e1 e2) && (!c2 || xor e1 e3) &&
  (!c3 || xor e2 e3) && (!c4 || !(xor (xor e1 e2) e3))

private def xorChoiceTable (f1 f2 f3 c1 c2 c3 c4 : Bool) : Bool × Bool × Bool :=
  let cands : List (Bool × Bool × Bool) :=
    [(false,false,false), (true,false,false), (false,true,false), (false,false,true),
     (true,true,false), (true,false,true), (false,true,true), (true,true,true)]
  match cands.find? (fun t => xorChoiceValid f1 f2 f3 c1 c2 c3 c4 t.1 t.2.1 t.2.2) with
  | some t => t
  | none => (false, false, false)

private theorem xorChoiceTable_ok (f1 f2 f3 c1 c2 c3 c4 : Bool)
    (h1  : (!(c1 && c2 && c3)) = true)
    (h2  : (!(!f1 && !f2 && c1)) = true)
    (h3  : (!(!f1 && !f3 && c2)) = true)
    (h4  : (!(!f2 && !f3 && c3)) = true)
    (h5  : (!(!f1 && c3 && c4)) = true)
    (h6  : (!(!f2 && c2 && c4)) = true)
    (h7  : (!(!f3 && c1 && c4)) = true)
    (h8  : (!(f2 && !f3 && c1 && c2)) = true)
    (h9  : (!(f1 && !f3 && c1 && c3)) = true)
    (h10 : (!(!f2 && f3 && c1 && c2)) = true)
    (h11 : (!(f1 && !f2 && c2 && c3)) = true)
    (h12 : (!(!f1 && f3 && c2 && c3 && c4)) = true)
    (h13 : (!(!f2 && !f3 && c2 && c4)) = true)
    (h14 : (!(!f1 && !f3 && c3 && c4)) = true)
    (h15 : (!(!f2 && !c1 && c3 && c4)) = true) :
    let t := xorChoiceTable f1 f2 f3 c1 c2 c3 c4
    xorChoiceValid f1 f2 f3 c1 c2 c3 c4 t.1 t.2.1 t.2.2 = true := by
  revert f1 f2 f3 c1 c2 c3 c4 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  decide

private theorem exists_xor_choice {Q1 Q2 Q3 q1 q2 q3 : Nat}
    (hQ1 : 1 ≤ Q1) (hQ12 : Q1 ≤ Q2) (_hQ23 : Q2 ≤ Q3)
    (hq1 : q1 ≤ Q1) (hq2 : q2 ≤ Q2) (hq3 : q3 ≤ Q3) :
    ∃ e1 e2 e3 : Bool,
      (e1 = true → q1 < Q1) ∧
      (e2 = true → q2 < Q2) ∧
      (e3 = true → q3 < Q3) ∧
      (q1 ^^^ q2 = Q2 → xor e1 e2 = true) ∧
      (q1 ^^^ q3 = Q3 → xor e1 e3 = true) ∧
      (q2 ^^^ q3 = Q3 → xor e2 e3 = true) ∧
      (q1 ^^^ q2 ^^^ q3 = Q3 → xor (xor e1 e2) e3 = false) := by
  let f1 := decide (q1 < Q1); let f2 := decide (q2 < Q2); let f3 := decide (q3 < Q3)
  let c1 := decide (q1 ^^^ q2 = Q2); let c2 := decide (q1 ^^^ q3 = Q3)
  let c3 := decide (q2 ^^^ q3 = Q3); let c4 := decide (q1 ^^^ q2 ^^^ q3 = Q3)
  have hf1 : f1 = false → q1 = Q1 := fun h => by have : ¬(q1 < Q1) := of_decide_eq_false h; omega
  have hf2 : f2 = false → q2 = Q2 := fun h => by have : ¬(q2 < Q2) := of_decide_eq_false h; omega
  have hf3 : f3 = false → q3 = Q3 := fun h => by have : ¬(q3 < Q3) := of_decide_eq_false h; omega
  have bnt : ∀ b : Bool, (b = true → False) → (!b) = true := fun b hb => by cases b with | false => rfl | true => exact absurd rfl hb
  have h1 : (!(c1 && c2 && c3)) = true := by
    apply bnt; intro h; simp only [Bool.and_eq_true] at h
    have e1 := of_decide_eq_true h.1.1; have e2 := of_decide_eq_true h.1.2; have e3 := of_decide_eq_true h.2
    have h12 : q1 = q2 := xor_eq_cancel_right (e2.trans e3.symm)
    rw [h12, Nat.xor_self] at e1; omega
  have h2 : (!(!f1 && !f2 && c1)) = true := by
    apply bnt; intro h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have e1 := of_decide_eq_true h.2; rw [hf1 h.1.1, hf2 h.1.2] at e1
    have := xor_eq_right_zero e1; omega
  have h3 : (!(!f1 && !f3 && c2)) = true := by
    apply bnt; intro h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have e2 := of_decide_eq_true h.2; rw [hf1 h.1.1, hf3 h.1.2] at e2
    have := xor_eq_right_zero e2; omega
  have h4 : (!(!f2 && !f3 && c3)) = true := by
    apply bnt; intro h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have e3 := of_decide_eq_true h.2; rw [hf2 h.1.1, hf3 h.1.2] at e3
    have := xor_eq_right_zero e3; omega
  have h5 : (!(!f1 && c3 && c4)) = true := by
    apply bnt; intro h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have e3 := of_decide_eq_true h.1.2; have e4 := of_decide_eq_true h.2
    rw [hf1 h.1.1, Nat.xor_assoc, e3] at e4; have := xor_eq_right_zero e4; omega
  have h6 : (!(!f2 && c2 && c4)) = true := by
    apply bnt; intro h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have e2 := of_decide_eq_true h.1.2; have e4 := of_decide_eq_true h.2
    have e4' : q1 ^^^ q3 ^^^ q2 = Q3 := by rw [Nat.xor_assoc, Nat.xor_comm q3 q2, ← Nat.xor_assoc]; exact e4
    rw [hf2 h.1.1, e2] at e4'; have := xor_eq_left_zero e4'; omega
  have h7 : (!(!f3 && c1 && c4)) = true := by
    apply bnt; intro h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have e1 := of_decide_eq_true h.1.2; have e4 := of_decide_eq_true h.2
    rw [hf3 h.1.1, e1] at e4; have := xor_eq_right_zero e4; omega
  have h8 : (!(f2 && !f3 && c1 && c2)) = true := by
    apply bnt; intro h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have lf2 := of_decide_eq_true h.1.1.1; have e1 := of_decide_eq_true h.1.2; have e2 := of_decide_eq_true h.2
    rw [hf3 h.1.1.2] at e2; have hq0 := xor_eq_right_zero e2; rw [hq0, Nat.zero_xor] at e1; omega
  have h9 : (!(f1 && !f3 && c1 && c3)) = true := by
    apply bnt; intro h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have lf1 := of_decide_eq_true h.1.1.1; have e1 := of_decide_eq_true h.1.2; have e3 := of_decide_eq_true h.2
    rw [hf3 h.1.1.2] at e3; have hq0 := xor_eq_right_zero e3; rw [hq0, Nat.xor_zero] at e1; omega
  have h10 : (!(!f2 && f3 && c1 && c2)) = true := by
    apply bnt; intro h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have lf3 := of_decide_eq_true h.1.1.2; have e1 := of_decide_eq_true h.1.2; have e2 := of_decide_eq_true h.2
    rw [hf2 h.1.1.1] at e1; have hq0 := xor_eq_right_zero e1; rw [hq0, Nat.zero_xor] at e2; omega
  have h11 : (!(f1 && !f2 && c2 && c3)) = true := by
    apply bnt; intro h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have lf1 := of_decide_eq_true h.1.1.1; have e2 := of_decide_eq_true h.1.2; have e3 := of_decide_eq_true h.2
    rw [hf2 h.1.1.2] at e3; have hq := xor_eq_cancel_right (e2.trans e3.symm); omega
  have h12 : (!(!f1 && f3 && c2 && c3 && c4)) = true := by
    apply bnt; intro h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have lf3 := of_decide_eq_true h.1.1.1.2; have e2 := of_decide_eq_true h.1.1.2
    have e3 := of_decide_eq_true h.1.2; have e4 := of_decide_eq_true h.2
    have hq := xor_eq_cancel_right (e2.trans e3.symm); rw [hq, Nat.xor_self, Nat.zero_xor] at e4; omega
  have h13 : (!(!f2 && !f3 && c2 && c4)) = true := by
    apply bnt; intro h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have e2 := of_decide_eq_true h.1.2; have e4 := of_decide_eq_true h.2
    rw [hf3 h.1.1.2] at e2 e4; rw [hf2 h.1.1.1] at e4
    have hq0 := xor_eq_right_zero e2; rw [hq0, Nat.zero_xor] at e4; have := xor_eq_right_zero e4; omega
  have h14 : (!(!f1 && !f3 && c3 && c4)) = true := by
    apply bnt; intro h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have e3 := of_decide_eq_true h.1.2; have e4 := of_decide_eq_true h.2
    rw [hf3 h.1.1.2] at e3 e4; rw [hf1 h.1.1.1] at e4
    have hq0 := xor_eq_right_zero e3; rw [hq0, Nat.xor_zero] at e4; have := xor_eq_right_zero e4; omega
  have h15 : (!(!f2 && !c1 && c3 && c4)) = true := by
    apply bnt; intro h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have nc1 := of_decide_eq_false h.1.1.2; have e3 := of_decide_eq_true h.1.2; have e4 := of_decide_eq_true h.2
    rw [Nat.xor_assoc, e3] at e4; have hq0 := xor_eq_right_zero e4
    rw [hq0, Nat.zero_xor, hf2 h.1.1.1] at nc1; exact nc1 rfl
  have hok := xorChoiceTable_ok f1 f2 f3 c1 c2 c3 c4 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  dsimp only [xorChoiceValid] at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
  let t := xorChoiceTable f1 f2 f3 c1 c2 c3 c4
  refine ⟨t.1, t.2.1, t.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ht; rcases hok.1.1.1.1.1.1 with hf | hf; exact absurd ht (by dsimp [t]; rw [hf]; decide); exact of_decide_eq_true hf
  · intro ht; rcases hok.1.1.1.1.1.2 with hf | hf; exact absurd ht (by dsimp [t]; rw [hf]; decide); exact of_decide_eq_true hf
  · intro ht; rcases hok.1.1.1.1.2 with hf | hf; exact absurd ht (by dsimp [t]; rw [hf]; decide); exact of_decide_eq_true hf
  · intro hc; have hct : c1 = true := decide_eq_true hc
    rcases hok.1.1.1.2 with hf | hf; exact absurd hct (by simp [hf]); exact hf
  · intro hc; have hct : c2 = true := decide_eq_true hc
    rcases hok.1.1.2 with hf | hf; exact absurd hct (by simp [hf]); exact hf
  · intro hc; have hct : c3 = true := decide_eq_true hc
    rcases hok.1.2 with hf | hf; exact absurd hct (by simp [hf]); exact hf
  · intro hc; have hct : c4 = true := decide_eq_true hc
    rcases hok.2 with hf | hf; exact absurd hct (by simp [hf]); exact hf

/-- **EXACT ZERO-LOSS `j = 1` DECOUPLING FOR `F3`:**
    Whenever `a0 ≤ 2^t ≤ a1 ≤ a2 ≤ 2^n`, `F3 n a0 a1 a2 = a0 * F2 n a1 a2` IDENTICALLY! -/
public theorem F3_exact_decouple_j1 {n t a0 a1 a2 : Nat}
    (ha0 : a0 ≤ 2 ^ t) (ha1 : 2 ^ t ≤ a1) (h12 : a1 ≤ a2) (_h2n : a2 ≤ 2 ^ n) (htn : t ≤ n) :
    F3 n a0 a1 a2 = a0 * F2 n a1 a2 := by
  have h2t_pos : 0 < 2 ^ t := Nat.two_pow_pos t
  have ha0_n : a0 ≤ 2 ^ n := Nat.le_trans ha0 (Nat.pow_le_pow_right (by decide) htn)
  have hpow : 2 ^ n = 2 ^ (n - t) * 2 ^ t := by rw [← Nat.pow_add, Nat.sub_add_cancel htn]
  have hQ1 : 1 ≤ a1 / 2 ^ t := by
    match Nat.eq_or_lt_of_le (Nat.zero_le (a1 / 2 ^ t)) with
    | Or.inr h => exact h
    | Or.inl h =>
      have hsp : a1 = (a1 / 2 ^ t) * 2 ^ t + a1 % 2 ^ t := by rw [Nat.mul_comm]; exact (Nat.div_add_mod a1 (2 ^ t)).symm
      have hrem := Nat.mod_lt a1 h2t_pos; rw [← h, Nat.zero_mul, Nat.zero_add] at hsp; omega
  have hQ12 : a1 / 2 ^ t ≤ a2 / 2 ^ t := Nat.div_le_div_right h12
  unfold F3 F2; dsimp only
  rw [sumRange_zero_tail ha0_n _ (fun w0 hw0 _ => by
    have hz : ∀ m (f : Nat → Nat), (∀ i, i < m → f i = 0) → sumRange m f = 0 := fun m f hf => by
      rw [sumRange_congr m f (fun _ => 0) hf, sumRange_const, Nat.mul_zero]
    exact hz _ _ fun w1 _ => hz _ _ fun w2 _ => by simp [ind, Nat.not_lt.mpr hw0])]
  have split2 : ∀ (G : Nat → Nat → Nat),
      (sumRange (2 ^ n) fun w1 => sumRange (2 ^ n) fun w2 => G w1 w2) =
      (sumRange (2 ^ (n - t)) fun q1 => sumRange (2 ^ (n - t)) fun q2 =>
        sumRange (2 ^ t) fun r1 => sumRange (2 ^ t) fun r2 => G (q1 * 2 ^ t + r1) (q2 * 2 ^ t + r2)) := by
    intro G
    rw [hpow, sumRange_mul (2 ^ (n - t)) (2 ^ t)]
    apply sumRange_congr; intro q1 _
    rw [sumRange_swap (2 ^ t) (2 ^ (n - t) * 2 ^ t), sumRange_mul (2 ^ (n - t)) (2 ^ t)]
    apply sumRange_congr; intro q2 _
    exact sumRange_swap (2 ^ t) (2 ^ t) _
  have hslice : ∀ w0, w0 < a0 →
      (sumRange (2 ^ n) fun w1 => sumRange (2 ^ n) fun w2 =>
        ind (decide (w0 < a0 ∧ w1 < a1 ∧ w2 < a2 ∧ (w0 ^^^ w1 ^^^ w2) < a2))) =
      (sumRange (2 ^ n) fun w1 => sumRange (2 ^ n) fun w2 =>
        ind (decide (w1 < a1 ∧ w2 < a2 ∧ (w1 ^^^ w2) < a2))) := by
    intro w0 hw0
    have hw0t : w0 < 2 ^ t := Nat.lt_of_lt_of_le hw0 ha0
    rw [split2, split2]
    apply sumRange_congr; intro q1 _
    apply sumRange_congr; intro q2 _
    by_cases hbound : q1 ≤ a1 / 2 ^ t ∧ q2 ≤ a2 / 2 ^ t
    · rcases hbound with ⟨hq1, hq2⟩
      by_cases f1 : q1 < a1 / 2 ^ t
      · rw [← sumRange_xor_shift t w0 hw0t]
        apply sumRange_congr; intro r1 hr1
        apply sumRange_congr; intro r2 hr2
        have hr1' : r1 ^^^ w0 < 2 ^ t := xor_lt_pow2 hr1 hw0t
        have hlt1a : q1 * 2 ^ t + (r1 ^^^ w0) < a1 := (lt_div_pow2_iff hr1').mpr (Or.inl f1)
        have hlt1b : q1 * 2 ^ t + r1 < a1 := (lt_div_pow2_iff hr1).mpr (Or.inl f1)
        have hxor : w0 ^^^ (q1 * 2 ^ t + (r1 ^^^ w0)) ^^^ (q2 * 2 ^ t + r2) =
            (q1 * 2 ^ t + r1) ^^^ (q2 * 2 ^ t + r2) := by
          have s0 : w0 ^^^ (q1 * 2 ^ t + (r1 ^^^ w0)) = q1 * 2 ^ t + (w0 ^^^ (r1 ^^^ w0)) := by
            simpa using xor_mul_pow2_add t 0 q1 hw0t hr1'
          rw [s0, Nat.xor_comm w0 (r1 ^^^ w0), xor_cancel_right]
        simp [ind, hw0, hlt1a, hlt1b, hxor]
      · by_cases f2 : q2 < a2 / 2 ^ t
        · apply sumRange_congr; intro r1 hr1
          rw [← sumRange_xor_shift t w0 hw0t]
          apply sumRange_congr; intro r2 hr2
          have hr2' : r2 ^^^ w0 < 2 ^ t := xor_lt_pow2 hr2 hw0t
          have hlt2a : q2 * 2 ^ t + (r2 ^^^ w0) < a2 := (lt_div_pow2_iff hr2').mpr (Or.inl f2)
          have hlt2b : q2 * 2 ^ t + r2 < a2 := (lt_div_pow2_iff hr2).mpr (Or.inl f2)
          have hxor : w0 ^^^ (q1 * 2 ^ t + r1) ^^^ (q2 * 2 ^ t + (r2 ^^^ w0)) =
              (q1 * 2 ^ t + r1) ^^^ (q2 * 2 ^ t + r2) := by
            have s0 : w0 ^^^ (q1 * 2 ^ t + r1) = q1 * 2 ^ t + (w0 ^^^ r1) := by
              simpa using xor_mul_pow2_add t 0 q1 hw0t hr1
            rw [s0, xor_mul_pow2_add t q1 q2 (xor_lt_pow2 hw0t hr1) hr2',
                xor_mul_pow2_add t q1 q2 hr1 hr2]
            congr 1
            rw [Nat.xor_assoc w0 r1 (r2 ^^^ w0), Nat.xor_comm w0 (r1 ^^^ (r2 ^^^ w0)),
                Nat.xor_assoc r1 (r2 ^^^ w0) w0, xor_cancel_right]
          simp [ind, hw0, hlt2a, hlt2b, hxor]
        · have eq1 : q1 = a1 / 2 ^ t := by omega
          have eq2 : q2 = a2 / 2 ^ t := by omega
          have hne : q1 ^^^ q2 ≠ a2 / 2 ^ t := by
            rw [eq1, eq2]; intro h; have := xor_eq_right_zero h; omega
          apply sumRange_congr; intro r1 hr1
          apply sumRange_congr; intro r2 hr2
          have e1 : w0 ^^^ (q1 * 2 ^ t + r1) ^^^ (q2 * 2 ^ t + r2) =
              (q1 ^^^ q2) * 2 ^ t + (w0 ^^^ r1 ^^^ r2) := by
            have hz : w0 = 0 * 2 ^ t + w0 := by simp
            conv => lhs; rw [hz]
            rw [xor_mul_pow2_add t 0 q1 hw0t hr1, Nat.zero_xor,
                xor_mul_pow2_add t q1 q2 (xor_lt_pow2 hw0t hr1) hr2]
          have e2 : (q1 * 2 ^ t + r1) ^^^ (q2 * 2 ^ t + r2) = (q1 ^^^ q2) * 2 ^ t + (r1 ^^^ r2) :=
            xor_mul_pow2_add t q1 q2 hr1 hr2
          have hiff := lt_of_div_ne (xor_lt_pow2 (xor_lt_pow2 hw0t hr1) hr2) (xor_lt_pow2 hr1 hr2) hne
          rw [e1, e2]; simp [ind, hw0, hiff]
    · apply sumRange_congr; intro r1 hr1
      apply sumRange_congr; intro r2 hr2
      have hbad : ¬ (q1 * 2 ^ t + r1 < a1 ∧ q2 * 2 ^ t + r2 < a2) := by
        rintro ⟨h1, h2⟩
        have b1 := (lt_div_pow2_iff hr1).mp h1
        have b2 := (lt_div_pow2_iff hr2).mp h2
        omega
      have hbad1 : ¬ (w0 < a0 ∧ q1 * 2 ^ t + r1 < a1 ∧ q2 * 2 ^ t + r2 < a2 ∧
          (w0 ^^^ (q1 * 2 ^ t + r1) ^^^ (q2 * 2 ^ t + r2)) < a2) := fun h => hbad ⟨h.2.1, h.2.2.1⟩
      have hbad2 : ¬ (q1 * 2 ^ t + r1 < a1 ∧ q2 * 2 ^ t + r2 < a2 ∧
          ((q1 * 2 ^ t + r1) ^^^ (q2 * 2 ^ t + r2)) < a2) := fun h => hbad ⟨h.1, h.2.1⟩
      simp [ind, hbad1, hbad2]
  rw [sumRange_congr a0 _ _ hslice, sumRange_const]

/-- **EXACT ZERO-LOSS j = 1 DECOUPLING FOR F4:**
    Whenever 0 ≤ 2^t ≤ a1 ≤ a2 ≤ a3 ≤ 2^n, F4 n a0 a1 a2 a3 = a0 * F123 n a1 a2 a3 IDENTICALLY! -/
public theorem F4_exact_decouple_j1 {n t a0 a1 a2 a3 : Nat}
    (ha0 : a0 ≤ 2 ^ t) (ha1 : 2 ^ t ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (_h3n : a3 ≤ 2 ^ n) (htn : t ≤ n) :
    F4 n a0 a1 a2 a3 = a0 * F123 n a1 a2 a3 := by
  have h2t_pos : 0 < 2 ^ t := Nat.two_pow_pos t
  have ha0_n : a0 ≤ 2 ^ n := Nat.le_trans ha0 (Nat.pow_le_pow_right (by decide) htn)
  have hpow : 2 ^ n = 2 ^ (n - t) * 2 ^ t := by rw [← Nat.pow_add, Nat.sub_add_cancel htn]
  have hQ1 : 1 ≤ a1 / 2 ^ t := by
    match Nat.eq_or_lt_of_le (Nat.zero_le (a1 / 2 ^ t)) with
    | Or.inr h => exact h
    | Or.inl h =>
      have hsp : a1 = (a1 / 2 ^ t) * 2 ^ t + a1 % 2 ^ t := by rw [Nat.mul_comm]; exact (Nat.div_add_mod a1 (2 ^ t)).symm
      have hrem := Nat.mod_lt a1 h2t_pos; rw [← h, Nat.zero_mul, Nat.zero_add] at hsp; omega
  have hQ12 : a1 / 2 ^ t ≤ a2 / 2 ^ t := Nat.div_le_div_right h12
  have hQ23 : a2 / 2 ^ t ≤ a3 / 2 ^ t := Nat.div_le_div_right h23
  unfold F4 F123; dsimp only
  rw [sumRange_zero_tail ha0_n _ (fun w0 hw0 _ => by
    have hz : ∀ m (f : Nat → Nat), (∀ i, i < m → f i = 0) → sumRange m f = 0 := fun m f hf => by
      rw [sumRange_congr m f (fun _ => 0) hf, sumRange_const, Nat.mul_zero]
    exact hz _ _ fun w1 _ => hz _ _ fun w2 _ => hz _ _ fun w3 _ => by simp [ind, Nat.not_lt.mpr hw0])]
  have split3 : ∀ (G : Nat → Nat → Nat → Nat),
      (sumRange (2 ^ n) fun w1 => sumRange (2 ^ n) fun w2 => sumRange (2 ^ n) fun w3 => G w1 w2 w3) =
      (sumRange (2 ^ (n - t)) fun q1 => sumRange (2 ^ (n - t)) fun q2 => sumRange (2 ^ (n - t)) fun q3 =>
        sumRange (2 ^ t) fun r1 => sumRange (2 ^ t) fun r2 => sumRange (2 ^ t) fun r3 =>
          G (q1 * 2 ^ t + r1) (q2 * 2 ^ t + r2) (q3 * 2 ^ t + r3)) := by
    intro G
    rw [hpow, sumRange_mul (2 ^ (n - t)) (2 ^ t)]
    apply sumRange_congr; intro q1 _
    rw [sumRange_swap (2 ^ t) (2 ^ (n - t) * 2 ^ t), sumRange_mul (2 ^ (n - t)) (2 ^ t)]
    apply sumRange_congr; intro q2 _
    have hstep : ∀ q2_idx,
        (sumRange (2 ^ t) fun r2 => sumRange (2 ^ t) fun r1 => sumRange (2 ^ (n - t) * 2 ^ t) fun w3 =>
          G (q1 * 2 ^ t + r1) (q2_idx * 2 ^ t + r2) w3) =
        (sumRange (2 ^ (n - t)) fun q3 => sumRange (2 ^ t) fun r1 => sumRange (2 ^ t) fun r2 => sumRange (2 ^ t) fun r3 =>
          G (q1 * 2 ^ t + r1) (q2_idx * 2 ^ t + r2) (q3 * 2 ^ t + r3)) := by
      intro q2_idx
      rw [sumRange_swap (2 ^ t) (2 ^ t)]
      have h1 : ∀ r1, (sumRange (2 ^ t) fun r2 => sumRange (2 ^ (n - t) * 2 ^ t) fun w3 =>
          G (q1 * 2 ^ t + r1) (q2_idx * 2 ^ t + r2) w3) =
          (sumRange (2 ^ (n - t)) fun q3 => sumRange (2 ^ t) fun r2 => sumRange (2 ^ t) fun r3 =>
            G (q1 * 2 ^ t + r1) (q2_idx * 2 ^ t + r2) (q3 * 2 ^ t + r3)) := by
        intro r1
        rw [sumRange_swap (2 ^ t) (2 ^ (n - t) * 2 ^ t), sumRange_mul (2 ^ (n - t)) (2 ^ t)]
        apply sumRange_congr; intro q3 _
        exact sumRange_swap (2 ^ t) (2 ^ t) _
      rw [sumRange_congr (2 ^ t) _ _ (fun r1 _ => h1 r1)]
      exact sumRange_swap (2 ^ t) (2 ^ (n - t)) _
    exact hstep q2
  have hslice : ∀ w0, w0 < a0 →
      (sumRange (2 ^ n) fun w1 => sumRange (2 ^ n) fun w2 => sumRange (2 ^ n) fun w3 =>
        ind (decide (w0 < a0 ∧ w1 < a1 ∧ w2 < a2 ∧ w3 < a3 ∧
          (w0 ^^^ w1 ^^^ w2) < a2 ∧ (w0 ^^^ w1 ^^^ w3) < a3 ∧
          (w0 ^^^ w2 ^^^ w3) < a3 ∧ (w1 ^^^ w2 ^^^ w3) < a3))) =
      (sumRange (2 ^ n) fun w1 => sumRange (2 ^ n) fun w2 => sumRange (2 ^ n) fun w3 =>
        ind (decide (w1 < a1 ∧ w2 < a2 ∧ w3 < a3 ∧
          (w1 ^^^ w2) < a2 ∧ (w1 ^^^ w3) < a3 ∧ (w2 ^^^ w3) < a3 ∧
          (w1 ^^^ w2 ^^^ w3) < a3))) := by
    intro w0 hw0
    have hw0t : w0 < 2 ^ t := Nat.lt_of_lt_of_le hw0 ha0
    rw [split3, split3]
    apply sumRange_congr; intro q1 _
    apply sumRange_congr; intro q2 _
    apply sumRange_congr; intro q3 _
    by_cases hbound : q1 ≤ a1 / 2 ^ t ∧ q2 ≤ a2 / 2 ^ t ∧ q3 ≤ a3 / 2 ^ t
    · rcases hbound with ⟨hq1, hq2, hq3⟩
      obtain ⟨e1, e2, e3, he1, he2, he3, hc1, hc2, hc3, hc4⟩ :=
        exists_xor_choice hQ1 hQ12 hQ23 hq1 hq2 hq3
      let d1 : Nat := if e1 then w0 else 0
      let d2 : Nat := if e2 then w0 else 0
      let d3 : Nat := if e3 then w0 else 0
      have hd1 : d1 < 2 ^ t := by dsimp [d1]; split; exact hw0t; exact h2t_pos
      have hd2 : d2 < 2 ^ t := by dsimp [d2]; split; exact hw0t; exact h2t_pos
      have hd3 : d3 < 2 ^ t := by dsimp [d3]; split; exact hw0t; exact h2t_pos
      rw [← sumRange_xor_shift t d1 hd1]
      apply sumRange_congr; intro r1 hr1
      rw [← sumRange_xor_shift t d2 hd2]
      apply sumRange_congr; intro r2 hr2
      rw [← sumRange_xor_shift t d3 hd3]
      apply sumRange_congr; intro r3 hr3
      have hr1' : r1 ^^^ d1 < 2 ^ t := xor_lt_pow2 hr1 hd1
      have hr2' : r2 ^^^ d2 < 2 ^ t := xor_lt_pow2 hr2 hd2
      have hr3' : r3 ^^^ d3 < 2 ^ t := xor_lt_pow2 hr3 hd3
      have p1 : (q1 * 2 ^ t + (r1 ^^^ d1) < a1) ↔ (q1 * 2 ^ t + r1 < a1) := by
        cases h : e1
        · dsimp [d1]; rw [h]; simp
        · exact ⟨fun _ => (lt_div_pow2_iff hr1).mpr (Or.inl (he1 h)),
                 fun _ => (lt_div_pow2_iff hr1').mpr (Or.inl (he1 h))⟩
      have p2 : (q2 * 2 ^ t + (r2 ^^^ d2) < a2) ↔ (q2 * 2 ^ t + r2 < a2) := by
        cases h : e2
        · dsimp [d2]; rw [h]; simp
        · exact ⟨fun _ => (lt_div_pow2_iff hr2).mpr (Or.inl (he2 h)),
                 fun _ => (lt_div_pow2_iff hr2').mpr (Or.inl (he2 h))⟩
      have p3 : (q3 * 2 ^ t + (r3 ^^^ d3) < a3) ↔ (q3 * 2 ^ t + r3 < a3) := by
        cases h : e3
        · dsimp [d3]; rw [h]; simp
        · exact ⟨fun _ => (lt_div_pow2_iff hr3).mpr (Or.inl (he3 h)),
                 fun _ => (lt_div_pow2_iff hr3').mpr (Or.inl (he3 h))⟩
      have mkPair : ∀ qa qb ra rb : Nat, ra < 2 ^ t → rb < 2 ^ t →
          w0 ^^^ (qa * 2 ^ t + ra) ^^^ (qb * 2 ^ t + rb) = (qa ^^^ qb) * 2 ^ t + (w0 ^^^ ra ^^^ rb) := by
        intro qa qb ra rb hra hrb
        have hz : w0 = 0 * 2 ^ t + w0 := by simp
        conv => lhs; rw [hz]
        rw [xor_mul_pow2_add t 0 qa hw0t hra, Nat.zero_xor,
            xor_mul_pow2_add t qa qb (xor_lt_pow2 hw0t hra) hrb]
      have p12 : (w0 ^^^ (q1 * 2 ^ t + (r1 ^^^ d1)) ^^^ (q2 * 2 ^ t + (r2 ^^^ d2)) < a2) ↔
          ((q1 * 2 ^ t + r1) ^^^ (q2 * 2 ^ t + r2) < a2) := by
        rw [mkPair q1 q2 (r1 ^^^ d1) (r2 ^^^ d2) hr1' hr2', xor_mul_pow2_add t q1 q2 hr1 hr2]
        by_cases hq : q1 ^^^ q2 = a2 / 2 ^ t
        · have hx : xor e1 e2 = true := hc1 hq
          have hr : w0 ^^^ (r1 ^^^ d1) ^^^ (r2 ^^^ d2) = r1 ^^^ r2 := by
            rw [Nat.xor_assoc w0 (r1 ^^^ d1) (r2 ^^^ d2), xor_shift_pair e1 e2 w0 r1 r2, hx]
            simp only [↓reduceIte, Nat.xor_assoc, xor_cancel_left]
          rw [hr]
        · exact lt_of_div_ne (xor_lt_pow2 (xor_lt_pow2 hw0t hr1') hr2') (xor_lt_pow2 hr1 hr2) hq
      have p13 : (w0 ^^^ (q1 * 2 ^ t + (r1 ^^^ d1)) ^^^ (q3 * 2 ^ t + (r3 ^^^ d3)) < a3) ↔
          ((q1 * 2 ^ t + r1) ^^^ (q3 * 2 ^ t + r3) < a3) := by
        rw [mkPair q1 q3 (r1 ^^^ d1) (r3 ^^^ d3) hr1' hr3', xor_mul_pow2_add t q1 q3 hr1 hr3]
        by_cases hq : q1 ^^^ q3 = a3 / 2 ^ t
        · have hx : xor e1 e3 = true := hc2 hq
          have hr : w0 ^^^ (r1 ^^^ d1) ^^^ (r3 ^^^ d3) = r1 ^^^ r3 := by
            rw [Nat.xor_assoc w0 (r1 ^^^ d1) (r3 ^^^ d3), xor_shift_pair e1 e3 w0 r1 r3, hx]
            simp only [↓reduceIte, Nat.xor_assoc, xor_cancel_left]
          rw [hr]
        · exact lt_of_div_ne (xor_lt_pow2 (xor_lt_pow2 hw0t hr1') hr3') (xor_lt_pow2 hr1 hr3) hq
      have p23 : (w0 ^^^ (q2 * 2 ^ t + (r2 ^^^ d2)) ^^^ (q3 * 2 ^ t + (r3 ^^^ d3)) < a3) ↔
          ((q2 * 2 ^ t + r2) ^^^ (q3 * 2 ^ t + r3) < a3) := by
        rw [mkPair q2 q3 (r2 ^^^ d2) (r3 ^^^ d3) hr2' hr3', xor_mul_pow2_add t q2 q3 hr2 hr3]
        by_cases hq : q2 ^^^ q3 = a3 / 2 ^ t
        · have hx : xor e2 e3 = true := hc3 hq
          have hr : w0 ^^^ (r2 ^^^ d2) ^^^ (r3 ^^^ d3) = r2 ^^^ r3 := by
            rw [Nat.xor_assoc w0 (r2 ^^^ d2) (r3 ^^^ d3), xor_shift_pair e2 e3 w0 r2 r3, hx]
            simp only [↓reduceIte, Nat.xor_assoc, xor_cancel_left]
          rw [hr]
        · exact lt_of_div_ne (xor_lt_pow2 (xor_lt_pow2 hw0t hr2') hr3') (xor_lt_pow2 hr2 hr3) hq
      have p123 : ((q1 * 2 ^ t + (r1 ^^^ d1)) ^^^ (q2 * 2 ^ t + (r2 ^^^ d2)) ^^^ (q3 * 2 ^ t + (r3 ^^^ d3)) < a3) ↔
          ((q1 * 2 ^ t + r1) ^^^ (q2 * 2 ^ t + r2) ^^^ (q3 * 2 ^ t + r3) < a3) := by
        rw [xor_mul_pow2_add t q1 q2 hr1' hr2', xor_mul_pow2_add t (q1 ^^^ q2) q3 (xor_lt_pow2 hr1' hr2') hr3',
            xor_mul_pow2_add t q1 q2 hr1 hr2, xor_mul_pow2_add t (q1 ^^^ q2) q3 (xor_lt_pow2 hr1 hr2) hr3]
        by_cases hq : q1 ^^^ q2 ^^^ q3 = a3 / 2 ^ t
        · have hx : xor (xor e1 e2) e3 = false := hc4 hq
          have hr : (r1 ^^^ d1) ^^^ (r2 ^^^ d2) ^^^ (r3 ^^^ d3) = r1 ^^^ r2 ^^^ r3 := by
            rw [xor_shift_triple e1 e2 e3 w0 r1 r2 r3, hx]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_xor]
          rw [hr]
        · exact lt_of_div_ne (xor_lt_pow2 (xor_lt_pow2 hr1' hr2') hr3') (xor_lt_pow2 (xor_lt_pow2 hr1 hr2) hr3) hq
      simp only [ind, hw0, p1, p2, p3, p12, p13, p23, p123, true_and]
    · apply sumRange_congr; intro r1 hr1
      apply sumRange_congr; intro r2 hr2
      apply sumRange_congr; intro r3 hr3
      have hbad : ¬ (q1 * 2 ^ t + r1 < a1 ∧ q2 * 2 ^ t + r2 < a2 ∧ q3 * 2 ^ t + r3 < a3) := by
        rintro ⟨h1, h2, h3⟩
        have b1 := (lt_div_pow2_iff hr1).mp h1
        have b2 := (lt_div_pow2_iff hr2).mp h2
        have b3 := (lt_div_pow2_iff hr3).mp h3
        omega
      have hbad1 : ¬ (w0 < a0 ∧ q1 * 2 ^ t + r1 < a1 ∧ q2 * 2 ^ t + r2 < a2 ∧ q3 * 2 ^ t + r3 < a3 ∧
          (w0 ^^^ (q1 * 2 ^ t + r1) ^^^ (q2 * 2 ^ t + r2)) < a2 ∧
          (w0 ^^^ (q1 * 2 ^ t + r1) ^^^ (q3 * 2 ^ t + r3)) < a3 ∧
          (w0 ^^^ (q2 * 2 ^ t + r2) ^^^ (q3 * 2 ^ t + r3)) < a3 ∧
          ((q1 * 2 ^ t + r1) ^^^ (q2 * 2 ^ t + r2) ^^^ (q3 * 2 ^ t + r3)) < a3) :=
        fun h => hbad ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
      have hbad2 : ¬ (q1 * 2 ^ t + r1 < a1 ∧ q2 * 2 ^ t + r2 < a2 ∧ q3 * 2 ^ t + r3 < a3 ∧
          ((q1 * 2 ^ t + r1) ^^^ (q2 * 2 ^ t + r2)) < a2 ∧
          ((q1 * 2 ^ t + r1) ^^^ (q3 * 2 ^ t + r3)) < a3 ∧
          ((q2 * 2 ^ t + r2) ^^^ (q3 * 2 ^ t + r3)) < a3 ∧
          ((q1 * 2 ^ t + r1) ^^^ (q2 * 2 ^ t + r2) ^^^ (q3 * 2 ^ t + r3)) < a3) :=
        fun h => hbad ⟨h.1, h.2.1, h.2.2.1⟩
      simp [ind, hbad1, hbad2]
  rw [sumRange_congr a0 _ _ hslice, sumRange_const]

end NonlocalMagic.Pillar1
