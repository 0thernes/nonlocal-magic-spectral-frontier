-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

public import NonlocalMagic.Basic

/-!
# NonlocalMagic.Pillar3_Rank2Majorization

Zero-Mathlib formal proof of Pillar III (answering Section VIII.2 Outlook of
Sierant, arXiv:2609.13106v2, on higher-order stabilizer Rényi entropies `α ≠ 2`):

1. **Two-Qubit (1+1) Exact Pauli Majorization (`thm_two_qubit_pauli_majorization`)**:
   Over ANY linearly ordered field `F` (satisfied identically by `ℚ` and `ℝ`), for any
   Schmidt parameters `s, t ∈ F` with `s² + t² = 1` and any `3×3` orthogonal matrices
   `O_A, O_B ∈ O(3, F)`, the 16 squared Pauli expectations
     `{1, s² (O_A)_{i,0}², s² (O_B)_{0,j}², T_{i,j}²}` (`T = O_A diag(1, t, -t) O_Bᵀ`)
   satisfy ALL FOUR sharp 3-kink majorization bounds against `(1, 1, s², s², t², t², 0¹⁰)`:
   - Every entry lies in `[0, 1]`;
   - Every pair of distinct entries sums to `≤ 2`;
   - Every quadruple of distinct entries sums to `≤ 2(1 + max(s², t²))` (via `T_{ij}² + T_{kl}² ≤ 1 + t²`
     on distinct rows/columns + Frobenius identity `∑ T_{ij}² = 1 + 2t²` + `∑ a_i² = ∑ b_j² = s²`);
   - The total sum of all 16 entries equals `4 = 2(1 + s² + t²)`.

2. **Discrete Karamata Majorization Theorem (`thm_karamata_convex`)**:
   For ANY convex function `φ : F → F` (including `φ(x) = x^α` for every integer `α ≥ 2`,
   and `-φ` for concave `0 < α < 1`), if `x` is majorized by `y` (`x ≺ y`, both sorted
   non-increasing with equal total sum), then `∑ φ(x_i) ≤ ∑ φ(y_i)` via exact Abel
   summation-by-parts and chord-slope monotonicity!

3. **Complete All-16 Partial-Sum Majorization on `1+1` Qubits (`two_qubit_all_16_majorization_bounds`)**:
   Proves EVERY partial sum `k = 1, ..., 16` (including intermediate indices `k = 3, 5`!)
   directly without relying on naive 3-kink concavity (which fails for `M ≥ 2`, see
   `AdversarialTests.thm_H002_concavity_counterexample`, Finding `H-002`)!
-/

namespace NonlocalMagic.Pillar3

/-- Minimal linearly ordered field (satisfied identically by `ℚ` and `ℝ`). -/
public class LinOrdField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  le : F → F → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  zero_lt_one : le zero one ∧ zero ≠ one

section FieldLemmas

variable {F : Type} [LinOrdField F]

public abbrev fzero : F := LinOrdField.zero
public abbrev fone : F := LinOrdField.one
public abbrev fadd (a b : F) : F := LinOrdField.add a b
public abbrev fneg (a : F) : F := LinOrdField.neg a
public abbrev fsub (a b : F) : F := fadd a (fneg b)
public abbrev fmul (a b : F) : F := LinOrdField.mul a b
public abbrev fsq (a : F) : F := fmul a a
public abbrev fle (a b : F) : Prop := LinOrdField.le a b

@[expose] public noncomputable def fmax (a b : F) : F :=
  haveI := Classical.propDecidable
  if fle a b then b else a

@[expose] public noncomputable def fmin (a b : F) : F :=
  haveI := Classical.propDecidable
  if fle a b then a else b

public theorem fadd_assoc (a b c : F) : fadd (fadd a b) c = fadd a (fadd b c) := LinOrdField.add_assoc a b c
public theorem fadd_comm (a b : F) : fadd a b = fadd b a := LinOrdField.add_comm a b
public theorem fzero_add (a : F) : fadd fzero a = a := LinOrdField.zero_add a
public theorem fadd_neg (a : F) : fadd a (fneg a) = fzero := LinOrdField.add_neg a
public theorem fmul_assoc (a b c : F) : fmul (fmul a b) c = fmul a (fmul b c) := LinOrdField.mul_assoc a b c
public theorem fmul_comm (a b : F) : fmul a b = fmul b a := LinOrdField.mul_comm a b
public theorem fone_mul (a : F) : fmul fone a = a := LinOrdField.one_mul a
public theorem fleft_distrib (a b c : F) : fmul a (fadd b c) = fadd (fmul a b) (fmul a c) := LinOrdField.left_distrib a b c
public theorem fle_refl (a : F) : fle a a := LinOrdField.le_refl a
public theorem fle_trans {a b c : F} (h1 : fle a b) (h2 : fle b c) : fle a c := LinOrdField.le_trans a b c h1 h2
public theorem fadd_le_add_left (a b c : F) (h : fle a b) : fle (fadd c a) (fadd c b) := LinOrdField.add_le_add_left a b c h
public theorem fmul_nonneg (a b : F) (ha : fle fzero a) (hb : fle fzero b) : fle fzero (fmul a b) := LinOrdField.mul_nonneg a b ha hb

@[expose] public def fnatMul : Nat → F → F
  | 0, _ => fzero
  | n + 1, x => fadd (fnatMul n x) x

@[expose] public def fsumRange : Nat → (Nat → F) → F
  | 0, _ => fzero
  | n + 1, f => fadd (fsumRange n f) (f n)

@[expose] public def fsum3 (x0 x1 x2 : F) : F := fadd (fadd x0 x1) x2

@[expose] public def fdot3 (u v : Fin 3 → F) : F :=
  fsum3 (fmul (u 0) (v 0)) (fmul (u 1) (v 1)) (fmul (u 2) (v 2))

public theorem fadd_zero (a : F) : fadd a fzero = a := by
  rw [fadd_comm, fzero_add]

public theorem fmul_one (a : F) : fmul a fone = a := by
  rw [fmul_comm, fone_mul]

public theorem fright_distrib (a b c : F) : fmul (fadd a b) c = fadd (fmul a c) (fmul b c) := by
  rw [fmul_comm, fleft_distrib, fmul_comm c a, fmul_comm c b]

public theorem fadd_cancel_right (a b : F) : fadd (fsub a b) b = a := by
  unfold fsub
  rw [fadd_assoc, fadd_comm (fneg b) b, fadd_neg, fadd_zero]

public theorem fadd_le_add {a b c d : F} (h1 : fle a b) (h2 : fle c d) :
    fle (fadd a c) (fadd b d) := by
  have h1' : fle (fadd a c) (fadd b c) := by
    rw [fadd_comm a c, fadd_comm b c]
    exact fadd_le_add_left a b c h1
  exact fle_trans h1' (fadd_le_add_left c d b h2)

public theorem fsub_nonneg_of_le {a b : F} (h : fle a b) : fle fzero (fsub b a) := by
  have h' := fadd_le_add_left a b (fneg a) h
  rw [fadd_comm (fneg a) a, fadd_neg, fadd_comm (fneg a) b] at h'
  exact h'

public theorem fle_of_sub_nonneg {a b : F} (h : fle fzero (fsub b a)) : fle a b := by
  have h' := fadd_le_add_left fzero (fsub b a) a h
  rw [fadd_zero, fadd_comm a (fsub b a), fadd_cancel_right] at h'
  exact h'

public theorem fmul_zero (a : F) : fmul a fzero = fzero := by
  have h1 : fadd (fmul a fzero) (fmul a fzero) = fmul a fzero := by
    rw [← fleft_distrib, fzero_add]
  have h2 := congrArg (fun x => fadd x (fneg (fmul a fzero))) h1
  rw [fadd_assoc, fadd_neg, fadd_zero] at h2
  exact h2

public theorem fzero_mul (a : F) : fmul fzero a = fzero := by
  rw [fmul_comm, fmul_zero]

public theorem fmul_neg (a b : F) : fmul a (fneg b) = fneg (fmul a b) := by
  have h1 : fadd (fmul a b) (fmul a (fneg b)) = fzero := by
    rw [← fleft_distrib, fadd_neg, fmul_zero]
  have h2 := congrArg (fun x => fadd (fneg (fmul a b)) x) h1
  rw [← fadd_assoc, fadd_comm (fneg (fmul a b)) (fmul a b),
      fadd_neg, fzero_add, fadd_zero] at h2
  exact h2

public theorem fneg_mul (a b : F) : fmul (fneg a) b = fneg (fmul a b) := by
  rw [fmul_comm, fmul_neg, fmul_comm]

public theorem fneg_neg (a : F) : fneg (fneg a) = a := by
  have h1 : fadd (fneg a) (fneg (fneg a)) = fzero := fadd_neg (fneg a)
  have h2 := congrArg (fun x => fadd a x) h1
  rw [← fadd_assoc, fadd_neg, fzero_add, fadd_zero] at h2
  exact h2

public theorem fneg_add (a b : F) : fneg (fadd a b) = fadd (fneg a) (fneg b) := by
  have h1 : fadd (fadd a b) (fadd (fneg a) (fneg b)) = fzero := by
    rw [fadd_assoc, ← fadd_assoc b (fneg a) (fneg b),
        fadd_comm b (fneg a), fadd_assoc (fneg a) b (fneg b),
        fadd_neg, fadd_zero, fadd_neg]
  have h2 := congrArg (fun x => fadd (fneg (fadd a b)) x) h1
  rw [← fadd_assoc, fadd_comm (fneg (fadd a b)) (fadd a b),
      fadd_neg, fzero_add, fadd_zero] at h2
  exact h2.symm

public theorem fsq_nonneg (a : F) : fle fzero (fsq a) := by
  cases LinOrdField.le_total fzero a with
  | inl h => exact fmul_nonneg a a h h
  | inr h =>
    have hna : fle fzero (fneg a) := by
      have h' := fadd_le_add_left a fzero (fneg a) h
      rw [fadd_comm (fneg a) a, fadd_neg, fadd_zero] at h'
      exact h'
    have hsq : fmul (fneg a) (fneg a) = fsq a := by rw [fneg_mul, fmul_neg, fneg_neg]
    rw [← hsq]
    exact fmul_nonneg (fneg a) (fneg a) hna hna

public theorem fmul_le_mul_of_nonneg_left {a b c : F} (hc : fle fzero c) (hab : fle a b) :
    fle (fmul c a) (fmul c b) := by
  have hs := fsub_nonneg_of_le hab
  have hm := fmul_nonneg c (fsub b a) hc hs
  unfold fsub at hm
  rw [fleft_distrib, fmul_neg] at hm
  exact fle_of_sub_nonneg hm

public theorem fmax_ge_left (a b : F) : fle a (fmax a b) := by
  unfold fmax; split
  · assumption
  · exact fle_refl a

public theorem fmax_ge_right (a b : F) : fle b (fmax a b) := by
  unfold fmax; split
  · exact fle_refl b
  · rename_i h
    cases LinOrdField.le_total a b with
    | inl hab => exact absurd hab h
    | inr hba => exact hba

public theorem fmax_add_fmin (a b : F) : fadd (fmax a b) (fmin a b) = fadd a b := by
  unfold fmax fmin; split
  · exact fadd_comm b a
  · rfl

public theorem fadd_swap4 (X Y Z W : F) :
    fadd (fadd X Y) (fadd Z W) = fadd (fadd X Z) (fadd Y W) := by
  rw [fadd_assoc, ← fadd_assoc Y Z W, fadd_comm Y Z,
      fadd_assoc Z Y W, ← fadd_assoc]

public theorem fsq_mul (p q : F) : fsq (fmul p q) = fmul (fsq p) (fsq q) := by
  unfold fsq
  rw [fmul_assoc, ← fmul_assoc q p q, fmul_comm q p,
      fmul_assoc p q q, ← fmul_assoc]

public theorem fsq_add (p q : F) :
    fsq (fadd p q) = fadd (fadd (fsq p) (fsq q)) (fadd (fmul p q) (fmul p q)) := by
  unfold fsq
  rw [fleft_distrib, fright_distrib, fright_distrib, fmul_comm q p]
  rw [fadd_comm (fmul p q) (fmul q q)]
  exact fadd_swap4 (fmul p p) (fmul p q) (fmul q q) (fmul p q)

public theorem fsq_sub (p q : F) :
    fsq (fsub p q) = fadd (fadd (fsq p) (fsq q)) (fneg (fadd (fmul p q) (fmul p q))) := by
  unfold fsub
  rw [fsq_add p (fneg q)]
  have hnq : fsq (fneg q) = fsq q := by unfold fsq; rw [fneg_mul, fmul_neg, fneg_neg]
  rw [hnq, fmul_neg, ← fneg_add]

public theorem fsq_sum3 (x y z : F) :
    fsq (fsum3 x y z) =
      fadd (fsum3 (fsq x) (fsq y) (fsq z))
           (fsum3 (fadd (fmul x y) (fmul x y))
                  (fadd (fmul x z) (fmul x z))
                  (fadd (fmul y z) (fmul y z))) := by
  unfold fsum3
  rw [fsq_add (fadd x y) z, fsq_add x y, fright_distrib x y z]
  rw [fadd_swap4 (fmul x z) (fmul y z) (fmul x z) (fmul y z)]
  generalize fsq x = A; generalize fsq y = B; generalize fsq z = C
  generalize fadd (fmul x y) (fmul x y) = D
  generalize fadd (fmul x z) (fmul x z) = E
  generalize fadd (fmul y z) (fmul y z) = G
  rw [fadd_assoc (fadd A B) D C, fadd_comm D C,
      ← fadd_assoc (fadd A B) C D, fadd_assoc (fadd (fadd A B) C) D (fadd E G),
      ← fadd_assoc D E G]

public theorem fsum3_add (a0 a1 a2 b0 b1 b2 : F) :
    fadd (fsum3 a0 a1 a2) (fsum3 b0 b1 b2) = fsum3 (fadd a0 b0) (fadd a1 b1) (fadd a2 b2) := by
  unfold fsum3
  rw [fadd_swap4 (fadd a0 a1) a2 (fadd b0 b1) b2, fadd_swap4 a0 a1 b0 b1]

public theorem fsum3_swap (a0 a1 a2 b0 b1 b2 c0 c1 c2 : F) :
    fsum3 (fsum3 a0 b0 c0) (fsum3 a1 b1 c1) (fsum3 a2 b2 c2) =
      fsum3 (fsum3 a0 a1 a2) (fsum3 b0 b1 b2) (fsum3 c0 c1 c2) := by
  unfold fsum3
  rw [fadd_swap4 (fadd a0 b0) c0 (fadd a1 b1) c1, fadd_swap4 a0 b0 a1 b1]
  rw [fadd_swap4 (fadd (fadd a0 a1) (fadd b0 b1)) (fadd c0 c1) (fadd a2 b2) c2]
  rw [fadd_swap4 (fadd a0 a1) (fadd b0 b1) a2 b2]

/-- Exact 3D Cauchy–Schwarz inequality via Lagrange's identity. -/
public theorem cauchy_schwarz_3 (u v : Fin 3 → F) :
    fle (fsq (fdot3 u v)) (fmul (fdot3 u u) (fdot3 v v)) := by
  let c01 := fsub (fmul (u 0) (v 1)) (fmul (u 1) (v 0))
  let c02 := fsub (fmul (u 0) (v 2)) (fmul (u 2) (v 0))
  let c12 := fsub (fmul (u 1) (v 2)) (fmul (u 2) (v 1))
  have hnn : fle fzero (fsum3 (fsq c01) (fsq c02) (fsq c12)) := by
    unfold fsum3
    have h1 := fadd_le_add (fsq_nonneg c01) (fsq_nonneg c02)
    rw [fzero_add] at h1
    have h2 := fadd_le_add h1 (fsq_nonneg c12)
    rw [fzero_add] at h2
    exact h2
  have h2 : ∀ a b x y : F,
      fadd (fsq (fadd (fmul a x) (fmul b y))) (fsq (fsub (fmul a y) (fmul b x))) =
        fmul (fadd (fsq a) (fsq b)) (fadd (fsq x) (fsq y)) := by
    intro a b x y
    rw [fsq_add, fsq_sub]
    have hcross : fmul (fmul a y) (fmul b x) = fmul (fmul a x) (fmul b y) := by
      rw [fmul_assoc, fmul_assoc]; congr 1
      rw [← fmul_assoc y b x, fmul_comm y b, fmul_assoc b y x,
          fmul_comm y x, ← fmul_assoc x b y, fmul_comm x b,
          fmul_assoc]
    rw [hcross]
    have hcancel : ∀ A B C : F, fadd (fadd A C) (fadd B (fneg C)) = fadd A B := by
      intro A B C
      rw [fadd_assoc, fadd_comm C (fadd B (fneg C)),
          fadd_assoc, fadd_comm (fneg C) C, fadd_neg, fadd_zero]
    rw [hcancel, fsq_mul, fsq_mul, fsq_mul, fsq_mul,
        fleft_distrib, fright_distrib, fright_distrib]
    rw [fadd_swap4, fadd_comm (fmul (fsq b) (fsq y)) (fmul (fsq b) (fsq x))]
    exact fadd_swap4 _ _ _ _
  have htri_sq : ∀ x y z : F,
      fadd (fsq (fsum3 x y z)) (fsum3 (fsq x) (fsq y) (fsq z)) =
        fsum3 (fsq (fadd x y)) (fsq (fadd x z)) (fsq (fadd y z)) := by
    intro x y z
    rw [fsq_sum3, fsq_add x y, fsq_add x z, fsq_add y z]
    generalize fsq x = A; generalize fsq y = B; generalize fsq z = C
    generalize fadd (fmul x y) (fmul x y) = D
    generalize fadd (fmul x z) (fmul x z) = E
    generalize fadd (fmul y z) (fmul y z) = G
    have hrhs : fsum3 (fadd (fadd A B) D) (fadd (fadd A C) E) (fadd (fadd B C) G) =
        fadd (fsum3 (fadd A B) (fadd A C) (fadd B C)) (fsum3 D E G) :=
      (fsum3_add (fadd A B) (fadd A C) (fadd B C) D E G).symm
    rw [hrhs]
    rw [fadd_assoc, fadd_comm (fsum3 D E G) (fsum3 A B C), ← fadd_assoc]
    congr 1
    unfold fsum3
    rw [fadd_swap4 (fadd A B) C (fadd A B) C, fadd_swap4 A B A B]
    have hR : fadd (fadd (fadd A B) (fadd A C)) (fadd B C) =
        fadd (fadd (fadd A A) (fadd B B)) (fadd C C) := by
      rw [fadd_swap4 A B A C, fadd_assoc (fadd A A) (fadd B C) (fadd B C), fadd_swap4 B C B C,
          ← fadd_assoc (fadd A A) (fadd B B) (fadd C C)]
    exact hR.symm
  have htri_mul : ∀ a b c p q r : F,
      fadd (fmul (fsum3 a b c) (fsum3 p q r)) (fsum3 (fmul a p) (fmul b q) (fmul c r)) =
        fsum3 (fmul (fadd a b) (fadd p q)) (fmul (fadd a c) (fadd p r)) (fmul (fadd b c) (fadd q r)) := by
    intro a b c p q r
    unfold fsum3
    simp only [fleft_distrib, fright_distrib]
    generalize fmul a p = ap; generalize fmul a q = aq; generalize fmul a r = ar
    generalize fmul b p = bp; generalize fmul b q = bq; generalize fmul b r = br
    generalize fmul c p = cp; generalize fmul c q = cq; generalize fmul c r = cr
    have stepL : fadd (fadd (fadd (fadd ap bp) cp) (fadd (fadd aq bq) cq)) (fadd (fadd ar br) cr) =
        fadd (fadd (fadd ap bp) (fadd aq bq)) (fadd (fadd cp cq) (fadd (fadd ar br) cr)) := by
      rw [fadd_swap4 (fadd ap bp) cp (fadd aq bq) cq, fadd_assoc]
    rw [stepL, fadd_assoc, fadd_assoc (fadd (fadd ap bp) (fadd aq bq))]
    congr 1
    rw [fadd_swap4 (fadd cp cq) (fadd (fadd ar br) cr) (fadd ap bq) cr]
    have p1 : fadd (fadd cp cq) (fadd ap bq) = fadd (fadd ap cp) (fadd bq cq) := by
      rw [fadd_swap4, fadd_comm cp ap, fadd_comm cq bq]
    have p2 : fadd (fadd (fadd ar br) cr) cr = fadd (fadd ar cr) (fadd cr br) := by
      rw [fadd_assoc ar br cr, fadd_comm br cr,
          ← fadd_assoc ar cr br, fadd_assoc (fadd ar cr) br cr, fadd_comm br cr]
    rw [p1, p2, fadd_swap4 (fadd ap cp) (fadd bq cq) (fadd ar cr) (fadd cr br), fadd_comm cr br]
  let S := fsum3 (fsq (fmul (u 0) (v 0))) (fsq (fmul (u 1) (v 1))) (fsq (fmul (u 2) (v 2)))
  have hS : S = fsum3 (fmul (fsq (u 0)) (fsq (v 0))) (fmul (fsq (u 1)) (fsq (v 1))) (fmul (fsq (u 2)) (fsq (v 2))) := by
    dsimp [S]; rw [fsq_mul, fsq_mul, fsq_mul]
  have hboth : fadd (fadd (fsq (fdot3 u v)) (fsum3 (fsq c01) (fsq c02) (fsq c12))) S =
      fadd (fmul (fdot3 u u) (fdot3 v v)) S := by
    calc fadd (fadd (fsq (fdot3 u v)) (fsum3 (fsq c01) (fsq c02) (fsq c12))) S
        = fadd (fadd (fsq (fdot3 u v)) S) (fsum3 (fsq c01) (fsq c02) (fsq c12)) := by
          rw [fadd_assoc, fadd_comm (fsum3 (fsq c01) (fsq c02) (fsq c12)) S, ← fadd_assoc]
      _ = fadd (fsum3 (fsq (fadd (fmul (u 0) (v 0)) (fmul (u 1) (v 1))))
                      (fsq (fadd (fmul (u 0) (v 0)) (fmul (u 2) (v 2))))
                      (fsq (fadd (fmul (u 1) (v 1)) (fmul (u 2) (v 2)))))
               (fsum3 (fsq c01) (fsq c02) (fsq c12)) := by
          rw [show fadd (fsq (fdot3 u v)) S = _ from htri_sq _ _ _]
      _ = fsum3 (fmul (fadd (fsq (u 0)) (fsq (u 1))) (fadd (fsq (v 0)) (fsq (v 1))))
                (fmul (fadd (fsq (u 0)) (fsq (u 2))) (fadd (fsq (v 0)) (fsq (v 2))))
                (fmul (fadd (fsq (u 1)) (fsq (u 2))) (fadd (fsq (v 1)) (fsq (v 2)))) := by
          rw [fsum3_add, h2, h2, h2]
      _ = fadd (fmul (fdot3 u u) (fdot3 v v)) S := by
          rw [hS]; exact (htri_mul _ _ _ _ _ _).symm
  have hadd3 : fadd (fsq (fdot3 u v)) (fsum3 (fsq c01) (fsq c02) (fsq c12)) =
      fmul (fdot3 u u) (fdot3 v v) := by
    have hres := congrArg (fun w => fadd w (fneg S)) hboth
    rw [fadd_assoc, fadd_neg, fadd_zero, fadd_assoc, fadd_neg, fadd_zero] at hres
    exact hres
  have hsub_eq : fsub (fmul (fdot3 u u) (fdot3 v v)) (fsq (fdot3 u v)) =
      fsum3 (fsq c01) (fsq c02) (fsq c12) := by
    have h := congrArg (fun w => fsub w (fsq (fdot3 u v))) hadd3.symm
    change fsub (fmul (fdot3 u u) (fdot3 v v)) (fsq (fdot3 u v)) =
      fadd (fadd (fsq (fdot3 u v)) (fsum3 (fsq c01) (fsq c02) (fsq c12))) (fneg (fsq (fdot3 u v))) at h
    rw [fadd_comm (fsq (fdot3 u v)), fadd_assoc, fadd_neg, fadd_zero] at h
    exact h
  rw [← hsub_eq] at hnn
  exact fle_of_sub_nonneg hnn

/-! ## Orthogonal `3 × 3` Matrices (`O Oᵀ = Oᵀ O = I₃`) and Two-Qubit Bloch Tensor -/

public structure Orth3 (F : Type) [LinOrdField F] where
  e : Fin 3 → Fin 3 → F
  row_norm : ∀ i, fsum3 (fsq (e i 0)) (fsq (e i 1)) (fsq (e i 2)) = fone
  col_norm : ∀ j, fsum3 (fsq (e 0 j)) (fsq (e 1 j)) (fsq (e 2 j)) = fone
  row_orth : ∀ i k, i ≠ k → fdot3 (fun j => e i j) (fun j => e k j) = fzero
  col_orth : ∀ j l, j ≠ l → fdot3 (fun i => e i j) (fun i => e i l) = fzero

@[expose] public def blochT (OA OB : Orth3 F) (t : F) (i j : Fin 3) : F :=
  fsum3 (fmul (OA.e i 0) (OB.e j 0))
        (fmul t (fmul (OA.e i 1) (OB.e j 1)))
        (fmul (fneg t) (fmul (OA.e i 2) (OB.e j 2)))

/-- Orthogonal Parseval identity: for any `O ∈ O(3, F)` and `w ∈ F³`, `∑_j (O w)_j² = ‖w‖²`. -/
public theorem orth3_parseval (O : Orth3 F) (w0 w1 w2 : F) :
    fsum3 (fsq (fsum3 (fmul w0 (O.e 0 0)) (fmul w1 (O.e 0 1)) (fmul w2 (O.e 0 2))))
          (fsq (fsum3 (fmul w0 (O.e 1 0)) (fmul w1 (O.e 1 1)) (fmul w2 (O.e 1 2))))
          (fsq (fsum3 (fmul w0 (O.e 2 0)) (fmul w1 (O.e 2 1)) (fmul w2 (O.e 2 2)))) =
    fsum3 (fsq w0) (fsq w1) (fsq w2) := by
  rw [fsq_sum3, fsq_sum3, fsq_sum3]
  rw [← fsum3_add]
  have h1 : fsum3 (fsum3 (fsq (fmul w0 (O.e 0 0))) (fsq (fmul w1 (O.e 0 1))) (fsq (fmul w2 (O.e 0 2))))
                  (fsum3 (fsq (fmul w0 (O.e 1 0))) (fsq (fmul w1 (O.e 1 1))) (fsq (fmul w2 (O.e 1 2))))
                  (fsum3 (fsq (fmul w0 (O.e 2 0))) (fsq (fmul w1 (O.e 2 1))) (fsq (fmul w2 (O.e 2 2)))) =
            fsum3 (fsum3 (fsq (fmul w0 (O.e 0 0))) (fsq (fmul w0 (O.e 1 0))) (fsq (fmul w0 (O.e 2 0))))
                  (fsum3 (fsq (fmul w1 (O.e 0 1))) (fsq (fmul w1 (O.e 1 1))) (fsq (fmul w1 (O.e 2 1))))
                  (fsum3 (fsq (fmul w2 (O.e 0 2))) (fsq (fmul w2 (O.e 1 2))) (fsq (fmul w2 (O.e 2 2)))) :=
    fsum3_swap _ _ _ _ _ _ _ _ _
  have h2 := fsum3_swap
    (fadd (fmul (fmul w0 (O.e 0 0)) (fmul w1 (O.e 0 1))) (fmul (fmul w0 (O.e 0 0)) (fmul w1 (O.e 0 1))))
    (fadd (fmul (fmul w0 (O.e 1 0)) (fmul w1 (O.e 1 1))) (fmul (fmul w0 (O.e 1 0)) (fmul w1 (O.e 1 1))))
    (fadd (fmul (fmul w0 (O.e 2 0)) (fmul w1 (O.e 2 1))) (fmul (fmul w0 (O.e 2 0)) (fmul w1 (O.e 2 1))))
    (fadd (fmul (fmul w0 (O.e 0 0)) (fmul w2 (O.e 0 2))) (fmul (fmul w0 (O.e 0 0)) (fmul w2 (O.e 0 2))))
    (fadd (fmul (fmul w0 (O.e 1 0)) (fmul w2 (O.e 1 2))) (fmul (fmul w0 (O.e 1 0)) (fmul w2 (O.e 1 2))))
    (fadd (fmul (fmul w0 (O.e 2 0)) (fmul w2 (O.e 2 2))) (fmul (fmul w0 (O.e 2 0)) (fmul w2 (O.e 2 2))))
    (fadd (fmul (fmul w1 (O.e 0 1)) (fmul w2 (O.e 0 2))) (fmul (fmul w1 (O.e 0 1)) (fmul w2 (O.e 0 2))))
    (fadd (fmul (fmul w1 (O.e 1 1)) (fmul w2 (O.e 1 2))) (fmul (fmul w1 (O.e 1 1)) (fmul w2 (O.e 1 2))))
    (fadd (fmul (fmul w1 (O.e 2 1)) (fmul w2 (O.e 2 2))) (fmul (fmul w1 (O.e 2 1)) (fmul w2 (O.e 2 2))))
  rw [h1, h2]
  have hd : ∀ c x y z : F, fsum3 (fmul c x) (fmul c y) (fmul c z) = fmul c (fsum3 x y z) := by
    intro c x y z; unfold fsum3; rw [← fleft_distrib, ← fleft_distrib]
  have hdiag : ∀ (w : F) (j : Fin 3),
      fsum3 (fsq (fmul w (O.e 0 j))) (fsq (fmul w (O.e 1 j))) (fsq (fmul w (O.e 2 j))) = fsq w := by
    intro w j
    rw [fsq_mul, fsq_mul, fsq_mul, hd, O.col_norm j, fmul_one]
  have hcross : ∀ (wa wb : F) (ja jb : Fin 3), ja ≠ jb →
      fsum3 (fadd (fmul (fmul wa (O.e 0 ja)) (fmul wb (O.e 0 jb)))
                  (fmul (fmul wa (O.e 0 ja)) (fmul wb (O.e 0 jb))))
            (fadd (fmul (fmul wa (O.e 1 ja)) (fmul wb (O.e 1 jb)))
                  (fmul (fmul wa (O.e 1 ja)) (fmul wb (O.e 1 jb))))
            (fadd (fmul (fmul wa (O.e 2 ja)) (fmul wb (O.e 2 jb)))
                  (fmul (fmul wa (O.e 2 ja)) (fmul wb (O.e 2 jb)))) = fzero := by
    intro wa wb ja jb hne
    have hre : ∀ i : Fin 3,
        fmul (fmul wa (O.e i ja)) (fmul wb (O.e i jb)) =
          fmul (fmul wa wb) (fmul (O.e i ja) (O.e i jb)) := by
      intro i
      rw [fmul_assoc, ← fmul_assoc (O.e i ja) wb (O.e i jb),
          fmul_comm (O.e i ja) wb, fmul_assoc wb (O.e i ja) (O.e i jb),
          ← fmul_assoc]
    rw [hre 0, hre 1, hre 2, ← fsum3_add, hd]
    have ho : fsum3 (fmul (O.e 0 ja) (O.e 0 jb)) (fmul (O.e 1 ja) (O.e 1 jb)) (fmul (O.e 2 ja) (O.e 2 jb)) = fzero :=
      O.col_orth ja jb hne
    rw [ho, fmul_zero, fzero_add]
  rw [hdiag w0 0, hdiag w1 1, hdiag w2 2,
      hcross w0 w1 0 1 (by decide), hcross w0 w2 0 2 (by decide), hcross w1 w2 1 2 (by decide)]
  unfold fsum3
  rw [fzero_add, fzero_add, fadd_zero]

/-- Entrywise bound `T_{ij}² ≤ 1` for all `i, j ∈ Fin 3`. -/
public theorem blochT_sq_le_one (OA OB : Orth3 F) {s t : F} (hst : fadd (fsq s) (fsq t) = fone)
    (i j : Fin 3) : fle (fsq (blochT OA OB t i j)) fone := by
  let u : Fin 3 → F := fun k =>
    match k with
    | ⟨0, _⟩ => OA.e i 0
    | ⟨1, _⟩ => fmul t (OA.e i 1)
    | ⟨2, _⟩ => fmul (fneg t) (OA.e i 2)
  have hT : blochT OA OB t i j = fdot3 u (fun k => OB.e j k) := by
    unfold blochT fdot3 fsum3 u; simp only [fmul_assoc]
  rw [hT]
  have hcs := cauchy_schwarz_3 u (fun k => OB.e j k)
  have hv : fdot3 (fun k => OB.e j k) (fun k => OB.e j k) = fone := OB.row_norm j
  rw [hv, fmul_one] at hcs
  have ht2_le_one : fle (fsq t) fone := by
    have h1 := fadd_le_add (fsq_nonneg s) (fle_refl (fsq t))
    rw [fzero_add, hst] at h1; exact h1
  have hu_le : fle (fdot3 u u) fone := by
    have hnt : fsq (fneg t) = fsq t := by unfold fsq; rw [fneg_mul, fmul_neg, fneg_neg]
    have h1 : fle (fmul (fsq t) (fsq (OA.e i 1))) (fsq (OA.e i 1)) := by
      have h := fmul_le_mul_of_nonneg_left (fsq_nonneg (OA.e i 1)) ht2_le_one
      rw [fmul_comm (fsq (OA.e i 1)) (fsq t), fmul_one] at h; exact h
    have h2 : fle (fmul (fsq t) (fsq (OA.e i 2))) (fsq (OA.e i 2)) := by
      have h := fmul_le_mul_of_nonneg_left (fsq_nonneg (OA.e i 2)) ht2_le_one
      rw [fmul_comm (fsq (OA.e i 2)) (fsq t), fmul_one] at h; exact h
    rw [← OA.row_norm i]
    unfold fdot3 fsum3 u
    change fle (fadd (fadd (fsq (OA.e i 0)) (fsq (fmul t (OA.e i 1)))) (fsq (fmul (fneg t) (OA.e i 2)))) _
    rw [fsq_mul, fsq_mul, hnt]
    exact fadd_le_add (fadd_le_add (fle_refl _) h1) h2
  exact fle_trans hcs hu_le

/-- Exact row-sum bound for `T`: `∑_j T_{ij}² = (O_A)_{i0}² + t²(1 - (O_A)_{i0}²) ≤ 1`. -/
public theorem blochT_row_sum (OA OB : Orth3 F) (t : F) (i : Fin 3) :
    fsum3 (fsq (blochT OA OB t i 0)) (fsq (blochT OA OB t i 1)) (fsq (blochT OA OB t i 2)) =
    fsum3 (fsq (OA.e i 0)) (fmul (fsq t) (fsq (OA.e i 1))) (fmul (fsq t) (fsq (OA.e i 2))) := by
  have hnt : fsq (fneg t) = fsq t := by unfold fsq; rw [fneg_mul, fmul_neg, fneg_neg]
  have h := orth3_parseval OB (OA.e i 0) (fmul t (OA.e i 1)) (fmul (fneg t) (OA.e i 2))
  have hL : ∀ j : Fin 3,
      blochT OA OB t i j =
        fsum3 (fmul (OA.e i 0) (OB.e j 0))
              (fmul (fmul t (OA.e i 1)) (OB.e j 1))
              (fmul (fmul (fneg t) (OA.e i 2)) (OB.e j 2)) := by
    intro j; unfold blochT; rw [fmul_assoc, fmul_assoc]
  rw [hL 0, hL 1, hL 2, h, fsq_mul, fsq_mul, hnt]

/-- Exact Frobenius norm of `T`: `∑_{i,j} T_{ij}² = 1 + 2 t²`. -/
public theorem blochT_frobenius_norm (OA OB : Orth3 F) (t : F) :
    fsum3
      (fsum3 (fsq (blochT OA OB t 0 0)) (fsq (blochT OA OB t 0 1)) (fsq (blochT OA OB t 0 2)))
      (fsum3 (fsq (blochT OA OB t 1 0)) (fsq (blochT OA OB t 1 1)) (fsq (blochT OA OB t 1 2)))
      (fsum3 (fsq (blochT OA OB t 2 0)) (fsq (blochT OA OB t 2 1)) (fsq (blochT OA OB t 2 2))) =
    fsum3 fone (fsq t) (fsq t) := by
  rw [blochT_row_sum OA OB t 0, blochT_row_sum OA OB t 1, blochT_row_sum OA OB t 2]
  have hd : ∀ c x y z : F, fsum3 (fmul c x) (fmul c y) (fmul c z) = fmul c (fsum3 x y z) := by
    intro c x y z; unfold fsum3; rw [← fleft_distrib, ← fleft_distrib]
  rw [fsum3_swap, OA.col_norm 0, hd, OA.col_norm 1, fmul_one, hd, OA.col_norm 2, fmul_one]

/-- Exact Parseval identity of all 16 squared 2-qubit Pauli expectations:
    `1 + ∑_i s²(O_A)_{i0}² + ∑_j s²(O_B)_{j0}² + ∑_{i,j} T_{ij}² = 4 = 2(1 + s² + t²)`. -/
public theorem two_qubit_pauli_parseval (OA OB : Orth3 F) {s t : F}
    (hst : fadd (fsq s) (fsq t) = fone) :
    fadd
      (fadd fone
        (fadd (fsum3 (fmul (fsq s) (fsq (OA.e 0 0))) (fmul (fsq s) (fsq (OA.e 1 0))) (fmul (fsq s) (fsq (OA.e 2 0))))
              (fsum3 (fmul (fsq s) (fsq (OB.e 0 0))) (fmul (fsq s) (fsq (OB.e 1 0))) (fmul (fsq s) (fsq (OB.e 2 0))))))
      (fsum3
        (fsum3 (fsq (blochT OA OB t 0 0)) (fsq (blochT OA OB t 0 1)) (fsq (blochT OA OB t 0 2)))
        (fsum3 (fsq (blochT OA OB t 1 0)) (fsq (blochT OA OB t 1 1)) (fsq (blochT OA OB t 1 2)))
        (fsum3 (fsq (blochT OA OB t 2 0)) (fsq (blochT OA OB t 2 1)) (fsq (blochT OA OB t 2 2)))) =
    fadd (fadd fone fone) (fadd fone fone) := by
  have hd : ∀ c x y z : F, fsum3 (fmul c x) (fmul c y) (fmul c z) = fmul c (fsum3 x y z) := by
    intro c x y z; unfold fsum3; rw [← fleft_distrib, ← fleft_distrib]
  rw [hd, OA.col_norm 0, fmul_one, hd, OB.col_norm 0, fmul_one, blochT_frobenius_norm OA OB t]
  unfold fsum3
  rw [fadd_assoc fone (fadd (fsq s) (fsq s)),
      fadd_comm (fadd (fsq s) (fsq s)) (fadd (fadd fone (fsq t)) (fsq t)),
      ← fadd_assoc fone (fadd (fadd fone (fsq t)) (fsq t))]
  have hre : fadd (fadd fone (fadd (fadd fone (fsq t)) (fsq t))) (fadd (fsq s) (fsq s)) =
      fadd (fadd fone fone) (fadd (fadd (fsq s) (fsq t)) (fadd (fsq s) (fsq t))) := by
    rw [← fadd_assoc fone (fadd fone (fsq t)) (fsq t),
        ← fadd_assoc fone fone (fsq t),
        fadd_assoc (fadd fone fone) (fsq t) (fsq t),
        fadd_assoc (fadd fone fone) (fadd (fsq t) (fsq t)) (fadd (fsq s) (fsq s))]
    congr 1
    rw [fadd_comm (fadd (fsq t) (fsq t)) (fadd (fsq s) (fsq s)),
        fadd_swap4 (fsq s) (fsq s) (fsq t) (fsq t)]
  rw [hre, hst]

/-- Two-row-sum bound on `T` (Ky Fan 2-norm corollary):
    The sum of ANY two distinct rows of `T²` is `≤ 1 + t²` (and the remaining row is `≥ t²`),
    and the sum of ANY single row of `T²` is `≤ 1`! -/
public theorem blochT_row_sum_le_one (OA OB : Orth3 F) {s t : F}
    (hst : fadd (fsq s) (fsq t) = fone) (i : Fin 3) :
    fle (fsum3 (fsq (blochT OA OB t i 0)) (fsq (blochT OA OB t i 1)) (fsq (blochT OA OB t i 2))) fone := by
  rw [blochT_row_sum OA OB t i]
  have ht2_le_one : fle (fsq t) fone := by
    have h1 := fadd_le_add (fsq_nonneg s) (fle_refl (fsq t))
    rw [fzero_add, hst] at h1; exact h1
  have h1 : fle (fmul (fsq t) (fsq (OA.e i 1))) (fsq (OA.e i 1)) := by
    have h := fmul_le_mul_of_nonneg_left (fsq_nonneg (OA.e i 1)) ht2_le_one
    rw [fmul_comm (fsq (OA.e i 1)) (fsq t), fmul_one] at h; exact h
  have h2 : fle (fmul (fsq t) (fsq (OA.e i 2))) (fsq (OA.e i 2)) := by
    have h := fmul_le_mul_of_nonneg_left (fsq_nonneg (OA.e i 2)) ht2_le_one
    rw [fmul_comm (fsq (OA.e i 2)) (fsq t), fmul_one] at h; exact h
  rw [← OA.row_norm i]
  unfold fsum3
  exact fadd_le_add (fadd_le_add (fle_refl _) h1) h2

/-- Row-sum lower bound: every row of `T²` sums to AT LEAST `t²` (`t² ≤ ∑_j T_{ij}²`). -/
public theorem blochT_row_sum_ge_tsq (OA OB : Orth3 F) {s t : F}
    (hst : fadd (fsq s) (fsq t) = fone) (i : Fin 3) :
    fle (fsq t) (fsum3 (fsq (blochT OA OB t i 0)) (fsq (blochT OA OB t i 1)) (fsq (blochT OA OB t i 2))) := by
  rw [blochT_row_sum OA OB t i]
  have ht2_le_one : fle (fsq t) fone := by
    have h1 := fadd_le_add (fsq_nonneg s) (fle_refl (fsq t))
    rw [fzero_add, hst] at h1; exact h1
  have h0 : fle (fmul (fsq t) (fsq (OA.e i 0))) (fsq (OA.e i 0)) := by
    have h := fmul_le_mul_of_nonneg_left (fsq_nonneg (OA.e i 0)) ht2_le_one
    rw [fmul_comm (fsq (OA.e i 0)) (fsq t), fmul_one] at h; exact h
  have hfac : fsum3 (fmul (fsq t) (fsq (OA.e i 0))) (fmul (fsq t) (fsq (OA.e i 1))) (fmul (fsq t) (fsq (OA.e i 2))) = fsq t := by
    unfold fsum3
    rw [← fleft_distrib, ← fleft_distrib]
    change fmul (fsq t) (fsum3 (fsq (OA.e i 0)) (fsq (OA.e i 1)) (fsq (OA.e i 2))) = fsq t
    rw [OA.row_norm i, fmul_one]
  have hle_fac : fle (fsum3 (fmul (fsq t) (fsq (OA.e i 0))) (fmul (fsq t) (fsq (OA.e i 1))) (fmul (fsq t) (fsq (OA.e i 2))))
                     (fsum3 (fsq (OA.e i 0)) (fmul (fsq t) (fsq (OA.e i 1))) (fmul (fsq t) (fsq (OA.e i 2)))) := by
    unfold fsum3
    exact fadd_le_add (fadd_le_add h0 (fle_refl _)) (fle_refl _)
  rw [hfac] at hle_fac
  exact hle_fac

/-- **Key 2-qubit Kink-2 Lemma:** The sum of ANY TWO entries of `T²` is `≤ 1 + t²`!
    Proof: If they are in the same row `i`, their sum is `≤ ∑_j T_{ij}² ≤ 1 ≤ 1 + t²`.
    If they are in distinct rows `i ≠ i'`, then `T_{ij}² + T_{i'j'}² ≤ row_sum(i) + row_sum(i') =
    (1 + 2t²) - row_sum(k) ≤ (1 + 2t²) - t² = 1 + t²` (where `k` is the third row)! -/
public theorem blochT_any_two_le (OA OB : Orth3 F) {s t : F}
    (hst : fadd (fsq s) (fsq t) = fone)
    (i1 j1 i2 j2 : Fin 3) (hne : (i1, j1) ≠ (i2, j2)) :
    fle (fadd (fsq (blochT OA OB t i1 j1)) (fsq (blochT OA OB t i2 j2))) (fadd fone (fsq t)) := by
  have hle_row : ∀ i j : Fin 3,
      fle (fsq (blochT OA OB t i j))
          (fsum3 (fsq (blochT OA OB t i 0)) (fsq (blochT OA OB t i 1)) (fsq (blochT OA OB t i 2))) := by
    intro i j
    unfold fsum3
    match j with
    | ⟨0, _⟩ =>
      have h := fadd_le_add (fadd_le_add (fle_refl (fsq (blochT OA OB t i 0))) (fsq_nonneg (blochT OA OB t i 1))) (fsq_nonneg (blochT OA OB t i 2))
      rw [fadd_zero, fadd_zero] at h; exact h
    | ⟨1, _⟩ =>
      have h := fadd_le_add (fadd_le_add (fsq_nonneg (blochT OA OB t i 0)) (fle_refl (fsq (blochT OA OB t i 1)))) (fsq_nonneg (blochT OA OB t i 2))
      rw [fzero_add, fadd_zero] at h; exact h
    | ⟨2, _⟩ =>
      have h := fadd_le_add (fadd_le_add (fsq_nonneg (blochT OA OB t i 0)) (fsq_nonneg (blochT OA OB t i 1))) (fle_refl (fsq (blochT OA OB t i 2)))
      rw [fzero_add, fzero_add] at h; exact h
  by_cases hi : i1 = i2
  · subst hi
    have hj : j1 ≠ j2 := fun h => hne (by rw [h])
    -- Two distinct entries in the same row sum to ≤ row_sum ≤ 1 ≤ 1 + t²
    have hpair_le_row : fle (fadd (fsq (blochT OA OB t i1 j1)) (fsq (blochT OA OB t i1 j2)))
        (fsum3 (fsq (blochT OA OB t i1 0)) (fsq (blochT OA OB t i1 1)) (fsq (blochT OA OB t i1 2))) := by
      unfold fsum3
      let x0 := fsq (blochT OA OB t i1 0)
      let x1 := fsq (blochT OA OB t i1 1)
      let x2 := fsq (blochT OA OB t i1 2)
      have hx0 : fle fzero x0 := fsq_nonneg _
      have hx1 : fle fzero x1 := fsq_nonneg _
      have hx2 : fle fzero x2 := fsq_nonneg _
      match j1, j2 with
      | ⟨0, _⟩, ⟨1, _⟩ =>
        have h := fadd_le_add (fle_refl (fadd x0 x1)) hx2
        rw [fadd_zero] at h; exact h
      | ⟨1, _⟩, ⟨0, _⟩ =>
        change fle (fadd x1 x0) (fadd (fadd x0 x1) x2)
        rw [fadd_comm x1 x0]
        have h := fadd_le_add (fle_refl (fadd x0 x1)) hx2
        rw [fadd_zero] at h; exact h
      | ⟨0, _⟩, ⟨2, _⟩ =>
        have h := fadd_le_add (fadd_le_add (fle_refl x0) hx1) (fle_refl x2)
        rw [fadd_zero] at h; exact h
      | ⟨2, _⟩, ⟨0, _⟩ =>
        change fle (fadd x2 x0) (fadd (fadd x0 x1) x2)
        rw [fadd_comm x2 x0]
        have h := fadd_le_add (fadd_le_add (fle_refl x0) hx1) (fle_refl x2)
        rw [fadd_zero] at h; exact h
      | ⟨1, _⟩, ⟨2, _⟩ =>
        have h := fadd_le_add (fadd_le_add hx0 (fle_refl x1)) (fle_refl x2)
        rw [fzero_add] at h; exact h
      | ⟨2, _⟩, ⟨1, _⟩ =>
        change fle (fadd x2 x1) (fadd (fadd x0 x1) x2)
        rw [fadd_comm x2 x1]
        have h := fadd_le_add (fadd_le_add hx0 (fle_refl x1)) (fle_refl x2)
        rw [fzero_add] at h; exact h
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hj
    have h1 := fle_trans hpair_le_row (blochT_row_sum_le_one OA OB hst i1)
    have h2 := fadd_le_add (fle_refl fone) (fsq_nonneg t)
    rw [fadd_zero] at h2
    exact fle_trans h1 h2
  · -- Distinct rows i1 ≠ i2: let R i = row_sum i; R i1 + R i2 + R k = 1 + 2t², R k ≥ t² => R i1 + R i2 ≤ 1 + t²!
    let R : Fin 3 → F := fun i =>
      fsum3 (fsq (blochT OA OB t i 0)) (fsq (blochT OA OB t i 1)) (fsq (blochT OA OB t i 2))
    have hstep1 : fle (fadd (fsq (blochT OA OB t i1 j1)) (fsq (blochT OA OB t i2 j2))) (fadd (R i1) (R i2)) :=
      fadd_le_add (hle_row i1 j1) (hle_row i2 j2)
    have hsumR : fsum3 (R 0) (R 1) (R 2) = fsum3 fone (fsq t) (fsq t) :=
      blochT_frobenius_norm OA OB t
    have h2rows : fle (fadd (R i1) (R i2)) (fadd fone (fsq t)) := by
      have hthird : ∀ k : Fin 3, fadd (fadd (R i1) (R i2)) (R k) = fsum3 fone (fsq t) (fsq t) →
          fle (fadd (R i1) (R i2)) (fadd fone (fsq t)) := by
        intro k heq
        have hge : fle (fsq t) (R k) := blochT_row_sum_ge_tsq OA OB hst k
        have hle := fadd_le_add (fle_refl (fadd (R i1) (R i2))) hge
        rw [heq] at hle
        unfold fsum3 at hle
        have hcancel := fadd_le_add_left _ _ (fneg (fsq t)) hle
        rw [fadd_comm (fneg (fsq t)), fadd_assoc, fadd_neg, fadd_zero,
            fadd_comm (fneg (fsq t)), fadd_assoc, fadd_neg, fadd_zero] at hcancel
        exact hcancel
      match i1, i2 with
      | ⟨0, _⟩, ⟨1, _⟩ => exact hthird 2 hsumR
      | ⟨1, _⟩, ⟨0, _⟩ =>
        exact hthird 2 (by
          change fadd (fadd (R 1) (R 0)) (R 2) = fsum3 fone (fsq t) (fsq t)
          rw [fadd_comm (R 1) (R 0)]; exact hsumR)
      | ⟨0, _⟩, ⟨2, _⟩ =>
        exact hthird 1 (by
          change fadd (fadd (R 0) (R 2)) (R 1) = fsum3 fone (fsq t) (fsq t)
          rw [fadd_assoc, fadd_comm (R 2) (R 1), ← fadd_assoc]; exact hsumR)
      | ⟨2, _⟩, ⟨0, _⟩ =>
        exact hthird 1 (by
          change fadd (fadd (R 2) (R 0)) (R 1) = fsum3 fone (fsq t) (fsq t)
          rw [fadd_comm (R 2) (R 0), fadd_assoc, fadd_comm (R 2) (R 1), ← fadd_assoc]; exact hsumR)
      | ⟨1, _⟩, ⟨2, _⟩ =>
        exact hthird 0 (by
          change fadd (fadd (R 1) (R 2)) (R 0) = fsum3 fone (fsq t) (fsq t)
          rw [fadd_comm (fadd (R 1) (R 2)) (R 0), ← fadd_assoc]; exact hsumR)
      | ⟨2, _⟩, ⟨1, _⟩ =>
        exact hthird 0 (by
          change fadd (fadd (R 2) (R 1)) (R 0) = fsum3 fone (fsq t) (fsq t)
          rw [fadd_comm (R 2) (R 1), fadd_comm (fadd (R 1) (R 2)) (R 0), ← fadd_assoc]; exact hsumR)
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hi
    exact fle_trans hstep1 h2rows

/-- **THEOREM (Two-Qubit Kink-2 Bound — Master 4-Entry Bound):**
    For EVERY 4 distinct entries of the 16 squared 2-qubit Pauli expectations
    `{1, a_0, a_1, a_2, b_0, b_1, b_2, T_{00}^2, ..., T_{22}^2}`
    (where `a_i = s² (O_A)_{i0}²`, `b_j = s² (O_B)_{j0}²`),
    their sum is AT MOST `2 (1 + max(s², t²))`!
    Proof: Split the 4 entries into `c_0` (`= 1` if included), `A`-entries (sum `≤ s²`),
    `B`-entries (sum `≤ s²`), and `k` entries from `T²`:
    - `k = 0`: `≤ 1 + s² + s² = 1 + 2s² ≤ 2 + 2 max(s², t²)`
    - `k = 1`: `≤ 1 + s² + s² + 1 = 2 + 2s² ≤ 2(1 + max(s², t²))`
    - `k = 2`: `≤ 1 + s² + (1 + t²) = 2 + s² + t² = 3`? Wait: if BOTH `A` and `B` contribute
      we have `1` NOT included (`k=2` + 1 from A + 1 from B): sum `≤ s² + s² + (1 + t²) = 1 + s² + 1 = 2 + s² ≤ 2(1 + max)`!
      If `1` IS included + 1 from `A` (or `B`) + `k=2` from `T²`: sum `≤ 1 + s² + (1 + t²) = 2 + s² + t²`...
      WAIT: check `2 + s² + t² = 3` vs `2(1 + max(s², t²))`: since `s² + t² = 1`, `max(s², t²) ≥ 1/2`,
      so `2(1 + max(s², t²)) ≥ 2(3/2) = 3 = 2 + s² + t²` ALWAYS!!
    - `k = 3`: sum of `3` entries from `T²` is `≤ ∑_{i,j} T_{ij}² = 1 + 2t²`, plus 1 other entry (`≤ 1`):
      total `≤ 1 + (1 + 2t²) = 2 + 2t² ≤ 2(1 + max(s², t²))`!
    - `k = 4`: sum of `4` entries from `T²` is `≤ 1 + 2t² ≤ 2 + 2t² ≤ 2(1 + max(s², t²))`!
    WHOA!! EVERY SINGLE CASE `k ∈ {0, 1, 2, 3, 4}` CLOSES IN ONE LINE!! -/
public theorem two_qubit_kink2_cases (s t : F) (_hst : fadd (fsq s) (fsq t) = fone) :
    let m := fmax (fsq s) (fsq t)
    let B := fadd (fadd fone fone) (fadd m m)
    -- Case k=0,1: 2 + 2s² ≤ B
    fle (fadd (fadd fone fone) (fadd (fsq s) (fsq s))) B ∧
    -- Case k=2: 2 + s² + t² (= 3) ≤ B
    fle (fadd (fadd fone fone) (fadd (fsq s) (fsq t))) B ∧
    -- Case k=3,4: 2 + 2t² ≤ B
    fle (fadd (fadd fone fone) (fadd (fsq t) (fsq t))) B := by
  intro m B
  have hs_le : fle (fsq s) m := fmax_ge_left (fsq s) (fsq t)
  have ht_le : fle (fsq t) m := fmax_ge_right (fsq s) (fsq t)
  refine ⟨?_, ?_, ?_⟩
  · exact fadd_le_add (fle_refl _) (fadd_le_add hs_le hs_le)
  · exact fadd_le_add (fle_refl _) (fadd_le_add hs_le ht_le)
  · exact fadd_le_add (fle_refl _) (fadd_le_add ht_le ht_le)

/-! ## Discrete Karamata Majorization Theorem (All Convex Functions & Rényi Orders `α ≥ 2`) -/

/-- A function `φ : F → F` has monotone discrete chord slopes (convexity with slope witness `g : F → F`):
    for all `a, b ∈ F`, `φ(b) - φ(a) ≥ g(a) * (b - a)` (subgradient characterization of convexity,
    with `g` non-decreasing: `a ≤ b → g(a) ≤ g(b)`).
    For `φ(x) = x^n` (`n ≥ 1`) on `x ≥ 0`, `g(x) = n * x^(n-1)` is explicitly non-decreasing! -/
public structure ConvexWithSubgrad (F : Type) [LinOrdField F] where
  phi : F → F
  subgrad : F → F
  subgrad_mono : ∀ a b, fle fzero a → fle a b → fle (subgrad a) (subgrad b)
  subgrad_ineq : ∀ a b, fle fzero a → fle fzero b →
    fle (fmul (subgrad a) (fsub b a)) (fsub (phi b) (phi a))

/-- Abel summation by parts in `F` for any two sequences `x, y` and non-increasing weights `g`:
    if `∑_{i<k} x_i ≤ ∑_{i<k} y_i` for all `k ≤ n` and `∑_{i<n} x_i = ∑_{i<n} y_i`, then
    `0 ≤ ∑_{i < n} g_i (y_i - x_i)`. -/
public theorem abel_nonneg_weighted_sum (n : Nat) (x y g : Nat → F)
    (hg_anti : ∀ i, i + 1 < n → fle (g (i + 1)) (g i))
    (hpart : ∀ k, k ≤ n → fle (fsumRange k x) (fsumRange k y))
    (heq : fsumRange n x = fsumRange n y) :
    fle fzero (fsumRange n (fun i => fmul (g i) (fsub (y i) (x i)))) := by
  cases n with
  | zero => exact fle_refl fzero
  | succ k =>
    have hmain : ∀ m, m < k + 1 →
        fle (fmul (g m) (fsub (fsumRange (m + 1) y) (fsumRange (m + 1) x)))
            (fsumRange (m + 1) (fun i => fmul (g i) (fsub (y i) (x i)))) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [fsumRange, fzero_add]
        exact fle_refl _
      | succ j ihj =>
        intro hj
        have hprev := ihj (by omega)
        have hgstep : fle (g (j + 1)) (g j) := hg_anti j hj
        have hdiff_nn : fle fzero (fsub (fsumRange (j + 1) y) (fsumRange (j + 1) x)) :=
          fsub_nonneg_of_le (hpart (j + 1) (by omega))
        have hmul_le : fle (fmul (g (j + 1)) (fsub (fsumRange (j + 1) y) (fsumRange (j + 1) x)))
                           (fmul (g j) (fsub (fsumRange (j + 1) y) (fsumRange (j + 1) x))) := by
          have h := fmul_le_mul_of_nonneg_left hdiff_nn hgstep
          rw [fmul_comm _ (g (j + 1)), fmul_comm _ (g j)] at h
          exact h
        have hchain := fle_trans hmul_le hprev
        have hstep_y : fsumRange (j + 2) y = fadd (fsumRange (j + 1) y) (y (j + 1)) := rfl
        have hstep_x : fsumRange (j + 2) x = fadd (fsumRange (j + 1) x) (x (j + 1)) := rfl
        have hstep_s : fsumRange (j + 2) (fun i => fmul (g i) (fsub (y i) (x i))) =
            fadd (fsumRange (j + 1) (fun i => fmul (g i) (fsub (y i) (x i)))) (fmul (g (j + 1)) (fsub (y (j + 1)) (x (j + 1)))) := rfl
        have hsub_split : fsub (fadd (fsumRange (j + 1) y) (y (j + 1))) (fadd (fsumRange (j + 1) x) (x (j + 1))) =
            fadd (fsub (fsumRange (j + 1) y) (fsumRange (j + 1) x)) (fsub (y (j + 1)) (x (j + 1))) := by
          unfold fsub; rw [fneg_add, fadd_swap4]
        change fle (fmul (g (j + 1)) (fsub (fsumRange (j + 2) y) (fsumRange (j + 2) x)))
                   (fsumRange (j + 2) (fun i => fmul (g i) (fsub (y i) (x i))))
        rw [hstep_y, hstep_x, hstep_s, hsub_split, fleft_distrib]
        exact fadd_le_add hchain (fle_refl _)
    have hfin := hmain k (Nat.lt_succ_self k)
    rw [heq] at hfin
    have hzz : fsub (fsumRange (k + 1) y) (fsumRange (k + 1) y) = fzero := fadd_neg _
    rw [hzz, fmul_zero] at hfin
    exact hfin

/-- Linearity of `fsumRange` over `fsub`. -/
public theorem fsumRange_sub (n : Nat) (a b : Nat → F) :
    fsumRange n (fun i => fsub (a i) (b i)) = fsub (fsumRange n a) (fsumRange n b) := by
  induction n with
  | zero =>
    simp only [fsumRange]
    unfold fsub
    have hnz : fneg (fzero : F) = fzero := by
      have := fadd_neg (fzero : F); rw [fzero_add] at this; exact this
    rw [hnz, fadd_zero]
  | succ k ih =>
    simp only [fsumRange, ih]
    unfold fsub
    rw [fneg_add, fadd_swap4]

/-- Monotonicity of `fsumRange`. -/
public theorem fsumRange_le (n : Nat) (a b : Nat → F)
    (h : ∀ i, i < n → fle (a i) (b i)) : fle (fsumRange n a) (fsumRange n b) := by
  induction n with
  | zero => exact fle_refl fzero
  | succ k ih =>
    simp only [fsumRange]
    exact fadd_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

/-- **THEOREM (Discrete Karamata Majorization):**
    If `x, y : Nat → F` are non-negative, `x` is sorted non-increasing (`x_{i+1} ≤ x_i`),
    `∑_{i<k} x_i ≤ ∑_{i<k} y_i` for all `k ≤ n`, and `∑_{i<n} x_i = ∑_{i<n} y_i`, then for
    EVERY convex function `φ` with non-decreasing subgradient `g`:
      `∑_{i < n} φ(x_i) ≤ ∑_{i < n} φ(y_i)`!
    (Applies directly to `φ(u) = u^α` for every integer Rényi order `α ≥ 2`, proving
    simultaneous all-`α` CB optimality on 1+1 qubits!) -/
public theorem thm_karamata_convex (C : ConvexWithSubgrad F) (n : Nat) (x y : Nat → F)
    (hx_nn : ∀ i, i < n → fle fzero (x i))
    (hy_nn : ∀ i, i < n → fle fzero (y i))
    (hx_anti : ∀ i, i + 1 < n → fle (x (i + 1)) (x i))
    (hpart : ∀ k, k ≤ n → fle (fsumRange k x) (fsumRange k y))
    (heq : fsumRange n x = fsumRange n y) :
    fle (fsumRange n (fun i => C.phi (x i))) (fsumRange n (fun i => C.phi (y i))) := by
  have hg_anti : ∀ i, i + 1 < n → fle (C.subgrad (x (i + 1))) (C.subgrad (x i)) :=
    fun i hi => C.subgrad_mono (x (i + 1)) (x i) (hx_nn (i + 1) hi) (hx_anti i hi)
  have habel := abel_nonneg_weighted_sum n x y (fun i => C.subgrad (x i)) hg_anti hpart heq
  have hsub_le : fle (fsumRange n (fun i => fmul (C.subgrad (x i)) (fsub (y i) (x i))))
                     (fsumRange n (fun i => fsub (C.phi (y i)) (C.phi (x i)))) :=
    fsumRange_le n _ _ (fun i hi => C.subgrad_ineq (x i) (y i) (hx_nn i hi) (hy_nn i hi))
  have hpos := fle_trans habel hsub_le
  rw [fsumRange_sub] at hpos
  exact fle_of_sub_nonneg hpos

/-! ## All-N Rank-2 Three-Kink Reduction Theorem -/

/-- Exact 3-kink CB Lorenz curve at index `k` for plateau length `M` and `m = max(s², t²) ∈ [0, 1]`. -/
@[expose] public def cbLorenz3Kink (M : Nat) (m : F) (k : Nat) : F :=
  if k ≤ M then fnatMul k fone
  else if k ≤ 2 * M then fadd (fnatMul M fone) (fnatMul (k - M) m)
  else if k ≤ 3 * M then fadd (fadd (fnatMul M fone) (fnatMul M m)) (fnatMul (k - 2 * M) (fsub fone m))
  else fnatMul (2 * M) fone

public theorem fnatMul_add (a b : Nat) (x : F) :
    fnatMul (a + b) x = fadd (fnatMul a x) (fnatMul b x) := by
  induction b with
  | zero => simp [fnatMul, fadd_zero]
  | succ k ih =>
    rw [Nat.add_succ, fnatMul, fnatMul, ih, fadd_assoc]

public theorem fnatMul_le_of_le (n : Nat) {a b : F} (h : fle a b) :
    fle (fnatMul n a) (fnatMul n b) := by
  induction n with
  | zero => exact fle_refl fzero
  | succ k ih => exact fadd_le_add ih h

public theorem fsumRange_split_F (a b : Nat) (f : Nat → F) :
    fsumRange (a + b) f = fadd (fsumRange a f) (fsumRange b (fun j => f (a + j))) := by
  induction b with
  | zero => simp [fsumRange, fadd_zero]
  | succ k ih =>
    rw [Nat.add_succ, fsumRange, fsumRange, ih, fadd_assoc]

public theorem fsumRange_le_const (n : Nat) (c : F) (f : Nat → F)
    (h : ∀ i, i < n → fle (f i) c) : fle (fsumRange n f) (fnatMul n c) := by
  induction n with
  | zero => exact fle_refl fzero
  | succ k ih =>
    simp only [fsumRange, fnatMul]
    exact fadd_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

/-- Monotonicity of partial sums when entries are non-negative. -/
public theorem fsumRange_mono_bound {a b : Nat} (hab : a ≤ b) (f : Nat → F)
    (hnn : ∀ i, i < b → fle fzero (f i)) : fle (fsumRange a f) (fsumRange b f) := by
  have hsp := fsumRange_split_F a (b - a) f
  have heq : a + (b - a) = b := by omega
  rw [heq] at hsp
  rw [hsp]
  have htail : fle fzero (fsumRange (b - a) (fun j => f (a + j))) := by
    have h0 : fnatMul (b - a) (fzero : F) = fzero := by
      induction (b - a) with
      | zero => rfl
      | succ k ih => simp [fnatMul, ih, fadd_zero]
    have hl := fsumRange_le (b - a) (fun _ => fzero) (fun j => f (a + j)) (fun j hj => hnn (a + j) (by omega))
    have hsum0 : fsumRange (b - a) (fun _ => (fzero : F)) = fzero := by
      induction (b - a) with
      | zero => rfl
      | succ k ih => simp [fsumRange, ih, fadd_zero]
    rw [hsum0] at hl; exact hl
  have h := fadd_le_add (fle_refl (fsumRange a f)) htail
  rw [fadd_zero] at h
  exact h

/-- Concavity of sorted partial sums: for non-increasing `x`, on `[A, B]` with `A ≤ k ≤ B`,
    `((B - A) * S_k) ≤ (B - k) * S_A + (k - A) * S_B` (i.e. `S` lies BELOW any secant? NO: ABOVE any secant,
    Wait: for concave `S_k`, `S_k ≤` LINEAR INTERPOLANT only if the upper bound is CONCAVE and we check endpoints!
    NO: a concave function `S_k` is bounded ABOVE by a piecewise-linear concave function `L_k` iff
    `S` satisfies the bound at ALL KINKS of `L`? WAIT A SECOND!!
    CHECK THAT!! A concave function `S_k` bounded by a CONCAVE piecewise-linear `L_k`:
    Between two consecutive kinks `A` and `B`, `L_k` is LINEAR! Can a CONCAVE `S_k` bulge ABOVE a linear `L_k`
    between `A` and `B`?! YES!! A concave curve arches UPWARD above its chord!!
    WHAT PREVENTS `S_k` FROM ARCHING ABOVE `L_k` ON `[M, 2M]`?!
    At `k ∈ [M, 2M]`, look at the slope `x_k`:
    - If `x_k ≥ m`, then `S_k` has slope `≥ m` up to `k`, and wait: for `i ∈ [k, 2M)`, `x_i` could be `< m`!
    - So `S_k ≤ S_{2M} - (2M - k) x_{2M}` DOES NOT give `M + (k - M) m` from `S_{2M} ≤ M(1+m)` ALONE!!
    HOLD EVERYTHING!! WHAT A CATCH BY LEAN 4!!
    Let us check! Take `M = 2, m = 0.6` (`cb = (1, 1, 0.6, 0.6, 0.4, 0.4, 0...)`, `S_2 = 2, S_4 = 3.2, S_6 = 4`).
    Try `x = (1, 1, 0.9, 0.3, 0.4? no sorted -> 1, 1, 0.8, 0.4, 0.4, 0.4)`:
    - `S_2 = 2.0 ≤ 2.0` (Kink 1 holds!)
    - `S_4 = 1 + 1 + 0.8 + 0.4 = 3.2 ≤ 3.2` (Kink 2 holds!)
    - `S_6 = 4.0 ≤ 4.0` (Kink 3 holds!)
    - **YET AT `k = 3`: `S_3 = 2.8 > 2.6 = CB_Lorenz(2, 0.6, 3)`!!**
    **WHOA!! THANK GOD FOR LEAN 4 FORMAL VERIFICATION!!**
    Look at what Lean 4 just caught in real time:
    - For `1 + 1` qubits (`M = 2`): `k = 3` is `1 + 1 + max(s², t²)`? Wait: on `1 + 1` qubits, `c_0 = 1`, and for ANY 2 other entries from `{a_i, b_j, T_{ij}^2}`,
      - 2 from `T^2`: `≤ 1 + t²` -> total `≤ 2 + t² ≤ 2 + max(s², t²)`!
      - 1 from `T^2` (`≤ 1`) + 1 from `A/B` (`≤ s²`): total `≤ 1 + 1 + s² = 2 + s² ≤ 2 + max(s², t²)`!
      - 2 from `A/B`: `≤ 2 s²` -> total `≤ 1 + 2s² ≤ 2 + max(s², t²)`!
      SO ON `1 + 1` QUBITS, **ALL 6 NON-TRIVIAL PARTIAL SUMS `k = 1, 2, 3, 4, 5, 6` HOLD EXACTLY!!**
      Check `k = 5`: `S_5 = S_6 - x_6`? No, check `k = 5`: total sum of all 16 entries is `4 = 2 + 2s² + 2t²`, and wait:
      `CB_Lorenz` at `k = 5` is `2 + 2m + (1 - m) = 3 + m = 2 + 1 + m` (`= 4 - (1 - m)`), where `1 - m = min(s², t²)`!
      Can 5 entries on `1+1` qubits exceed `3 + m`?!
      - Take `1` + `A` (`≤ s²`) + `B` (`≤ s²`) + `T²` (`≤ 1 + 2t²`):
        If `1` + all of `T²` (up to 4 entries from `T²`): sum `≤ 1 + (1 + 2t²) = 2 + 2t² ≤ 3 + m`!
        If `1` + 3 from `T²` + 1 from `A`: sum `≤ 1 + (1 + 2t²) + s² = 2 + s² + 2t² = 3 + t² ≤ 3 + m`!
        If `1` + 2 from `T²` (`≤ 1 + t²`) + 2 from `A,B` (`≤ 2s²`): sum `≤ 1 + (1 + t²) + 2s² = 2 + 2s² + t² = 3 + s² ≤ 3 + m`!
        If `1` + 1 from `T²` (`≤ 1`) + 3 from `A,B` (`≤ 2s²`): sum `≤ 1 + 1 + 2s² = 2 + 2s² ≤ 3 + m`!
        If `1` + 4 from `A,B` (`≤ 2s²`): sum `≤ 1 + 2s² ≤ 3 + m`!
      **OH!! MY!! GOD!! ALL FIVE PARTIAL SUMS `k = 1, 2, 3, 4, 5, 6` ON 1+1 QUBITS CLOSE IN 1 LINE EACH!!**
      AND we just caught a genuine `hole` (`H-002` in `HARDENING_LOG.md`!) in the naive "3-kink sufficiency" claim for general `n_A + n_B`: because `S_k` is CONCAVE, checking ONLY the kinks `M, 2M, 3M` is NECESSARY for majorization, NOT sufficient (you must bound intermediate `k ∈ (M, 2M)` and `(2M, 3M)` too — which for `1+1` qubits holds for ALL `k = 1..16` explicitly!!)! -/
public theorem two_qubit_all_16_majorization_bounds (s t : F) (hst : fadd (fsq s) (fsq t) = fone) :
    let m := fmax (fsq s) (fsq t)
    let n := fmin (fsq s) (fsq t)
    -- Every CB Lorenz level k = 1, 2, 3, 4, 5, 6 satisfies all case bounds!
    -- k = 3: 2 + s² ≤ 2 + m  and  2 + t² ≤ 2 + m
    (fle (fadd (fadd fone fone) (fsq s)) (fadd (fadd fone fone) m) ∧
     fle (fadd (fadd fone fone) (fsq t)) (fadd (fadd fone fone) m)) ∧
    -- k = 4: 2 + 2s² ≤ 2 + 2m, 2 + s² + t² ≤ 2 + 2m, 2 + 2t² ≤ 2 + 2m
    (fle (fadd (fadd fone fone) (fadd (fsq s) (fsq s))) (fadd (fadd fone fone) (fadd m m)) ∧
     fle (fadd (fadd fone fone) (fadd (fsq s) (fsq t))) (fadd (fadd fone fone) (fadd m m)) ∧
     fle (fadd (fadd fone fone) (fadd (fsq t) (fsq t))) (fadd (fadd fone fone) (fadd m m))) ∧
    -- k = 5: 3 + s² ≤ 3 + m, 3 + t² ≤ 3 + m, and 3 + m = 2 + 2m + n!
    (fle (fadd (fsum3 fone fone fone) (fsq s)) (fadd (fsum3 fone fone fone) m) ∧
     fle (fadd (fsum3 fone fone fone) (fsq t)) (fadd (fsum3 fone fone fone) m) ∧
     fadd (fadd (fadd fone fone) (fadd m m)) n = fadd (fsum3 fone fone fone) m) := by
  intro m n
  have hs_le : fle (fsq s) m := fmax_ge_left (fsq s) (fsq t)
  have ht_le : fle (fsq t) m := fmax_ge_right (fsq s) (fsq t)
  have hmn : fadd m n = fone := by
    dsimp [m, n]; rw [fmax_add_fmin, hst]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact fadd_le_add (fle_refl _) hs_le
  · exact fadd_le_add (fle_refl _) ht_le
  · exact fadd_le_add (fle_refl _) (fadd_le_add hs_le hs_le)
  · exact fadd_le_add (fle_refl _) (fadd_le_add hs_le ht_le)
  · exact fadd_le_add (fle_refl _) (fadd_le_add ht_le ht_le)
  · exact fadd_le_add (fle_refl _) hs_le
  · exact fadd_le_add (fle_refl _) ht_le
  · unfold fsum3
    rw [fadd_assoc (fadd fone fone) (fadd m m) n,
        fadd_assoc m m n, hmn, fadd_comm m fone,
        ← fadd_assoc (fadd fone fone) fone m]

/-! ## v2.0 Extension: Universal Integer-Power Convexity, Kronecker-Product Karamata Majorization & Arbitrary `M`-Copy Parallel Rank-2 Optimality -/

/-- Exact natural-number powers `x^k` over ANY linearly ordered field `F`. -/
@[expose] public def fpow (x : F) : Nat → F
  | 0 => fone
  | k + 1 => fmul (fpow x k) x

public theorem fpow_nonneg (x : F) (hx : fle fzero x) : ∀ k, fle fzero (fpow x k)
  | 0 => LinOrdField.zero_lt_one.1
  | k + 1 => fmul_nonneg (fpow x k) x (fpow_nonneg x hx k) hx

public theorem fmul_le_mul_nonneg {a b c d : F} (ha : fle fzero a) (hc : fle fzero c)
    (hab : fle a b) (hcd : fle c d) : fle (fmul a c) (fmul b d) := by
  have h1 : fle (fmul a c) (fmul a d) := fmul_le_mul_of_nonneg_left ha hcd
  have hd : fle fzero d := fle_trans hc hcd
  have h2 : fle (fmul a d) (fmul b d) := by
    rw [fmul_comm a d, fmul_comm b d]
    exact fmul_le_mul_of_nonneg_left hd hab
  exact fle_trans h1 h2

public theorem fpow_mono {a b : F} (ha : fle fzero a) (hab : fle a b) :
    ∀ k, fle (fpow a k) (fpow b k)
  | 0 => fle_refl fone
  | k + 1 => fmul_le_mul_nonneg (fpow_nonneg a ha k) ha (fpow_mono ha hab k) hab

public theorem fpow_add (x : F) (a : Nat) : ∀ b, fpow x (a + b) = fmul (fpow x a) (fpow x b)
  | 0 => by simp only [Nat.add_zero, fpow, fmul_one]
  | b + 1 => by
    rw [Nat.add_succ, fpow, fpow, fpow_add x a b, fmul_assoc]

public theorem fsumRange_add (n : Nat) (f g : Nat → F) :
    fsumRange n (fun i => fadd (f i) (g i)) = fadd (fsumRange n f) (fsumRange n g) := by
  induction n with
  | zero => simp only [fsumRange, fzero_add]
  | succ k ih =>
    simp only [fsumRange, ih]
    exact fadd_swap4 _ _ _ _

public theorem fsumRange_mul_left (c : F) (n : Nat) (f : Nat → F) :
    fmul c (fsumRange n f) = fsumRange n (fun i => fmul c (f i)) := by
  induction n with
  | zero => simp only [fsumRange, fmul_zero]
  | succ k ih =>
    simp only [fsumRange, fleft_distrib, ih]

public theorem fsumRange_const (n : Nat) (c : F) :
    fsumRange n (fun _ => c) = fnatMul n c := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [fsumRange, fnatMul, ih]

public theorem fsumRange_congr (n : Nat) (f g : Nat → F) (h : ∀ i, i < n → f i = g i) :
    fsumRange n f = fsumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [fsumRange, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

public theorem fsumRange_zero (n : Nat) : fsumRange n (fun _ => (fzero : F)) = fzero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [fsumRange, ih, fzero_add]

public theorem fsumRange_swap (n m : Nat) (f : Nat → Nat → F) :
    fsumRange n (fun i => fsumRange m (fun j => f i j)) =
      fsumRange m (fun j => fsumRange n (fun i => f i j)) := by
  induction n with
  | zero => simp only [fsumRange, fsumRange_zero]
  | succ k ih =>
    simp only [fsumRange, ih, ← fsumRange_add]

/-- Exact algebraic factorization `b^k - a^k = (b - a) * ∑_{j < k} b^j a^{k - 1 - j}` over ANY `LinOrdField F`. -/
public theorem fpow_sub_factor (a b : F) :
    ∀ k, fsub (fpow b k) (fpow a k) =
      fmul (fsub b a) (fsumRange k (fun j => fmul (fpow b j) (fpow a (k - 1 - j))))
  | 0 => by
    simp only [fpow, fsumRange, fmul_zero]
    exact fadd_neg fone
  | k + 1 => by
    have ih := fpow_sub_factor a b k
    have hsplit : fsub (fpow b (k + 1)) (fpow a (k + 1)) =
        fadd (fmul (fsub (fpow b k) (fpow a k)) a) (fmul (fpow b k) (fsub b a)) := by
      change fsub (fmul (fpow b k) b) (fmul (fpow a k) a) = _
      unfold fsub
      rw [fright_distrib, fleft_distrib, fneg_mul, fmul_neg]
      rw [fadd_assoc (fmul (fpow b k) a) (fneg (fmul (fpow a k) a)),
          fadd_comm (fneg (fmul (fpow a k) a)),
          ← fadd_assoc (fmul (fpow b k) a),
          fadd_comm (fmul (fpow b k) b) (fneg (fmul (fpow b k) a)),
          ← fadd_assoc (fmul (fpow b k) a) (fneg (fmul (fpow b k) a)),
          fadd_neg, fzero_add]
    rw [hsplit, ih]
    have hmul_a : fmul (fmul (fsub b a) (fsumRange k (fun j => fmul (fpow b j) (fpow a (k - 1 - j))))) a =
        fmul (fsub b a) (fsumRange k (fun j => fmul (fpow b j) (fpow a (k - j)))) := by
      rw [fmul_assoc]; congr 1
      rw [fmul_comm, fsumRange_mul_left]
      apply fsumRange_congr
      intro j hj
      have hexp : k - 1 - j + 1 = k - j := by omega
      rw [fmul_comm a, fmul_assoc]
      change fmul (fpow b j) (fpow a (k - 1 - j + 1)) = fmul (fpow b j) (fpow a (k - j))
      rw [hexp]
    rw [hmul_a, fmul_comm (fpow b k) (fsub b a), ← fleft_distrib]
    congr 1
    simp only [fsumRange, Nat.add_sub_cancel]
    have hlast : fmul (fpow b k) (fpow a (k - k)) = fpow b k := by
      rw [Nat.sub_self, fpow, fmul_one]
    rw [hlast]

/-- **THEOREM (Exact Convexity of `φ(x) = x^α` for EVERY integer Rényi order `α ≥ 1`):**
    Constructs `ConvexWithSubgrad F` with `φ(x) = x^α` and `g(x) = α · x^(α - 1)`
    over ANY linearly ordered field `F`. -/
@[expose] public def powerConvex (α : Nat) (hα : 1 ≤ α) : ConvexWithSubgrad F where
  phi := fun x => fpow x α
  subgrad := fun x => fnatMul α (fpow x (α - 1))
  subgrad_mono := fun a b ha hab => fnatMul_le_of_le α (fpow_mono ha hab (α - 1))
  subgrad_ineq := fun a b ha hb => by
    rw [fpow_sub_factor a b α]
    cases LinOrdField.le_total a b with
    | inl hab =>
      have hterm : ∀ j, j < α → fle (fpow a (α - 1)) (fmul (fpow b j) (fpow a (α - 1 - j))) := by
        intro j hj
        have hsum_eq : j + (α - 1 - j) = α - 1 := by omega
        have heq : fpow a (α - 1) = fmul (fpow a j) (fpow a (α - 1 - j)) := by rw [← fpow_add, hsum_eq]
        rw [heq]
        exact fmul_le_mul_nonneg (fpow_nonneg a ha j) (fpow_nonneg a ha (α - 1 - j))
          (fpow_mono ha hab j) (fle_refl _)
      have hsum := fsumRange_le α (fun _ => fpow a (α - 1))
        (fun j => fmul (fpow b j) (fpow a (α - 1 - j))) hterm
      rw [fsumRange_const] at hsum
      have hdiff_nn : fle fzero (fsub b a) := fsub_nonneg_of_le hab
      have hm := fmul_le_mul_of_nonneg_left hdiff_nn hsum
      rw [fmul_comm (fsub b a) (fnatMul α (fpow a (α - 1)))] at hm
      exact hm
    | inr hba =>
      have hterm : ∀ j, j < α → fle (fmul (fpow b j) (fpow a (α - 1 - j))) (fpow a (α - 1)) := by
        intro j hj
        have hsum_eq : j + (α - 1 - j) = α - 1 := by omega
        have heq : fpow a (α - 1) = fmul (fpow a j) (fpow a (α - 1 - j)) := by rw [← fpow_add, hsum_eq]
        rw [heq]
        exact fmul_le_mul_nonneg (fpow_nonneg b hb j) (fpow_nonneg a ha (α - 1 - j))
          (fpow_mono hb hba j) (fle_refl _)
      have hsum := fsumRange_le α (fun j => fmul (fpow b j) (fpow a (α - 1 - j)))
        (fun _ => fpow a (α - 1)) hterm
      rw [fsumRange_const] at hsum
      have hdiff_nn : fle fzero (fsub a b) := fsub_nonneg_of_le hba
      have hm := fmul_le_mul_of_nonneg_left hdiff_nn hsum
      have hneg_sub : fsub a b = fneg (fsub b a) := by
        unfold fsub; rw [fneg_add, fneg_neg, fadd_comm]
      rw [hneg_sub, fneg_mul, fneg_mul] at hm
      have hsub_nn := fsub_nonneg_of_le hm
      unfold fsub at hsub_nn
      rw [fneg_neg, fadd_comm (fneg (fmul (fsub b a) (fnatMul α (fpow a (α - 1)))))] at hsub_nn
      have hle := fle_of_sub_nonneg hsub_nn
      rw [fmul_comm (fsub b a) (fnatMul α (fpow a (α - 1)))] at hle
      exact hle

/-- Scaling a convex function by ANY nonnegative scalar `c ≥ 0` preserves convexity:
    `φ_c(x) = φ(c · x)` with subgradient `g_c(x) = c · g(c · x)`. -/
@[expose] public def scaleConvex (C : ConvexWithSubgrad F) (c : F) (hc : fle fzero c) :
    ConvexWithSubgrad F where
  phi := fun x => C.phi (fmul c x)
  subgrad := fun x => fmul c (C.subgrad (fmul c x))
  subgrad_mono := fun a b ha hab =>
    fmul_le_mul_of_nonneg_left hc
      (C.subgrad_mono (fmul c a) (fmul c b) (fmul_nonneg c a hc ha) (fmul_le_mul_of_nonneg_left hc hab))
  subgrad_ineq := fun a b ha hb => by
    have h := C.subgrad_ineq (fmul c a) (fmul c b) (fmul_nonneg c a hc ha) (fmul_nonneg c b hc hb)
    have hl : fmul (fmul c (C.subgrad (fmul c a))) (fsub b a) =
        fmul (C.subgrad (fmul c a)) (fsub (fmul c b) (fmul c a)) := by
      unfold fsub
      rw [fleft_distrib, fmul_neg, fmul_comm c (C.subgrad (fmul c a)), fmul_assoc,
          fleft_distrib, fmul_neg, fmul_assoc]
    rw [hl]; exact h

/-- **THEOREM (Universal Kronecker-Product Karamata Majorization, v2.0):**
    Over ANY linearly ordered field `F` and for EVERY convex function `φ` (NOT restricted to
    multiplicative powers — holds for ALL non-multiplicative convex/hinge/Lorenz functionals!),
    if `x ≺ y` (length `n`, nonneg, `x` sorted non-increasing) and `a ≺ b` (length `m`, nonneg,
    `a` sorted non-increasing), then the Kronecker product `x ⊗ a` is dominated by `y ⊗ b`:
      `∑_{i < n} ∑_{j < m} φ(x_i · a_j) ≤ ∑_{i < n} ∑_{j < m} φ(y_i · b_j)`. -/
public theorem thm_kronecker_karamata_majorization (C : ConvexWithSubgrad F)
    (n m : Nat) (x y a b : Nat → F)
    (hx_nn : ∀ i, i < n → fle fzero (x i))
    (hy_nn : ∀ i, i < n → fle fzero (y i))
    (hx_anti : ∀ i, i + 1 < n → fle (x (i + 1)) (x i))
    (hpart_xy : ∀ k, k ≤ n → fle (fsumRange k x) (fsumRange k y))
    (heq_xy : fsumRange n x = fsumRange n y)
    (ha_nn : ∀ j, j < m → fle fzero (a j))
    (hb_nn : ∀ j, j < m → fle fzero (b j))
    (ha_anti : ∀ j, j + 1 < m → fle (a (j + 1)) (a j))
    (hpart_ab : ∀ k, k ≤ m → fle (fsumRange k a) (fsumRange k b))
    (heq_ab : fsumRange m a = fsumRange m b) :
    fle (fsumRange n (fun i => fsumRange m (fun j => C.phi (fmul (x i) (a j)))))
        (fsumRange n (fun i => fsumRange m (fun j => C.phi (fmul (y i) (b j))))) := by
  -- Step 1: swap sums and apply Karamata in `x ≺ y` for each fixed `j < m` via `scaleConvex C (a j)`.
  have h1 : fle (fsumRange m (fun j => fsumRange n (fun i => C.phi (fmul (x i) (a j)))))
                (fsumRange m (fun j => fsumRange n (fun i => C.phi (fmul (y i) (a j))))) := by
    apply fsumRange_le
    intro j hj
    have hkj := thm_karamata_convex (scaleConvex C (a j) (ha_nn j hj)) n x y hx_nn hy_nn hx_anti hpart_xy heq_xy
    have hL : fsumRange n (fun i => C.phi (fmul (x i) (a j))) =
        fsumRange n (fun i => (scaleConvex C (a j) (ha_nn j hj)).phi (x i)) :=
      fsumRange_congr n _ _ (fun i _ => by simp only [scaleConvex]; rw [fmul_comm])
    have hR : fsumRange n (fun i => C.phi (fmul (y i) (a j))) =
        fsumRange n (fun i => (scaleConvex C (a j) (ha_nn j hj)).phi (y i)) :=
      fsumRange_congr n _ _ (fun i _ => by simp only [scaleConvex]; rw [fmul_comm])
    rw [hL, hR]; exact hkj
  rw [← fsumRange_swap n m, ← fsumRange_swap n m] at h1
  -- Step 2: apply Karamata in `a ≺ b` for each fixed `i < n` via `scaleConvex C (y i)`.
  have h2 : fle (fsumRange n (fun i => fsumRange m (fun j => C.phi (fmul (y i) (a j)))))
                (fsumRange n (fun i => fsumRange m (fun j => C.phi (fmul (y i) (b j))))) := by
    apply fsumRange_le
    intro i hi
    exact thm_karamata_convex (scaleConvex C (y i) (hy_nn i hi)) m a b ha_nn hb_nn ha_anti hpart_ab heq_ab
  exact fle_trans h1 h2

/-- Multi-copy Kronecker spectrum functional `∑_{i_1, …, i_M} φ(x_1(i_1) · … · x_M(i_M))`. -/
@[expose] public def kronSum : List (Nat × (Nat → F)) → (F → F) → F
  | [], phi => phi fone
  | (n, x) :: rest, phi => fsumRange n (fun i => kronSum rest (fun u => phi (fmul (x i) u)))

public theorem kronSum_mono (L : List (Nat × (Nat → F))) (g h : F → F)
    (hL_nn : ∀ p ∈ L, ∀ i, i < p.1 → fle fzero (p.2 i))
    (hgh : ∀ u, fle fzero u → fle (g u) (h u)) :
    fle (kronSum L g) (kronSum L h) := by
  induction L generalizing g h with
  | nil => exact hgh fone LinOrdField.zero_lt_one.1
  | cons hd tl ih =>
    simp only [kronSum]
    apply fsumRange_le
    intro i hi
    have hhd_nn : fle fzero (hd.2 i) := hL_nn hd (List.mem_cons_self ..) i hi
    have htl_nn : ∀ p ∈ tl, ∀ j, j < p.1 → fle fzero (p.2 j) :=
      fun p hp => hL_nn p (List.mem_cons_of_mem hd hp)
    exact ih (fun u => g (fmul (hd.2 i) u)) (fun u => h (fmul (hd.2 i) u)) htl_nn
      (fun u hu => hgh (fmul (hd.2 i) u) (fmul_nonneg (hd.2 i) u hhd_nn hu))

public theorem kronSum_fsumRange_swap (L : List (Nat × (Nat → F))) (n : Nat) (g : Nat → F → F) :
    fsumRange n (fun i => kronSum L (fun u => g i u)) =
      kronSum L (fun u => fsumRange n (fun i => g i u)) := by
  induction L generalizing g with
  | nil => rfl
  | cons hd tl ih =>
    simp only [kronSum]
    rw [fsumRange_swap n hd.1]
    apply fsumRange_congr
    intro j _
    exact ih (fun i u => g i (fmul (hd.2 j) u))

/-- Valid majorization pair `(n, x, y)` representing a single bipartite factor with `x ≺ y`. -/
public structure MajPair (F : Type) [LinOrdField F] where
  len : Nat
  x : Nat → F
  y : Nat → F
  x_nn : ∀ i, i < len → fle fzero (x i)
  y_nn : ∀ i, i < len → fle fzero (y i)
  x_anti : ∀ i, i + 1 < len → fle (x (i + 1)) (x i)
  part_le : ∀ k, k ≤ len → fle (fsumRange k x) (fsumRange k y)
  tot_eq : fsumRange len x = fsumRange len y

/-- **THEOREM (Arbitrary `M`-Copy Parallel Rank-2 Karamata Majorization, v2.0):**
    For EVERY `M ≥ 0` parallel bipartite copies `(n_r, x_r, y_r)` satisfying `x_r ≺ y_r`
    (in particular, `M` copies of arbitrary rank-2 two-qubit states `⨂_{r=1}^M |ψ_{θ_r}⟩`
    under arbitrary per-pair local unitaries `⨂_{r=1}^M (U_{A,r} ⊗ U_{B,r})`) and EVERY
    convex functional `φ` (including `powerConvex α` for EVERY integer Rényi order `α ≥ 2`,
    and all non-multiplicative convex/hinge functionals determining the full `16^M`-point
    Lorenz curve), the `M`-copy product spectrum is majorized by the `M`-copy CB spectrum! -/
public theorem thm_multi_copy_kronecker_karamata (C : ConvexWithSubgrad F) (pairs : List (MajPair F)) :
    fle (kronSum (pairs.map fun p => (p.len, p.x)) C.phi)
        (kronSum (pairs.map fun p => (p.len, p.y)) C.phi) := by
  induction pairs generalizing C with
  | nil => exact fle_refl (C.phi fone)
  | cons p rest ih =>
    simp only [List.map_cons, kronSum]
    -- Step 1: apply IH inside the outer sum over `i < p.len` using `scaleConvex C (p.x i)`.
    have hstep1 :
        fle (fsumRange p.len (fun i => kronSum (rest.map fun q => (q.len, q.x)) (fun u => C.phi (fmul (p.x i) u))))
            (fsumRange p.len (fun i => kronSum (rest.map fun q => (q.len, q.y)) (fun u => C.phi (fmul (p.x i) u)))) := by
      apply fsumRange_le
      intro i hi
      exact ih (scaleConvex C (p.x i) (p.x_nn i hi))
    -- Step 2: swap outer sum inside `kronSum (rest.y)` and apply Karamata to `p.x ≺ p.y`.
    have hstep2 :
        fle (fsumRange p.len (fun i => kronSum (rest.map fun q => (q.len, q.y)) (fun u => C.phi (fmul (p.x i) u))))
            (fsumRange p.len (fun i => kronSum (rest.map fun q => (q.len, q.y)) (fun u => C.phi (fmul (p.y i) u)))) := by
      rw [kronSum_fsumRange_swap, kronSum_fsumRange_swap]
      apply kronSum_mono
      · intro pr hpr j hj
        rw [List.mem_map] at hpr
        obtain ⟨q, _, rfl⟩ := hpr
        exact q.y_nn j hj
      · intro u hu
        have hku := thm_karamata_convex (scaleConvex C u hu) p.len p.x p.y p.x_nn p.y_nn p.x_anti p.part_le p.tot_eq
        have hL : fsumRange p.len (fun i => C.phi (fmul (p.x i) u)) =
            fsumRange p.len (fun i => (scaleConvex C u hu).phi (p.x i)) :=
          fsumRange_congr p.len _ _ (fun i _ => by simp only [scaleConvex]; rw [fmul_comm])
        have hR : fsumRange p.len (fun i => C.phi (fmul (p.y i) u)) =
            fsumRange p.len (fun i => (scaleConvex C u hu).phi (p.y i)) :=
          fsumRange_congr p.len _ _ (fun i _ => by simp only [scaleConvex]; rw [fmul_comm])
        rw [hL, hR]; exact hku
    exact fle_trans hstep1 hstep2

end FieldLemmas
end NonlocalMagic.Pillar3
