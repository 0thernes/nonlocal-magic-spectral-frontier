-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

public import NonlocalMagic.Pillar1_Theory
public import NonlocalMagic.Pillar1_Matroid
public import NonlocalMagic.Pillar2_Rank7Fano
public import NonlocalMagic.Pillar3_Rank2Majorization
public import NonlocalMagic.Pillar4_QuditCubicMUB

/-!
# NonlocalMagic.NonVacuity

Machine-checked non-vacuity witnesses for EVERY theorem hypothesis bundle across
all four pillars (Playbook v1.3 Requirement):
1. **Pillar I:** Concrete `(n, r, s)` satisfying all hypotheses of `thm_ag32_matroid_reduction`.
2. **Pillar II:** Concrete feasible `p : Nat → Int` satisfying all 119 inequalities of
   `fano7_dual_soundness` + concrete `(q, bSum, mHat)` for `thm_d8_quasispin_pair5_closure`.
3. **Pillar III:** Concrete zero-Mathlib linearly ordered field `QRat` (`ℚ`), concrete
   non-identity `Orth3 QRat` (exact `3-4-5` Pythagorean rotation), concrete `s = 3/5, t = 4/5`
   with `s² + t² = 1`, and concrete `ConvexWithSubgrad QRat` (`φ(x) = x²`, `g(x) = 2x`).
4. **Pillar IV:** Concrete primes `p = 5` (`ν = 2`) and `p = 7` (`ν = 3`) with machine-checked
   proofs of `IsPrime p`, `5 ≤ p`, and `IsNonSquareMod p ν`.
-/

namespace NonlocalMagic.NonVacuity

open NonlocalMagic.Pillar1
open NonlocalMagic.Pillar2
open NonlocalMagic.Pillar3
open NonlocalMagic.Pillar4

/-! ## Pillar I Non-Vacuity Witness -/

public theorem pillar1_nonvacuous_witness :
    ∃ a0 a1 a2 a3, 1 ≤ a0 ∧ a0 ≤ a1 ∧ a1 ≤ a2 ∧ a2 ≤ a3 ∧ a3 ≤ 2 ^ 6 ∧
      B20 43 43 43 43 43 43 43 43 = a0 * a1 * a2 * a3 ∧
      F4 6 a0 a1 a2 a3 ≤ N_CB 6 43 43 43 43 43 43 43 43 :=
  thm_ag32_matroid_reduction 6 43 43 43 43 43 43 43 43
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-! ## Pillar II Non-Vacuity Witness -/

@[expose] public def cbFeasibleP (qi : Nat) : Int :=
  if isCBQuad (quad7At qi) then 1 else 0

private theorem cbFeasibleP_rows_ok :
    (List.range 119).all (fun r =>
      decide (sumRangeInt 35 (fun qi => (rowEntry r qi : Int) * cbFeasibleP qi) ≤ (rowRhs r : Int))) = true := by
  decide

public theorem pillar2_nonvacuous_witness :
    sumRangeInt 35 (fun qi => (monoQuadCoeff 1 1 1 1 (quad7At qi) : Int) * cbFeasibleP qi) ≤
      1 * ((fano7CertAt 0).2.1 : Int) := by
  have hmono : (fano7CertAt 0).1 = (1, 1, 1, 1) := by decide
  have h0 : ∀ qi, qi < 35 → 0 ≤ cbFeasibleP qi := by
    intro qi _; unfold cbFeasibleP; split <;> omega
  have hrows : ∀ r, r < 119 → sumRangeInt 35 (fun qi => (rowEntry r qi : Int) * cbFeasibleP qi) ≤ 1 * (rowRhs r : Int) := by
    intro r hr
    have hall := List.all_eq_true.mp cbFeasibleP_rows_ok r (List.mem_range.mpr hr)
    have hle := of_decide_eq_true hall
    omega
  have h := fano7_dual_soundness cbFeasibleP 1 h0 hrows (fano7CertAt 0) (thm_fano7_all_210_duals_valid 0 (by decide))
  rw [hmono] at h
  exact h

/-- Non-trivial Fano-7 non-vacuity witness at `fano7CertAt 40`: monomial `(1,2,4,5)`,
    strictly positive `cb_val = 2`, and non-empty denominator-12 duals `[(5,12), (35,12)]`. -/
public theorem pillar2_nontrivial_nonvacuous_witness :
    (fano7CertAt 40).2.1 = 2 ∧
    sumRangeInt 35 (fun qi => (monoQuadCoeff 1 2 4 5 (quad7At qi) : Int) * cbFeasibleP qi) ≤
      1 * ((fano7CertAt 40).2.1 : Int) := by
  have hcb : (fano7CertAt 40).2.1 = 2 := by decide
  have hmono : (fano7CertAt 40).1 = (1, 2, 4, 5) := by decide
  have h0 : ∀ qi, qi < 35 → 0 ≤ cbFeasibleP qi := by
    intro qi _; unfold cbFeasibleP; split <;> omega
  have hrows : ∀ r, r < 119 → sumRangeInt 35 (fun qi => (rowEntry r qi : Int) * cbFeasibleP qi) ≤ 1 * (rowRhs r : Int) := by
    intro r hr
    have hall := List.all_eq_true.mp cbFeasibleP_rows_ok r (List.mem_range.mpr hr)
    have hle := of_decide_eq_true hall
    omega
  have h := fano7_dual_soundness cbFeasibleP 1 h0 hrows (fano7CertAt 40) (thm_fano7_all_210_duals_valid 40 (by decide))
  rw [hmono] at h
  exact ⟨hcb, h⟩

public theorem pillar2_d8_closure_nonvacuous : (2 : Int) = 2 * 1 :=
  thm_d8_quasispin_pair5_closure 1 0 2 (by decide) rfl

/-! ## Pillar III Non-Vacuity: Concrete Zero-Mathlib Field `QRat` (`ℚ`), `3-4-5` `Orth3`, & `φ(x) = x²` -/

public structure QPair where
  num : Int
  den : Int
  den_pos : 0 < den

@[expose] public def qEquiv (a b : QPair) : Prop := a.num * b.den = b.num * a.den

public theorem qEquiv_refl (a : QPair) : qEquiv a a := rfl
public theorem qEquiv_symm {a b : QPair} (h : qEquiv a b) : qEquiv b a := h.symm
public theorem qEquiv_trans {a b c : QPair} (h1 : qEquiv a b) (h2 : qEquiv b c) : qEquiv a c := by
  unfold qEquiv at *
  have hb : b.den ≠ 0 := by have := b.den_pos; omega
  have hmul : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den = (a.num * b.den) * c.den := by rw [Int.mul_right_comm]
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by rw [Int.mul_right_comm]
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = (c.num * a.den) * b.den := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hb hmul

public instance qSetoid : Setoid QPair where
  r := qEquiv
  iseqv := ⟨qEquiv_refl, qEquiv_symm, qEquiv_trans⟩

public abbrev QRat := Quotient qSetoid

@[expose] public def mkQ (n d : Int) (hd : 0 < d) : QRat := Quotient.mk qSetoid ⟨n, d, hd⟩

@[expose] public def qZero : QRat := mkQ 0 1 (by decide)
@[expose] public def qOne : QRat := mkQ 1 1 (by decide)

@[expose] public def qAddRaw (a b : QPair) : QPair :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

@[expose] public def qNegRaw (a : QPair) : QPair := ⟨-a.num, a.den, a.den_pos⟩

@[expose] public def qMulRaw (a b : QPair) : QPair :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

@[expose] public def qInvRaw (a : QPair) : QPair :=
  if h : 0 < a.num then ⟨a.den, a.num, h⟩
  else if h2 : a.num < 0 then ⟨-a.den, -a.num, by omega⟩
  else ⟨0, 1, by decide⟩

@[expose] public def qAdd : QRat → QRat → QRat :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (qAddRaw a b)) (by
    intro a1 b1 a2 b2 ha hb
    apply Quotient.sound
    change (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den) =
           (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den)
    have ea : a1.num * a2.den = a2.num * a1.den := ha
    have eb : b1.num * b2.den = b2.num * b1.den := hb
    rw [Int.add_mul, Int.add_mul]
    have t1 : a1.num * b1.den * (a2.den * b2.den) = a2.num * b2.den * (a1.den * b1.den) := by
      calc a1.num * b1.den * (a2.den * b2.den)
          = (a1.num * a2.den) * (b1.den * b2.den) := by rw [Int.mul_assoc, ← Int.mul_assoc b1.den, Int.mul_comm b1.den a2.den, Int.mul_assoc, ← Int.mul_assoc]
        _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ea]
        _ = a2.num * b2.den * (a1.den * b1.den) := by rw [Int.mul_comm b1.den b2.den, Int.mul_assoc, ← Int.mul_assoc a1.den, Int.mul_comm a1.den b2.den, Int.mul_assoc, ← Int.mul_assoc]
    have t2 : b1.num * a1.den * (a2.den * b2.den) = b2.num * a2.den * (a1.den * b1.den) := by
      calc b1.num * a1.den * (a2.den * b2.den)
          = (b1.num * b2.den) * (a1.den * a2.den) := by rw [Int.mul_comm a2.den b2.den, Int.mul_assoc, ← Int.mul_assoc a1.den, Int.mul_comm a1.den b2.den, Int.mul_assoc, ← Int.mul_assoc]
        _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [eb]
        _ = b2.num * a2.den * (a1.den * b1.den) := by rw [Int.mul_comm a1.den a2.den, Int.mul_assoc, ← Int.mul_assoc b1.den, Int.mul_comm b1.den a2.den, Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm b1.den a1.den]
    rw [t1, t2])

@[expose] public def qNeg : QRat → QRat :=
  Quotient.lift (fun a => Quotient.mk qSetoid (qNegRaw a)) (by
    intro a b h; apply Quotient.sound
    change (-a.num) * b.den = (-b.num) * a.den
    have he : a.num * b.den = b.num * a.den := h
    rw [Int.neg_mul, Int.neg_mul, he])

@[expose] public def qMul : QRat → QRat → QRat :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (qMulRaw a b)) (by
    intro a1 b1 a2 b2 ha hb
    apply Quotient.sound
    change (a1.num * b1.num) * (a2.den * b2.den) = (a2.num * b2.num) * (a1.den * b1.den)
    have ea : a1.num * a2.den = a2.num * a1.den := ha
    have eb : b1.num * b2.den = b2.num * b1.den := hb
    calc a1.num * b1.num * (a2.den * b2.den)
        = (a1.num * a2.den) * (b1.num * b2.den) := by rw [Int.mul_assoc, ← Int.mul_assoc b1.num, Int.mul_comm b1.num a2.den, Int.mul_assoc, ← Int.mul_assoc]
      _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ea, eb]
      _ = a2.num * b2.num * (a1.den * b1.den) := by rw [Int.mul_assoc, ← Int.mul_assoc a1.den, Int.mul_comm a1.den b2.num, Int.mul_assoc, ← Int.mul_assoc])

@[expose] public def qInv : QRat → QRat :=
  Quotient.lift (fun a => Quotient.mk qSetoid (qInvRaw a)) (by
    intro a b h; apply Quotient.sound
    have he : a.num * b.den = b.num * a.den := h
    have ha_d : 0 < a.den := a.den_pos
    have hb_d : 0 < b.den := b.den_pos
    unfold qInvRaw
    by_cases h1 : 0 < a.num
    · have hb1 : 0 < b.num := by
        have hpos : 0 < b.num * a.den := by rw [← he]; exact Int.mul_pos h1 hb_d
        match Int.lt_trichotomy b.num 0 with
        | Or.inr (Or.inr hp) => exact hp
        | Or.inr (Or.inl hz) => rw [hz] at hpos; simp at hpos
        | Or.inl hn => have : b.num * a.den < 0 := Int.mul_neg_of_neg_of_pos hn ha_d; omega
      simp only [h1, hb1, dite_true]
      change a.den * b.num = b.den * a.num
      rw [Int.mul_comm a.den b.num, Int.mul_comm b.den a.num, he]
    · by_cases h2 : a.num < 0
      · have hb1 : ¬(0 < b.num) := by
          intro hp; have : 0 < b.num * a.den := Int.mul_pos hp ha_d
          have : a.num * b.den < 0 := Int.mul_neg_of_neg_of_pos h2 hb_d; omega
        have hb2 : b.num < 0 := by
          have hneg : b.num * a.den < 0 := by rw [← he]; exact Int.mul_neg_of_neg_of_pos h2 hb_d
          match Int.lt_trichotomy b.num 0 with
          | Or.inl hn => exact hn
          | Or.inr (Or.inl hz) => rw [hz] at hneg; simp at hneg
          | Or.inr (Or.inr hp) => have : 0 < b.num * a.den := Int.mul_pos hp ha_d; omega
        simp only [h1, h2, hb1, hb2, dite_false, dite_true]
        change (-a.den) * (-b.num) = (-b.den) * (-a.num)
        rw [Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm a.den b.num, Int.mul_comm b.den a.num, he]
      · have ha0 : a.num = 0 := by omega
        have hb0 : b.num = 0 := by
          rw [ha0, Int.zero_mul] at he
          rcases Int.mul_eq_zero.mp he.symm with hbn | had
          · exact hbn
          · omega
        simp only [ha0, hb0, Int.lt_irrefl, dite_false]
        exact qEquiv_refl _)

@[expose] public def qLe : QRat → QRat → Prop :=
  Quotient.lift₂ (fun a b => a.num * b.den ≤ b.num * a.den) (by
    intro a1 b1 a2 b2 ha hb
    apply propext
    have ea : a1.num * a2.den = a2.num * a1.den := ha
    have eb : b1.num * b2.den = b2.num * b1.den := hb
    have hpos1 : 0 < a2.den * b2.den := Int.mul_pos a2.den_pos b2.den_pos
    have hpos2 : 0 < a1.den * b1.den := Int.mul_pos a1.den_pos b1.den_pos
    have hL : (a1.num * b1.den) * (a2.den * b2.den) = (a2.num * b2.den) * (a1.den * b1.den) := by
      calc a1.num * b1.den * (a2.den * b2.den)
          = (a1.num * a2.den) * (b1.den * b2.den) := by rw [Int.mul_assoc, ← Int.mul_assoc b1.den, Int.mul_comm b1.den a2.den, Int.mul_assoc, ← Int.mul_assoc]
        _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ea]
        _ = a2.num * b2.den * (a1.den * b1.den) := by rw [Int.mul_comm b1.den b2.den, Int.mul_assoc, ← Int.mul_assoc a1.den, Int.mul_comm a1.den b2.den, Int.mul_assoc, ← Int.mul_assoc]
    have hR : (b1.num * a1.den) * (a2.den * b2.den) = (b2.num * a2.den) * (a1.den * b1.den) := by
      calc b1.num * a1.den * (a2.den * b2.den)
          = (b1.num * b2.den) * (a1.den * a2.den) := by rw [Int.mul_comm a2.den b2.den, Int.mul_assoc, ← Int.mul_assoc a1.den, Int.mul_comm a1.den b2.den, Int.mul_assoc, ← Int.mul_assoc]
        _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [eb]
        _ = b2.num * a2.den * (a1.den * b1.den) := by rw [Int.mul_comm a1.den a2.den, Int.mul_assoc, ← Int.mul_assoc b1.den, Int.mul_comm b1.den a2.den, Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm b1.den a1.den]
    constructor
    · intro h
      have hm : (a1.num * b1.den) * (a2.den * b2.den) ≤ (b1.num * a1.den) * (a2.den * b2.den) :=
        Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos1)
      rw [hL, hR] at hm
      exact Int.le_of_mul_le_mul_right hm hpos2
    · intro h
      have hm : (a2.num * b2.den) * (a1.den * b1.den) ≤ (b2.num * a2.den) * (a1.den * b1.den) :=
        Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos2)
      rw [← hL, ← hR] at hm
      exact Int.le_of_mul_le_mul_right hm hpos1)

/-- Concrete zero-Mathlib `LinOrdField` instance on `QRat` (`ℚ`), proving Pillar III is non-vacuous! -/
public instance instLinOrdFieldQRat : LinOrdField QRat where
  zero := qZero
  one := qOne
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  le := qLe
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound
    change ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) =
           (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) * (a.den * b.den * c.den)
    have h1 : (a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den) =
              a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den := by
      simp only [Int.add_mul, Int.mul_assoc]
      have c1 : b.num * (a.den * c.den) = b.num * (c.den * a.den) := by rw [Int.mul_comm a.den c.den]
      have c2 : c.num * (a.den * b.den) = c.num * (b.den * a.den) := by rw [Int.mul_comm a.den b.den]
      rw [c1, c2, Int.add_assoc]
    rw [h1, Int.mul_assoc a.den b.den c.den]
  add_comm := fun x y => Quotient.inductionOn₂ x y fun a b => by
    apply Quotient.sound
    change (a.num * b.den + b.num * a.den) * (b.den * a.den) = (b.num * a.den + a.num * b.den) * (a.den * b.den)
    rw [Int.add_comm (a.num * b.den), Int.mul_comm b.den a.den]
  zero_add := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    change (0 * a.den + a.num * 1) * a.den = a.num * (1 * a.den)
    simp
  add_neg := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    change (a.num * a.den + (-a.num) * a.den) * 1 = 0 * (a.den * a.den)
    rw [Int.neg_mul, Int.add_right_neg]; simp
  mul_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound
    change a.num * b.num * c.num * (a.den * (b.den * c.den)) = a.num * (b.num * c.num) * (a.den * b.den * c.den)
    rw [Int.mul_assoc a.num, Int.mul_assoc a.den]
  mul_comm := fun x y => Quotient.inductionOn₂ x y fun a b => by
    apply Quotient.sound
    change a.num * b.num * (b.den * a.den) = b.num * a.num * (a.den * b.den)
    rw [Int.mul_comm a.num b.num, Int.mul_comm b.den a.den]
  one_mul := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    change 1 * a.num * a.den = a.num * (1 * a.den)
    simp
  left_distrib := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound
    change (a.num * (b.num * c.den + c.num * b.den)) * ((a.den * b.den) * (a.den * c.den)) =
           ((a.num * b.num) * (a.den * c.den) + (a.num * c.num) * (a.den * b.den)) * (a.den * (b.den * c.den))
    have e1 : a.num * (b.num * c.den + c.num * b.den) * (a.den * b.den * (a.den * c.den)) =
              a.num * b.num * c.den * (a.den * b.den * (a.den * c.den)) +
              a.num * c.num * b.den * (a.den * b.den * (a.den * c.den)) := by
      rw [Int.mul_add, Int.add_mul, Int.mul_assoc a.num b.num, Int.mul_assoc a.num c.num]
    have e2 : (a.num * b.num * (a.den * c.den) + a.num * c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) =
              a.num * b.num * (a.den * c.den) * (a.den * (b.den * c.den)) +
              a.num * c.num * (a.den * b.den) * (a.den * (b.den * c.den)) := by
      rw [Int.add_mul]
    rw [e1, e2]; congr 1
    · ac_rfl
    · ac_rfl
  mul_inv := fun x hx => Quotient.inductionOn x (fun a ha => by
    apply Quotient.sound
    have hnz : a.num ≠ 0 := by
      intro hz; apply ha; apply Quotient.sound; change a.num * 1 = 0 * a.den; simp [hz]
    unfold qInvRaw
    by_cases h1 : 0 < a.num
    · simp only [h1, dite_true]
      change (a.num * a.den) * 1 = 1 * (a.den * a.num)
      rw [Int.mul_one, Int.one_mul, Int.mul_comm]
    · have h2 : a.num < 0 := by omega
      simp only [h1, h2, dite_false, dite_true]
      change (a.num * (-a.den)) * 1 = 1 * (a.den * (-a.num))
      rw [Int.mul_one, Int.one_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm]) hx
  le_refl := fun x => Quotient.inductionOn x fun a => Int.le_refl _
  le_trans := fun x y z => Quotient.inductionOn₃ x y z fun a b c h1 h2 => by
    change a.num * b.den ≤ b.num * a.den at h1
    change b.num * c.den ≤ c.num * b.den at h2
    change a.num * c.den ≤ c.num * a.den
    have hm1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt c.den_pos)
    have hm2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt a.den_pos)
    have e1 : a.num * b.den * c.den = (a.num * c.den) * b.den := by rw [Int.mul_right_comm]
    have e2 : b.num * a.den * c.den = b.num * c.den * a.den := by rw [Int.mul_right_comm]
    have e3 : c.num * b.den * a.den = (c.num * a.den) * b.den := by rw [Int.mul_right_comm]
    rw [e1, e2] at hm1; rw [e3] at hm2
    exact Int.le_of_mul_le_mul_right (Int.le_trans hm1 hm2) b.den_pos
  le_total := fun x y => Quotient.inductionOn₂ x y fun a b => Int.le_total _ _
  add_le_add_left := fun x y z => Quotient.inductionOn₃ x y z fun a b c h => by
    change a.num * b.den ≤ b.num * a.den at h
    change (c.num * a.den + a.num * c.den) * (c.den * b.den) ≤ (c.num * b.den + b.num * c.den) * (c.den * a.den)
    rw [Int.add_mul, Int.add_mul]
    have eq1 : c.num * a.den * (c.den * b.den) = c.num * b.den * (c.den * a.den) := by
      simp only [Int.mul_assoc]; rw [Int.mul_left_comm a.den c.den, Int.mul_left_comm b.den c.den, Int.mul_comm a.den b.den]
    have hpos : 0 ≤ c.den * c.den := Int.le_of_lt (Int.mul_pos c.den_pos c.den_pos)
    have hm := Int.mul_le_mul_of_nonneg_right h hpos
    have eL : a.num * c.den * (c.den * b.den) = a.num * b.den * (c.den * c.den) := by ac_rfl
    have eR : b.num * c.den * (c.den * a.den) = b.num * a.den * (c.den * c.den) := by ac_rfl
    rw [eq1, eL, eR]; exact Int.add_le_add_left hm _
  mul_nonneg := fun x y => Quotient.inductionOn₂ x y fun a b ha hb => by
    change 0 * a.den ≤ a.num * 1 at ha
    change 0 * b.den ≤ b.num * 1 at hb
    change 0 * (a.den * b.den) ≤ a.num * b.num * 1
    simp only [Int.zero_mul, Int.mul_one] at ha hb ⊢
    exact Int.mul_nonneg ha hb
  zero_lt_one := ⟨by change (0 : Int) * 1 ≤ 1 * 1; decide, by
    intro h; have hq := Quotient.exact h; change (0 : Int) * 1 = 1 * 1 at hq; omega⟩

/-- Concrete non-trivial `3-4-5` Pythagorean rotation in `O(3, ℚ)`! -/
@[expose] public def rot345 : Orth3 QRat where
  e := fun i j =>
    match i.val, j.val with
    | 0, 0 => mkQ 3 5 (by decide)
    | 0, 1 => mkQ (-4) 5 (by decide)
    | 1, 0 => mkQ 4 5 (by decide)
    | 1, 1 => mkQ 3 5 (by decide)
    | 2, 2 => mkQ 1 1 (by decide)
    | _, _ => mkQ 0 1 (by decide)
  row_norm := fun ⟨i, hi⟩ => by
    match i, hi with
    | 0, _ => apply Quotient.sound; rfl
    | 1, _ => apply Quotient.sound; rfl
    | 2, _ => apply Quotient.sound; rfl
  col_norm := fun ⟨j, hj⟩ => by
    match j, hj with
    | 0, _ => apply Quotient.sound; rfl
    | 1, _ => apply Quotient.sound; rfl
    | 2, _ => apply Quotient.sound; rfl
  row_orth := fun ⟨i, hi⟩ ⟨k, hk⟩ hne => by
    match i, hi, k, hk with
    | 0, _, 0, _ => exact absurd rfl hne
    | 1, _, 1, _ => exact absurd rfl hne
    | 2, _, 2, _ => exact absurd rfl hne
    | 0, _, 1, _ => apply Quotient.sound; rfl
    | 0, _, 2, _ => apply Quotient.sound; rfl
    | 1, _, 0, _ => apply Quotient.sound; rfl
    | 1, _, 2, _ => apply Quotient.sound; rfl
    | 2, _, 0, _ => apply Quotient.sound; rfl
    | 2, _, 1, _ => apply Quotient.sound; rfl
  col_orth := fun ⟨j, hj⟩ ⟨l, hl⟩ hne => by
    match j, hj, l, hl with
    | 0, _, 0, _ => exact absurd rfl hne
    | 1, _, 1, _ => exact absurd rfl hne
    | 2, _, 2, _ => exact absurd rfl hne
    | 0, _, 1, _ => apply Quotient.sound; rfl
    | 0, _, 2, _ => apply Quotient.sound; rfl
    | 1, _, 0, _ => apply Quotient.sound; rfl
    | 1, _, 2, _ => apply Quotient.sound; rfl
    | 2, _, 0, _ => apply Quotient.sound; rfl
    | 2, _, 1, _ => apply Quotient.sound; rfl

public theorem pillar3_orth3_nonvacuous :
    fle (fadd (fsq (blochT rot345 rot345 (mkQ 4 5 (by decide)) 0 0))
              (fsq (blochT rot345 rot345 (mkQ 4 5 (by decide)) 1 1)))
        (fadd fone (fsq (mkQ 4 5 (by decide)))) := by
  have hst : fadd (fsq (mkQ 3 5 (by decide))) (fsq (mkQ 4 5 (by decide))) = fone := by
    apply Quotient.sound; rfl
  exact blochT_any_two_le rot345 rot345 hst 0 0 1 1 (by decide)

/-! ## Pillar IV Non-Vacuity: Concrete Primes `p = 5` (`ν = 2`) and `p = 7` (`ν = 3`) -/

private theorem check_isPrime_aux (p : Nat) (hge : 2 ≤ p)
    (hdiv : (List.range (p - 2)).all (fun k => decide (¬ ((k + 2) ∣ p))) = true) :
    IsPrime p := by
  refine ⟨hge, fun d hd => ?_⟩
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases hp : d = p
    · exact Or.inr hp
    · have hd_pos : 0 < d := by
        cases d with
        | zero => rcases hd with ⟨k, hk⟩; simp at hk; omega
        | succ m => exact Nat.succ_pos m
      have hd_le : d ≤ p := Nat.le_of_dvd (by omega) hd
      have hk_lt : d - 2 < p - 2 := by omega
      have hmem := List.all_eq_true.mp hdiv (d - 2) (List.mem_range.mpr hk_lt)
      have hndvd : ¬ ((d - 2 + 2) ∣ p) := of_decide_eq_true hmem
      have heq : d - 2 + 2 = d := by omega
      rw [heq] at hndvd
      exact absurd hd hndvd

public theorem isPrime_5 : IsPrime 5 := check_isPrime_aux 5 (by decide) (by decide)
public theorem isPrime_7 : IsPrime 7 := check_isPrime_aux 7 (by decide) (by decide)

private theorem isNonSquare_5_2 : IsNonSquareMod 5 2 := by
  refine ⟨by decide, fun x h => ?_⟩
  have hmod : ((x % 5) * (x % 5) - 2) % 5 = 0 := by
    have h1 : (x * x - 2) % 5 = 0 := Int.emod_eq_zero_of_dvd h
    have h2 : (x * x) % 5 = ((x % 5) * (x % 5)) % 5 := by rw [Int.mul_emod]
    omega
  have hr_ge : 0 ≤ x % 5 := Int.emod_nonneg x (by decide)
  have hr_lt : x % 5 < 5 := Int.emod_lt_of_pos x (by decide)
  have interval_cases_5 : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases interval_cases_5 with r | r | r | r | r <;> rw [r] at hmod <;> omega

private theorem isNonSquare_7_3 : IsNonSquareMod 7 3 := by
  refine ⟨by decide, fun x h => ?_⟩
  have hmod : ((x % 7) * (x % 7) - 3) % 7 = 0 := by
    have h1 : (x * x - 3) % 7 = 0 := Int.emod_eq_zero_of_dvd h
    have h2 : (x * x) % 7 = ((x % 7) * (x % 7)) % 7 := by rw [Int.mul_emod]
    omega
  have hr_ge : 0 ≤ x % 7 := Int.emod_nonneg x (by decide)
  have hr_lt : x % 7 < 7 := Int.emod_lt_of_pos x (by decide)
  have hcases : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
  rcases hcases with r | r | r | r | r | r | r <;> rw [r] at hmod <;> omega

public theorem pillar4_p5_nonvacuous :
    ∀ a0 a1 h0 h1 : Int, ¬(((5 : Nat) : Int) ∣ a0 ∧ ((5 : Nat) : Int) ∣ a1) →
      ((5 : Nat) : Int) ∣ hessLin0 2 a0 a1 h0 h1 → ((5 : Nat) : Int) ∣ hessLin1 2 a0 a1 h0 h1 →
      ((5 : Nat) : Int) ∣ h0 ∧ ((5 : Nat) : Int) ∣ h1 :=
  fun _ _ _ _ => thm_cubic_hessian_nondegenerate isPrime_5 (by decide) isNonSquare_5_2

public theorem pillar4_p7_nonvacuous :
    ∀ a0 a1 h0 h1 : Int, ¬(((7 : Nat) : Int) ∣ a0 ∧ ((7 : Nat) : Int) ∣ a1) →
      ((7 : Nat) : Int) ∣ hessLin0 3 a0 a1 h0 h1 → ((7 : Nat) : Int) ∣ hessLin1 3 a0 a1 h0 h1 →
      ((7 : Nat) : Int) ∣ h0 ∧ ((7 : Nat) : Int) ∣ h1 :=
  fun _ _ _ _ => thm_cubic_hessian_nondegenerate isPrime_7 (by decide) isNonSquare_7_3

/-! ## v2.0 Non-Vacuity Witnesses: Pillar II Operator Reduction, Pillar III Multi-Copy Kronecker, Pillar IV Non-Prime `𝔽_{25}` -/

private theorem cbFeasibleP_block_rows_ok :
    (List.range 35).all (fun r => decide (sumRangeInt 35 (fun qi => (rowEntry r qi : Int) * cbFeasibleP qi) ≤ 1)) = true ∧
    (List.range 21).all (fun k => decide (sumRangeInt 35 (fun qi => (rowEntry (35 + k) qi : Int) * cbFeasibleP qi) ≤ 1)) = true ∧
    (List.range 42).all (fun k => decide (sumRangeInt 35 (fun qi => (rowEntry (56 + k) qi : Int) * cbFeasibleP qi) ≤ 2)) = true ∧
    (List.range 21).all (fun k => decide (sumRangeInt 35 (fun qi => (rowEntry (98 + k) qi : Int) * cbFeasibleP qi) ≤ 2)) = true := by
  decide

/-- Non-vacuity witness for `thm_fano7_operator_reduction`: all four geometric operator bounds
    (`HasOneHoleBound`, `HasFivePlaneBound`, `HasBlossom6Bound`, `HasPair5Bound`) are jointly
    satisfied by `cbFeasibleP` at `q = 1` with strictly positive monomial weight `w(40) = 1`. -/
public theorem pillar2_operator_reduction_nonvacuous :
    let w : Nat → Int := fun i => if i == 40 then 1 else 0
    sumRangeInt 210 (fun i =>
      let m := (fano7CertAt i).1
      w i * sumRangeInt 35 (fun qi => (monoQuadCoeff m.1 m.2.1 m.2.2.1 m.2.2.2 (quad7At qi) : Int) * cbFeasibleP qi))
    ≤ 1 * sumRangeInt 210 (fun i => w i * ((fano7CertAt i).2.1 : Int)) := by
  intro w
  have h0 : ∀ qi, qi < 35 → 0 ≤ cbFeasibleP qi := by intro qi _; unfold cbFeasibleP; split <;> omega
  have hw : ∀ i, i < 210 → 0 ≤ w i := by intro i _; dsimp [w]; split <;> omega
  have h1 : HasOneHoleBound cbFeasibleP 1 := fun r hr =>
    of_decide_eq_true (List.all_eq_true.mp cbFeasibleP_block_rows_ok.1 r (List.mem_range.mpr hr))
  have h2 : HasFivePlaneBound cbFeasibleP 1 := fun r hlo hhi => by
    have h := of_decide_eq_true (List.all_eq_true.mp cbFeasibleP_block_rows_ok.2.1 (r - 35) (List.mem_range.mpr (by omega)))
    have heq : 35 + (r - 35) = r := by omega
    simpa [heq] using h
  have h3 : HasBlossom6Bound cbFeasibleP 1 := fun r hlo hhi => by
    have h := of_decide_eq_true (List.all_eq_true.mp cbFeasibleP_block_rows_ok.2.2.1 (r - 56) (List.mem_range.mpr (by omega)))
    have heq : 56 + (r - 56) = r := by omega
    simpa [heq] using h
  have h4 : HasPair5Bound cbFeasibleP 1 := fun r hlo hhi => by
    have h := of_decide_eq_true (List.all_eq_true.mp cbFeasibleP_block_rows_ok.2.2.2 (r - 98) (List.mem_range.mpr (by omega)))
    have heq : 98 + (r - 98) = r := by omega
    simpa [heq] using h
  exact thm_fano7_operator_reduction cbFeasibleP 1 w h0 hw h1 h2 h3 h4

/-- Concrete non-trivial `MajPair QRat`: `x = (3/5, 2/5) ≺ y = (1, 0)`. -/
@[expose] public def majPair35 : MajPair QRat where
  len := 2
  x := fun i => if i == 0 then mkQ 3 5 (by decide) else mkQ 2 5 (by decide)
  y := fun i => if i == 0 then mkQ 1 1 (by decide) else mkQ 0 1 (by decide)
  x_nn := fun i hi => by
    match i, hi with
    | 0, _ => change (0 : Int) * 5 ≤ 3 * 1; decide
    | 1, _ => change (0 : Int) * 5 ≤ 2 * 1; decide
  y_nn := fun i hi => by
    match i, hi with
    | 0, _ => change (0 : Int) * 1 ≤ 1 * 1; decide
    | 1, _ => change (0 : Int) * 1 ≤ 0 * 1; decide
  x_anti := fun i hi => by
    match i, hi with
    | 0, _ => change (2 : Int) * 5 ≤ 3 * 5; decide
  part_le := fun k hk => by
    match k, hk with
    | 0, _ => change (0 : Int) * 1 ≤ 0 * 1; decide
    | 1, _ => change ((0 : Int) * 5 + 3 * 1) * (1 * 1) ≤ ((0 : Int) * 1 + 1 * 1) * (1 * 5); decide
    | 2, _ => change (((0 : Int) * 5 + 3 * 1) * 5 + 2 * (1 * 5)) * ((1 * 1) * 1) ≤ (((0 : Int) * 1 + 1 * 1) * 1 + 0 * (1 * 1)) * ((1 * 5) * 5); decide
  tot_eq := by apply Quotient.sound; rfl

/-- Non-vacuity witness for `thm_multi_copy_kronecker_karamata` + `powerConvex 3` (`α = 3`, `M = 2` copies over `ℚ`)! -/
public theorem pillar3_kronecker_nonvacuous :
    fle (kronSum ([majPair35, majPair35].map fun p => (p.len, p.x)) (powerConvex (F := QRat) 3 (by decide)).phi)
        (kronSum ([majPair35, majPair35].map fun p => (p.len, p.y)) (powerConvex (F := QRat) 3 (by decide)).phi) :=
  thm_multi_copy_kronecker_karamata (powerConvex (F := QRat) 3 (by decide)) [majPair35, majPair35]

/-- Non-vacuity witness for `thm_finfield_cubic_hessian_nondegenerate` & `thm_finfield_cubic_schmidt_orthogonality`
    on the concrete non-prime Galois field `𝔽_{25} = 𝔽_5[u]/(u² - 2)` (`q = 25`, `ν = u`)! -/
public theorem pillar4_f25_nonvacuous :
    (∀ a0 a1 h0 h1 : F25, ¬ (a0 = kzero ∧ a1 = kzero) →
      khessLin0 f25Nu a0 a1 h0 h1 = kzero → khessLin1 f25Nu a0 a1 h0 h1 = kzero →
      h0 = kzero ∧ h1 = kzero) ∧
    (∀ x1 y1 : F25,
      kmul (kmul kthree f25Nu) (ksub (kmul x1 x1) (kmul y1 y1)) = kzero ↔ (x1 = y1 ∨ x1 = kneg y1)) :=
  ⟨fun _ _ _ _ => thm_finfield_cubic_hessian_nondegenerate thm_f25_nu_nonsquare,
   fun x1 y1 => thm_finfield_cubic_schmidt_orthogonality thm_f25_nu_nonsquare x1 y1⟩

end NonlocalMagic.NonVacuity
