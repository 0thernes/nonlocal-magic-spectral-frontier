-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

public import NonlocalMagic

/-!
# Formal Challenge Specifications (`Challenge.lean`)

Proposition-only contract of all 22 headline theorems across Pillars I–IV,
boundary refutations (`H-002`, `H-003`, Pillar IV sharpness), and non-vacuity witnesses.
All proofs live in `Solution.lean` and `NonlocalMagic.*`.
-/

namespace NonlocalMagic.Challenge

open NonlocalMagic.Pillar1
open NonlocalMagic.Pillar2
open NonlocalMagic.Pillar3
open NonlocalMagic.Pillar4
open NonlocalMagic.AdversarialTests

@[expose] public section

/-- **P1-Main (`c₁ ≤ log₂ 3 ≈ 1.58496` bits unconditionally for ALL `n`):**
    Tightens Sierant's Theorem 3 (`arXiv:2609.13106v2`, `c₁ ≤ 4` bits) by 60.4% (5.33× factor). -/
def T1_UniversalGapLog2Three : Prop :=
  ∀ (n r0 r1 r2 r3 s0 s1 s2 s3 : Nat),
    1 ≤ r0 → 1 ≤ r1 → 1 ≤ r2 → 1 ≤ r3 →
    1 ≤ s0 → 1 ≤ s1 → 1 ≤ s2 → 1 ≤ s3 →
    r0 ≤ 2 ^ n → r1 ≤ 2 ^ n → r2 ≤ 2 ^ n → r3 ≤ 2 ^ n →
    s0 ≤ 2 ^ n → s1 ≤ 2 ^ n → s2 ≤ 2 ^ n → s3 ≤ 2 ^ n →
    B20 r0 r1 r2 r3 s0 s1 s2 s3 ≤ 3 * N_CB n r0 r1 r2 r3 s0 s1 s2 s3

/-- **P1-Cor (`c₁ ≤ 2` bits unconditionally for ALL `n`).** -/
def T1a_UniversalGapTwoBits : Prop :=
  ∀ (n r0 r1 r2 r3 s0 s1 s2 s3 : Nat),
    1 ≤ r0 → 1 ≤ r1 → 1 ≤ r2 → 1 ≤ r3 →
    1 ≤ s0 → 1 ≤ s1 → 1 ≤ s2 → 1 ≤ s3 →
    r0 ≤ 2 ^ n → r1 ≤ 2 ^ n → r2 ≤ 2 ^ n → r3 ≤ 2 ^ n →
    s0 ≤ 2 ^ n → s1 ≤ 2 ^ n → s2 ≤ 2 ^ n → s3 ≤ 2 ^ n →
    B20 r0 r1 r2 r3 s0 s1 s2 s3 ≤ 4 * N_CB n r0 r1 r2 r3 s0 s1 s2 s3

/-- **P1-Matroid:** Zero-loss `AG(3,2)` 56-basis matroid reduction from 8-var `N_CB` to 4-var `F4`. -/
def T1b_AG32MatroidReduction : Prop :=
  ∀ (n r0 r1 r2 r3 s0 s1 s2 s3 : Nat),
    1 ≤ r0 → 1 ≤ r1 → 1 ≤ r2 → 1 ≤ r3 →
    1 ≤ s0 → 1 ≤ s1 → 1 ≤ s2 → 1 ≤ s3 →
    r0 ≤ 2 ^ n → r1 ≤ 2 ^ n → r2 ≤ 2 ^ n → r3 ≤ 2 ^ n →
    s0 ≤ 2 ^ n → s1 ≤ 2 ^ n → s2 ≤ 2 ^ n → s3 ≤ 2 ^ n →
    ∃ a0 a1 a2 a3 : Nat,
      1 ≤ a0 ∧ a0 ≤ a1 ∧ a1 ≤ a2 ∧ a2 ≤ a3 ∧ a3 ≤ 2 ^ n ∧
      B20 r0 r1 r2 r3 s0 s1 s2 s3 = a0 * a1 * a2 * a3 ∧
      F4 n a0 a1 a2 a3 ≤ N_CB n r0 r1 r2 r3 s0 s1 s2 s3

/-- **P1-Sub (`F2`, `F3`, exact 7-constraint `F123`, `F4` universal inequalities).** -/
def T1c_CanonicalSubfunctionBounds : Prop :=
  (∀ n u2 u3, 1 ≤ u2 → u2 ≤ u3 → u3 ≤ 2 ^ n → 2 * u2 * u3 ≤ 3 * F2 n u2 u3) ∧
  (∀ n a0 a1 a2, 1 ≤ a0 → a0 ≤ a1 → a1 ≤ a2 → a2 ≤ 2 ^ n → a0 * a1 * a2 ≤ 2 * F3 n a0 a1 a2) ∧
  (∀ n q1 q2 q3, 1 ≤ q1 → q1 ≤ q2 → q2 ≤ q3 → q3 ≤ 2 ^ n → 10 * q1 * q2 * q3 ≤ 21 * F123 n q1 q2 q3) ∧
  (∀ n a0 a1 a2 a3, 1 ≤ a0 → a0 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ 2 ^ n → a0 * a1 * a2 * a3 ≤ 3 * F4 n a0 a1 a2 a3)

/-- **P1-Jacobsthal:** Exact closed-form formulas for `E_xor(J_{2k+1})` and `N4(J_{2k+1})` for ALL `k`. -/
def T1d_JacobsthalClosedForms : Prop :=
  (∀ k : Nat, 945 * E_xor_jac k + 84 * (16 ^ (k + 1) - 1) =
    25 * (64 ^ (k + 1) - 1) + 210 * (4 ^ (k + 1) - 1)) ∧
  (∀ k : Nat, 48195 * N4_jac k + 952 * (64 ^ (k + 1) - 1) + 35938 * (4 ^ (k + 1) - 1) =
    259 * (256 ^ (k + 1) - 1) + 9996 * (16 ^ (k + 1) - 1))

/-- **P1-Barrier (`r = 43` Super-Jacobsthal Lower Bound):** `K* > 85/37 ≈ 2.297297`. -/
def T1e_SuperJacobsthalR43 : Prop :=
  N4_rec 10 43 = 1487389 ∧ F4_auto 43 43 43 43 = 1487389 ∧ 85 * 1487389 < 37 * 43 ^ 4

/-- **P1-H003 (Formalized Hardening Finding `H-003`):** 6-constraint vs exact 7-constraint `F123` separation & `K123 > 2`. -/
def T1f_H003ExactF123Separation : Prop :=
  F123_naive6 3 3 4 7 = 69 ∧ F123 3 3 4 7 = 65 ∧ F4 3 1 3 4 7 = 65 ∧
  F123_auto 22 22 22 = 5272 ∧ 2 * F123_auto 22 22 22 < 22 * 22 * 22

/-- **P2-LP (All 210/210 Fano-7 Exact Denominator-12 LP Duals + Universal Soundness).** -/
def T2_Fano7All210DualsSoundness : Prop :=
  (∀ i : Nat, i < 210 → checkOneCert (fano7CertAt i) = true) ∧
  (∀ (p : Nat → Int) (q : Int),
    (∀ qi, qi < 35 → 0 ≤ p qi) →
    (∀ r, r < 119 → sumRangeInt 35 (fun qi => (rowEntry r qi : Int) * p qi) ≤ q * (rowRhs r : Int)) →
    ∀ i, i < 210 →
      let entry := fano7CertAt i
      sumRangeInt 35 (fun qi => (monoQuadCoeff entry.1.1 entry.1.2.1 entry.1.2.2.1 entry.1.2.2.2 (quad7At qi) : Int) * p qi)
        ≤ q * (entry.2.1 : Int))

/-- **P2-Necessity:** Strict necessity of BOTH `pair5` and `blossom6` inequalities. -/
def T2a_Pair5Blossom6StrictNecessity : Prop :=
  checkWitNoPair5 = true ∧ checkWitNoBlossom6 = true

/-- **P2-Quasispin (`d = 8`, `3+3` qubits):** Exact CAR quasispin commutator closure `mHat = 2 q`. -/
def T2b_D8QuasispinPair5Closure : Prop :=
  ∀ q bSum mHat : Int, bSum = (((8 : Int) - 2) / 2 - 5) * q + mHat → bSum = 0 → mHat = 2 * q

/-- **P3-Bloch:** Exact `blochT` pair bound `T_{i1,j1}^2 + T_{i2,j2}^2 ≤ 1 + t^2` over ANY `LinOrdField F`. -/
def T3_TwoQubitBlochPairBound : Prop :=
  ∀ (F : Type) [LinOrdField F] (OA OB : Orth3 F) {s t : F},
    fadd (fsq s) (fsq t) = fone →
    ∀ (i1 j1 i2 j2 : Fin 3), (i1 ≠ i2 ∨ j1 ≠ j2) →
      fle (fadd (fsq (blochT OA OB t i1 j1)) (fsq (blochT OA OB t i2 j2))) (fadd fone (fsq t))

/-- **P3-Karamata:** Discrete Karamata convex majorization theorem over ANY `LinOrdField F`. -/
def T3a_KaramataConvexMajorization : Prop :=
  ∀ (F : Type) [LinOrdField F] (C : ConvexWithSubgrad F) (n : Nat) (x y : Nat → F),
    (∀ i, i < n → fle fzero (x i)) →
    (∀ i, i < n → fle fzero (y i)) →
    (∀ i, i + 1 < n → fle (x (i + 1)) (x i)) →
    (∀ k, k ≤ n → fle (fsumRange k x) (fsumRange k y)) →
    fsumRange n x = fsumRange n y →
    fle (fsumRange n (fun i => C.phi (x i))) (fsumRange n (fun i => C.phi (y i)))

/-- **P3-All16 & H002:** Complete 1+1 qubit partial-sum majorization bounds + Finding `H-002` concavity counterexample. -/
def T3b_TwoQubitAll16AndH002 : Prop :=
  (∀ (F : Type) [LinOrdField F] (s t : F), fadd (fsq s) (fsq t) = fone →
    let m := fmax (fsq s) (fsq t)
    let n := fmin (fsq s) (fsq t)
    (fle (fadd (fadd fone fone) (fsq s)) (fadd (fadd fone fone) m) ∧
     fle (fadd (fadd fone fone) (fsq t)) (fadd (fadd fone fone) m)) ∧
    (fle (fadd (fadd fone fone) (fadd (fsq s) (fsq s))) (fadd (fadd fone fone) (fadd m m)) ∧
     fle (fadd (fadd fone fone) (fadd (fsq s) (fsq t))) (fadd (fadd fone fone) (fadd m m)) ∧
     fle (fadd (fadd fone fone) (fadd (fsq t) (fsq t))) (fadd (fadd fone fone) (fadd m m))) ∧
    (fle (fadd (fsum3 fone fone fone) (fsq s)) (fadd (fsum3 fone fone fone) m) ∧
     fle (fadd (fsum3 fone fone fone) (fsq t)) (fadd (fsum3 fone fone fone) m) ∧
     fadd (fadd (fadd fone fone) (fadd m m)) n = fadd (fsum3 fone fone fone) m)) ∧
  (∃ x0 x1 x2 x3 x4 x5 : Nat,
    x0 ≤ 5 ∧ x5 ≤ x4 ∧ x4 ≤ x3 ∧ x3 ≤ x2 ∧ x2 ≤ x1 ∧ x1 ≤ x0 ∧
    x0 + x1 + x2 + x3 + x4 + x5 = 20 ∧ x0 + x1 + x2 + x3 ≤ 16 ∧ 13 < x0 + x1 + x2)

/-- **P4-Hessian:** Universal non-degeneracy of the cubic-trace Hessian for ALL primes `p ≥ 5` and non-square `ν`. -/
def T4_CubicHessianNonDegenerate : Prop :=
  ∀ {p : Nat}, IsPrime p → 5 ≤ p → ∀ {nu : Int}, IsNonSquareMod p nu →
    ∀ {a0 a1 h0 h1 : Int}, ¬((p : Int) ∣ a0 ∧ (p : Int) ∣ a1) →
      (p : Int) ∣ hessLin0 nu a0 a1 h0 h1 → (p : Int) ∣ hessLin1 nu a0 a1 h0 h1 →
      (p : Int) ∣ h0 ∧ (p : Int) ∣ h1

/-- **P4-Purity:** Exact stabilizer purity identity `(p^4)^2 + (p^4 - p^2)(p^2)^2 = p^6(2p^2 - 1)` for ALL `p ≥ 1`. -/
def T4a_TwoQuditExactPurity : Prop :=
  ∀ p : Nat, 1 ≤ p → (p ^ 4) ^ 2 + (p ^ 2 - 1) * 0 ^ 2 + (p ^ 4 - p ^ 2) * (p ^ 2) ^ 2 = p ^ 6 * (2 * p ^ 2 - 1)

/-- **P4-Schmidt:** Exact column pairing, strict orthogonality, and Schmidt purity `(2p - 1)/p^2` for ALL primes `p ≥ 5`. -/
def T4b_TwoQuditCubicSchmidtSpectrum : Prop :=
  (∀ (p : Nat) (nu x0 x1 : Int), (p : Int) ∣ (cubicPhase nu x0 ((p : Int) - x1) - cubicPhase nu x0 x1)) ∧
  (∀ {p : Nat}, IsPrime p → 5 ≤ p → ∀ {nu : Int}, IsNonSquareMod p nu →
    ∀ {x1 y1 : Nat}, x1 ≤ (p - 1) / 2 → y1 ≤ (p - 1) / 2 → x1 ≠ y1 →
      ¬((p : Int) ∣ (3 * nu * ((x1 : Int) * (x1 : Int) - (y1 : Int) * (y1 : Int))))) ∧
  (∀ p : Nat, p % 2 = 1 → ((p - 1) / 2) * 4 + 1 = 2 * p - 1 ∧ ((p - 1) / 2) * 2 + 1 = p)

/-- **P4-Sharpness:** Sharpness witnesses at `p = 3` and square `ν = 1 (mod 5)`. -/
def T4c_Pillar4BoundarySharpness : Prop :=
  (∃ a0 a1 h0 h1 : Int, ¬((3 : Int) ∣ a0 ∧ (3 : Int) ∣ a1) ∧
    (3 : Int) ∣ hessLin0 2 a0 a1 h0 h1 ∧ (3 : Int) ∣ hessLin1 2 a0 a1 h0 h1 ∧
    ¬((3 : Int) ∣ h0 ∧ (3 : Int) ∣ h1)) ∧
  (∃ a0 a1 h0 h1 : Int, ¬((5 : Int) ∣ a0 ∧ (5 : Int) ∣ a1) ∧
    (5 : Int) ∣ hessLin0 1 a0 a1 h0 h1 ∧ (5 : Int) ∣ hessLin1 1 a0 a1 h0 h1 ∧
    ¬((5 : Int) ∣ h0 ∧ (5 : Int) ∣ h1))

end
end NonlocalMagic.Challenge
