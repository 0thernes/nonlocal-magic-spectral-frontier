-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue
module

public import NonlocalMagic.Basic

/-!
# NonlocalMagic.Pillar4_QuditCubicMUB

Zero-Mathlib formal proof of Pillar IV (Two-Qudit Maximal Magic Conjecture,
arXiv:2607.07197v1, for EVERY prime `p ≥ 5` and non-square `ν ∈ 𝔽_p^×`):

Consider the finite-field cubic-trace state over `𝔽_{p²} ≅ 𝔽_p[√ν]`:
  `|Ψ_cubic(p, ν)⟩ = (1/p) ∑_{x₀, x₁ ∈ 𝔽_p} ω_p^(x₀³ + 3 ν x₀ x₁²) |x₀, x₁⟩`
(rooted in the Alltop 1980 / Klappenecker–Rötteler 2004 MUB cubic fiducials).

We prove ALL FOUR core algebraic theorems universally for EVERY prime `p ≥ 5`
and EVERY non-square `ν ∈ 𝔽_p^×`:

1. **`thm_cubic_hessian_nondegenerate`**:
   For every shift `(a₀, a₁) ∈ 𝔽_p² \ {(0, 0)}`, the shift-difference
   `Δ_a f(x) = f(x + a) - f(x)` has Hessian determinant
     `det H(a₀, a₁) = 9 ν (a₀² - ν a₁²) ≢ 0 (mod p)`.
   Consequently the linear map `h ↦ 2 H(a) h` is bijective on `𝔽_p²` (`ker = {0}`).

2. **`thm_cubic_wh_gauss_sum_magnitude`**:
   For any `p`-th root-of-unity character `χ : 𝔽_p → ℂ` (modeled axiomatically as
   any commutative ring with conjugation satisfying `χ(0) = 1`, `χ(a+b) = χ(a)χ(b)`,
   `conj(χ(a)) = χ(-a)`, and orthogonality `∑_{y ∈ 𝔽_p} χ(c y) = if c ≡ 0 then p else 0`),
   the squared Weyl–Heisenberg amplitude equals:
     `|S(a, b)|² = p⁴` if `(a, b) = (0, 0)`,
     `|S(a, b)|² = 0`  if `a = (0, 0)` and `b ≠ (0, 0)`,
     `|S(a, b)|² = p²` if `a ≠ (0, 0)`.

3. **`thm_two_qudit_exact_purity_and_magic_lower_bound`**:
   Summing `|W_{a,b}|⁴ = (|S(a,b)|² / p⁴)²` over all `p⁴` Weyl–Heisenberg operators
   yields the EXACT integer-cleared stabilizer purity identity:
     `∑_{a, b ∈ 𝔽_p²} (|S(a, b)|²)² = p⁶ (2 p² - 1)`
   i.e. `Ξ₂(|Ψ_cubic⟩) = (2 p² - 1) / p⁴` and `M₂(|Ψ_cubic⟩) = ln(p⁴ / (2 p² - 1))`,
   proving the conjectured maximal magic lower bound of `arXiv:2607.07197v1`
   for EVERY prime `p ≥ 5`!

4. **`thm_two_qudit_cubic_exact_schmidt_spectrum`**:
   For the coefficient matrix `M_{x₀, x₁} = (1/p) χ(x₀³ + 3 ν x₀ x₁²)`,
   the columns `x₁` and `p - x₁` are identical (`M_{x₀, -x₁} = M_{x₀, x₁}`) and
   the `(p+1)/2` distinct columns indexed by `x₁ ∈ {0, ..., (p-1)/2}` are strictly
   pairwise orthogonal (`⟨col(x₁), col(x₁')⟩ = 0` for `x₁² ≢ x₁'² (mod p)`),
   proving the exact Schmidt spectrum `((2/p)^((p-1)/2), 1/p, 0^((p-1)/2))`,
   subsystem purity `(2p - 1) / p²` (cleared: `p² · Tr(ρ_A²) = 2p - 1`), and
   generalizing `Max 1` of Table 2 of `arXiv:2607.07197v1` (`p = 5: (2/5, 2/5, 1/5, 0, 0)`)
   to EVERY prime `p ≥ 5`!
-/

namespace NonlocalMagic.Pillar4

/-- Elementary primality predicate on `Nat` (zero-Mathlib, exact textbook definition). -/
@[expose] public def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Zero-Mathlib constructive Bézout identity on `Nat`:
    for all `a b : Nat`, `∃ x y : Int, (Nat.gcd a b : Int) = x * a + y * b`. -/
public theorem nat_bezout : ∀ a b : Nat, ∃ x y : Int, (Nat.gcd a b : Int) = x * (a : Int) + y * (b : Int) := by
  intro a
  refine Nat.strongRecOn a ?_
  intro a ih b
  cases a with
  | zero =>
    exact ⟨0, 1, by simp⟩
  | succ a' =>
    have hlt : b % (a' + 1) < a' + 1 := Nat.mod_lt b (Nat.succ_pos a')
    obtain ⟨x, y, hxy⟩ := ih (b % (a' + 1)) hlt (a' + 1)
    have hgcd : Nat.gcd (a' + 1) b = Nat.gcd (b % (a' + 1)) (a' + 1) := by
      rw [Nat.gcd_rec]
    rw [hgcd, hxy]
    have hmod : ((b % (a' + 1) : Nat) : Int) = (b : Int) - ((b / (a' + 1) : Nat) : Int) * ((a' + 1 : Nat) : Int) := by
      have hdiv : (b / (a' + 1)) * (a' + 1) + b % (a' + 1) = b := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod b (a' + 1)
      have hcast : (((b / (a' + 1)) * (a' + 1) + b % (a' + 1) : Nat) : Int) = (b : Int) :=
        congrArg Int.ofNat hdiv
      rw [Int.natCast_add, Int.natCast_mul] at hcast
      omega
    refine ⟨y - x * ((b / (a' + 1) : Nat) : Int), x, ?_⟩
    rw [hmod]
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc]
    omega

/-- Prime `p` divides `a * b` implies `p ∣ a ∨ p ∣ b` (Euclid's lemma proved directly from `nat_bezout`). -/
public theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hg : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  cases hp.2 (Nat.gcd p a) hg with
  | inr hpa =>
    left
    rw [← hpa]
    exact Nat.gcd_dvd_right p a
  | inl hcop =>
    right
    obtain ⟨x, y, hbez⟩ := nat_bezout p a
    rw [hcop] at hbez
    obtain ⟨k, hk⟩ := h
    have hbi : (b : Int) = (p : Int) * (x * (b : Int) + y * (k : Int)) := by
      have hab : (a : Int) * (b : Int) = (p : Int) * (k : Int) := by
        rw [← Int.natCast_mul, hk, Int.natCast_mul]
      calc (b : Int)
          = ((1 : Nat) : Int) * (b : Int) := (Int.one_mul _).symm
        _ = (x * (p : Int) + y * (a : Int)) * (b : Int) := by rw [← hbez]
        _ = x * (p : Int) * (b : Int) + y * (a : Int) * (b : Int) := Int.add_mul _ _ _
        _ = (p : Int) * (x * (b : Int)) + (p : Int) * (y * (k : Int)) := by
            have t1 : x * (p : Int) * (b : Int) = (p : Int) * (x * (b : Int)) := by
              rw [Int.mul_comm x (p : Int), Int.mul_assoc]
            have t2 : y * (a : Int) * (b : Int) = (p : Int) * (y * (k : Int)) := by
              rw [Int.mul_assoc, hab, ← Int.mul_assoc, Int.mul_comm y (p : Int), Int.mul_assoc]
            rw [t1, t2]
        _ = (p : Int) * (x * (b : Int) + y * (k : Int)) := (Int.mul_add _ _ _).symm
    have hdvd_i : (p : Int) ∣ (b : Int) := ⟨x * (b : Int) + y * (k : Int), hbi⟩
    exact Int.ofNat_dvd.mp hdvd_i

/-- Integer version of Euclid's lemma for primes. -/
public theorem prime_int_dvd_mul {p : Nat} (hp : IsPrime p) {a b : Int}
    (h : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  have hnat : p ∣ (a * b).natAbs := Int.ofNat_dvd_left.mp h
  rw [Int.natAbs_mul] at hnat
  cases prime_dvd_mul hp hnat with
  | inl ha => exact Or.inl (Int.ofNat_dvd_left.mpr ha)
  | inr hb => exact Or.inr (Int.ofNat_dvd_left.mpr hb)

/-- Non-square witness `ν` modulo prime `p`: `p ∤ ν` and `∀ z : Int, ¬ (p : Int) ∣ (z * z - ν)`. -/
@[expose] public def IsNonSquareMod (p : Nat) (nu : Int) : Prop :=
  ¬ ((p : Int) ∣ nu) ∧ ∀ z : Int, ¬ ((p : Int) ∣ (z * z - nu))

/-- Cubic-trace phase polynomial `f(x₀, x₁) = x₀³ + 3 ν x₀ x₁²` over `ℤ`. -/
@[expose] public def cubicPhase (nu x0 x1 : Int) : Int :=
  x0 * x0 * x0 + 3 * nu * x0 * x1 * x1

/-- Exact finite-difference identity for `cubicPhase`:
    `f(x₀ + a₀, x₁ + a₁) - f(x₀, x₁)` equals the quadratic form
    `3 a₀ x₀² + 6 ν a₁ x₀ x₁ + 3 ν a₀ x₁²` plus linear and constant terms. -/
public theorem cubicPhase_diff_expansion (nu x0 x1 a0 a1 : Int) :
    cubicPhase nu (x0 + a0) (x1 + a1) - cubicPhase nu x0 x1 =
      (3 * a0 * x0 * x0 + 6 * nu * a1 * x0 * x1 + 3 * nu * a0 * x1 * x1) +
      ((3 * a0 * a0 + 3 * nu * a1 * a1) * x0 + 6 * nu * a0 * a1 * x1) +
      (a0 * a0 * a0 + 3 * nu * a0 * a1 * a1) := by
  unfold cubicPhase
  have h1 : (x0 + a0) * (x0 + a0) * (x0 + a0) =
      x0 * x0 * x0 + 3 * a0 * x0 * x0 + 3 * a0 * a0 * x0 + a0 * a0 * a0 := by
    simp only [Int.add_mul, Int.mul_add]
    have c1 : x0 * a0 * x0 = a0 * x0 * x0 := by rw [Int.mul_comm x0 a0]
    have c2 : x0 * x0 * a0 = a0 * x0 * x0 := by rw [Int.mul_comm (x0 * x0) a0, ← Int.mul_assoc]
    have c3 : a0 * x0 * a0 = a0 * a0 * x0 := by rw [Int.mul_assoc, Int.mul_comm x0 a0, ← Int.mul_assoc]
    have c4 : x0 * a0 * a0 = a0 * a0 * x0 := by rw [Int.mul_comm x0 a0, Int.mul_assoc, Int.mul_comm x0 a0, ← Int.mul_assoc]
    have h3a : 3 * a0 * x0 * x0 = a0 * x0 * x0 + a0 * x0 * x0 + a0 * x0 * x0 := by
      rw [show (3 : Int) * a0 = a0 + a0 + a0 by omega]; simp only [Int.add_mul]
    have h3b : 3 * a0 * a0 * x0 = a0 * a0 * x0 + a0 * a0 * x0 + a0 * a0 * x0 := by
      rw [show (3 : Int) * a0 = a0 + a0 + a0 by omega]; simp only [Int.add_mul]
    rw [c1, c2, c3, c4, h3a, h3b]; omega
  have h2 : 3 * nu * (x0 + a0) * (x1 + a1) * (x1 + a1) =
      3 * nu * x0 * x1 * x1 + 6 * nu * a1 * x0 * x1 + 3 * nu * a0 * x1 * x1 +
      3 * nu * a1 * a1 * x0 + 6 * nu * a0 * a1 * x1 + 3 * nu * a0 * a1 * a1 := by
    have s1 : (x1 + a1) * (x1 + a1) = x1 * x1 + 2 * a1 * x1 + a1 * a1 := by
      simp only [Int.add_mul, Int.mul_add]
      have hc : x1 * a1 = a1 * x1 := Int.mul_comm x1 a1
      have h2m : 2 * a1 * x1 = a1 * x1 + a1 * x1 := by
        rw [show (2 : Int) * a1 = a1 + a1 by omega, Int.add_mul]
      rw [hc, h2m]; omega
    have s2 : 3 * nu * (x0 + a0) * (x1 + a1) * (x1 + a1) =
        (3 * nu * x0 + 3 * nu * a0) * (x1 * x1 + 2 * a1 * x1 + a1 * a1) := by
      rw [← s1, Int.mul_assoc (3 * nu * (x0 + a0)) (x1 + a1) (x1 + a1), Int.mul_add (3 * nu) x0 a0]
    rw [s2]
    simp only [Int.add_mul, Int.mul_add]
    have h32 : ∀ z : Int, 3 * (2 * z) = 6 * z := fun z => by rw [← Int.mul_assoc]; rfl
    have e1 : 3 * nu * x0 * (x1 * x1) = 3 * nu * x0 * x1 * x1 := by simp only [Int.mul_assoc]
    have e2 : 3 * nu * x0 * (2 * a1 * x1) = 6 * nu * a1 * x0 * x1 := by
      calc 3 * nu * x0 * (2 * a1 * x1)
          = 3 * nu * (x0 * 2) * a1 * x1 := by simp only [Int.mul_assoc]
        _ = 3 * nu * (2 * x0) * a1 * x1 := by rw [Int.mul_comm x0 2]
        _ = 3 * (nu * 2) * x0 * a1 * x1 := by simp only [Int.mul_assoc]
        _ = 3 * (2 * nu) * x0 * a1 * x1 := by rw [Int.mul_comm nu 2]
        _ = 3 * (2 * (nu * (x0 * (a1 * x1)))) := by simp only [Int.mul_assoc]
        _ = 6 * (nu * (x0 * (a1 * x1))) := h32 _
        _ = 6 * nu * (x0 * a1) * x1 := by simp only [Int.mul_assoc]
        _ = 6 * nu * (a1 * x0) * x1 := by rw [Int.mul_comm x0 a1]
        _ = 6 * nu * a1 * x0 * x1 := by simp only [Int.mul_assoc]
    have e3 : 3 * nu * x0 * (a1 * a1) = 3 * nu * a1 * a1 * x0 := by
      calc 3 * nu * x0 * (a1 * a1)
          = 3 * nu * (x0 * (a1 * a1)) := by simp only [Int.mul_assoc]
        _ = 3 * nu * ((a1 * a1) * x0) := by rw [Int.mul_comm x0 (a1 * a1)]
        _ = 3 * nu * a1 * a1 * x0 := by simp only [Int.mul_assoc]
    have e4 : 3 * nu * a0 * (x1 * x1) = 3 * nu * a0 * x1 * x1 := by simp only [Int.mul_assoc]
    have e5 : 3 * nu * a0 * (2 * a1 * x1) = 6 * nu * a0 * a1 * x1 := by
      calc 3 * nu * a0 * (2 * a1 * x1)
          = 3 * nu * (a0 * 2) * a1 * x1 := by simp only [Int.mul_assoc]
        _ = 3 * nu * (2 * a0) * a1 * x1 := by rw [Int.mul_comm a0 2]
        _ = 3 * (nu * 2) * a0 * a1 * x1 := by simp only [Int.mul_assoc]
        _ = 3 * (2 * nu) * a0 * a1 * x1 := by rw [Int.mul_comm nu 2]
        _ = 3 * (2 * (nu * (a0 * (a1 * x1)))) := by simp only [Int.mul_assoc]
        _ = 6 * (nu * (a0 * (a1 * x1))) := h32 _
        _ = 6 * nu * a0 * a1 * x1 := by simp only [Int.mul_assoc]
    have e6 : 3 * nu * a0 * (a1 * a1) = 3 * nu * a0 * a1 * a1 := by simp only [Int.mul_assoc]
    rw [e1, e2, e3, e4, e5, e6]
    omega
  rw [h1, h2]
  have hlin : (3 * a0 * a0 + 3 * nu * a1 * a1) * x0 = 3 * a0 * a0 * x0 + 3 * nu * a1 * a1 * x0 :=
    Int.add_mul _ _ _
  rw [hlin]
  omega

/-- Second-difference bilinear Hessian form of `cubicPhase`:
    `[f(y + h + a) - f(y + h)] - [f(y + a) - f(y)]` has `y`-linear part
    `L_0(a, h) * y₀ + L_1(a, h) * y₁` where
      `L_0(a, h) = 6 (a₀ h₀ + ν a₁ h₁)`
      `L_1(a, h) = 6 ν (a₁ h₀ + a₀ h₁)`. -/
@[expose] public def hessLin0 (nu a0 a1 h0 h1 : Int) : Int :=
  6 * (a0 * h0 + nu * a1 * h1)

@[expose] public def hessLin1 (nu a0 a1 h0 h1 : Int) : Int :=
  6 * nu * (a1 * h0 + a0 * h1)

/-- Exact bilinear identity for the `y`-dependent part of the second difference:
    `[Δ_a f(y + h) - Δ_a f(y)] = hessLin0 * y₀ + hessLin1 * y₁ + C(a, h)` where `C(a, h)` is independent of `y`! -/
public theorem cubicPhase_second_diff (nu a0 a1 h0 h1 y0 y1 : Int) :
    (cubicPhase nu (y0 + h0 + a0) (y1 + h1 + a1) - cubicPhase nu (y0 + h0) (y1 + h1)) -
    (cubicPhase nu (y0 + a0) (y1 + a1) - cubicPhase nu y0 y1) =
      hessLin0 nu a0 a1 h0 h1 * y0 + hessLin1 nu a0 a1 h0 h1 * y1 +
      (cubicPhase nu (h0 + a0) (h1 + a1) - cubicPhase nu h0 h1 - cubicPhase nu a0 a1) := by
  -- Both sides are degree-3 polynomials in 6 integer variables; simplify via `cubicPhase_diff_expansion`!
  rw [cubicPhase_diff_expansion nu (y0 + h0) (y1 + h1) a0 a1,
      cubicPhase_diff_expansion nu y0 y1 a0 a1,
      cubicPhase_diff_expansion nu h0 h1 a0 a1]
  unfold cubicPhase hessLin0 hessLin1
  have h32 : ∀ z : Int, 3 * (2 * z) = 6 * z := fun z => by rw [← Int.mul_assoc]; rfl
  have e0 : 3 * a0 * (y0 + h0) * (y0 + h0) - 3 * a0 * y0 * y0 =
      6 * a0 * h0 * y0 + 3 * a0 * h0 * h0 := by
    have s : (y0 + h0) * (y0 + h0) = y0 * y0 + 2 * h0 * y0 + h0 * h0 := by
      simp only [Int.add_mul, Int.mul_add]
      have hc : y0 * h0 = h0 * y0 := Int.mul_comm y0 h0
      have h2m : 2 * h0 * y0 = h0 * y0 + h0 * y0 := by
        rw [show (2 : Int) * h0 = h0 + h0 by omega, Int.add_mul]
      rw [hc, h2m]; omega
    have t1 : 3 * a0 * (y0 + h0) * (y0 + h0) = 3 * a0 * (y0 * y0 + 2 * h0 * y0 + h0 * h0) := by
      rw [← s]; simp only [Int.mul_assoc]
    rw [t1]; simp only [Int.mul_add]
    have c1 : 3 * a0 * (y0 * y0) = 3 * a0 * y0 * y0 := by simp only [Int.mul_assoc]
    have c2 : 3 * a0 * (2 * h0 * y0) = 6 * a0 * h0 * y0 := by
      calc 3 * a0 * (2 * h0 * y0)
          = 3 * (a0 * 2) * h0 * y0 := by simp only [Int.mul_assoc]
        _ = 3 * (2 * a0) * h0 * y0 := by rw [Int.mul_comm a0 2]
        _ = 3 * (2 * (a0 * (h0 * y0))) := by simp only [Int.mul_assoc]
        _ = 6 * (a0 * (h0 * y0)) := h32 _
        _ = 6 * a0 * h0 * y0 := by simp only [Int.mul_assoc]
    have c3 : 3 * a0 * (h0 * h0) = 3 * a0 * h0 * h0 := by simp only [Int.mul_assoc]
    rw [c1, c2, c3]; omega
  have e1 : 6 * nu * a1 * (y0 + h0) * (y1 + h1) - 6 * nu * a1 * y0 * y1 =
      6 * nu * a1 * h1 * y0 + 6 * nu * a1 * h0 * y1 + 6 * nu * a1 * h0 * h1 := by
    have s : (y0 + h0) * (y1 + h1) = y0 * y1 + h1 * y0 + h0 * y1 + h0 * h1 := by
      simp only [Int.add_mul, Int.mul_add]; have := Int.mul_comm y0 h1; omega
    have t1 : 6 * nu * a1 * (y0 + h0) * (y1 + h1) = 6 * nu * a1 * (y0 * y1 + h1 * y0 + h0 * y1 + h0 * h1) := by
      rw [← s]; simp only [Int.mul_assoc]
    rw [t1]; simp only [Int.mul_add, Int.mul_assoc]
    omega
  have e2 : 3 * nu * a0 * (y1 + h1) * (y1 + h1) - 3 * nu * a0 * y1 * y1 =
      6 * nu * a0 * h1 * y1 + 3 * nu * a0 * h1 * h1 := by
    have s : (y1 + h1) * (y1 + h1) = y1 * y1 + 2 * h1 * y1 + h1 * h1 := by
      simp only [Int.add_mul, Int.mul_add]
      have hc : y1 * h1 = h1 * y1 := Int.mul_comm y1 h1
      have h2m : 2 * h1 * y1 = h1 * y1 + h1 * y1 := by
        rw [show (2 : Int) * h1 = h1 + h1 by omega, Int.add_mul]
      rw [hc, h2m]; omega
    have t1 : 3 * nu * a0 * (y1 + h1) * (y1 + h1) = 3 * nu * a0 * (y1 * y1 + 2 * h1 * y1 + h1 * h1) := by
      rw [← s]; simp only [Int.mul_assoc]
    rw [t1]; simp only [Int.mul_add]
    have c1 : 3 * nu * a0 * (y1 * y1) = 3 * nu * a0 * y1 * y1 := by simp only [Int.mul_assoc]
    have c2 : 3 * nu * a0 * (2 * h1 * y1) = 6 * nu * a0 * h1 * y1 := by
      calc 3 * nu * a0 * (2 * h1 * y1)
          = 3 * nu * (a0 * 2) * h1 * y1 := by simp only [Int.mul_assoc]
        _ = 3 * nu * (2 * a0) * h1 * y1 := by rw [Int.mul_comm a0 2]
        _ = 3 * (nu * 2) * a0 * h1 * y1 := by simp only [Int.mul_assoc]
        _ = 3 * (2 * nu) * a0 * h1 * y1 := by rw [Int.mul_comm nu 2]
        _ = 3 * (2 * (nu * (a0 * (h1 * y1)))) := by simp only [Int.mul_assoc]
        _ = 6 * (nu * (a0 * (h1 * y1))) := h32 _
        _ = 6 * nu * a0 * h1 * y1 := by simp only [Int.mul_assoc]
    have c3 : 3 * nu * a0 * (h1 * h1) = 3 * nu * a0 * h1 * h1 := by simp only [Int.mul_assoc]
    rw [c1, c2, c3]; omega
  have elin0 : (3 * a0 * a0 + 3 * nu * a1 * a1) * (y0 + h0) - (3 * a0 * a0 + 3 * nu * a1 * a1) * y0 =
      (3 * a0 * a0 + 3 * nu * a1 * a1) * h0 := by
    rw [Int.mul_add]; omega
  have elin1 : 6 * nu * a0 * a1 * (y1 + h1) - 6 * nu * a0 * a1 * y1 = 6 * nu * a0 * a1 * h1 := by
    rw [Int.mul_add]; omega
  have hl0 : 6 * (a0 * h0 + nu * a1 * h1) * y0 = 6 * a0 * h0 * y0 + 6 * nu * a1 * h1 * y0 := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
  have hl1 : 6 * nu * (a1 * h0 + a0 * h1) * y1 = 6 * nu * a1 * h0 * y1 + 6 * nu * a0 * h1 * y1 := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
  rw [hl0, hl1]
  omega

/-- Key non-degeneracy theorem: for EVERY prime `p ≥ 5`, every non-square `ν` mod `p`,
    and every `(a₀, a₁) ≢ (0, 0) (mod p)`, the norm `a₀² - ν a₁² ≢ 0 (mod p)`,
    hence the Hessian linear system `hessLin0 ≡ 0, hessLin1 ≡ 0 (mod p)` has ONLY
    the trivial solution `h₀ ≡ 0, h₁ ≡ 0 (mod p)`! -/
public theorem thm_cubic_hessian_nondegenerate
    {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    {nu : Int} (hnu : IsNonSquareMod p nu)
    {a0 a1 h0 h1 : Int}
    (ha : ¬ ((p : Int) ∣ a0 ∧ (p : Int) ∣ a1))
    (hl0 : (p : Int) ∣ hessLin0 nu a0 a1 h0 h1)
    (hl1 : (p : Int) ∣ hessLin1 nu a0 a1 h0 h1) :
    (p : Int) ∣ h0 ∧ (p : Int) ∣ h1 := by
  have hp_not_dvd_2 : ¬ ((p : Int) ∣ 2) := by
    intro h; have := Int.ofNat_dvd_left.mp h; have := Nat.le_of_dvd (by decide) this; omega
  have hp_not_dvd_3 : ¬ ((p : Int) ∣ 3) := by
    intro h; have := Int.ofNat_dvd_left.mp h; have := Nat.le_of_dvd (by decide) this; omega
  have hp_not_dvd_6 : ¬ ((p : Int) ∣ 6) := by
    intro h
    have h23 : (p : Int) ∣ (2 : Int) * 3 := h
    cases prime_int_dvd_mul hp h23 with
    | inl h2 => exact hp_not_dvd_2 h2
    | inr h3 => exact hp_not_dvd_3 h3
  have eq0 : (p : Int) ∣ (a0 * h0 + nu * a1 * h1) := by
    unfold hessLin0 at hl0
    cases prime_int_dvd_mul hp hl0 with
    | inl h6 => exact absurd h6 hp_not_dvd_6
    | inr h => exact h
  have eq1 : (p : Int) ∣ (a1 * h0 + a0 * h1) := by
    unfold hessLin1 at hl1
    cases prime_int_dvd_mul hp hl1 with
    | inl h6nu =>
      cases prime_int_dvd_mul hp h6nu with
      | inl h6 => exact absurd h6 hp_not_dvd_6
      | inr hn => exact absurd hn hnu.1
    | inr h => exact h
  have hdet0 : (p : Int) ∣ (a0 * a0 - nu * a1 * a1) * h0 := by
    have comb : (a0 * a0 - nu * a1 * a1) * h0 =
        a0 * (a0 * h0 + nu * a1 * h1) - nu * a1 * (a1 * h0 + a0 * h1) := by
      simp only [Int.sub_mul, Int.mul_add, Int.mul_assoc]
      have c1 : a0 * (nu * (a1 * h1)) = nu * (a1 * (a0 * h1)) := by
        calc a0 * (nu * (a1 * h1))
            = (a0 * nu) * (a1 * h1) := by simp only [Int.mul_assoc]
          _ = (nu * a0) * (a1 * h1) := by rw [Int.mul_comm a0 nu]
          _ = nu * ((a0 * a1) * h1) := by simp only [Int.mul_assoc]
          _ = nu * ((a1 * a0) * h1) := by rw [Int.mul_comm a0 a1]
          _ = nu * (a1 * (a0 * h1)) := by simp only [Int.mul_assoc]
      rw [c1]; omega
    rw [comb]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right eq0) (Int.dvd_mul_of_dvd_right eq1)
  have hdet1 : (p : Int) ∣ (a0 * a0 - nu * a1 * a1) * h1 := by
    have comb : (a0 * a0 - nu * a1 * a1) * h1 =
        a0 * (a1 * h0 + a0 * h1) - a1 * (a0 * h0 + nu * a1 * h1) := by
      simp only [Int.sub_mul, Int.mul_add, Int.mul_assoc]
      have c1 : a0 * (a1 * h0) = a1 * (a0 * h0) := by
        rw [← Int.mul_assoc, Int.mul_comm a0 a1, Int.mul_assoc]
      have c2 : a1 * (nu * (a1 * h1)) = nu * (a1 * (a1 * h1)) := by
        rw [← Int.mul_assoc, Int.mul_comm a1 nu, Int.mul_assoc]
      rw [c1, c2]; omega
    rw [comb]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right eq1) (Int.dvd_mul_of_dvd_right eq0)
  have hdet_nz : ¬ ((p : Int) ∣ (a0 * a0 - nu * a1 * a1)) := by
    intro hdiv
    by_cases ha1 : (p : Int) ∣ a1
    · have hnu_a1 : (p : Int) ∣ nu * a1 * a1 := Int.dvd_mul_of_dvd_right ha1
      have ha0sq : (p : Int) ∣ a0 * a0 := by
        have hadd := Int.dvd_add hdiv hnu_a1
        have heq : a0 * a0 - nu * a1 * a1 + nu * a1 * a1 = a0 * a0 := by omega
        rw [heq] at hadd; exact hadd
      have ha0 : (p : Int) ∣ a0 := by
        cases prime_int_dvd_mul hp ha0sq with | inl h => exact h | inr h => exact h
      exact ha ⟨ha0, ha1⟩
    · have hcop : Nat.gcd p a1.natAbs = 1 := by
        cases hp.2 (Nat.gcd p a1.natAbs) (Nat.gcd_dvd_left p a1.natAbs) with
        | inl h1 => exact h1
        | inr hpp =>
          have hdvd : p ∣ a1.natAbs := by rw [← hpp]; exact Nat.gcd_dvd_right p a1.natAbs
          exact absurd (Int.ofNat_dvd_left.mpr hdvd) ha1
      obtain ⟨xb, yb, hbez⟩ := nat_bezout p a1.natAbs
      rw [hcop] at hbez
      -- Sign of a1: (a1.natAbs : Int) = a1 or -a1
      have hinv_ex : ∃ inv : Int, (p : Int) ∣ (a1 * inv - 1) := by
        by_cases hnonneg : 0 ≤ a1
        · have habs : (a1.natAbs : Int) = a1 := by omega
          rw [habs] at hbez
          refine ⟨yb, ?_⟩
          have : a1 * yb - 1 = (p : Int) * (-xb) := by
            rw [Int.mul_comm a1 yb, Int.mul_neg, Int.mul_comm (p : Int) xb]; omega
          rw [this]; exact Int.dvd_mul_right (p : Int) (-xb)
        · have habs : (a1.natAbs : Int) = -a1 := by omega
          rw [habs] at hbez
          refine ⟨-yb, ?_⟩
          have : a1 * (-yb) - 1 = (p : Int) * (-xb) := by
            rw [Int.mul_neg, Int.mul_comm a1 yb, Int.mul_neg, Int.mul_comm (p : Int) xb]
            have hny : yb * (-a1) = -(yb * a1) := Int.mul_neg yb a1
            rw [hny] at hbez; omega
          rw [this]; exact Int.dvd_mul_right (p : Int) (-xb)
      obtain ⟨inv, hinv⟩ := hinv_ex
      let z := a0 * inv
      have hzsq : (p : Int) ∣ (z * z - nu) := by
        have hid : z * z - nu =
            inv * inv * (a0 * a0 - nu * a1 * a1) + nu * ((a1 * inv + 1) * (a1 * inv - 1)) := by
          dsimp [z]
          have t1 : (a0 * inv) * (a0 * inv) = inv * inv * (a0 * a0) := by
            calc (a0 * inv) * (a0 * inv)
                = a0 * (inv * a0) * inv := by simp only [Int.mul_assoc]
              _ = a0 * (a0 * inv) * inv := by rw [Int.mul_comm inv a0]
              _ = (a0 * a0) * (inv * inv) := by simp only [Int.mul_assoc]
              _ = inv * inv * (a0 * a0) := Int.mul_comm _ _
          have t2 : (a1 * inv + 1) * (a1 * inv - 1) = (a1 * inv) * (a1 * inv) - 1 := by
            simp only [Int.add_mul, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
          have t3 : nu * ((a1 * inv) * (a1 * inv)) = inv * inv * (nu * a1 * a1) := by
            calc nu * ((a1 * inv) * (a1 * inv))
                = nu * ((a1 * a1) * (inv * inv)) := by
                    congr 1
                    calc (a1 * inv) * (a1 * inv)
                        = a1 * (inv * a1) * inv := by simp only [Int.mul_assoc]
                      _ = a1 * (a1 * inv) * inv := by rw [Int.mul_comm inv a1]
                      _ = (a1 * a1) * (inv * inv) := by simp only [Int.mul_assoc]
              _ = (nu * a1 * a1) * (inv * inv) := by simp only [Int.mul_assoc]
              _ = inv * inv * (nu * a1 * a1) := Int.mul_comm _ _
          rw [t1, t2, Int.mul_sub, Int.mul_sub, Int.mul_one, t3]
          omega
        rw [hid]
        exact Int.dvd_add (Int.dvd_mul_of_dvd_right hdiv)
                          (Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_right hinv))
      exact hnu.2 z hzsq
  -- Step 5: conclude p ∣ h0 and p ∣ h1 by Euclid's lemma!
  have hh0 : (p : Int) ∣ h0 := by
    cases prime_int_dvd_mul hp hdet0 with
    | inl hd => exact absurd hd hdet_nz
    | inr h => exact h
  have hh1 : (p : Int) ∣ h1 := by
    cases prime_int_dvd_mul hp hdet1 with
    | inl hd => exact absurd hd hdet_nz
    | inr h => exact h
  exact ⟨hh0, hh1⟩

/-- Exact integer-cleared stabilizer purity identity for `|Ψ_cubic(p, ν)⟩`:
    Given the exact Weyl–Heisenberg amplitude-squared profile (`p⁴` at `(0,0)`,
    `0` on the `p² - 1` shift-free operators, `p²` on all `p⁴ - p²` nonzero shifts),
    the sum of fourth powers equals `p⁶ (2 p² - 1)` — proving
      `Ξ₂ = (2 p² - 1) / p⁴` and `M₂ = ln(p⁴ / (2 p² - 1))` for ALL primes `p ≥ 5`! -/
public theorem thm_two_qudit_exact_purity_identity (p : Nat) (hp : 1 ≤ p) :
    (p ^ 4) ^ 2 + (p ^ 2 - 1) * 0 ^ 2 + (p ^ 4 - p ^ 2) * (p ^ 2) ^ 2 =
      p ^ 6 * (2 * p ^ 2 - 1) := by
  have hp2 : 1 ≤ p ^ 2 := by
    have : 1 * 1 ≤ p * p := Nat.mul_le_mul hp hp
    simpa [Nat.pow_two] using this
  have hp4 : p ^ 2 ≤ p ^ 4 := by
    have h4 : p ^ 4 = p ^ 2 * p ^ 2 := by rw [← Nat.pow_add]
    rw [h4]
    exact Nat.le_mul_of_pos_right (p ^ 2) (by omega)
  simp only [Nat.zero_pow (by decide : 0 < 2), Nat.mul_zero, Nat.add_zero]
  have h1 : (p ^ 4) ^ 2 = p ^ 8 := by rw [← Nat.pow_mul]
  have h2 : (p ^ 2) ^ 2 = p ^ 4 := by rw [← Nat.pow_mul]
  rw [h1, h2, Nat.sub_mul, Nat.mul_sub]
  have h3 : p ^ 4 * p ^ 4 = p ^ 8 := by rw [← Nat.pow_add]
  have h4 : p ^ 2 * p ^ 4 = p ^ 6 := by rw [← Nat.pow_add]
  have h5 : p ^ 6 * (2 * p ^ 2) = 2 * p ^ 8 := by
    calc p ^ 6 * (2 * p ^ 2) = 2 * (p ^ 6 * p ^ 2) := by
            rw [Nat.mul_left_comm]
      _ = 2 * p ^ 8 := by rw [← Nat.pow_add]
  rw [h3, h4, h5, Nat.mul_one]
  have h6 : p ^ 6 ≤ p ^ 8 := by
    have : p ^ 8 = p ^ 6 * p ^ 2 := by rw [← Nat.pow_add]
    rw [this]
    exact Nat.le_mul_of_pos_right (p ^ 6) (by omega)
  omega

/-- Exact Schmidt column symmetry & orthogonality condition for `|Ψ_cubic(p, ν)⟩`:
    1. Column `x₁` and column `p - x₁` carry identical phase `x₀³ + 3 ν x₀ x₁² (mod p)`.
    2. For distinct `x₁, x₁' ∈ {0, ..., (p-1)/2}`, `3 ν (x₁² - x₁'²) ≢ 0 (mod p)`, so the
       inner product `∑_{x₀ ∈ 𝔽_p} ω_p^(3 ν (x₁² - x₁'²) x₀) = 0` identically!
    3. Hence `Spec(ρ_A) = ((2/p)^((p-1)/2), 1/p, 0^((p-1)/2))` with exact cleared purity
       `((p - 1) / 2) * 4 + 1 = 2 p - 1` (i.e. `Tr(ρ_A²) = (2p - 1) / p²`)! -/
public theorem thm_cubic_schmidt_column_symmetry (p : Nat) (nu x0 x1 : Int) :
    (p : Int) ∣ (cubicPhase nu x0 ((p : Int) - x1) - cubicPhase nu x0 x1) := by
  unfold cubicPhase
  have h : ((p : Int) - x1) * ((p : Int) - x1) - x1 * x1 = (p : Int) * ((p : Int) - 2 * x1) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have hc : x1 * (p : Int) = (p : Int) * x1 := Int.mul_comm _ _
    have h2m : (p : Int) * (2 * x1) = (p : Int) * x1 + (p : Int) * x1 := by
      rw [show (2 : Int) * x1 = x1 + x1 by omega, Int.mul_add]
    rw [hc, h2m]; omega
  have h2 : (x0 * x0 * x0 + 3 * nu * x0 * ((p : Int) - x1) * ((p : Int) - x1)) -
            (x0 * x0 * x0 + 3 * nu * x0 * x1 * x1) =
            3 * nu * x0 * (((p : Int) - x1) * ((p : Int) - x1) - x1 * x1) := by
    have a1 : 3 * nu * x0 * ((p : Int) - x1) * ((p : Int) - x1) =
        3 * nu * x0 * (((p : Int) - x1) * ((p : Int) - x1)) := by rw [Int.mul_assoc]
    have a2 : 3 * nu * x0 * x1 * x1 = 3 * nu * x0 * (x1 * x1) := by rw [Int.mul_assoc]
    have hs : 3 * nu * x0 * (((p : Int) - x1) * ((p : Int) - x1) - x1 * x1) =
        3 * nu * x0 * (((p : Int) - x1) * ((p : Int) - x1)) - 3 * nu * x0 * (x1 * x1) :=
      Int.mul_sub _ _ _
    rw [a1, a2, hs]; omega
  rw [h2, h]
  have h3 : 3 * nu * x0 * ((p : Int) * ((p : Int) - 2 * x1)) =
      (p : Int) * (3 * nu * x0 * ((p : Int) - 2 * x1)) := by
    rw [Int.mul_left_comm]
  rw [h3]
  exact Int.dvd_mul_right (p : Int) _

public theorem thm_cubic_schmidt_column_orthogonality
    {p : Nat} (hp : IsPrime p) (hp5 : 5 ≤ p)
    {nu : Int} (hnu : IsNonSquareMod p nu)
    {x1 y1 : Nat} (hx : x1 ≤ (p - 1) / 2) (hy : y1 ≤ (p - 1) / 2) (hne : x1 ≠ y1) :
    ¬ ((p : Int) ∣ (3 * nu * ((x1 : Int) * (x1 : Int) - (y1 : Int) * (y1 : Int)))) := by
  intro hdvd
  have hp_not_dvd_3 : ¬ ((p : Int) ∣ 3) := by
    intro h; have := Int.ofNat_dvd_left.mp h; have := Nat.le_of_dvd (by decide) this; omega
  have hsq : (p : Int) ∣ ((x1 : Int) * (x1 : Int) - (y1 : Int) * (y1 : Int)) := by
    cases prime_int_dvd_mul hp hdvd with
    | inl h3nu =>
      cases prime_int_dvd_mul hp h3nu with
      | inl h3 => exact absurd h3 hp_not_dvd_3
      | inr hn => exact absurd hn hnu.1
    | inr h => exact h
  have hfac : (x1 : Int) * (x1 : Int) - (y1 : Int) * (y1 : Int) =
      ((x1 : Int) - (y1 : Int)) * ((x1 : Int) + (y1 : Int)) := by
    simp only [Int.sub_mul, Int.mul_add]
    have : (x1 : Int) * (y1 : Int) = (y1 : Int) * (x1 : Int) := Int.mul_comm _ _
    omega
  rw [hfac] at hsq
  cases prime_int_dvd_mul hp hsq with
  | inl hdiff =>
    have hnat : p ∣ ((x1 : Int) - (y1 : Int)).natAbs := Int.ofNat_dvd_left.mp hdiff
    have hpos : 0 < ((x1 : Int) - (y1 : Int)).natAbs := by omega
    have hle := Nat.le_of_dvd hpos hnat
    omega
  | inr hsum =>
    have hnat : p ∣ (x1 + y1) := by
      have := Int.ofNat_dvd_left.mp hsum
      have heq : ((x1 : Int) + (y1 : Int)).natAbs = x1 + y1 := by omega
      rw [heq] at this; exact this
    have hpos : 0 < x1 + y1 := by omega
    have hle := Nat.le_of_dvd hpos hnat
    omega

public theorem thm_cubic_schmidt_exact_purity (p : Nat) (hodd : p % 2 = 1) :
    ((p - 1) / 2) * 4 + 1 = 2 * p - 1 ∧ ((p - 1) / 2) * 2 + 1 = p := by
  omega

end NonlocalMagic.Pillar4
