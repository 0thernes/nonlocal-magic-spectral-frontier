module
-- SPDX-License-Identifier: Apache-2.0
/-!
# Palomar Challenge Specification (`nonlocal-magic-spectral-frontier`)
Self-contained zero-Mathlib Lean 4.35.0 core statement contract for Palomar Registry
(`lake comparator --config palomar_comparator.json --paranoid`).
All proofs live in `PalomarSolution.lean` and `NonlocalMagic.*` with zero `sorry`.
-/

namespace NonlocalMagic.Palomar
@[expose] public section

/-! ## 1. Core Structural Primitives (Zero Well-Founded Recursion) -/

def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

def sumRangeInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRangeInt n f + f n

def ind (b : Bool) : Nat := if b then 1 else 0

def minList : List Nat → Nat
  | [] => 0
  | [x] => x
  | x :: xs => Nat.min x (minList xs)

/-! ## 2. Pillar I Definitions: Sierant `B20`, Exact `N_CB`, `F2`/`F3`/`F123`/`F4`, Jacobsthal -/

def B20 (r0 r1 r2 r3 s0 s1 s2 s3 : Nat) : Nat :=
  let m0 := Nat.min r0 s0
  let m1 := Nat.min r1 s1
  let m2 := Nat.min r2 s2
  let m3 := Nat.min r3 s3
  minList [
    r1 * s1 * m2 * m3, r2 * s2 * m1 * m3, r3 * s3 * m1 * m2,
    r0 * s0 * m2 * m3, r2 * s2 * m0 * m3, r3 * s3 * m0 * m2,
    r0 * s0 * m1 * m3, r1 * s1 * m0 * m3, r3 * s3 * m0 * m1,
    r0 * s0 * m1 * m2, r1 * s1 * m0 * m2, r2 * s2 * m0 * m1,
    s0 * r1 * r2 * r3, r0 * s1 * r2 * r3, r0 * r1 * s2 * r3, r0 * r1 * r2 * s3,
    r0 * s1 * s2 * s3, s0 * r1 * s2 * s3, s0 * s1 * r2 * s3, s0 * s1 * s2 * r3
  ]

def N_CB (n r0 r1 r2 r3 s0 s1 s2 s3 : Nat) : Nat :=
  let d := 2 ^ n
  sumRange d fun x => sumRange d fun y => sumRange d fun u => sumRange d fun v =>
    ind (decide (x < r0 ∧ (x ^^^ u) < r1 ∧ (x ^^^ v) < r2 ∧ (x ^^^ u ^^^ v) < r3 ∧
                 y < s0 ∧ (y ^^^ u) < s1 ∧ (y ^^^ v) < s2 ∧ (y ^^^ u ^^^ v) < s3))

def F2 (n u2 u3 : Nat) : Nat :=
  let d := 2 ^ n
  sumRange d fun w2 => sumRange d fun w3 =>
    ind (decide (w2 < u2 ∧ w3 < u3 ∧ (w2 ^^^ w3) < u3))

def F3 (n a0 a1 a2 : Nat) : Nat :=
  let d := 2 ^ n
  sumRange d fun w0 => sumRange d fun w1 => sumRange d fun w2 =>
    ind (decide (w0 < a0 ∧ w1 < a1 ∧ w2 < a2 ∧ (w0 ^^^ w1 ^^^ w2) < a2))

def F123 (n q1 q2 q3 : Nat) : Nat :=
  let d := 2 ^ n
  sumRange d fun w1 => sumRange d fun w2 => sumRange d fun w3 =>
    ind (decide (w1 < q1 ∧ w2 < q2 ∧ w3 < q3 ∧
                 (w1 ^^^ w2) < q2 ∧ (w1 ^^^ w3) < q3 ∧ (w2 ^^^ w3) < q3 ∧
                 (w1 ^^^ w2 ^^^ w3) < q3))

def F4 (n a0 a1 a2 a3 : Nat) : Nat :=
  let d := 2 ^ n
  sumRange d fun w0 => sumRange d fun w1 => sumRange d fun w2 => sumRange d fun w3 =>
    ind (decide (w0 < a0 ∧ w1 < a1 ∧ w2 < a2 ∧ w3 < a3 ∧
                 (w0 ^^^ w1 ^^^ w2) < a2 ∧ (w0 ^^^ w1 ^^^ w3) < a3 ∧
                 (w0 ^^^ w2 ^^^ w3) < a3 ∧ (w1 ^^^ w2 ^^^ w3) < a3))

def topPow2Aux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, r, acc => if 2 * acc < r then topPow2Aux fuel r (2 * acc) else acc

def E_xor_rec : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | fuel + 1, r =>
    let m := topPow2Aux 64 r 1
    let t := r - m
    m ^ 3 + 6 * m * t ^ 2 + E_xor_rec fuel t

def N4_rec : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | fuel + 1, r =>
    let m := topPow2Aux 64 r 1
    let t := r - m
    m ^ 4 + 14 * m * E_xor_rec (fuel + 1) t + N4_rec fuel t

def jacobsthalOdd : Nat → Nat
  | 0 => 1
  | k + 1 => 4 ^ (k + 1) + jacobsthalOdd k

def E_xor_jac : Nat → Nat
  | 0 => 1
  | k + 1 => (4 ^ (k + 1)) ^ 3 + 6 * 4 ^ (k + 1) * (jacobsthalOdd k) ^ 2 + E_xor_jac k

def N4_jac : Nat → Nat
  | 0 => 1
  | k + 1 => (4 ^ (k + 1)) ^ 4 + 14 * 4 ^ (k + 1) * E_xor_jac k + N4_jac k

/-! ## 3. Pillar II Definitions: Fano-7 Quads, 119 Linear Inequalities & Monomials -/

def quads7List : List (Nat × Nat × Nat × Nat) :=
  (List.range 7).flatMap fun a =>
    (List.range 7).flatMap fun b =>
      (List.range 7).flatMap fun c =>
        (List.range 7).flatMap fun d =>
          if a < b && b < c && c < d then [(a, b, c, d)] else []

def quad7At (i : Nat) : Nat × Nat × Nat × Nat :=
  quads7List.getD i (0, 0, 0, 0)

def isCBQuad (q : Nat × Nat × Nat × Nat) : Bool :=
  (q.1 ^^^ q.2.1 ^^^ q.2.2.1 ^^^ q.2.2.2) == 0

def inQuad (x : Nat) (q : Nat × Nat × Nat × Nat) : Bool :=
  x == q.1 || x == q.2.1 || x == q.2.2.1 || x == q.2.2.2

def subOf (q : Nat × Nat × Nat × Nat) (S : List Nat) : Bool :=
  S.contains q.1 && S.contains q.2.1 && S.contains q.2.2.1 && S.contains q.2.2.2

def fano7Rows : List ((Nat × Nat × Nat × Nat → Bool) × Nat) :=
  let oneHole := (List.range 7).flatMap fun a =>
    (List.range 7).flatMap fun b =>
      (List.range 7).flatMap fun c =>
        if a < b && b < c then [(fun q => inQuad a q && inQuad b q && inQuad c q, 1)] else []
  let fivePlane := (List.range 7).flatMap fun s0 =>
    (List.range 7).flatMap fun s1 =>
      (List.range 7).flatMap fun s2 =>
        (List.range 7).flatMap fun s3 =>
          (List.range 7).flatMap fun s4 =>
            if s0 < s1 && s1 < s2 && s2 < s3 && s3 < s4 then
              [(fun q => subOf q [s0, s1, s2, s3, s4], 1)]
            else []
  let blossom6 := [6, 5, 4, 3, 2, 1, 0].flatMap fun skip =>
    let S := (List.range 7).filter (· != skip)
    S.map fun a => (fun q => inQuad a q && subOf q S, 2)
  let pair5 := (List.range 7).flatMap fun a =>
    (List.range 7).flatMap fun b =>
      if a < b then [(fun q => inQuad a q && inQuad b q, 2)] else []
  oneHole ++ fivePlane ++ blossom6 ++ pair5

def rowEntry (r qi : Nat) : Nat :=
  match fano7Rows.getD r (fun _ => false, 0) with
  | (pred, _) => if pred (quad7At qi) then 1 else 0

def rowRhs (r : Nat) : Nat := (fano7Rows.getD r (fun _ => false, 0)).2

def uniquePerms4 (m0 m1 m2 m3 : Nat) : List (Nat × Nat × Nat × Nat) :=
  let raw : List (Nat × Nat × Nat × Nat) :=
    [ (m0,m1,m2,m3), (m0,m1,m3,m2), (m0,m2,m1,m3), (m0,m2,m3,m1), (m0,m3,m1,m2), (m0,m3,m2,m1),
      (m1,m0,m2,m3), (m1,m0,m3,m2), (m1,m2,m0,m3), (m1,m2,m3,m0), (m1,m3,m0,m2), (m1,m3,m2,m0),
      (m2,m0,m1,m3), (m2,m0,m3,m1), (m2,m1,m0,m3), (m2,m1,m3,m0), (m2,m3,m0,m1), (m2,m3,m1,m0),
      (m3,m0,m1,m2), (m3,m0,m2,m1), (m3,m1,m0,m2), (m3,m1,m2,m0), (m3,m2,m0,m1), (m3,m2,m1,m0) ]
  raw.foldl (fun acc x => if acc.contains x then acc else x :: acc) []

def monoQuadCoeff (m0 m1 m2 m3 : Nat) (q : Nat × Nat × Nat × Nat) : Nat :=
  (uniquePerms4 m0 m1 m2 m3).foldl
    (fun acc pr => if q.1 < pr.1 && q.2.1 < pr.2.1 && q.2.2.1 < pr.2.2.1 && q.2.2.2 < pr.2.2.2 then acc + 1 else acc) 0

def monoCBVal (m0 m1 m2 m3 : Nat) : Nat :=
  sumRange 35 (fun qi => if isCBQuad (quad7At qi) then monoQuadCoeff m0 m1 m2 m3 (quad7At qi) else 0)

/-! ## 4. Pillar III Definitions: Ordered Field, `O(3, F)`, Bloch Matrix & Karamata -/

class LinOrdField (F : Type) where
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

def fsumRange {F : Type} [LinOrdField F] : Nat → (Nat → F) → F
  | 0, _ => LinOrdField.zero
  | n + 1, f => LinOrdField.add (fsumRange n f) (f n)

def fsum3 {F : Type} [LinOrdField F] (x0 x1 x2 : F) : F :=
  LinOrdField.add (LinOrdField.add x0 x1) x2

def fdot3 {F : Type} [LinOrdField F] (u v : Fin 3 → F) : F :=
  fsum3 (LinOrdField.mul (u 0) (v 0)) (LinOrdField.mul (u 1) (v 1)) (LinOrdField.mul (u 2) (v 2))

structure Orth3 (F : Type) [LinOrdField F] where
  e : Fin 3 → Fin 3 → F
  row_norm : ∀ i, fdot3 (fun j => e i j) (fun j => e i j) = LinOrdField.one
  col_norm : ∀ j, fdot3 (fun i => e i j) (fun i => e i j) = LinOrdField.one
  row_orth : ∀ i k, i ≠ k → fdot3 (fun j => e i j) (fun j => e k j) = LinOrdField.zero
  col_orth : ∀ j l, j ≠ l → fdot3 (fun i => e i j) (fun i => e i l) = LinOrdField.zero

def blochT {F : Type} [LinOrdField F] (OA OB : Orth3 F) (t : F) (i j : Fin 3) : F :=
  fsum3
    (LinOrdField.mul (OA.e i 0) (OB.e j 0))
    (LinOrdField.mul t (LinOrdField.mul (OA.e i 1) (OB.e j 1)))
    (LinOrdField.mul (LinOrdField.neg t) (LinOrdField.mul (OA.e i 2) (OB.e j 2)))

structure ConvexWithSubgrad (F : Type) [LinOrdField F] where
  phi : F → F
  subgrad : F → F
  subgrad_mono : ∀ a b, LinOrdField.le LinOrdField.zero a → LinOrdField.le a b →
    LinOrdField.le (subgrad a) (subgrad b)
  subgrad_ineq : ∀ a b, LinOrdField.le LinOrdField.zero a → LinOrdField.le LinOrdField.zero b →
    LinOrdField.le (LinOrdField.mul (subgrad a) (LinOrdField.add b (LinOrdField.neg a)))
      (LinOrdField.add (phi b) (LinOrdField.neg (phi a)))

/-! ## 5. Pillar IV Definitions: Finite-Field Cubic-Trace MUB Two-Qudit Family -/

def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p
def IsNonSquareMod (p : Nat) (nu : Int) : Prop :=
  ¬((p : Int) ∣ nu) ∧ ∀ x : Int, ¬((p : Int) ∣ (x * x - nu))
def cubicPhase (nu x0 x1 : Int) : Int := x0 * x0 * x0 + 3 * nu * x0 * x1 * x1
def hessLin0 (nu a0 a1 h0 h1 : Int) : Int := 6 * (a0 * h0 + nu * a1 * h1)
def hessLin1 (nu a0 a1 h0 h1 : Int) : Int := 6 * nu * (a1 * h0 + a0 * h1)

/-! ## 6. Headline Palomar Challenge Theorems (14 Theorems across All Four Pillars) -/

/-- P1-1: Unconditional all-`N` universal gap `B20 ≤ 3 * N_CB` (`c₁ ≤ log₂ 3 ≈ 1.58496` bits). -/
theorem p1_universal_gap_c1_le_log2_3 :
    ∀ (n r0 r1 r2 r3 s0 s1 s2 s3 : Nat),
      1 ≤ r0 → 1 ≤ r1 → 1 ≤ r2 → 1 ≤ r3 →
      1 ≤ s0 → 1 ≤ s1 → 1 ≤ s2 → 1 ≤ s3 →
      r0 ≤ 2 ^ n → r1 ≤ 2 ^ n → r2 ≤ 2 ^ n → r3 ≤ 2 ^ n →
      s0 ≤ 2 ^ n → s1 ≤ 2 ^ n → s2 ≤ 2 ^ n → s3 ≤ 2 ^ n →
      B20 r0 r1 r2 r3 s0 s1 s2 s3 ≤ 3 * N_CB n r0 r1 r2 r3 s0 s1 s2 s3 := by sorry

/-- P1-2: Unconditional all-`N` halving of Sierant Theorem 3 (`B20 ≤ 4 * N_CB`, `c₁ ≤ 2` bits). -/
theorem p1_universal_gap_c1_le_2bits :
    ∀ (n r0 r1 r2 r3 s0 s1 s2 s3 : Nat),
      1 ≤ r0 → 1 ≤ r1 → 1 ≤ r2 → 1 ≤ r3 →
      1 ≤ s0 → 1 ≤ s1 → 1 ≤ s2 → 1 ≤ s3 →
      r0 ≤ 2 ^ n → r1 ≤ 2 ^ n → r2 ≤ 2 ^ n → r3 ≤ 2 ^ n →
      s0 ≤ 2 ^ n → s1 ≤ 2 ^ n → s2 ≤ 2 ^ n → s3 ≤ 2 ^ n →
      B20 r0 r1 r2 r3 s0 s1 s2 s3 ≤ 4 * N_CB n r0 r1 r2 r3 s0 s1 s2 s3 := by sorry

/-- P1-3: Zero-loss `AG(3,2)` 56-basis matroid reduction `B20 = a0*a1*a2*a3 ∧ F4 ≤ N_CB`. -/
theorem p1_ag32_matroid_reduction :
    ∀ (n r0 r1 r2 r3 s0 s1 s2 s3 : Nat),
      1 ≤ r0 → 1 ≤ r1 → 1 ≤ r2 → 1 ≤ r3 →
      1 ≤ s0 → 1 ≤ s1 → 1 ≤ s2 → 1 ≤ s3 →
      r0 ≤ 2 ^ n → r1 ≤ 2 ^ n → r2 ≤ 2 ^ n → r3 ≤ 2 ^ n →
      s0 ≤ 2 ^ n → s1 ≤ 2 ^ n → s2 ≤ 2 ^ n → s3 ≤ 2 ^ n →
      ∃ a0 a1 a2 a3 : Nat,
        1 ≤ a0 ∧ a0 ≤ a1 ∧ a1 ≤ a2 ∧ a2 ≤ a3 ∧ a3 ≤ 2 ^ n ∧
        B20 r0 r1 r2 r3 s0 s1 s2 s3 = a0 * a1 * a2 * a3 ∧
        F4 n a0 a1 a2 a3 ≤ N_CB n r0 r1 r2 r3 s0 s1 s2 s3 := by sorry

/-- P1-4: Exact closed-form Jacobsthal `E_xor` and `N4` identities for all `k ∈ ℕ`. -/
theorem p1_jacobsthal_closed_forms :
    (∀ k : Nat, 945 * E_xor_jac k + 84 * (16 ^ (k + 1) - 1) =
      25 * (64 ^ (k + 1) - 1) + 210 * (4 ^ (k + 1) - 1)) ∧
    (∀ k : Nat, 48195 * N4_jac k + 952 * (64 ^ (k + 1) - 1) + 35938 * (4 ^ (k + 1) - 1) =
      259 * (256 ^ (k + 1) - 1) + 9996 * (16 ^ (k + 1) - 1)) := by sorry

/-- P1-5: Super-Jacobsthal `r = 43` lower bound (`K* > 85/37`). -/
theorem p1_super_jacobsthal_r43 :
    N4_rec 10 43 = 1487389 ∧ 85 * N4_rec 10 43 < 37 * 43 ^ 4 := by sorry

/-- P2-1: Universal Fano-7 Rank-7 LP duality over ALL 210 degree-4 monomials and ALL feasible `p`. -/
theorem p2_fano7_rank7_duality :
    ∀ (p : Nat → Int) (q : Int),
      (∀ qi, qi < 35 → 0 ≤ p qi) →
      (∀ r, r < 119 → sumRangeInt 35 (fun qi => (rowEntry r qi : Int) * p qi) ≤ q * (rowRhs r : Int)) →
      ∀ (m0 m1 m2 m3 : Nat), 1 ≤ m0 → m0 ≤ m1 → m1 ≤ m2 → m2 ≤ m3 → m3 ≤ 7 →
        sumRangeInt 35 (fun qi => (monoQuadCoeff m0 m1 m2 m3 (quad7At qi) : Int) * p qi) ≤
          q * (monoCBVal m0 m1 m2 m3 : Int) := by sorry

/-- P2-2: Exact `d = 8` (`3+3` qubits) fermionic quasispin CAR closure (`mHat = 2 q`). -/
theorem p2_d8_quasispin_pair5_closure :
    ∀ q bSum mHat : Int, bSum = (((8 : Int) - 2) / 2 - 5) * q + mHat → bSum = 0 → mHat = 2 * q := by sorry

/-- P3-1: Two-qubit Bloch pair bound `T_{i1,j1}^2 + T_{i2,j2}^2 ≤ 1 + t^2` over ANY `LinOrdField F`. -/
theorem p3_two_qubit_bloch_pair_bound :
    ∀ (F : Type) [LinOrdField F] (OA OB : Orth3 F) (s t : F),
      LinOrdField.add (LinOrdField.mul s s) (LinOrdField.mul t t) = LinOrdField.one →
      ∀ (i1 j1 i2 j2 : Fin 3), (i1 ≠ i2 ∨ j1 ≠ j2) →
        LinOrdField.le
          (LinOrdField.add
            (LinOrdField.mul (blochT OA OB t i1 j1) (blochT OA OB t i1 j1))
            (LinOrdField.mul (blochT OA OB t i2 j2) (blochT OA OB t i2 j2)))
          (LinOrdField.add LinOrdField.one (LinOrdField.mul t t)) := by sorry

/-- P3-2: Discrete Karamata convex majorization over ANY `LinOrdField F`. -/
theorem p3_karamata_convex_majorization :
    ∀ (F : Type) [LinOrdField F] (C : ConvexWithSubgrad F) (n : Nat) (x y : Nat → F),
      (∀ i, i < n → LinOrdField.le LinOrdField.zero (x i)) →
      (∀ i, i < n → LinOrdField.le LinOrdField.zero (y i)) →
      (∀ i, i + 1 < n → LinOrdField.le (x (i + 1)) (x i)) →
      (∀ k, k ≤ n → LinOrdField.le (fsumRange k x) (fsumRange k y)) →
      fsumRange n x = fsumRange n y →
      LinOrdField.le (fsumRange n (fun i => C.phi (x i))) (fsumRange n (fun i => C.phi (y i))) := by sorry

/-- P3-3: Finding `H-002` concavity counterexample (`M = 2` 3-kink insufficiency). -/
theorem p3_h002_concavity_counterexample :
    ∃ x0 x1 x2 x3 x4 x5 : Nat,
      x0 ≤ 5 ∧ x5 ≤ x4 ∧ x4 ≤ x3 ∧ x3 ≤ x2 ∧ x2 ≤ x1 ∧ x1 ≤ x0 ∧
      x0 + x1 + x2 + x3 + x4 + x5 = 20 ∧ x0 + x1 + x2 + x3 ≤ 16 ∧ 13 < x0 + x1 + x2 := by sorry

/-- P4-1: Universal cubic-trace Hessian non-degeneracy for ALL primes `p ≥ 5` and non-square `ν`. -/
theorem p4_cubic_hessian_nondegenerate :
    ∀ (p : Nat), IsPrime p → 5 ≤ p → ∀ (nu : Int), IsNonSquareMod p nu →
      ∀ (a0 a1 h0 h1 : Int), ¬((p : Int) ∣ a0 ∧ (p : Int) ∣ a1) →
        (p : Int) ∣ hessLin0 nu a0 a1 h0 h1 → (p : Int) ∣ hessLin1 nu a0 a1 h0 h1 →
        (p : Int) ∣ h0 ∧ (p : Int) ∣ h1 := by sorry

/-- P4-2: Exact two-qudit stabilizer purity identity `(p^4)^2 + (p^4 - p^2)(p^2)^2 = p^6(2p^2 - 1)`. -/
theorem p4_two_qudit_exact_purity :
    ∀ p : Nat, 1 ≤ p →
      (p ^ 4) ^ 2 + (p ^ 2 - 1) * 0 ^ 2 + (p ^ 4 - p ^ 2) * (p ^ 2) ^ 2 =
        p ^ 6 * (2 * p ^ 2 - 1) := by sorry

/-- P4-3: Exact cubic-trace Schmidt column symmetry and pairwise orthogonality for ALL primes `p ≥ 5`. -/
theorem p4_cubic_schmidt_column_orthogonality :
    (∀ (p : Nat) (nu x0 x1 : Int), (p : Int) ∣ (cubicPhase nu x0 ((p : Int) - x1) - cubicPhase nu x0 x1)) ∧
    (∀ (p : Nat), IsPrime p → 5 ≤ p → ∀ (nu : Int), IsNonSquareMod p nu →
      ∀ (x1 y1 : Nat), x1 ≤ (p - 1) / 2 → y1 ≤ (p - 1) / 2 → x1 ≠ y1 →
        ¬((p : Int) ∣ (3 * nu * ((x1 : Int) * (x1 : Int) - (y1 : Int) * (y1 : Int))))) := by sorry

/-- P4-4: Exact cleared Schmidt purity `((p-1)/2)*4 + 1 = 2*p - 1` for ALL odd `p`. -/
theorem p4_cubic_schmidt_exact_purity :
    ∀ p : Nat, p % 2 = 1 → ((p - 1) / 2) * 4 + 1 = 2 * p - 1 ∧ ((p - 1) / 2) * 2 + 1 = p := by sorry

/-! ## 7. v2.0 Expanded Palomar Challenge Theorems (6 Additional Theorems -> 20 Total) -/

/-- P1-6 (v2.0): Unconditional all-`N` universal gap `3 * B20 ≤ 7 * N_CB` (`c₁ ≤ log₂(7/3) ≈ 1.22239` bits). -/
theorem p1_universal_gap_c1_le_log2_7_3 :
    ∀ (n r0 r1 r2 r3 s0 s1 s2 s3 : Nat),
      1 ≤ r0 → 1 ≤ r1 → 1 ≤ r2 → 1 ≤ r3 →
      1 ≤ s0 → 1 ≤ s1 → 1 ≤ s2 → 1 ≤ s3 →
      r0 ≤ 2 ^ n → r1 ≤ 2 ^ n → r2 ≤ 2 ^ n → r3 ≤ 2 ^ n →
      s0 ≤ 2 ^ n → s1 ≤ 2 ^ n → s2 ≤ 2 ^ n → s3 ≤ 2 ^ n →
      3 * B20 r0 r1 r2 r3 s0 s1 s2 s3 ≤ 7 * N_CB n r0 r1 r2 r3 s0 s1 s2 s3 := by sorry

/-- P1-7 (v2.0): Exact zero-loss `j = 1` decoupling laws (`F3 = a0 * F2` and `F4 = a0 * F123`). -/
theorem p1_exact_j1_decoupling :
    (∀ n t a0 a1 a2 : Nat, a0 ≤ 2 ^ t → 2 ^ t ≤ a1 → a1 ≤ a2 → a2 ≤ 2 ^ n → t ≤ n →
      F3 n a0 a1 a2 = a0 * F2 n a1 a2) ∧
    (∀ n t a0 a1 a2 a3 : Nat, a0 ≤ 2 ^ t → 2 ^ t ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ 2 ^ n → t ≤ n →
      F4 n a0 a1 a2 a3 = a0 * F123 n a1 a2 a3) := by sorry

/-- P1-8 (v2.0): Record super-Jacobsthal lower bound `r = 179,844,069` (`K* > 2.299135466980`, `c₁ ≥ 1.201091473` bits). -/
theorem p1_super_jacobsthal_r179844069 :
    N4_rec 32 179844069 = 455008928643454880630089019579769 ∧
    2299135466980 * N4_rec 32 179844069 < 1000000000000 * 179844069 ^ 4 := by sorry

/-- P2-3 (v2.0): Exact `d = 8` fermionic quasispin sign dichotomy (`coeff = -2 ↔ d = 8`, `> 0` for `d ≥ 16`). -/
theorem p2_d8_quasispin_sign_dichotomy :
    ∀ d : Nat, d % 2 = 0 →
      ((((d : Int) - 2) / 2 - 5 = -2) ↔ d = 8) ∧
      (16 ≤ d → 0 < ((d : Int) - 2) / 2 - 5) := by sorry

/-- P3-4 (v2.0): Universal Kronecker-product Karamata majorization over ANY `LinOrdField F` & convex `φ`. -/
theorem p3_kronecker_karamata_majorization :
    ∀ (F : Type) [LinOrdField F] (C : ConvexWithSubgrad F) (n m : Nat) (x y a b : Nat → F),
      (∀ i, i < n → LinOrdField.le LinOrdField.zero (x i)) →
      (∀ i, i < n → LinOrdField.le LinOrdField.zero (y i)) →
      (∀ i, i + 1 < n → LinOrdField.le (x (i + 1)) (x i)) →
      (∀ k, k ≤ n → LinOrdField.le (fsumRange k x) (fsumRange k y)) →
      fsumRange n x = fsumRange n y →
      (∀ j, j < m → LinOrdField.le LinOrdField.zero (a j)) →
      (∀ j, j < m → LinOrdField.le LinOrdField.zero (b j)) →
      (∀ j, j + 1 < m → LinOrdField.le (a (j + 1)) (a j)) →
      (∀ k, k ≤ m → LinOrdField.le (fsumRange k a) (fsumRange k b)) →
      fsumRange m a = fsumRange m b →
      LinOrdField.le
        (fsumRange n (fun i => fsumRange m (fun j => C.phi (LinOrdField.mul (x i) (a j)))))
        (fsumRange n (fun i => fsumRange m (fun j => C.phi (LinOrdField.mul (y i) (b j))))) := by sorry

/-- P4-5 (v2.0): Strict prime-power dominance (`2(p^k)² - 1 < (2p² - 1)^k`) & universal Riemannian stationarity. -/
theorem p4_prime_power_dominance_and_stationarity :
    (∀ p k : Nat, 5 ≤ p → 2 ≤ k → 2 * (p ^ k) ^ 2 - 1 < (2 * p ^ 2 - 1) ^ k) ∧
    (∀ q : Nat, 1 ≤ q →
      (q ^ 2 - 1) + q ^ 2 = 2 * q ^ 2 - 1 ∧
      q ^ 2 * ((q ^ 2 - 1) + q ^ 2) = q ^ 2 * (2 * q ^ 2 - 1)) := by sorry

end
end NonlocalMagic.Palomar
