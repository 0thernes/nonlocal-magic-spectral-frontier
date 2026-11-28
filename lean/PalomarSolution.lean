module
-- SPDX-License-Identifier: Apache-2.0
public import NonlocalMagic
public import Solution

/-!
# Palomar Comparator Solution (`nonlocal-magic-spectral-frontier`)

Complete zero-`sorry` implementation of all 14 Palomar Registry Comparator theorems
matching `PalomarChallenge.lean` verbatim, discharged directly from `NonlocalMagic.*`.
-/

namespace NonlocalMagic.Palomar
@[expose] public section

/-! ## 1. Verbatim Definition Block (Identical to `PalomarChallenge.lean`) -/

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

def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p
def IsNonSquareMod (p : Nat) (nu : Int) : Prop :=
  ¬((p : Int) ∣ nu) ∧ ∀ x : Int, ¬((p : Int) ∣ (x * x - nu))
def cubicPhase (nu x0 x1 : Int) : Int := x0 * x0 * x0 + 3 * nu * x0 * x1 * x1
def hessLin0 (nu a0 a1 h0 h1 : Int) : Int := 6 * (a0 * h0 + nu * a1 * h1)
def hessLin1 (nu a0 a1 h0 h1 : Int) : Int := 6 * nu * (a1 * h0 + a0 * h1)

/-! ## 2. Exact Equivalence Bridges to `NonlocalMagic.*` -/

private theorem sumRange_eq_lib : ∀ n f, sumRange n f = NonlocalMagic.sumRange n f := by
  intro n f; induction n with | zero => rfl | succ k ih => simp [sumRange, NonlocalMagic.sumRange, ih]

private theorem sumRangeInt_eq_lib : ∀ n f, sumRangeInt n f = NonlocalMagic.sumRangeInt n f := by
  intro n f; induction n with | zero => rfl | succ k ih => simp [sumRangeInt, NonlocalMagic.sumRangeInt, ih]

private theorem minList_eq_lib : ∀ xs, minList xs = NonlocalMagic.Pillar1.minList xs := by
  intro xs; induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with | nil => rfl | cons y ys => simp [minList, NonlocalMagic.Pillar1.minList, ih]

private theorem B20_eq_lib (r0 r1 r2 r3 s0 s1 s2 s3 : Nat) :
    B20 r0 r1 r2 r3 s0 s1 s2 s3 = NonlocalMagic.Pillar1.B20 r0 r1 r2 r3 s0 s1 s2 s3 := by
  unfold B20 NonlocalMagic.Pillar1.B20; exact minList_eq_lib _

private theorem N_CB_eq_lib (n r0 r1 r2 r3 s0 s1 s2 s3 : Nat) :
    N_CB n r0 r1 r2 r3 s0 s1 s2 s3 = NonlocalMagic.Pillar1.N_CB n r0 r1 r2 r3 s0 s1 s2 s3 := by
  unfold N_CB NonlocalMagic.Pillar1.N_CB
  rw [sumRange_eq_lib]; apply NonlocalMagic.sumRange_congr; intro x _
  rw [sumRange_eq_lib]; apply NonlocalMagic.sumRange_congr; intro y _
  rw [sumRange_eq_lib]; apply NonlocalMagic.sumRange_congr; intro u _
  rw [sumRange_eq_lib]; rfl

private theorem F2_eq_lib (n u2 u3 : Nat) :
    F2 n u2 u3 = NonlocalMagic.Pillar1.F2 n u2 u3 := by
  unfold F2 NonlocalMagic.Pillar1.F2
  rw [sumRange_eq_lib]; apply NonlocalMagic.sumRange_congr; intro w2 _
  rw [sumRange_eq_lib]; rfl

private theorem F3_eq_lib (n a0 a1 a2 : Nat) :
    F3 n a0 a1 a2 = NonlocalMagic.Pillar1.F3 n a0 a1 a2 := by
  unfold F3 NonlocalMagic.Pillar1.F3
  rw [sumRange_eq_lib]; apply NonlocalMagic.sumRange_congr; intro w0 _
  rw [sumRange_eq_lib]; apply NonlocalMagic.sumRange_congr; intro w1 _
  rw [sumRange_eq_lib]; rfl

private theorem F123_eq_lib (n q1 q2 q3 : Nat) :
    F123 n q1 q2 q3 = NonlocalMagic.Pillar1.F123 n q1 q2 q3 := by
  unfold F123 NonlocalMagic.Pillar1.F123
  rw [sumRange_eq_lib]; apply NonlocalMagic.sumRange_congr; intro w1 _
  rw [sumRange_eq_lib]; apply NonlocalMagic.sumRange_congr; intro w2 _
  rw [sumRange_eq_lib]; rfl

private theorem F4_eq_lib (n a0 a1 a2 a3 : Nat) :
    F4 n a0 a1 a2 a3 = NonlocalMagic.Pillar1.F4 n a0 a1 a2 a3 := by
  unfold F4 NonlocalMagic.Pillar1.F4
  rw [sumRange_eq_lib]; apply NonlocalMagic.sumRange_congr; intro w0 _
  rw [sumRange_eq_lib]; apply NonlocalMagic.sumRange_congr; intro w1 _
  rw [sumRange_eq_lib]; apply NonlocalMagic.sumRange_congr; intro w2 _
  rw [sumRange_eq_lib]; rfl

private theorem jacOdd_eq_lib : ∀ k, jacobsthalOdd k = NonlocalMagic.Pillar1.jacobsthalOdd k := by
  intro k; induction k with | zero => rfl | succ j ih => simp [jacobsthalOdd, NonlocalMagic.Pillar1.jacobsthalOdd, ih]

private theorem E_xor_jac_eq_lib : ∀ k, E_xor_jac k = NonlocalMagic.Pillar1.E_xor_jac k := by
  intro k; induction k with | zero => rfl | succ j ih => simp [E_xor_jac, NonlocalMagic.Pillar1.E_xor_jac, jacOdd_eq_lib, ih]

private theorem N4_jac_eq_lib : ∀ k, N4_jac k = NonlocalMagic.Pillar1.N4_jac k := by
  intro k; induction k with | zero => rfl | succ j ih => simp [N4_jac, NonlocalMagic.Pillar1.N4_jac, E_xor_jac_eq_lib, ih]

private def ch2 (n : Nat) : Nat := n * (n + 1) / 2
private def ch3 (n : Nat) : Nat := n * (n + 1) * (n + 2) / 6
private def ch4 (n : Nat) : Nat := n * (n + 1) * (n + 2) * (n + 3) / 24

private def monoIdx (a b c d : Nat) : Nat :=
  (210 - ch4 (7 - a)) + (ch3 (7 - a) - ch3 (7 - b)) + (ch2 (7 - b) - ch2 (7 - c)) + (d - c)

private theorem fano7_quads_match :
    (List.range 35).all (fun qi => quad7At qi == NonlocalMagic.Pillar2.quad7At qi) = true := by decide

private theorem fano7_rows_match_b0 :
    (List.range 40).all (fun r =>
      (rowRhs r == NonlocalMagic.Pillar2.rowRhs r) &&
      (List.range 35).all (fun qi => rowEntry r qi == NonlocalMagic.Pillar2.rowEntry r qi)) = true := by decide

private theorem fano7_rows_match_b1 :
    (List.range 40).all (fun k => let r := 40 + k
      (rowRhs r == NonlocalMagic.Pillar2.rowRhs r) &&
      (List.range 35).all (fun qi => rowEntry r qi == NonlocalMagic.Pillar2.rowEntry r qi)) = true := by decide

private theorem fano7_rows_match_b2 :
    (List.range 39).all (fun k => let r := 80 + k
      (rowRhs r == NonlocalMagic.Pillar2.rowRhs r) &&
      (List.range 35).all (fun qi => rowEntry r qi == NonlocalMagic.Pillar2.rowEntry r qi)) = true := by decide

private theorem fano7_rows_match_spec (r : Nat) (hr : r < 119) :
    rowRhs r = NonlocalMagic.Pillar2.rowRhs r ∧
    ∀ qi, qi < 35 → rowEntry r qi = NonlocalMagic.Pillar2.rowEntry r qi := by
  have hcheck : (rowRhs r == NonlocalMagic.Pillar2.rowRhs r) &&
      (List.range 35).all (fun qi => rowEntry r qi == NonlocalMagic.Pillar2.rowEntry r qi) = true := by
    by_cases h0 : r < 40
    · exact List.all_eq_true.mp fano7_rows_match_b0 r (List.mem_range.mpr h0)
    · by_cases h1 : r < 80
      · have h := List.all_eq_true.mp fano7_rows_match_b1 (r - 40) (List.mem_range.mpr (by omega))
        have heq : 40 + (r - 40) = r := by omega
        simpa [heq] using h
      · have h := List.all_eq_true.mp fano7_rows_match_b2 (r - 80) (List.mem_range.mpr (by omega))
        have heq : 80 + (r - 80) = r := by omega
        simpa [heq] using h
  have hpair := Bool.and_eq_true _ _ |>.mp hcheck
  exact ⟨beq_iff_eq.mp hpair.1, fun qi hqi => beq_iff_eq.mp (List.all_eq_true.mp hpair.2 qi (List.mem_range.mpr hqi))⟩

private theorem monoQuadCoeff_eq_lib (m0 m1 m2 m3 : Nat) (q : Nat × Nat × Nat × Nat) :
    monoQuadCoeff m0 m1 m2 m3 q = NonlocalMagic.Pillar2.monoQuadCoeff m0 m1 m2 m3 q := by
  rfl

private def checkMonosForA (a : Nat) : Bool :=
  (List.range 7).all fun b =>
    (List.range 7).all fun c =>
      (List.range 7).all fun d =>
        if a ≤ b && b ≤ c && c ≤ d then
          let idx := monoIdx a b c d
          let e := NonlocalMagic.Pillar2.fano7CertAt idx
          (idx < 210) && (e.1 == (a + 1, b + 1, c + 1, d + 1)) && (e.2.1 == monoCBVal (a + 1) (b + 1) (c + 1) (d + 1))
        else true

private theorem fano7_monos_a0 : checkMonosForA 0 = true := by decide
private theorem fano7_monos_a1 : checkMonosForA 1 = true := by decide
private theorem fano7_monos_a2 : checkMonosForA 2 = true := by decide
private theorem fano7_monos_a3 : checkMonosForA 3 = true := by decide
private theorem fano7_monos_a4 : checkMonosForA 4 = true := by decide
private theorem fano7_monos_a5 : checkMonosForA 5 = true := by decide
private theorem fano7_monos_a6 : checkMonosForA 6 = true := by decide

private theorem fano7_monos_all (a : Nat) (ha : a < 7) : checkMonosForA a = true := by
  match a, ha with
  | 0, _ => exact fano7_monos_a0
  | 1, _ => exact fano7_monos_a1
  | 2, _ => exact fano7_monos_a2
  | 3, _ => exact fano7_monos_a3
  | 4, _ => exact fano7_monos_a4
  | 5, _ => exact fano7_monos_a5
  | 6, _ => exact fano7_monos_a6

/-! ## 3. Complete Kernel-Checked Proofs of All 14 Palomar Theorems -/

theorem p1_universal_gap_c1_le_log2_3 :
    ∀ (n r0 r1 r2 r3 s0 s1 s2 s3 : Nat),
      1 ≤ r0 → 1 ≤ r1 → 1 ≤ r2 → 1 ≤ r3 →
      1 ≤ s0 → 1 ≤ s1 → 1 ≤ s2 → 1 ≤ s3 →
      r0 ≤ 2 ^ n → r1 ≤ 2 ^ n → r2 ≤ 2 ^ n → r3 ≤ 2 ^ n →
      s0 ≤ 2 ^ n → s1 ≤ 2 ^ n → s2 ≤ 2 ^ n → s3 ≤ 2 ^ n →
      B20 r0 r1 r2 r3 s0 s1 s2 s3 ≤ 3 * N_CB n r0 r1 r2 r3 s0 s1 s2 s3 := by
  intro n r0 r1 r2 r3 s0 s1 s2 s3 hr0 hr1 hr2 hr3 hs0 hs1 hs2 hs3 mr0 mr1 mr2 mr3 ms0 ms1 ms2 ms3
  rw [B20_eq_lib, N_CB_eq_lib]
  exact NonlocalMagic.Pillar1.thm_universal_gap_c1_le_log2_3 n r0 r1 r2 r3 s0 s1 s2 s3
    hr0 hr1 hr2 hr3 hs0 hs1 hs2 hs3 mr0 mr1 mr2 mr3 ms0 ms1 ms2 ms3

theorem p1_universal_gap_c1_le_2bits :
    ∀ (n r0 r1 r2 r3 s0 s1 s2 s3 : Nat),
      1 ≤ r0 → 1 ≤ r1 → 1 ≤ r2 → 1 ≤ r3 →
      1 ≤ s0 → 1 ≤ s1 → 1 ≤ s2 → 1 ≤ s3 →
      r0 ≤ 2 ^ n → r1 ≤ 2 ^ n → r2 ≤ 2 ^ n → r3 ≤ 2 ^ n →
      s0 ≤ 2 ^ n → s1 ≤ 2 ^ n → s2 ≤ 2 ^ n → s3 ≤ 2 ^ n →
      B20 r0 r1 r2 r3 s0 s1 s2 s3 ≤ 4 * N_CB n r0 r1 r2 r3 s0 s1 s2 s3 := by
  intro n r0 r1 r2 r3 s0 s1 s2 s3 hr0 hr1 hr2 hr3 hs0 hs1 hs2 hs3 mr0 mr1 mr2 mr3 ms0 ms1 ms2 ms3
  have h := p1_universal_gap_c1_le_log2_3 n r0 r1 r2 r3 s0 s1 s2 s3
    hr0 hr1 hr2 hr3 hs0 hs1 hs2 hs3 mr0 mr1 mr2 mr3 ms0 ms1 ms2 ms3
  omega

theorem p1_ag32_matroid_reduction :
    ∀ (n r0 r1 r2 r3 s0 s1 s2 s3 : Nat),
      1 ≤ r0 → 1 ≤ r1 → 1 ≤ r2 → 1 ≤ r3 →
      1 ≤ s0 → 1 ≤ s1 → 1 ≤ s2 → 1 ≤ s3 →
      r0 ≤ 2 ^ n → r1 ≤ 2 ^ n → r2 ≤ 2 ^ n → r3 ≤ 2 ^ n →
      s0 ≤ 2 ^ n → s1 ≤ 2 ^ n → s2 ≤ 2 ^ n → s3 ≤ 2 ^ n →
      ∃ a0 a1 a2 a3 : Nat,
        1 ≤ a0 ∧ a0 ≤ a1 ∧ a1 ≤ a2 ∧ a2 ≤ a3 ∧ a3 ≤ 2 ^ n ∧
        B20 r0 r1 r2 r3 s0 s1 s2 s3 = a0 * a1 * a2 * a3 ∧
        F4 n a0 a1 a2 a3 ≤ N_CB n r0 r1 r2 r3 s0 s1 s2 s3 := by
  intro n r0 r1 r2 r3 s0 s1 s2 s3 hr0 hr1 hr2 hr3 hs0 hs1 hs2 hs3 mr0 mr1 mr2 mr3 ms0 ms1 ms2 ms3
  obtain ⟨a0, a1, a2, a3, h1, h01, h12, h23, h3n, hB, hF⟩ :=
    NonlocalMagic.Pillar1.thm_ag32_matroid_reduction n r0 r1 r2 r3 s0 s1 s2 s3
      hr0 hr1 hr2 hr3 hs0 hs1 hs2 hs3 mr0 mr1 mr2 mr3 ms0 ms1 ms2 ms3
  exact ⟨a0, a1, a2, a3, h1, h01, h12, h23, h3n, by rw [B20_eq_lib]; exact hB, by rw [F4_eq_lib, N_CB_eq_lib]; exact hF⟩

theorem p1_jacobsthal_closed_forms :
    (∀ k : Nat, 945 * E_xor_jac k + 84 * (16 ^ (k + 1) - 1) =
      25 * (64 ^ (k + 1) - 1) + 210 * (4 ^ (k + 1) - 1)) ∧
    (∀ k : Nat, 48195 * N4_jac k + 952 * (64 ^ (k + 1) - 1) + 35938 * (4 ^ (k + 1) - 1) =
      259 * (256 ^ (k + 1) - 1) + 9996 * (16 ^ (k + 1) - 1)) :=
  ⟨fun k => by rw [E_xor_jac_eq_lib]; exact NonlocalMagic.Pillar1.thm_jacobsthal_E_xor_closed k,
   fun k => by rw [N4_jac_eq_lib]; exact NonlocalMagic.Pillar1.thm_jacobsthal_N4_closed k⟩

theorem p1_super_jacobsthal_r43 :
    N4_rec 10 43 = 1487389 ∧ 85 * N4_rec 10 43 < 37 * 43 ^ 4 := by
  decide

theorem p2_fano7_rank7_duality :
    ∀ (p : Nat → Int) (q : Int),
      (∀ qi, qi < 35 → 0 ≤ p qi) →
      (∀ r, r < 119 → sumRangeInt 35 (fun qi => (rowEntry r qi : Int) * p qi) ≤ q * (rowRhs r : Int)) →
      ∀ (m0 m1 m2 m3 : Nat), 1 ≤ m0 → m0 ≤ m1 → m1 ≤ m2 → m2 ≤ m3 → m3 ≤ 7 →
        sumRangeInt 35 (fun qi => (monoQuadCoeff m0 m1 m2 m3 (quad7At qi) : Int) * p qi) ≤
          q * (monoCBVal m0 m1 m2 m3 : Int) := by
  intro p q hp hfeas m0 m1 m2 m3 hm0 h01 h12 h23 hm3
  have hcongr : ∀ n (f g : Nat → Int), (∀ i, i < n → f i = g i) →
      NonlocalMagic.sumRangeInt n f = NonlocalMagic.sumRangeInt n g := by
    intro n f g hfg; induction n with
    | zero => rfl
    | succ k ih =>
      simp only [NonlocalMagic.sumRangeInt, ih (fun i hi => hfg i (Nat.lt_succ_of_lt hi)), hfg k (Nat.lt_succ_self k)]
  have hfeas_lib : ∀ r, r < 119 →
      NonlocalMagic.sumRangeInt 35 (fun qi => (NonlocalMagic.Pillar2.rowEntry r qi : Int) * p qi) ≤
        q * (NonlocalMagic.Pillar2.rowRhs r : Int) := by
    intro r hr
    obtain ⟨hrhs_eq, hent_eq⟩ := fano7_rows_match_spec r hr
    have hf := hfeas r hr
    rw [sumRangeInt_eq_lib, hrhs_eq] at hf
    rw [hcongr 35 _ _ (fun qi hqi => by rw [hent_eq qi hqi])] at hf
    exact hf
  have hchk := fano7_monos_all (m0 - 1) (by omega)
  unfold checkMonosForA at hchk
  have h2 := List.all_eq_true.mp hchk (m1 - 1) (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 (m2 - 1) (List.mem_range.mpr (by omega))
  have h4 := List.all_eq_true.mp h3 (m3 - 1) (List.mem_range.mpr (by omega))
  have hcond : (m0 - 1 ≤ m1 - 1 && m1 - 1 ≤ m2 - 1 && m2 - 1 ≤ m3 - 1) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [hcond, ite_true] at h4
  have heq0 : m0 - 1 + 1 = m0 := by omega
  have heq1 : m1 - 1 + 1 = m1 := by omega
  have heq2 : m2 - 1 + 1 = m2 := by omega
  have heq3 : m3 - 1 + 1 = m3 := by omega
  rw [heq0, heq1, heq2, heq3] at h4
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h4
  obtain ⟨⟨hidx_lt, hmono_eq⟩, hcb_eq⟩ := h4
  let idx := monoIdx (m0 - 1) (m1 - 1) (m2 - 1) (m3 - 1)
  have hsound := NonlocalMagic.Pillar2.fano7_dual_soundness p q hp hfeas_lib
    (NonlocalMagic.Pillar2.fano7CertAt idx) (NonlocalMagic.Pillar2.thm_fano7_all_210_duals_valid idx hidx_lt)
  rw [hmono_eq, hcb_eq] at hsound
  rw [sumRangeInt_eq_lib]
  rw [hcongr 35 _ _ (fun qi hqi => by
    have hq := beq_iff_eq.mp (List.all_eq_true.mp fano7_quads_match qi (List.mem_range.mpr hqi))
    rw [hq, monoQuadCoeff_eq_lib])]
  exact hsound

theorem p2_d8_quasispin_pair5_closure :
    ∀ q bSum mHat : Int, bSum = (((8 : Int) - 2) / 2 - 5) * q + mHat → bSum = 0 → mHat = 2 * q :=
  NonlocalMagic.Pillar2.thm_d8_quasispin_pair5_closure

@[instance_reducible] private def toLibField {F : Type} (inst : LinOrdField F) : NonlocalMagic.Pillar3.LinOrdField F where
  zero := inst.zero
  one := inst.one
  add := inst.add
  neg := inst.neg
  mul := inst.mul
  inv := inst.inv
  le := inst.le
  add_assoc := inst.add_assoc
  add_comm := inst.add_comm
  zero_add := inst.zero_add
  add_neg := inst.add_neg
  mul_assoc := inst.mul_assoc
  mul_comm := inst.mul_comm
  one_mul := inst.one_mul
  left_distrib := inst.left_distrib
  mul_inv := inst.mul_inv
  le_refl := inst.le_refl
  le_trans := inst.le_trans
  le_total := inst.le_total
  add_le_add_left := inst.add_le_add_left
  mul_nonneg := inst.mul_nonneg
  zero_lt_one := inst.zero_lt_one

theorem p3_two_qubit_bloch_pair_bound :
    ∀ (F : Type) [LinOrdField F] (OA OB : Orth3 F) (s t : F),
      LinOrdField.add (LinOrdField.mul s s) (LinOrdField.mul t t) = LinOrdField.one →
      ∀ (i1 j1 i2 j2 : Fin 3), (i1 ≠ i2 ∨ j1 ≠ j2) →
        LinOrdField.le
          (LinOrdField.add
            (LinOrdField.mul (blochT OA OB t i1 j1) (blochT OA OB t i1 j1))
            (LinOrdField.mul (blochT OA OB t i2 j2) (blochT OA OB t i2 j2)))
          (LinOrdField.add LinOrdField.one (LinOrdField.mul t t)) := by
  intro F inst OA OB s t hst i1 j1 i2 j2 hne
  letI : NonlocalMagic.Pillar3.LinOrdField F := toLibField inst
  let OA' : NonlocalMagic.Pillar3.Orth3 F := ⟨OA.e, OA.row_norm, OA.col_norm, OA.row_orth, OA.col_orth⟩
  let OB' : NonlocalMagic.Pillar3.Orth3 F := ⟨OB.e, OB.row_norm, OB.col_norm, OB.row_orth, OB.col_orth⟩
  exact NonlocalMagic.Pillar3.blochT_any_two_le OA' OB' hst i1 j1 i2 j2
    (fun heq => by cases heq; rcases hne with h | h <;> exact h rfl)

theorem p3_karamata_convex_majorization :
    ∀ (F : Type) [LinOrdField F] (C : ConvexWithSubgrad F) (n : Nat) (x y : Nat → F),
      (∀ i, i < n → LinOrdField.le LinOrdField.zero (x i)) →
      (∀ i, i < n → LinOrdField.le LinOrdField.zero (y i)) →
      (∀ i, i + 1 < n → LinOrdField.le (x (i + 1)) (x i)) →
      (∀ k, k ≤ n → LinOrdField.le (fsumRange k x) (fsumRange k y)) →
      fsumRange n x = fsumRange n y →
      LinOrdField.le (fsumRange n (fun i => C.phi (x i))) (fsumRange n (fun i => C.phi (y i))) := by
  intro F inst C n x y hx hy ha hpart heq
  letI : NonlocalMagic.Pillar3.LinOrdField F := toLibField inst
  let C' : NonlocalMagic.Pillar3.ConvexWithSubgrad F := ⟨C.phi, C.subgrad, C.subgrad_mono, C.subgrad_ineq⟩
  have hfsum : ∀ k (g : Nat → F), fsumRange k g = NonlocalMagic.Pillar3.fsumRange k g := by
    intro k g; induction k with | zero => rfl | succ m ih => exact congrArg (fun z => inst.add z (g m)) ih
  rw [hfsum, hfsum]
  exact NonlocalMagic.Pillar3.thm_karamata_convex C' n x y hx hy ha
    (fun k hk => by rw [← hfsum, ← hfsum]; exact hpart k hk)
    (by rw [← hfsum, ← hfsum]; exact heq)

theorem p3_h002_concavity_counterexample :
    ∃ x0 x1 x2 x3 x4 x5 : Nat,
      x0 ≤ 5 ∧ x5 ≤ x4 ∧ x4 ≤ x3 ∧ x3 ≤ x2 ∧ x2 ≤ x1 ∧ x1 ≤ x0 ∧
      x0 + x1 + x2 + x3 + x4 + x5 = 20 ∧ x0 + x1 + x2 + x3 ≤ 16 ∧ 13 < x0 + x1 + x2 :=
  NonlocalMagic.AdversarialTests.thm_H002_concavity_counterexample

theorem p4_cubic_hessian_nondegenerate :
    ∀ (p : Nat), IsPrime p → 5 ≤ p → ∀ (nu : Int), IsNonSquareMod p nu →
      ∀ (a0 a1 h0 h1 : Int), ¬((p : Int) ∣ a0 ∧ (p : Int) ∣ a1) →
        (p : Int) ∣ hessLin0 nu a0 a1 h0 h1 → (p : Int) ∣ hessLin1 nu a0 a1 h0 h1 →
        (p : Int) ∣ h0 ∧ (p : Int) ∣ h1 :=
  fun _ hp hp5 _ hnu _ _ _ _ ha hl0 hl1 =>
    NonlocalMagic.Pillar4.thm_cubic_hessian_nondegenerate hp hp5 hnu ha hl0 hl1

theorem p4_two_qudit_exact_purity :
    ∀ p : Nat, 1 ≤ p →
      (p ^ 4) ^ 2 + (p ^ 2 - 1) * 0 ^ 2 + (p ^ 4 - p ^ 2) * (p ^ 2) ^ 2 =
        p ^ 6 * (2 * p ^ 2 - 1) :=
  NonlocalMagic.Pillar4.thm_two_qudit_exact_purity_identity

theorem p4_cubic_schmidt_column_orthogonality :
    (∀ (p : Nat) (nu x0 x1 : Int), (p : Int) ∣ (cubicPhase nu x0 ((p : Int) - x1) - cubicPhase nu x0 x1)) ∧
    (∀ (p : Nat), IsPrime p → 5 ≤ p → ∀ (nu : Int), IsNonSquareMod p nu →
      ∀ (x1 y1 : Nat), x1 ≤ (p - 1) / 2 → y1 ≤ (p - 1) / 2 → x1 ≠ y1 →
        ¬((p : Int) ∣ (3 * nu * ((x1 : Int) * (x1 : Int) - (y1 : Int) * (y1 : Int))))) :=
  ⟨NonlocalMagic.Pillar4.thm_cubic_schmidt_column_symmetry,
   fun _ hp hp5 _ hnu _ _ hx hy hne =>
     NonlocalMagic.Pillar4.thm_cubic_schmidt_column_orthogonality hp hp5 hnu hx hy hne⟩

theorem p4_cubic_schmidt_exact_purity :
    ∀ p : Nat, p % 2 = 1 → ((p - 1) / 2) * 4 + 1 = 2 * p - 1 ∧ ((p - 1) / 2) * 2 + 1 = p :=
  NonlocalMagic.Pillar4.thm_cubic_schmidt_exact_purity

/-! ## 4. v2.0 Expanded Palomar Theorems (6 Additional Theorems -> 20 Total) -/

theorem p1_universal_gap_c1_le_log2_7_3 :
    ∀ (n r0 r1 r2 r3 s0 s1 s2 s3 : Nat),
      1 ≤ r0 → 1 ≤ r1 → 1 ≤ r2 → 1 ≤ r3 →
      1 ≤ s0 → 1 ≤ s1 → 1 ≤ s2 → 1 ≤ s3 →
      r0 ≤ 2 ^ n → r1 ≤ 2 ^ n → r2 ≤ 2 ^ n → r3 ≤ 2 ^ n →
      s0 ≤ 2 ^ n → s1 ≤ 2 ^ n → s2 ≤ 2 ^ n → s3 ≤ 2 ^ n →
      3 * B20 r0 r1 r2 r3 s0 s1 s2 s3 ≤ 7 * N_CB n r0 r1 r2 r3 s0 s1 s2 s3 := by
  intro n r0 r1 r2 r3 s0 s1 s2 s3 hr0 hr1 hr2 hr3 hs0 hs1 hs2 hs3 mr0 mr1 mr2 mr3 ms0 ms1 ms2 ms3
  rw [B20_eq_lib, N_CB_eq_lib]
  exact NonlocalMagic.Pillar1.thm_universal_gap_c1_le_log2_7_3 n r0 r1 r2 r3 s0 s1 s2 s3
    hr0 hr1 hr2 hr3 hs0 hs1 hs2 hs3 mr0 mr1 mr2 mr3 ms0 ms1 ms2 ms3

theorem p1_exact_j1_decoupling :
    (∀ n t a0 a1 a2 : Nat, a0 ≤ 2 ^ t → 2 ^ t ≤ a1 → a1 ≤ a2 → a2 ≤ 2 ^ n → t ≤ n →
      F3 n a0 a1 a2 = a0 * F2 n a1 a2) ∧
    (∀ n t a0 a1 a2 a3 : Nat, a0 ≤ 2 ^ t → 2 ^ t ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ 2 ^ n → t ≤ n →
      F4 n a0 a1 a2 a3 = a0 * F123 n a1 a2 a3) :=
  ⟨fun n t a0 a1 a2 h0 h1 h12 h2n ht => by
    rw [F3_eq_lib, F2_eq_lib]
    exact NonlocalMagic.Pillar1.F3_exact_decouple_j1 h0 h1 h12 h2n ht,
   fun n t a0 a1 a2 a3 h0 h1 h12 h23 h3n ht => by
    rw [F4_eq_lib, F123_eq_lib]
    exact NonlocalMagic.Pillar1.F4_exact_decouple_j1 h0 h1 h12 h23 h3n ht⟩

theorem p1_super_jacobsthal_r179844069 :
    N4_rec 32 179844069 = 455008928643454880630089019579769 ∧
    2299135466980 * N4_rec 32 179844069 < 1000000000000 * 179844069 ^ 4 := by
  decide

theorem p2_d8_quasispin_sign_dichotomy :
    ∀ d : Nat, d % 2 = 0 →
      ((((d : Int) - 2) / 2 - 5 = -2) ↔ d = 8) ∧
      (16 ≤ d → 0 < ((d : Int) - 2) / 2 - 5) :=
  NonlocalMagic.Pillar2.thm_d8_quasispin_sign_dichotomy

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
        (fsumRange n (fun i => fsumRange m (fun j => C.phi (LinOrdField.mul (y i) (b j))))) := by
  intro F inst C n m x y a b hx hy hxa hpxy hexy ha hb haa hpab heab
  letI : NonlocalMagic.Pillar3.LinOrdField F := toLibField inst
  let C' : NonlocalMagic.Pillar3.ConvexWithSubgrad F := ⟨C.phi, C.subgrad, C.subgrad_mono, C.subgrad_ineq⟩
  have hfsum : ∀ k (g : Nat → F), fsumRange k g = NonlocalMagic.Pillar3.fsumRange k g := by
    intro k g; induction k with | zero => rfl | succ r ih => exact congrArg (fun z => inst.add z (g r)) ih
  have h1 : fsumRange n (fun i => fsumRange m (fun j => C.phi (inst.mul (x i) (a j)))) =
      NonlocalMagic.Pillar3.fsumRange n (fun i => NonlocalMagic.Pillar3.fsumRange m (fun j => C'.phi (inst.mul (x i) (a j)))) := by
    rw [hfsum]; apply NonlocalMagic.Pillar3.fsumRange_congr; intro i _; exact hfsum m _
  have h2 : fsumRange n (fun i => fsumRange m (fun j => C.phi (inst.mul (y i) (b j)))) =
      NonlocalMagic.Pillar3.fsumRange n (fun i => NonlocalMagic.Pillar3.fsumRange m (fun j => C'.phi (inst.mul (y i) (b j)))) := by
    rw [hfsum]; apply NonlocalMagic.Pillar3.fsumRange_congr; intro i _; exact hfsum m _
  rw [h1, h2]
  exact NonlocalMagic.Pillar3.thm_kronecker_karamata_majorization C' n m x y a b hx hy hxa
    (fun k hk => by rw [← hfsum, ← hfsum]; exact hpxy k hk)
    (by rw [← hfsum, ← hfsum]; exact hexy)
    ha hb haa
    (fun k hk => by rw [← hfsum, ← hfsum]; exact hpab k hk)
    (by rw [← hfsum, ← hfsum]; exact heab)

theorem p4_prime_power_dominance_and_stationarity :
    (∀ p k : Nat, 5 ≤ p → 2 ≤ k → 2 * (p ^ k) ^ 2 - 1 < (2 * p ^ 2 - 1) ^ k) ∧
    (∀ q : Nat, 1 ≤ q →
      (q ^ 2 - 1) + q ^ 2 = 2 * q ^ 2 - 1 ∧
      q ^ 2 * ((q ^ 2 - 1) + q ^ 2) = q ^ 2 * (2 * q ^ 2 - 1)) :=
  ⟨NonlocalMagic.Pillar4.thm_prime_power_beats_tensor,
   NonlocalMagic.Pillar4.thm_cubic_riemannian_stationarity⟩

end
end NonlocalMagic.Palomar
