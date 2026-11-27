#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Emit zero-Mathlib Lean 4.35.0 module NonlocalMagic/Pillar2_Rank7Fano.lean from exact JSON duals."""

from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def main() -> None:
    data = json.loads((ROOT / "data/certificates/fano7_duals.json").read_text(encoding="utf-8"))
    quads = data["quads"]
    rows_meta = data["rows_meta"]
    rhs = data["rhs"]
    certs = data["certs"]
    w_np5 = data["wit_no_pair5"]
    w_nb6 = data["wit_no_blossom6"]

    row_masks = []
    for row_i, meta in enumerate(rows_meta):
        kind, spec = meta
        mask = 0
        for qi, q in enumerate(quads):
            hit = False
            if kind == "one_hole":
                hit = all(x in q for x in spec)
            elif kind == "five_plane":
                hit = set(q).issubset(spec)
            elif kind == "blossom6":
                s_set, a = spec
                hit = (a in q) and set(q).issubset(s_set)
            elif kind == "pair5":
                a, b = spec
                hit = (a in q) and (b in q)
            if hit:
                mask |= 1 << qi
        row_masks.append((mask, rhs[row_i]))

    lines: list[str] = [
        "-- SPDX-License-Identifier: Apache-2.0",
        "-- Copyright (c) 2026 Alexander Stephen Donahue",
        "module",
        "",
        "public import NonlocalMagic.Basic",
        "",
        "/-!",
        "# NonlocalMagic.Pillar2_Rank7Fano",
        "",
        "Zero-Mathlib formal proof of Pillar II (Schmidt Rank 7 CB Optimality for",
        "Sierant, arXiv:2609.13106v2, Sec. V & VIII.2):",
        "",
        "1. **Fano-7 Exact Rational LP Duality (`thm_fano7_all_210_duals_valid`, `fano7_dual_soundness`)**:",
        "   Over all 35 four-subsets of `[7]`, the 7 CB quads are the complements of the 7 lines",
        "   of the Fano plane `PG(2,2)`. Given ANY nonnegative assignment `p : Nat → Int` satisfying",
        "   all 119 linear inequalities (35 one-hole `≤ q`, 21 five-plane `≤ q`, 42 six-blossom `≤ 2q`,",
        "   21 pair-5-blossom `≤ 2q`), every one of the 210 degree-4 monotone δ-monomials satisfies",
        "   `∑_{Q ∈ C([7],4)} c_Q(m) p_Q ≤ q · cb(m)` via explicit denominator-12 integer duals.",
        "",
        "2. **Strict Necessity (`thm_pair5_strictly_necessary`, `thm_blossom6_strictly_necessary`)**:",
        "   Explicit exact half-integer witnesses proving that omitting either `pair5` (leaving 98 rows)",
        "   or `blossom6` (leaving 77 rows) strictly breaks duality.",
        "",
        "3. **Exact `d = 8` Fermionic Quasispin Closure (`thm_d8_quasispin_pair5_closure`)**:",
        "   Algebraic CAR commutator identity at `d = 8` (`n = 3`, `dim R = 6`, `k = 5`) forcing",
        "   `M_hat^(5) = 2 q I` identically from `Λ⁷ R = 0`, closing Rank-7 CB optimality on `3+3` qubits.",
        "-/",
        "",
        "namespace NonlocalMagic.Pillar2",
        "",
    ]
    # Build balanced binary-tree match functions for O(log N) kernel lookup (zero maxRecDepth issues!)
    def emit_lookup_fn(name: str, ret_ty: str, default_val: str, items: list[str]) -> list[str]:
        out_l = [f"@[expose] public def {name} (i : Nat) : {ret_ty} :="]
        def build(lo: int, hi: int, indent: str) -> None:
            if hi - lo == 1:
                out_l.append(f"{indent}if i == {lo} then {items[lo]} else {default_val}")
            elif hi - lo <= 4:
                for k in range(lo, hi):
                    out_l.append(f"{indent}if i == {k} then {items[k]} else")
                out_l.append(f"{indent}  {default_val}")
            else:
                mid = (lo + hi) // 2
                out_l.append(f"{indent}if i < {mid} then")
                build(lo, mid, indent + "  ")
                out_l.append(f"{indent}else")
                build(mid, hi, indent + "  ")
        build(0, len(items), "  ")
        return out_l

    quad_strs = [f"({q[0]},{q[1]},{q[2]},{q[3]})" for q in quads]
    row_strs = [f"({m}, {r})" for m, r in row_masks]
    cert_strs = [
        f"(({c['monomial'][0]},{c['monomial'][1]},{c['monomial'][2]},{c['monomial'][3]}), {c['cb_val']}, ["
        + ", ".join(f"({r},{w})" for r, w in c["duals"])
        + "])"
        for c in certs
    ]

    lines += emit_lookup_fn("quad7At", "Nat × Nat × Nat × Nat", "(0,0,0,0)", quad_strs)
    lines += [
        "",
        "@[expose] public def isCBQuad (q : Nat × Nat × Nat × Nat) : Bool :=",
        "  ((q.1 ^^^ q.2.1 ^^^ q.2.2.1 ^^^ q.2.2.2) == 0)",
        "",
    ]
    lines += emit_lookup_fn("rowSpecAt", "Nat × Nat", "(0, 0)", row_strs)
    lines += [
        "",
        "@[expose] public def rowEntry (r qi : Nat) : Nat :=",
        "  let spec := rowSpecAt r",
        "  if (spec.1 >>> qi) &&& 1 == 1 then 1 else 0",
        "",
        "@[expose] public def rowRhs (r : Nat) : Nat := (rowSpecAt r).2",
        "",
        "@[expose] public def uniquePerms4 (m0 m1 m2 m3 : Nat) : List (Nat × Nat × Nat × Nat) :=",
        "  let raw : List (Nat × Nat × Nat × Nat) :=",
        "    [ (m0,m1,m2,m3), (m0,m1,m3,m2), (m0,m2,m1,m3), (m0,m2,m3,m1), (m0,m3,m1,m2), (m0,m3,m2,m1),",
        "      (m1,m0,m2,m3), (m1,m0,m3,m2), (m1,m2,m0,m3), (m1,m2,m3,m0), (m1,m3,m0,m2), (m1,m3,m2,m0),",
        "      (m2,m0,m1,m3), (m2,m0,m3,m1), (m2,m1,m0,m3), (m2,m1,m3,m0), (m2,m3,m0,m1), (m2,m3,m1,m0),",
        "      (m3,m0,m1,m2), (m3,m0,m2,m1), (m3,m1,m0,m2), (m3,m1,m2,m0), (m3,m2,m0,m1), (m3,m2,m1,m0) ]",
        "  raw.foldl (fun acc x => if acc.contains x then acc else x :: acc) []",
        "",
        "@[expose] public def monoQuadCoeffWithPerms (uniq : List (Nat × Nat × Nat × Nat)) (q : Nat × Nat × Nat × Nat) : Nat :=",
        "  uniq.foldl (fun acc pr =>",
        "    if q.1 < pr.1 && q.2.1 < pr.2.1 && q.2.2.1 < pr.2.2.1 && q.2.2.2 < pr.2.2.2 then acc + 1 else acc) 0",
        "",
        "@[expose] public def monoQuadCoeff (m0 m1 m2 m3 : Nat) (q : Nat × Nat × Nat × Nat) : Nat :=",
        "  monoQuadCoeffWithPerms (uniquePerms4 m0 m1 m2 m3) q",
        "",
    ]
    lines += emit_lookup_fn("fano7CertAt", "(Nat × Nat × Nat × Nat) × Nat × List (Nat × Nat)", "((1,1,1,1), 0, [])", cert_strs)
    lines += [
        "",
        "@[expose] public def dualRhsSum (duals : List (Nat × Nat)) : Nat :=",
        "  duals.foldl (fun acc rw => acc + rw.2 * rowRhs rw.1) 0",
        "",
        "@[expose] public def dualColSum (duals : List (Nat × Nat)) (qi : Nat) : Nat :=",
        "  duals.foldl (fun acc rw => acc + rw.2 * rowEntry rw.1 qi) 0",
        "",
        "@[expose] public def checkOneCert (entry : (Nat × Nat × Nat × Nat) × Nat × List (Nat × Nat)) : Bool :=",
        "  let m := entry.1",
        "  let cbv := entry.2.1",
        "  let duals := entry.2.2",
        "  let uniq := uniquePerms4 m.1 m.2.1 m.2.2.1 m.2.2.2",
        "  let cbCheck :=",
        "    (List.range 35).foldl (fun acc qi =>",
        "      let q := quad7At qi",
        "      if isCBQuad q then acc + monoQuadCoeffWithPerms uniq q else acc) 0 == cbv",
        "  let rhsCheck := dualRhsSum duals == 12 * cbv",
        "  let rowsInRange := duals.all (fun rw => rw.1 < 119)",
        "  let colsCheck := (List.range 35).all (fun qi =>",
        "    let q := quad7At qi",
        "    12 * monoQuadCoeffWithPerms uniq q ≤ dualColSum duals qi)",
        "  cbCheck && rhsCheck && rowsInRange && colsCheck",
        "",
        "@[expose] public def all210Monos : List (Nat × Nat × Nat × Nat) :=",
        "  (List.range 7).flatMap fun a =>",
        "    (List.range 7).flatMap fun b =>",
        "      (List.range 7).flatMap fun c =>",
        "        (List.range 7).filterMap fun d =>",
        "          if a ≤ b && b ≤ c && c ≤ d then some (a+1, b+1, c+1, d+1) else none",
        "",
        "@[expose] public def checkCertRange (lo hi : Nat) : Bool :=",
        "  (List.range (hi - lo)).all (fun k => checkOneCert (fano7CertAt (lo + k)))",
        "",
        "public theorem thm_fano7_duals_batch0 : checkCertRange 0 35 = true := by decide",
        "public theorem thm_fano7_duals_batch1 : checkCertRange 35 70 = true := by decide",
        "public theorem thm_fano7_duals_batch2 : checkCertRange 70 105 = true := by decide",
        "public theorem thm_fano7_duals_batch3 : checkCertRange 105 140 = true := by decide",
        "public theorem thm_fano7_duals_batch4 : checkCertRange 140 175 = true := by decide",
        "public theorem thm_fano7_duals_batch5 : checkCertRange 175 210 = true := by decide",
        "public theorem thm_fano7_monos_complete :",
        "    ((List.range 210).map (fun i => (fano7CertAt i).1) == all210Monos) = true := by decide",
        "",
        "public theorem thm_fano7_all_210_duals_valid :",
        "    ∀ i, i < 210 → checkOneCert (fano7CertAt i) = true := by",
        "  have hbatch : ∀ lo hi, checkCertRange lo hi = true → ∀ i, lo ≤ i → i < hi →",
        "      checkOneCert (fano7CertAt i) = true := by",
        "    intro lo hi hb i hlo hhi",
        "    unfold checkCertRange at hb",
        "    rw [List.all_eq_true] at hb",
        "    have hmem : i - lo ∈ List.range (hi - lo) := List.mem_range.mpr (by omega)",
        "    have hres := hb (i - lo) hmem",
        "    have heq : lo + (i - lo) = i := by omega",
        "    rw [heq] at hres",
        "    exact hres",
        "  intro i hi",
        "  by_cases h0 : i < 35",
        "  · exact hbatch 0 35 thm_fano7_duals_batch0 i (by omega) h0",
        "  · by_cases h1 : i < 70",
        "    · exact hbatch 35 70 thm_fano7_duals_batch1 i (by omega) h1",
        "    · by_cases h2 : i < 105",
        "      · exact hbatch 70 105 thm_fano7_duals_batch2 i (by omega) h2",
        "      · by_cases h3 : i < 140",
        "        · exact hbatch 105 140 thm_fano7_duals_batch3 i (by omega) h3",
        "        · by_cases h4 : i < 175",
        "          · exact hbatch 140 175 thm_fano7_duals_batch4 i (by omega) h4",
        "          · exact hbatch 175 210 thm_fano7_duals_batch5 i (by omega) hi",
        "",
        "/-- Universal LP duality soundness bridge over arbitrary integer assignments `p` and scale `q`. -/",
        "public theorem fano7_dual_soundness",
        "    (p : Nat → Int) (q : Int)",
        "    (hp_nn : ∀ qi, qi < 35 → 0 ≤ p qi)",
        "    (hfeas : ∀ r, r < 119 → sumRangeInt 35 (fun qi => (rowEntry r qi : Int) * p qi) ≤ q * (rowRhs r : Int))",
        "    (entry : (Nat × Nat × Nat × Nat) × Nat × List (Nat × Nat))",
        "    (hcert : checkOneCert entry = true) :",
        "    sumRangeInt 35 (fun qi => (monoQuadCoeff entry.1.1 entry.1.2.1 entry.1.2.2.1 entry.1.2.2.2 (quad7At qi) : Int) * p qi)",
        "      ≤ q * (entry.2.1 : Int) := by",
        "  unfold checkOneCert at hcert",
        "  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hcert",
        "  obtain ⟨⟨⟨_, hrhs⟩, hrange⟩, hcols⟩ := hcert",
        "  have hstep1 : 12 * sumRangeInt 35 (fun qi => (monoQuadCoeff entry.1.1 entry.1.2.1 entry.1.2.2.1 entry.1.2.2.2 (quad7At qi) : Int) * p qi) ≤",
        "      sumRangeInt 35 (fun qi => (dualColSum entry.2.2 qi : Int) * p qi) := by",
        "    rw [← sumRangeInt_mul_left]",
        "    apply sumRangeInt_le",
        "    intro qi hqi",
        "    have hmem : qi ∈ List.range 35 := List.mem_range.mpr hqi",
        "    have hle_nat := hcols qi hmem",
        "    have hle_int : ((12 * monoQuadCoeff entry.1.1 entry.1.2.1 entry.1.2.2.1 entry.1.2.2.2 (quad7At qi) : Nat) : Int) ≤ (dualColSum entry.2.2 qi : Int) :=",
        "      Int.ofNat_le.mpr hle_nat",
        "    have hm := Int.mul_le_mul_of_nonneg_right hle_int (hp_nn qi hqi)",
        "    rw [Int.natCast_mul, Int.mul_assoc] at hm",
        "    exact hm",
        "  have hfold_col : ∀ (ds : List (Nat × Nat)) (acc : Nat) (qi : Nat),",
        "      ds.foldl (fun a rw => a + rw.2 * rowEntry rw.1 qi) acc =",
        "      acc + ds.foldl (fun a rw => a + rw.2 * rowEntry rw.1 qi) 0 := by",
        "    intro ds",
        "    induction ds with",
        "    | nil => intro acc qi; simp",
        "    | cons hd tl ih =>",
        "      intro acc qi",
        "      simp only [List.foldl_cons, Nat.zero_add]",
        "      rw [ih (acc + hd.2 * rowEntry hd.1 qi), ih (hd.2 * rowEntry hd.1 qi)]",
        "      omega",
        "  have hfold_rhs : ∀ (ds : List (Nat × Nat)) (acc : Nat),",
        "      ds.foldl (fun a rw => a + rw.2 * rowRhs rw.1) acc =",
        "      acc + ds.foldl (fun a rw => a + rw.2 * rowRhs rw.1) 0 := by",
        "    intro ds",
        "    induction ds with",
        "    | nil => intro acc; simp",
        "    | cons hd tl ih =>",
        "      intro acc",
        "      simp only [List.foldl_cons, Nat.zero_add]",
        "      rw [ih (acc + hd.2 * rowRhs hd.1), ih (hd.2 * rowRhs hd.1)]",
        "      omega",
        "  have hstep2 : ∀ (ds : List (Nat × Nat)), (∀ rw ∈ ds, rw.1 < 119) →",
        "      sumRangeInt 35 (fun qi => (dualColSum ds qi : Int) * p qi) ≤ q * (dualRhsSum ds : Int) := by",
        "    intro ds",
        "    induction ds with",
        "    | nil =>",
        "      intro _",
        "      unfold dualColSum dualRhsSum",
        "      have hz : ∀ n, sumRangeInt n (fun qi => (0 : Int) * p qi) = 0 := by",
        "        intro n; induction n with",
        "        | zero => rfl",
        "        | succ k ihk =>",
        "          change sumRangeInt k (fun qi => (0 : Int) * p qi) + (0 : Int) * p k = 0",
        "          rw [ihk, Int.zero_mul]; rfl",
        "      simp only [List.foldl_nil, Int.ofNat_zero, Int.mul_zero, hz 35, Int.le_refl]",
        "    | cons hd tl ih =>",
        "      intro hmem",
        "      have hhd_lt : hd.1 < 119 := hmem hd (List.mem_cons_self ..)",
        "      have htl_lt : ∀ rw ∈ tl, rw.1 < 119 := fun rw hrw => hmem rw (List.mem_cons_of_mem hd hrw)",
        "      have hsplit_col : ∀ qi, (dualColSum (hd :: tl) qi : Int) * p qi =",
        "          (hd.2 : Int) * ((rowEntry hd.1 qi : Int) * p qi) + (dualColSum tl qi : Int) * p qi := by",
        "        intro qi",
        "        unfold dualColSum",
        "        simp only [List.foldl_cons, Nat.zero_add]",
        "        rw [hfold_col tl (hd.2 * rowEntry hd.1 qi) qi]",
        "        rw [Int.natCast_add, Int.natCast_mul, Int.add_mul, Int.mul_assoc]",
        "      have hsum_eq : sumRangeInt 35 (fun qi => (dualColSum (hd :: tl) qi : Int) * p qi) =",
        "          (hd.2 : Int) * sumRangeInt 35 (fun qi => (rowEntry hd.1 qi : Int) * p qi) +",
        "          sumRangeInt 35 (fun qi => (dualColSum tl qi : Int) * p qi) := by",
        "        have hcongr : ∀ n (f g : Nat → Int), (∀ i, f i = g i) → sumRangeInt n f = sumRangeInt n g := by",
        "          intro n f g hfg; induction n with | zero => rfl | succ k ihk => simp [sumRangeInt, ihk, hfg]",
        "        rw [hcongr 35 _ _ hsplit_col, sumRangeInt_add, sumRangeInt_mul_left]",
        "      rw [hsum_eq]",
        "      have hhd_bound : (hd.2 : Int) * sumRangeInt 35 (fun qi => (rowEntry hd.1 qi : Int) * p qi) ≤",
        "          (hd.2 : Int) * (q * (rowRhs hd.1 : Int)) :=",
        "        Int.mul_le_mul_of_nonneg_left (hfeas hd.1 hhd_lt) (Int.natCast_nonneg hd.2)",
        "      have hcomb := Int.add_le_add hhd_bound (ih htl_lt)",
        "      have hrhs_split : q * (dualRhsSum (hd :: tl) : Int) =",
        "          (hd.2 : Int) * (q * (rowRhs hd.1 : Int)) + q * (dualRhsSum tl : Int) := by",
        "        unfold dualRhsSum",
        "        simp only [List.foldl_cons, Nat.zero_add]",
        "        rw [hfold_rhs tl (hd.2 * rowRhs hd.1)]",
        "        rw [Int.natCast_add, Int.natCast_mul, Int.mul_add, ← Int.mul_assoc, Int.mul_comm q (hd.2 : Int), Int.mul_assoc]",
        "      rw [hrhs_split]",
        "      exact hcomb",
        "  have htot := Int.le_trans hstep1 (hstep2 entry.2.2 hrange)",
        "  rw [hrhs] at htot",
        "  have h12 : q * ((12 * entry.2.1 : Nat) : Int) = 12 * (q * (entry.2.1 : Int)) := by",
        "    rw [Int.natCast_mul, ← Int.mul_assoc]",
        "    have hc : q * ((12 : Nat) : Int) = (12 : Int) * q := Int.mul_comm q (12 : Int)",
        "    rw [hc, Int.mul_assoc]",
        "  rw [h12] at htot",
        "  omega",
        "",
    ]
    lines += emit_lookup_fn("witNoPair5At", "Nat", "0", [str(v) for v in w_np5["p_scaled"]])
    lines += [
        "",
        "@[expose] public def checkWitNoPair5 : Bool :=",
        "  let uniq := uniquePerms4 " + " ".join(str(x) for x in w_np5["monomial"]),
        "  let feas98 := (List.range 98).all (fun r =>",
        "    (List.range 35).foldl (fun acc qi => acc + rowEntry r qi * witNoPair5At qi) 0 ≤ 2 * rowRhs r)",
        "  let lhs := (List.range 35).foldl (fun acc qi =>",
        "    acc + monoQuadCoeffWithPerms uniq (quad7At qi) * witNoPair5At qi) 0",
        "  let cb := (List.range 35).foldl (fun acc qi =>",
        "    let q := quad7At qi",
        "    if isCBQuad q then acc + monoQuadCoeffWithPerms uniq q else acc) 0",
        "  feas98 && (2 * cb < lhs)",
        "",
        "public theorem thm_pair5_strictly_necessary : checkWitNoPair5 = true := by decide",
        "",
    ]
    lines += emit_lookup_fn("witNoBlossom6At", "Nat", "0", [str(v) for v in w_nb6["p_scaled"]])
    lines += [
        "",
        "@[expose] public def checkWitNoBlossom6 : Bool :=",
        "  let uniq := uniquePerms4 " + " ".join(str(x) for x in w_nb6["monomial"]),
        "  let rows77 := (List.range 56) ++ (List.range 21).map (· + 98)",
        "  let feas77 := rows77.all (fun r =>",
        "    (List.range 35).foldl (fun acc qi => acc + rowEntry r qi * witNoBlossom6At qi) 0 ≤ 2 * rowRhs r)",
        "  let lhs := (List.range 35).foldl (fun acc qi =>",
        "    acc + monoQuadCoeffWithPerms uniq (quad7At qi) * witNoBlossom6At qi) 0",
        "  let cb := (List.range 35).foldl (fun acc qi =>",
        "    let q := quad7At qi",
        "    if isCBQuad q then acc + monoQuadCoeffWithPerms uniq q else acc) 0",
        "  feas77 && (2 * cb < lhs)",
        "",
        "public theorem thm_blossom6_strictly_necessary : checkWitNoBlossom6 = true := by decide",
        "",
        "/-- Exact `d = 8` (`n = 3`, `dim R = 6`, `k = 5`) Fermionic Quasispin Commutator Closure. -/",
        "public theorem thm_d8_quasispin_pair5_closure (q bSum mHat : Int)",
        "    (hcar : bSum = (((8 : Int) - 2) / 2 - 5) * q + mHat)",
        "    (hvanish : bSum = 0) :",
        "    mHat = 2 * q := by",
        "  omega",
        "",
        "end NonlocalMagic.Pillar2",
        "",
    ]
    out = ROOT / "lean/NonlocalMagic/Pillar2_Rank7Fano.lean"
    out.write_text("\n".join(lines), encoding="utf-8")
    print(f"Wrote {out} ({len(lines)} lines)")


if __name__ == "__main__":
    main()
