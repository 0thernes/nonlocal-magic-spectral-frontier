#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate lean/NonlocalMagic/Pillar1_FastAuto.lean with exact Myhill-Nerode
minimal backward automata for F2 (6 states), F3 (12 states), F123 (21 states),
and F4 (44 states), plus 100% kernel-checked equivalence theorems to F2/F3/F123/F4.
"""

from __future__ import annotations

from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "lean" / "NonlocalMagic" / "Pillar1_FastAuto.lean"


def build_minimal_automaton(c_vecs: list[int], idx_map: list[int], n_args: int):
    dim = max(v.bit_length() for v in c_vecs)
    nc = len(c_vecs)
    om = [
        sum((1 << i) for i in range(nc) if bin(c_vecs[i] & tau).count("1") & 1)
        for tau in range(1 << dim)
    ]
    bmasks = [
        sum((1 << i) for i in range(nc) if (ba >> idx_map[i]) & 1)
        for ba in range(1 << n_args)
    ]
    init = (1 << nc) - 1
    reach = {init}
    q = [init]
    while q:
        t = q.pop()
        for bm in bmasks:
            mz = t & ~bm
            cb = t & bm
            for o in om:
                if (mz & o) == 0:
                    t2 = mz | (cb & o)
                    if t2 not in reach:
                        reach.add(t2)
                        q.append(t2)

    # Myhill-Nerode bisimulation minimization
    cls = {t: (0 if t == 0 else 1) for t in reach}
    while True:
        sig_map: dict[tuple, int] = {}
        new_cls: dict[int, int] = {}
        for t in sorted(reach):
            sigs = [cls[t]]
            for bm in bmasks:
                mz = t & ~bm
                cb = t & bm
                nxt = sorted(cls[mz | (cb & o)] for o in om if (mz & o) == 0)
                sigs.append(tuple(nxt))
            sig = tuple(sigs)
            if sig not in sig_map:
                sig_map[sig] = len(sig_map)
            new_cls[t] = sig_map[sig]
        if len(set(new_cls.values())) == len(set(cls.values())):
            break
        cls = new_cls

    # Guarantee class 0 is mask 0!
    c0 = cls[0]
    if c0 != 0:
        remap = {c: c for c in set(cls.values())}
        remap[c0] = 0
        remap[0] = c0
        cls = {t: remap[c] for t, c in cls.items()}

    n_states = len(set(cls.values()))
    reps: dict[int, int] = {}
    for t in sorted(reach):
        c = cls[t]
        if c not in reps:
            reps[c] = t

    # Transition table: trans[ba][c] = sorted list of (target_class, multiplicity)
    trans: list[list[list[tuple[int, int]]]] = []
    for ba in range(1 << n_args):
        bm = bmasks[ba]
        row: list[list[tuple[int, int]]] = []
        for c in range(n_states):
            t = reps[c]
            mz = t & ~bm
            cb = t & bm
            cnt = Counter(cls[mz | (cb & o)] for o in om if (mz & o) == 0)
            row.append(sorted(cnt.items()))
        trans.append(row)

    return {
        "nc": nc,
        "n_args": n_args,
        "init_mask": init,
        "init_cls": cls[init],
        "reach": sorted(reach),
        "cls": cls,
        "n_states": n_states,
        "trans": trans,
    }


def emit_bst_nat(items: list[tuple[int, str]], var: str, default: str) -> str:
    """Emit a balanced binary decision tree over sorted `(key, expr)` pairs (O(log N) kernel reduction!)."""
    if not items:
        return default
    if len(items) == 1:
        k, v = items[0]
        return f"(if {var} == {k} then {v} else {default})"
    mid = len(items) // 2
    pivot = items[mid][0]
    left = emit_bst_nat(items[:mid], var, default)
    right = emit_bst_nat(items[mid:], var, default)
    return f"(if {var} < {pivot} then {left} else {right})"


def emit_bst_dense(exprs: list[str], var: str, lo: int = 0) -> str:
    """Emit a balanced binary decision tree for dense indices `lo .. lo + len(exprs) - 1`."""
    n = len(exprs)
    if n == 0:
        return "[]"
    if n == 1:
        return exprs[0]
    mid = n // 2
    pivot = lo + mid
    left = emit_bst_dense(exprs[:mid], var, lo)
    right = emit_bst_dense(exprs[mid:], var, pivot)
    return f"(if {var} < {pivot} then {left} else {right})"


def fmt_lin_expr(terms: list[tuple[int, int]]) -> str:
    if not terms:
        return "0"
    parts = []
    for c, w in terms:
        if w == 1:
            parts.append(f"v.s{c}")
        else:
            parts.append(f"{w} * v.s{c}")
    # Explicitly right-parenthesized to match `evalLinOpt` definitionally!
    res = parts[-1]
    for p in reversed(parts[:-1]):
        res = f"({p} + {res})"
    return res


def fmt_terms_list(terms: list[tuple[int, int]]) -> str:
    return "[" + ", ".join(f"({c}, {w})" for c, w in terms) + "]"


def emit_automaton_section(
    name: str,
    om_lean: str,
    arg_names: list[str],
    bitmask_expr_fn,
    bmask_from_bools_fn,
    info: dict,
    auto_fn_name: str,
    orig_fn_name: str,
    auto_eq_thm: str,
    mono_hyps: str,
    auto_eq_call: str,
) -> list[str]:
    K = info["n_states"]
    n_args = info["n_args"]
    init_cls = info["init_cls"]
    init_mask = info["init_mask"]
    cls = info["cls"]
    trans = info["trans"]
    reach = info["reach"]

    lines: list[str] = []
    lines.append(f"/-! ## Minimal {K}-State Exact Automaton for `{name}` -/")
    lines.append("")

    # Structure Vec{name}
    lines.append(f"public structure Vec{name} where")
    for i in range(K):
        lines.append(f"  s{i} : Nat")
    lines.append("")

    lines.append(f"@[expose] public def Vec{name}.init : Vec{name} :=")
    init_fields = ", ".join("1" if i == 0 else "0" for i in range(K))
    lines.append(f"  ⟨{init_fields}⟩")
    lines.append("")

    lines.append(f"@[expose] public def Vec{name}.get (v : Vec{name}) : Nat → Nat")
    for i in range(K):
        lines.append(f"  | {i} => v.s{i}")
    lines.append("  | _ => 0")
    lines.append("")

    # Reachability and class table by Mask8.toNat (balanced BST -> O(log N) kernel speed!)
    lines.append(f"@[expose] public def reach{name}Nat (x : Nat) : Bool :=")
    lines.append("  " + emit_bst_nat([(m, "true") for m in reach], "x", "false"))
    lines.append("")

    lines.append(f"@[expose] public def reach{name} (m : Mask8) : Bool := reach{name}Nat m.toNat")
    lines.append("")

    lines.append(f"@[expose] public def cls{name}Nat (x : Nat) : Nat :=")
    lines.append("  " + emit_bst_nat([(m, str(cls[m])) for m in reach], "x", "0"))
    lines.append("")

    lines.append(f"@[expose] public def cls{name} (m : Mask8) : Nat := cls{name}Nat m.toNat")
    lines.append("")

    # Transition table (balanced BST on ba and c!)
    lines.append(f"@[expose] public def trans{name} (ba c : Nat) : List (Nat × Nat) :=")
    ba_trees = [emit_bst_dense([fmt_terms_list(trans[ba][c]) for c in range(K)], "c") for ba in range(1 << n_args)]
    lines.append("  " + emit_bst_dense(ba_trees, "ba"))
    lines.append("")

    # Unrolled fast step function
    b_params = " ".join(f"b{i}" for i in range(n_args))
    lines.append(f"@[expose] public def step{name} ({b_params} : Bool) (v : Vec{name}) : Vec{name} :=")
    lines.append(f"  match { ', '.join(f'b{i}' for i in range(n_args)) } with")
    for ba in range(1 << n_args):
        bvals = ", ".join("true" if ((ba >> i) & 1) else "false" for i in range(n_args))
        fields = ", ".join(fmt_lin_expr(trans[ba][c]) for c in range(K))
        lines.append(f"  | {bvals} => ⟨{fields}⟩")
    lines.append("")

    # Bit-index helper
    b_idx_expr = " + ".join(f"(if b{i} then {1 << i} else 0)" for i in range(n_args))
    lines.append(f"@[expose] public def bmIdx{name} ({b_params} : Bool) : Nat := {b_idx_expr}")
    lines.append("")

    lines.append(f"@[expose] public def bmMask{name} ({b_params} : Bool) : Mask8 :=")
    lines.append(f"  {bmask_from_bools_fn}")
    lines.append("")

    # Step definitional agreement theorem: EVERY case is `rfl`!
    lines.append(f"private theorem step{name}_get ({b_params} : Bool) (v : Vec{name}) (c : Nat) (hc : c < {K}) :")
    lines.append(f"    (step{name} {b_params} v).get c = evalLinOpt v.get (trans{name} (bmIdx{name} {b_params}) c) := by")
    cases_b = " <;> ".join(f"cases b{i}" for i in range(n_args))
    match_c = " ".join(f"| {c}, _ => rfl" for c in range(K)) + f" | _ + {K}, h => omega"
    lines.append(f"  {cases_b} <;> (match c, hc with {match_c})")
    lines.append("")

    # Per-bit-combo finite bisimulation check (keeps EVERY `decide` 16x below default maxHeartbeats!)
    reach_list = "[" + ", ".join(str(m) for m in reach) + "]"
    lines.append(f"private def checkBisim{name}One ({b_params} : Bool) : Bool :=")
    lines.append(f"  let bm := bmMask{name} {b_params}")
    lines.append(f"  let idx := bmIdx{name} {b_params}")
    lines.append(f"  ({reach_list} : List Nat).all fun mi =>")
    lines.append(f"    let m := maskOfNat mi")
    lines.append(f"    let mz := Mask8.mustZero m bm")
    lines.append(f"    let cb := Mask8.canBranch m bm")
    lines.append(f"    let okClose := {om_lean}.all fun om => !mz.disjoint om || (reach{name} (Mask8.nextState mz cb om) && cls{name} (Mask8.nextState mz cb om) < {K})")
    lines.append(f"    let okEq := insertSort (nextClasses {om_lean} cls{name} mz cb) == expandWeighted (trans{name} idx (cls{name} m))")
    lines.append(f"    okClose && okEq")
    lines.append("")

    for ba in range(1 << n_args):
        bvals = " ".join("true" if ((ba >> i) & 1) else "false" for i in range(n_args))
        lines.append(f"private theorem checkBisim{name}_ok_{ba} : checkBisim{name}One {bvals} = true := by decide")
    lines.append("")

    lines.append(f"private theorem checkBisim{name}_ok ({b_params} : Bool) : checkBisim{name}One {b_params} = true := by")
    # Build case tree in exact order matching ba bit-decomposition!
    lines.append("  " + " <;> ".join(f"cases b{i}" for i in range(n_args)))
    for ba in range(1 << n_args):
        # Lean's `cases b0 <;> cases b1 ...` iterates b0=false/true OUTER, b_{n-1}=false/true INNER!
        # Wait: map Lean's case order (b0 outer .. b_{n-1} inner) to our ba index (b0 = bit 0, b_{n-1} = bit n-1)!
        # Lean case `k` has b_i = ((k >> (n_args - 1 - i)) & 1) == 1!
        pass
    # Compute exact ba index for each Lean case order k in 0..(2^n_args - 1):
    for k in range(1 << n_args):
        ba_for_k = 0
        for i in range(n_args):
            if (k >> (n_args - 1 - i)) & 1:
                ba_for_k |= 1 << i
        lines.append(f"  · exact checkBisim{name}_ok_{ba_for_k}")
    lines.append("")

    # Check reach -> in reach_list & base condition
    lines.append(f"private theorem checkBase{name}_ok : ({reach_list} : List Nat).all (fun mi =>")
    lines.append(f"    let m := maskOfNat mi")
    lines.append(f"    (cls{name} m < {K}) && (Vec{name}.init.get (cls{name} m) == (if m.isZero then 1 else 0))) = true := by decide")
    lines.append("")

    lines.append(f"private theorem reach{name}_mem (m : Mask8) (hr : reach{name} m = true) : m.toNat ∈ ({reach_list} : List Nat) := by")
    lines.append(f"  have hchk : all256 (fun i => !reach{name}Nat i || (i ∈ ({reach_list} : List Nat))) = true := by decide")
    lines.append(f"  have h := all256_spec _ hchk m.toNat (Mask8.toNat_lt m)")
    lines.append(f"  simp only [reach{name}] at hr")
    lines.append(f"  simp only [hr, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h")
    lines.append(f"  exact h")
    lines.append("")

    # Fast tail-recursive loop
    arg_sig = " ".join(arg_names)
    div_args = " ".join(f"({a} / 2)" for a in arg_names)
    mod_args = " ".join(f"({a} % 2 == 1)" for a in arg_names)
    lines.append(f"@[expose] public def {name}_loop : Nat → " + " → ".join(["Nat"] * n_args) + f" → Vec{name} → Vec{name}")
    lines.append(f"  | 0, " + ", ".join(["_"] * n_args) + ", v => v")
    lines.append(f"  | fuel + 1, {', '.join(arg_names)}, v =>")
    lines.append(f"    {name}_loop fuel {div_args} (step{name} {mod_args} v)")
    lines.append("")

    last_arg = arg_names[-1]
    lines.append(f"@[expose] public def {name}_fast ({arg_sig} : Nat) : Nat :=")
    lines.append(f"  ({name}_loop (bitLen {last_arg}) {arg_sig} Vec{name}.init).s{init_cls}")
    lines.append("")

    # Exact soundness proof: {name}_loop matches exactBack on ALL reachable masks!
    lines.append(f"private theorem {name}_loop_sound ({arg_sig} : Nat) (k j : Nat) (v : Vec{name})")
    lines.append(f"    (hinv : ∀ m : Mask8, reach{name} m = true → v.get (cls{name} m) = exactBack {om_lean} {bitmask_expr_fn(arg_names)} j m) :")
    lines.append(f"    ∀ m : Mask8, reach{name} m = true →")
    div_j_args = " ".join(f"({a} / 2 ^ j)" for a in arg_names)
    lines.append(f"      ({name}_loop k {div_j_args} v).get (cls{name} m) = exactBack {om_lean} {bitmask_expr_fn(arg_names)} (j + k) m := by")
    lines.append(f"  induction k generalizing j v with")
    lines.append(f"  | zero => exact hinv")
    lines.append(f"  | succ k ih =>")
    lines.append(f"    intro m hm")
    lines.append(f"    simp only [{name}_loop]")
    for a in arg_names:
        lines.append(f"    have hdiv_{a} : ({a} / 2 ^ j) / 2 = {a} / 2 ^ (j + 1) := by rw [Nat.div_div_eq_div_mul, Nat.pow_succ]")
    rewrites = ", ".join(f"hdiv_{a}" for a in arg_names)
    lines.append(f"    rw [{rewrites}]")
    lines.append(f"    have hstep_inv : ∀ m' : Mask8, reach{name} m' = true →")
    step_bits = " ".join(f"(({a} / 2 ^ j) % 2 == 1)" for a in arg_names)
    lines.append(f"        (step{name} {step_bits} v).get (cls{name} m') = exactBack {om_lean} {bitmask_expr_fn(arg_names)} (j + 1) m' := by")
    lines.append(f"      intro m' hm'")
    lines.append(f"      have hmem := reach{name}_mem m' hm'")
    lines.append(f"      have hbase_m := List.all_eq_true.mp checkBase{name}_ok m'.toNat hmem")
    lines.append(f"      rw [maskOfNat_toNat] at hbase_m")
    lines.append(f"      have hcls_lt : cls{name} m' < {K} := by")
    lines.append(f"        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbase_m; exact hbase_m.1")
    lines.append(f"      have hbisim := checkBisim{name}_ok {step_bits}")
    lines.append(f"      unfold checkBisim{name}One at hbisim")
    lines.append(f"      have hbisim := List.all_eq_true.mp hbisim m'.toNat hmem")
    lines.append(f"      rw [maskOfNat_toNat] at hbisim")
    lines.append(f"      simp only [Bool.and_eq_true] at hbisim")
    lines.append(f"      obtain ⟨hokClose, hokEq⟩ := hbisim")
    lines.append(f"      rw [step{name}_get {step_bits} v _ hcls_lt]")
    lines.append(f"      simp only [exactBack]")
    lines.append(f"      have hbm : bitMask8 j {bitmask_expr_fn(arg_names)} = bmMask{name} {step_bits} := by")
    lines.append(f"        simp [bitMask8, bmMask{name}, getBitNat, mkM]")
    lines.append(f"      rw [hbm]")
    lines.append(f"      have hcongr : sumOM {om_lean} (Mask8.mustZero m' (bmMask{name} {step_bits})) (Mask8.canBranch m' (bmMask{name} {step_bits})) (exactBack {om_lean} {bitmask_expr_fn(arg_names)} j) =")
    lines.append(f"          sumOM {om_lean} (Mask8.mustZero m' (bmMask{name} {step_bits})) (Mask8.canBranch m' (bmMask{name} {step_bits})) (fun t => v.get (cls{name} t)) := by")
    lines.append(f"        apply sumOM_congr_disjoint; intro om hom hdisj")
    lines.append(f"        have hcl := List.all_eq_true.mp hokClose om hom")
    lines.append(f"        simp only [hdisj, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hcl")
    lines.append(f"        exact (hinv _ hcl.1).symm")
    lines.append(f"      rw [hcongr]")
    lines.append(f"      exact (sumOM_eq_evalLinOpt {om_lean} cls{name} _ _ v.get _ (beq_iff_eq.mp hokEq)).symm")
    lines.append(f"    have hres := ih (j + 1) _ hstep_inv m hm")
    lines.append(f"    have hjk : j + 1 + k = j + (k + 1) := by omega")
    lines.append(f"    rwa [hjk] at hres")
    lines.append("")

    # Final equivalence to F*_auto and literal F*!
    init_bits = " ".join("true" if ((init_mask >> i) & 1) else "false" for i in range(8))
    lines.append(f"public theorem {name}_fast_eq_auto ({arg_sig} : Nat) :")
    lines.append(f"    {name}_fast {arg_sig} = {auto_fn_name} {arg_sig} := by")
    lines.append(f"  have hbase : ∀ m : Mask8, reach{name} m = true → Vec{name}.init.get (cls{name} m) = exactBack {om_lean} {bitmask_expr_fn(arg_names)} 0 m := by")
    lines.append(f"    intro m hm")
    lines.append(f"    have hmem := reach{name}_mem m hm")
    lines.append(f"    have hb := List.all_eq_true.mp checkBase{name}_ok m.toNat hmem")
    lines.append(f"    rw [maskOfNat_toNat] at hb")
    lines.append(f"    simp only [Bool.and_eq_true, beq_iff_eq] at hb")
    lines.append(f"    exact hb.2")
    lines.append(f"  have h := {name}_loop_sound {arg_sig} (bitLen {last_arg}) 0 Vec{name}.init hbase (mkM {init_bits}) (by decide)")
    lines.append(f"  simp only [Nat.pow_zero, Nat.div_one, Nat.zero_add] at h")
    lines.append(f"  have hcls : cls{name} (mkM {init_bits}) = {init_cls} := by decide")
    lines.append(f"  rw [hcls] at h")
    lines.append(f"  have hget : ({name}_loop (bitLen {last_arg}) {arg_sig} Vec{name}.init).get {init_cls} = {name}_fast {arg_sig} := rfl")
    lines.append(f"  rw [hget] at h")
    lines.append(f"  rw [h, ← runAuto8_eq_exactBack]")
    lines.append(f"  rfl")
    lines.append("")

    lines.append(f"public theorem {name}_fast_eq_{orig_fn_name} {{n {arg_sig} : Nat}} {mono_hyps} :")
    lines.append(f"    {name}_fast {arg_sig} = {orig_fn_name} n {arg_sig} := by")
    lines.append(f"  rw [{name}_fast_eq_auto]; exact {auto_eq_thm} {auto_eq_call}")
    lines.append("")

    return lines


def main() -> None:
    f2_info = build_minimal_automaton([0b01, 0b10, 0b11], [0, 1, 1], 2)
    f3_info = build_minimal_automaton([0b001, 0b010, 0b100, 0b111], [0, 1, 2, 2], 3)
    f123_info = build_minimal_automaton(
        [0b001, 0b010, 0b100, 0b011, 0b101, 0b110, 0b111], [0, 1, 2, 1, 2, 2, 2], 3
    )
    f4_info = build_minimal_automaton(
        [0b0001, 0b0010, 0b0100, 0b1000, 0b0111, 0b1011, 0b1101, 0b1110],
        [0, 1, 2, 3, 2, 3, 3, 3],
        4,
    )

    header = [
        "-- SPDX-License-Identifier: Apache-2.0",
        "-- Copyright (c) 2026 Alexander Stephen Donahue",
        "-- Auto-generated by scripts/emit_lean_fast_auto.py.",
        "module",
        "",
        "public import NonlocalMagic.Pillar1_Auto",
        "",
        "/-!",
        "# NonlocalMagic.Pillar1_FastAuto",
        "",
        "Exact Myhill-Nerode minimal backward bit-automata for `F2` (6 states), `F3` (12 states),",
        "`F123` (21 states), and `F4` (44 states), compiled directly to flat `Nat`-primitive transitions",
        "with ZERO `Trie8`, ZERO `Mask8`, ZERO `List`, and ZERO `Nat.xor` during evaluation!",
        "Every automaton is 100% kernel-proved equal to the literal `sumRange` definitions",
        "(`F2_fast_eq_F2`, `F3_fast_eq_F3`, `F123_fast_eq_F123`, `F4_fast_eq_F4`) via exact bisimulation.",
        "-/",
        "",
        "namespace NonlocalMagic.Pillar1",
        "",
        "/-! ## Shared Bisimulation Infrastructure -/",
        "",
        "@[expose] public def exactBack (omList : List Mask8) (x0 x1 x2 x3 x4 x5 x6 x7 : Nat) : Nat → Mask8 → Nat",
        "  | 0, t => if t.isZero then 1 else 0",
        "  | k + 1, t =>",
        "    let bm := bitMask8 k x0 x1 x2 x3 x4 x5 x6 x7",
        "    sumOM omList (Mask8.mustZero t bm) (Mask8.canBranch t bm) (exactBack omList x0 x1 x2 x3 x4 x5 x6 x7 k)",
        "",
        "private theorem runAuto8_eq_exactBack (omList : List Mask8) (initMask : Mask8)",
        "    (x0 x1 x2 x3 x4 x5 x6 x7 nbits : Nat) :",
        "    runAuto8 omList initMask x0 x1 x2 x3 x4 x5 x6 x7 nbits =",
        "      exactBack omList x0 x1 x2 x3 x4 x5 x6 x7 nbits initMask :=",
        "  runAuto8_eq omList initMask x0 x1 x2 x3 x4 x5 x6 x7 nbits",
        "    (exactBack omList x0 x1 x2 x3 x4 x5 x6 x7) (fun _ => rfl) (fun _ _ => rfl)",
        "",
        "@[expose] public def maskOfNat (i : Nat) : Mask8 :=",
        "  mkM (i % 2 == 1) ((i / 2) % 2 == 1) ((i / 4) % 2 == 1) ((i / 8) % 2 == 1)",
        "      ((i / 16) % 2 == 1) ((i / 32) % 2 == 1) ((i / 64) % 2 == 1) ((i / 128) % 2 == 1)",
        "",
        "private theorem Mask8.toNat_lt (m : Mask8) : m.toNat < 256 := by",
        "  cases m with | mk b0 b1 b2 b3 b4 b5 b6 b7 =>",
        "    unfold Mask8.toNat",
        "    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> decide",
        "",
        "private theorem maskOfNat_toNat (m : Mask8) : maskOfNat m.toNat = m := by",
        "  cases m with | mk b0 b1 b2 b3 b4 b5 b6 b7 =>",
        "    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> rfl",
        "",
        "private def allRange (f : Nat → Bool) : Nat → Bool",
        "  | 0 => true",
        "  | n + 1 => f n && allRange f n",
        "",
        "private theorem allRange_spec (f : Nat → Bool) (n : Nat) (h : allRange f n = true) :",
        "    ∀ i, i < n → f i = true := by",
        "  induction n with",
        "  | zero => intro i hi; omega",
        "  | succ k ih =>",
        "    simp only [allRange, Bool.and_eq_true] at h",
        "    intro i hi",
        "    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq",
        "    · exact ih h.2 i hlt",
        "    · subst heq; exact h.1",
        "",
        "private def all256 (f : Nat → Bool) : Bool :=",
        "  allRange (fun hi => allRange (fun lo => f (hi * 16 + lo)) 16) 16",
        "",
        "private theorem all256_spec (f : Nat → Bool) (h : all256 f = true) (i : Nat) (hi : i < 256) : f i = true := by",
        "  have h1 := allRange_spec _ 16 h (i / 16) (by omega)",
        "  have h2 := allRange_spec _ 16 h1 (i % 16) (by omega)",
        "  have heq : (i / 16) * 16 + i % 16 = i := by omega",
        "  rwa [heq] at h2",
        "",
        "private theorem bool_mem_pair (b : Bool) : b ∈ ([false, true] : List Bool) := by",
        "  cases b <;> decide",
        "",
        "@[expose] public def evalLinOpt (get : Nat → Nat) : List (Nat × Nat) → Nat",
        "  | [] => 0",
        "  | [(c, 1)] => get c",
        "  | [(c, w)] => w * get c",
        "  | (c, 1) :: rest => get c + evalLinOpt get rest",
        "  | (c, w) :: rest => w * get c + evalLinOpt get rest",
        "",
        "@[expose] public def sumList (get : Nat → Nat) : List Nat → Nat",
        "  | [] => 0",
        "  | c :: rest => get c + sumList get rest",
        "",
        "@[expose] public def insertNat (x : Nat) : List Nat → List Nat",
        "  | [] => [x]",
        "  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys",
        "",
        "@[expose] public def insertSort : List Nat → List Nat",
        "  | [] => []",
        "  | x :: xs => insertNat x (insertSort xs)",
        "",
        "@[expose] public def nextClasses (omList : List Mask8) (cls : Mask8 → Nat) (mz cb : Mask8) : List Nat :=",
        "  match omList with",
        "  | [] => []",
        "  | om :: oms => if mz.disjoint om then cls (Mask8.nextState mz cb om) :: nextClasses oms cls mz cb else nextClasses oms cls mz cb",
        "",
        "@[expose] public def repNat (c : Nat) : Nat → List Nat",
        "  | 0 => []",
        "  | k + 1 => c :: repNat c k",
        "",
        "@[expose] public def expandWeighted : List (Nat × Nat) → List Nat",
        "  | [] => []",
        "  | (c, w) :: rest => repNat c w ++ expandWeighted rest",
        "",
        "private theorem sumList_append (get : Nat → Nat) (xs ys : List Nat) :",
        "    sumList get (xs ++ ys) = sumList get xs + sumList get ys := by",
        "  induction xs with",
        "  | nil => simp [sumList]",
        "  | cons x xs ih => simp [sumList, ih, Nat.add_assoc]",
        "",
        "private theorem sumList_repNat (get : Nat → Nat) (c w : Nat) :",
        "    sumList get (repNat c w) = w * get c := by",
        "  induction w with",
        "  | zero => simp [repNat, sumList]",
        "  | succ k ih => simp [repNat, sumList, ih, Nat.succ_mul, Nat.add_comm]",
        "",
        "private theorem sumList_insertNat (get : Nat → Nat) (x : Nat) (ys : List Nat) :",
        "    sumList get (insertNat x ys) = get x + sumList get ys := by",
        "  induction ys with",
        "  | nil => simp [insertNat, sumList]",
        "  | cons y ys ih =>",
        "    simp only [insertNat]",
        "    split",
        "    · simp [sumList]",
        "    · simp only [sumList, ih]; omega",
        "",
        "private theorem sumList_insertSort (get : Nat → Nat) (xs : List Nat) :",
        "    sumList get (insertSort xs) = sumList get xs := by",
        "  induction xs with",
        "  | nil => rfl",
        "  | cons x xs ih => simp [insertSort, sumList_insertNat, sumList, ih]",
        "",
        "private theorem sumList_nextClasses (omList : List Mask8) (cls : Mask8 → Nat) (mz cb : Mask8) (get : Nat → Nat) :",
        "    sumList get (nextClasses omList cls mz cb) = sumOM omList mz cb (fun t => get (cls t)) := by",
        "  induction omList with",
        "  | nil => rfl",
        "  | cons om oms ih =>",
        "    simp only [nextClasses, sumOM]",
        "    cases mz.disjoint om <;> simp [sumList, ih]",
        "",
        "private theorem sumList_expandWeighted (get : Nat → Nat) (terms : List (Nat × Nat)) :",
        "    sumList get (expandWeighted terms) = evalLinOpt get terms := by",
        "  induction terms with",
        "  | nil => rfl",
        "  | cons hd tl ih =>",
        "    obtain ⟨c, w⟩ := hd",
        "    cases tl with",
        "    | nil =>",
        "      cases w with",
        "      | zero => simp [expandWeighted, repNat, sumList, evalLinOpt]",
        "      | succ k =>",
        "        cases k with",
        "        | zero => simp [expandWeighted, repNat, sumList, evalLinOpt]",
        "        | succ m =>",
        "          simp only [expandWeighted, List.append_nil, sumList_repNat, evalLinOpt]",
        "    | cons hd2 tl2 =>",
        "      change sumList get (repNat c w ++ expandWeighted (hd2 :: tl2)) = evalLinOpt get ((c, w) :: hd2 :: tl2)",
        "      rw [sumList_append, sumList_repNat, ih]",
        "      cases w with",
        "      | zero => simp [evalLinOpt]",
        "      | succ k =>",
        "        cases k with",
        "        | zero => simp [evalLinOpt]",
        "        | succ m => rfl",
        "",
        "private theorem sumOM_eq_evalLinOpt (omList : List Mask8) (cls : Mask8 → Nat) (mz cb : Mask8)",
        "    (get : Nat → Nat) (terms : List (Nat × Nat))",
        "    (heq : insertSort (nextClasses omList cls mz cb) = expandWeighted terms) :",
        "    sumOM omList mz cb (fun t => get (cls t)) = evalLinOpt get terms := by",
        "  rw [← sumList_nextClasses, ← sumList_insertSort, heq, sumList_expandWeighted]",
        "",
        "private theorem sumOM_congr_disjoint (omList : List Mask8) (mz cb : Mask8) (f g : Mask8 → Nat)",
        "    (h : ∀ om ∈ omList, mz.disjoint om = true → f (Mask8.nextState mz cb om) = g (Mask8.nextState mz cb om)) :",
        "    sumOM omList mz cb f = sumOM omList mz cb g := by",
        "  induction omList with",
        "  | nil => rfl",
        "  | cons om oms ih =>",
        "    simp only [sumOM]",
        "    have ih' := ih (fun o ho hd => h o (List.mem_cons_of_mem om ho) hd)",
        "    cases hd : mz.disjoint om",
        "    · simp [ih']",
        "    · simp [h om List.mem_cons_self hd, ih']",
        "",
    ]

    all_lines = list(header)
    all_lines.extend(
        emit_automaton_section(
            "F2",
            "f2OMList",
            ["u2", "u3"],
            lambda a: f"{a[0]} {a[1]} {a[1]} 0 0 0 0 0",
            "mkM b0 b1 b1 false false false false false",
            f2_info,
            "F2_auto",
            "F2",
            "F2_auto_eq_F2",
            "(h23 : u2 ≤ u3) (h3n : u3 ≤ 2 ^ n) (h3lt : u3 < 2 ^ 64)",
            "h23 h3n h3lt",
        )
    )
    all_lines.extend(
        emit_automaton_section(
            "F3",
            "f3OMList",
            ["a0", "a1", "a2"],
            lambda a: f"{a[0]} {a[1]} {a[2]} {a[2]} 0 0 0 0",
            "mkM b0 b1 b2 b2 false false false false",
            f3_info,
            "F3_auto",
            "F3",
            "F3_auto_eq_F3",
            "(h01 : a0 ≤ a1) (h12 : a1 ≤ a2) (h2n : a2 ≤ 2 ^ n) (h2lt : a2 < 2 ^ 64)",
            "h01 h12 h2n h2lt",
        )
    )
    all_lines.extend(
        emit_automaton_section(
            "F123",
            "f123OMList",
            ["q1", "q2", "q3"],
            lambda a: f"{a[0]} {a[1]} {a[2]} {a[1]} {a[2]} {a[2]} {a[2]} 0",
            "mkM b0 b1 b2 b1 b2 b2 b2 false",
            f123_info,
            "F123_auto",
            "F123",
            "F123_auto_eq_F123",
            "(h12 : q1 ≤ q2) (h23 : q2 ≤ q3) (h3n : q3 ≤ 2 ^ n) (h3lt : q3 < 2 ^ 64)",
            "h12 h23 h3n h3lt",
        )
    )
    all_lines.extend(
        emit_automaton_section(
            "F4",
            "f4OMList",
            ["a0", "a1", "a2", "a3"],
            lambda a: f"{a[0]} {a[1]} {a[2]} {a[3]} {a[2]} {a[3]} {a[3]} {a[3]}",
            "mkM b0 b1 b2 b3 b2 b3 b3 b3",
            f4_info,
            "F4_auto",
            "F4",
            "F4_auto_eq_F4",
            "(h01 : a0 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (h3n : a3 ≤ 2 ^ n) (h3lt : a3 < 2 ^ 64)",
            "h01 h12 h23 h3n h3lt",
        )
    )
    all_lines.append("end NonlocalMagic.Pillar1")

    OUT.write_text("\n".join(all_lines) + "\n", encoding="utf-8")
    print(f"Wrote {OUT} ({len(all_lines)} lines)")


if __name__ == "__main__":
    main()
