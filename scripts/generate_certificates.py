#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate deterministic exact integer certificates for Pillar I & Pillar II."""

from __future__ import annotations

import json
import math
import os
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "data" / "certificates"


def generate_fano7_duals() -> dict:
    quads = list(combinations(range(7), 4))
    cb_quads = [q for q in quads if (q[0] ^ q[1] ^ q[2] ^ q[3]) == 0]
    cb_vec = np.array([1 if q in cb_quads else 0 for q in quads], dtype=int)

    rows, rhs, tags = [], [], []
    for T in combinations(range(7), 3):
        rows.append([1 if all(x in q for x in T) else 0 for q in quads])
        rhs.append(1)
        tags.append(["one_hole", list(T)])
    for S in combinations(range(7), 5):
        rows.append([1 if set(q).issubset(S) else 0 for q in quads])
        rhs.append(1)
        tags.append(["five_plane", list(S)])
    for S in combinations(range(7), 6):
        for a in S:
            rows.append([1 if (a in q and set(q).issubset(S)) else 0 for q in quads])
            rhs.append(2)
            tags.append(["blossom6", [list(S), a]])
    for a, b in combinations(range(7), 2):
        rows.append([1 if (a in q and b in q) else 0 for q in quads])
        rhs.append(2)
        tags.append(["pair5", [a, b]])

    A = np.array(rows, dtype=float)
    b = np.array(rhs, dtype=float)
    A_int = np.array(rows, dtype=int)
    b_int = np.array(rhs, dtype=int)

    monos = list(combinations_with_replacement(range(1, 8), 4))
    scale = 12
    certs = []
    max_nnz = 0

    for m in monos:
        perms = set(permutations(m))
        c = np.array(
            [sum(1 for pr in perms if all(q[j] < pr[j] for j in range(4))) for q in quads],
            dtype=int,
        )
        cb_val = int(c @ cb_vec)
        res = linprog(-c.astype(float), A_ub=A, b_ub=b, bounds=(0, None), method="highs")
        y_flt = -res.ineqlin.marginals
        y_int = []
        for idx, val in enumerate(y_flt):
            if val > 1e-9:
                fr = Fraction(val).limit_denominator(12)
                assert abs(float(fr) - val) < 1e-7
                assert (fr * scale).denominator == 1
                y_int.append([idx, int(fr * scale)])
        lhs_obj = sum(w * int(b_int[idx]) for idx, w in y_int)
        assert lhs_obj == scale * cb_val
        for qi in range(35):
            lhs_q = sum(w * int(A_int[idx, qi]) for idx, w in y_int)
            assert lhs_q >= scale * int(c[qi])
        max_nnz = max(max_nnz, len(y_int))
        certs.append({"monomial": list(m), "cb_val": cb_val, "dual_scale": scale, "duals": y_int})

    total_entries = sum(len(x["duals"]) for x in certs)
    print(f"PILLAR II: 210/210 exact integer duals verified (scale={scale}, max_nnz={max_nnz}, total_entries={total_entries})")

    wit_no_pair5 = None
    for m in monos:
        perms = set(permutations(m))
        c = np.array([sum(1 for pr in perms if all(q[j] < pr[j] for j in range(4))) for q in quads], dtype=int)
        cb_val = int(c @ cb_vec)
        res = linprog(-c.astype(float), A_ub=A[:98], b_ub=b[:98], bounds=(0, None), method="highs")
        if (-res.fun) - cb_val > 0.1:
            x_frac = [Fraction(v).limit_denominator(24) for v in res.x]
            lcm_d = 1
            for fr in x_frac:
                lcm_d = (lcm_d * fr.denominator) // math.gcd(lcm_d, fr.denominator)
            x_int = [int(fr * lcm_d) for fr in x_frac]
            assert all(sum(x_int[q] * int(A_int[r, q]) for q in range(35)) <= lcm_d * int(b_int[r]) for r in range(98))
            val_w = sum(x_int[q] * int(c[q]) for q in range(35))
            assert val_w > lcm_d * cb_val
            wit_no_pair5 = {"monomial": list(m), "scale": lcm_d, "p_scaled": x_int, "val_scaled": val_w, "cb_scaled": lcm_d * cb_val}
            break

    wit_no_b6 = None
    idx_nb6 = list(range(56)) + list(range(98, 119))
    for m in monos:
        perms = set(permutations(m))
        c = np.array([sum(1 for pr in perms if all(q[j] < pr[j] for j in range(4))) for q in quads], dtype=int)
        cb_val = int(c @ cb_vec)
        res = linprog(-c.astype(float), A_ub=A[idx_nb6], b_ub=b[idx_nb6], bounds=(0, None), method="highs")
        if (-res.fun) - cb_val > 0.1:
            x_frac = [Fraction(v).limit_denominator(24) for v in res.x]
            lcm_d = 1
            for fr in x_frac:
                lcm_d = (lcm_d * fr.denominator) // math.gcd(lcm_d, fr.denominator)
            x_int = [int(fr * lcm_d) for fr in x_frac]
            assert all(sum(x_int[q] * int(A_int[r, q]) for q in range(35)) <= lcm_d * int(b_int[r]) for r in idx_nb6)
            val_w = sum(x_int[q] * int(c[q]) for q in range(35))
            assert val_w > lcm_d * cb_val
            wit_no_b6 = {"monomial": list(m), "scale": lcm_d, "p_scaled": x_int, "val_scaled": val_w, "cb_scaled": lcm_d * cb_val}
            break

    print("Witness no pair5:", wit_no_pair5["monomial"], "scale=", wit_no_pair5["scale"], "val=", wit_no_pair5["val_scaled"], ">", wit_no_pair5["cb_scaled"])
    print("Witness no b6   :", wit_no_b6["monomial"], "scale=", wit_no_b6["scale"], "val=", wit_no_b6["val_scaled"], ">", wit_no_b6["cb_scaled"])

    payload = {
        "scale": scale,
        "quads": [list(q) for q in quads],
        "cb_quads": [list(q) for q in cb_quads],
        "rows_meta": tags,
        "rhs": rhs,
        "certs": certs,
        "wit_no_pair5": wit_no_pair5,
        "wit_no_blossom6": wit_no_b6,
    }
    (CERT_DIR / "fano7_duals.json").write_text(json.dumps(payload, indent=2), encoding="utf-8")
    return payload


def make_dp_stats(c_vecs: list[int], idx_map: list[int]):
    n_vars = max(v.bit_length() for v in c_vecs)
    n_c = len(c_vecs)
    om_table = [0] * (1 << n_vars)
    for tau in range(1 << n_vars):
        m = 0
        for i in range(n_c):
            if bin(c_vecs[i] & tau).count("1") & 1:
                m |= 1 << i
        om_table[tau] = m
    init_mask = (1 << n_c) - 1

    def dp(*args: int):
        x = [args[idx] for idx in idx_map]
        nbits = max(x).bit_length()
        states = {init_mask: 1}
        max_st = 1
        for bit in range(nbits - 1, -1, -1):
            b_mask = 0
            for i in range(n_c):
                if (x[i] >> bit) & 1:
                    b_mask |= 1 << i
            nxt: dict[int, int] = {}
            for t_mask, cnt in states.items():
                mz = t_mask & (~b_mask)
                cb = t_mask & b_mask
                for tau in range(1 << n_vars):
                    om = om_table[tau]
                    if mz & om:
                        continue
                    t2 = mz | (cb & om)
                    nxt[t2] = nxt.get(t2, 0) + cnt
            states = nxt
            if len(states) > max_st:
                max_st = len(states)
        return states.get(0, 0), max_st, nbits

    return dp


def build_tree(dim: int, dp_fn, d_gaps: tuple[int, ...], k_num: int, k_den: int):
    stats = {"leaves": 0, "max_states": 0, "max_bits": 0, "max_depth": 0}

    def rec(lo_v: tuple[int, ...], hi_v: tuple[int, ...], depth: int):
        g = 0
        for v in lo_v + hi_v:
            g |= v
        tz = (g & -g).bit_length() - 1
        if tz > 0:
            lo_v = tuple(v >> tz for v in lo_v)
            hi_v = tuple(v >> tz for v in hi_v)
        pu = 1
        for v in hi_v:
            pu *= v
        fl, mst, nb = dp_fn(*lo_v)
        if k_den * pu <= k_num * fl:
            stats["leaves"] += 1
            stats["max_states"] = max(stats["max_states"], mst)
            stats["max_bits"] = max(stats["max_bits"], nb)
            stats["max_depth"] = max(stats["max_depth"], depth)
            return ["L", list(lo_v), list(hi_v), fl]
        best_k = max(range(dim), key=lambda k: (hi_v[k] / lo_v[k], k))
        doubled = False
        if (hi_v[best_k] - lo_v[best_k]) % 2 == 1:
            lo_v = tuple(v * 2 for v in lo_v)
            hi_v = tuple(v * 2 for v in hi_v)
            doubled = True
        mid = (lo_v[best_k] + hi_v[best_k]) // 2
        l_l, u_l = list(lo_v), list(hi_v)
        for j in range(best_k + 1):
            if u_l[j] > mid:
                u_l[j] = mid
        l_r, u_r = list(lo_v), list(hi_v)
        for j in range(best_k, dim):
            if l_r[j] < mid:
                l_r[j] = mid
        left = rec(tuple(l_l), tuple(u_l), depth + 1) if all(l_l[j] < u_l[j] for j in range(dim)) else None
        right = rec(tuple(l_r), tuple(u_r), depth + 1) if all(l_r[j] < u_r[j] for j in range(dim)) else None
        return ["S", best_k, mid, doubled, left, right]

    trees = []
    for ds in product(*[range(d + 1) for d in d_gaps]):
        e = [0]
        for d in ds:
            e.append(e[-1] + d)
        lo_t = tuple(1 << ek for ek in e)
        hi_t = tuple(2 << ek for ek in e)
        trees.append({"ds": list(ds), "l": list(lo_t), "u": list(hi_t), "tree": rec(lo_t, hi_t, 0)})
    return trees, stats


def main() -> None:
    os.makedirs(CERT_DIR, exist_ok=True)
    generate_fano7_duals()

    f2_dp = make_dp_stats([0b01, 0b10, 0b11], [0, 1, 1])
    f3_dp = make_dp_stats([0b001, 0b010, 0b100, 0b111], [0, 1, 2, 2])
    # Exact 7-constraint F123 (identical to F4(1, q1, q2, q3), includes w1^w2^w3 < q3 — Finding H-003!)
    f123_dp = make_dp_stats([0b001, 0b010, 0b100, 0b011, 0b101, 0b110, 0b111], [0, 1, 2, 1, 2, 2, 2])
    f4_dp = make_dp_stats([0b0001, 0b0010, 0b0100, 0b1000, 0b0111, 0b1011, 0b1101, 0b1110], [0, 1, 2, 3, 2, 3, 3, 3])

    for name, dim, fn, d_gaps, kn, kd in [
        ("F2_K3_2", 2, f2_dp, (1,), 3, 2),
        ("F2_K7_5", 2, f2_dp, (2,), 7, 5),
        ("F3_K2", 3, f3_dp, (3, 0), 2, 1),
        ("F3_K3_2", 3, f3_dp, (0, 1), 3, 2),
        ("F123_K9_4", 3, f123_dp, (3, 1), 9, 4),
        ("F123_K21_10", 3, f123_dp, (3, 2), 21, 10),
        ("F4_K4_D3", 4, f4_dp, (3, 1, 0), 4, 1),
        ("F4_K3_D3", 4, f4_dp, (3, 2, 1), 3, 1),
        ("F4_K7_3_D021", 4, f4_dp, (0, 2, 1), 7, 3),
    ]:
        trees, st = build_tree(dim, fn, d_gaps, kn, kd)
        print(f"TREE {name:12s}: D={d_gaps}, roots={len(trees):2d}, {st}")
        (CERT_DIR / f"{name}.json").write_text(
            json.dumps({"name": name, "dim": dim, "D_gaps": list(d_gaps), "K_num": kn, "K_den": kd, "stats": st, "roots": trees}),
            encoding="utf-8",
        )


if __name__ == "__main__":
    main()
