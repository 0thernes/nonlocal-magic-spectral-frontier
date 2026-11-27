#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Emit Lean 4 dyadic proof-tree certificates for Pillar I using minimal fast automata."""

from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "data" / "certificates"
LEAN_DIR = ROOT / "lean" / "NonlocalMagic"


def emit_dtree(node, cur_l: tuple[int, ...], cur_u: tuple[int, ...]) -> str:
    g = 0
    for v in cur_l + cur_u:
        g |= v
    tz = (g & -g).bit_length() - 1
    if tz > 0:
        nxt_l = tuple(v >> tz for v in cur_l)
        nxt_u = tuple(v >> tz for v in cur_u)
        inner = emit_dtree(node, nxt_l, nxt_u)
        for _ in range(tz):
            inner = f"(DTree.shr1 {inner})"
        return inner

    tag = node[0]
    if tag == "L":
        assert tuple(node[1]) == cur_l and tuple(node[2]) == cur_u, (node, cur_l, cur_u)
        return "DTree.leaf"
    assert tag == "S", node
    _, best_k, mid, doubled, left, right = node
    dim = len(cur_l)
    if doubled:
        cur_l = tuple(v * 2 for v in cur_l)
        cur_u = tuple(v * 2 for v in cur_u)
    l_l = list(cur_l)
    u_l = [min(cur_u[j], mid) if j <= best_k else cur_u[j] for j in range(dim)]
    l_r = [max(cur_l[j], mid) if j >= best_k else cur_l[j] for j in range(dim)]
    u_r = list(cur_u)
    if left is None:
        assert any(u_l[j] <= l_l[j] for j in range(dim))
        left_s = "DTree.empty"
    else:
        left_s = emit_dtree(left, tuple(l_l), tuple(u_l))
    if right is None:
        assert any(u_r[j] <= l_r[j] for j in range(dim))
        right_s = "DTree.empty"
    else:
        right_s = emit_dtree(right, tuple(l_r), tuple(u_r))
    dbl_s = "true" if doubled else "false"
    return f"(DTree.split {best_k} {mid} {dbl_s} {left_s} {right_s})"


def emit_tree_module(mod_name: str, cert_file: str, check_fn: str, prefix: str) -> None:
    data = json.loads((CERT_DIR / cert_file).read_text(encoding="utf-8"))
    kn, kd = data["K_num"], data["K_den"]
    roots = data["roots"]

    lines: list[str] = [
        "-- SPDX-License-Identifier: Apache-2.0",
        "-- Copyright (c) 2026 Alexander Stephen Donahue",
        f"-- Auto-generated from data/certificates/{cert_file} by scripts/emit_lean_pillar1.py.",
        "module",
        "",
        "public import NonlocalMagic.Pillar1_FastAuto",
        "",
        "namespace NonlocalMagic.Pillar1",
        "",
    ]

    for idx, r in enumerate(roots):
        lo_t = tuple(r["l"])
        hi_t = tuple(r["u"])
        expr = emit_dtree(r["tree"], lo_t, hi_t)
        lines.append(f"@[expose] public def {prefix}_tree_{idx} : DTree :=")
        lines.append(f"  {expr}")
        lines.append("")

    for idx, r in enumerate(roots):
        l_args = " ".join(str(x) for x in r["l"])
        u_args = " ".join(str(x) for x in r["u"])
        lines.append(
            f"public theorem {prefix}_ok_{idx} : {check_fn} {kn} {kd} {l_args} {u_args} {prefix}_tree_{idx} = true := by decide"
        )
    lines.extend(["", "end NonlocalMagic.Pillar1"])
    out_path = LEAN_DIR / f"{mod_name}.lean"
    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Wrote {out_path} ({len(lines)} lines, {len(roots)} roots, {data['stats']['leaves']} leaves)")


def main() -> None:
    emit_tree_module("Pillar1_CertF2", "F2_K3_2.json", "checkTree2 F2_fast", "f2_k3_2")
    emit_tree_module("Pillar1_CertF3", "F3_K2.json", "checkTree3 F3_fast", "f3_k2")
    emit_tree_module("Pillar1_CertF123", "F123_K21_10.json", "checkTree3 F123_fast", "f123_k21_10")
    emit_tree_module("Pillar1_CertF4_K4", "F4_K4_D3.json", "checkTree4 F4_fast", "f4_k4")
    # K4=3 (24 asymmetric roots, 2,769 leaves, split into 2 small 12-root modules!)
    data3 = json.loads((CERT_DIR / "F4_K3_D3.json").read_text(encoding="utf-8"))
    roots3 = data3["roots"]
    mid = len(roots3) // 2
    for half, (lo, hi) in enumerate([(0, mid), (mid, len(roots3))]):
        lines = [
            "-- SPDX-License-Identifier: Apache-2.0",
            "-- Copyright (c) 2026 Alexander Stephen Donahue",
            f"-- Auto-generated from data/certificates/F4_K3_D3.json (roots {lo}..{hi-1}).",
            "module",
            "",
            "public import NonlocalMagic.Pillar1_FastAuto",
            "",
            "namespace NonlocalMagic.Pillar1",
            "",
        ]
        for idx in range(lo, hi):
            r = roots3[idx]
            expr = emit_dtree(r["tree"], tuple(r["l"]), tuple(r["u"]))
            lines.append(f"@[expose] public def f4_k3_tree_{idx} : DTree :=")
            lines.append(f"  {expr}")
            lines.append("")
        for idx in range(lo, hi):
            r = roots3[idx]
            l_args = " ".join(str(x) for x in r["l"])
            u_args = " ".join(str(x) for x in r["u"])
            lines.append(
                f"public theorem f4_k3_ok_{idx} : checkTree4 F4_fast 3 1 {l_args} {u_args} f4_k3_tree_{idx} = true := by decide"
            )
        lines.extend(["", "end NonlocalMagic.Pillar1"])
        out_path = LEAN_DIR / f"Pillar1_CertF4_K3_Part{half+1}.lean"
        out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
        print(f"Wrote {out_path} ({len(lines)} lines, roots {lo}..{hi-1})")


if __name__ == "__main__":
    main()
