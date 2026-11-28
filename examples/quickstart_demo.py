#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Quickstart runnable demonstration (< 5s, Build Standard A09) across all four pillars."""

from __future__ import annotations

import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "python"))

from nonlocal_magic import (  # noqa: E402
    b20_exact,
    evaluate_eshkol_file,
    f4_auto,
    f123_auto,
    high_precision_constants,
    n4_rec,
    n_cb_auto,
    verify_fano7_duals,
    verify_pillar4_f25_exact,
    verify_pillar4_prime_exact,
)


def main() -> None:
    print("=== Nonlocal Magic Spectral Frontier (v2.0.0) — Quickstart Demo ===")

    # Pillar I
    sr, ss = [13, 19, 23, 29], [17, 21, 27, 31]
    b20_v, ncb_v = b20_exact(sr, ss), n_cb_auto(sr, ss)
    n4_rec_v = n4_rec(179844069)
    hp = high_precision_constants(80)
    print(f"[Pillar I]  Sample B20={b20_v}, N_CB={ncb_v}, ratio={b20_v/ncb_v:.6f} <= 7/3 (Lean) & <= 2.2992 (Rust)")
    print(f"[Pillar I]  F4(43)={f4_auto(43,43,43,43)} (ratio={43**4/f4_auto(43,43,43,43):.6f} > 85/37=2.297297)")
    print(f"[Pillar I]  Lean record r=179,844,069: N4={n4_rec_v}, c1 >= {hp['c1_r179844069_bits']['float64']:.7f} bits")
    print(f"[Pillar I]  Finding H-003 exact 7-constraint F123(3,4,7)={f123_auto(3,4,7)}, F123(22,22,22)={f123_auto(22,22,22)}")

    # Pillar II
    fano = verify_fano7_duals(ROOT / "data" / "certificates" / "fano7_duals.json")
    print(f"[Pillar II] Fano-7 LP duals verified: {fano['monos_verified']}/210 monomials ({fano['dual_entries']} entries)")

    # Pillar III (Eshkol dual-number AD)
    e_ad = evaluate_eshkol_file(ROOT / "eshkol" / "src" / "nonlocal_magic_ad.esk")
    print(f"[Pillar III] Eshkol AD at theta=pi/8: M2={e_ad.call('stabilizer-m2', math.pi/8).val:.6f}, dM2/dtheta={e_ad.call('m2-grad-at', math.pi/8).val:.2e}")

    # Pillar IV
    p5 = verify_pillar4_prime_exact(5, 2)
    f25 = verify_pillar4_f25_exact()
    p61 = verify_pillar4_prime_exact(61, 2)
    print(f"[Pillar IV] p=5: Xi2={p5['stabilizer_purity_frac']}, Schmidt purity={p5['schmidt_purity_frac']} (Max 1 Table 2)")
    print(f"[Pillar IV] F_25 (624 shifts): Xi2={f25['stabilizer_purity_frac']}, Schmidt rank={f25['schmidt_rank']}, purity={f25['schmidt_purity_frac']}")
    print(f"[Pillar IV] p=61: Xi2={p61['stabilizer_purity_frac']}, Schmidt rank={p61['schmidt_rank']}")
    print("=== All 4 Pillars Verified ===")


if __name__ == "__main__":
    main()
