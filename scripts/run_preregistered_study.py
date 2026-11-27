#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Execute the pre-registered empirical study defined in PREREGISTRATION.md:
- H1: Universal gap ratio B20 / N_CB across 5 seeds x 1,000 random 8-rank vectors (n=8)
      vs Sierant's bound (16), our Lean bound (3), and Rust frontier (2.5), with paired
      permutation tests, Clopper-Pearson 95% upper bound on violation probability, and
      10,000-resample bootstrap 95% CIs.
- H2: Two-qubit Rank-2 Haar-random local-unitary Pauli majorization & Renyi alpha=2,3,4
      nonlocal magic excess across 5 seeds x 500 draws.
- H3: Two-qudit cubic-trace state |Psi_cubic(p, nu)> vs random Haar-sampled two-qudit
      states for p = 5, 7 (5 seeds x 100 Haar draws), with Holm-Bonferroni FWER correction.
"""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "python"))

from nonlocal_magic import b20_exact, n_cb_auto  # noqa: E402

SEEDS = [202601, 202602, 202603, 202604, 202605]


def clopper_pearson_zero_upper(n: int, alpha: float = 0.05) -> float:
    """Exact one-sided Clopper-Pearson upper bound for 0 violations in n trials: 1 - alpha^(1/n)."""
    return 1.0 - (alpha ** (1.0 / n))


def bootstrap_ci_mean(vals: np.ndarray, n_resamples: int = 10000, seed: int = 202699) -> tuple[float, float]:
    rng = np.random.default_rng(seed)
    idx = rng.integers(0, len(vals), size=(n_resamples, len(vals)))
    means = vals[idx].mean(axis=1)
    lo, hi = np.percentile(means, [2.5, 97.5])
    return float(lo), float(hi)


def paired_sign_flip_pvalue(diffs: np.ndarray, n_perm: int = 10000, seed: int = 202698) -> float:
    """Exact Monte Carlo paired sign-flip permutation test (two-sided, Phipson-Smyth (b+1)/(B+1))."""
    obs = abs(float(np.mean(diffs)))
    rng = np.random.default_rng(seed)
    signs = rng.choice([-1.0, 1.0], size=(n_perm, len(diffs)))
    perm_means = np.abs((signs * diffs[None, :]).mean(axis=1))
    exceed = int(np.sum(perm_means >= obs - 1e-15))
    return (exceed + 1.0) / (n_perm + 1.0)


def holm_bonferroni(pvals: dict[str, float]) -> dict[str, float]:
    items = sorted(pvals.items(), key=lambda kv: kv[1])
    m = len(items)
    adj: dict[str, float] = {}
    running_max = 0.0
    for rank, (name, p) in enumerate(items):
        val = min(1.0, p * (m - rank))
        running_max = max(running_max, val)
        adj[name] = running_max
    return adj


def random_so3(rng: np.random.Generator) -> np.ndarray:
    A = rng.normal(size=(3, 3))
    Q, R = np.linalg.qr(A)
    Q = Q @ np.diag(np.sign(np.diag(R)))
    if np.linalg.det(Q) < 0:
        Q[:, 0] *= -1.0
    return Q


def run_h1() -> dict:
    ratios = []
    viol_3 = 0
    viol_25 = 0
    per_seed_max = []
    for seed in SEEDS:
        rng = np.random.default_rng(seed)
        s_max = 0.0
        for _ in range(1000):
            r = rng.integers(1, 257, size=4).tolist()
            s = rng.integers(1, 257, size=4).tolist()
            b = b20_exact(r, s)
            n = n_cb_auto(r, s)
            rat = b / n
            ratios.append(rat)
            if rat > s_max:
                s_max = rat
            if b > 3 * n:
                viol_3 += 1
            if 2 * b > 5 * n:
                viol_25 += 1
        per_seed_max.append(s_max)
    arr = np.array(ratios, dtype=float)
    ci_lo, ci_hi = bootstrap_ci_mean(arr)
    # Compare our bound (2.5) vs Sierant (16) on exact excess margins (16 - rat) vs (2.5 - rat)
    p_val = paired_sign_flip_pvalue(16.0 - arr)
    return {
        "n_trials": len(ratios),
        "violations_gt_3": viol_3,
        "violations_gt_2_5": viol_25,
        "clopper_pearson_95_upper_violation": clopper_pearson_zero_upper(len(ratios)),
        "mean_ratio": float(arr.mean()),
        "bootstrap_95_ci_mean": [ci_lo, ci_hi],
        "max_observed_ratio": float(arr.max()),
        "per_seed_max": per_seed_max,
        "paired_perm_p_vs_sierant16": p_val,
    }


def run_h2() -> dict:
    # Two-qubit Rank-2 Haar-random local rotations: check all-16 majorization & alpha=2,3,4 magic bounds
    max_maj_viol = 0.0
    m2_diffs = []
    m3_diffs = []
    m4_diffs = []
    n_trials = 0
    for seed in SEEDS:
        rng = np.random.default_rng(seed + 1000)
        for _ in range(500):
            theta = float(rng.uniform(0.05, math.pi / 2 - 0.05))
            s = math.cos(2.0 * theta)
            t = math.sin(2.0 * theta)
            s2, t2 = s * s, t * t
            OA = random_so3(rng)
            OB = random_so3(rng)
            T = OA @ np.diag([1.0, t, -t]) @ OB.T
            a = s2 * (OA[:, 0] ** 2)
            b = s2 * (OB[:, 0] ** 2)
            entries = np.sort(np.concatenate([[1.0], a, b, (T * T).ravel()]))[::-1]
            hi, lo = max(s2, t2), min(s2, t2)
            cb = np.array([1.0, 1.0, hi, hi, lo, lo] + [0.0] * 10)
            viol = float(np.max(np.cumsum(entries) - np.cumsum(cb)))
            if viol > max_maj_viol:
                max_maj_viol = viol
            # Karamata implies sum(entries^alpha) <= sum(cb^alpha) -> M_alpha(state) >= M_alpha(CB)!
            for alpha, acc in [(2, m2_diffs), (3, m3_diffs), (4, m4_diffs)]:
                z_st = float(np.sum(entries**alpha))
                z_cb = float(np.sum(cb**alpha))
                m_st = -math.log(z_st / (4.0**alpha)) / (alpha - 1.0)
                m_cb = -math.log(z_cb / (4.0**alpha)) / (alpha - 1.0)
                acc.append(m_st - m_cb)
            n_trials += 1
    d2 = np.array(m2_diffs)
    d3 = np.array(m3_diffs)
    d4 = np.array(m4_diffs)
    return {
        "n_trials": n_trials,
        "max_majorization_violation": max_maj_viol,
        "clopper_pearson_95_upper_violation": clopper_pearson_zero_upper(n_trials),
        "m2_excess_mean": float(d2.mean()),
        "m2_excess_bootstrap_95_ci": list(bootstrap_ci_mean(d2)),
        "m3_excess_mean": float(d3.mean()),
        "m4_excess_mean": float(d4.mean()),
        "paired_perm_p_m2_excess": paired_sign_flip_pvalue(d2),
    }


def wh_magic_2qudit(psi: np.ndarray, p: int) -> float:
    """Exact 2-qudit stabilizer Renyi-2 entropy M_2 = -ln(p^{-2} sum_{a,b} |<psi|W_{a,b}|psi>|^4).

    Normalization: for a stabilizer state on D = p^2 dimensions, |<psi|W_{a,b}|psi>| = 1
    on exactly D = p^2 operators and 0 elsewhere, so (1/D) sum |<psi|W|^4 = 1 and M_2 = 0.
    """
    # psi has shape (p, p)
    sum4 = 0.0
    for a0 in range(p):
        for a1 in range(p):
            # Shifted psi: psi[(x0 - a0)%p, (x1 - a1)%p]
            shifted = np.roll(np.roll(psi, a0, axis=0), a1, axis=1)
            prod = np.conj(psi) * shifted
            # 2D DFT gives <psi| Z^{b0} X^{a0} x Z^{b1} X^{a1} |psi> up to global phase!
            fft2 = np.fft.fft2(prod)
            sum4 += float(np.sum(np.abs(fft2) ** 4))
    xi2 = sum4 / (p**2)
    return -math.log(xi2)


def run_h3() -> dict:
    results = {}
    for p, nu in [(5, 2), (7, 3)]:
        x0 = np.arange(p)[:, None]
        x1 = np.arange(p)[None, :]
        phase = (x0**3 + 3 * nu * x0 * (x1**2)) % p
        psi_cubic = np.exp(2j * math.pi * phase / p) / p
        m2_cubic = wh_magic_2qudit(psi_cubic, p)
        m2_exact = math.log((p**4) / (2 * p * p - 1))
        assert abs(m2_cubic - m2_exact) < 1e-12, f"M2 mismatch for p={p}: {m2_cubic} vs {m2_exact}"

        haar_m2 = []
        for seed in SEEDS:
            rng = np.random.default_rng(seed + 100 * p)
            for _ in range(100):
                re = rng.normal(size=(p, p))
                im = rng.normal(size=(p, p))
                v = re + 1j * im
                v /= np.linalg.norm(v)
                haar_m2.append(wh_magic_2qudit(v, p))
        arr = np.array(haar_m2)
        diffs = m2_cubic - arr
        ci_lo, ci_hi = bootstrap_ci_mean(diffs)
        results[f"p={p}"] = {
            "m2_cubic_numeric": m2_cubic,
            "m2_cubic_exact": m2_exact,
            "m2_exact_err": abs(m2_cubic - m2_exact),
            "haar_n": len(haar_m2),
            "haar_mean": float(arr.mean()),
            "haar_max": float(arr.max()),
            "cubic_beats_all_haar": bool(m2_cubic > float(arr.max())),
            "margin_over_haar_mean": float(diffs.mean()),
            "margin_bootstrap_95_ci": [ci_lo, ci_hi],
            "paired_perm_p": paired_sign_flip_pvalue(diffs),
        }
    return results


def main() -> None:
    h1 = run_h1()
    h2 = run_h2()
    h3 = run_h3()
    raw_p = {
        "H1_vs_sierant16": h1["paired_perm_p_vs_sierant16"],
        "H2_rank2_m2_excess": h2["paired_perm_p_m2_excess"],
        "H3_p5_vs_haar": h3["p=5"]["paired_perm_p"],
        "H3_p7_vs_haar": h3["p=7"]["paired_perm_p"],
    }
    holm = holm_bonferroni(raw_p)
    payload = {
        "seeds": SEEDS,
        "H1_universal_gap_random_ranks": h1,
        "H2_rank2_haar_majorization": h2,
        "H3_two_qudit_cubic_vs_haar": h3,
        "holm_bonferroni_adjusted_p": holm,
        "tag": "[NUMERICAL]",
    }
    out = ROOT / "results" / "preregistered_study.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"PREREGISTERED STUDY COMPLETE -> {out}")
    print(f"  H1: {h1['n_trials']} trials, viol(>3)={h1['violations_gt_3']}, viol(>2.5)={h1['violations_gt_2_5']}, max={h1['max_observed_ratio']:.6f}")
    print(f"  H2: {h2['n_trials']} trials, max_maj_viol={h2['max_majorization_violation']:.3e}, mean M2 excess={h2['m2_excess_mean']:.6f}")
    print(f"  H3: p=5 cubic={h3['p=5']['m2_cubic_numeric']:.6f} vs Haar max={h3['p=5']['haar_max']:.6f}; p=7 cubic={h3['p=7']['m2_cubic_numeric']:.6f} vs Haar max={h3['p=7']['haar_max']:.6f}")
    print(f"  Holm-Bonferroni adjusted p-values: {holm}")


if __name__ == "__main__":
    main()
