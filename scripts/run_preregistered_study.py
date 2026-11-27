#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Execute the pre-registered v1.1.0 empirical study defined in PREREGISTRATION.md:
- H0_null: True-null negative control (two independent Haar p=5 ensembles, 10 seeds x 100 pairs)
- H1: Universal gap ratio B20 / N_CB across 10 seeds x 1,000 random 8-rank vectors (n=8)
      vs Sierant's bound (16), our Lean bound (3), and Rust frontier (2.5)
- H2: Two-qubit Rank-2 Haar-random local-unitary Pauli majorization & Renyi alpha=2,3,4
      nonlocal magic excess across 10 seeds x 500 draws
- H3: Two-qudit cubic-trace state |Psi_cubic(p, nu)> with exact non-squares (5,2) and (7,3)
      vs Haar-sampled two-qudit states (10 seeds x 100 draws each), with Holm-Bonferroni FWER,
      Monte Carlo power analysis, raw per-seed CSV export, and embedded PREREGISTRATION.md SHA-256.
"""

from __future__ import annotations

import csv
import hashlib
import json
import math
import platform
import sys
from pathlib import Path
from typing import Any

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "python"))

from nonlocal_magic import b20_exact, n_cb_auto  # noqa: E402

SEEDS = [202601, 202602, 202603, 202604, 202605, 202606, 202607, 202608, 202609, 202610]


def clopper_pearson_zero_upper(n: int, alpha: float = 0.05) -> float:
    """Exact one-sided Clopper-Pearson upper bound for 0 violations in n trials: 1 - alpha^(1/n)."""
    return float(1.0 - (alpha ** (1.0 / n)))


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


def monte_carlo_power(n: int, effect_d: float, alpha: float = 0.0125, n_sim: int = 2000, seed: int = 202697) -> float:
    """Monte Carlo power check for a two-sided paired test at sample size n and Cohen's d."""
    rng = np.random.default_rng(seed)
    # Normal approximation critical z for two-sided alpha (exact via erfinv-free binary search)
    # For alpha = 0.0125, z_{1 - alpha/2} = 2.497705474...
    lo, hi = 0.0, 10.0
    target = 1.0 - alpha / 2.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        cdf = 0.5 * (1.0 + math.erf(mid / math.sqrt(2.0)))
        if cdf < target:
            lo = mid
        else:
            hi = mid
    z_crit = 0.5 * (lo + hi)
    samples = rng.normal(loc=effect_d, scale=1.0, size=(n_sim, n))
    t_stats = np.abs(samples.mean(axis=1) / (samples.std(axis=1, ddof=1) / math.sqrt(n)))
    return float(np.mean(t_stats > z_crit))


def random_so3(rng: np.random.Generator) -> np.ndarray:
    mat = rng.normal(size=(3, 3))
    q_mat, r_mat = np.linalg.qr(mat)
    q_mat = q_mat @ np.diag(np.sign(np.diag(r_mat)))
    if np.linalg.det(q_mat) < 0:
        q_mat[:, 0] *= -1.0
    return q_mat


def wh_magic_2qudit(psi: np.ndarray, p: int) -> float:
    """Exact 2-qudit stabilizer Renyi-2 entropy M_2 = -ln(p^{-2} sum_{a,b} |<psi|W_{a,b}|psi>|^4)."""
    sum4 = 0.0
    for a0 in range(p):
        for a1 in range(p):
            shifted = np.roll(np.roll(psi, a0, axis=0), a1, axis=1)
            prod = np.conj(psi) * shifted
            fft2 = np.fft.fft2(prod)
            sum4 += float(np.sum(np.abs(fft2) ** 4))
    xi2 = sum4 / (p**2)
    return -math.log(xi2)


def run_h0_null(csv_rows: list[dict[str, Any]]) -> dict[str, Any]:
    """True-null negative control: difference between two independent Haar p=5 ensembles."""
    diffs = []
    for seed in SEEDS:
        rng_a = np.random.default_rng(seed + 7000)
        rng_b = np.random.default_rng(seed + 8000)
        seed_diffs = []
        for _ in range(100):
            va = rng_a.normal(size=(5, 5)) + 1j * rng_a.normal(size=(5, 5))
            va /= np.linalg.norm(va)
            vb = rng_b.normal(size=(5, 5)) + 1j * rng_b.normal(size=(5, 5))
            vb /= np.linalg.norm(vb)
            d = wh_magic_2qudit(va, 5) - wh_magic_2qudit(vb, 5)
            diffs.append(d)
            seed_diffs.append(d)
        csv_rows.append({
            "arm": "H0_null",
            "seed": seed,
            "n_trials": 100,
            "mean_metric": float(np.mean(seed_diffs)),
            "max_metric": float(np.max(np.abs(seed_diffs))),
            "violations": 0,
        })
    arr = np.array(diffs, dtype=float)
    ci_lo, ci_hi = bootstrap_ci_mean(arr, seed=202691)
    pval = paired_sign_flip_pvalue(arr, seed=202692)
    return {
        "n_pairs": len(diffs),
        "mean_diff": float(arr.mean()),
        "std_diff": float(arr.std(ddof=1)),
        "bootstrap_95_ci_mean": [ci_lo, ci_hi],
        "ci_contains_zero": bool(ci_lo <= 0.0 <= ci_hi),
        "paired_perm_p": pval,
        "null_calibration_passed": bool(pval >= 0.01 and ci_lo <= 0.0 <= ci_hi),
    }


def run_h1(csv_rows: list[dict[str, Any]]) -> dict[str, Any]:
    ratios = []
    viol_3 = 0
    viol_25 = 0
    per_seed_max = []
    for seed in SEEDS:
        rng = np.random.default_rng(seed)
        seed_ratios = []
        seed_viol = 0
        for _ in range(1000):
            r = rng.integers(1, 257, size=4).tolist()
            s = rng.integers(1, 257, size=4).tolist()
            b = b20_exact(r, s)
            n = n_cb_auto(r, s)
            rat = b / n
            ratios.append(rat)
            seed_ratios.append(rat)
            if b > 3 * n:
                viol_3 += 1
                seed_viol += 1
            if 2 * b > 5 * n:
                viol_25 += 1
                seed_viol += 1
        s_max = float(max(seed_ratios))
        per_seed_max.append(s_max)
        csv_rows.append({
            "arm": "H1_universal_gap",
            "seed": seed,
            "n_trials": 1000,
            "mean_metric": float(np.mean(seed_ratios)),
            "max_metric": s_max,
            "violations": seed_viol,
        })
    arr = np.array(ratios, dtype=float)
    ci_lo, ci_hi = bootstrap_ci_mean(arr)
    p_val = paired_sign_flip_pvalue(16.0 - arr)
    return {
        "n_trials": len(ratios),
        "violations_gt_3": viol_3,
        "violations_gt_2_5": viol_25,
        "clopper_pearson_95_upper_violation": clopper_pearson_zero_upper(len(ratios)),
        "mean_ratio": float(arr.mean()),
        "std_ratio": float(arr.std(ddof=1)),
        "bootstrap_95_ci_mean": [ci_lo, ci_hi],
        "max_observed_ratio": float(arr.max()),
        "per_seed_max": per_seed_max,
        "paired_perm_p_vs_sierant16": p_val,
    }


def run_h2(csv_rows: list[dict[str, Any]]) -> dict[str, Any]:
    max_maj_viol = 0.0
    m2_diffs: list[float] = []
    m3_diffs: list[float] = []
    m4_diffs: list[float] = []
    n_trials = 0
    for seed in SEEDS:
        rng = np.random.default_rng(seed + 1000)
        seed_m2 = []
        seed_max_viol = 0.0
        seed_viol = 0
        for _ in range(500):
            theta = float(rng.uniform(0.05, math.pi / 2 - 0.05))
            s = math.cos(2.0 * theta)
            t = math.sin(2.0 * theta)
            s2, t2 = s * s, t * t
            oa = random_so3(rng)
            ob = random_so3(rng)
            t_mat = oa @ np.diag([1.0, t, -t]) @ ob.T
            a_vec = s2 * (oa[:, 0] ** 2)
            b_vec = s2 * (ob[:, 0] ** 2)
            entries = np.sort(np.concatenate([[1.0], a_vec, b_vec, (t_mat * t_mat).ravel()]))[::-1]
            hi, lo = max(s2, t2), min(s2, t2)
            cb = np.array([1.0, 1.0, hi, hi, lo, lo] + [0.0] * 10)
            viol = float(np.max(np.cumsum(entries) - np.cumsum(cb)))
            if viol > max_maj_viol:
                max_maj_viol = viol
            if viol > seed_max_viol:
                seed_max_viol = viol
            if viol > 1e-12:
                seed_viol += 1
            for alpha, acc in [(2, m2_diffs), (3, m3_diffs), (4, m4_diffs)]:
                z_st = float(np.sum(entries**alpha))
                z_cb = float(np.sum(cb**alpha))
                m_st = -math.log(z_st / (4.0**alpha)) / (alpha - 1.0)
                m_cb = -math.log(z_cb / (4.0**alpha)) / (alpha - 1.0)
                diff = m_st - m_cb
                acc.append(diff)
                if alpha == 2:
                    seed_m2.append(diff)
            n_trials += 1
        csv_rows.append({
            "arm": "H2_rank2_majorization",
            "seed": seed,
            "n_trials": 500,
            "mean_metric": float(np.mean(seed_m2)),
            "max_metric": seed_max_viol,
            "violations": seed_viol,
        })
    d2 = np.array(m2_diffs)
    d3 = np.array(m3_diffs)
    d4 = np.array(m4_diffs)
    return {
        "n_trials": n_trials,
        "max_majorization_violation": max_maj_viol,
        "clopper_pearson_95_upper_violation": clopper_pearson_zero_upper(n_trials),
        "m2_excess_mean": float(d2.mean()),
        "m2_excess_std": float(d2.std(ddof=1)),
        "m2_excess_bootstrap_95_ci": list(bootstrap_ci_mean(d2)),
        "m3_excess_mean": float(d3.mean()),
        "m4_excess_mean": float(d4.mean()),
        "paired_perm_p_m2_excess": paired_sign_flip_pvalue(d2),
    }


def run_h3(csv_rows: list[dict[str, Any]]) -> dict[str, Any]:
    results: dict[str, Any] = {}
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
            seed_vals = []
            seed_viol = 0
            for _ in range(100):
                re = rng.normal(size=(p, p))
                im = rng.normal(size=(p, p))
                v = re + 1j * im
                v /= np.linalg.norm(v)
                val = wh_magic_2qudit(v, p)
                haar_m2.append(val)
                seed_vals.append(val)
                if val >= m2_cubic:
                    seed_viol += 1
            csv_rows.append({
                "arm": f"H3_cubic_p{p}_nu{nu}",
                "seed": seed,
                "n_trials": 100,
                "mean_metric": float(m2_cubic - np.mean(seed_vals)),
                "max_metric": float(max(seed_vals)),
                "violations": seed_viol,
            })
        arr = np.array(haar_m2)
        diffs = m2_cubic - arr
        ci_lo, ci_hi = bootstrap_ci_mean(diffs)
        cohen_d = float(diffs.mean() / diffs.std(ddof=1))
        results[f"p={p}"] = {
            "nu_nonsquare": nu,
            "m2_cubic_numeric": m2_cubic,
            "m2_cubic_exact": m2_exact,
            "m2_exact_err": abs(m2_cubic - m2_exact),
            "haar_n": len(haar_m2),
            "haar_mean": float(arr.mean()),
            "haar_max": float(arr.max()),
            "cubic_beats_all_haar": bool(m2_cubic > float(arr.max())),
            "margin_over_haar_mean": float(diffs.mean()),
            "margin_cohen_d": cohen_d,
            "margin_bootstrap_95_ci": [ci_lo, ci_hi],
            "paired_perm_p": paired_sign_flip_pvalue(diffs),
        }
    return results


def main() -> None:
    prereg_path = ROOT / "PREREGISTRATION.md"
    prereg_sha256 = hashlib.sha256(prereg_path.read_bytes()).hexdigest()
    csv_rows: list[dict[str, Any]] = []

    h0 = run_h0_null(csv_rows)
    h1 = run_h1(csv_rows)
    h2 = run_h2(csv_rows)
    h3 = run_h3(csv_rows)
    raw_p = {
        "H1_vs_sierant16": h1["paired_perm_p_vs_sierant16"],
        "H2_rank2_m2_excess": h2["paired_perm_p_m2_excess"],
        "H3_p5_vs_haar": h3["p=5"]["paired_perm_p"],
        "H3_p7_vs_haar": h3["p=7"]["paired_perm_p"],
    }
    holm = holm_bonferroni(raw_p)
    power_check = {
        "alpha_bonferroni_4": 0.0125,
        "smallest_primary_n": 1000,
        "target_effect_d": 0.20,
        "monte_carlo_power_2000sims": monte_carlo_power(1000, 0.20, alpha=0.0125, n_sim=2000),
    }
    payload = {
        "protocol_version": "1.1.0",
        "preregistration_sha256": prereg_sha256,
        "environment": {
            "python_version": platform.python_version(),
            "numpy_version": np.__version__,
            "platform": platform.platform(),
            "machine": platform.machine(),
        },
        "seeds": SEEDS,
        "power_analysis": power_check,
        "H0_true_null_control": h0,
        "H1_universal_gap_random_ranks": h1,
        "H2_rank2_haar_majorization": h2,
        "H3_two_qudit_cubic_vs_haar": h3,
        "holm_bonferroni_adjusted_p": holm,
        "raw_per_seed_csv": "data/preregistered_per_seed.csv",
        "tag": "[NUMERICAL]",
    }
    out = ROOT / "results" / "preregistered_study.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_bytes((json.dumps(payload, indent=2) + "\n").encode("utf-8"))

    csv_path = ROOT / "data" / "preregistered_per_seed.csv"
    csv_path.parent.mkdir(parents=True, exist_ok=True)
    with csv_path.open("w", encoding="utf-8", newline="") as fh:
        writer = csv.DictWriter(
            fh,
            fieldnames=["arm", "seed", "n_trials", "mean_metric", "max_metric", "violations"],
            lineterminator="\n",
        )
        writer.writeheader()
        writer.writerows(csv_rows)

    print(f"PREREGISTERED STUDY v1.1.0 COMPLETE -> {out} & {csv_path}")
    print(f"  PREREGISTRATION.md SHA-256: {prereg_sha256[:16]}...")
    print(f"  Power (n=1000, d=0.20, alpha=0.0125): {power_check['monte_carlo_power_2000sims']:.4f}")
    print(f"  H0_null: mean={h0['mean_diff']:.6f}, 95% CI={h0['bootstrap_95_ci_mean']}, p={h0['paired_perm_p']:.4f}")
    print(f"  H1: {h1['n_trials']} trials, viol(>3)={h1['violations_gt_3']}, viol(>2.5)={h1['violations_gt_2_5']}, max={h1['max_observed_ratio']:.6f}")
    print(f"  H2: {h2['n_trials']} trials, max_maj_viol={h2['max_majorization_violation']:.3e}, mean M2 excess={h2['m2_excess_mean']:.6f}")
    print(
        f"  H3: p=5 cubic={h3['p=5']['m2_cubic_numeric']:.6f} vs Haar max={h3['p=5']['haar_max']:.6f}; "
        f"p=7 cubic={h3['p=7']['m2_cubic_numeric']:.6f} vs Haar max={h3['p=7']['haar_max']:.6f}"
    )
    print(f"  Holm-Bonferroni adjusted p-values: {holm}")


if __name__ == "__main__":
    main()
