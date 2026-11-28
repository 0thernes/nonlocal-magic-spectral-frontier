#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate 4 publication-grade vector PDF figures for the AMS-LaTeX white paper."""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "python"))

from nonlocal_magic import n4_rec  # noqa: E402

FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)
MEDIA_DIR = ROOT / "docs" / "media"
MEDIA_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.2,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
})


def fig1_universal_gap_frontier() -> None:
    # Exact diagonal ratio r^4 / N4(r) for r = 1..512 + Jacobsthal & r=175,629 landmarks vs upper bounds
    rs = np.arange(1, 513)
    ratios = np.array([(r**4) / n4_rec(int(r)) for r in rs], dtype=float)
    bits = np.log2(ratios)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 3.8), gridspec_kw={"width_ratios": [1.35, 1.0]})

    ax1.plot(rs, bits, color="#1f4e79", linewidth=1.1, label=r"Diagonal $\log_2(r^4 / N_4(r))$")
    ax1.axhline(math.log2(85 / 37), color="#c0392b", linestyle="--", linewidth=1.1, label=r"Jacobsthal limit $\log_2(85/37) \approx 1.19994$")
    ax1.axhline(math.log2(2.2992), color="#117864", linestyle="-", linewidth=1.2, label=r"Rust v2.0 $K_4 = 2.2992$ ($1.20113$ bits)")
    ax1.axhline(math.log2(7 / 3), color="#7d3c98", linestyle="-.", linewidth=1.3, label=r"Lean 4 v2.0 $K_4 = 7/3$ ($1.22239$ bits)")
    ax1.axhline(math.log2(3.0), color="#95a5a6", linestyle=":", linewidth=1.1, label=r"v1.1 Lean $K_4 = 3$ ($1.58496$ bits)")
    ax1.scatter([43], [math.log2((43**4) / n4_rec(43))], color="#d35400", zorder=5, s=36, label=r"$r=43$ ($1.20071$ bits)")
    ax1.set_xscale("log", base=2)
    ax1.set_xlabel(r"Diagonal rank $r$ ($\log_2$ scale)")
    ax1.set_ylabel(r"Additive gap $c_1(r) = \log_2(r^4 / N_4(r))$ (bits)")
    ax1.set_title("(a) Diagonal Gap Landscape vs. Certified Bounds (v2.0)")
    ax1.set_ylim(-0.05, 1.72)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=7.4)

    # Bar comparison of multiplicative / additive universal constants
    labels = [
        "Sierant\nThm. 3",
        "v1.1 Lean\n$K_4=3$",
        "v2.0 Lean\n$K_4=7/3$",
        "v2.0 Rust\n$2.2992$",
        "Lower bd.\n$r\\approx 1.8\\!\\times\\!10^8$",
    ]
    c1_vals = [4.0, math.log2(3.0), math.log2(7.0 / 3.0), math.log2(2.2992), math.log2((179844069**4) / n4_rec(179844069))]
    colors = ["#7f8c8d", "#9b59b6", "#6c3483", "#117864", "#c0392b"]
    bars = ax2.bar(range(len(labels)), c1_vals, color=colors, width=0.62, edgecolor="#222222", linewidth=0.6)
    for rect, v in zip(bars, c1_vals):
        ax2.text(rect.get_x() + rect.get_width() / 2.0, v + 0.08, f"{v:.4f}", ha="center", va="bottom", fontsize=7.6, fontweight="bold")
    ax2.set_xticks(range(len(labels)))
    ax2.set_xticklabels(labels, fontsize=7.4)
    ax2.set_ylabel(r"Universal additive gap $c_1$ (bits)")
    ax2.set_title(r"(b) All-$N$ Tightening (40.5 $\mu$-bit Residual)")
    ax2.set_ylim(0, 4.55)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_universal_gap_frontier.pdf")
    fig.savefig(MEDIA_DIR / "fig1_universal_gap_frontier.png", dpi=220)
    plt.close(fig)


def fig2_fano7_duals() -> None:
    data = json.loads((ROOT / "data" / "certificates" / "fano7_duals.json").read_text(encoding="utf-8"))
    # Aggregate dual weight mass across the 4 constraint families (0..34 one_hole, 35..55 five_plane, 56..97 blossom6, 98..118 pair5)
    fam_names = ["One-Hole\n(35 rows)", "Five-Plane\n(21 rows)", "Blossom-6\n(42 rows)", "Pair-5\n(21 rows)"]
    fam_counts = [0, 0, 0, 0]
    fam_mass = [0, 0, 0, 0]
    nnz_hist = []
    for cert in data["certs"]:
        nnz_hist.append(len(cert["duals"]))
        for r_idx, w in cert["duals"]:
            if r_idx < 35:
                k = 0
            elif r_idx < 56:
                k = 1
            elif r_idx < 98:
                k = 2
            else:
                k = 3
            fam_counts[k] += 1
            fam_mass[k] += w

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.8, 3.5))
    colors = ["#2c3e50", "#2980b9", "#e67e22", "#c0392b"]
    bars = ax1.bar(fam_names, [m / 12.0 for m in fam_mass], color=colors, edgecolor="#222", linewidth=0.6)
    for b, cnt, mass in zip(bars, fam_counts, fam_mass):
        ax1.text(b.get_x() + b.get_width() / 2.0, mass / 12.0 + 4.0, f"{cnt} uses", ha="center", va="bottom", fontsize=8.0)
    ax1.set_ylabel("Total dual weight sum across 210 monomials")
    ax1.set_title("(a) Active Fano-7 LP Constraint Families")
    ax1.set_ylim(0, max(fam_mass) / 12.0 * 1.18)

    bins = np.arange(0.5, max(nnz_hist) + 1.5, 1.0)
    ax2.hist(nnz_hist, bins=bins, color="#1f618d", edgecolor="#111", alpha=0.88)
    ax2.set_xlabel("Active dual rows per monomial (support size)")
    ax2.set_ylabel("Number of degree-4 monomials (out of 210)")
    ax2.set_title("(b) Sparsity of Denominator-12 Dual Certificates")

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_fano7_duals.pdf")
    plt.close(fig)


def fig3_rank2_lorenz_majorization() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.0, 3.6))

    # Panel (a): Lorenz majorization curves for 1+1 qubits at theta = pi/8 (s^2 = t^2 = 0.5)
    # and random local rotation vs CB majorizer + Finding H-002 M=2 concavity counterexample!
    k = np.arange(0, 17)
    s2, t2 = 0.64, 0.36  # s = 4/5, t = 3/5
    cb = np.array([1.0, 1.0, s2, s2, t2, t2] + [0.0] * 10)
    cb_lorenz = np.concatenate([[0.0], np.cumsum(cb)])

    # Exact 3-4-5 rational rotation from NonVacuity.lean
    rot = np.array([[0.6, -0.8, 0.0], [0.8, 0.6, 0.0], [0.0, 0.0, 1.0]])
    T = rot @ np.diag([1.0, 0.6, -0.6]) @ rot.T
    a = s2 * (rot[:, 0] ** 2)
    b = s2 * (rot[:, 0] ** 2)
    rot_vals = np.sort(np.concatenate([[1.0], a, b, (T * T).ravel()]))[::-1]
    rot_lorenz = np.concatenate([[0.0], np.cumsum(rot_vals)])

    ax1.plot(k, cb_lorenz, "o-", color="#c0392b", linewidth=1.6, markersize=4, label=r"CB majorizer $(1,1,s^2,s^2,t^2,t^2,0^{10})$")
    ax1.plot(k, rot_lorenz, "s--", color="#1f4e79", linewidth=1.4, markersize=3.8, label=r"$3$-$4$-$5$ local rotation ($O_A = O_B \in O(3,\mathbb{Q})$)")
    ax1.set_xlabel(r"Partial-sum index $k \in \{0,\dots,16\}$")
    ax1.set_ylabel(r"Cumulative squared Pauli sum $S_k$")
    ax1.set_title(r"(a) Exact All-16 Pauli Majorization ($s=\frac{4}{5}, t=\frac{3}{5}$)")
    ax1.legend(loc="lower right", frameon=True)

    # Panel (b): Finding H-002 concavity counterexample at M=2, m=0.6
    k6 = np.arange(0, 7)
    cb_h002 = np.array([0.0, 1.0, 2.0, 2.6, 3.2, 3.6, 4.0])
    x_h002 = np.array([0.0, 1.0, 2.0, 2.8, 3.2, 3.6, 4.0])
    ax2.plot(k6, cb_h002, "o-", color="#2c3e50", linewidth=1.6, label=r"CB Lorenz ($M=2, m=0.6$)")
    ax2.plot(k6, x_h002, "^--", color="#d35400", linewidth=1.6, label=r"H-002 witness $(1,1,0.8,0.4,0.4,0.4)$")
    ax2.annotate("k=3 bulge\n2.8 > 2.6", xy=(3, 2.8), xytext=(3.55, 2.25),
                 arrowprops={"arrowstyle": "->", "color": "#c0392b", "lw": 1.2}, fontsize=8.2, color="#c0392b", fontweight="bold")
    ax2.set_xlabel(r"Partial-sum index $k$")
    ax2.set_ylabel(r"Cumulative sum $S_k$")
    ax2.set_title("(b) Finding H-002: 3-Kink Concavity Counterexample")
    ax2.legend(loc="lower right", frameon=True)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_rank2_lorenz_majorization.pdf")
    plt.close(fig)


def fig4_qudit_cubic_pareto() -> None:
    primes = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
    m2_exact = [math.log((p**4) / (2 * p * p - 1)) for p in primes]
    m2_asymp = [2 * math.log(p) - math.log(2.0) for p in primes]
    s1_bits = [math.log2(p) - (p - 1) / p for p in primes]
    s1_max = [math.log2(p) for p in primes]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.0, 3.6))

    ax1.plot(primes, m2_exact, "o-", color="#7d3c98", linewidth=1.5, markersize=4.5, label=r"Prime-power $M_2(\mathbb{F}_q) = \ln\!\left(\frac{q^4}{2q^2-1}\right)$")
    ax1.plot(primes, m2_asymp, "--", color="#7f8c8d", linewidth=1.1, label=r"Asymptotic $2\ln q - \ln 2$")
    ax1.scatter([5], [m2_exact[0]], color="#c0392b", s=55, zorder=6, label=r"$p=5$: Table 2 Max 1 ($\ln\frac{625}{49}$)")
    m2_f25 = math.log((25**4) / (2 * 25 * 25 - 1))
    m2_5x5 = 2.0 * math.log((5**4) / (2 * 5 * 5 - 1))
    ax1.scatter([25], [m2_f25], marker="*", color="#117864", s=110, zorder=7, label=r"$\mathbb{F}_{25}$ ($q=5^2$): $5.745$ vs $5\otimes 5$: $5.092$")
    ax1.scatter([25], [m2_5x5], marker="x", color="#d35400", s=55, zorder=7)
    ax1.annotate(r"$+0.653$ nats", xy=(25, m2_f25), xytext=(28.5, m2_5x5 - 0.12),
                 arrowprops={"arrowstyle": "->", "color": "#117864", "lw": 1.1}, fontsize=7.8, color="#117864", fontweight="bold")
    ax1.set_xlabel(r"Prime-power local dimension $q = p^k$ ($p \geq 5$)")
    ax1.set_ylabel(r"Stabilizer Rényi-2 entropy $M_2$ (nats)")
    ax1.set_title(r"(a) Cubic-Trace Magic & $\mathbb{F}_{25}$ Prime-Power Dominance")
    ax1.legend(loc="lower right", frameon=True, fontsize=7.3)

    ax2.plot(primes, s1_bits, "s-", color="#1e8449", linewidth=1.5, markersize=4.2, label=r"Exact $S_1(|\Psi_{\mathrm{cubic}}\rangle) = \log_2 p - \frac{p-1}{p}$")
    ax2.plot(primes, s1_max, ":", color="#2c3e50", linewidth=1.2, label=r"Maximal entanglement $\log_2 p$")
    ax2.fill_between(primes, s1_bits, s1_max, color="#1e8449", alpha=0.10, label=r"Sub-maximal Pareto deficit $\frac{p-1}{p} \to 1$ bit")
    ax2.set_xlabel(r"Prime local dimension $p \geq 5$")
    ax2.set_ylabel(r"Von Neumann entanglement $S_1$ (bits)")
    ax2.set_title("(b) Exact Entanglement Deficit on the Pareto Frontier")
    ax2.legend(loc="lower right", frameon=True)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig4_qudit_cubic_pareto.pdf")
    plt.close(fig)


def main() -> None:
    fig1_universal_gap_frontier()
    fig2_fano7_duals()
    fig3_rank2_lorenz_majorization()
    fig4_qudit_cubic_pareto()
    print(f"Generated 4 vector PDF figures in {FIG_DIR}")


if __name__ == "__main__":
    main()
