<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Roadmap

## v1.0.0 (Current Release — November 2026)
- **Pillar I:** Zero-Mathlib Lean 4.35.0 6-kernel proof of the universal additive gap reduction $c_1 \le 2.000$ bits (and $c_1 \le \log_2 3 \approx 1.585$ bits) via exact $\mathrm{AG}(3,2)$ 56-basis matroid elimination, 256-state $O(\log M)$ bit-automaton, and zero-hole dyadic branch-and-bound, paired with exact closed-form Jacobsthal floor $85/37$ ($\log_2(85/37) \approx 1.19994$ bits) and exact native certification down to $K = 5/2$ ($c_1 \le 1.322$ bits).
- **Pillar II:** Exact 210/210 Fano-7 LP duality, strict necessity witnesses, exact $d=8$ fermionic quasispin closure unconditionally proving rank-7 CB optimality on $3+3$ qubits, and all-$n \ge 4$ reduction to the Pair-5-Blossom bound.
- **Pillar III:** Exact two-qubit all-Rényi-index Pauli majorization + all-$N$ rank-2 3-kink reduction.
- **Pillar IV:** Exact all-prime ($p \ge 5$) finite-field cubic-trace lower bound $\ln(p^4/(2p^2-1))$ and exact analytical Schmidt spectrum generalizing `Max 1` of `arXiv:2607.07197v1`.
- Multi-language native & quantum stack (C11, C++20, x86-64 NASM, Zig 0.17.0, Rust 1.94.1, Eshkol AD, Moonlab/QGTL/QRNG, Python), AMS-LaTeX white paper, interactive Blueprint & Observatory site, cryptographic timestamps, and `0thernes-research-archive` registration.

## Planned Future Work (Open Research Directions)
- **v1.1.0:** Close the remaining all-$n \ge 4$ operator proof of the Pair-5-Blossom bound $\widehat{M}^{(5)} \preceq 2q\mathbb{1}_{\Lambda^5 R}$ to upgrade Pillar II from unconditional $3+3$-qubit + conditional all-$n$ to unconditional all-$n$ rank-7 CB optimality.
- **v1.2.0:** Prove the all-$N$ rank-2 Kink-2 inequality $\max_{|S|=D} \sum_S c_P^2 \le \frac{D}{2}(1 + \max(s^2, t^2))$ analytically to close all-$\alpha$ rank-2 majorization for arbitrary $n_A + n_B$ qubits.
- **v1.3.0:** Investigate upper-bound counterparts for the two-qudit maximal magic conjecture (`arXiv:2607.07197v1`) for $p \ge 5$ and tighter universal constants below the $85/37$ 20-bound floor via Schur–Weyl sector inequalities.
- **Palomar & Scholarly Deposits:** Submit `lean/formalization.yaml` to Palomar Registry upon public submission opening and deposit frozen v1.0.0 PDF/tarball with persistent archival identifiers (never fabricated in advance).
