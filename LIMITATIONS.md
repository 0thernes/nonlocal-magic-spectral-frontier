<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Limitations, Scope Boundaries, and Threats to Validity

We explicitly separate what is machine-checked, what is exact computation, what is numerical evidence, and what remains open.

## 1. Pillar I: Gap Between Lean 4 ($K_4 = 3$) and Rust Frontier ($K_4 = 5/2$)
- Our zero-Mathlib Lean 4.35.0 theorem `thm_universal_gap_c1_le_log2_3` proves unconditionally for all $n \in \mathbb{N}$ that $B_{20} \le 3 N_{\mathrm{CB}}$ ($c_1 \le \log_2 3 \approx 1.58496$ bits) via 2,769 leaves.
- The sharper all-$N$ bound $B_{20} \le \frac{5}{2} N_{\mathrm{CB}}$ ($c_1 \le \log_2(5/2) \approx 1.32193$ bits, 41,522 leaves) is certified by our zero-dependency Rust `u128` verifier (`[EXACT-COMP]`), not inside the Lean 4 kernel (exporting 41,522 leaves into Lean would enlarge `.olean` artifacts by $15\times$ without adding conceptual novelty).
- Determining the exact sharp supremum $c_1^* \in [1.20109, 1.32193]$ bits (and whether it is attained along the diagonal $a_0=a_1=a_2=a_3$) remains **`[OPEN]`**.

## 2. Pillar II: Rank-7 Fano Operator Bound for $n \ge 4$ ($d \ge 16$)
- Theorem `p2_fano7_rank7_duality` closes the entire 210-monomial combinatorial LP polytope, and `p2_d8_quasispin_pair5_closure` closes the `pair5` operator bound identically at $d = 8$ ($3+3$ qubits) because $(8-2)/2 - 5 = -2$.
- For $n \ge 4$ ($d \ge 16$), $(d-2)/2 - 5 > 0$, so the $\bigwedge^5 \mathbb{C}^d$ quasispin cancellation does not directly force $\widehat{M} \le 2q$. Proving operator-level `pair5` and `blossom6` inequalities on arbitrary $n \ge 4$ rank-7 quantum states remains **`[OPEN]`**.

## 3. Pillar III: Multi-Block Rank-2 Majorization ($M \ge 2$)
- Theorem `t3b_two_qubit_all_16_and_h002` establishes exact all-16 Pauli majorization and discrete Karamata majorization for arbitrary $1+1$ qubit ($M = 1$) Schmidt-rank-2 states over any linearly ordered field.
- Finding `H-002` (`p3_h002_concavity_counterexample`) proves rigorously that a naive 3-kink concavity envelope cannot generalize this argument to $M \ge 2$ blocks. Establishing all-$\alpha$ majorization for $M \ge 2$ remains **`[OPEN]`**.

## 4. Pillar IV: Global Optimality & Composite Dimensions
- Our cubic-trace family $|\Psi_{\mathrm{cubic}}(p,\nu)\rangle$ is formally proved for all primes $p \ge 5$ (and shown sharp at $p=3$).
- While pre-registered study `H3` shows $|\Psi_{\mathrm{cubic}}(p,\nu)\rangle$ strictly outperforms 1,000/1,000 Haar-random states at $p=5$ and $p=7$, proving global optimality over the entire complex projective manifold $\mathbb{C}P^{p^2-1}$ for general primes $p \ge 5$, or constructing analogous closed-form families for composite local dimensions $d$, remains **`[OPEN]`**.

## 5. Zero-Mathlib Bridge to Complex Analysis
- By deliberate design (maximizing six-kernel compatibility and minimizing trusted code base), our Lean 4.35.0 development imports **zero Mathlib**. All combinatorial inequalities, ordered-field orthogonality/Karamata theorems, and modular-arithmetic Hessian/Schmidt identities are proved directly in Lean 4 core.
- The final physical translation from discrete integer/modular identities to complex roots of unity $\omega_p = e^{2\pi i/p}$ and real logarithms is explicitly tagged `[PAPER-PROOF]` and cross-checked numerically to $\le 10^{-15}$ by Python/80-digit `mpmath`, brute-force `reference/naive_oracle.py`, Eshkol AD, QGTL, and Moonlab WASM.

## 6. Local Windows vs. Linux Sandboxing for `lake comparator` & CBMC
- On Windows, `bwrap` (bubblewrap) and native `cbmc` packages are unavailable, so local verification uses `lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox` (running all six independent kernels on all exported declarations) and compiles `cbmc_harness.c` as a strict ISO C11 executable smoke test.
- Full bubblewrap-sandboxed six-kernel execution (`lake check --paranoid` and `lake comparator --config comparator.json --paranoid` WITHOUT `--inadvisably-no-sandbox`) and full symbolic `cbmc` verification execute live in GitHub Actions on `ubuntu-latest` CI.
