# Mega-Atlas Crosswalk & Honest Open-Problem Accounting

Per the **Defensible Independent AI Research Playbook v1.3**, every publication must report an explicit, conservative crosswalk against the 1,900-problem historical grand-challenge Mega-Atlas (Millennium Prize, Hilbert, Smale, Erdős, Landau, Open Problem Garden, etc.).

## Summary Tally

- **Historical Mega-Atlas Grand Problems Retired:** **`0 / 1,900`**
- **Active 2026 Frontier Quantum Information Problems Resolved / Substantially Sharpened:** **4 interconnected problems** anchored in live 2026 arXiv literature (`arXiv:2609.13106v2`, `arXiv:2607.07197v1`).

## Detailed Frontier Crosswalk

| Frontier Source | Original Open Question / Benchmark | Resolution in This Work | Residual Open Frontier |
| :--- | :--- | :--- | :--- |
| Sierant (`arXiv:2609.13106v2`, Thm. 3) | Universal all-$N$ gap constant $c_1 \le 4$ bits ($B_{20} \le 16 N_{\mathrm{CB}}$) | **Substantially sharpened:** Proved $B_{20} \le 3 N_{\mathrm{CB}}$ ($c_1 \le \log_2 3 \approx 1.58496$ bits) `[LEAN-6K]` and $K_4 = 5/2$ ($1.32193$ bits) `[EXACT-COMP]`; lower bound $c_1 \ge 1.20109$ bits at $r=175{,}629$. | Sharp value $c_1^* \in [1.20109, 1.32193]$ bits (`[OPEN]`). |
| Sierant (`arXiv:2609.13106v2`, Rank-7 Gap) | Closing the Schmidt rank-7 Fano polytope obstruction beyond 1-hole + 5-plane cuts | **Combinatorially closed + $d=8$ closed:** Certified all 210/210 monomials via `blossom6` + `pair5` (119 rows, 640 denom-12 duals) `[LEAN-6K]`, proved strict cut necessity `[LEAN-6K]`, closed $d=8$ via quasispin CAR `[LEAN-6K]`. | Operator-level `pair5`/`blossom6` bounds for $n \ge 4$ (`[OPEN]`). |
| Sierant (`arXiv:2609.13106v2`, All-$\alpha$ Majorization) | All-Rényi-index Pauli majorization at fixed Schmidt rank | **Closed at $1+1$ qubits (Rank 2) + obstruction proved for $M \ge 2$:** Exact all-16 majorization & discrete Karamata over any `LinOrdField F` `[LEAN-6K]`, plus Finding `H-002` 3-kink concavity counterexample `[LEAN-6K]`. | Multi-block $M \ge 2$ all-$\alpha$ majorization (`[OPEN]`). |
| Knipfer et al. (`arXiv:2607.07197v1`, Table 2 `Max 1`) | Closed-form prime-dimension maximal magic Pareto family beyond $p=3,5$ | **Resolved for ALL primes $p \ge 5$:** Explicit cubic-trace state $|\Psi_{\mathrm{cubic}}(p,\nu)\rangle$ with exact $M_2 = \ln(p^4/(2p^2-1))$ and $S_1 = \log_2 p - (p-1)/p$ `[LEAN-6K]` / `[PAPER-PROOF]`, sharp at $p=3$. | Global optimality over all $\mathbb{C}^p\otimes\mathbb{C}^p$ states & composite $d$ (`[OPEN]`). |
