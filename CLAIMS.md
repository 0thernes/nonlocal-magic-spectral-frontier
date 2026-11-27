# Claims Ledger & Epistemic Inventory

Every mathematical, computational, and empirical claim made in this repository and its companion manuscript (`dist/Donahue_2026_nonlocal_magic_spectral_frontier.pdf`) is cataloged below with an explicit epistemic tag and verifiable receipt.

## Epistemic Tag Definitions

- **`[LEAN-6K]`**: Machine-checked in zero-Mathlib Lean 4.35.0 strictly within `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero `native_decide`), audited by `VerifyAxioms.lean`, `leanchecker --fresh`, and all six Lean 4.35.0 paranoid kernels (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`).
- **`[PAPER-PROOF]`**: Standard mathematical deduction bridging formal discrete/ordered-field theorems to complex Hilbert spaces ($\omega_p = e^{2\pi i/p}$, real logarithms).
- **`[EXACT-COMP]`**: Exact integer/rational computation cross-verified bit-for-bit across independent compiled implementations.
- **`[NUMERICAL]`**: Floating-point, dual-number AD, eigenvalue, WASM simulation, or seeded Monte Carlo verification.
- **`[OPEN]`**: Explicitly unresolved question or negative boundary.

## Master Claims Table

| Claim ID | Pillar | Statement Summary | Tag | Verification Artifact |
| :--- | :---: | :--- | :---: | :--- |
| `C-1.1` | I | $B_{20}(r,s) = B_{56}(r,s)$ and zero-loss reduction to $F_4(n; a_0,a_1,a_2,a_3) \le N_{\mathrm{CB}}(n;r,s)$ | `[LEAN-6K]` | `NonlocalMagic.Palomar.p1_ag32_matroid_reduction` |
| `C-1.2` | I | Unconditional all-$N$ bound $B_{20}(r,s) \le 3 N_{\mathrm{CB}}(n;r,s)$ ($c_1 \le \log_2 3 \approx 1.58496$ bits) | `[LEAN-6K]` | `NonlocalMagic.Palomar.p1_universal_gap_c1_le_log2_3` |
| `C-1.3` | I | Unconditional all-$N$ halving $B_{20}(r,s) \le 4 N_{\mathrm{CB}}(n;r,s)$ ($c_1 \le 2$ bits) | `[LEAN-6K]` | `NonlocalMagic.Palomar.p1_universal_gap_c1_le_2bits` |
| `C-1.4` | I | Exact Myhill–Nerode minimal backward automata (`6/12/21/44` states) bisimilar to 256-state spec | `[LEAN-6K]` | `Pillar1_FastAuto.lean` (`F2/F3/F123/F4_fast_eq_*`) |
| `C-1.5` | I | Exact closed-form Jacobsthal recurrences for $E_\oplus(J_k)$ and $N_4(J_k)$ ($\lim = 85/37$) | `[LEAN-6K]` | `NonlocalMagic.Palomar.p1_jacobsthal_closed_forms` |
| `C-1.6` | I | Super-Jacobsthal $r=43$: $N_4(43) = 1{,}487{,}389$, $85 N_4(43) < 37\cdot 43^4$ | `[LEAN-6K]` | `NonlocalMagic.Palomar.p1_super_jacobsthal_r43` |
| `C-1.7` | I | Finding `H-003`: 7-constraint $F_{123}(3,4,7) = 65 \neq 69$, $F_{123}(22,22,22) = 5272$ | `[LEAN-6K]` | `NonlocalMagic.Solution.t1f_h003_exact_f123_separation` |
| `C-1.8` | I | Exact Rust frontier $K_4 = 5/2$ ($c_1 \le 1.32193$ bits, $41{,}522$ leaves) and $r \le 2^{20}$ sweep ($r=175{,}629$) | `[EXACT-COMP]` | `native/rust/`, `results/differential_report.json` |
| `C-1.9` | I | Exact sharp constant $c_1^* \in [1.20109, 1.32193]$ bits | `[OPEN]` | `LIMITATIONS.md` §1 |
| `C-2.1` | II | All 210 Fano-7 degree-4 monomials certified by 119-row denom-12 integer LP duals (640 entries) | `[LEAN-6K]` | `NonlocalMagic.Palomar.p2_fano7_rank7_duality` |
| `C-2.2` | II | Strict necessity of both `pair5` and `blossom6` cuts via explicit half-integer witnesses | `[LEAN-6K]` | `NonlocalMagic.Solution.t2a_pair5_blossom6_strict_necessity` |
| `C-2.3` | II | Exact $d=8$ ($3+3$ qubits) fermionic quasispin CAR closure $\widehat{M} = 2q$ | `[LEAN-6K]` | `NonlocalMagic.Palomar.p2_d8_quasispin_pair5_closure` |
| `C-2.4` | II | $d=8$ explicit $\bigwedge^5 \mathbb{C}^8$ CAR/Plücker verification & $d=16$ randomized probe ($0.027074$) | `[NUMERICAL]` | `native/cpp/quasispin_verifier.cpp`, `results/differential_report.json` |
| `C-2.5` | II | Operator-level `pair5` & `blossom6` bounds for general $n \ge 4$ ($d \ge 16$) | `[OPEN]` | `LIMITATIONS.md` §2 |
| `C-3.1` | III | Two-qubit orthogonal Bloch pair bound $T_{i_1,j_1}^2 + T_{i_2,j_2}^2 \le 1 + t^2$ over any `LinOrdField F` | `[LEAN-6K]` | `NonlocalMagic.Palomar.p3_two_qubit_bloch_pair_bound` |
| `C-3.2` | III | Discrete Karamata convex majorization over any `LinOrdField F` + all-16 Pauli majorization | `[LEAN-6K]` | `NonlocalMagic.Palomar.p3_karamata_convex_majorization`, `t3b_*` |
| `C-3.3` | III | All-Rényi ($\alpha > 1$) minimality of computational basis for $1+1$ Schmidt-rank-2 states | `[PAPER-PROOF]` | Paper Thm. 4.1(3) + `results/preregistered_study.json` (H2) |
| `C-3.4` | III | Finding `H-002`: 3-kink concavity counterexample at $M \ge 2$ (`[5,5,4,2,2,2]`, $14 > 13$ at $k=3$) | `[LEAN-6K]` | `NonlocalMagic.Palomar.p3_h002_concavity_counterexample` |
| `C-3.5` | III | All-$\alpha$ majorization for multi-block $M \ge 2$ rank-2 states | `[OPEN]` | `LIMITATIONS.md` §3 |
| `C-4.1` | IV | Universal cubic-trace Hessian non-degeneracy for all primes $p \ge 5$ and non-squares $\nu$ | `[LEAN-6K]` | `NonlocalMagic.Palomar.p4_cubic_hessian_nondegenerate` |
| `C-4.2` | IV | Exact purity identity $(p^4)^2 + (p^4-p^2)(p^2)^2 = p^6(2p^2-1)$ & Schmidt column orthogonality/purity | `[LEAN-6K]` | `p4_two_qudit_exact_purity`, `p4_cubic_schmidt_*` |
| `C-4.3` | IV | Exact $M_2 = \ln(p^4/(2p^2-1))$ and $S_1 = \log_2 p - (p-1)/p$ matching Table 2 `Max 1` at $p=5$ | `[PAPER-PROOF]` | Paper Thm. 5.2 & Cor. 5.3 + 16-prime exact check (`5 <= p <= 61`) |
| `C-4.4` | IV | Boundary sharpness at $p = 3$ ($3 \mid 6$ annihilates Hessian) | `[LEAN-6K]` | `NonlocalMagic.Solution.t4c_pillar4_boundary_sharpness` |
| `C-4.5` | IV | Global optimality of $|\Psi_{\mathrm{cubic}}(p,\nu)\rangle$ over all $\mathbb{C}^p \otimes \mathbb{C}^p$ states | `[OPEN]` | `LIMITATIONS.md` §4 (supported by H3 500/500 Haar beats at $p=5,7$) |
| `C-5.1` | Audit | Mega-Atlas grand open problems retired: **0 / 1,900** | `[LEAN-6K]` | `docs/mega-atlas-crosswalk.md` |

## What Would Falsify / Refute These Claims

Every claim above is explicitly falsifiable:
1. **Pillar I (`C-1.1`–`C-1.8`):** Finding any $n \in \mathbb{N}$ and $(r,s) \in [1,2^n]^8$ with $B_{20}(r,s) > 3\,N_{\mathrm{CB}}(n;r,s)$ would refute `C-1.2` (and exhibit a soundness bug in six independent Lean 4 kernels); finding any $(r,s)$ with $2\,B_{20}(r,s) > 5\,N_{\mathrm{CB}}(n;r,s)$ would refute our Rust `K4 = 5/2` frontier (`C-1.8`).
2. **Pillar II (`C-2.1`–`C-2.3`):** Finding any non-negative integer vector $p \in \mathbb{Z}_{\ge 0}^{35}$ satisfying all 119 rows $Ap \le qb$ that exceeds the Fano-7 CB monomial value would refute `C-2.1`.
3. **Pillar III (`C-3.1`–`C-3.3`):** Finding any $(O_A, O_B) \in O(3, \mathbb{R})^2$ and $\theta$ whose sorted squared Pauli expectations violate any of the 16 Lorenz partial sums against $(1,1,\max(s^2,t^2)^2,\min(s^2,t^2)^2,0^{10})$ would refute `C-3.1`–`C-3.3`.
4. **Pillar IV (`C-4.1`–`C-4.3`):** Finding any prime $p \ge 5$ and non-square $\nu \bmod p$ whose state $|\Psi_{\mathrm{cubic}}(p,\nu)\rangle$ fails $M_2 = \ln(p^4/(2p^2-1))$ or $S_1 = \log_2 p - (p-1)/p$ would refute `C-4.1`–`C-4.3`.
5. **Formal Trust Boundary:** Any non-standard axiom (`sorryAx`, `Lean.ofReduceBool`, custom `axiom`) appearing in `VerifyAxioms.lean` or any rejection by any of the six Lean 4.35.0 paranoid kernels falsifies the `[LEAN-6K]` badge.
