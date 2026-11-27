# Glossary

- **$\mathrm{AG}(3,2)$**: The 3-dimensional affine geometry over the binary field $\mathbb{F}_2$ ($8$ points, $14$ affine 2-planes, $56$ affine bases).
- **$B_{20}(r,s)$ / $B_{56}(r,s)$**: Sierant's 20-term affine-rank upper bound functional and its 56-basis matroid generalization; proved identically equal in Theorem 2.2 (`Pillar1_Matroid.lean`).
- **Blossom-6 / Pair-5 Inequalities**: The 42 and 21 new valid LP inequalities introduced in Pillar II to close the 210-monomial Fano-7 rank-7 combinatorial polytope.
- **CAR (Canonical Anticommutation Relations)**: Fermionic creation/annihilation anticommutation algebra used in Pillar II to close the `pair5` operator bound identically at $d = 8$ ($\bigwedge^5 \mathbb{C}^8$).
- **Cubic-Trace State $|\Psi_{\mathrm{cubic}}(p,\nu)\rangle$**: The two-qudit pure state with phase $x_0^3 + 3\nu x_0 x_1^2 \pmod p$ for prime $p \ge 5$ and quadratic non-residue $\nu$ (Pillar IV).
- **Karamata Majorization**: Convex inequality $\sum \varphi(x_i) \le \sum \varphi(y_i)$ whenever $x \prec y$ and $\varphi$ is convex; proved over any linearly ordered field in Pillar III.
- **Myhill–Nerode Minimal Backward Automaton**: Exact state-minimized bit-recursion automaton for $F_2$ (6 states), $F_3$ (12 states), $F_{123}$ (21 states), and $F_4$ (44 states), achieving a $370\times$ Lean 4 kernel verification speedup.
- **$N_{\mathrm{CB}}(n;r,s)$**: Computational-basis stabilizer quadruple multiplicity functional on $[0, 2^n)^4$.
- **Nonlocal Stabilizer Entropy $M_\alpha^{\mathrm{NL}}(\ket{\psi})$**: Minimum stabilizer Rényi-$\alpha$ entropy over all local unitaries $U_A \otimes U_B$.
- **Palomar Comparator**: Lean 4.35.0's `lake comparator` challenge/solution judging tool enforcing exact statement fidelity and multi-kernel replay.
- **Super-Collapse**: Bit-decoupling tail reduction invoked when consecutive rank bounds satisfy $a_{i+1} \ge 2^{D_i} a_i$, collapsing 4-variable bounds inductively to lower dimensions.
