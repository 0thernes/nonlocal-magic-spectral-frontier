# Nonlocal Magic Spectral Frontier

**Spectral Geometry of Nonlocal Stabilizer Entropy and Two-Qudit Magic: Machine-Checked All-$N$ Bounds, Fano-7 Duality, Rank-2 Majorization, and Cubic-Trace Pareto Frontiers**

[![Lean 4.35.0 Six-Kernel](https://img.shields.io/badge/Lean_4.35.0-6--Kernel_Paranoid_PASS-1b5e20?style=flat-square)](results/six_kernel_audit.txt)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Choice%20%7C%20Quot.sound-1b5e20?style=flat-square)](results/lean_axioms.txt)
[![Nine-Engine Parity](https://img.shields.io/badge/Differential_Parity-9%2F9_Engines_Bit--for--Bit-0d47a1?style=flat-square)](results/differential_report.json)
[![Paper PDF](https://img.shields.io/badge/Paper-AMS--LaTeX_0.00pt_Overfulls-4a148c?style=flat-square)](dist/Donahue_2026_nonlocal_magic_spectral_frontier.pdf)
[![License](https://img.shields.io/badge/License-Apache--2.0_%7C_CC--BY--4.0_%7C_MIT-374151?style=flat-square)](LICENSE)

- **Author:** Alexander S. Donahue (`Independent Researcher, Spokane, WA, USA`) — ORCID [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648)
- **Interactive Observatory & Blueprint:** [`https://0thernes.github.io/nonlocal-magic-spectral-frontier/`](https://0thernes.github.io/nonlocal-magic-spectral-frontier/)
- **White Paper (Frozen PDF):** [`dist/Donahue_2026_nonlocal_magic_spectral_frontier.pdf`](dist/Donahue_2026_nonlocal_magic_spectral_frontier.pdf) (13 pages, clean-room arXiv tarball [`dist/arxiv_submission.tar.gz`](dist/arxiv_submission.tar.gz))
- **Anchor Literature (2026 arXiv):** Piotr Sierant, *Spectral geometry of nonlocal stabilizer entropy* ([arXiv:2609.13106](https://arxiv.org/abs/2609.13106)); Marco Knipfer, Alexander Roman, Katia Matcheva, and Konstantin T. Matchev, *Analytical Landscape of Maximal Magic for Two-Qutrit States and Beyond* ([arXiv:2607.07197](https://arxiv.org/abs/2607.07197)).

---

## Headline Four-Pillar Breakthroughs

| Pillar | Breakthrough Result | Epistemic Tag | Formal / Computational Receipt |
| :--- | :--- | :--- | :--- |
| **I — All-$N$ Universal Gap** | Shatters Sierant Theorem 3 ($c_1 \le 4$ bits / $16\times$) unconditionally for ALL $n \in \mathbb{N}$: **`B20(r, s) ≤ 3 · N_CB(n; r, s)`** $\implies$ **`c₁ ≤ log₂ 3 ≈ 1.58496` bits** ($60.4\%$ additive / $5.33\times$ multiplicative reduction) via zero-loss `AG(3,2)` 56-basis matroid elimination, Myhill–Nerode minimal backward automata (`6 / 12 / 21 / 44` states, $370\times$ kernel speedup), and asymmetric-$D$ half-open dyadic trees (`60 / 212 / 1,084 / 2,769` leaves). | `[LEAN-6K]` | [`Pillar1_UniversalGap.lean`](lean/NonlocalMagic/Pillar1_UniversalGap.lean), [`PalomarSolution.lean`](lean/PalomarSolution.lean) |
| **I — Exact Frontier & Barrier** | Zero-dependency Rust verifier sharpens all-$N$ upper bound to **`K4 = 5/2`** (**`c₁ ≤ log₂(5/2) ≈ 1.32193` bits**, $41{,}522$ leaves). Exact closed-form Jacobsthal barrier `85/37` (`1.19994` bits) + super-Jacobsthal `r = 43` (`N4 = 1,487,389`) in Lean 4; exhaustive $r \le 2^{20}$ sweep finds maximizer **`r = 175,629`** (`N4 = 413,828,458,373,169,667,113`, **`c₁ ≥ 1.20109` bits**), bracketing $c_1^*$ to within $0.12084$ bits. | `[EXACT-COMP]` / `[LEAN-6K]` | [`native/rust/`](native/rust/), [`Pillar1_Theory.lean`](lean/NonlocalMagic/Pillar1_Theory.lean) |
| **II — Schmidt Rank-7 Fano Gap** | Certifies **all 210/210** degree-4 monomials of the 119-row Fano-7 polytope LP with exact denominator-12 integer duals (`640` non-zero entries), proves strict necessity of both `pair5` and `blossom6` cuts via explicit half-integer witnesses, and closes the $d = 8$ ($3+3$ qubits) fermionic quasispin CAR bound (`mHat = 2q`). Operator lift for $n \ge 4$ explicitly isolated as open. | `[LEAN-6K]` / `[OPEN]` | [`Pillar2_Rank7Fano.lean`](lean/NonlocalMagic/Pillar2_Rank7Fano.lean), [`native/cpp/`](native/cpp/) |
| **III — Rank-2 All-$\alpha$ Majorization** | Proves exact all-16 Pauli majorization and discrete Karamata convex majorization for arbitrary $1+1$ qubit Schmidt-rank-2 states over **any linearly ordered field $F$** ($O_A, O_B \in O(3, F)$), establishing computational-basis minimality for all Rényi indices $\alpha > 1$. Formalizes **Finding `H-002`**: an explicit 3-kink concavity counterexample (`[5,5,4,2,2,2]`, $14 > 13$ at $k=3$) obstructing naive $M \ge 2$ proofs. | `[LEAN-6K]` / `[OPEN]` | [`Pillar3_Rank2Majorization.lean`](lean/NonlocalMagic/Pillar3_Rank2Majorization.lean), [`AdversarialTests.lean`](lean/NonlocalMagic/AdversarialTests.lean) |
| **IV — Two-Qudit Cubic-Trace MUBs** | Constructs $|\Psi_{\mathrm{cubic}}(p,\nu)\rangle = \frac{1}{p}\sum_{x_0,x_1\in\mathbb{F}_p} \omega_p^{x_0^3 + 3\nu x_0 x_1^2}|x_0,x_1\rangle$ for **every prime $p \ge 5$** and quadratic non-residue $\nu$, proving universal Hessian non-degeneracy, exact stabilizer entropy $M_2 = \ln(p^4/(2p^2-1))$, exact Schmidt spectrum $((2/p)^{(p-1)/2}, 1/p, 0^{(p-1)/2})$, and $S_1 = \log_2 p - (p-1)/p$, recovering Knipfer et al. Table 2 `Max 1` at $p=5$ and proving sharpness at $p=3$. | `[LEAN-6K]` / `[PAPER-PROOF]` | [`Pillar4_QuditCubicMUB.lean`](lean/NonlocalMagic/Pillar4_QuditCubicMUB.lean) |

> **Honest Scope & Mega-Atlas Disclosure:** This work retires **0 / 1,900** historical grand problems in the Millennium/Erdős/Hilbert Mega-Atlas (see [`docs/mega-atlas-crosswalk.md`](docs/mega-atlas-crosswalk.md)). Every result above resolves or sharpens active 2026 research problems with full epistemic tagging ([`CLAIMS.md`](CLAIMS.md), [`LIMITATIONS.md`](LIMITATIONS.md)).

---

## Six-Kernel Lean 4.35.0 Verification & Nine-Engine Parity

1. **Zero-Mathlib Lean 4.35.0 (`lean/`):** 38/38 exported theorems (`Solution.lean`: 18, `PalomarSolution.lean`: 14, `NonVacuity.lean`: 6) compile cleanly under `lake build --wfail` with zero `sorry`, zero `admit`, zero `native_decide`, and axioms strictly within `[propext, Classical.choice, Quot.sound]` ([`results/lean_axioms.txt`](results/lean_axioms.txt)).
2. **All Six Kernels Accepted (`results/six_kernel_audit.txt`):** `lake comparator --config comparator.json --paranoid` passed **Lean default**, **Lean paranoid**, **`lean4lean`** (3,927 decls), **`nanoda`**, **`con-leche`** (3,930 decls `--verified`), and **`con-ron`** (3,930 decls `--verified`).
3. **Nine-Engine Differential Verification (`results/differential_report.json`):** Bit-for-bit integer/rational parity and machine-precision numerical agreement across:
   - **Python Exact Oracle + 80-digit `mpmath`** (`python/nonlocal_magic/`)
   - **Rust 1.94 zero-dependency engine** (`native/rust/`)
   - **ISO C11 (`-Wall -Wextra -Wpedantic -Wconversion -Werror`) + 10k fuzz harness** (`native/c/`)
   - **x86-64 NASM Assembly in-place WHT** (`native/asm/wht_xor_win64.asm`, `wht_xor_sysv.asm`)
   - **Zig 0.17.0 `u128` verifier** (`native/zig/`)
   - **C++20 Quasispin & Plücker engine** (`native/cpp/`)
   - **Eshkol Dual-Number Automatic Differentiation** (`eshkol/src/*.esk`)
   - **Pinned QGTL + QRNG (MIT)** (`quantum/qgtl_qrng_driver.c`, `third_party/`)
   - **Pinned Moonlab 1.2.1 WASM (MIT)** (`quantum/moonlab_pauli_check.mjs`, `third_party/`)

---

## Quickstart

```bash
# 1. Run 30-second Python quickstart demo across all 4 pillars
python examples/quickstart_demo.py

# 2. Run the full Build Standard test suite (B05–B21: 16/16 passing)
pytest -v tests/test_all.py

# 3. Verify Lean 4.35.0 proofs, axioms, and leanchecker (zero Mathlib!)
cd lean && lake build --wfail && lake env lean VerifyAxioms.lean && lake env leanchecker --fresh PalomarSolution
```

See [`REPLICATION.md`](REPLICATION.md) for full reproduction of all 9 engines, the pre-registered empirical study (`PREREGISTRATION.md`), Tectonic PDF compilation, clean-room arXiv tarball testing, and RFC 3161 / OpenTimestamps cryptographic verification.

---

## Usage Examples

```python
from nonlocal_magic import b20_exact, n_cb_auto, n4_rec, verify_pillar4_prime_exact

# Pillar I: exact affine-rank bound vs computational-basis count
r, s = [13, 19, 23, 29], [17, 21, 27, 31]
assert b20_exact(r, s) == 96577 and n_cb_auto(r, s) == 71227
assert n4_rec(175629) == 413828458373169667113

# Pillar IV: exact cubic-trace verification for any prime p >= 5
verify_pillar4_prime_exact(5, 2)   # Knipfer et al. Table 2 Max 1
verify_pillar4_prime_exact(61, 2)  # Prime p = 61 generalization
```

Additional runnable walkthroughs live in [`examples/quickstart_demo.py`](examples/quickstart_demo.py).

## Maintenance Status

**Status:** Active (`v1.0.0`, published 2026-11-27).

## Documentation & Audit Index

- [`INDEX.md`](INDEX.md) — Complete file-by-file repository index and Table of Contents
- [`CLAIMS.md`](CLAIMS.md) · [`LIMITATIONS.md`](LIMITATIONS.md) · [`DEVIATIONS.md`](DEVIATIONS.md) · [`ERRATA.md`](ERRATA.md)
- [`HARDENING_LOG.md`](HARDENING_LOG.md) · [`docs/reviews/`](docs/reviews/) — Three full hardening cycles across all 10 finding classes (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`)
- [`docs/statement-fidelity.md`](docs/statement-fidelity.md) · [`docs/architecture.md`](docs/architecture.md) · [`docs/verification.md`](docs/verification.md) · [`docs/run-log.md`](docs/run-log.md)
- [`CITATION.cff`](CITATION.cff) · [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) · [`SECURITY.md`](SECURITY.md)

## Licensing

- **Code, Lean proofs, scripts, native engines:** [Apache-2.0](LICENSE)
- **White paper, figures, documentation, datasets:** [CC-BY-4.0](LICENSE-DOCS)
- **Pinned upstream quantum libraries (`third_party/`):** MIT (full attributions in [`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md))
