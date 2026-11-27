<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# ADR 0002: 7-Language Differential Verification & Pinned Quantum Stack

- **Status:** Accepted (2026-11-26)
- **Author:** Alexander Stephen Donahue

## Context
Independent verification of both discrete combinatorial certificates (256-state bit-automaton, adaptive branch-and-bound, Jacobsthal recurrences, Fano-7 integer duals, finite-field cubic Gauss sums) and continuous quantum-information observables (Pauli spectra, exterior-algebra $\widehat{M}^{(5)}$ eigenvalues, Fubini–Study QGT metric) benefits from diverse, non-shared implementations with strict safety boundaries.

## Decision
Assign each language a genuine, non-overlapping scientific role and cross-check every shared mathematical invariant differentially:
1. **Lean 4.35.0 (`lean/`):** Kernel-checked universal theorems (`[LEAN-6K]`).
2. **Rust 1.94.1 (`native/rust/`, `#![forbid(unsafe_code)]`):** High-speed exhaustive Jacobsthal/diagonal sweeps ($r < 2^{24}$), exact zero-hole branch-and-bound certifier down to $K = 5/2$ (`1.322` bits), and exact finite-field $\mathbb{F}_{p^2}$ cubic verifier (`[EXACT-COMP]`).
3. **ISO C11 (`native/c/`, `-Werror -Wconversion`, ASan/UBSan + 100k fuzz):** Low-level bit-automaton, FWHT, Fano-7 integer dual verifier, and exact C ABI oracle (`[EXACT-COMP]`).
4. **x86-64 NASM Assembly (`native/asm/`, Win64 & SysV ABIs):** Hand-written Walsh–Hadamard butterfly & XOR-quadruple inner kernels verified bit-for-bit against C11/Rust/Python (`[EXACT-COMP]`).
5. **Zig 0.17.0 (`native/zig/`):** Zero-dependency big-integer/rational Fano-7 and Jacobsthal verifier (`[EXACT-COMP]`).
6. **C++20 (`native/cpp/`):** Exterior-algebra $\Pi_{\mathrm{F}}$ / $\widehat{M}^{(5)}$ quasispin identity & Plücker–Pfaffian verifier (`[NUMERICAL]`).
7. **Eshkol (`eshkol/`) + Pinned Moonlab/QGTL/QRNG (`quantum/`, `third_party/`):** Dual-number automatic differentiation on the Schmidt/magic manifold and pure-state Pauli/QGT simulation (`[NUMERICAL]`).
8. **Python (`python/`, `tests/`):** Exact `fractions.Fraction` + 80-digit `mpmath` reference oracle, differential harness, mutation suite, and pre-registered statistical analysis.

## Consequences
Any bug in any single compiler, ABI, or arithmetic representation is immediately exposed by cross-language differential tests (`scripts/run_differential.py`).
