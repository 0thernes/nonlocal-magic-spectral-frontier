# System & Mathematical Architecture

## Unified Four-Pillar Mathematical Graph

```mermaid
flowchart TD
    Basic["lean/NonlocalMagic/Basic.lean (Zero Mathlib)"]
    P1T["Pillar1_Theory.lean (Jacobsthal + Super-Collapse)"]
    P1M["Pillar1_Matroid.lean (AG(3,2) 56-Basis Elimination)"]
    P1A["Pillar1_Auto.lean + Pillar1_FastAuto.lean (6/12/21/44-State Minimal Automata)"]
    P1C["CertF2 / CertF3 / CertF123 / CertF4_K3_Part1 & 2 (2,769 Leaves)"]
    P1U["Pillar1_UniversalGap.lean (B20 <= 3 N_CB, c1 <= log2 3)"]
    P2["Pillar2_Rank7Fano.lean (210 Denom-12 Duals + d=8 Quasispin CAR)"]
    P3["Pillar3_Rank2Majorization.lean (O(3,F) Bloch Pair + Karamata)"]
    P4["Pillar4_QuditCubicMUB.lean (Hessian + Purity + Schmidt Spectrum)"]
    SOL["Solution.lean (18 Theorems) + NonVacuity.lean (6) + AdversarialTests.lean"]
    PAL["PalomarChallenge.lean <-> PalomarSolution.lean (14 Theorems, 6 Kernels)"]

    Basic --> P1T --> P1A --> P1C --> P1U --> SOL
    Basic --> P1M --> P1U
    Basic --> P2 --> SOL
    Basic --> P3 --> SOL
    Basic --> P4 --> SOL
    SOL --> PAL
```

## Multi-Language Verification Stack

| Layer | Directory | Role | Determinism / Precision |
| :--- | :--- | :--- | :--- |
| Formal Kernel Proof | `lean/` | Zero-Mathlib Lean 4.35.0 + 6-kernel Palomar Comparator | Mathematical certainty (`[propext, Classical.choice, Quot.sound]`) |
| Exact Frontier Engine | `native/rust/` | Zero-dep `u128` $K_4=5/2$ tree (41,522 leaves) + $2^{20}$ sweep | Exact integer arithmetic (`u128`) |
| Systems Verifier + Fuzz | `native/c/` | Strict ISO C11 (`-Werror`) + 10k/100k fuzz + ASan/UBSan | Exact integer arithmetic (`uint64_t`/`__uint128_t`) |
| Assembly Kernel | `native/asm/` | Hand-written x86-64 NASM in-place WHT (Win64 + SysV ELF64) | Exact 64-bit integer WHT |
| Compile-Safe Verifier | `native/zig/` | Zig 0.17.0 `u128` independent parity across Pillars I & IV | Exact `u128` integer arithmetic |
| Fermionic Quasispin | `native/cpp/` | C++20 $\bigwedge^5 \mathbb{C}^8$ CAR/Plücker verifier + $d=16$ probe | IEEE-754 double (`0.0` CAR / `6.66e-16` Plücker) |
| Symbolic AD | `eshkol/` + `python/` | Sandboxed Eshkol S-expression dual-number forward AD | Machine-precision derivatives (`0.0` / `5.55e-17`) |
| Quantum Geometry / RNG | `quantum/` + `third_party/` | Pinned MIT QGTL + seeded QRNG + Moonlab 1.2.1 WASM | IEEE-754 double (`2.22e-16` / `2.66e-15`) |
| High-Precision Oracle | `python/nonlocal_magic/` | Arbitrary-precision `int`/`Fraction` + 80-digit `mpmath` | Exact integers + 80 decimal digits |
| Publication & Observatory | `paper/` + `docs/site/` | AMS-LaTeX white paper + WCAG 2.2 AA static Pages | 0.00pt overfulls, zero external CDNs |
