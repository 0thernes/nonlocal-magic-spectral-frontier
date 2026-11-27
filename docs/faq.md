# Frequently Asked Questions (FAQ)

## Why zero Mathlib in Lean 4.35.0?
Omitting Mathlib keeps the trusted computing base minimal, eliminates multi-gigabyte cache downloads, compiles all 25 targets in under 90 seconds from scratch, and ensures seamless compatibility across all six Lean 4.35.0 paranoid verification kernels (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`).

## Why does Pillar I prove $c_1 \le \log_2 3$ in Lean 4 and $c_1 \le \log_2(5/2)$ in Rust?
Both use the exact same mathematical proof architecture (zero-loss `AG(3,2)` 56-basis matroid elimination + Super-Collapse gap tail bounds + half-open dyadic box certificates). The $K_4 = 3$ tree requires $2{,}769$ leaves and compiles inside Lean 4 in $7.3\text{ s}$ with zero `native_decide`. The $K_4 = 5/2$ tree requires $41{,}522$ leaves ($D = 5$), which our zero-dependency Rust `u128` engine certifies live in under a second. We separate them strictly as `[LEAN-6K]` vs. `[EXACT-COMP]`.

## Does this work solve any Millennium Prize or Mega-Atlas grand open problems?
No. As explicitly disclosed in `docs/mega-atlas-crosswalk.md`, this work retires **0 / 1,900** Mega-Atlas grand open problems. It resolves or sharpens four interconnected active 2026 open problems in quantum information theory anchored in `arXiv:2609.13106v2` and `arXiv:2607.07197v1`.

## Why are nine different programming languages / quantum engines included?
Each engine plays a genuine, non-decorative mathematical or verification role—and cross-language differential testing caught real defects during development (notably Finding `H-005` in C11/Zig variable ordering and Finding `H-006` in two-qudit stabilizer normalization).

## Can I verify everything without internet access?
Yes. Once the repository and pinned toolchains are present locally, every Lean 4 proof, Rust/C11/NASM/C++20/Zig/QGTL/Moonlab binary, Eshkol AD module, pytest suite, and pre-registered study runs 100% offline. Only `--live` citation checks and RFC 3161 / OpenTimestamps network stamping require internet access.
