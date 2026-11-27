<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Verification & Security Audit Methodology (`v1.1.0`)

## Defense-in-Depth Verification Pyramid

1. **Layer 1 — Six Independent Formal Kernels (`lean/`):**
   - Zero Mathlib imports minimize the trusted code base and eliminate upstream library bloat.
   - `VerifyAxioms.lean` + `scripts/check_readme_axioms.py` assert every single exported theorem (`39/39`, including 7 concrete non-vacuity witnesses) stays strictly within `[propext, Classical.choice, Quot.sound]`, banning `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, and `_native`, AND checking byte-for-byte verbatim parity with the `#print axioms` block in `README.md`.
   - `lake comparator --config comparator.json --paranoid` runs six independent typecheckers (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) over all exported declarations and confirms definitional statement equality against the zero-import `PalomarChallenge.lean`.
   - CI additionally executes a **tamper-rejection test** verifying that modifying `≤ 3 * N_CB n` to `≤ 2 * N_CB n` in `PalomarChallenge.lean` causes `lake comparator` to exit non-zero.
2. **Layer 2 — Nine-Engine Differential Parity + Brute-Force Reference Oracle (`scripts/run_differential.py`, `reference/naive_oracle.py`):**
   - Cross-checks Python exact `int`/`Fraction` + 80-digit `mpmath`, Rust 1.94, strict ISO C11 (`-Werror`), x86-64 NASM assembly, Zig 0.17.0, C++20 (`-O0` vs `-O3`), Eshkol dual-number AD, pinned QGTL+QRNG, and pinned Moonlab 1.2.1 WASM.
   - Executes a **1,000-random-case FNV-1a parity sweep** (4,000 exact 128-bit integer observables) matching bit-for-bit across Python, Rust, C11, and Zig (`B11`), plus **1,000 random cases** directly comparing `oracle.py` against literal nested-loop `reference/naive_oracle.py` (`B12`, `0/1,000` mismatches).
   - Real bugs caught in development: **Finding `H-005`** (`71,201 != 71,227` reversed `s`-ordering in early C11/Zig) and **Finding `H-006`** (`D` vs `D^2` normalization in `wh_magic_2qudit`).
3. **Layer 3 — Hypothesis (1,000 cases × 2 modules), Real Source Mutation (8/8 Killed), Fuzzing, ASan/UBSan & CBMC (`tests/test_all.py`, `native/c/`):**
   - `A04` README happy-path & failure-path execution; `A08` single-version consistency across 8 files; `B03` determinism; `B05` exact identities; `B06` boundary & Eshkol DoS guards (`H-008`); `B07` named regressions (`H-002`–`H-005`); `B08` reviewed golden snapshot (`tests/golden/core_observables.json`); `B10` real Hypothesis `max_examples=1000` suites on both `oracle.py` and `eshkol_eval.py`; `B13` genuine 8-mutant source-code mutation suite (8/8 = 100% killed); `B14` metamorphic symmetry checks; `B20` 80-digit `mpmath` + `NaN`/`Inf`/`0`/`-0` edge checks + C++20 `-O0` vs `-O3`; `B21` corrupted-certificate failure injection; `B15`/`B16` 100,000-iteration C11 fuzzing under ASan/UBSan; `B25` live CBMC bounded model checking (`native/c/cbmc_harness.c`); `B17`/`B18`/`B35` `ruff`, `mypy --strict`, `cppcheck`, `cargo clippy`, and report-only `bandit`.
4. **Layer 4 — Cryptographic Provenance (`scripts/stamp_timestamps.py`):**
   - LF-normalized `MANIFEST.sha256` and `data/MANIFEST.sha256` covering frozen PDFs, arXiv tarball, Lean proofs, certificates, `PREREGISTRATION.md`, `data/preregistered_per_seed.csv`, golden observables, and verification receipts.
   - RFC 3161 DigiCert `.tsr` cryptographic timestamp + 3-calendar OpenTimestamps `.ots` proofs + Software Heritage SWHID + GitHub Actions `actions/attest-build-provenance@v2` SLSA attestations.
