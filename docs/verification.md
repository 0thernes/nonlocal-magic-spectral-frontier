# Verification & Security Audit Methodology

## Defense-in-Depth Verification Pyramid

1. **Layer 1 — Six Independent Formal Kernels (`lean/`):**
   - Zero Mathlib imports eliminate upstream axiom/library bloat.
   - `VerifyAxioms.lean` + `scripts/check_readme_axioms.py` assert every single exported theorem (`38/38`) stays strictly within `[propext, Classical.choice, Quot.sound]`, banning `sorryAx`, `Lean.ofReduceBool`, and `Lean.trustCompiler`.
   - `lake comparator --config comparator.json --paranoid` runs six independent typecheckers (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) over all 3,930 exported declarations and confirms statement equality against the zero-import `PalomarChallenge.lean`.
   - CI additionally executes a **tamper-rejection test** verifying that modifying a theorem in `PalomarChallenge.lean` causes `lake comparator` to exit non-zero.
2. **Layer 2 — Nine-Engine Cross-Language Parity (`scripts/run_differential.py`):**
   - Cross-checks Python exact `int`/`Fraction` + 80-digit `mpmath`, Rust 1.94, strict ISO C11 (`-Werror`), x86-64 NASM assembly, Zig 0.17.0, C++20, Eshkol dual-number AD, pinned QGTL+QRNG, and pinned Moonlab 1.2.1 WASM.
   - Real bug caught in production: **Finding `H-005`** (`71,201 != 71,227` reversed `s`-ordering in early C11/Zig implementation) and **Finding `H-006`** (`D` vs `D^2` normalization in `wh_magic_2qudit`).
3. **Layer 3 — Adversarial, Property, Mutation, Fuzz, and Failure-Injection Testing (`tests/test_all.py`, `native/c/fuzz_magic.c`):**
   - `B05` exact identities, `B06` boundary & Eshkol DoS guards (catching **Finding `H-008`** lexical recursion-depth capture bug!), `B07` named regressions (`H-002`, `H-003`, `H-004`, `H-005`), `B08` golden certificates, `B10` Hypothesis property-based invariants, `B11` differential parity, `B13` mutation kill suite, `B14` metamorphic symmetry checks, `B20` 80-digit `mpmath` vs float64 ulp bounds, `B21` corrupted-certificate failure injection, and `10,000`/`100,000`-iteration C11 fuzzing under ASan/UBSan.
4. **Layer 4 — Cryptographic Provenance (`scripts/stamp_timestamps.py`):**
   - LF-normalized `MANIFEST.sha256` and `data/MANIFEST.sha256` covering frozen PDFs, arXiv tarball, Lean proofs, certificates, and verification receipts.
   - RFC 3161 DigiCert `.tsr` cryptographic timestamp + 3-calendar OpenTimestamps `.ots` proofs (`a.pool.opentimestamps.org`, `b.pool.opentimestamps.org`, `alice.btc.calendar.opentimestamps.org`).
   - GitHub Actions `actions/attest-build-provenance@v2` SLSA attestations on frozen release artifacts.
