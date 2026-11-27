<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Threat Model, Verification Trust Boundaries & Export-Control Self-Screen (`B36`, Playbook #37)

## Assets Protected

1. **Formal Proof Integrity (`lean/`):** Guaranteeing no `sorry`, `admit`, custom axioms, `native_decide`, `_native`, compiler-trust shortcuts, or statement drift between paper claims and Lean types.
2. **Certificate & Artifact Integrity (`data/certificates/`, `dist/`):** Guaranteeing no silent tampering of JSON duals, dyadic trees, PDFs, or arXiv tarballs.
3. **Evaluator & Parser Safety (`python/nonlocal_magic/eshkol_eval.py`, `native/c/`):** Preventing memory corruption, integer overflow, stack-overflow DoS, or unbounded recursion on adversarial inputs.

## Threat Analysis & Mitigations

| Threat Vector | Attack Surface | Mitigation & Automated Check |
| :--- | :--- | :--- |
| Statement tampering / weak formalization | `Challenge.lean` vs `Solution.lean` | Zero-import `PalomarChallenge.lean` judged by `lake comparator --paranoid` + CI tamper-rejection test that mutates a theorem and verifies non-zero exit |
| Kernel bug / soundness regression | Single Lean kernel | All 3,930 exported declarations checked by **six independent kernels** (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) |
| Hidden `sorryAx` / `native_decide` / `_native` | Any Lean module or README drift | `VerifyAxioms.lean` + `scripts/check_readme_axioms.py` strictly allowlisting `[propext, Classical.choice, Quot.sound]`, banning `_native`/`Lean.ofReduceBool`/`Lean.trustCompiler`, and checking verbatim `README.md` parity |
| Single-language implementation bug | Any numerical/combinatorial verifier | Nine-engine bit-for-bit differential parity + 1,000-random-case FNV-1a cross-engine sweep + brute-force `reference/naive_oracle.py` (`B11`, `B12`); already caught `H-005` & `H-006` |
| C memory safety / UB / overflow | `native/c/` kernel & JSON parser | Strict `-Wall -Wextra -Wpedantic -Wconversion -Werror`, `cppcheck` (0 warnings), Linux ASan/UBSan + 100k fuzz harness (`fuzz_magic.c`), and **CBMC bounded model checking** (`native/c/cbmc_harness.c`, `B25`) |
| S-expression parser/evaluator DoS | `eshkol_eval.py` | Strict caps `MAX_TOKENS=4096`, `MAX_EXPR_DEPTH=64`, `MAX_EVAL_STEPS=50000`, live `call_depth` recursion guard (`H-008`), verified by `test_B06_eshkol_dos_guards` |
| Supply-chain / secret leakage | Dependencies & git commits | Zero external Lean/Rust crates, pinned MIT `third_party/` commits, `requirements.lock.txt`, `Audit-Repo.ps1` hygiene/secret scan, `bandit` CI scan, SLSA attestations |
| Post-hoc artifact alteration | Frozen PDF & arXiv tarball | LF-normalized `MANIFEST.sha256`, `data/MANIFEST.sha256`, RFC 3161 DigiCert `.tsr`, 3-calendar OpenTimestamps `.ots`, Software Heritage archive |

## EAR / ITAR Fundamental Research Export-Control Self-Screen (Playbook v1.3 #37)

- **Classification:** Pure open mathematical and theoretical quantum information science research (additive combinatorics over $\mathrm{AG}(3,2)$, finite-field Gauss sums over $\mathbb{F}_{p^2}$, Fano polytope linear programming, two-qubit Pauli majorization, and Lean 4 formal verification).
- **Fundamental Research Status (15 CFR § 734.8 & 22 CFR § 120.34):** All results, formal proofs, source code, and manuscripts are published openly in the public domain without access, publication, or proprietary restrictions.
- **Zero Dual-Use / Controlled Content:** This repository contains no cryptographic breaking algorithms, no weapons/defense technical data, no biological/chemical/nuclear synthesis material, no exploit tooling, and no classified or export-controlled hardware designs. (SHA-256 and RFC 3161 calls are standard open-source file-integrity checks only.)
