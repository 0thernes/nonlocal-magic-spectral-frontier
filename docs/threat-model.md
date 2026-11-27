# Threat Model & Verification Trust Boundaries

## Assets Protected
1. **Formal Proof Integrity (`lean/`):** Guaranteeing no `sorry`, `admit`, custom axioms, `native_decide`, compiler-trust shortcuts, or statement drift between paper claims and Lean types.
2. **Certificate & Artifact Integrity (`data/certificates/`, `dist/`):** Guaranteeing no silent tampering of JSON duals, dyadic trees, PDFs, or arXiv tarballs.
3. **Evaluator & Parser Safety (`python/nonlocal_magic/eshkol_eval.py`, `native/c/`):** Preventing memory corruption, stack-overflow DoS, or unbounded recursion on adversarial inputs.

## Threat Analysis & Mitigations

| Threat Vector | Attack Surface | Mitigation & Automated Check |
| :--- | :--- | :--- |
| Statement tampering / weak formalization | `Challenge.lean` vs `Solution.lean` | Zero-import `PalomarChallenge.lean` judged by `lake comparator --paranoid` + CI tamper-rejection test that mutates a theorem and verifies non-zero exit |
| Kernel bug / soundness regression | Single Lean kernel | All 3,930 declarations checked by **six independent kernels** (`Lean default`, `Lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`) |
| Hidden `sorryAx` / `native_decide` / custom axioms | Any Lean module | `VerifyAxioms.lean` + `scripts/check_readme_axioms.py` strictly allowlisting `[propext, Classical.choice, Quot.sound]` |
| Single-language implementation bug | Any numerical/combinatorial verifier | Nine-engine bit-for-bit differential parity (`scripts/run_differential.py --require-all`); already caught `H-005` & `H-006` |
| C memory safety / UB / buffer overflow | `native/c/` JSON parser & verifier | Strict `-Wall -Wextra -Wpedantic -Wconversion -Werror`, Linux ASan/UBSan CI, 100k fuzz harness (`fuzz_magic.c`) |
| S-expression parser/evaluator DoS | `eshkol_eval.py` | Strict caps `MAX_TOKENS=4096`, `MAX_EXPR_DEPTH=64`, `MAX_EVAL_STEPS=50000`, live `call_depth` recursion guard (`H-008`), verified by `test_B06_eshkol_dos_guards` |
| Supply-chain / secret leakage | Dependencies & git commits | Zero external Lean/Rust crates, pinned MIT `third_party/` commits, `requirements.lock.txt`, `Audit-Repo.ps1` hygiene/secret scan, SLSA attestations |
| Post-hoc artifact alteration | Frozen PDF & arXiv tarball | LF-normalized `MANIFEST.sha256`, `data/MANIFEST.sha256`, RFC 3161 DigiCert `.tsr`, 3-calendar OpenTimestamps `.ots`, Software Heritage archive |
