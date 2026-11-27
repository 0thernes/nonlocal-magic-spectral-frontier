# Upgrade, Versioning, and Deprecation Policy

This repository follows Semantic Versioning (`VERSION` is the single source of truth, synced with `CHANGELOG.md` and `CITATION.cff`).

## Compatibility Guarantees (`v1.x`)
- **Lean 4 Public Theorem Signatures (`lean/Solution.lean`, `lean/PalomarChallenge.lean`):** Considered immutable across `v1.x`. Tightening bounds (e.g., adding a new `K4 = 5/2` Lean certificate) will add new theorems rather than breaking existing signatures.
- **Certificate JSON Schemas (`data/certificates/*.json`):** Backward-compatible across `v1.x`; schema-breaking changes increment the major version (`v2.0.0`).
- **Python Oracle API (`python/nonlocal_magic/`):** Stable function signatures across `v1.x`.

## Upgrading Lean Toolchains
1. Update `lean/lean-toolchain` to the target Lean 4 release.
2. Run `cd lean && lake build --wfail && lake env lean VerifyAxioms.lean && lake comparator --config comparator.json --paranoid`.
3. Re-verify `python scripts/check_readme_axioms.py` and refresh `results/lean_axioms.txt` and `results/six_kernel_audit.txt`.
