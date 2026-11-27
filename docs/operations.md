# Operations & Maintenance Runbook

## Routine Verification Commands

Use `justfile` (or direct CLI commands) to run end-to-end verification:

```bash
# Full Python + differential + pre-registered study + pytest + site build
python examples/quickstart_demo.py
python scripts/run_differential.py --require-all
python scripts/run_preregistered_study.py
pytest -v tests/test_all.py
python scripts/build_blueprint.py

# Full Lean 4.35.0 check
cd lean && lake build --wfail && lake env lean VerifyAxioms.lean
```

## Updating Certificates or Regenerating Artifacts

1. Any change to `data/certificates/*.json` MUST be followed by:
   - Re-running `pytest -v tests/test_all.py` (which enforces `test_B08_golden_certificates_and_axioms` and `test_B21_failure_injection_corrupted_fano7`).
   - Re-running `python paper/scripts/generate_figures.py` and recompiling `paper/main.tex` to zero warnings / `0.00pt` overfulls.
   - Re-running `python scripts/stamp_timestamps.py --stamp` to regenerate LF-normalized `MANIFEST.sha256`, `data/MANIFEST.sha256`, RFC 3161 `.tsr`, and OpenTimestamps `.ots` proofs.

## CI Workflows (`.github/workflows/`)

All CI workflows are **informational-only** (Build Standard Hard Rule R1/R4: direct push to `main`, zero branch protection, zero merge gates):
- `ci.yml`: Six-kernel sandboxed Lean 4.35.0 check (`lake check --paranoid` & `lake comparator --paranoid`), 3-OS Rust & Python matrices, Linux C11 ASan/UBSan + 100k fuzz + C++20 + NASM SysV + Zig + QGTL/QRNG + Moonlab WASM, Tectonic PDF + clean-room arXiv tarball + SLSA build provenance attestation, and `audit-repo.sh`.
- `pages.yml`: Builds and deploys `docs/site/` to GitHub Pages.
- `release.yml`: Publishes frozen release artifacts on `v*` tag push.
- `palomar-preflight.yml`: On-demand Palomar Registry preflight check (`workflow_dispatch`).

## Offsite Mirrors & Git Bundle Backups

To guarantee long-term preservation independent of any single hosting provider:
1. **Master Archive Submodule Mirror:** Pinned commit + frozen PDF archived in `0thernes/0thernes-research-archive` (`papers/0TH-2026-020_nonlocal_magic_spectral_frontier`).
2. **Software Heritage Permanent Archive:** Submitted to Software Heritage Save Code Now for SWHID archival.
3. **Offline Git Bundle Backup:** Create a full self-contained portable mirror bundle anytime via:
   ```bash
   git bundle create ../nonlocal-magic-spectral-frontier.bundle --all
   git bundle verify ../nonlocal-magic-spectral-frontier.bundle
   ```
