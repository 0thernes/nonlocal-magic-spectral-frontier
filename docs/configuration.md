# Configuration Reference

This project requires **zero secrets, zero external API tokens, and zero runtime environment variables** to build or verify any mathematical or computational result.

## Pinned Toolchains & Configuration Files

| File | Purpose | Notes |
| :--- | :--- | :--- |
| `lean/lean-toolchain` | Pins exact Lean 4 release (`leanprover/lean4:v4.35.0`) | Zero Mathlib dependencies |
| `lean/lakefile.toml` | Configures `NonlocalMagic`, `Solution`, `PalomarSolution`, `PalomarChallenge` targets | Compiles with `--wfail` |
| `lean/comparator.json` & `palomar_comparator.json` | Palomar Comparator 14-theorem challenge/solution manifest | Permitted axioms: `propext`, `Quot.sound`, `Classical.choice` |
| `lean/formalization.yaml` | Machine-readable formalization registry metadata | Maps paper theorems to Lean targets |
| `pyproject.toml` & `requirements.lock.txt` | Python package metadata & pinned dependencies | Compatible with Python 3.9–3.13 |
| `native/rust/Cargo.toml` | Zero-dependency Rust crate (`nonlocal-magic-verifier`) | `edition = "2021"`, zero external crates |
| `native/zig/build.zig` | Zig 0.17.0 build and unit test manifest | Builds `magic_zig` |
| `.env.example` | Documents optional local overrides (none required) | Never commit `.env` |
| `REUSE.toml` | SPDX license annotations for code, docs, data, and `third_party/` | Apache-2.0 / CC-BY-4.0 / MIT |
| `repo.yaml` | Build Standard v1.2.0 machine-readable 90-item compliance manifest | Audited by `scripts/Audit-Repo.ps1` |

## Windows PowerShell Bracket-Safety Note

When cloning into a directory containing literal square brackets (e.g., `Z:\[Vibe Coded (AI)]\...`), always pass `-LiteralPath` to PowerShell file cmdlets (`Test-Path -LiteralPath`, `Get-ChildItem -LiteralPath`, `Set-Location -LiteralPath`), and use `pathlib.Path.iterdir()` instead of `glob.glob()` in Python scripts.
