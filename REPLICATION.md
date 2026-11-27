# Replication Guide

This document provides exact, reproducible commands to replicate every formal proof, native verification binary, differential parity check, pre-registered study, white-paper PDF, arXiv tarball, and cryptographic timestamp from a clean clone.

## Prerequisites

| Component | Tested Version | Required For |
| :--- | :--- | :--- |
| Lean 4 / Lake | `v4.35.0` (pinned in `lean/lean-toolchain`) | Six-kernel formal proof verification |
| Python | `3.9+` (`requirements.lock.txt`) | Oracle, Eshkol AD, pytest, study, figures, Pages |
| Rust / Cargo | `1.94+` | Zero-dep `K4=5/2` frontier & $2^{20}$ sweep |
| GCC / G++ | `13+` / `16.1` | ISO C11 + fuzz + QGTL/QRNG + C++20 quasispin |
| NASM | `2.16+` | x86-64 in-place WHT assembly (`win64` / `elf64`) |
| Zig | `0.17.0` | `u128` exact cross-verifier |
| Node.js | `20+` / `25.8` | Pinned Moonlab 1.2.1 WASM driver |
| Tectonic | `0.15+` | Zero-warning AMS-LaTeX PDF + arXiv tarball |
| OpenSSL | `3.x` | RFC 3161 timestamp query/verify |

## 1. Zero-Mathlib Lean 4.35.0 & Six-Kernel Verification

```bash
cd lean
lake build --wfail
lake build PalomarChallenge
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh Solution
lake env leanchecker --fresh PalomarSolution

# On Linux (with bubblewrap installed):
lake check --paranoid
lake comparator --config comparator.json --paranoid

# On Windows (no bubblewrap):
lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox
```

Verify axiom output against strict allowlist:
```bash
python scripts/check_readme_axioms.py
```

## 2. Build All Native & Quantum Engines

### Rust (zero dependencies)
```bash
cd native/rust && cargo clippy --all-targets -- -D warnings && cargo test && cargo build --release
./target/release/nonlocal-magic-verifier --json
```

### ISO C11 + Fuzz Harness
```bash
cd native/c
mkdir -p build
gcc -std=c11 -O2 -Wall -Wextra -Wpedantic -Wconversion -Werror magic_core.c magic_cli.c -o build/magic_cli
gcc -std=c11 -O2 -Wall -Wextra -Wpedantic -Wconversion -Werror magic_core.c fuzz_magic.c -o build/fuzz_magic
./build/magic_cli --json
./build/fuzz_magic 10000
```

### x86-64 NASM Assembly (Linux ELF64 / Windows Win64)
```bash
# Linux SysV ABI:
cd native/asm && mkdir -p build
nasm -f elf64 wht_xor_sysv.asm -o build/wht_xor.o
gcc -std=c11 -O2 -Wall -Wextra -Werror asm_driver.c build/wht_xor.o -o build/asm_driver
./build/asm_driver --json

# Windows x64 ABI:
# nasm -f win64 wht_xor_win64.asm -o build/wht_xor.obj
# gcc -std=c11 -O2 -Wall -Wextra -Werror asm_driver.c build/wht_xor.obj -o build/asm_driver.exe
```

### C++20 Quasispin & Plücker Verifier
```bash
cd native/cpp && mkdir -p build
g++ -std=c++20 -O2 -Wall -Wextra -Werror quasispin_verifier.cpp -o build/quasispin_verifier -lm
./build/quasispin_verifier --json
```

### Zig 0.17.0
```bash
cd native/zig && zig build test && zig build -Doptimize=ReleaseFast
./zig-out/bin/magic_zig
```

### Pinned QGTL + QRNG & Moonlab 1.2.1 WASM
```bash
cd quantum && mkdir -p build
gcc -std=gnu11 -O2 -D_USE_MATH_DEFINES -I../third_party/qgtl/include -I../third_party/qgtl/stub -I../third_party/quantum_rng/src \
  qgtl_qrng_driver.c ../third_party/qgtl/src/quantum_geometric/distributed/differential_geometry.c \
  ../third_party/quantum_rng/src/quantum_rng/quantum_rng.c \
  -o build/qgtl_qrng_driver -lm
./build/qgtl_qrng_driver --json
node moonlab_pauli_check.mjs
```

## 3. Differential Parity, Pre-Registered Study, Tests, and Figures

```bash
python -m pip install -r requirements.lock.txt
python examples/quickstart_demo.py
python scripts/run_differential.py --require-all
python scripts/run_preregistered_study.py
pytest -v tests/test_all.py
python paper/scripts/generate_figures.py
python scripts/build_blueprint.py
```

## 4. AMS-LaTeX White Paper & Clean-Room arXiv Tarball

```bash
cd paper && mkdir -p build
tectonic -X compile main.tex --outdir build --keep-intermediates --keep-logs
python ../scripts/check_citations.py --live
```

## 5. Cryptographic Manifest & Timestamp Verification

```bash
sha256sum -c MANIFEST.sha256
sha256sum -c data/MANIFEST.sha256
python scripts/stamp_timestamps.py --verify
```

## 6. Independent Replication Log

| Date | Environment | Scope Verified | Result |
| :--- | :--- | :--- | :--- |
| 2026-11-27 | Windows 11 x64, Lean 4.35.0, Rust 1.94, GCC 16.1, Zig 0.17, NASM 2.16, Node 25.8, Python 3.9, Tectonic | Clean-clone test + 6-kernel Comparator + 9-engine parity + 16/16 pytest + clean-room arXiv tarball | **PASS** |
| 2026-11-27 | GitHub Actions `ubuntu-latest` / `macos-latest` / `windows-latest` | Sandboxed `bwrap` 6-kernel `lake check --paranoid` & `lake comparator --paranoid`, ASan/UBSan + 100k fuzz, 3-OS matrices, Tectonic + SLSA | **CI-verified on push** |
