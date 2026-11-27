<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Replication Guide (`v1.1.0`)

This document provides exact, reproducible commands to replicate every formal proof, native verification binary, CBMC bounded model check, differential parity sweep, 10-seed pre-registered study, white-paper PDF, arXiv tarball, and cryptographic timestamp from a clean clone.

## Prerequisites

| Component | Tested Version | Required For |
| :--- | :--- | :--- |
| Lean 4 / Lake | `v4.35.0` (pinned in `lean/lean-toolchain`) | Six-kernel formal proof verification |
| Python | `3.9+` / `3.11` (`requirements.lock.txt`) | Oracle, reference oracle, Eshkol AD, Hypothesis, pytest, study, figures, Pages |
| Rust / Cargo | `1.94+` | Zero-dep `K4=5/2` frontier, $2^{20}$ sweep & 1,000-case digest |
| GCC / G++ | `13+` / `16.1` | ISO C11 + fuzz + QGTL/QRNG + C++20 quasispin (`-O0` vs `-O3`) |
| CBMC & `cppcheck` | Ubuntu apt / `2.x` | Bounded model checking (`B25`) & C/C++ static analysis |
| NASM | `2.16+` | x86-64 in-place WHT assembly (`win64` / `elf64`) |
| Zig | `0.17.0` | `u128` exact cross-verifier & 1,000-case digest |
| Node.js | `22+` / `25.8` | Pinned Moonlab 1.2.1 WASM driver |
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

Verify axiom output against strict allowlist AND verbatim `README.md` parity:
```bash
python scripts/check_readme_axioms.py
```

## 2. Build & Verify All Native, CBMC & Quantum Engines

### Rust (zero dependencies)
```bash
cd native/rust && cargo clippy --all-targets -- -D warnings && cargo test --release && cargo build --release
./target/release/nonlocal-magic-verifier --json
```

### ISO C11 + Fuzz + `cppcheck` + CBMC (`B25`)
```bash
cppcheck --enable=warning,performance,portability --error-exitcode=1 \
  native/c/magic_core.c native/c/magic_cli.c native/c/fuzz_magic.c \
  native/c/cbmc_harness.c native/cpp/quasispin_verifier.cpp native/asm/asm_driver.c

# Linux CBMC bounded model check (3 focused symbolic entrypoints):
cbmc native/c/cbmc_harness.c native/c/magic_core.c -Inative/c --function cbmc_u128_arith --bounds-check --pointer-check --signed-overflow-check --div-by-zero-check
cbmc native/c/cbmc_harness.c native/c/magic_core.c -Inative/c --function cbmc_pillar4_sound --bounds-check --pointer-check --signed-overflow-check --div-by-zero-check --unwind 7
cbmc native/c/cbmc_harness.c native/c/magic_core.c -Inative/c --function cbmc_exor_and_b20 --bounds-check --pointer-check --signed-overflow-check --div-by-zero-check --unwind 10

cd native/c && mkdir -p build
gcc -std=c11 -O2 -Wall -Wextra -Wpedantic -Wconversion -Werror magic_core.c magic_cli.c -o build/magic_cli
gcc -std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Wpedantic -Wconversion -Werror magic_core.c fuzz_magic.c -o build/fuzz_magic_asan
./build/magic_cli --json
./build/fuzz_magic_asan 100000
```

### x86-64 NASM Assembly (Linux ELF64 / Windows Win64)
```bash
# Linux SysV ABI:
cd native/asm && mkdir -p build
nasm -f elf64 wht_xor_sysv.asm -o build/wht_xor.o
gcc -std=c11 -O2 -Wall -Wextra -Werror asm_driver.c build/wht_xor.o -o build/asm_driver
./build/asm_driver --json
```

### C++20 Quasispin & Plücker Verifier (`-O0` vs `-O3` stability)
```bash
cd native/cpp && mkdir -p build
g++ -std=c++20 -O0 -Wall -Wextra -Werror quasispin_verifier.cpp -o build/quasispin_O0 -lm
g++ -std=c++20 -O3 -Wall -Wextra -Werror quasispin_verifier.cpp -o build/quasispin_O3 -lm
./build/quasispin_O0 --json
./build/quasispin_O3 --json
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

## 3. Linting, Strict Typing, Differential Parity, 10-Seed Study, Tests & Figures

```bash
python -m pip install -r requirements.lock.txt
ruff check python/ reference/ scripts/ tests/ examples/ paper/scripts/
mypy python/nonlocal_magic/ reference/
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
(cd data && sha256sum -c MANIFEST.sha256)
python scripts/stamp_timestamps.py --verify
```

## 6. Independent Replication Log

| Date | Release | Environment | Scope Verified | Result |
| :--- | :--- | :--- | :--- | :--- |
| 2026-11-27 | `v1.0.0` | Windows 11 x64 + GitHub Actions `ubuntu`/`macos`/`windows` | 6-kernel bubblewrap Comparator + tamper-rejection + 9-engine parity + SLSA (`gh attestation verify`) + SWHID | **PASS** (CI `46023868392`) |
| 2026-11-27 | `v1.1.0` | Windows 11 x64 + GitHub Actions `ubuntu`/`macos`/`windows` | Cold clean-clone + 39-theorem verbatim axioms + 6-kernel bubblewrap Comparator + CBMC + 1k Hypothesis/Reference/Batch + 8/8 real source mutations + 10-seed `H0_null`–`H3` + SLSA | **Verified on `v1.1.0` push** |
