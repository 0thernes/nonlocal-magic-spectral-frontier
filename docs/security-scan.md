<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Static Analysis, Type Checking, Bounded Model Checking & Security Scan Report (`B16`–`B18`, `B25`, `B35`)

Every first-party code surface in `nonlocal-magic-spectral-frontier` is checked by report-only linters, strict type checkers, memory sanitizers, bounded model checking, and static security analyzers.

## Tool Coverage & Triage Summary (`v1.1.0`)

| Tool | Scope | Mode / Flags | Local / CI Result | Open Critical / High |
| :--- | :--- | :--- | :--- | :---: |
| **`lean4` + 6 kernels** | `lean/` (22 `.lean` modules) | `lake build --wfail`, `lake check --paranoid`, `lake comparator --paranoid` | **PASS** (0 warnings, 39/39 theorems strictly in `[propext, Classical.choice, Quot.sound]`, tamper-rejection PASS) | 0 |
| **`cargo clippy`** | `native/rust/src/main.rs` | `#![forbid(unsafe_code)]`, `--all-targets -- -D warnings` | **PASS** (0 warnings, 0 unsafe blocks, 0 external crates) | 0 |
| **`gcc` / `g++` strict** | `native/c/`, `native/cpp/`, `native/asm/` | `-std=c11 -Wall -Wextra -Wpedantic -Wconversion -Werror`, `-std=c++20 -Wall -Wextra -Werror` | **PASS** (0 warnings) | 0 |
| **`cppcheck`** | `native/c/`, `native/cpp/`, `native/asm/` | `--enable=warning,performance,portability` | **PASS** (0 warnings across all 6 C/C++ files) | 0 |
| **ASan + UBSan + Fuzz** | `native/c/magic_core.c`, `fuzz_magic.c` | `-fsanitize=address,undefined` + 100,000 fuzz iterations (Linux CI) | **PASS** (0 memory/UB errors) | 0 |
| **CBMC (`B25`)** | `native/c/cbmc_harness.c` + `magic_core.c` | `cbmc --bounds-check --pointer-check --signed-overflow-check --div-by-zero-check` (Linux CI) | **PASS** (symbolic verification of `nm_u128`, `nm_f2_auto`, `nm_f3_auto`, `nm_b20`) | 0 |
| **`zig build test`** | `native/zig/src/main.zig` | Zig `0.17.0` safety-checked `u128` builds & unit tests | **PASS** (0 errors) | 0 |
| **`ruff check`** | `python/`, `reference/`, `scripts/`, `tests/`, `examples/`, `paper/scripts/` | `select = ["E","W","F","I","B","UP","C4","SIM"]` | **PASS** (0 errors) | 0 |
| **`mypy --strict`** | `python/nonlocal_magic/`, `reference/` | `strict = true` | **PASS** (0 errors) | 0 |
| **`bandit` / secret scan** | `python/`, `scripts/`, repo tree | Report-only in CI `lint-audit-security` + `Audit-Repo.ps1` hygiene scan | **PASS** (0 secrets; only expected `assert` / `subprocess` in local CLI verifier scripts) | 0 |

## Triage of Expected Informational Advisories (`B35`)

- **`bandit` `B101` (`assert_used`):** Used intentionally in exact mathematical verification scripts (`oracle.py`, `run_differential.py`, `stamp_timestamps.py`) and `pytest` tests to halt immediately on any invariant violation. Not a security defect.
- **`bandit` `B404` / `B603` (`subprocess` calls):** Used exclusively to invoke local deterministic compiled verifier binaries (`nonlocal-magic-verifier`, `magic_cli`, `asm_driver`, `quasispin_verifier`, `magic_zig`, `qgtl_qrng_driver`, `node`, `openssl`) with `shell=False` and static argument lists. Zero untrusted user input reaches any command line.
- **`bandit` `B310` (`urllib.request.urlopen`):** Used only in opt-in audit scripts (`scripts/check_citations.py --live` and `scripts/stamp_timestamps.py --stamp`) with hardcoded HTTPS/DigiCert RFC 3161 URLs and explicit timeouts (`15s`–`20s`).
