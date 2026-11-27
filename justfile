# SPDX-License-Identifier: Apache-2.0
# One-word task runner for nonlocal-magic-spectral-frontier (Build Standard A31, B01, B16-B18, B25)

set shell := ["bash", "-cu"]

default:
    @just --list

lean:
    cd lean && lake build --wfail && lake env lean VerifyAxioms.lean && lake env leanchecker --fresh Solution && lake env leanchecker --fresh PalomarSolution

lean-paranoid:
    cd lean && lake build --wfail && lake build PalomarChallenge && lake check --paranoid && lake comparator --config comparator.json --paranoid

rust:
    cd native/rust && cargo clippy --all-targets -- -D warnings && cargo check --all-targets && cargo test --release && cargo build --release && ./target/release/nonlocal-magic-verifier --json

zig:
    cd native/zig && zig build test && zig build -Doptimize=ReleaseFast && ./zig-out/bin/magic_zig

c:
    mkdir -p native/c/build native/cpp/build native/asm/build quantum/build
    gcc -std=c11 -O2 -Wall -Wextra -Wpedantic -Wconversion -Werror native/c/magic_core.c native/c/magic_cli.c -o native/c/build/magic_cli
    gcc -std=c11 -O2 -Wall -Wextra -Wpedantic -Wconversion -Werror native/c/magic_core.c native/c/fuzz_magic.c -o native/c/build/fuzz_magic
    g++ -std=c++20 -O2 -Wall -Wextra -Werror native/cpp/quasispin_verifier.cpp -o native/cpp/build/quasispin_verifier -lm
    nasm -f elf64 native/asm/wht_xor_sysv.asm -o native/asm/build/wht_xor.o
    gcc -std=c11 -O2 -Wall -Wextra -Werror native/asm/asm_driver.c native/asm/build/wht_xor.o -o native/asm/build/asm_driver
    gcc -std=gnu11 -O2 -D_USE_MATH_DEFINES -Ithird_party/qgtl/include -Ithird_party/qgtl/stub -Ithird_party/quantum_rng/src quantum/qgtl_qrng_driver.c third_party/qgtl/src/quantum_geometric/distributed/differential_geometry.c third_party/quantum_rng/src/quantum_rng/quantum_rng.c -o quantum/build/qgtl_qrng_driver -lm

sanitize:
    mkdir -p native/c/build
    gcc -std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Wpedantic -Wconversion -Werror native/c/magic_core.c native/c/fuzz_magic.c -o native/c/build/fuzz_magic_asan
    ./native/c/build/fuzz_magic_asan 100000

cbmc:
    cbmc native/c/cbmc_harness.c native/c/magic_core.c -Inative/c --function cbmc_u128_arith --bounds-check --pointer-check --signed-overflow-check --div-by-zero-check
    cbmc native/c/cbmc_harness.c native/c/magic_core.c -Inative/c --function cbmc_pillar4_sound --bounds-check --pointer-check --signed-overflow-check --div-by-zero-check --unwind 7
    cbmc native/c/cbmc_harness.c native/c/magic_core.c -Inative/c --function cbmc_exor_and_b20 --bounds-check --pointer-check --signed-overflow-check --div-by-zero-check --unwind 10

lint:
    ruff check python/ reference/ scripts/ tests/ examples/ paper/scripts/
    mypy python/nonlocal_magic/ reference/
    cppcheck --enable=warning,performance,portability --error-exitcode=1 native/c/magic_core.c native/c/magic_cli.c native/c/fuzz_magic.c native/c/cbmc_harness.c native/cpp/quasispin_verifier.cpp native/asm/asm_driver.c

test:
    pytest -v tests/test_all.py

differential:
    python scripts/run_differential.py --require-all

study:
    python scripts/run_preregistered_study.py

paper:
    python paper/scripts/generate_figures.py
    mkdir -p paper/build
    cd paper && tectonic -X compile main.tex --outdir build --keep-intermediates --keep-logs

blueprint:
    python scripts/build_blueprint.py

audit:
    python scripts/check_readme_axioms.py
    python scripts/check_citations.py
    bash scripts/audit-repo.sh .

reproduce: lean rust zig c sanitize cbmc lint test differential study paper blueprint audit
