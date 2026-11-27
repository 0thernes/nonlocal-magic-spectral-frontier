<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Pinned Third-Party Quantum Dependencies (`third_party/`)

These three MIT-licensed dependencies (`moonlab`, `qgtl`, `quantum_rng`) are pinned byte-for-byte with their upstream `LICENSE` and `PROVENANCE.md` files and verified against `third_party/SHA256SUMS.json`.

| Component | Pinned upstream commit | License | Role |
|---|---|---|---|
| `moonlab` | `cd3b2347e3739327548708073d7e4ac710cc6a6c` | MIT | Pure-state WASM/JS quantum statevector preparation & Pauli checks |
| `qgtl` | `770994aa8ddd858e6bb16eebb25250a7b9f67c96` | MIT | Native C Fubini–Study metric & Berry curvature kernels |
| `quantum_rng` | `1a77e77f803c63883349b658361c06401cd8ceb7` | MIT | Deterministic seeded software mixer for reproducible test draws |

**Honest scope note:** All outputs from `third_party/` are tagged `[NUMERICAL]` (floating-point software simulation). No quantum hardware, physical QRNG entropy, or formal proof dependence on `third_party/` is claimed.
