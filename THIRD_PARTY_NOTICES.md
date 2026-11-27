<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Third-Party Notices & Attribution

This repository contains original code (`Apache-2.0`) and original manuscripts/documentation/data (`CC-BY-4.0`) by Alexander Stephen Donahue, plus the following pinned third-party dependencies in `third_party/` (each retaining its original upstream license and `PROVENANCE.md`):

| Component | Upstream Repository / Commit | License | Role in This Repository |
|---|---|---|---|
| **Moonlab** | `tsotchke/moonlab` @ `cd3b2347e3739327548708073d7e4ac710cc6a6c` | MIT (`third_party/moonlab/LICENSE`) | Pure-state quantum statevector preparation & Pauli expectation simulation (`quantum/`) |
| **QGTL** (`quantum_geometric_tensor`) | `tsotchke/quantum_geometric_tensor` @ `770994aa8ddd858e6bb16eebb25250a7b9f67c96` | MIT (`third_party/qgtl/LICENSE`) | Native C pure-state Fubini–Study metric & Berry curvature kernels on the Schmidt/magic manifold (`quantum/`) |
| **quantum_rng** | `tsotchke/quantum_rng` @ `1a77e77f803c63883349b658361c06401cd8ceb7` | MIT (`third_party/quantum_rng/LICENSE`) | Deterministic seeded software PRNG mixer for reproducible randomized Haar/Pauli sampling (`quantum/`); **no hardware QRNG or physical entropy is claimed** |

## Toolchains & Standards Referenced (Not Vendored)
- **Lean 4** (`leanprover/lean4:v4.35.0`, Apache-2.0) — Zero-Mathlib formal verification kernel.
- **Rust** (`rustc 1.94.1`, MIT/Apache-2.0), **Zig** (`0.17.0`, MIT), **GCC/MinGW** (GPLv3 with GCC Runtime Library Exception), **NASM** (`2.16.03`, BSD-2-Clause), **Tectonic** (MIT), **Eshkol** (external runtime syntax for dual-number AD modules in `eshkol/`, independently verified by our built-in exact dual-number interpreter in `python/nonlocal_magic/eshkol_eval.py`).
- **Build Standard for LLMs v1.2.0** (`docs/build-standard.md`, CC-BY-4.0).

All checksums of vendored files are fixed in `third_party/SHA256SUMS.json`.
