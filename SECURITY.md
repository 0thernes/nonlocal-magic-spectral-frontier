<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Security Policy

## Scope
This repository contains formal Lean 4 proofs, native mathematical verifiers (C11, C++20, NASM, Zig, Rust), Eshkol AD scripts, vendored pure-state quantum simulators (`third_party/`), Python verification suites, and static HTML/JS documentation (`docs/site/`). It does not run network services, store credentials, or collect personal data.

## Threat Surface
See [docs/threat-model.md](docs/threat-model.md) for the complete STRIDE threat model covering:
- Proof-kernel soundness & statement-fidelity tampering (mitigated via 6 independent Lean 4.35.0 paranoid kernels, `lake comparator --paranoid`, and a negative tamper-rejection CI gate).
- Memory safety in C11/C++20/NASM parsers & verifiers (mitigated via `-Werror -Wconversion`, ASan/UBSan, 100k fuzz iterations, bounded recursion depth, and `#![forbid(unsafe_code)]` Rust differential parity).
- Supply-chain & artifact integrity (mitigated via pinned `third_party/SHA256SUMS.json`, `MANIFEST.sha256`, DigiCert RFC 3161 `.tsr`, OpenTimestamps `.ots`, and GitHub SLSA build provenance attestations).

## Reporting a Vulnerability
Email `0_0@0thernes.art` with reproduction details, or open a GitHub issue labeled `concern` or `hole` for non-sensitive proof/soundness defects. We acknowledge reports within 72 hours.
