<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Errata

This file records every post-publication or pre-release correction, scope adjustment, or withdrawal transparently.

- **2026-11-26 (Pre-release v1.0.0 audit):** During Phase 0 proof discovery, an initial prototype of adaptive branch-and-bound applied gap-collapse *inside* mid-tree box subdivisions, which could break exact bit-divisibility if a child box was split deeper than the collapsed shift (`hole` finding `H-001` in `HARDENING_LOG.md`). Fixed before formalization by removing all mid-tree gap collapse and proving a strictly zero-hole Super-Collapse tail theorem at the root (`e_j - e_{j-1} >= D + 1`) combined with exact common-power-of-2 scaling inside the bounded `D`-gap core.
- **2026-11-26 (Pre-release v1.0.0 audit):** Confirmed explicitly that the Pair-5-Blossom operator bound (`M_hat^(5) <= 2q I`) is proved unconditionally for $d = 8$ ($3+3$ qubits) via the exact fermionic quasispin commutator identity, while its extension to $n \ge 4$ ($d \ge 16$) remains an explicitly labeled `[OPEN]` conjecture supported by numerical verification; no claim of unconditional all-$n$ rank-7 CB optimality is made.
- No post-release errata yet for `v1.0.0`.
