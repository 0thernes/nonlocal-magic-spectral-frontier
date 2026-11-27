<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Deviations from Build Standard v1.2.0

Every `n/a` item in `repo.yaml` (16 of 90 items; 74 of 74 applicable items are `done`) is documented below with its exact rationale:

| ID | Item | Status | Justification |
|---|---|---|---|
| `A05` | Demo media (GIF/video) | `n/a` | Mathematical proof & CLI verification repository (`visual: false`); publishes 4 vector PDF figures (`paper/figures/`) and an interactive WCAG 2.2 AA GitHub Pages observatory (`docs/site/`). |
| `A34` | Service observability (logs/health) | `n/a` | Batch mathematical verification repository; not a long-running service (`service: false`). |
| `A36` | One-command deploy & rollback | `n/a` | Static research artifact (`deployed: false`); GitHub Pages deploys cleanly from `docs/site/` via `.github/workflows/pages.yml`. |
| `A37` | Performance budgets | `n/a` | Formal correctness focus; no runtime SLA performance budget claims (`perf: false`). |
| `A38` | App UI accessibility & i18n | `n/a` | No standalone GUI/web-app source outside `docs/` (`ui: false`); `docs/site/` nonetheless implements WCAG 2.2 AA keyboard navigation, ARIA live regions, skip links, and high-contrast palettes. |
| `A40` | Runtime AI model pinning & evals | `n/a` | Ships zero runtime AI/LLM SDK dependencies or model weights (`ai: false`). AI research assistance is disclosed transparently in `paper/main.tex`, `lean/formalization.yaml`, and `LIMITATIONS.md`. |
| `A45` | Privacy & personal-data handling | `n/a` | Processes zero user/personal data (`personal_data: false`). |
| `B09` | Network/API contract tests | `n/a` | No HTTP/RPC API or network protocol exposed (`api: false`). |
| `B19` | Concurrency & race testing | `n/a` | Deterministic single-threaded exact mathematical verifiers (`concurrent: false`). |
| `B21` | Service failure injection | `n/a` | Not a long-running service (`service: false`); certificate corruption failure injection is still implemented and passing in `tests/test_all.py` (`test_B21_failure_injection_corrupted_fano7`). |
| `B23` | TLA+/Alloy design model checking | `n/a` | Core invariants are proved universally for all $n \in \mathbb{N}$ in six-kernel Lean 4.35.0 rather than finite-state model checking. |
| `B25` | Kani/CBMC bounded model checking | `n/a` | Core invariants are proved unconditionally in Lean 4.35.0 and checked under ISO C11 ASan/UBSan + 100k fuzzing rather than bounded model checking. |
| `B26` | Honest speed benchmarks | `n/a` | No speed-benchmark claims made (`perf: false`). |
| `B27` | Performance tracking over time | `n/a` | No longitudinal runtime performance tracking needed (`perf: false`). |
| `B33` | ML evaluation on held-out data | `n/a` | No machine-learning models trained or evaluated (`ml: false`). |
| `B34` | Runtime AI hallucination evals | `n/a` | No runtime AI inference component (`ai: false`). |
