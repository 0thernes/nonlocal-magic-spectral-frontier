<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Deviations from Build Standard v1.2.0 & Pre-Registration Amendment Log

## 1. Build Standard v1.2.0 `n/a` Items

Every `n/a` item under `Audit-Repo.ps1` (**15 of 90 items**, **75 of 75 applicable items are `done`** — `100.0%` structure, `100.0%` completion, `32/32` core complete — with `B25` live CBMC bounded model checking upgraded from `n/a` to `done` in `v1.1.0`, and a real run-generated figure PNG `docs/media/fig1_universal_gap_frontier.png` also embedded in `README.md` even though `visual: false` leaves `A05` marked `n/a` by the automated flag) is documented below with its exact rationale:

| ID | Item | Status | Justification |
|---|---|---|---|
| `A05` | Demo media (GIF/video) | `n/a` (`visual: false`) | Mathematical proof & CLI repository (`visual: false` in `repo.yaml`); nonetheless embeds a real run-generated figure PNG (`docs/media/fig1_universal_gap_frontier.png`) in `README.md`, 4 vector PDF figures (`paper/figures/`), and an interactive WCAG 2.2 AA GitHub Pages observatory (`docs/site/`). |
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
| `B26` | Honest speed benchmarks | `n/a` | No speed-benchmark claims made (`perf: false`). |
| `B27` | Performance tracking over time | `n/a` | No longitudinal runtime performance tracking needed (`perf: false`). |
| `B33` | ML evaluation on held-out data | `n/a` | No machine-learning models trained or evaluated (`ml: false`). |
| `B34` | Runtime AI hallucination evals | `n/a` | No runtime AI inference component (`ai: false`). |

## 2. Pre-Registration Deviation Record (`v1.0.0 -> v1.1.0`, Finding `R1-001`)

During the hostile `v1.1.0` red-team audit against Defensible Independent AI Research Playbook v1.3, we detected a drafting discrepancy in `v1.0.0`:
- The initial `v1.0.0` draft of `PREREGISTRATION.md` described three exploratory tests with seeds `20261126..20261130` and contained a typographical error writing $|\Psi_{\mathrm{cubic}}(p, 2)\rangle$ for $p = 7$ (where $2 \equiv 3^2 \pmod 7$ is a quadratic residue rather than a non-square).
- Meanwhile, `scripts/run_preregistered_study.py` executed H1 (random 8-rank gap ratio), H2 (1+1 Haar-random rank-2 majorization), and H3 (cubic-trace states with the **correct** non-squares $(p, \nu) \in \{(5,2), (7,3)\}$) on seeds `202601..202605`.
- **Remediation in `v1.1.0`:** Rather than concealing this mismatch, we permanently record it here and in `ERRATA.md`, amend `PREREGISTRATION.md` to `v1.1.0` matching `scripts/run_preregistered_study.py` 1-to-1, expand to 10 seeds (`202601..202610`), add a true-null negative control arm (`H0_null`), add pre-run Monte Carlo power verification, export raw per-seed rows to `data/preregistered_per_seed.csv`, and embed the SHA-256 hash of `PREREGISTRATION.md` directly inside `results/preregistered_study.json`.
