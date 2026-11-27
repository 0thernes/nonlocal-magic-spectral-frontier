<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Privacy & Personal Data (`A45`)

This repository processes **zero personal data** (`personal_data: false` in `repo.yaml`).
- No telemetry, analytics, cookies, or tracking scripts exist in the CLI tools, verification scripts, or static GitHub Pages site (`docs/site/`).
- No external network requests are made during verification, testing, or viewing the local Blueprint/Observatory site (only `scripts/check_citations.py` and `scripts/stamp_timestamps.py` make explicit outbound HTTP requests to arXiv/Crossref/DigiCert/OpenTimestamps when manually invoked).
