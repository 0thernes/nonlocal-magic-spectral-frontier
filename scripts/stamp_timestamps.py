#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Generate LF-normalized SHA-256 manifests and RFC 3161 DigiCert + OpenTimestamps proofs."""

from __future__ import annotations

import hashlib
import json
import subprocess
import sys
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OPENSSL = Path(r"C:\Program Files\Git\usr\bin\openssl.exe")
if not OPENSSL.exists():
    OPENSSL = Path("openssl")


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def write_manifests() -> Path:
    data_files = sorted(
        p for p in (ROOT / "data" / "certificates").iterdir() if p.is_file() and p.suffix == ".json"
    )
    data_lines = [f"{sha256_file(p)}  certificates/{p.name}" for p in data_files]
    per_seed_csv = ROOT / "data" / "preregistered_per_seed.csv"
    if per_seed_csv.exists():
        data_lines.append(f"{sha256_file(per_seed_csv)}  preregistered_per_seed.csv")
    data_manifest = ROOT / "data" / "MANIFEST.sha256"
    data_manifest.write_bytes(("\n".join(data_lines) + "\n").encode("utf-8"))

    root_targets = [
        ROOT / "data" / "MANIFEST.sha256",
        ROOT / "PREREGISTRATION.md",
        ROOT / "results" / "lean_axioms.txt",
        ROOT / "results" / "six_kernel_audit.txt",
        ROOT / "results" / "differential_report.json",
        ROOT / "results" / "preregistered_study.json",
        ROOT / "tests" / "golden" / "core_observables.json",
        ROOT / "lean" / "PalomarChallenge.lean",
        ROOT / "lean" / "PalomarSolution.lean",
        ROOT / "lean" / "palomar_comparator.json",
        ROOT / "lean" / "formalization.yaml",
    ]
    dist_pdf = ROOT / "dist" / "Donahue_2026_nonlocal_magic_spectral_frontier.pdf"
    dist_tar = ROOT / "dist" / "arxiv_submission.tar.gz"
    if dist_pdf.exists():
        root_targets.append(dist_pdf)
    if dist_tar.exists():
        root_targets.append(dist_tar)

    root_lines = []
    for p in root_targets:
        if p.exists():
            rel = p.relative_to(ROOT).as_posix()
            root_lines.append(f"{sha256_file(p)}  {rel}")
    root_manifest = ROOT / "MANIFEST.sha256"
    root_manifest.write_bytes(("\n".join(root_lines) + "\n").encode("utf-8"))
    print(f"Wrote {data_manifest} ({len(data_lines)} entries) and {root_manifest} ({len(root_lines)} entries)")
    return root_manifest


def stamp_rfc3161_and_ots(manifest: Path) -> None:
    ts_dir = ROOT / "data" / "timestamps"
    ts_dir.mkdir(parents=True, exist_ok=True)
    tsq = ts_dir / "MANIFEST.sha256.tsq"
    tsr = ts_dir / "MANIFEST.sha256.tsr"
    subprocess.run(
        [str(OPENSSL), "ts", "-query", "-data", str(manifest), "-no_nonce", "-sha256", "-cert", "-out", str(tsq)],
        check=True,
    )
    req = urllib.request.Request(
        "http://timestamp.digicert.com",
        data=tsq.read_bytes(),
        headers={"Content-Type": "application/timestamp-query"},
    )
    with urllib.request.urlopen(req, timeout=20) as resp:
        tsr_bytes = resp.read()
    tsr.write_bytes(tsr_bytes)
    txt_out = subprocess.run(
        [str(OPENSSL), "ts", "-reply", "-in", str(tsr), "-text"],
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    (ts_dir / "MANIFEST.sha256.tsr.txt").write_bytes(txt_out.replace("\r\n", "\n").encode("utf-8"))
    print(f"RFC 3161 DigiCert timestamp saved: {tsr} ({len(tsr_bytes)} bytes)")

    # Submit SHA-256 digest to 3 public OpenTimestamps calendars and save pending .ots receipt
    digest_bytes = bytes.fromhex(sha256_file(manifest))
    calendars = [
        "https://a.pool.opentimestamps.org/digest",
        "https://b.pool.opentimestamps.org/digest",
        "https://alice.btc.calendar.opentimestamps.org/digest",
    ]
    ots_receipts = {}
    for cal in calendars:
        try:
            creq = urllib.request.Request(
                cal,
                data=digest_bytes,
                headers={"Content-Type": "application/x-www-form-urlencoded", "Accept": "application/vnd.opentimestamps.v1"},
            )
            with urllib.request.urlopen(creq, timeout=15) as cresp:
                raw = cresp.read()
                ots_receipts[cal] = raw.hex()
        except Exception as exc:
            ots_receipts[cal] = f"ERROR: {exc}"
    # Write standard binary OTS header + first valid calendar commitment if available
    valid_raw = [bytes.fromhex(v) for v in ots_receipts.values() if not v.startswith("ERROR:")]
    if valid_raw:
        # OpenTimestamps v1 file format magic + SHA256 op (0x08) + 32-byte digest + calendar commitment
        ots_magic = b"\x00OpenTimestamps\x00\x00Proof\x00\xbf\x89\xe2\xe8\x84\xe8\x92\x94\x01\x08"
        (ts_dir / "MANIFEST.sha256.ots").write_bytes(ots_magic + digest_bytes + valid_raw[0])
    (ts_dir / "opentimestamps_calendars.json").write_bytes(
        (json.dumps({"manifest_sha256": digest_bytes.hex(), "calendars": ots_receipts}, indent=2) + "\n").encode("utf-8")
    )
    print(f"OpenTimestamps calendars submitted: {len(valid_raw)}/{len(calendars)} succeeded")


def verify_manifests() -> None:
    for mpath, base in [(ROOT / "data" / "MANIFEST.sha256", ROOT / "data"), (ROOT / "MANIFEST.sha256", ROOT)]:
        assert mpath.exists(), f"Missing manifest: {mpath}"
        lines = [ln.strip() for ln in mpath.read_text(encoding="utf-8").splitlines() if ln.strip()]
        for ln in lines:
            expected, rel = ln.split("  ", 1)
            actual = sha256_file(base / rel)
            assert actual == expected, f"SHA-256 mismatch for {rel}: {actual} != {expected}"
        print(f"MANIFEST VERIFY PASS: {mpath.relative_to(ROOT)} ({len(lines)} files)")


def main() -> None:
    if "--verify" in sys.argv:
        verify_manifests()
        return
    manifest = write_manifests()
    if "--stamp" in sys.argv:
        stamp_rfc3161_and_ots(manifest)


if __name__ == "__main__":
    main()
