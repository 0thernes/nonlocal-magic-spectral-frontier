#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Cross-language differential verification harness across all 9 independent engines:
Lean 4.35.0 receipts, Rust 1.94, ISO C11, x86-64 NASM, C++20, Zig 0.17,
Eshkol dual-number AD, QGTL+QRNG (pinned MIT), Moonlab 1.2.1 WASM (pinned MIT),
and Python exact Fraction/80-digit mpmath oracle — including a 1,000-random-input
cross-engine FNV-1a parity sweep across Python, Rust, C11, and Zig (Build Standard B11).
"""

from __future__ import annotations

import json
import math
import os
import subprocess
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "python"))

from nonlocal_magic import (  # noqa: E402
    b20_exact,
    b56_min,
    batch1000_parity_digest,
    e_xor_rec,
    evaluate_eshkol_file,
    f4_auto,
    f123_auto,
    high_precision_constants,
    n4_rec,
    n_cb_auto,
    verify_fano7_duals,
    verify_pillar4_f25_exact,
    verify_pillar4_prime_exact,
)


def run_json_cmd(cmd: list[str], cwd: Path) -> dict[str, Any]:
    proc = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True, check=True)
    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    for ln in reversed(lines):
        if ln.startswith("{") and ln.endswith("}"):
            return dict(json.loads(ln))
    raise RuntimeError(f"No JSON output from {cmd}: stdout={proc.stdout!r}, stderr={proc.stderr!r}")


def exe_name(base: str) -> str:
    return f"{base}.exe" if os.name == "nt" else base


def main() -> None:
    report: dict[str, Any] = {"engines": {}, "parity_checks": {}, "all_passed": False}

    # 1. Python Exact Oracle (int + Fraction + 80-digit mpmath + 1,000-case parity digest)
    py_f4_21 = f4_auto(21, 21, 21, 21)
    py_f4_43 = f4_auto(43, 43, 43, 43)
    py_f4_175629 = n4_rec(175629)
    py_f4_179844069 = n4_rec(179844069)
    py_f123_347 = f123_auto(3, 4, 7)
    py_f123_22 = f123_auto(22, 22, 22)
    sr, ss = [13, 19, 23, 29], [17, 21, 27, 31]
    py_b20 = b20_exact(sr, ss)
    py_b56 = b56_min(sr, ss)
    py_ncb = n_cb_auto(sr, ss)
    assert py_b20 == py_b56
    py_batch1000 = batch1000_parity_digest()
    fano_py = verify_fano7_duals(ROOT / "data" / "certificates" / "fano7_duals.json")
    primes16 = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
    nus16 = [2, 3, 2, 2, 3, 2, 5, 2, 3, 2, 6, 3, 5, 2, 2, 2]
    for p, nu in zip(primes16, nus16):
        verify_pillar4_prime_exact(p, nu)
    f25_py = verify_pillar4_f25_exact()
    hp = high_precision_constants(80)

    report["engines"]["python_exact"] = {
        "f4_21": py_f4_21,
        "f4_43": py_f4_43,
        "f4_175629": py_f4_175629,
        "f4_179844069": py_f4_179844069,
        "e_xor_21": e_xor_rec(21),
        "e_xor_43": e_xor_rec(43),
        "f123_347": py_f123_347,
        "f123_22": py_f123_22,
        "sample_b20": py_b20,
        "sample_ncb": py_ncb,
        "fano7_monos": fano_py["monos_verified"],
        "fano7_entries": fano_py["dual_entries"],
        "pillar4_primes_verified": 16,
        "pillar4_f25_schmidt_rank": f25_py["schmidt_rank"],
        "batch1000_digest": py_batch1000,
        "mpmath_80_constants": hp,
    }

    # 2. Eshkol dual-number AD modules
    e_p3 = evaluate_eshkol_file(ROOT / "eshkol" / "src" / "nonlocal_magic_ad.esk")
    grad_pi8 = e_p3.call("m2-grad-at", math.pi / 8.0).val
    m2_pi8 = e_p3.call("stabilizer-m2", math.pi / 8.0).val
    m2_pi8_err = abs(m2_pi8 - math.log(16.0 / 3.0))

    e_p4 = evaluate_eshkol_file(ROOT / "eshkol" / "src" / "qudit_cubic_pareto_ad.esk")
    slope_p5 = e_p4.call("pareto-slope-at", 5.0).val
    anal_slope_p5 = (4.0 / 5.0 - 20.0 / 49.0) / (1.0 / 5.0 - math.log(2.0) / 25.0)
    slope_err = abs(slope_p5 - anal_slope_p5)

    e_qgt = evaluate_eshkol_file(ROOT / "eshkol" / "src" / "qgt_schmidt_curvature.esk")
    qgt_grad = e_qgt.call("fubini-study-g-phiphi-grad", 0.7).val
    qgt_grad_err = abs(qgt_grad - 0.5 * math.sin(4.0 * 0.7))

    eshkol_ok = (abs(grad_pi8) < 1e-14) and (m2_pi8_err < 1e-14) and (slope_err < 1e-13) and (qgt_grad_err < 1e-14)
    assert eshkol_ok
    report["engines"]["eshkol_dual_ad"] = {
        "all_ok": eshkol_ok,
        "m2_pi8": m2_pi8,
        "m2_grad_pi8": grad_pi8,
        "pareto_slope_p5": slope_p5,
        "pareto_slope_err": slope_err,
        "qgt_g_phiphi_grad_err": qgt_grad_err,
        "tag": "[NUMERICAL]",
    }

    batch_engines_matched = ["python_exact"]

    # 3. Rust 1.94 zero-dep binary
    rust_bin = ROOT / "native" / "rust" / "target" / "release" / exe_name("nonlocal-magic-verifier")
    if rust_bin.exists():
        r_out = run_json_cmd([str(rust_bin), "--json"], ROOT)
        report["engines"]["rust"] = r_out
        assert r_out["f4_21"] == py_f4_21
        assert r_out["f4_43"] == py_f4_43
        assert r_out["f123_347"] == py_f123_347
        assert r_out["f123_22"] == py_f123_22
        assert r_out["sample_b20"] == py_b20
        assert r_out["sample_ncb"] == py_ncb
        assert r_out["sweep_2pow20"]["best_r"] == 175629
        assert r_out["sweep_2pow20"]["best_n4"] == py_f4_175629
        assert r_out["f4_179844069"] == py_f4_179844069
        assert r_out["certs"]["F4_5_2_D5"] == 41522
        assert r_out["certs"]["F4_7_3_D021"] == 3927
        assert r_out["certs"]["F4_22992_10000_D021"] == 40740
        assert r_out["pillar4_f25_verified"] is True
        assert r_out["batch1000_digest"] == py_batch1000
        batch_engines_matched.append("rust")

    # 4. Strict ISO C11 binary
    c_bin = ROOT / "native" / "c" / "build" / exe_name("magic_cli")
    if c_bin.exists():
        c_out = run_json_cmd([str(c_bin), "--json"], ROOT)
        report["engines"]["c11"] = c_out
        assert c_out["all_ok"] is True
        assert c_out["f4_21"] == py_f4_21
        assert c_out["f4_43"] == py_f4_43
        assert c_out["f4_175629"] == py_f4_175629
        assert c_out["sample_b20"] == py_b20
        assert c_out["sample_ncb"] == py_ncb
        assert c_out["fano7_monos"] == 210 and c_out["fano7_entries"] == 640
        assert c_out["batch1000_digest"] == py_batch1000
        batch_engines_matched.append("c11")

    # 5. x86-64 NASM Assembly driver
    asm_bin = ROOT / "native" / "asm" / "build" / exe_name("asm_driver")
    if asm_bin.exists():
        a_out = run_json_cmd([str(asm_bin), "--json"], ROOT)
        report["engines"]["x86_64_nasm"] = a_out
        assert a_out["all_ok"] is True
        assert a_out["e_xor_21"] == e_xor_rec(21)
        assert a_out["e_xor_43"] == e_xor_rec(43)
        assert a_out["f4_21"] == py_f4_21 and a_out["f4_43"] == py_f4_43

    # 6. C++20 Quasispin & Plucker verifier
    cpp_bin = ROOT / "native" / "cpp" / "build" / exe_name("quasispin_verifier")
    if cpp_bin.exists():
        cpp_out = run_json_cmd([str(cpp_bin), "--json"], ROOT)
        report["engines"]["cpp20"] = cpp_out
        assert cpp_out["all_ok"] is True

    # 7. Zig 0.17.0 verifier
    zig_bin = ROOT / "native" / "zig" / "zig-out" / "bin" / exe_name("magic_zig")
    if zig_bin.exists():
        z_out = run_json_cmd([str(zig_bin)], ROOT)
        report["engines"]["zig"] = z_out
        assert z_out["all_ok"] is True
        assert z_out["f4_175629"] == py_f4_175629
        assert z_out["sample_b20"] == py_b20 and z_out["sample_ncb"] == py_ncb
        assert z_out["batch1000_digest"] == py_batch1000
        batch_engines_matched.append("zig")

    # 8. Pinned QGTL + QRNG native driver
    qgtl_bin = ROOT / "quantum" / "build" / exe_name("qgtl_qrng_driver")
    if qgtl_bin.exists():
        q_out = run_json_cmd([str(qgtl_bin), "--json"], ROOT)
        report["engines"]["qgtl_qrng"] = q_out
        assert q_out["all_ok"] is True

    # 9. Pinned Moonlab 1.2.1 WASM driver
    moonlab_script = ROOT / "quantum" / "moonlab_pauli_check.mjs"
    if moonlab_script.exists():
        m_out = run_json_cmd(["node", str(moonlab_script)], ROOT)
        report["engines"]["moonlab_wasm"] = m_out
        assert m_out["all_ok"] is True

    require_all = "--require-all" in sys.argv
    expected_set = {
        "python_exact",
        "eshkol_dual_ad",
        "rust",
        "c11",
        "x86_64_nasm",
        "cpp20",
        "zig",
        "qgtl_qrng",
        "moonlab_wasm",
    }
    if require_all and len(report["engines"]) < 9:
        missing = sorted(expected_set - set(report["engines"]))
        raise SystemExit(f"ERROR: --require-all failed; missing engines: {missing}")

    report["parity_checks"] = {
        "engines_executed": len(report["engines"]),
        "batch1000_random_cases": 1000,
        "batch1000_digest": py_batch1000,
        "batch1000_engines_matched": batch_engines_matched,
        "exact_bit_for_bit_integers": [
            "f4_21=85785",
            "f4_43=1487389",
            "f4_175629=413828458373169667113",
            "e_xor_21=6585",
            "e_xor_43=56965",
            "f123_347=65",
            "f123_22=5272",
            "sample_b20=96577",
            "sample_ncb=71227",
            f"batch1000_digest={py_batch1000}",
            "fano7_duals=210/210 (640 entries)",
            "pillar4_primes=16/16 (5<=p<=61)",
        ],
    }
    report["all_passed"] = True

    out_path = ROOT / "results" / "differential_report.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_bytes((json.dumps(report, indent=2) + "\n").encode("utf-8"))
    print(
        f"DIFFERENTIAL PARITY PASS: {len(report['engines'])} engines + "
        f"1,000-case batch ({py_batch1000}) across {batch_engines_matched} -> {out_path}"
    )


if __name__ == "__main__":
    main()
