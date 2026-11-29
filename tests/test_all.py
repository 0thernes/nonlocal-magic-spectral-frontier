# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Comprehensive Build Standard v1.2.0 test suite:
A04, A08, B03, B05, B06, B07, B08, B10 (Hypothesis 1,000 cases x 2 core modules),
B11 & B12 (1,000 random cases vs naive brute-force reference oracle + 9-engine parity),
B13 (8/8 real source-code mutation suite), B14, B20 (80-digit mpmath + NaN/Inf/0 edge stability), B21.
"""

from __future__ import annotations

import json
import math
import random
import re
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "python"))
sys.path.insert(0, str(ROOT))

from nonlocal_magic import (  # noqa: E402
    Dual,
    EshkolSecurityError,
    b20_exact,
    b56_min,
    batch1000_parity_digest,
    e_xor_rec,
    evaluate_eshkol_file,
    f2_auto,
    f3_auto,
    f4_auto,
    f123_auto,
    f123_naive6,
    high_precision_constants,
    jacobsthal_odd,
    n4_rec,
    n_cb_auto,
    verify_fano7_duals,
    verify_pillar4_f25_exact,
    verify_pillar4_prime_exact,
)
from nonlocal_magic.eshkol_eval import EshkolEnv  # noqa: E402

from reference.naive_oracle import (  # noqa: E402
    b56_naive,
    f2_naive,
    f3_naive,
    f4_naive,
    f123_naive,
    n_cb_naive,
    pillar4_wh_purity_naive,
)
from scripts.check_tamper import strengthen_challenge  # noqa: E402


# ---------------------------------------------------------------------------
# A04: README Happy-Path & Failure-Path Usage Examples Actually Execute
# ---------------------------------------------------------------------------
def test_A04_readme_usage_and_failure_examples_runnable() -> None:
    r, s = [13, 19, 23, 29], [17, 21, 27, 31]
    assert b20_exact(r, s) == 96577 and n_cb_auto(r, s) == 71227
    assert n4_rec(175629) == 413828458373169667113
    assert verify_pillar4_prime_exact(5, 2)["schmidt_rank"] == 3
    assert verify_pillar4_prime_exact(61, 2)["schmidt_rank"] == 31
    for bad_p, bad_nu in [(3, 2), (7, 2)]:
        with pytest.raises(ValueError):
            verify_pillar4_prime_exact(bad_p, bad_nu)


# ---------------------------------------------------------------------------
# A08: Single Version Source Consistency Across All 8 Manifests
# ---------------------------------------------------------------------------
def test_A08_single_version_consistency() -> None:
    ver = (ROOT / "VERSION").read_text(encoding="utf-8").strip()
    assert re.fullmatch(r"\d+\.\d+\.\d+", ver), f"Invalid semver in VERSION: {ver!r}"

    checks = [
        (ROOT / "pyproject.toml", rf'^version\s*=\s*"{re.escape(ver)}"'),
        (ROOT / "native" / "rust" / "Cargo.toml", rf'^version\s*=\s*"{re.escape(ver)}"'),
        (ROOT / "lean" / "lakefile.toml", rf'^version\s*=\s*"{re.escape(ver)}"'),
        (ROOT / "lean" / "formalization.yaml", rf'^release_version:\s*"{re.escape(ver)}"'),
        (ROOT / "CITATION.cff", rf'^version:\s*"{re.escape(ver)}"'),
        (ROOT / "CHANGELOG.md", rf"^## \[{re.escape(ver)}\]"),
        (ROOT / "README.md", rf"v{re.escape(ver)}"),
    ]
    for path, pattern in checks:
        txt = path.read_text(encoding="utf-8")
        assert re.search(pattern, txt, flags=re.MULTILINE), f"Version {ver} mismatch in {path.relative_to(ROOT)}"


# ---------------------------------------------------------------------------
# B03: Determinism Check (Repeated Seeded Runs Produce Bit-Identical Output)
# ---------------------------------------------------------------------------
def test_B03_determinism_same_seed_identical_hash() -> None:
    d1 = batch1000_parity_digest()
    d2 = batch1000_parity_digest()
    assert d1 == d2
    assert len(d1) == 16


# ---------------------------------------------------------------------------
# B05: Core Falsifiable Mathematical Claims
# ---------------------------------------------------------------------------
def test_B05_pillar1_exact_identities() -> None:
    assert f4_auto(3, 3, 3, 3) == 45
    assert f4_auto(21, 21, 21, 21) == 85785 == n4_rec(21)
    assert f4_auto(43, 43, 43, 43) == 1487389 == n4_rec(43)
    assert 85 * n4_rec(43) < 37 * (43**4)
    assert n4_rec(175629) == 413828458373169667113
    assert 85 * n4_rec(175629) < 37 * (175629**4)
    assert n4_rec(179844069) == 455008928643454880630089019579769
    assert 2299135466980 * n4_rec(179844069) < 1000000000000 * (179844069**4)
    # Exact j=1 decoupling spot checks: F3(a0, a1, a2) == a0 * F2(a1, a2) and F4(a0, a1, a2, a3) == a0 * F123(a1, a2, a3)
    assert f3_auto(3, 5, 7) == 3 * f2_auto(5, 7)
    assert f4_auto(3, 5, 6, 7) == 3 * f123_auto(5, 6, 7)
    for k in range(9):
        jk = jacobsthal_odd(k)
        ek = e_xor_rec(jk)
        nk = n4_rec(jk)
        assert 945 * ek + 84 * (16 ** (k + 1) - 1) == 25 * (64 ** (k + 1) - 1) + 210 * (4 ** (k + 1) - 1)
        assert 48195 * nk + 952 * (64 ** (k + 1) - 1) + 35938 * (4 ** (k + 1) - 1) == (
            259 * (256 ** (k + 1) - 1) + 9996 * (16 ** (k + 1) - 1)
        )


def test_B05_pillar2_fano7_all_210_duals() -> None:
    res = verify_fano7_duals(ROOT / "data" / "certificates" / "fano7_duals.json")
    assert res["monos_verified"] == 210
    assert res["dual_entries"] == 640
    assert res["wit_no_pair5_gap"] == Fraction(1, 2)
    assert res["wit_no_blossom6_gap"] == Fraction(1, 2)


def test_B05_pillar4_all_16_primes() -> None:
    primes = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
    nus = [2, 3, 2, 2, 3, 2, 5, 2, 3, 2, 6, 3, 5, 2, 2, 2]
    for p, nu in zip(primes, nus):
        res = verify_pillar4_prime_exact(p, nu)
        assert res["schmidt_rank"] == (p + 1) // 2
        assert res["stabilizer_purity_frac"] == Fraction(2 * p * p - 1, p**4)
        assert res["schmidt_purity_frac"] == Fraction(2 * p - 1, p * p)
    f25 = verify_pillar4_f25_exact()
    assert f25["schmidt_rank"] == 13
    assert f25["stabilizer_purity_frac"] == Fraction(1249, 390625)
    assert f25["schmidt_purity_frac"] == Fraction(49, 625)
    assert f25["stabilizer_purity_frac"] < f25["tensor5_purity_frac"]


# ---------------------------------------------------------------------------
# B06: Negative, Boundary & DoS Hardening Tests
# ---------------------------------------------------------------------------
def test_B06_negative_and_boundary_inputs() -> None:
    with pytest.raises(ValueError):
        f4_auto(-1, 1, 1, 1)
    with pytest.raises(ValueError):
        b20_exact([1, 2, 3], [1, 2, 3, 4])
    with pytest.raises(ValueError):
        n_cb_auto([1, 2, 3, 4], [1, 2])
    with pytest.raises(ValueError):
        verify_pillar4_prime_exact(3, 2)  # p=3 degenerate!
    with pytest.raises(ValueError):
        verify_pillar4_prime_exact(9, 2)  # composite!
    with pytest.raises(ValueError):
        verify_pillar4_prime_exact(5, 1)  # nu=1 is a square mod 5!
    with pytest.raises(ValueError):
        verify_pillar4_prime_exact(7, 2)  # nu=2 = 3^2 is a square mod 7!
    assert f4_auto(0, 0, 0, 0) == 0
    assert f4_auto(1, 1, 1, 1) == 1
    assert f2_auto(1, 1) == 1


def test_B06_eshkol_dos_guards() -> None:
    env = EshkolEnv()
    with pytest.raises(EshkolSecurityError):
        env.load_source("(" * 80 + "1" + ")" * 80)
    with pytest.raises(EshkolSecurityError):
        env.load_source("1 " * 5000)
    with pytest.raises(EshkolSecurityError):
        env.load_source("(+ 1 2")
    with pytest.raises(EshkolSecurityError):
        env.load_source(")")
    env2 = EshkolEnv()
    env2.load_source("(define (loop x) (loop (+ x 1)))")
    with pytest.raises(EshkolSecurityError):
        env2.call("loop", 0.0)
    with pytest.raises(ZeroDivisionError):
        _ = Dual(1.0, 1.0) / Dual(0.0, 0.0)


# ---------------------------------------------------------------------------
# B07: Named Regression Tests for Logged Hardening Findings (H-002 .. H-005)
# ---------------------------------------------------------------------------
def test_B07_regression_H002_three_kink_concavity_counterexample() -> None:
    x = [5, 5, 4, 2, 2, 2]
    assert x == sorted(x, reverse=True)
    assert max(x) <= 5
    assert sum(x) == 20
    assert sum(x[:4]) <= 16
    assert sum(x[:3]) == 14 > 13


def test_B07_regression_H003_exact_7constraint_f123() -> None:
    assert f123_naive6(3, 4, 7) == 69
    assert f123_auto(3, 4, 7) == 65
    assert f4_auto(1, 3, 4, 7) == 65
    assert f123_auto(22, 22, 22) == 5272
    assert 2 * 5272 < 22**3


def test_B07_regression_H004_half_open_dyadic_boundary() -> None:
    data = json.loads((ROOT / "data" / "certificates" / "F4_K3_D3.json").read_text(encoding="utf-8"))
    checked = 0

    def walk(node: Any) -> None:
        nonlocal checked
        if node is None:
            return
        if node[0] == "L":
            l_v, u_v, fl = node[1], node[2], node[3]
            assert f4_auto(*l_v) == fl
            pu = u_v[0] * u_v[1] * u_v[2] * u_v[3]
            assert pu <= 3 * fl
            checked += 1
        else:
            walk(node[4])
            walk(node[5])

    for r in data["roots"]:
        walk(r["tree"])
    assert checked == 2769


def test_B07_regression_H005_ncb_variable_ordering() -> None:
    sr, ss = [13, 19, 23, 29], [17, 21, 27, 31]
    assert b20_exact(sr, ss) == 96577 == b56_min(sr, ss)
    assert n_cb_auto(sr, ss) == 71227


# ---------------------------------------------------------------------------
# B08: Reviewed Golden Snapshots (tests/golden/core_observables.json + Certificates + Axioms)
# ---------------------------------------------------------------------------
def test_B08_golden_certificates_observables_and_axioms() -> None:
    golden = json.loads((ROOT / "tests" / "golden" / "core_observables.json").read_text(encoding="utf-8"))
    assert f4_auto(21, 21, 21, 21) == golden["f4_21"]
    assert f4_auto(43, 43, 43, 43) == golden["f4_43"]
    assert n4_rec(175629) == golden["f4_175629"]
    assert n4_rec(179844069) == golden["f4_179844069"]
    assert e_xor_rec(21) == golden["e_xor_21"]
    assert e_xor_rec(43) == golden["e_xor_43"]
    assert f123_auto(3, 4, 7) == golden["f123_347"]
    assert f123_auto(22, 22, 22) == golden["f123_22"]
    assert b20_exact([13, 19, 23, 29], [17, 21, 27, 31]) == golden["sample_b20"]
    assert n_cb_auto([13, 19, 23, 29], [17, 21, 27, 31]) == golden["sample_ncb"]
    assert batch1000_parity_digest() == golden["batch1000_digest"]

    for fname, n_leaves in golden["certificate_leaves"].items():
        d = json.loads((ROOT / "data" / "certificates" / fname).read_text(encoding="utf-8"))
        assert d["stats"]["leaves"] == n_leaves

    ax_file = ROOT / "results" / "lean_axioms.txt"
    assert ax_file.exists()
    txt = ax_file.read_text(encoding="utf-8")
    for forbidden in ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler", "_native"):
        assert forbidden not in txt
    assert "NonlocalMagic.Solution.t1_universal_gap_log2_seven_thirds" in txt
    assert "NonlocalMagic.Solution.t1_universal_gap_log2_three" in txt
    assert "NonlocalMagic.Palomar.p1_universal_gap_c1_le_log2_7_3" in txt
    assert "NonlocalMagic.Palomar.p1_exact_j1_decoupling" in txt
    assert "NonlocalMagic.NonVacuity.pillar4_f25_nonvacuous" in txt


# ---------------------------------------------------------------------------
# B10: Genuine Hypothesis Property-Based Tests (>= 1,000 Cases per Core Module!)
# ---------------------------------------------------------------------------
@settings(max_examples=1000, derandomize=True, deadline=None)
@given(
    r=st.lists(st.integers(min_value=1, max_value=128), min_size=4, max_size=4),
    s=st.lists(st.integers(min_value=1, max_value=128), min_size=4, max_size=4),
    deltas=st.lists(st.integers(min_value=0, max_value=8), min_size=4, max_size=4),
)
def test_B10_hypothesis_oracle_1000(r: list[int], s: list[int], deltas: list[int]) -> None:
    b20 = b20_exact(r, s)
    b56 = b56_min(r, s)
    ncb = n_cb_auto(r, s)
    assert b20 == b56
    assert b20 <= 3 * ncb
    assert 2 * b20 <= 5 * ncb

    a = sorted(r)
    b = sorted(x + d for x, d in zip(a, deltas))
    assert f4_auto(*a) <= f4_auto(*b)
    assert f123_auto(a[1], a[2], a[3]) == f4_auto(1, a[1], a[2], a[3])


@settings(max_examples=1000, derandomize=True, deadline=None)
@given(
    x=st.floats(min_value=-5.0, max_value=5.0, allow_nan=False, allow_infinity=False),
    y=st.floats(min_value=0.25, max_value=5.0, allow_nan=False, allow_infinity=False),
    dx=st.floats(min_value=-2.0, max_value=2.0, allow_nan=False, allow_infinity=False),
    dy=st.floats(min_value=-2.0, max_value=2.0, allow_nan=False, allow_infinity=False),
)
def test_B10_hypothesis_eshkol_1000(x: float, y: float, dx: float, dy: float) -> None:
    u = Dual(x, dx)
    v = Dual(y, dy)
    # Exact Leibniz product rule: (u*v)' = u'v + u*v'
    prod = u * v
    assert math.isclose(prod.val, x * y, rel_tol=1e-12, abs_tol=1e-12)
    assert math.isclose(prod.dot, dx * y + x * dy, rel_tol=1e-12, abs_tol=1e-12)
    # Exact quotient rule: (u/v)' = (u'v - u*v') / v^2
    quot = u / v
    assert math.isclose(quot.val, x / y, rel_tol=1e-12, abs_tol=1e-12)
    assert math.isclose(quot.dot, (dx * y - x * dy) / (y * y), rel_tol=1e-12, abs_tol=1e-12)
    # Exact chain rule via EshkolEnv: d/dt sin(t^2) = 2*t*cos(t^2)
    env = EshkolEnv()
    env.load_source("(define (f t) (sin (* t t)))")
    deriv_res = env.eval_expr(["deriv", "f", Dual(x, 0.0)], env.globals, 0)
    assert math.isclose(deriv_res.val, 2.0 * x * math.cos(x * x), rel_tol=1e-11, abs_tol=1e-11)


# ---------------------------------------------------------------------------
# B11 & B12: 1,000-Random-Case Differential Parity vs Brute-Force Reference Oracle + 9-Engine Report
# ---------------------------------------------------------------------------
def test_B11_B12_differential_1000_vs_naive_reference() -> None:
    rng = random.Random(20261127)
    for _ in range(1000):
        r = [rng.randint(1, 8) for _ in range(4)]
        s = [rng.randint(1, 8) for _ in range(4)]
        assert b20_exact(r, s) == b56_naive(r, s)
        assert n_cb_auto(r, s) == n_cb_naive(r, s)
        a = sorted(r)
        assert f4_auto(*a) == f4_naive(*a)
        assert f123_auto(a[1], a[2], a[3]) == f123_naive(a[1], a[2], a[3])
        assert f3_auto(a[0], a[1], a[2]) == f3_naive(a[0], a[1], a[2])
        assert f2_auto(a[2], a[3]) == f2_naive(a[2], a[3])

    # Pillar IV literal brute-force O(p^6) Weyl-Heisenberg purity check at p = 5, nu = 2
    xi2_naive = pillar4_wh_purity_naive(5, 2)
    assert abs(xi2_naive - 49.0 / 625.0) < 1e-12

    # Assert full 9-engine differential report & 1,000-case cross-language digest parity
    rep_path = ROOT / "results" / "differential_report.json"
    assert rep_path.exists()
    rep = json.loads(rep_path.read_text(encoding="utf-8"))
    assert rep["all_passed"] is True
    assert rep["parity_checks"]["engines_executed"] == 9
    assert rep["parity_checks"]["batch1000_random_cases"] == 1000
    assert rep["parity_checks"]["batch1000_digest"] == batch1000_parity_digest()
    assert set(rep["parity_checks"]["batch1000_engines_matched"]) == {"python_exact", "rust", "c11", "zig"}


# ---------------------------------------------------------------------------
# B13: Genuine Source-Code Mutation Suite (8/8 Real Code Mutants Killed = 100%)
# ---------------------------------------------------------------------------
def _exec_mutated(src: str, target: str, replacement: str) -> dict[str, Any]:
    assert target in src, f"Mutation target not found: {target!r}"
    mutated = src.replace(target, replacement, 1)
    ns: dict[str, Any] = {}
    exec(compile(mutated, "<mutant>", "exec"), ns)
    return ns


def test_B13_real_source_mutation_suite_all_killed() -> None:
    oracle_src = (ROOT / "python" / "nonlocal_magic" / "oracle.py").read_text(encoding="utf-8")
    eshkol_src = (ROOT / "python" / "nonlocal_magic" / "eshkol_eval.py").read_text(encoding="utf-8")

    killed = 0
    total = 8

    # Mutant 1: break exact 7-constraint F123 by dropping 7th vector 0b111
    m1 = _exec_mutated(
        oracle_src,
        "[0b001, 0b010, 0b100, 0b011, 0b101, 0b110, 0b111],\n        [0, 1, 2, 1, 2, 2, 2],",
        "[0b001, 0b010, 0b100, 0b011, 0b101, 0b110],\n        [0, 1, 2, 1, 2, 2],",
    )
    if m1["f123_auto"](3, 4, 7) != 65:
        killed += 1

    # Mutant 2: flip parity mask bit in _run_auto (`& 1` -> `== 0`)
    m2 = _exec_mutated(oracle_src, 'if bin(cv & tau).count("1") & 1:', 'if bin(cv & tau).count("1") == 0:')
    if m2["f4_auto"](21, 21, 21, 21) != 85785:
        killed += 1

    # Mutant 3: break B20 term (`r1 * s1 * m2 * m3` -> `r1 * s1 * m2 * m2`)
    m3 = _exec_mutated(oracle_src, "r1 * s1 * m2 * m3,", "r1 * s1 * m2 * m2,")
    if m3["b20_exact"]([100, 1, 5, 2], [100, 1, 5, 2]) != b56_min([100, 1, 5, 2], [100, 1, 5, 2]):
        killed += 1

    # Mutant 4: break non-symmetric s-ordering in n_cb_auto (reproducing Finding H-005)
    m4 = _exec_mutated(oracle_src, "[0, 1, 2, 3, 4, 5, 6, 7],", "[0, 1, 2, 3, 5, 4, 6, 7],")
    if m4["n_cb_auto"]([13, 19, 23, 29], [17, 21, 27, 31]) != 71227:
        killed += 1

    # Mutant 5: weaken verify_pillar4_prime_exact prime lower bound `p < 5` -> `p < 3`
    m5 = _exec_mutated(oracle_src, "if p < 5 or any(", "if p < 3 or any(")
    try:
        m5["verify_pillar4_prime_exact"](3, 2)
        killed += 1  # Mutant failed to reject p=3 -> caught by negative test!
    except ValueError:
        pass

    # Mutant 6: break Fano-7 dual objective check `== scale * cb_val` -> `<= scale * cb_val + 100`
    m6 = _exec_mutated(
        oracle_src,
        "assert sum(w * rhs[r] for r, w in duals) == scale * cb_val",
        "assert sum(w * rhs[r] for r, w in duals) <= scale * cb_val + 100",
    )
    orig = json.loads((ROOT / "data" / "certificates" / "fano7_duals.json").read_text(encoding="utf-8"))
    target_cert = next(c for c in orig["certs"] if c["duals"])
    target_cert["duals"][0][1] += 1
    tmp_bad = ROOT / "tests" / "_tmp_mutant6.json"
    try:
        tmp_bad.write_text(json.dumps(orig), encoding="utf-8")
        try:
            m6["verify_fano7_duals"](tmp_bad)
            killed += 1  # Mutant silently accepted corrupted certificate -> caught by B21!
        except AssertionError:
            pass
    finally:
        if tmp_bad.exists():
            tmp_bad.unlink()

    # Mutant 7: break Dual.__mul__ Leibniz rule (`+` -> `-`)
    m7 = _exec_mutated(
        eshkol_src,
        "return Dual(self.val * o.val, self.dot * o.val + self.val * o.dot)",
        "return Dual(self.val * o.val, self.dot * o.val - self.val * o.dot)",
    )
    d_mut = m7["Dual"](2.0, 1.0) * m7["Dual"](3.0, 1.0)
    if d_mut.dot != 5.0:
        killed += 1

    # Mutant 8: break EshkolEnv recursion depth guard (`MAX_EXPR_DEPTH` -> `1000000`)
    m8 = _exec_mutated(eshkol_src, "MAX_EXPR_DEPTH = 64", "MAX_EXPR_DEPTH = 1000000")
    env_m8 = m8["EshkolEnv"]()
    deep_valid_expr = "(+ 0 " * 80 + "1" + ")" * 80
    with pytest.raises(EshkolSecurityError):
        EshkolEnv().load_source(deep_valid_expr)
    try:
        env_m8.load_source(deep_valid_expr)
        killed += 1  # Mutant silently accepted depth-80 payload -> caught by B06!
    except m8["EshkolSecurityError"]:
        pass

    assert killed == total, f"Mutation suite killed {killed}/{total} mutants; expected 100%"


# ---------------------------------------------------------------------------
# B14: Metamorphic Relations
# ---------------------------------------------------------------------------
def test_B14_metamorphic_symmetries_and_scaling() -> None:
    a0, a1, a2, a3 = 5, 9, 13, 21
    f4_base = f4_auto(a0, a1, a2, a3)
    f3_base = f3_auto(a0, a1, a2)
    f2_base = f2_auto(a2, a3)
    for k in (1, 2, 3):
        s = 1 << k
        assert f4_auto(a0 * s, a1 * s, a2 * s, a3 * s) == (s**4) * f4_base
        assert f3_auto(a0 * s, a1 * s, a2 * s) == (s**3) * f3_base
        assert f2_auto(a2 * s, a3 * s) == (s**2) * f2_base

    r, s_vec = [7, 11, 15, 19], [9, 13, 17, 23]
    b0, n0 = b20_exact(r, s_vec), n_cb_auto(r, s_vec)
    assert b20_exact(s_vec, r) == b0 and n_cb_auto(s_vec, r) == n0
    r_uv, s_uv = [r[0], r[2], r[1], r[3]], [s_vec[0], s_vec[2], s_vec[1], s_vec[3]]
    assert b20_exact(r_uv, s_uv) == b0 and n_cb_auto(r_uv, s_uv) == n0
    r_sh = [r[1], r[0], r[3], r[2]]
    assert b20_exact(r_sh, s_vec) == b0 and n_cb_auto(r_sh, s_vec) == n0


# ---------------------------------------------------------------------------
# B20: 80-Digit Arbitrary-Precision Reference & Floating-Point Edge Values
# ---------------------------------------------------------------------------
def test_B20_mpmath_80_digit_and_edge_values() -> None:
    hp = high_precision_constants(80)
    assert len(hp) == 13
    for name, info in hp.items():
        assert info["float64_abs_err"] < 1e-15, f"{name} exceeded float64 ulp tolerance: {info}"

    # Edge values: 0.0, -0.0, subnormal/tiny, NaN, +Inf, -Inf in Dual arithmetic & Eshkol functions
    z_pos = Dual(0.0, 1.0)
    z_neg = Dual(-0.0, 1.0)
    assert (z_pos + z_neg).val == 0.0
    assert (Dual(1e-300, 1.0) * Dual(2.0, 0.0)).val == 2e-300
    assert math.isnan((Dual(float("nan"), 1.0) + Dual(1.0, 0.0)).val)
    assert math.isinf((Dual(float("inf"), 0.0) + Dual(1.0, 0.0)).val)
    assert math.isinf((Dual(float("-inf"), 0.0) + Dual(1.0, 0.0)).val)
    env = EshkolEnv()
    with pytest.raises(ValueError):
        env.call("log", 0.0)
    with pytest.raises(ValueError):
        env.call("log", -1.0)
    with pytest.raises(ValueError):
        env.call("sqrt", -1.0)
    assert env.call("sqrt", 0.0) == Dual(0.0, 0.0)
    e_ad = evaluate_eshkol_file(ROOT / "eshkol" / "src" / "nonlocal_magic_ad.esk")
    assert abs(e_ad.call("m2-grad-at", math.pi / 8.0).val) < 1e-14


# ---------------------------------------------------------------------------
# B21: Failure Injection (Corrupted Certificates Must Be Rejected)
# ---------------------------------------------------------------------------
def test_B21_failure_injection_corrupted_fano7(tmp_path: Path) -> None:
    orig = json.loads((ROOT / "data" / "certificates" / "fano7_duals.json").read_text(encoding="utf-8"))
    bad1 = json.loads(json.dumps(orig))
    target_cert = next(c for c in bad1["certs"] if c["duals"])
    target_cert["duals"][0][1] += 1
    p1 = tmp_path / "bad_weight.json"
    p1.write_text(json.dumps(bad1), encoding="utf-8")
    with pytest.raises(AssertionError):
        verify_fano7_duals(p1)

    bad2 = json.loads(json.dumps(orig))
    bad2["certs"][5]["cb_val"] += 1
    p2 = tmp_path / "bad_cb.json"
    p2.write_text(json.dumps(bad2), encoding="utf-8")
    with pytest.raises(AssertionError):
        verify_fano7_duals(p2)

    p3 = tmp_path / "truncated.json"
    p3.write_text("{truncated", encoding="utf-8")
    with pytest.raises(json.JSONDecodeError):
        verify_fano7_duals(p3)


def test_tamper_strengthens_only_the_exported_rank_inequality() -> None:
    original = (ROOT / "lean" / "PalomarChallenge.lean").read_text(encoding="utf-8")
    mutated = strengthen_challenge(original)
    changes = [(a, b) for a, b in zip(original, mutated) if a != b]
    assert len(original) == len(mutated)
    assert changes == [("7", "6")]
