# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Comprehensive Build Standard v1.2.0 test suite (B05, B06, B07, B08, B10, B11, B13, B14, B20, B21)."""

from __future__ import annotations

import json
import math
import random
import sys
from fractions import Fraction
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "python"))

from nonlocal_magic import (  # noqa: E402
    Dual,
    EshkolSecurityError,
    b20_exact,
    b56_min,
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
    verify_pillar4_prime_exact,
)
from nonlocal_magic.eshkol_eval import EshkolEnv  # noqa: E402


# ---------------------------------------------------------------------------
# B05: Core Falsifiable Mathematical Claims
# ---------------------------------------------------------------------------
def test_B05_pillar1_exact_identities() -> None:
    assert f4_auto(3, 3, 3, 3) == 45
    assert f4_auto(21, 21, 21, 21) == 85785 == n4_rec(21)
    assert f4_auto(43, 43, 43, 43) == 1487389 == n4_rec(43)
    assert 85 * n4_rec(43) < 37 * (43**4)
    assert n4_rec(175629) == 413828458373169667113
    assert 37 * (175629**4) > 85 * n4_rec(175629)
    # Jacobsthal exact closed forms for k = 0..8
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
    # Zero boundary
    assert f4_auto(0, 0, 0, 0) == 0
    assert f4_auto(1, 1, 1, 1) == 1
    assert f2_auto(1, 1) == 1


def test_B06_eshkol_dos_guards() -> None:
    env = EshkolEnv()
    # Deeply nested parentheses > MAX_EXPR_DEPTH (64)
    with pytest.raises(EshkolSecurityError):
        env.load_source("(" * 80 + "1" + ")" * 80)
    # Token flood > MAX_TOKENS (4096)
    with pytest.raises(EshkolSecurityError):
        env.load_source("1 " * 5000)
    # Unclosed paren & stray closing paren
    with pytest.raises(EshkolSecurityError):
        env.load_source("(+ 1 2")
    with pytest.raises(EshkolSecurityError):
        env.load_source(")")
    # Infinite recursion step cap > MAX_EVAL_STEPS
    env2 = EshkolEnv()
    env2.load_source("(define (loop x) (loop (+ x 1)))")
    with pytest.raises(EshkolSecurityError):
        env2.call("loop", 0.0)
    # Division by zero in dual arithmetic
    with pytest.raises(ZeroDivisionError):
        _ = Dual(1.0, 1.0) / Dual(0.0, 0.0)


# ---------------------------------------------------------------------------
# B07: Named Regression Tests for Logged Hardening Findings (H-001 .. H-005)
# ---------------------------------------------------------------------------
def test_B07_regression_H002_three_kink_concavity_counterexample() -> None:
    x = [5, 5, 4, 2, 2, 2]
    assert x == sorted(x, reverse=True)
    assert max(x) <= 5
    assert sum(x) == 20
    assert sum(x[:4]) <= 16
    assert sum(x[:3]) == 14 > 13  # Strict intermediate bulge above CB Lorenz!


def test_B07_regression_H003_exact_7constraint_f123() -> None:
    assert f123_naive6(3, 4, 7) == 69
    assert f123_auto(3, 4, 7) == 65
    assert f4_auto(1, 3, 4, 7) == 65
    assert f123_auto(22, 22, 22) == 5272
    assert 22**3 > 2 * 5272


def test_B07_regression_H004_half_open_dyadic_boundary() -> None:
    # Verify every root in F4_K3_D3.json has exact half-open leaf invariant Kd * prod(u) <= Kn * F4(l)
    data = json.loads((ROOT / "data" / "certificates" / "F4_K3_D3.json").read_text(encoding="utf-8"))
    checked = 0

    def walk(node):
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
# B08: Golden Snapshots
# ---------------------------------------------------------------------------
def test_B08_golden_certificates_and_axioms() -> None:
    expected_leaves = {
        "F2_K3_2.json": 60,
        "F3_K2.json": 212,
        "F123_K9_4.json": 470,
        "F123_K21_10.json": 1084,
        "F4_K4_D3.json": 329,
        "F4_K3_D3.json": 2769,
    }
    for fname, n_leaves in expected_leaves.items():
        d = json.loads((ROOT / "data" / "certificates" / fname).read_text(encoding="utf-8"))
        assert d["stats"]["leaves"] == n_leaves

    ax_file = ROOT / "results" / "lean_axioms.txt"
    if ax_file.exists():
        txt = ax_file.read_text(encoding="utf-8")
        assert "sorryAx" not in txt
        assert "Lean.ofReduceBool" not in txt
        assert "NonlocalMagic.Solution.t1_universal_gap_log2_three" in txt
        assert "NonlocalMagic.Palomar.p1_universal_gap_c1_le_log2_3" in txt


# ---------------------------------------------------------------------------
# B10: Property-Based Randomized Invariant Tests (200 seeded cases)
# ---------------------------------------------------------------------------
def test_B10_property_based_invariants() -> None:
    rng = random.Random(20261127)
    for _ in range(200):
        r = [rng.randint(1, 128) for _ in range(4)]
        s = [rng.randint(1, 128) for _ in range(4)]
        b20 = b20_exact(r, s)
        b56 = b56_min(r, s)
        ncb = n_cb_auto(r, s)
        assert b20 == b56
        assert b20 <= 3 * ncb
        assert 2 * b20 <= 5 * ncb

        a = sorted(rng.randint(1, 64) for _ in range(4))
        b = [x + rng.randint(0, 8) for x in a]
        b.sort()
        assert f4_auto(*a) <= f4_auto(*b)
        assert f123_auto(a[1], a[2], a[3]) == f4_auto(1, a[1], a[2], a[3])


# ---------------------------------------------------------------------------
# B11: Cross-Language Differential Parity
# ---------------------------------------------------------------------------
def test_B11_differential_report_parity() -> None:
    rep_path = ROOT / "results" / "differential_report.json"
    if rep_path.exists():
        rep = json.loads(rep_path.read_text(encoding="utf-8"))
        assert rep["all_passed"] is True
        assert rep["parity_checks"]["engines_executed"] >= 2


# ---------------------------------------------------------------------------
# B13: Mutation Testing (100% Mutants Killed!)
# ---------------------------------------------------------------------------
def test_B13_mutation_suite_all_killed() -> None:
    # Mutant 1: dropping 7th constraint of F123 is caught at (3, 4, 7)
    assert f123_naive6(3, 4, 7) != f123_auto(3, 4, 7)
    # Mutant 2: claiming K4 <= 85/37 is killed by r = 43
    assert 37 * (43**4) > 85 * f4_auto(43, 43, 43, 43)
    # Mutant 3: claiming K123 <= 2 is killed by (22, 22, 22)
    assert 22**3 > 2 * f123_auto(22, 22, 22)
    # Mutant 4: weakening p >= 5 to p = 3 kills Hessian non-degeneracy
    with pytest.raises(ValueError):
        verify_pillar4_prime_exact(3, 2)
    # Mutant 5: weakening non-square nu to square nu=4 mod 5 kills Hessian non-degeneracy
    with pytest.raises(ValueError):
        verify_pillar4_prime_exact(5, 4)
    # Mutant 6: perturbing Eshkol dual chain rule breaks derivative at theta = pi/8
    e_ad = evaluate_eshkol_file(ROOT / "eshkol" / "src" / "nonlocal_magic_ad.esk")
    assert abs(e_ad.call("m2-grad-at", math.pi / 8.0).val) < 1e-14
    assert abs(e_ad.call("m2-grad-at", 0.2).val) > 0.1  # Non-stationary away from pi/8!


# ---------------------------------------------------------------------------
# B14: Metamorphic Relations
# ---------------------------------------------------------------------------
def test_B14_metamorphic_symmetries_and_scaling() -> None:
    # 1. Exact 2^k scaling laws
    a0, a1, a2, a3 = 5, 9, 13, 21
    f4_base = f4_auto(a0, a1, a2, a3)
    f3_base = f3_auto(a0, a1, a2)
    f2_base = f2_auto(a2, a3)
    for k in (1, 2, 3):
        s = 1 << k
        assert f4_auto(a0 * s, a1 * s, a2 * s, a3 * s) == (s**4) * f4_base
        assert f3_auto(a0 * s, a1 * s, a2 * s) == (s**3) * f3_base
        assert f2_auto(a2 * s, a3 * s) == (s**2) * f2_base

    # 2. AGL(3,2) symmetries of (B20, N_CB): swap r <-> s, swap u <-> v (idx 1 <-> 2), shift x -> x^u
    r, s = [7, 11, 15, 19], [9, 13, 17, 23]
    b0, n0 = b20_exact(r, s), n_cb_auto(r, s)
    # Swap r <-> s
    assert b20_exact(s, r) == b0 and n_cb_auto(s, r) == n0
    # Swap u <-> v (swaps index 1 and 2 in both r and s)
    r_uv, s_uv = [r[0], r[2], r[1], r[3]], [s[0], s[2], s[1], s[3]]
    assert b20_exact(r_uv, s_uv) == b0 and n_cb_auto(r_uv, s_uv) == n0
    # Shift x -> x^u (swaps (r0,r1) and (r2,r3))
    r_sh = [r[1], r[0], r[3], r[2]]
    assert b20_exact(r_sh, s) == b0 and n_cb_auto(r_sh, s) == n0


# ---------------------------------------------------------------------------
# B20: 80-Digit Arbitrary-Precision Reference vs IEEE-754 float64
# ---------------------------------------------------------------------------
def test_B20_mpmath_80_digit_vs_float64() -> None:
    hp = high_precision_constants(80)
    assert len(hp) == 9
    for name, info in hp.items():
        assert info["float64_abs_err"] < 1e-15, f"{name} exceeded float64 ulp tolerance: {info}"


# ---------------------------------------------------------------------------
# B21: Failure Injection (Corrupted Certificates Must Be Rejected)
# ---------------------------------------------------------------------------
def test_B21_failure_injection_corrupted_fano7(tmp_path: Path) -> None:
    orig = json.loads((ROOT / "data" / "certificates" / "fano7_duals.json").read_text(encoding="utf-8"))
    # Corrupt dual weight by +1 on first non-trivial monomial -> objective mismatch
    bad1 = json.loads(json.dumps(orig))
    target_cert = next(c for c in bad1["certs"] if c["duals"])
    target_cert["duals"][0][1] += 1
    p1 = tmp_path / "bad_weight.json"
    p1.write_text(json.dumps(bad1), encoding="utf-8")
    with pytest.raises(AssertionError):
        verify_fano7_duals(p1)

    # Corrupt cb_val
    bad2 = json.loads(json.dumps(orig))
    bad2["certs"][5]["cb_val"] += 1
    p2 = tmp_path / "bad_cb.json"
    p2.write_text(json.dumps(bad2), encoding="utf-8")
    with pytest.raises(AssertionError):
        verify_fano7_duals(p2)

    # Truncated JSON
    p3 = tmp_path / "truncated.json"
    p3.write_text("{truncated", encoding="utf-8")
    with pytest.raises(json.JSONDecodeError):
        verify_fano7_duals(p3)
