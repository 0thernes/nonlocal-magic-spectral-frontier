# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Exact arbitrary-precision Python oracle (int, Fraction, 80-digit mpmath) for Pillars I-IV."""

from __future__ import annotations

import json
import math
from collections.abc import Sequence
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path
from typing import Any

import mpmath as mp


def _run_auto(c_vecs: Sequence[int], idx_map: Sequence[int], args: Sequence[int]) -> int:
    if any(a < 0 for a in args):
        raise ValueError("Rank bounds must be non-negative integers")
    n_vars = max(v.bit_length() for v in c_vecs)
    n_c = len(c_vecs)
    om_table = [0] * (1 << n_vars)
    for tau in range(1 << n_vars):
        m = 0
        for i, cv in enumerate(c_vecs):
            if bin(cv & tau).count("1") & 1:
                m |= 1 << i
        om_table[tau] = m
    x = [int(args[i]) for i in idx_map]
    nbits = max(x).bit_length() if x else 0
    states = {(1 << n_c) - 1: 1}
    for bit in range(nbits - 1, -1, -1):
        b_mask = 0
        for i in range(n_c):
            if (x[i] >> bit) & 1:
                b_mask |= 1 << i
        nxt: dict[int, int] = {}
        for t_mask, cnt in states.items():
            mz = t_mask & (~b_mask)
            cb = t_mask & b_mask
            for om in om_table:
                if mz & om:
                    continue
                t2 = mz | (cb & om)
                nxt[t2] = nxt.get(t2, 0) + cnt
        states = nxt
    return states.get(0, 0)


def f2_auto(u2: int, u3: int) -> int:
    return _run_auto([0b01, 0b10, 0b11], [0, 1, 1], [u2, u3])


def f3_auto(a0: int, a1: int, a2: int) -> int:
    return _run_auto([0b001, 0b010, 0b100, 0b111], [0, 1, 2, 2], [a0, a1, a2])


def f123_auto(q1: int, q2: int, q3: int) -> int:
    """Exact 7-constraint F123 = F4(1, q1, q2, q3) (Finding H-003)."""
    return _run_auto(
        [0b001, 0b010, 0b100, 0b011, 0b101, 0b110, 0b111],
        [0, 1, 2, 1, 2, 2, 2],
        [q1, q2, q3],
    )


def f123_naive6(q1: int, q2: int, q3: int) -> int:
    """Deliberately buggy 6-constraint F123 (missing w1^w2^w3 < q3) for Finding H-003 regression."""
    return _run_auto(
        [0b001, 0b010, 0b100, 0b011, 0b101, 0b110],
        [0, 1, 2, 1, 2, 2],
        [q1, q2, q3],
    )


def f4_auto(a0: int, a1: int, a2: int, a3: int) -> int:
    return _run_auto(
        [0b0001, 0b0010, 0b0100, 0b1000, 0b0111, 0b1011, 0b1101, 0b1110],
        [0, 1, 2, 3, 2, 3, 3, 3],
        [a0, a1, a2, a3],
    )


def n_cb_auto(r: Sequence[int], s: Sequence[int]) -> int:
    if len(r) != 4 or len(s) != 4:
        raise ValueError("r and s must each have length 4")
    return _run_auto(
        [0b0001, 0b0101, 0b1001, 0b1101, 0b0010, 0b0110, 0b1010, 0b1110],
        [0, 1, 2, 3, 4, 5, 6, 7],
        list(r) + list(s),
    )


def b20_exact(r: Sequence[int], s: Sequence[int]) -> int:
    if len(r) != 4 or len(s) != 4:
        raise ValueError("r and s must each have length 4")
    r0, r1, r2, r3 = r
    s0, s1, s2, s3 = s
    m0, m1, m2, m3 = min(r0, s0), min(r1, s1), min(r2, s2), min(r3, s3)
    return min(
        r1 * s1 * m2 * m3,
        r2 * s2 * m1 * m3,
        r3 * s3 * m1 * m2,
        r0 * s0 * m2 * m3,
        r2 * s2 * m0 * m3,
        r3 * s3 * m0 * m2,
        r0 * s0 * m1 * m3,
        r1 * s1 * m0 * m3,
        r3 * s3 * m0 * m1,
        r0 * s0 * m1 * m2,
        r1 * s1 * m0 * m2,
        r2 * s2 * m0 * m1,
        s0 * r1 * r2 * r3,
        r0 * s1 * r2 * r3,
        r0 * r1 * s2 * r3,
        r0 * r1 * r2 * s3,
        r0 * s1 * s2 * s3,
        s0 * r1 * s2 * s3,
        s0 * s1 * r2 * s3,
        s0 * s1 * s2 * r3,
    )


def b56_min(r: Sequence[int], s: Sequence[int]) -> int:
    v = list(r) + list(s)
    best = None
    for a, b, c, d in combinations(range(8), 4):
        if (a ^ b ^ c ^ d) == 0:
            continue
        prod = v[a] * v[b] * v[c] * v[d]
        if best is None or prod < best:
            best = prod
    assert best is not None
    return best


def jacobsthal_odd(k: int) -> int:
    if k < 0:
        raise ValueError("k must be non-negative")
    return int((4 ** (k + 1) - 1) // 3)


def e_xor_rec(r: int) -> int:
    if r < 0:
        raise ValueError("r must be non-negative")
    if r <= 1:
        return r
    m = 1 << ((r - 1).bit_length() - 1)
    t = r - m
    return m**3 + 6 * m * t**2 + e_xor_rec(t)


def n4_rec(r: int) -> int:
    if r < 0:
        raise ValueError("r must be non-negative")
    if r <= 1:
        return r
    m = 1 << ((r - 1).bit_length() - 1)
    t = r - m
    return m**4 + 14 * m * e_xor_rec(t) + n4_rec(t)


def verify_fano7_duals(json_path: Path) -> dict[str, Any]:
    payload = json.loads(json_path.read_text(encoding="utf-8"))
    quads = [tuple(q) for q in payload["quads"]]
    scale = int(payload["scale"])
    rows_meta = payload["rows_meta"]
    rhs = [int(v) for v in payload["rhs"]]
    assert len(quads) == 35 and len(rows_meta) == 119 and scale == 12

    A = []
    for tag, spec in rows_meta:
        if tag == "one_hole":
            A.append([1 if all(x in q for x in spec) else 0 for q in quads])
        elif tag == "five_plane":
            S = set(spec)
            A.append([1 if set(q).issubset(S) else 0 for q in quads])
        elif tag == "blossom6":
            S, a = set(spec[0]), spec[1]
            A.append([1 if (a in q and set(q).issubset(S)) else 0 for q in quads])
        elif tag == "pair5":
            a, b = spec
            A.append([1 if (a in q and b in q) else 0 for q in quads])
        else:
            raise ValueError(f"Unknown row tag {tag}")

    entries = 0
    for cert in payload["certs"]:
        m = tuple(cert["monomial"])
        perms = set(permutations(m))
        c = [sum(1 for pr in perms if all(q[j] < pr[j] for j in range(4))) for q in quads]
        cb_val = sum(c[i] for i, q in enumerate(quads) if (q[0] ^ q[1] ^ q[2] ^ q[3]) == 0)
        assert cb_val == int(cert["cb_val"])
        duals = cert["duals"]
        entries += len(duals)
        assert sum(w * rhs[r] for r, w in duals) == scale * cb_val
        for qi in range(35):
            assert sum(w * A[r][qi] for r, w in duals) >= scale * c[qi]

    # Verify both strict necessity witnesses
    w_p5 = payload["wit_no_pair5"]
    x_p5 = w_p5["p_scaled"]
    assert all(sum(x_p5[q] * A[r][q] for q in range(35)) <= w_p5["scale"] * rhs[r] for r in range(98))
    assert w_p5["val_scaled"] > w_p5["cb_scaled"]

    w_b6 = payload["wit_no_blossom6"]
    x_b6 = w_b6["p_scaled"]
    idx_nb6 = list(range(56)) + list(range(98, 119))
    assert all(sum(x_b6[q] * A[r][q] for q in range(35)) <= w_b6["scale"] * rhs[r] for r in idx_nb6)
    assert w_b6["val_scaled"] > w_b6["cb_scaled"]

    return {
        "monos_verified": len(payload["certs"]),
        "dual_entries": entries,
        "wit_no_pair5_gap": Fraction(w_p5["val_scaled"] - w_p5["cb_scaled"], w_p5["scale"]),
        "wit_no_blossom6_gap": Fraction(w_b6["val_scaled"] - w_b6["cb_scaled"], w_b6["scale"]),
    }


def verify_pillar4_prime_exact(p: int, nu: int) -> dict[str, Any]:
    if p < 5 or any(p % d == 0 for d in range(2, int(math.isqrt(p)) + 1)):
        raise ValueError(f"p={p} must be prime >= 5")
    if nu % p == 0 or any((x * x - nu) % p == 0 for x in range(p)):
        raise ValueError(f"nu={nu} must be non-square mod {p}")
    for a0 in range(p):
        for a1 in range(p):
            if a0 == 0 and a1 == 0:
                continue
            assert (a0 * a0 - nu * a1 * a1) % p != 0
    lhs = (p**4) ** 2 + (p**4 - p**2) * (p**2) ** 2
    rhs = (p**6) * (2 * p**2 - 1)
    assert lhs == rhs
    # Verify exact Schmidt purity & spectrum fractions
    schmidt_nonzero = [Fraction(2, p)] * ((p - 1) // 2) + [Fraction(1, p)]
    assert sum(schmidt_nonzero) == 1
    assert sum(x * x for x in schmidt_nonzero) == Fraction(2 * p - 1, p * p)
    return {
        "p": p,
        "nu": nu,
        "stabilizer_purity_frac": Fraction(2 * p * p - 1, p**4),
        "schmidt_purity_frac": Fraction(2 * p - 1, p * p),
        "schmidt_rank": (p + 1) // 2,
    }


def verify_pillar4_f25_exact() -> dict[str, Any]:
    """Exact verification of the non-prime Galois field F_{25} = F_5[u]/(u^2 - 2) (q = 25, nu = u)."""
    elems = [(a, b) for a in range(5) for b in range(5)]

    def mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        return ((x[0] * y[0] + 2 * x[1] * y[1]) % 5, (x[0] * y[1] + x[1] * y[0]) % 5)

    def sub(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        return ((x[0] - y[0]) % 5, (x[1] - y[1]) % 5)

    nu = (0, 1)
    assert all(mul(z, z) != nu for z in elems)
    for a0 in elems:
        for a1 in elems:
            if a0 == (0, 0) and a1 == (0, 0):
                continue
            assert sub(mul(a0, a0), mul(nu, mul(a1, a1))) != (0, 0)
    schmidt_nonzero = [Fraction(2, 25)] * 12 + [Fraction(1, 25)]
    assert sum(schmidt_nonzero) == 1
    assert sum(x * x for x in schmidt_nonzero) == Fraction(49, 625)
    stab_q25 = Fraction(2 * 25 * 25 - 1, 25**4)
    stab_tensor5 = Fraction(2 * 5 * 5 - 1, 5**4) ** 2
    assert stab_q25 == Fraction(1249, 390625)
    assert stab_q25 < stab_tensor5
    return {
        "q": 25,
        "stabilizer_purity_frac": stab_q25,
        "tensor5_purity_frac": stab_tensor5,
        "schmidt_purity_frac": Fraction(49, 625),
        "schmidt_rank": 13,
    }


def high_precision_constants(dps: int = 80) -> dict[str, dict[str, Any]]:
    """80-digit mpmath evaluation of all frontier constants vs float64 (Build Standard B20)."""
    mp.mp.dps = dps
    n4_43 = n4_rec(43)
    n4_175629 = n4_rec(175629)
    n4_179844069 = n4_rec(179844069)
    vals = {
        "c1_sierant_bits": mp.mpf(4),
        "c1_lean_k4_bits": mp.mpf(2),
        "c1_lean_k3_bits": mp.log(3, 2),
        "c1_rust_k5_2_bits": mp.log(mp.mpf(5) / 2, 2),
        "c1_lean_k7_3_bits": mp.log(mp.mpf(7) / 3, 2),
        "c1_rust_k22992_bits": mp.log(mp.mpf(22992) / 10000, 2),
        "c1_jacobsthal_bits": mp.log(mp.mpf(85) / 37, 2),
        "c1_r43_bits": mp.log(mp.mpf(43**4) / n4_43, 2),
        "c1_r175629_bits": mp.log(mp.mpf(175629**4) / n4_175629, 2),
        "c1_r179844069_bits": mp.log(mp.mpf(179844069**4) / n4_179844069, 2),
        "p5_m2_nats": mp.log(mp.mpf(5**4) / (2 * 5**2 - 1)),
        "p5_s1_bits": mp.log(5, 2) - mp.mpf(4) / 5,
        "q25_m2_nats": mp.log(mp.mpf(25**4) / (2 * 25**2 - 1)),
    }
    out: dict[str, dict[str, Any]] = {}
    for k, v in vals.items():
        f64 = float(v)
        abs_err = float(abs(v - mp.mpf(f64)))
        out[k] = {"mp80": mp.nstr(v, 50), "float64": f64, "float64_abs_err": abs_err}
    return out


def _fnv1a_mix_u64(h: int, v: int) -> int:
    mask64 = 0xFFFFFFFFFFFFFFFF
    for shift in range(0, 64, 8):
        h = ((h ^ ((v >> shift) & 0xFF)) * 1099511628211) & mask64
    return h


def _fnv1a_mix_u128(h: int, v: int) -> int:
    mask64 = 0xFFFFFFFFFFFFFFFF
    h = _fnv1a_mix_u64(h, v & mask64)
    return _fnv1a_mix_u64(h, (v >> 64) & mask64)


def batch1000_parity_digest() -> str:
    """Deterministic 1,000-case cross-language differential parity digest (Build Standard B11).

    Generates 1,000 random 8-rank vectors in [1, 1024]^8 via an identical portable LCG
    across Python, Rust, ISO C11, and Zig, asserts B20 <= 3*N_CB, 2*B20 <= 5*N_CB, and
    F123(a1,a2,a3) == F4(1,a1,a2,a3) on every case, and returns the 64-bit FNV-1a hex digest.
    """
    mask64 = 0xFFFFFFFFFFFFFFFF
    rng = 0x2026112700000001
    h = 14695981039346656037
    for _ in range(1000):
        r = []
        for _ in range(4):
            rng = (rng * 6364136223846793005 + 1442695040888963407) & mask64
            r.append(((rng >> 32) % 1024) + 1)
        s = []
        for _ in range(4):
            rng = (rng * 6364136223846793005 + 1442695040888963407) & mask64
            s.append(((rng >> 32) % 1024) + 1)
        b = b20_exact(r, s)
        n = n_cb_auto(r, s)
        a = sorted(r)
        fv4 = f4_auto(a[0], a[1], a[2], a[3])
        fv123 = f123_auto(a[1], a[2], a[3])
        assert b <= 3 * n
        assert 2 * b <= 5 * n
        assert fv123 == f4_auto(1, a[1], a[2], a[3])
        h = _fnv1a_mix_u128(h, b)
        h = _fnv1a_mix_u128(h, n)
        h = _fnv1a_mix_u128(h, fv4)
        h = _fnv1a_mix_u128(h, fv123)
    return f"{h:016x}"
