# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Naive literal brute-force reference oracle for Build Standard v1.2.0 (B12).

Zero bit-automata, zero optimizations, zero algebraic shortcuts: every function
literally enumerates all integer tuples by nested loops directly from the paper
definitions so any bug in the fast Myhill-Nerode automata or native verifiers
is caught immediately by differential comparison.
"""

from __future__ import annotations

import cmath
import math
from collections.abc import Sequence
from itertools import combinations


def f2_naive(u2: int, u3: int) -> int:
    """Literal definition of F2(u2, u3) = #{(x, y) : x < u2, y < u3, x^y < u3}."""
    total = 0
    for x in range(u2):
        for y in range(u3):
            if (x ^ y) < u3:
                total += 1
    return total


def f3_naive(a0: int, a1: int, a2: int) -> int:
    """Literal definition of F3(a0, a1, a2) = #{(x, y, z) : x < a0, y < a1, z < a2, x^y^z < a2}."""
    total = 0
    for x in range(a0):
        for y in range(a1):
            xy = x ^ y
            for z in range(a2):
                if (xy ^ z) < a2:
                    total += 1
    return total


def f123_naive(q1: int, q2: int, q3: int) -> int:
    """Literal 7-constraint definition of F123(q1, q2, q3) = F4(1, q1, q2, q3)."""
    total = 0
    for w1 in range(q1):
        for w2 in range(q2):
            w12 = w1 ^ w2
            if w12 >= q2:
                continue
            for w3 in range(q3):
                if (w1 ^ w3) < q3 and (w2 ^ w3) < q3 and (w12 ^ w3) < q3:
                    total += 1
    return total


def f4_naive(a0: int, a1: int, a2: int, a3: int) -> int:
    """Literal 8-constraint definition of F4(a0, a1, a2, a3)."""
    total = 0
    for w0 in range(a0):
        for w1 in range(a1):
            w01 = w0 ^ w1
            for w2 in range(a2):
                if (w01 ^ w2) >= a2:
                    continue
                w02 = w0 ^ w2
                w12 = w1 ^ w2
                for w3 in range(a3):
                    if (w01 ^ w3) < a3 and (w02 ^ w3) < a3 and (w12 ^ w3) < a3:
                        total += 1
    return total


def n_cb_naive(r: Sequence[int], s: Sequence[int]) -> int:
    """Literal definition of N_CB(r, s) directly over (x, y, u, v)."""
    r0, r1, r2, r3 = r
    s0, s1, s2, s3 = s
    total = 0
    # Change of variables w0 = x, w1 = x^u, w2 = x^v, w3 = y gives bijection onto [0,r0)x[0,r1)x[0,r2)x[0,s0)
    for w0 in range(r0):
        for w1 in range(r1):
            u = w0 ^ w1
            for w2 in range(r2):
                v = w0 ^ w2
                if (w0 ^ u ^ v) >= r3:
                    continue
                for w3 in range(s0):
                    if (w3 ^ u) < s1 and (w3 ^ v) < s2 and (w3 ^ u ^ v) < s3:
                        total += 1
    return total


def b56_naive(r: Sequence[int], s: Sequence[int]) -> int:
    """Literal minimum over all 56 non-coplanar 4-subsets of AG(3,2)."""
    v = list(r) + list(s)
    best: int | None = None
    for a, b, c, d in combinations(range(8), 4):
        if (a ^ b ^ c ^ d) == 0:
            continue
        prod = v[a] * v[b] * v[c] * v[d]
        if best is None or prod < best:
            best = prod
    assert best is not None
    return best


def pillar4_wh_purity_naive(p: int, nu: int) -> float:
    """Literal brute-force O(p^6) Weyl-Heisenberg 4th-moment sum for |Psi_cubic(p, nu)>."""
    omega = cmath.exp(2j * math.pi / p)
    psi = [
        [omega ** ((x0**3 + 3 * nu * x0 * x1 * x1) % p) / p for x1 in range(p)]
        for x0 in range(p)
    ]
    sum4 = 0.0
    for a0 in range(p):
        for a1 in range(p):
            for b0 in range(p):
                for b1 in range(p):
                    acc = 0j
                    for x0 in range(p):
                        y0 = (x0 + a0) % p
                        for x1 in range(p):
                            y1 = (x1 + a1) % p
                            ph = omega ** ((b0 * x0 + b1 * x1) % p)
                            acc += psi[x0][x1].conjugate() * ph * psi[y0][y1]
                    sum4 += abs(acc) ** 4
    return sum4 / (p**2)
