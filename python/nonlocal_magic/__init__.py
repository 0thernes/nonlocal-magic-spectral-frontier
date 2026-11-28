# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Exact Python oracle & Eshkol dual-number evaluator for nonlocal-magic-spectral-frontier."""

from .eshkol_eval import Dual, EshkolSecurityError, evaluate_eshkol_file
from .oracle import (
    b20_exact,
    b56_min,
    batch1000_parity_digest,
    e_xor_rec,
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

__all__ = [
    "Dual",
    "EshkolSecurityError",
    "b20_exact",
    "b56_min",
    "batch1000_parity_digest",
    "e_xor_rec",
    "evaluate_eshkol_file",
    "f2_auto",
    "f3_auto",
    "f4_auto",
    "f123_auto",
    "f123_naive6",
    "high_precision_constants",
    "jacobsthal_odd",
    "n4_rec",
    "n_cb_auto",
    "verify_fano7_duals",
    "verify_pillar4_f25_exact",
    "verify_pillar4_prime_exact",
]
