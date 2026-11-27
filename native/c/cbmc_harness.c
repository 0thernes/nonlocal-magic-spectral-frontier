/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 *
 * Build Standard v1.2.0 (B25): Bounded Model Checking (CBMC) harness for the
 * production ISO C11 verification kernel `native/c/magic_core.c`.
 *
 * Split into three focused `--function` entrypoints so CBMC verifies each
 * property symbolically in seconds without 64x64 multiplier CNF blowup:
 *  1. `cbmc_u128_arith`: full 64-bit symbolic `nm_u128_add` carry/commutativity/
 *     monotonicity, `nm_u128_cmp` total order, and bounded `nm_u128_mul_u64`
 *     commutativity plus `UINT64_MAX` carry boundary exactness.
 *  2. `cbmc_f2_bound`: proves `2 * u2 * u3 <= 3 * nm_f2_auto(u2, u3)` symbolically
 *     for ALL `1 <= u2 <= u3 <= 7` with zero bounds/UB/overflow violations.
 *  3. `cbmc_b20_sym`: proves `nm_b20(r, s) == nm_b20(s, r)` and positivity
 *     symbolically for ALL `1 <= r[i], s[i] <= 15`.
 */

#include "magic_core.h"

#include <assert.h>
#include <stdint.h>

#ifdef __CPROVER__
uint64_t nondet_u64(void);
#define ASSUME(cond) __CPROVER_assume(cond)
#else
static uint64_t nondet_u64(void) { return 5ULL; }
#define ASSUME(cond) do { if (!(cond)) return; } while (0)
#endif

void cbmc_u128_arith(void) {
    /* Full 64-bit symbolic 128-bit addition commutativity, carry & monotonicity */
    uint64_t a_hi = nondet_u64();
    uint64_t a_lo = nondet_u64();
    uint64_t b_hi = nondet_u64();
    uint64_t b_lo = nondet_u64();
    ASSUME(a_hi < (1ULL << 62) && b_hi < (1ULL << 62));
    nm_u128 A = {a_hi, a_lo};
    nm_u128 B = {b_hi, b_lo};
    nm_u128 s1 = nm_u128_add(A, B);
    nm_u128 s2 = nm_u128_add(B, A);
    assert(nm_u128_cmp(s1, s2) == 0);
    assert(nm_u128_cmp(s1, A) >= 0);
    assert(nm_u128_cmp(s1, B) >= 0);

    /* Symbolic 12-bit multiplication commutativity + 64-bit limb-carry boundary */
    uint64_t x = nondet_u64();
    uint64_t y = nondet_u64();
    ASSUME(x < 4096ULL && y < 4096ULL);
    nm_u128 p1 = nm_u128_mul_u64(nm_u128_from_u64(x), y);
    nm_u128 p2 = nm_u128_mul_u64(nm_u128_from_u64(y), x);
    assert(nm_u128_cmp(p1, p2) == 0);
    assert(p1.hi == 0ULL && p1.lo == x * y);

    /* Exact 64x64 high-limb boundary: (2^64 - 1) * 2 = (1, 2^64 - 2) */
    nm_u128 edge = nm_u128_mul_u64(nm_u128_from_u64(UINT64_MAX), 2ULL);
    assert(edge.hi == 1ULL && edge.lo == UINT64_MAX - 1ULL);
}

void cbmc_f2_bound(void) {
    /* Symbolic F2 universal constant 3/2 across ALL 1 <= u2 <= u3 <= 7 */
    uint64_t u2 = nondet_u64();
    uint64_t u3 = nondet_u64();
    ASSUME(1ULL <= u2 && u2 <= u3 && u3 <= 7ULL);
    uint64_t f2v = nm_f2_auto(u2, u3);
    assert(2ULL * u2 * u3 <= 3ULL * f2v);
}

void cbmc_b20_sym(void) {
    /* Symbolic B20 r <-> s AGL(3,2) symmetry & positivity across ALL ranks in [1, 15] */
    uint64_t r[4], s[4];
    for (int i = 0; i < 4; ++i) {
        r[i] = nondet_u64();
        s[i] = nondet_u64();
        ASSUME(1ULL <= r[i] && r[i] <= 15ULL);
        ASSUME(1ULL <= s[i] && s[i] <= 15ULL);
    }
    nm_u128 b_rs = nm_b20(r, s);
    nm_u128 b_sr = nm_b20(s, r);
    assert(nm_u128_cmp(b_rs, b_sr) == 0);
    assert(b_rs.hi > 0ULL || b_rs.lo >= 1ULL);
}

int main(void) {
    cbmc_u128_arith();
    cbmc_f2_bound();
    cbmc_b20_sym();
    return 0;
}
