/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 * Strict ISO C11 core verifier for Pillars I, II, and IV.
 */
#ifndef NONLOCAL_MAGIC_CORE_H
#define NONLOCAL_MAGIC_CORE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef struct {
    uint64_t hi;
    uint64_t lo;
} nm_u128;

nm_u128 nm_u128_from_u64(uint64_t x);
nm_u128 nm_u128_add(nm_u128 a, nm_u128 b);
nm_u128 nm_u128_mul_u64(nm_u128 a, uint64_t b);
int nm_u128_cmp(nm_u128 a, nm_u128 b);
void nm_u128_to_dec(nm_u128 v, char *buf, size_t cap);

uint64_t nm_f2_auto(uint64_t u2, uint64_t u3);
nm_u128 nm_f3_auto(uint64_t a0, uint64_t a1, uint64_t a2);
nm_u128 nm_f123_auto(uint64_t q1, uint64_t q2, uint64_t q3);
nm_u128 nm_f4_auto(uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3);

nm_u128 nm_b20(const uint64_t r[4], const uint64_t s[4]);
nm_u128 nm_n_cb(const uint64_t r[4], const uint64_t s[4]);

uint64_t nm_e_xor_rec(uint64_t r);
nm_u128 nm_n4_rec(uint64_t r);

bool nm_verify_pillar4_prime(uint64_t p, uint64_t nu, uint64_t *lhs_out, uint64_t *rhs_out);
bool nm_verify_fano7_duals_file(const char *json_path, int *monos_checked_out, int *entries_checked_out);

#endif /* NONLOCAL_MAGIC_CORE_H */
