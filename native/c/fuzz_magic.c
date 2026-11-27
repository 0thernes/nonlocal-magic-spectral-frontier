/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 * 100k-iteration fuzz & invariant harness for strict C11 + ASan/UBSan.
 */
#include "magic_core.h"

#include <stdio.h>
#include <stdlib.h>

static uint64_t xorshift64(uint64_t *s) {
    uint64_t x = *s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *s = x;
    return x;
}

/* Optional libFuzzer entrypoint (-fsanitize=fuzzer,address,undefined -DFUZZING_BUILD_MODE_UNSAFE_FOR_PRODUCTION) */
#ifdef FUZZING_BUILD_MODE_UNSAFE_FOR_PRODUCTION
#include <stddef.h>
int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (size < 8) return 0;
    uint64_t r[4], s[4];
    for (int j = 0; j < 4; ++j) {
        r[j] = 1ULL + (uint64_t)(data[j] & 63U);
        s[j] = 1ULL + (uint64_t)(data[4 + j] & 63U);
    }
    nm_u128 b20 = nm_b20(r, s);
    nm_u128 ncb = nm_n_cb(r, s);
    if (nm_u128_cmp(b20, nm_u128_mul_u64(ncb, 3ULL)) > 0) abort();
    return 0;
}
#else
int main(int argc, char **argv) {
    unsigned long iters = 100000UL;
    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v > 0) iters = (unsigned long)v;
    }
    uint64_t seed = 0x9E3779B97F4A7C15ULL;
    for (unsigned long i = 0UL; i < iters; ++i) {
        uint64_t r[4], s[4];
        for (int j = 0; j < 4; ++j) {
            r[j] = 1ULL + (xorshift64(&seed) % 256ULL);
            s[j] = 1ULL + (xorshift64(&seed) % 256ULL);
        }
        nm_u128 b20 = nm_b20(r, s);
        nm_u128 ncb = nm_n_cb(r, s);
        nm_u128 rhs = nm_u128_mul_u64(ncb, 3ULL);
        if (nm_u128_cmp(b20, rhs) > 0) {
            fprintf(stderr, "FAIL: B20 > 3 * N_CB at iter %lu\n", i);
            return 1;
        }
        /* Check exact 2-scaling F4(2a) = 16 * F4(a) */
        uint64_t a0 = 1ULL + (xorshift64(&seed) % 64ULL);
        uint64_t a1 = a0 + (xorshift64(&seed) % 64ULL);
        uint64_t a2 = a1 + (xorshift64(&seed) % 64ULL);
        uint64_t a3 = a2 + (xorshift64(&seed) % 64ULL);
        nm_u128 f1 = nm_f4_auto(a0, a1, a2, a3);
        nm_u128 f2 = nm_f4_auto(2ULL * a0, 2ULL * a1, 2ULL * a2, 2ULL * a3);
        if (nm_u128_cmp(f2, nm_u128_mul_u64(f1, 16ULL)) != 0) {
            fprintf(stderr, "FAIL: F4 2-scaling mismatch at iter %lu\n", i);
            return 1;
        }
        /* Check F123(q1, q2, q3) == F4(1, q1, q2, q3) (Finding H-003 exactness!) */
        nm_u128 f123 = nm_f123_auto(a1, a2, a3);
        nm_u128 f4_1 = nm_f4_auto(1ULL, a1, a2, a3);
        if (nm_u128_cmp(f123, f4_1) != 0) {
            fprintf(stderr, "FAIL: F123 != F4(1,q1,q2,q3) at iter %lu\n", i);
            return 1;
        }
    }
    printf("{\"engine\":\"c11-fuzz\",\"iterations\":%lu,\"passed\":true}\n", iters);
    return 0;
}
#endif
