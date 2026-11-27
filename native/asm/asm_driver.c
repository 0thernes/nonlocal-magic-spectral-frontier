/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 * C11 driver linking hand-written x86-64 NASM WHT & XOR-quadruple kernels.
 */
#include <inttypes.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern void wht_butterfly_i64(int64_t *a, size_t n);
extern uint64_t xor_f4_brute_u64(uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3);

static uint64_t e_xor_via_asm_wht(size_t r) {
    size_t n = 1U;
    while (n < r) n <<= 1;
    int64_t buf[256];
    for (size_t i = 0U; i < n; ++i) buf[i] = (i < r) ? 1 : 0;
    wht_butterfly_i64(buf, n);
    uint64_t sum4 = 0U;
    for (size_t i = 0U; i < n; ++i) {
        int64_t v = buf[i];
        int64_t v2 = v * v;
        sum4 += (uint64_t)(v2 * v2);
    }
    return sum4 / (uint64_t)n;
}

int main(int argc, char **argv) {
    bool json_mode = (argc > 1 && strcmp(argv[1], "--json") == 0);
    uint64_t e_21 = e_xor_via_asm_wht(21U);
    uint64_t e_43 = e_xor_via_asm_wht(43U);
    uint64_t f4_21 = xor_f4_brute_u64(21ULL, 21ULL, 21ULL, 21ULL);
    uint64_t f4_43 = xor_f4_brute_u64(43ULL, 43ULL, 43ULL, 43ULL);
    uint64_t f123_347 = xor_f4_brute_u64(1ULL, 3ULL, 4ULL, 7ULL);
    uint64_t f123_22 = xor_f4_brute_u64(1ULL, 22ULL, 22ULL, 22ULL);
    bool ok = (e_21 == 6585ULL) && (e_43 == 56965ULL) &&
              (f4_21 == 85785ULL) && (f4_43 == 1487389ULL) &&
              (f123_347 == 65ULL) && (f123_22 == 5272ULL);
    if (json_mode) {
        printf(
            "{\"engine\":\"x86_64-nasm\",\"all_ok\":%s,\"e_xor_21\":%" PRIu64
            ",\"e_xor_43\":%" PRIu64 ",\"f4_21\":%" PRIu64 ",\"f4_43\":%" PRIu64
            ",\"f123_347\":%" PRIu64 ",\"f123_22\":%" PRIu64 "}\n",
            ok ? "true" : "false", e_21, e_43, f4_21, f4_43, f123_347, f123_22);
    } else {
        printf("x86-64 NASM WHT+XOR verifier: %s (E_xor(21)=%" PRIu64 ", F4(21)=%" PRIu64 ", F4(43)=%" PRIu64 ")\n",
               ok ? "PASS" : "FAIL", e_21, f4_21, f4_43);
    }
    return ok ? 0 : 1;
}
