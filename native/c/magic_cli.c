/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 * Strict ISO C11 verification CLI (--json / --verify-all) + 1,000-case differential parity digest.
 */
#include "magic_core.h"

#include <inttypes.h>
#include <stdio.h>
#include <string.h>

static uint64_t fnv1a_mix_u64(uint64_t h, uint64_t v) {
    for (unsigned shift = 0U; shift < 64U; shift += 8U) {
        h ^= (v >> shift) & 0xFFULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static uint64_t fnv1a_mix_u128(uint64_t h, nm_u128 v) {
    h = fnv1a_mix_u64(h, v.lo);
    return fnv1a_mix_u64(h, v.hi);
}

static void sort4(uint64_t a[4]) {
    for (int i = 0; i < 4; ++i) {
        for (int j = i + 1; j < 4; ++j) {
            if (a[j] < a[i]) {
                uint64_t tmp = a[i];
                a[i] = a[j];
                a[j] = tmp;
            }
        }
    }
}

static bool run_batch1000(uint64_t *digest_out) {
    uint64_t rng = 0x2026112700000001ULL;
    uint64_t h = 14695981039346656037ULL;
    for (int iter = 0; iter < 1000; ++iter) {
        uint64_t r[4], s[4], a[4];
        for (int i = 0; i < 4; ++i) {
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            r[i] = ((rng >> 32) % 1024ULL) + 1ULL;
            a[i] = r[i];
        }
        for (int i = 0; i < 4; ++i) {
            rng = rng * 6364136223846793005ULL + 1442695040888963407ULL;
            s[i] = ((rng >> 32) % 1024ULL) + 1ULL;
        }
        sort4(a);
        nm_u128 b = nm_b20(r, s);
        nm_u128 n = nm_n_cb(r, s);
        nm_u128 fv4 = nm_f4_auto(a[0], a[1], a[2], a[3]);
        nm_u128 fv123 = nm_f123_auto(a[1], a[2], a[3]);
        nm_u128 fv4_1 = nm_f4_auto(1ULL, a[1], a[2], a[3]);
        if (nm_u128_cmp(b, nm_u128_mul_u64(n, 3ULL)) > 0) return false;
        if (nm_u128_cmp(nm_u128_mul_u64(b, 2ULL), nm_u128_mul_u64(n, 5ULL)) > 0) return false;
        if (nm_u128_cmp(fv123, fv4_1) != 0) return false;
        h = fnv1a_mix_u128(h, b);
        h = fnv1a_mix_u128(h, n);
        h = fnv1a_mix_u128(h, fv4);
        h = fnv1a_mix_u128(h, fv123);
    }
    *digest_out = h;
    return true;
}

int main(int argc, char **argv) {
    bool json_mode = false;
    const char *fano_path = "data/certificates/fano7_duals.json";
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--json") == 0) json_mode = true;
        else if (strcmp(argv[i], "--fano") == 0 && i + 1 < argc) fano_path = argv[++i];
    }

    nm_u128 f4_21 = nm_f4_auto(21, 21, 21, 21);
    nm_u128 f4_43 = nm_f4_auto(43, 43, 43, 43);
    nm_u128 f4_175629 = nm_f4_auto(175629, 175629, 175629, 175629);
    nm_u128 n4_43 = nm_n4_rec(43);
    nm_u128 n4_175629 = nm_n4_rec(175629);
    nm_u128 f123_347 = nm_f123_auto(3, 4, 7);
    nm_u128 f123_22 = nm_f123_auto(22, 22, 22);

    const uint64_t sr[4] = {13, 19, 23, 29};
    const uint64_t ss[4] = {17, 21, 27, 31};
    nm_u128 sb20 = nm_b20(sr, ss);
    nm_u128 sncb = nm_n_cb(sr, ss);

    int monos_ok = 0, entries_ok = 0;
    bool fano_ok = nm_verify_fano7_duals_file(fano_path, &monos_ok, &entries_ok);
    if (!fano_ok) {
        fano_ok = nm_verify_fano7_duals_file("../../data/certificates/fano7_duals.json", &monos_ok, &entries_ok);
    }

    static const uint64_t primes[16] = {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61};
    static const uint64_t nus[16]    = {2, 3,  2,  2,  3,  2,  5,  2,  3,  2,  6,  3,  5,  2,  2,  2};
    int p4_ok = 0;
    for (int i = 0; i < 16; ++i) {
        if (nm_verify_pillar4_prime(primes[i], nus[i], NULL, NULL)) p4_ok++;
    }

    uint64_t batch_digest = 0ULL;
    bool batch_ok = run_batch1000(&batch_digest);

    bool all_ok = (nm_u128_cmp(f4_21, nm_u128_from_u64(85785ULL)) == 0) &&
                  (nm_u128_cmp(f4_43, nm_u128_from_u64(1487389ULL)) == 0) &&
                  (nm_u128_cmp(f4_43, n4_43) == 0) &&
                  (nm_u128_cmp(f4_175629, n4_175629) == 0) &&
                  (nm_u128_cmp(f123_347, nm_u128_from_u64(65ULL)) == 0) &&
                  (nm_u128_cmp(f123_22, nm_u128_from_u64(5272ULL)) == 0) &&
                  (nm_u128_cmp(sb20, nm_u128_from_u64(96577ULL)) == 0) &&
                  (nm_u128_cmp(sncb, nm_u128_from_u64(71227ULL)) == 0) &&
                  fano_ok && (p4_ok == 16) && batch_ok;

    char s_f4_21[48], s_f4_43[48], s_f4_175629[48], s_f123_347[48], s_f123_22[48], s_b20[48], s_ncb[48];
    nm_u128_to_dec(f4_21, s_f4_21, sizeof(s_f4_21));
    nm_u128_to_dec(f4_43, s_f4_43, sizeof(s_f4_43));
    nm_u128_to_dec(f4_175629, s_f4_175629, sizeof(s_f4_175629));
    nm_u128_to_dec(f123_347, s_f123_347, sizeof(s_f123_347));
    nm_u128_to_dec(f123_22, s_f123_22, sizeof(s_f123_22));
    nm_u128_to_dec(sb20, s_b20, sizeof(s_b20));
    nm_u128_to_dec(sncb, s_ncb, sizeof(s_ncb));

    if (json_mode) {
        printf(
            "{\"engine\":\"c11-strict\",\"all_ok\":%s,\"f4_21\":%s,\"f4_43\":%s,"
            "\"f4_175629\":%s,\"f123_347\":%s,\"f123_22\":%s,\"sample_b20\":%s,"
            "\"sample_ncb\":%s,\"fano7_monos\":%d,\"fano7_entries\":%d,"
            "\"pillar4_primes_verified\":%d,\"batch1000_digest\":\"%016" PRIx64 "\"}\n",
            all_ok ? "true" : "false", s_f4_21, s_f4_43, s_f4_175629,
            s_f123_347, s_f123_22, s_b20, s_ncb, monos_ok, entries_ok, p4_ok, batch_digest);
    } else {
        printf("C11 strict verifier: %s (F4(21)=%s, F4(43)=%s, F4(175629)=%s, Fano7=%d/%d, Pillar4=%d/16, batch1000=%016" PRIx64 ")\n",
               all_ok ? "PASS" : "FAIL", s_f4_21, s_f4_43, s_f4_175629, monos_ok, entries_ok, p4_ok, batch_digest);
    }
    return all_ok ? 0 : 1;
}
