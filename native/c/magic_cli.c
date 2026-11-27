/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 * Strict ISO C11 verification CLI (--json / --verify-all).
 */
#include "magic_core.h"

#include <stdio.h>
#include <string.h>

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
        /* Fallback when invoked from native/c directory */
        fano_ok = nm_verify_fano7_duals_file("../../data/certificates/fano7_duals.json", &monos_ok, &entries_ok);
    }

    static const uint64_t primes[16] = {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61};
    static const uint64_t nus[16]    = {2, 3,  2,  2,  3,  2,  5,  2,  3,  2,  6,  3,  5,  2,  2,  2};
    int p4_ok = 0;
    for (int i = 0; i < 16; ++i) {
        if (nm_verify_pillar4_prime(primes[i], nus[i], NULL, NULL)) p4_ok++;
    }

    bool all_ok = (nm_u128_cmp(f4_21, nm_u128_from_u64(85785ULL)) == 0) &&
                  (nm_u128_cmp(f4_43, nm_u128_from_u64(1487389ULL)) == 0) &&
                  (nm_u128_cmp(f4_43, n4_43) == 0) &&
                  (nm_u128_cmp(f4_175629, n4_175629) == 0) &&
                  (nm_u128_cmp(f123_347, nm_u128_from_u64(65ULL)) == 0) &&
                  (nm_u128_cmp(f123_22, nm_u128_from_u64(5272ULL)) == 0) &&
                  (nm_u128_cmp(sb20, nm_u128_from_u64(96577ULL)) == 0) &&
                  (nm_u128_cmp(sncb, nm_u128_from_u64(71227ULL)) == 0) &&
                  fano_ok && (p4_ok == 16);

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
            "\"sample_ncb\":%s,\"fano7_monos\":%d,\"fano7_entries\":%d,\"pillar4_primes_verified\":%d}\n",
            all_ok ? "true" : "false", s_f4_21, s_f4_43, s_f4_175629,
            s_f123_347, s_f123_22, s_b20, s_ncb, monos_ok, entries_ok, p4_ok);
    } else {
        printf("C11 strict verifier: %s (F4(21)=%s, F4(43)=%s, F4(175629)=%s, Fano7=%d/%d, Pillar4=%d/16)\n",
               all_ok ? "PASS" : "FAIL", s_f4_21, s_f4_43, s_f4_175629, monos_ok, entries_ok, p4_ok);
    }
    return all_ok ? 0 : 1;
}
