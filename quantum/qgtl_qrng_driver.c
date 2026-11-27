/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 * Native C driver linking pinned third_party/qgtl (MIT) and third_party/quantum_rng (MIT).
 * Honest scope: [NUMERICAL] classical software simulation & seeded deterministic software mixer.
 * Zero quantum hardware or physical QRNG entropy claimed.
 */
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "quantum_geometric/distributed/differential_geometry.h"
#include "quantum_rng/quantum_rng.h"

static double u64_to_unit(uint64_t x) {
    return (double)(x >> 11) * (1.0 / 9007199254740992.0);
}

int main(int argc, char **argv) {
    bool json_mode = (argc > 1 && strcmp(argv[1], "--json") == 0);

    /* 1. Seeded deterministic quantum_rng software mixer (fixed seed for 100% reproducibility) */
    const uint8_t seed[16] = {
        0x4E, 0x4D, 0x53, 0x46, 0x32, 0x30, 0x32, 0x36,
        0x50, 0x49, 0x4C, 0x4C, 0x41, 0x52, 0x33, 0x21
    };
    qrng_ctx *rng = NULL;
    if (qrng_init(&rng, seed, sizeof(seed)) != QRNG_SUCCESS || rng == NULL) {
        fprintf(stderr, "qrng_init failed\n");
        return 1;
    }

    /* Verify determinism: identical seed -> identical 32-byte digest */
    uint8_t stream_a[32], stream_b[32];
    if (qrng_bytes(rng, stream_a, sizeof(stream_a)) != QRNG_SUCCESS) {
        qrng_free(rng);
        return 1;
    }
    qrng_ctx *rng2 = NULL;
    if (qrng_init(&rng2, seed, sizeof(seed)) != QRNG_SUCCESS || rng2 == NULL) {
        qrng_free(rng);
        return 1;
    }
    if (qrng_bytes(rng2, stream_b, sizeof(stream_b)) != QRNG_SUCCESS) {
        qrng_free(rng);
        qrng_free(rng2);
        return 1;
    }
    bool qrng_deterministic = (memcmp(stream_a, stream_b, sizeof(stream_a)) == 0);
    qrng_free(rng2);

    /* 2. QGTL Fubini-Study metric & Berry curvature on 2-qubit Schmidt-rank-2 manifold
     *    |psi(theta, phi)> = cos(theta)|00> + exp(i*phi)*sin(theta)|11>  (dim = 4)
     *    and single-qubit Bloch sphere |chi(theta, phi)> = cos(theta/2)|0> + exp(i*phi)*sin(theta/2)|1> (dim = 2).
     */
    diffgeo_engine_t *eng = diffgeo_engine_create();
    if (!eng) {
        qrng_free(rng);
        return 1;
    }

    double max_g_err = 0.0;
    double max_berry_rank2_err = 0.0;
    double max_bloch_berry_err = 0.0;
    const int n_samples = 32;

    for (int s = 0; s < n_samples; ++s) {
        uint8_t raw[16];
        if (qrng_bytes(rng, raw, sizeof(raw)) != QRNG_SUCCESS) {
            diffgeo_engine_destroy(eng);
            qrng_free(rng);
            return 1;
        }
        uint64_t r0 = 0, r1 = 0;
        memcpy(&r0, raw, 8);
        memcpy(&r1, raw + 8, 8);
        double theta = 0.1 + 1.37 * u64_to_unit(r0); /* in (0.1, 1.47) */
        double phi = 6.283185307179586 * u64_to_unit(r1);

        /* 2-qubit Rank-2 state & derivatives */
        double ct = cos(theta), st = sin(theta);
        double cp = cos(phi), sp = sin(phi);
        ComplexDouble psi[4] = {
            {ct, 0.0}, {0.0, 0.0}, {0.0, 0.0}, {st * cp, st * sp}
        };
        ComplexDouble dpsi[8] = {
            /* d/dtheta */
            {-st, 0.0}, {0.0, 0.0}, {0.0, 0.0}, {ct * cp, ct * sp},
            /* d/dphi */
            {0.0, 0.0}, {0.0, 0.0}, {0.0, 0.0}, {-st * sp, st * cp}
        };
        double metric[4] = {0}, curv[4] = {0};
        if (!diffgeo_compute_fubini_study(eng, psi, 4, dpsi, 2, metric) ||
            !diffgeo_compute_berry_curvature(eng, psi, 4, dpsi, 2, curv)) {
            diffgeo_engine_destroy(eng);
            qrng_free(rng);
            return 1;
        }
        double expected_g_pp = (st * st) * (1.0 - st * st);
        double err_tt = fabs(metric[0] - 1.0);
        double err_tp = fabs(metric[1]);
        double err_pp = fabs(metric[3] - expected_g_pp);
        if (err_tt > max_g_err) max_g_err = err_tt;
        if (err_tp > max_g_err) max_g_err = err_tp;
        if (err_pp > max_g_err) max_g_err = err_pp;

        /* On |psi(theta,phi)>, Berry curvature F_{theta,phi} = -2 Im(<d_t psi|d_p psi> - <d_t psi|psi><psi|d_p psi>)
         * = -2 * sin(theta)*cos(theta) = -sin(2*theta) (nonzero topological phase curvature!) */
        double expected_curv = -sin(2.0 * theta);
        double err_curv = fabs(curv[1] - expected_curv);
        if (err_curv > max_berry_rank2_err) max_berry_rank2_err = err_curv;

        /* Bloch sphere cross-check (dim = 2): F_{theta,phi} = -0.5 * sin(theta) */
        double ct2 = cos(0.5 * theta), st2 = sin(0.5 * theta);
        ComplexDouble bloch[2] = {{ct2, 0.0}, {st2 * cp, st2 * sp}};
        ComplexDouble dbloch[4] = {
            {-0.5 * st2, 0.0}, {0.5 * ct2 * cp, 0.5 * ct2 * sp},
            {0.0, 0.0}, {-st2 * sp, st2 * cp}
        };
        double bcurv[4] = {0};
        if (!diffgeo_compute_berry_curvature(eng, bloch, 2, dbloch, 2, bcurv)) {
            diffgeo_engine_destroy(eng);
            qrng_free(rng);
            return 1;
        }
        double err_b = fabs(bcurv[1] - (-0.5 * sin(theta)));
        if (err_b > max_bloch_berry_err) max_bloch_berry_err = err_b;
    }

    diffgeo_engine_destroy(eng);
    qrng_free(rng);

    bool ok = qrng_deterministic && (max_g_err < 1e-13) &&
              (max_berry_rank2_err < 1e-13) && (max_bloch_berry_err < 1e-13);

    if (json_mode) {
        printf(
            "{\"engine\":\"qgtl+qrng-pinned\",\"all_ok\":%s,\"qrng_deterministic\":%s,"
            "\"samples\":%d,\"max_fubini_study_err\":%.3e,\"max_rank2_berry_err\":%.3e,"
            "\"max_bloch_berry_err\":%.3e,\"tag\":\"[NUMERICAL]\"}\n",
            ok ? "true" : "false", qrng_deterministic ? "true" : "false",
            n_samples, max_g_err, max_berry_rank2_err, max_bloch_berry_err);
    } else {
        printf("QGTL+QRNG pinned driver: %s (g_err=%.3e, berry_err=%.3e, bloch_err=%.3e)\n",
               ok ? "PASS" : "FAIL", max_g_err, max_berry_rank2_err, max_bloch_berry_err);
    }
    return ok ? 0 : 1;
}
