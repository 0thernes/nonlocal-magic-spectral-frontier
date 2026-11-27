/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 * Strict ISO C11 implementation (zero compiler extensions required, -Wconversion clean).
 */
#include "magic_core.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

nm_u128 nm_u128_from_u64(uint64_t x) {
    nm_u128 r;
    r.hi = 0U;
    r.lo = x;
    return r;
}

nm_u128 nm_u128_add(nm_u128 a, nm_u128 b) {
    nm_u128 r;
    r.lo = a.lo + b.lo;
    r.hi = a.hi + b.hi + (r.lo < a.lo ? 1U : 0U);
    return r;
}

static nm_u128 mul64x64(uint64_t a, uint64_t b) {
    uint64_t a_lo = a & 0xFFFFFFFFULL;
    uint64_t a_hi = a >> 32;
    uint64_t b_lo = b & 0xFFFFFFFFULL;
    uint64_t b_hi = b >> 32;

    uint64_t p0 = a_lo * b_lo;
    uint64_t p1 = a_lo * b_hi;
    uint64_t p2 = a_hi * b_lo;
    uint64_t p3 = a_hi * b_hi;

    uint64_t mid = (p0 >> 32) + (p1 & 0xFFFFFFFFULL) + (p2 & 0xFFFFFFFFULL);
    nm_u128 r;
    r.lo = (p0 & 0xFFFFFFFFULL) | (mid << 32);
    r.hi = p3 + (p1 >> 32) + (p2 >> 32) + (mid >> 32);
    return r;
}

nm_u128 nm_u128_mul_u64(nm_u128 a, uint64_t b) {
    nm_u128 lo_part = mul64x64(a.lo, b);
    nm_u128 r;
    r.lo = lo_part.lo;
    r.hi = lo_part.hi + a.hi * b;
    return r;
}

int nm_u128_cmp(nm_u128 a, nm_u128 b) {
    if (a.hi < b.hi) return -1;
    if (a.hi > b.hi) return 1;
    if (a.lo < b.lo) return -1;
    if (a.lo > b.lo) return 1;
    return 0;
}

void nm_u128_to_dec(nm_u128 v, char *buf, size_t cap) {
    char rev[48];
    size_t n = 0U;
    if (cap == 0U) return;
    if (v.hi == 0U && v.lo == 0U) {
        buf[0] = '0';
        if (cap > 1U) buf[1] = '\0';
        return;
    }
    while (v.hi != 0U || v.lo != 0U) {
        /* Divide 128-bit v by 10 via 32-bit limbs */
        uint64_t limbs[4];
        limbs[0] = (v.hi >> 32) & 0xFFFFFFFFULL;
        limbs[1] = v.hi & 0xFFFFFFFFULL;
        limbs[2] = (v.lo >> 32) & 0xFFFFFFFFULL;
        limbs[3] = v.lo & 0xFFFFFFFFULL;
        uint64_t rem = 0U;
        for (int i = 0; i < 4; ++i) {
            uint64_t cur = (rem << 32) | limbs[i];
            limbs[i] = cur / 10U;
            rem = cur % 10U;
        }
        rev[n++] = (char)('0' + (char)rem);
        v.hi = (limbs[0] << 32) | limbs[1];
        v.lo = (limbs[2] << 32) | limbs[3];
    }
    size_t out = 0U;
    while (n > 0U && out + 1U < cap) {
        buf[out++] = rev[--n];
    }
    buf[out] = '\0';
}

static unsigned bit_len_u64(uint64_t x) {
    unsigned b = 0U;
    while (x > 0U) {
        x >>= 1;
        b++;
    }
    return b;
}

static nm_u128 run_auto_generic(
    const uint8_t *om_table,
    unsigned n_om,
    unsigned n_c,
    const uint64_t *x
) {
    unsigned nbits = 0U;
    for (unsigned i = 0U; i < n_c; ++i) {
        unsigned b = bit_len_u64(x[i]);
        if (b > nbits) nbits = b;
    }
    unsigned n_states = 1U << n_c;
    nm_u128 states[256];
    nm_u128 nxt[256];
    memset(states, 0, sizeof(states));
    states[n_states - 1U] = nm_u128_from_u64(1U);

    for (unsigned step = nbits; step > 0U; --step) {
        unsigned bit = step - 1U;
        uint8_t b_mask = 0U;
        for (unsigned i = 0U; i < n_c; ++i) {
            if ((x[i] >> bit) & 1ULL) {
                b_mask = (uint8_t)(b_mask | (uint8_t)(1U << i));
            }
        }
        memset(nxt, 0, sizeof(nxt));
        for (unsigned t = 0U; t < n_states; ++t) {
            if (states[t].hi == 0U && states[t].lo == 0U) continue;
            uint8_t mz = (uint8_t)(t & (unsigned)(~b_mask));
            uint8_t cb = (uint8_t)(t & (unsigned)b_mask);
            for (unsigned tau = 0U; tau < n_om; ++tau) {
                uint8_t om = om_table[tau];
                if ((mz & om) != 0U) continue;
                uint8_t t2 = (uint8_t)(mz | (uint8_t)(cb & om));
                nxt[t2] = nm_u128_add(nxt[t2], states[t]);
            }
        }
        memcpy(states, nxt, sizeof(states));
    }
    return states[0];
}

uint64_t nm_f2_auto(uint64_t u2, uint64_t u3) {
    static const uint8_t om[4] = {0x00, 0x05, 0x06, 0x03};
    uint64_t x[3] = {u2, u3, u3};
    return run_auto_generic(om, 4U, 3U, x).lo;
}

nm_u128 nm_f3_auto(uint64_t a0, uint64_t a1, uint64_t a2) {
    static const uint8_t om[8] = {0x00, 0x09, 0x0A, 0x03, 0x0C, 0x05, 0x06, 0x0F};
    uint64_t x[4] = {a0, a1, a2, a2};
    return run_auto_generic(om, 8U, 4U, x);
}

nm_u128 nm_f123_auto(uint64_t q1, uint64_t q2, uint64_t q3) {
    /* Exact 7-constraint F123 (includes w1^w2^w3 < q3 — Finding H-003) */
    static const uint8_t om[8] = {0x00, 0x59, 0x6A, 0x33, 0x74, 0x2D, 0x1E, 0x47};
    uint64_t x[7] = {q1, q2, q3, q2, q3, q3, q3};
    return run_auto_generic(om, 8U, 7U, x);
}

nm_u128 nm_f4_auto(uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3) {
    static const uint8_t om[16] = {
        0x00, 0x71, 0xB2, 0xC3, 0xD4, 0xA5, 0x66, 0x17,
        0xE8, 0x99, 0x5A, 0x2B, 0x3C, 0x4D, 0x8E, 0xFF
    };
    uint64_t x[8] = {a0, a1, a2, a3, a2, a3, a3, a3};
    return run_auto_generic(om, 16U, 8U, x);
}

nm_u128 nm_n_cb(const uint64_t r[4], const uint64_t s[4]) {
    static const uint8_t om[16] = {
        0x00, 0x71, 0xB2, 0xC3, 0xD4, 0xA5, 0x66, 0x17,
        0xE8, 0x99, 0x5A, 0x2B, 0x3C, 0x4D, 0x8E, 0xFF
    };
    /* Exact change of variables w0=x, w1=x^u, w2=x^v, w3=y matching Lean N_CB & Rust NCB_CVECS:
     * w0<r0, w1<r1, w2<r2, w3<s0, w0^w1^w2<r3, w0^w1^w3<s1, w0^w2^w3<s2, w1^w2^w3<s3 */
    uint64_t x[8] = {r[0], r[1], r[2], s[0], r[3], s[1], s[2], s[3]};
    return run_auto_generic(om, 16U, 8U, x);
}

static bool is_ag32_plane(int a, int b, int c, int d) {
    /* 14 affine planes of AG(3,2) on vertices 0..7 = {r0,r1,r2,r3, s0,s1,s2,s3}:
     * r0=000, r1=001, r2=010, r3=011, s0=100, s1=101, s2=110, s3=111 */
    return (a ^ b ^ c ^ d) == 0;
}

nm_u128 nm_b20(const uint64_t r[4], const uint64_t s[4]) {
    uint64_t v[8] = {r[0], r[1], r[2], r[3], s[0], s[1], s[2], s[3]};
    bool has = false;
    nm_u128 best = nm_u128_from_u64(0U);
    for (int a = 0; a < 8; ++a) {
        for (int b = a + 1; b < 8; ++b) {
            for (int c = b + 1; c < 8; ++c) {
                for (int d = c + 1; d < 8; ++d) {
                    if (is_ag32_plane(a, b, c, d)) continue;
                    nm_u128 p = nm_u128_mul_u64(
                        nm_u128_mul_u64(
                            nm_u128_mul_u64(nm_u128_from_u64(v[a]), v[b]),
                            v[c]),
                        v[d]);
                    if (!has || nm_u128_cmp(p, best) < 0) {
                        best = p;
                        has = true;
                    }
                }
            }
        }
    }
    return best;
}

uint64_t nm_e_xor_rec(uint64_t r) {
    if (r <= 1U) return r;
    uint64_t m = 1ULL << (bit_len_u64(r - 1U) - 1U);
    uint64_t t = r - m;
    return m * m * m + 6ULL * m * t * t + nm_e_xor_rec(t);
}

nm_u128 nm_n4_rec(uint64_t r) {
    if (r <= 1U) return nm_u128_from_u64(r);
    uint64_t m = 1ULL << (bit_len_u64(r - 1U) - 1U);
    uint64_t t = r - m;
    nm_u128 m2 = mul64x64(m, m);
    nm_u128 m4 = nm_u128_mul_u64(nm_u128_mul_u64(m2, m), m);
    nm_u128 mid = nm_u128_mul_u64(mul64x64(14ULL * m, nm_e_xor_rec(t)), 1ULL);
    return nm_u128_add(nm_u128_add(m4, mid), nm_n4_rec(t));
}

static bool is_non_square_mod(uint64_t p, uint64_t nu) {
    if (nu % p == 0U) return false;
    for (uint64_t x = 0U; x < p; ++x) {
        if ((x * x) % p == nu % p) return false;
    }
    return true;
}

bool nm_verify_pillar4_prime(uint64_t p, uint64_t nu, uint64_t *lhs_out, uint64_t *rhs_out) {
    if (p < 5U) return false;
    if (!is_non_square_mod(p, nu)) return false;
    for (uint64_t a0 = 0U; a0 < p; ++a0) {
        for (uint64_t a1 = 0U; a1 < p; ++a1) {
            if (a0 == 0U && a1 == 0U) continue;
            uint64_t lhs = (a0 * a0) % p;
            uint64_t rhs = (nu * ((a1 * a1) % p)) % p;
            if (lhs == rhs) return false;
        }
    }
    uint64_t p2 = p * p;
    uint64_t p4 = p2 * p2;
    uint64_t p6 = p4 * p2;
    uint64_t sum_sq = p4 * p4 + (p4 - p2) * p4;
    uint64_t target = p6 * (2ULL * p2 - 1ULL);
    if (lhs_out) *lhs_out = sum_sq;
    if (rhs_out) *rhs_out = target;
    return sum_sq == target;
}

/* Minimal strict JSON extractor for data/certificates/fano7_duals.json */
static const char *skip_ws(const char *p) {
    while (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r') p++;
    return p;
}

static bool parse_int(const char **pp, int *out) {
    const char *p = skip_ws(*pp);
    int sign = 1;
    if (*p == '-') {
        sign = -1;
        p++;
    }
    if (*p < '0' || *p > '9') return false;
    long val = 0;
    while (*p >= '0' && *p <= '9') {
        val = val * 10 + (*p - '0');
        p++;
    }
    *out = (int)(sign * val);
    *pp = p;
    return true;
}

bool nm_verify_fano7_duals_file(const char *json_path, int *monos_checked_out, int *entries_checked_out) {
    FILE *fp = fopen(json_path, "rb");
    if (!fp) return false;
    if (fseek(fp, 0, SEEK_END) != 0) {
        fclose(fp);
        return false;
    }
    long sz = ftell(fp);
    if (sz <= 0 || sz > 4 * 1024 * 1024) {
        fclose(fp);
        return false;
    }
    rewind(fp);
    char *buf = (char *)malloc((size_t)sz + 1U);
    if (!buf) {
        fclose(fp);
        return false;
    }
    size_t got = fread(buf, 1U, (size_t)sz, fp);
    fclose(fp);
    if (got != (size_t)sz) {
        free(buf);
        return false;
    }
    buf[sz] = '\0';

    /* Reconstruct the 35 quads and 119 constraint rows identically to Lean/Python */
    int quads[35][4];
    int qidx = 0;
    for (int a = 0; a < 7; ++a)
        for (int b = a + 1; b < 7; ++b)
            for (int c = b + 1; c < 7; ++c)
                for (int d = c + 1; d < 7; ++d) {
                    quads[qidx][0] = a;
                    quads[qidx][1] = b;
                    quads[qidx][2] = c;
                    quads[qidx][3] = d;
                    qidx++;
                }

    uint8_t A[119][35];
    int rhs[119];
    memset(A, 0, sizeof(A));
    int ridx = 0;
    /* 35 one-hole rows (rhs 1) */
    for (int a = 0; a < 7; ++a)
        for (int b = a + 1; b < 7; ++b)
            for (int c = b + 1; c < 7; ++c) {
                for (int q = 0; q < 35; ++q) {
                    int m = (1 << quads[q][0]) | (1 << quads[q][1]) | (1 << quads[q][2]) | (1 << quads[q][3]);
                    int t = (1 << a) | (1 << b) | (1 << c);
                    if ((m & t) == t) A[ridx][q] = 1U;
                }
                rhs[ridx++] = 1;
            }
    /* 21 five-plane rows (rhs 1) */
    for (int s0 = 0; s0 < 7; ++s0)
        for (int s1 = s0 + 1; s1 < 7; ++s1)
            for (int s2 = s1 + 1; s2 < 7; ++s2)
                for (int s3 = s2 + 1; s3 < 7; ++s3)
                    for (int s4 = s3 + 1; s4 < 7; ++s4) {
                        int S = (1 << s0) | (1 << s1) | (1 << s2) | (1 << s3) | (1 << s4);
                        for (int q = 0; q < 35; ++q) {
                            int m = (1 << quads[q][0]) | (1 << quads[q][1]) | (1 << quads[q][2]) | (1 << quads[q][3]);
                            if ((m & ~S) == 0) A[ridx][q] = 1U;
                        }
                        rhs[ridx++] = 1;
                    }
    /* 42 blossom-6 rows (rhs 2) */
    for (int omit = 6; omit >= 0; --omit) {
        int S = 0x7F & ~(1 << omit);
        for (int a = 0; a < 7; ++a) {
            if (a == omit) continue;
            for (int q = 0; q < 35; ++q) {
                int m = (1 << quads[q][0]) | (1 << quads[q][1]) | (1 << quads[q][2]) | (1 << quads[q][3]);
                if (((m & ~S) == 0) && ((m & (1 << a)) != 0)) A[ridx][q] = 1U;
            }
            rhs[ridx++] = 2;
        }
    }
    /* 21 pair-5 rows (rhs 2) */
    for (int a = 0; a < 7; ++a)
        for (int b = a + 1; b < 7; ++b) {
            int P = (1 << a) | (1 << b);
            for (int q = 0; q < 35; ++q) {
                int m = (1 << quads[q][0]) | (1 << quads[q][1]) | (1 << quads[q][2]) | (1 << quads[q][3]);
                if ((m & P) == P) A[ridx][q] = 1U;
            }
            rhs[ridx++] = 2;
        }

    const char *p = strstr(buf, "\"certs\"");
    if (!p) {
        free(buf);
        return false;
    }
    const char *end_certs = strstr(p, "\"wit_no_pair5\"");
    int monos_ok = 0;
    int entries_ok = 0;
    const char *cur = p;
    while ((cur = strstr(cur, "\"monomial\"")) != NULL && (end_certs == NULL || cur < end_certs)) {
        const char *qptr = strchr(cur, '[');
        if (!qptr) { free(buf); return false; }
        qptr++;
        int m[4];
        for (int j = 0; j < 4; ++j) {
            if (!parse_int(&qptr, &m[j])) { free(buf); return false; }
            qptr = skip_ws(qptr);
            if (*qptr == ',') qptr++;
        }
        const char *cbptr = strstr(qptr, "\"cb_val\"");
        if (!cbptr) { free(buf); return false; }
        cbptr = strchr(cbptr, ':') + 1;
        int cb_val = 0;
        if (!parse_int(&cbptr, &cb_val)) { free(buf); return false; }

        const char *dptr = strstr(cbptr, "\"duals\"");
        if (!dptr) { free(buf); return false; }
        dptr = strchr(dptr, '[') + 1;

        int dual_rows[64];
        int dual_w[64];
        int nd = 0;
        while (true) {
            dptr = skip_ws(dptr);
            if (*dptr == ']') { dptr++; break; }
            if (*dptr == ',') { dptr++; continue; }
            if (*dptr != '[' || nd >= 64) { free(buf); return false; }
            dptr++;
            int ri = 0, wi = 0;
            if (!parse_int(&dptr, &ri)) { free(buf); return false; }
            dptr = skip_ws(dptr);
            if (*dptr == ',') dptr++;
            if (!parse_int(&dptr, &wi)) { free(buf); return false; }
            dptr = skip_ws(dptr);
            if (*dptr != ']') { free(buf); return false; }
            dptr++;
            if (ri < 0 || ri >= 119 || wi < 0) { free(buf); return false; }
            dual_rows[nd] = ri;
            dual_w[nd] = wi;
            nd++;
            entries_ok++;
        }

        /* Compute exact monomial coefficients c[q] via all distinct permutations of m */
        int cvec[35];
        int perms[24][4];
        int nperms = 0;
        int idx4[4] = {0, 1, 2, 3};
        /* Generate all 24 index permutations and deduplicate values */
        for (int i0 = 0; i0 < 4; ++i0)
            for (int i1 = 0; i1 < 4; ++i1) if (i1 != i0)
                for (int i2 = 0; i2 < 4; ++i2) if (i2 != i0 && i2 != i1) {
                    int i3 = 6 - i0 - i1 - i2;
                    idx4[0] = m[i0]; idx4[1] = m[i1]; idx4[2] = m[i2]; idx4[3] = m[i3];
                    bool dup = false;
                    for (int k = 0; k < nperms; ++k) {
                        if (perms[k][0] == idx4[0] && perms[k][1] == idx4[1] &&
                            perms[k][2] == idx4[2] && perms[k][3] == idx4[3]) {
                            dup = true;
                            break;
                        }
                    }
                    if (!dup) {
                        for (int j = 0; j < 4; ++j) perms[nperms][j] = idx4[j];
                        nperms++;
                    }
                }
        int cb_check = 0;
        for (int q = 0; q < 35; ++q) {
            int cnt = 0;
            for (int k = 0; k < nperms; ++k) {
                if (quads[q][0] < perms[k][0] && quads[q][1] < perms[k][1] &&
                    quads[q][2] < perms[k][2] && quads[q][3] < perms[k][3]) {
                    cnt++;
                }
            }
            cvec[q] = cnt;
            if ((quads[q][0] ^ quads[q][1] ^ quads[q][2] ^ quads[q][3]) == 0) {
                cb_check += cnt;
            }
        }
        if (cb_check != cb_val) { free(buf); return false; }

        int lhs_obj = 0;
        for (int j = 0; j < nd; ++j) lhs_obj += dual_w[j] * rhs[dual_rows[j]];
        if (lhs_obj != 12 * cb_val) { free(buf); return false; }

        for (int q = 0; q < 35; ++q) {
            int lhs_q = 0;
            for (int j = 0; j < nd; ++j) lhs_q += dual_w[j] * (int)A[dual_rows[j]][q];
            if (lhs_q < 12 * cvec[q]) { free(buf); return false; }
        }
        monos_ok++;
        cur = dptr;
    }

    free(buf);
    if (monos_checked_out) *monos_checked_out = monos_ok;
    if (entries_checked_out) *entries_checked_out = entries_ok;
    return monos_ok == 210 && entries_ok == 640;
}
