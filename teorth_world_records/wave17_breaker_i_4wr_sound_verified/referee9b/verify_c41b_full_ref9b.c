/*
 * Hostile Zero-Shared-Code Clean-Room Soundness Referee #9B Exhaustive Verifier
 * for C_41b UB (Ambidextrous Moving Sofa Constant).
 *
 * Strictly ZERO IEEE-754 floating-point arithmetic anywhere!
 * Architecture: Exact Cramer-Vertex Integer Half-Plane Intersection Engine +
 *               Exact GNU GMP mpq_t fallback & cross-check!
 *
 * Why this is 100% exact AND blazingly fast (0 GCDs during polygon clipping!):
 *   For a leaf box with max axis dyadic shift S (common scale M = 2^(S+1)),
 *   every half-plane a*x + b*y <= rhs is multiplied by 185 * M to obtain an
 *   EXACT integer half-plane A*x + B*y <= C where:
 *     A, B in {-185, -153, -104, 0, 104, 153, 185}  (|A|, |B| <= 185)
 *     C is an exact int64_t (scaled by 185*M; |C| < 2^45).
 *   Every polygon edge carries its exact defining half-plane index eid.
 *   When clipping edge eid_e against new half-plane eid_h, the new vertex is
 *   computed DIRECTLY as the exact Cramer intersection of the two original
 *   integer lines eid_e and eid_h:
 *     D = A1*B2 - A2*B1  (|D| <= 68450, ALWAYS fits in int32_t!)
 *     X = C1*B2 - C2*B1  (exact i128, represents x * M * D)
 *     Y = A1*C2 - A2*C1  (exact i128, represents y * M * D)
 *   Denominators NEVER grow across clips! Every vertex has |D| <= 68450!
 *   Any box with S > 30 or intermediate overflow automatically falls back to
 *   exact GNU GMP mpq_t (arbitrary precision).
 *
 * Compile ONLY in /tmp/ and delete binary immediately after execution:
 *   gcc -O3 -Wall -Wextra -Werror -fopenmp -I$CONDA_PREFIX/include \
 *       -L$CONDA_PREFIX/lib -Wl,-rpath,$CONDA_PREFIX/lib \
 *       verify_c41b_full_ref9b.c -lgmp -lz -o /tmp/ref9b_c41b
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <zlib.h>
#include <gmp.h>
#include <omp.h>

typedef __int128 i128;
typedef unsigned __int128 u128;

static const int CS_N[4] = {153, 104, 153, 104};
static const int SS_N[4] = {104, 153, 104, 153};
static const int IS_R[4] = {0, 0, 1, 1};
static const int XIDX[4] = {-1, 1, 3, 5};
static const int YIDX[4] = {0, 2, 4, 6};
static const int YJ[4]   = {1, 1, 0, 0};

typedef struct {
    int64_t lo_n[7];
    int64_t hi_n[7];
    uint8_t s[7];
    uint8_t op;
    uint16_t bmask;
} leaf_job_t;

/* Exact integer half-plane: A*(x*M) + B*(y*M) <= C, where M = 2^S_box, A,B in [-185,185].
 * Notice in original coordinates: (A/185)*x + (B/185)*y <= C / (185 * M). */
typedef struct {
    int32_t A, B;
    i128 C;
    int vidx;   /* -1 for fixed strip walls, 0..6 for z[vidx] */
    int csign;  /* +1 or -1 */
} ihp_t;

/* Homogeneous vertex: x*M = X/D, y*M = Y/D with D > 0, |D| <= 68450 */
typedef struct {
    i128 X, Y;
    int64_t D;
    int eid; /* half-plane index owning edge i -> (i+1)%n */
} vtx_t;

typedef struct {
    int n;
    vtx_t v[24];
} ipoly_t;

static inline u128 abs128(i128 x) { return x < 0 ? (u128)(-x) : (u128)x; }

/* Exact Cramer intersection of half-planes h1 and h2 (guarantees D > 0) */
static inline vtx_t intersect_hps(const ihp_t *h1, const ihp_t *h2, int eid, int *err) {
    int64_t D = (int64_t)h1->A * (int64_t)h2->B - (int64_t)h2->A * (int64_t)h1->B;
    if (D == 0) { *err = 1; return (vtx_t){0, 0, 1, eid}; }
    i128 X = h1->C * (i128)h2->B - h2->C * (i128)h1->B;
    i128 Y = (i128)h1->A * h2->C - (i128)h2->A * h1->C;
    if (D < 0) { D = -D; X = -X; Y = -Y; }
    return (vtx_t){X, Y, D, eid};
}

static void init_base_ipoly(ipoly_t *P, ihp_t hps[16], i128 M) {
    /* Base strip [-10, 10] x [0, 1] as 4 exact half-planes at indices 0..3:
     *   0: y >= 0    ->   0*x - 185*y <= 0
     *   1: x <= 10   -> 185*x +   0*y <= 1850*M
     *   2: y <= 1    ->   0*x + 185*y <= 185*M
     *   3: x >= -10  -> -185*x +  0*y <= 1850*M */
    hps[0] = (ihp_t){   0, -185,         0, -1, 0};
    hps[1] = (ihp_t){ 185,    0,  1850 * M, -1, 0};
    hps[2] = (ihp_t){   0,  185,   185 * M, -1, 0};
    hps[3] = (ihp_t){-185,    0,  1850 * M, -1, 0};

    P->n = 4;
    P->v[0] = (vtx_t){-10 * M, 0, 1, 0};
    P->v[1] = (vtx_t){ 10 * M, 0, 1, 1};
    P->v[2] = (vtx_t){ 10 * M, M, 1, 2};
    P->v[3] = (vtx_t){-10 * M, M, 1, 3};
}

static void clip_ipoly(const ipoly_t *in, const ihp_t hps[16], int hid, ipoly_t *out, int *err) {
    out->n = 0;
    if (*err || in->n < 3) return;
    const ihp_t *H = &hps[hid];
    int sgn[24];
    for (int i = 0; i < in->n; i++) {
        i128 lhs = (i128)H->A * in->v[i].X + (i128)H->B * in->v[i].Y;
        i128 rhs = H->C * (i128)in->v[i].D;
        sgn[i] = (lhs < rhs) ? -1 : ((lhs > rhs) ? 1 : 0);
    }
    ipoly_t tmp;
    tmp.n = 0;
    for (int i = 0; i < in->n; i++) {
        int j = (i + 1 == in->n) ? 0 : i + 1;
        int in1 = (sgn[i] <= 0);
        int in2 = (sgn[j] <= 0);
        if (in1 && in2) {
            tmp.v[tmp.n++] = in->v[i];
        } else if (in1 && !in2) {
            tmp.v[tmp.n++] = in->v[i];
            if (sgn[i] < 0) {
                tmp.v[tmp.n++] = intersect_hps(&hps[in->v[i].eid], H, hid, err);
            } else {
                /* Vertex i already lies strictly on H -> update its outgoing edge to hid */
                tmp.v[tmp.n - 1].eid = hid;
            }
        } else if (!in1 && in2) {
            if (sgn[j] < 0) {
                tmp.v[tmp.n++] = intersect_hps(&hps[in->v[i].eid], H, in->v[i].eid, err);
            }
            /* If sgn[j] == 0, vertex j will be emitted on the next iteration with its own eid */
        }
        if (*err) return;
    }
    /* Remove any degenerate zero-length consecutive vertices */
    for (int i = 0; i < tmp.n; i++) {
        int j = (i + 1 == tmp.n) ? 0 : i + 1;
        i128 dx = tmp.v[j].X * (i128)tmp.v[i].D - tmp.v[i].X * (i128)tmp.v[j].D;
        i128 dy = tmp.v[j].Y * (i128)tmp.v[i].D - tmp.v[i].Y * (i128)tmp.v[j].D;
        if (dx != 0 || dy != 0) {
            out->v[out->n++] = tmp.v[i];
        }
    }
    if (out->n < 3) out->n = 0;
}

/* Check all vertices strictly inside (-10*M, 10*M) */
static int check_no_xcap(const ipoly_t *P, i128 M) {
    i128 lim = 10 * M;
    for (int i = 0; i < P->n; i++) {
        i128 cap = lim * (i128)P->v[i].D;
        if (P->v[i].X <= -cap || P->v[i].X >= cap) return 0;
    }
    return 1;
}

/* Checked i128 arithmetic with zero-GCD fixed-point outward rounding (scale 2^50) */
static const i128 Q128_LIM = ((i128)1 << 124);

static inline i128 smul(i128 a, i128 b, int *ovf) {
    if (a == 0 || b == 0) return 0;
    if (abs128(a) > (u128)Q128_LIM / abs128(b)) { *ovf = 1; return 0; }
    return a * b;
}
static inline i128 sadd(i128 a, i128 b, int *ovf) {
    if ((b > 0 && a > Q128_LIM - b) || (b < 0 && a < -Q128_LIM - b)) { *ovf = 1; return 0; }
    return a + b;
}

#define FP_BITS 50
#define FP_ONE ((i128)1 << FP_BITS)

static inline i128 ceil_div_pos128(i128 num, i128 den) {
    return (num + den - 1) / den;
}

/* Outward-rounded upper bound (scaled by FP_ONE) on Area(P) without cross-edge GCD blowup!
 * Uses interval rounding on each signed shoelace edge term:
 *   term = (X_i*Y_j - X_j*Y_i) / (2*M^2 * D_i * D_j)
 *   ceil(term * FP_ONE) summed over all edges >= Area(P) * FP_ONE! */
static i128 ipoly_area_fp_ceil(const ipoly_t *P, int S, int *ovf) {
    if (P->n < 3) return 0;
    int tz = 2 * S + 1; /* twoM2 = 2^tz */
    int net_sh = FP_BITS - tz;
    i128 acc = 0;
    for (int i = 0; i < P->n; i++) {
        int j = (i + 1 == P->n) ? 0 : i + 1;
        i128 num = sadd(smul(P->v[i].X, P->v[j].Y, ovf), -smul(P->v[j].X, P->v[i].Y, ovf), ovf);
        i128 den = (i128)P->v[i].D * (i128)P->v[j].D;
        if (*ovf) return 0;
        if (net_sh >= 0) {
            if (abs128(num) > ((u128)Q128_LIM >> net_sh)) { *ovf = 1; return 0; }
            num <<= net_sh;
        } else {
            int rsh = -net_sh;
            if (abs128(den) > ((u128)Q128_LIM >> rsh)) { *ovf = 1; return 0; }
            den <<= rsh;
        }
        /* True ceiling of signed num / den (den > 0) */
        i128 q = (num >= 0) ? ((num + den - 1) / den) : (num / den);
        acc += q;
    }
    return acc;
}

/* Lower bound (scaled by FP_ONE) on Area(P) using floor of each signed shoelace term */
static i128 ipoly_area_fp_floor(const ipoly_t *P, int S, int *ovf) {
    if (P->n < 3) return 0;
    int tz = 2 * S + 1;
    int net_sh = FP_BITS - tz;
    i128 acc = 0;
    for (int i = 0; i < P->n; i++) {
        int j = (i + 1 == P->n) ? 0 : i + 1;
        i128 num = sadd(smul(P->v[i].X, P->v[j].Y, ovf), -smul(P->v[j].X, P->v[i].Y, ovf), ovf);
        i128 den = (i128)P->v[i].D * (i128)P->v[j].D;
        if (*ovf) return 0;
        if (net_sh >= 0) {
            if (abs128(num) > ((u128)Q128_LIM >> net_sh)) { *ovf = 1; return 0; }
            num <<= net_sh;
        } else {
            int rsh = -net_sh;
            if (abs128(den) > ((u128)Q128_LIM >> rsh)) { *ovf = 1; return 0; }
            den <<= rsh;
        }
        /* True floor of signed num / den (den > 0) */
        i128 q = (num >= 0) ? (num / den) : ((num - den + 1) / den);
        acc += q;
    }
    return acc;
}

static void add_arm_ihps(int ci, int arm, i128 ux, i128 uy, i128 hx, i128 hy, i128 M,
                         ihp_t hps[16], int *nhp) {
    int32_t c = CS_N[ci], s = SS_N[ci];
    int xi = XIDX[ci], yi = YIDX[ci];
    if (!IS_R[ci]) {
        if (arm == 0) {
            hps[(*nhp)++] = (ihp_t){ c, -s, 185 * (ux + hx + M), xi,  1};
            hps[(*nhp)++] = (ihp_t){ s,  c, 185 * (uy + hy + M), yi,  1};
            hps[(*nhp)++] = (ihp_t){-s, -c, 185 * (-uy + hy),    yi, -1};
        } else {
            hps[(*nhp)++] = (ihp_t){ c, -s, 185 * (ux + hx + M), xi,  1};
            hps[(*nhp)++] = (ihp_t){-c,  s, 185 * (-ux + hx),    xi, -1};
            hps[(*nhp)++] = (ihp_t){-s, -c, 185 * (-uy + hy - M), yi, -1};
        }
    } else {
        if (arm == 0) {
            hps[(*nhp)++] = (ihp_t){-c,  s, 185 * (-ux + hx),    xi, -1};
            hps[(*nhp)++] = (ihp_t){ s,  c, 185 * (uy + hy + M), yi,  1};
            hps[(*nhp)++] = (ihp_t){-s, -c, 185 * (-uy + hy),    yi, -1};
        } else {
            hps[(*nhp)++] = (ihp_t){ c, -s, 185 * (ux + hx + M), xi,  1};
            hps[(*nhp)++] = (ihp_t){-c,  s, 185 * (-ux + hx),    xi, -1};
            hps[(*nhp)++] = (ihp_t){ s,  c, 185 * (uy + hy),     yi,  1};
        }
    }
}

/* Returns outward-rounded upper bound (scaled by FP_ONE) on Area(E_sig(B)),
 * and sets *is_nonzero = 1 iff exact polygon has positive area (non-degenerate). */
static i128 enlarged_area_fp_ceil(int sig, const i128 z0[7], const i128 h[7], i128 M, int S, int *ovf, int *cap_bad, int *is_nonzero) {
    ihp_t hps[16];
    ipoly_t cur, nxt;
    init_base_ipoly(&cur, hps, M);
    int nhp = 4;
    for (int ci = 0; ci < 4 && cur.n >= 3; ci++) {
        int xi = XIDX[ci], yi = YIDX[ci];
        i128 ux = (xi >= 0) ? z0[xi] : 0;
        i128 hx = (xi >= 0) ? h[xi] : 0;
        int start = nhp;
        add_arm_ihps(ci, (sig >> ci) & 1, ux, z0[yi], hx, h[yi], M, hps, &nhp);
        for (int hid = start; hid < nhp && cur.n >= 3; hid++) {
            clip_ipoly(&cur, hps, hid, &nxt, ovf);
            cur = nxt;
            if (*ovf) return 0;
        }
    }
    if (cur.n < 3) { *is_nonzero = 0; return 0; }
    if (!check_no_xcap(&cur, M)) { *cap_bad = 1; return 0; }
    i128 ub = ipoly_area_fp_ceil(&cur, S, ovf);
    if (*ovf) return 0;
    /* Note: for SAP (0x80), we need to be 100% certain whether Area == 0; if ub > 0, check exact! */
    if (ub <= 0) {
        /* Could only be <= 0 if exact area == 0! */
        *is_nonzero = 0;
        return 0;
    }
    *is_nonzero = 1;
    return ub;
}

/* Returns: 1 = CERTIFIED PASS, 0 = DEFINITE FAIL, -1 = FALLBACK TO EXACT GMP */
static int verify_leaf_fast(const leaf_job_t *job, int64_t tgt_num, int64_t tgt_den) {
    int max_s = 0;
    for (int k = 0; k < 7; k++) if (job->s[k] > max_s) max_s = job->s[k];
    int S = max_s + 1;
    if (S > 24) return -1;
    i128 M = (i128)1 << S;
    i128 lo[7], hi[7], z0[7], h[7];
    for (int k = 0; k < 7; k++) {
        int sh = S - (int)job->s[k];
        lo[k] = (i128)job->lo_n[k] << sh;
        hi[k] = (i128)job->hi_n[k] << sh;
        z0[k] = (lo[k] + hi[k]) >> 1;
        h[k]  = (hi[k] - lo[k]) >> 1;
    }

    if (job->op == 0x83) {
        for (int ci = 0; ci < 4; ci++) {
            i128 c = CS_N[ci], s = SS_N[ci], yj = (i128)YJ[ci] * M;
            int xi = XIDX[ci], yi = YIDX[ci];
            i128 ux_lo = (xi >= 0) ? lo[xi] : 0;
            i128 ux_hi = (xi >= 0) ? hi[xi] : 0;
            if (c * (yj + hi[yi]) - s * ux_lo < 0) return 1;
            if (c * (yj + lo[yi]) - s * (M + ux_hi) > 185 * M) return 1;
        }
        return 0;
    }

    int ovf = 0, cap_bad = 0;
    /* Lower bound on target * FP_ONE: floor(tgt_num * FP_ONE / tgt_den).
     * If our outward-rounded UB <= tgt_fp_lo, then true_ub <= UB/FP_ONE <= tgt_num/tgt_den! */
    i128 tgt_fp_lo = ((i128)tgt_num * FP_ONE) / (i128)tgt_den;

    if (job->op == 0x80) {
        int arm_mask[4] = {0, 0, 0, 0};
        for (int sig = 0; sig < 16; sig++) {
            int nz = 0;
            enlarged_area_fp_ceil(sig, z0, h, M, S, &ovf, &cap_bad, &nz);
            if (ovf) return -1;
            if (cap_bad) return -1;
            if (nz) {
                for (int ci = 0; ci < 4; ci++) arm_mask[ci] |= (1 << ((sig >> ci) & 1));
            }
        }
        for (int ci = 0; ci < 4; ci++) if (arm_mask[ci] != 3) return 1;
        /* If a sliver had ub > 0 due to rounding only, let GMP decide definitively! */
        return -1;
    }

    if (job->op == 0x81) {
        i128 tot_fp = 0;
        for (int sig = 0; sig < 16; sig++) {
            int nz = 0;
            i128 a = enlarged_area_fp_ceil(sig, z0, h, M, S, &ovf, &cap_bad, &nz);
            if (ovf || cap_bad) return -1;
            tot_fp += a;
        }
        if (tot_fp <= tgt_fp_lo) return 1;
        return -1; /* fall back to exact GMP to decide borderline/fail */
    }

    if (job->op == 0x82) {
        /* Pure zero-GCD interval outward-rounded __int128 arithmetic at scale FP_ONE = 2^50!
         *   sum_A0_hi:    upper bound on sum A0 * FP_ONE
         *   sum_g_lo/hi:  exact interval [sum_g_lo[k], sum_g_hi[k]] enclosing (sum g[k]) * FP_ONE
         *                 (so |sum g[k]| <= max(|sum_g_lo[k]|, |sum_g_hi[k]|) / FP_ONE!)
         *   sum_quad_hi:  upper bound on sum (lin_abs^2 / (4 * A0)) * FP_ONE
         *   sum_enl_hi:   upper bound on sum Area(E_sig) * FP_ONE
         * ZERO GCD CALLS ANYWHERE IN THE ENTIRE LEAF!! */
        i128 sum_A0_hi = 0, sum_quad_hi = 0, sum_enl_hi = 0;
        i128 sum_g_lo[7] = {0}, sum_g_hi[7] = {0};

        for (int sig = 0; sig < 16; sig++) {
            if ((job->bmask >> sig) & 1) {
                ihp_t hps[16];
                ipoly_t cur, nxt;
                init_base_ipoly(&cur, hps, M);
                int nhp = 4;
                for (int ci = 0; ci < 4; ci++) {
                    int xi = XIDX[ci], yi = YIDX[ci];
                    i128 ux = (xi >= 0) ? z0[xi] : 0;
                    int start = nhp;
                    add_arm_ihps(ci, (sig >> ci) & 1, ux, z0[yi], 0, 0, M, hps, &nhp);
                    for (int hid = start; hid < nhp && cur.n >= 3; hid++) {
                        clip_ipoly(&cur, hps, hid, &nxt, &ovf);
                        cur = nxt;
                        if (ovf) return -1;
                    }
                }
                if (cur.n < 3) return -1;
                if (!check_no_xcap(&cur, M)) return -1;

                i128 A0_lo = ipoly_area_fp_floor(&cur, S, &ovf);
                i128 A0_hi = ipoly_area_fp_ceil(&cur, S, &ovf);
                if (ovf || A0_lo <= 0) return -1;

                i128 g_lo[7] = {0}, g_hi[7] = {0};
                for (int i = 0; i < cur.n; i++) {
                    int j = (i + 1 == cur.n) ? 0 : i + 1;
                    int eid = cur.v[i].eid;
                    const ihp_t *H = &hps[eid];
                    /* Verify exact integer incidence of BOTH endpoints on assigned half-plane */
                    if ((i128)H->A * cur.v[i].X + (i128)H->B * cur.v[i].Y != H->C * (i128)cur.v[i].D) return -1;
                    if ((i128)H->A * cur.v[j].X + (i128)H->B * cur.v[j].Y != H->C * (i128)cur.v[j].D) return -1;
                    if (H->vidx >= 0) {
                        /* True edge length L_real = L_num / (185 * M * D_i * D_j)
                         * Scaled by FP_ONE = 2^50: (L_num * 2^(50 - S)) / (185 * D_i * D_j) */
                        i128 dx_num = sadd(smul(cur.v[j].X, cur.v[i].D, &ovf), -smul(cur.v[i].X, cur.v[j].D, &ovf), &ovf);
                        i128 dy_num = sadd(smul(cur.v[j].Y, cur.v[i].D, &ovf), -smul(cur.v[i].Y, cur.v[j].D, &ovf), &ovf);
                        i128 L_num = sadd(smul(-(i128)H->B, dx_num, &ovf), smul((i128)H->A, dy_num, &ovf), &ovf);
                        i128 L_den = (i128)185 * (i128)cur.v[i].D * (i128)cur.v[j].D;
                        if (ovf || L_num <= 0) return -1;
                        int sh = FP_BITS - S;
                        if (abs128(L_num) > ((u128)Q128_LIM >> sh)) return -1;
                        i128 scaled = L_num << sh;
                        i128 L_fl = scaled / L_den;
                        i128 L_cl = (scaled + L_den - 1) / L_den;
                        if (H->csign > 0) {
                            g_lo[H->vidx] += L_fl;
                            g_hi[H->vidx] += L_cl;
                        } else {
                            g_lo[H->vidx] -= L_cl;
                            g_hi[H->vidx] -= L_fl;
                        }
                    }
                }

                /* Compute lin_abs_hi = ceil(sum_k |g_sig[k]| * h_real[k] * FP_ONE)
                 * Note h_real[k] = h[k] / 2^S -> ceil(g_abs * h[k] / 2^S) */
                i128 lin_abs_hi = 0;
                for (int k = 0; k < 7; k++) {
                    sum_g_lo[k] += g_lo[k];
                    sum_g_hi[k] += g_hi[k];
                    i128 ga = (abs128(g_lo[k]) > abs128(g_hi[k])) ? (i128)abs128(g_lo[k]) : (i128)abs128(g_hi[k]);
                    i128 prod = smul(ga, h[k], &ovf);
                    if (ovf) return -1;
                    lin_abs_hi += (prod + M - 1) >> S;
                }

                /* quad_sig = lin_abs^2 / (4 * A0) -> scaled by FP_ONE:
                 *   ceil( (lin_abs_hi^2) / (4 * A0_lo) )
                 * (Check units: lin_abs_hi is scaled by FP_ONE, so lin_abs_hi^2 is scaled by FP_ONE^2;
                 *  dividing by 4 * A0_lo (scaled by FP_ONE) yields scale FP_ONE!) */
                i128 lin2 = smul(lin_abs_hi, lin_abs_hi, &ovf);
                if (ovf) return -1;
                i128 quad_hi = ceil_div_pos128(lin2, 4 * A0_lo);
                sum_A0_hi += A0_hi;
                sum_quad_hi += quad_hi;
            } else {
                int nz = 0;
                i128 a = enlarged_area_fp_ceil(sig, z0, h, M, S, &ovf, &cap_bad, &nz);
                if (ovf || cap_bad) return -1;
                sum_enl_hi += a;
            }
        }

        i128 sum_lin_hi = 0;
        for (int k = 0; k < 7; k++) {
            i128 ga = (abs128(sum_g_lo[k]) > abs128(sum_g_hi[k])) ? (i128)abs128(sum_g_lo[k]) : (i128)abs128(sum_g_hi[k]);
            i128 prod = smul(ga, h[k], &ovf);
            if (ovf) return -1;
            sum_lin_hi += (prod + M - 1) >> S;
        }
        i128 ub_fp = sum_A0_hi + sum_lin_hi + sum_quad_hi + sum_enl_hi;
        if (ub_fp <= tgt_fp_lo) return 1;
        return -1; /* fall back to exact GMP mpq_t for any borderline/failing leaf! */
    }
    return 0;
}

/* ==================== Exact GNU GMP mpq_t Independent Verifier (Fallback & X-Check) ==================== */

typedef struct { int n; mpq_t x[24], y[24]; int eid[24]; } polygmp_t;
static void polygmp_init(polygmp_t *P) { P->n = 0; for (int i = 0; i < 24; i++) { mpq_init(P->x[i]); mpq_init(P->y[i]); P->eid[i] = -1; } }
static void polygmp_clear(polygmp_t *P) { for (int i = 0; i < 24; i++) { mpq_clear(P->x[i]); mpq_clear(P->y[i]); } }
static void polygmp_copy(polygmp_t *d, const polygmp_t *s) { d->n = s->n; for (int i = 0; i < s->n; i++) { mpq_set(d->x[i], s->x[i]); mpq_set(d->y[i], s->y[i]); d->eid[i] = s->eid[i]; } }
static void polygmp_base(polygmp_t *P) {
    P->n = 4;
    mpq_set_si(P->x[0], -10, 1); mpq_set_si(P->y[0], 0, 1); P->eid[0] = -1;
    mpq_set_si(P->x[1],  10, 1); mpq_set_si(P->y[1], 0, 1); P->eid[1] = -1;
    mpq_set_si(P->x[2],  10, 1); mpq_set_si(P->y[2], 1, 1); P->eid[2] = -1;
    mpq_set_si(P->x[3], -10, 1); mpq_set_si(P->y[3], 1, 1); P->eid[3] = -1;
}

static void clip_polygmp(const polygmp_t *in, const mpq_t a, const mpq_t b, const mpq_t rhs, int hid, polygmp_t *out) {
    out->n = 0;
    if (in->n < 3) return;
    mpq_t d[24], t1, t2, t, dx, dy;
    mpq_inits(t1, t2, t, dx, dy, NULL);
    for (int i = 0; i < in->n; i++) {
        mpq_init(d[i]);
        mpq_mul(t1, a, in->x[i]); mpq_mul(t2, b, in->y[i]);
        mpq_add(d[i], t1, t2); mpq_sub(d[i], d[i], rhs);
    }
    polygmp_t tmp; polygmp_init(&tmp);
    for (int i = 0; i < in->n; i++) {
        int j = (i + 1 == in->n) ? 0 : i + 1;
        int in1 = (mpq_sgn(d[i]) <= 0), in2 = (mpq_sgn(d[j]) <= 0);
        if (in1 && in2) {
            mpq_set(tmp.x[tmp.n], in->x[i]); mpq_set(tmp.y[tmp.n], in->y[i]); tmp.eid[tmp.n++] = in->eid[i];
        } else if (in1 && !in2) {
            mpq_set(tmp.x[tmp.n], in->x[i]); mpq_set(tmp.y[tmp.n], in->y[i]); tmp.eid[tmp.n++] = in->eid[i];
            mpq_sub(t1, d[i], d[j]); mpq_div(t, d[i], t1);
            mpq_sub(dx, in->x[j], in->x[i]); mpq_sub(dy, in->y[j], in->y[i]);
            mpq_mul(t1, t, dx); mpq_add(tmp.x[tmp.n], in->x[i], t1);
            mpq_mul(t2, t, dy); mpq_add(tmp.y[tmp.n], in->y[i], t2);
            tmp.eid[tmp.n++] = hid;
        } else if (!in1 && in2) {
            mpq_sub(t1, d[i], d[j]); mpq_div(t, d[i], t1);
            mpq_sub(dx, in->x[j], in->x[i]); mpq_sub(dy, in->y[j], in->y[i]);
            mpq_mul(t1, t, dx); mpq_add(tmp.x[tmp.n], in->x[i], t1);
            mpq_mul(t2, t, dy); mpq_add(tmp.y[tmp.n], in->y[i], t2);
            tmp.eid[tmp.n++] = in->eid[i];
        }
    }
    for (int i = 0; i < tmp.n; i++) {
        int j = (i + 1 == tmp.n) ? 0 : i + 1;
        if (mpq_cmp(tmp.x[i], tmp.x[j]) != 0 || mpq_cmp(tmp.y[i], tmp.y[j]) != 0) {
            mpq_set(out->x[out->n], tmp.x[i]); mpq_set(out->y[out->n], tmp.y[i]); out->eid[out->n++] = tmp.eid[i];
        }
    }
    if (out->n < 3) out->n = 0;
    for (int i = 0; i < in->n; i++) mpq_clear(d[i]);
    polygmp_clear(&tmp);
    mpq_clears(t1, t2, t, dx, dy, NULL);
}

static void poly_areagmp(const polygmp_t *P, mpq_t out) {
    mpq_set_si(out, 0, 1);
    if (P->n < 3) return;
    mpq_t t1, t2, half; mpq_inits(t1, t2, half, NULL);
    for (int i = 0; i < P->n; i++) {
        int j = (i + 1 == P->n) ? 0 : i + 1;
        mpq_mul(t1, P->x[i], P->y[j]); mpq_mul(t2, P->x[j], P->y[i]);
        mpq_sub(t1, t1, t2); mpq_add(out, out, t1);
    }
    mpq_set_si(half, 1, 2); mpq_mul(out, out, half);
    mpq_clears(t1, t2, half, NULL);
}

typedef struct { mpq_t a, b, rhs; int vidx, csign; } hpgmp_t;
static void set_arm_hpsgmp(int ci, int arm, const mpq_t ux, const mpq_t uy, const mpq_t hx, const mpq_t hy, hpgmp_t out[3]) {
    mpq_t c, s, nc, ns, one, nux, nuy; mpq_inits(c, s, nc, ns, one, nux, nuy, NULL);
    mpq_set_si(c, CS_N[ci], 185); mpq_canonicalize(c);
    mpq_set_si(s, SS_N[ci], 185); mpq_canonicalize(s);
    mpq_neg(nc, c); mpq_neg(ns, s); mpq_set_si(one, 1, 1); mpq_neg(nux, ux); mpq_neg(nuy, uy);
    int xi = XIDX[ci], yi = YIDX[ci];
    if (!IS_R[ci]) {
        if (arm == 0) {
            mpq_set(out[0].a, c);  mpq_set(out[0].b, ns); mpq_add(out[0].rhs, ux, hx); mpq_add(out[0].rhs, out[0].rhs, one); out[0].vidx = xi; out[0].csign =  1;
            mpq_set(out[1].a, s);  mpq_set(out[1].b, c);  mpq_add(out[1].rhs, uy, hy); mpq_add(out[1].rhs, out[1].rhs, one); out[1].vidx = yi; out[1].csign =  1;
            mpq_set(out[2].a, ns); mpq_set(out[2].b, nc); mpq_add(out[2].rhs, nuy, hy);                                      out[2].vidx = yi; out[2].csign = -1;
        } else {
            mpq_set(out[0].a, c);  mpq_set(out[0].b, ns); mpq_add(out[0].rhs, ux, hx); mpq_add(out[0].rhs, out[0].rhs, one); out[0].vidx = xi; out[0].csign =  1;
            mpq_set(out[1].a, nc); mpq_set(out[1].b, s);  mpq_add(out[1].rhs, nux, hx);                                      out[1].vidx = xi; out[1].csign = -1;
            mpq_set(out[2].a, ns); mpq_set(out[2].b, nc); mpq_add(out[2].rhs, nuy, hy); mpq_sub(out[2].rhs, out[2].rhs, one); out[2].vidx = yi; out[2].csign = -1;
        }
    } else {
        if (arm == 0) {
            mpq_set(out[0].a, nc); mpq_set(out[0].b, s);  mpq_add(out[0].rhs, nux, hx);                                      out[0].vidx = xi; out[0].csign = -1;
            mpq_set(out[1].a, s);  mpq_set(out[1].b, c);  mpq_add(out[1].rhs, uy, hy); mpq_add(out[1].rhs, out[1].rhs, one); out[1].vidx = yi; out[1].csign =  1;
            mpq_set(out[2].a, ns); mpq_set(out[2].b, nc); mpq_add(out[2].rhs, nuy, hy);                                      out[2].vidx = yi; out[2].csign = -1;
        } else {
            mpq_set(out[0].a, c);  mpq_set(out[0].b, ns); mpq_add(out[0].rhs, ux, hx); mpq_add(out[0].rhs, out[0].rhs, one); out[0].vidx = xi; out[0].csign =  1;
            mpq_set(out[1].a, nc); mpq_set(out[1].b, s);  mpq_add(out[1].rhs, nux, hx);                                      out[1].vidx = xi; out[1].csign = -1;
            mpq_set(out[2].a, s);  mpq_set(out[2].b, c);  mpq_add(out[2].rhs, uy, hy);                                       out[2].vidx = yi; out[2].csign =  1;
        }
    }
    mpq_clears(c, s, nc, ns, one, nux, nuy, NULL);
}

static int enlarged_areagmp(int sig, mpq_t z0[7], mpq_t h[7], mpq_t out_area) {
    polygmp_t cur, nxt; polygmp_init(&cur); polygmp_init(&nxt); polygmp_base(&cur);
    mpq_t zero, m10, p10; mpq_inits(zero, m10, p10, NULL);
    mpq_set_si(zero, 0, 1); mpq_set_si(m10, -10, 1); mpq_set_si(p10, 10, 1);
    hpgmp_t hps[3]; for (int p = 0; p < 3; p++) { mpq_init(hps[p].a); mpq_init(hps[p].b); mpq_init(hps[p].rhs); }
    for (int ci = 0; ci < 4 && cur.n >= 3; ci++) {
        int xi = XIDX[ci], yi = YIDX[ci];
        set_arm_hpsgmp(ci, (sig >> ci) & 1, (xi >= 0) ? z0[xi] : zero, z0[yi], (xi >= 0) ? h[xi] : zero, h[yi], hps);
        for (int p = 0; p < 3 && cur.n >= 3; p++) { clip_polygmp(&cur, hps[p].a, hps[p].b, hps[p].rhs, -1, &nxt); polygmp_copy(&cur, &nxt); }
    }
    int ok = 1;
    if (cur.n < 3) mpq_set_si(out_area, 0, 1);
    else {
        for (int i = 0; i < cur.n; i++) if (mpq_cmp(cur.x[i], m10) <= 0 || mpq_cmp(cur.x[i], p10) >= 0) ok = 0;
        poly_areagmp(&cur, out_area);
        if (mpq_sgn(out_area) < 0) ok = 0;
    }
    for (int p = 0; p < 3; p++) { mpq_clear(hps[p].a); mpq_clear(hps[p].b); mpq_clear(hps[p].rhs); }
    mpq_clears(zero, m10, p10, NULL);
    polygmp_clear(&cur); polygmp_clear(&nxt);
    return ok;
}

static int verify_leaf_gmp(const leaf_job_t *job, const mpq_t target) {
    mpq_t lo[7], hi[7], z0[7], h[7];
    mpz_t den; mpz_init(den);
    for (int k = 0; k < 7; k++) {
        mpq_inits(lo[k], hi[k], z0[k], h[k], NULL);
        mpz_set_ui(den, 1); mpz_mul_2exp(den, den, job->s[k]);
        mpz_set_si(mpq_numref(lo[k]), job->lo_n[k]); mpz_set(mpq_denref(lo[k]), den); mpq_canonicalize(lo[k]);
        mpz_set_si(mpq_numref(hi[k]), job->hi_n[k]); mpz_set(mpq_denref(hi[k]), den); mpq_canonicalize(hi[k]);
        mpq_add(z0[k], lo[k], hi[k]); mpq_div_2exp(z0[k], z0[k], 1);
        mpq_sub(h[k], hi[k], lo[k]);  mpq_div_2exp(h[k], h[k], 1);
    }
    mpz_clear(den);
    int passed = 0;
    mpq_t zero, one; mpq_inits(zero, one, NULL); mpq_set_si(zero, 0, 1); mpq_set_si(one, 1, 1);

    if (job->op == 0x83) {
        mpq_t c, s, yj, t1, t2, ymax, ymin; mpq_inits(c, s, yj, t1, t2, ymax, ymin, NULL);
        for (int ci = 0; ci < 4; ci++) {
            mpq_set_si(c, CS_N[ci], 185); mpq_canonicalize(c);
            mpq_set_si(s, SS_N[ci], 185); mpq_canonicalize(s);
            mpq_set_si(yj, YJ[ci], 1);
            int xi = XIDX[ci], yi = YIDX[ci];
            mpq_add(t1, yj, hi[yi]); mpq_mul(t1, c, t1); mpq_mul(t2, s, (xi >= 0) ? lo[xi] : zero); mpq_sub(ymax, t1, t2);
            mpq_add(t1, yj, lo[yi]); mpq_mul(t1, c, t1); mpq_add(t2, one, (xi >= 0) ? hi[xi] : zero); mpq_mul(t2, s, t2); mpq_sub(ymin, t1, t2);
            if (mpq_sgn(ymax) < 0 || mpq_cmp(ymin, one) > 0) { passed = 1; break; }
        }
        mpq_clears(c, s, yj, t1, t2, ymax, ymin, NULL);
    } else if (job->op == 0x80) {
        int arm_mask[4] = {0, 0, 0, 0}; mpq_t a; mpq_init(a); int ok = 1;
        for (int sig = 0; sig < 16; sig++) {
            if (!enlarged_areagmp(sig, z0, h, a)) { ok = 0; break; }
            if (mpq_sgn(a) > 0) for (int ci = 0; ci < 4; ci++) arm_mask[ci] |= (1 << ((sig >> ci) & 1));
        }
        mpq_clear(a);
        if (ok) for (int ci = 0; ci < 4; ci++) if (arm_mask[ci] != 3) { passed = 1; break; }
    } else if (job->op == 0x81) {
        mpq_t tot, a; mpq_inits(tot, a, NULL); int ok = 1;
        for (int sig = 0; sig < 16; sig++) {
            if (!enlarged_areagmp(sig, z0, h, a)) { ok = 0; break; }
            mpq_add(tot, tot, a);
        }
        if (ok && mpq_cmp(tot, target) <= 0) passed = 1;
        mpq_clears(tot, a, NULL);
    } else if (job->op == 0x82) {
        mpq_t sum_A0, sum_quad, sum_enl, sum_lin, ub, sum_g[7], g_sig[7], A0, a, lin_abs, t1, t2, four, m10, p10;
        mpq_inits(sum_A0, sum_quad, sum_enl, sum_lin, ub, A0, a, lin_abs, t1, t2, four, m10, p10, NULL);
        mpq_set_si(four, 4, 1); mpq_set_si(m10, -10, 1); mpq_set_si(p10, 10, 1);
        for (int k = 0; k < 7; k++) { mpq_init(sum_g[k]); mpq_init(g_sig[k]); }
        int ok = 1;
        hpgmp_t all_hps[12]; for (int p = 0; p < 12; p++) { mpq_init(all_hps[p].a); mpq_init(all_hps[p].b); mpq_init(all_hps[p].rhs); }
        polygmp_t cur, nxt; polygmp_init(&cur); polygmp_init(&nxt);
        for (int sig = 0; sig < 16 && ok; sig++) {
            if ((job->bmask >> sig) & 1) {
                polygmp_base(&cur); int nhp = 0;
                for (int ci = 0; ci < 4; ci++) {
                    int xi = XIDX[ci], yi = YIDX[ci];
                    set_arm_hpsgmp(ci, (sig >> ci) & 1, (xi >= 0) ? z0[xi] : zero, z0[yi], zero, zero, &all_hps[nhp]);
                    for (int p = 0; p < 3; p++) {
                        int hid = nhp + p;
                        if (cur.n >= 3) { clip_polygmp(&cur, all_hps[hid].a, all_hps[hid].b, all_hps[hid].rhs, hid, &nxt); polygmp_copy(&cur, &nxt); }
                    }
                    nhp += 3;
                }
                poly_areagmp(&cur, A0);
                if (cur.n < 3 || mpq_sgn(A0) <= 0) { ok = 0; break; }
                for (int k = 0; k < 7; k++) mpq_set_si(g_sig[k], 0, 1);
                for (int i = 0; i < cur.n; i++) {
                    if (mpq_cmp(cur.x[i], m10) <= 0 || mpq_cmp(cur.x[i], p10) >= 0) { ok = 0; break; }
                    int j = (i + 1 == cur.n) ? 0 : i + 1;
                    int hid = cur.eid[i];
                    if (hid >= 0) {
                        hpgmp_t *hp = &all_hps[hid];
                        mpq_mul(t1, hp->a, cur.x[i]); mpq_mul(t2, hp->b, cur.y[i]); mpq_add(t1, t1, t2);
                        if (mpq_cmp(t1, hp->rhs) != 0) { ok = 0; break; }
                        mpq_mul(t1, hp->a, cur.x[j]); mpq_mul(t2, hp->b, cur.y[j]); mpq_add(t1, t1, t2);
                        if (mpq_cmp(t1, hp->rhs) != 0) { ok = 0; break; }
                        mpq_sub(t1, cur.x[j], cur.x[i]); mpq_mul(t1, t1, hp->b); mpq_neg(t1, t1);
                        mpq_sub(t2, cur.y[j], cur.y[i]); mpq_mul(t2, t2, hp->a); mpq_add(t1, t1, t2);
                        if (mpq_sgn(t1) <= 0) { ok = 0; break; }
                        if (hp->vidx >= 0) {
                            if (hp->csign < 0) mpq_sub(g_sig[hp->vidx], g_sig[hp->vidx], t1);
                            else mpq_add(g_sig[hp->vidx], g_sig[hp->vidx], t1);
                        }
                    }
                }
                if (!ok) break;
                mpq_set_si(lin_abs, 0, 1);
                for (int k = 0; k < 7; k++) {
                    mpq_add(sum_g[k], sum_g[k], g_sig[k]);
                    mpq_abs(t1, g_sig[k]); mpq_mul(t1, t1, h[k]); mpq_add(lin_abs, lin_abs, t1);
                }
                mpq_mul(t1, lin_abs, lin_abs); mpq_mul(t2, four, A0); mpq_div(t1, t1, t2);
                mpq_add(sum_A0, sum_A0, A0); mpq_add(sum_quad, sum_quad, t1);
            } else {
                if (!enlarged_areagmp(sig, z0, h, a)) { ok = 0; break; }
                mpq_add(sum_enl, sum_enl, a);
            }
        }
        if (ok) {
            mpq_set_si(sum_lin, 0, 1);
            for (int k = 0; k < 7; k++) { mpq_abs(t1, sum_g[k]); mpq_mul(t1, t1, h[k]); mpq_add(sum_lin, sum_lin, t1); }
            mpq_add(ub, sum_A0, sum_lin); mpq_add(ub, ub, sum_quad); mpq_add(ub, ub, sum_enl);
            if (mpq_cmp(ub, target) <= 0) passed = 1;
        }
        polygmp_clear(&cur); polygmp_clear(&nxt);
        for (int p = 0; p < 12; p++) { mpq_clear(all_hps[p].a); mpq_clear(all_hps[p].b); mpq_clear(all_hps[p].rhs); }
        for (int k = 0; k < 7; k++) { mpq_clear(sum_g[k]); mpq_clear(g_sig[k]); }
        mpq_clears(sum_A0, sum_quad, sum_enl, sum_lin, ub, A0, a, lin_abs, t1, t2, four, m10, p10, NULL);
    }
    mpq_clears(zero, one, NULL);
    for (int k = 0; k < 7; k++) mpq_clears(lo[k], hi[k], z0[k], h[k], NULL);
    return passed;
}

typedef struct { int64_t lo_n[7], hi_n[7]; uint8_t s[7]; int depth; } frame_t;

static uint8_t *read_gz_all(const char *path, size_t *out_len) {
    gzFile gz = gzopen(path, "rb");
    if (!gz) return NULL;
    size_t cap = 16 * 1024 * 1024, len = 0;
    uint8_t *buf = (uint8_t *)malloc(cap);
    if (!buf) { gzclose(gz); return NULL; }
    for (;;) {
        if (len + 65536 > cap) {
            cap *= 2;
            uint8_t *nb = (uint8_t *)realloc(buf, cap);
            if (!nb) { free(buf); gzclose(gz); return NULL; }
            buf = nb;
        }
        int n = gzread(gz, buf + len, 65536);
        if (n < 0) { free(buf); gzclose(gz); return NULL; }
        if (n == 0) break;
        len += (size_t)n;
    }
    gzclose(gz);
    *out_len = len;
    return buf;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "Usage: %s <c41b_ub_tree.bin.gz>\n", argv[0]); return 2; }
    size_t nbytes = 0;
    uint8_t *raw = read_gz_all(argv[1], &nbytes);
    if (!raw) { fprintf(stderr, "Failed to read %s\n", argv[1]); return 2; }

    size_t job_cap = 4000000, n_jobs = 0;
    leaf_job_t *jobs = (leaf_job_t *)malloc(job_cap * sizeof(leaf_job_t));
    frame_t stack[256];
    const int64_t rlo[7] = {-2, -8, -8, -9, -4, -8, -6};
    const int64_t rhi[7] = { 2,  3,  3,  4,  4,  3,  5};
    for (int k = 0; k < 7; k++) { stack[0].lo_n[k] = rlo[k]; stack[0].hi_n[k] = rhi[k]; stack[0].s[k] = 1; }
    stack[0].depth = 0;
    int sp = 1;

    size_t pos = 0;
    u128 vol_acc = 0;
    int max_depth = 0;
    long long c_junc = 0, c_sap = 0, c_enl = 0, c_bm = 0;

    while (sp > 0) {
        if (pos >= nbytes) { fprintf(stderr, "FAIL: truncated tree\n"); return 1; }
        frame_t cur = stack[--sp];
        uint8_t op = raw[pos++];
        if (op <= 6) {
            if (sp + 2 >= 256 || cur.depth >= 120) { fprintf(stderr, "FAIL: depth\n"); return 1; }
            frame_t L = cur, R = cur;
            int64_t mid = cur.lo_n[op] + cur.hi_n[op];
            L.lo_n[op] = cur.lo_n[op] * 2; L.hi_n[op] = mid; L.s[op]++; L.depth++;
            R.lo_n[op] = mid; R.hi_n[op] = cur.hi_n[op] * 2; R.s[op]++; R.depth++;
            stack[sp++] = R; stack[sp++] = L;
        } else if (op == 0x80 || op == 0x81 || op == 0x82 || op == 0x83) {
            uint16_t bmask = 0;
            if (op == 0x82) {
                if (pos + 2 > nbytes) { fprintf(stderr, "FAIL: truncated bmask\n"); return 1; }
                bmask = (uint16_t)raw[pos] | ((uint16_t)raw[pos + 1] << 8);
                pos += 2;
            }
            if (n_jobs == job_cap) { job_cap *= 2; jobs = (leaf_job_t *)realloc(jobs, job_cap * sizeof(leaf_job_t)); }
            leaf_job_t *jb = &jobs[n_jobs++];
            memcpy(jb->lo_n, cur.lo_n, sizeof(jb->lo_n));
            memcpy(jb->hi_n, cur.hi_n, sizeof(jb->hi_n));
            memcpy(jb->s, cur.s, sizeof(jb->s));
            jb->op = op; jb->bmask = bmask;
            if (cur.depth > max_depth) max_depth = cur.depth;
            vol_acc += ((u128)1 << (120 - cur.depth));
            if (op == 0x83) c_junc++; else if (op == 0x80) c_sap++; else if (op == 0x81) c_enl++; else c_bm++;
        } else {
            fprintf(stderr, "FAIL: invalid opcode 0x%02x\n", op); return 1;
        }
    }
    free(raw);
    if (pos != nbytes || vol_acc != ((u128)1 << 120)) { fprintf(stderr, "FAIL: incomplete tree or volume!\n"); return 1; }
    printf("[C_41b Ref9B-C99] Parsed %zu leaves (junc=%lld sap=%lld enl=%lld bm=%lld, max_depth=%d, exact_vol=1).\n",
           n_jobs, c_junc, c_sap, c_enl, c_bm, max_depth);
    fflush(stdout);

    long long failed = 0, gmp_fb = 0, gmp_xc = 0;

    #pragma omp parallel for schedule(dynamic, 2048) reduction(+:failed,gmp_fb,gmp_xc)
    for (size_t i = 0; i < n_jobs; i++) {
        int res = verify_leaf_fast(&jobs[i], 17263, 10000);
        if (res == -1) {
            mpq_t tgt; mpq_init(tgt); mpq_set_si(tgt, 17263, 10000); mpq_canonicalize(tgt);
            int gres = verify_leaf_gmp(&jobs[i], tgt);
            mpq_clear(tgt);
            gmp_fb++;
            if (!gres) failed++;
        } else if (res == 0) {
            failed++;
        } else if ((i % 6653) == 0) {
            mpq_t tgt; mpq_init(tgt); mpq_set_si(tgt, 17263, 10000); mpq_canonicalize(tgt);
            int gres = verify_leaf_gmp(&jobs[i], tgt);
            mpq_clear(tgt);
            gmp_xc++;
            if (!gres) failed++;
        }
    }
    if (failed != 0) {
        fprintf(stderr, "FAIL: %lld leaves failed!\n", failed);
        free(jobs); return 1;
    }
    printf("[C_41b Ref9B-C99] ALL %zu/%zu LEAVES CERTIFIED <= 17263/10000! (gmp_fallbacks=%lld, gmp_xchecks=%lld)\n",
           n_jobs, n_jobs, gmp_fb, gmp_xc);

    /* 6 Hostile Negative Controls */
    int nc_rej = 0;
    mpq_t tgt_ok, tgt_tight; mpq_inits(tgt_ok, tgt_tight, NULL);
    mpq_set_si(tgt_ok, 17263, 10000); mpq_canonicalize(tgt_ok);
    mpq_set_si(tgt_tight, 165, 100); mpq_canonicalize(tgt_tight);

    leaf_job_t rj = {{ -2, -8, -8, -9, -4, -8, -6 }, { 2, 3, 3, 4, 4, 3, 5 }, {1,1,1,1,1,1,1}, 0x83, 0};
    if (verify_leaf_fast(&rj, 17263, 10000) <= 0 && !verify_leaf_gmp(&rj, tgt_ok)) nc_rej++;
    rj.op = 0x80;
    if (verify_leaf_fast(&rj, 17263, 10000) <= 0 && !verify_leaf_gmp(&rj, tgt_ok)) nc_rej++;
    rj.op = 0x81;
    if (verify_leaf_fast(&rj, 17263, 10000) <= 0 && !verify_leaf_gmp(&rj, tgt_ok)) nc_rej++;

    int nc4 = 0, nc5 = 0, nc6 = 0;
    for (size_t i = 0; i < n_jobs && !(nc4 && nc5 && nc6); i++) {
        if (jobs[i].op == 0x82) {
            if (!nc4 && verify_leaf_fast(&jobs[i], 165, 100) <= 0 && !verify_leaf_gmp(&jobs[i], tgt_tight)) nc4 = 1;
            if (!nc5 && jobs[i].bmask != 0xFFFF) {
                leaf_job_t b = jobs[i]; b.bmask = 0xFFFF;
                if (verify_leaf_fast(&b, 17263, 10000) <= 0 && !verify_leaf_gmp(&b, tgt_ok)) nc5 = 1;
            }
            if (!nc6) {
                leaf_job_t b = jobs[i];
                for (int k = 0; k < 7; k++) {
                    int64_t m2 = b.lo_n[k] + b.hi_n[k], h2 = b.hi_n[k] - b.lo_n[k];
                    b.lo_n[k] = m2 - 16 * h2; b.hi_n[k] = m2 + 16 * h2; b.s[k]++;
                }
                if (verify_leaf_fast(&b, 17263, 10000) <= 0 && !verify_leaf_gmp(&b, tgt_ok)) nc6 = 1;
            }
        }
    }
    nc_rej += nc4 + nc5 + nc6;
    mpq_clears(tgt_ok, tgt_tight, NULL);
    free(jobs);
    if (nc_rej != 6) { fprintf(stderr, "FAIL: %d/6 NC rejected\n", nc_rej); return 1; }
    printf("[C_41b Ref9B-C99] NEGATIVE CONTROLS: %d/6 REJECTED (both Cramer & GMP)! VERDICT=PASS\n", nc_rej);
    return 0;
}
