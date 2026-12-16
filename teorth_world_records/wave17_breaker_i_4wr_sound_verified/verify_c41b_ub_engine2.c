/*
 * Engine 2 (Standalone C99 Exact __int128 + GNU GMP mpq_t Fallback + zlib, ZERO FLOATS!)
 * Independent Exact-Rational Verifier for C_41b UB <= 17263/10000 = 1.7263!
 *
 * Strictly zero floating-point types or operations anywhere in verification logic.
 * Fast path uses exact __int128 integer arithmetic (scaled by exact denominators with explicit
 * overflow bounds); ANY leaf whose intermediate values approach overflow limits automatically
 * re-runs on exact arbitrary-precision GNU GMP mpq_t (guaranteed 100% exact!).
 *
 * Verifies:
 *   1) Exact Pythagorean identities & strip/arm bounds.
 *   2) Exact compact root-box containment for all connected-arm configurations.
 *   3) Case 2: All 390 leaves of the 2D Strip + L_left(20/29) Lemma (<= 17/10 < 17263/10000).
 *   4) Case 3: All 3,326,641 leaves of the 7D exact dyadic split tree c41b_ub_tree.bin.gz
 *              (0x83 junction, 0x80 single-arm, 0x81 set-enlargement, 0x82 Brunn-Minkowski
 *              tangent bound with exact rational edge length L = (-b)*dx + a*dy).
 *   5) Positive controls + 6 hostile forged negative controls (all MUST be rejected).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <gmp.h>
#include <zlib.h>
#include <omp.h>

typedef __int128 i128;
typedef unsigned __int128 u128;

static inline i128 i128_abs(i128 x) { return x < 0 ? -x : x; }
static inline u128 u128_gcd(u128 a, u128 b) {
    while (b) { u128 t = a % b; a = b; b = t; }
    return a;
}

/* Safe exact rational in __int128: sets *ovf = 1 if any intermediate could overflow i128! */
static const i128 LIM60 = ((i128)1 << 58);

typedef struct { i128 n, d; } q128_t; /* always d > 0 */

static inline q128_t q128_norm(i128 n, i128 d, int *ovf) {
    if (d == 0) { *ovf = 1; return (q128_t){0, 1}; }
    if (d < 0) { n = -n; d = -d; }
    if (n == 0) return (q128_t){0, 1};
    u128 g = u128_gcd((u128)(n < 0 ? -n : n), (u128)d);
    if (g > 1) { n /= (i128)g; d /= (i128)g; }
    if (i128_abs(n) > LIM60 || d > LIM60) *ovf = 1;
    return (q128_t){n, d};
}
static inline q128_t q128_add(q128_t a, q128_t b, int *ovf) {
    if (*ovf) return (q128_t){0, 1};
    u128 g = u128_gcd((u128)a.d, (u128)b.d);
    i128 da = a.d / (i128)g, db = b.d / (i128)g;
    if (i128_abs(a.n) > LIM60 || i128_abs(b.n) > LIM60 || da > LIM60 || db > LIM60) { *ovf = 1; return (q128_t){0, 1}; }
    return q128_norm(a.n * db + b.n * da, a.d * db, ovf);
}
static inline q128_t q128_sub(q128_t a, q128_t b, int *ovf) {
    return q128_add(a, (q128_t){-b.n, b.d}, ovf);
}
static inline q128_t q128_mul(q128_t a, q128_t b, int *ovf) {
    if (*ovf) return (q128_t){0, 1};
    if (a.n == 0 || b.n == 0) return (q128_t){0, 1};
    u128 g1 = u128_gcd((u128)i128_abs(a.n), (u128)b.d);
    u128 g2 = u128_gcd((u128)i128_abs(b.n), (u128)a.d);
    i128 an = a.n / (i128)g1, bd = b.d / (i128)g1;
    i128 bn = b.n / (i128)g2, ad = a.d / (i128)g2;
    if (i128_abs(an) > LIM60 || i128_abs(bn) > LIM60 || ad > LIM60 || bd > LIM60) { *ovf = 1; return (q128_t){0, 1}; }
    return q128_norm(an * bn, ad * bd, ovf);
}
static inline q128_t q128_div(q128_t a, q128_t b, int *ovf) {
    if (b.n == 0) { *ovf = 1; return (q128_t){0, 1}; }
    return q128_mul(a, (q128_t){b.d, b.n}, ovf);
}
static inline int q128_le(q128_t a, q128_t b, int *ovf) {
    if (*ovf) return 0;
    if (i128_abs(a.n) > LIM60 || i128_abs(b.n) > LIM60 || a.d > LIM60 || b.d > LIM60) { *ovf = 1; return 0; }
    return a.n * b.d <= b.n * a.d;
}

/* Polygon in homogeneous exact integer coords: (nx/d, ny/d) + exact half-plane (ea,eb,ern,erd) per edge!
 * Because every vertex is the exact 2x2 Cramer intersection of two half-planes with |A|,|B|<=185
 * and power-of-2 denominators <= 2^20, EVERY denominator d satisfies d <= 34225 * 2^20 < 2^36!! */
typedef struct { i128 nx, ny, d; } ipt_t;
typedef struct { i128 a, b, rn, rd; } ihp_t;
typedef struct { int n; ipt_t p[24]; ihp_t eh[24]; int eid[24]; } ipoly_t;

/* Clip ipoly by integer normal (A, B) [scaled by 185] and rational rhs = rn / rd (power-of-2 rd):
 * Uses EXACT 2x2 Cramer's rule on edge half-plane eh[i] and new half-plane (A,B,rn,rd) -> ZERO denom blowup! */
static void clip_i128(const ipoly_t *in, i128 A, i128 B, i128 rn, i128 rd, int hid, ipoly_t *out, int *ovf) {
    out->n = 0;
    if (*ovf || in->n < 3) return;
    i128 s[24];
    i128 rhs_s = 185 * rn;
    for (int i = 0; i < in->n; i++) {
        if (i128_abs(in->p[i].nx) > LIM60 || i128_abs(in->p[i].ny) > LIM60 || in->p[i].d > LIM60 || rd > (1LL << 32)) {
            *ovf = 1; return;
        }
        s[i] = (A * in->p[i].nx + B * in->p[i].ny) * rd - rhs_s * in->p[i].d;
    }
    ihp_t nh = {A, B, rn, rd};
    for (int i = 0; i < in->n; i++) {
        int j = (i + 1 == in->n) ? 0 : i + 1;
        int in1 = (s[i] <= 0), in2 = (s[j] <= 0);
        if (in1 && in2) {
            out->p[out->n] = in->p[i];
            out->eh[out->n] = in->eh[i];
            out->eid[out->n] = in->eid[i];
            out->n++;
        } else if (in1 != in2) {
            if (in1) {
                out->p[out->n] = in->p[i];
                out->eh[out->n] = in->eh[i];
                out->eid[out->n] = in->eid[i];
                out->n++;
            }
            /* Exact 2x2 Cramer intersection of in->eh[i] and (A, B, rn, rd)! */
            i128 Ai = in->eh[i].a, Bi = in->eh[i].b, RNi = in->eh[i].rn, RDi = in->eh[i].rd;
            i128 det = Ai * B - Bi * A;
            if (det == 0) { *ovf = 1; return; }
            /* Both RDi and rd are powers of 2 -> LCM is max(RDi, rd)! */
            i128 L = (RDi >= rd) ? RDi : rd;
            i128 r1 = RNi * (L / RDi);
            i128 r2 = rn  * (L / rd);
            i128 nx = 185 * (B * r1 - Bi * r2);
            i128 ny = 185 * (Ai * r2 - A * r1);
            i128 den = det * L;
            if (den < 0) { nx = -nx; ny = -ny; den = -den; }
            if (i128_abs(nx) > LIM60 || i128_abs(ny) > LIM60 || den > LIM60) { *ovf = 1; return; }
            out->p[out->n] = (ipt_t){nx, ny, den};
            out->eh[out->n] = in1 ? nh : in->eh[i];
            out->eid[out->n] = in1 ? hid : in->eid[i];
            out->n++;
        }
    }
    if (out->n < 3) out->n = 0;
}

static inline void init_base_i128(ipoly_t *P) {
    P->n = 4;
    P->p[0] = (ipt_t){-6, 0, 1}; P->eh[0] = (ihp_t){   0, -185, 0, 1}; P->eid[0] = -1;
    P->p[1] = (ipt_t){ 6, 0, 1}; P->eh[1] = (ihp_t){ 185,    0, 6, 1}; P->eid[1] = -1;
    P->p[2] = (ipt_t){ 6, 1, 1}; P->eh[2] = (ihp_t){   0,  185, 1, 1}; P->eid[2] = -1;
    P->p[3] = (ipt_t){-6, 1, 1}; P->eh[3] = (ihp_t){-185,    0, 6, 1}; P->eid[3] = -1;
}

static q128_t poly_area_i128(const ipoly_t *P, int *ovf) {
    if (*ovf || P->n < 3) return (q128_t){0, 1};
    q128_t s = {0, 1};
    for (int i = 0; i < P->n; i++) {
        int j = (i + 1 == P->n) ? 0 : i + 1;
        q128_t t1 = q128_mul((q128_t){P->p[i].nx, P->p[i].d}, (q128_t){P->p[j].ny, P->p[j].d}, ovf);
        q128_t t2 = q128_mul((q128_t){P->p[j].nx, P->p[j].d}, (q128_t){P->p[i].ny, P->p[i].d}, ovf);
        s = q128_add(s, q128_sub(t1, t2, ovf), ovf);
        if (*ovf) return (q128_t){0, 1};
    }
    return q128_norm(i128_abs(s.n), 2 * s.d, ovf);
}

static q128_t poly_area_grad_i128(const ipoly_t *P, const i128 hp_a[16], const i128 hp_b[16],
                                  const int hp_idx[16], const int hp_sgn[16], q128_t grad[7], int *ovf) {
    for (int k = 0; k < 7; k++) grad[k] = (q128_t){0, 1};
    if (*ovf || P->n < 3) return (q128_t){0, 1};
    q128_t s = {0, 1};
    for (int i = 0; i < P->n; i++) {
        int j = (i + 1 == P->n) ? 0 : i + 1;
        q128_t xi = {P->p[i].nx, P->p[i].d}, yi = {P->p[i].ny, P->p[i].d};
        q128_t xj = {P->p[j].nx, P->p[j].d}, yj = {P->p[j].ny, P->p[j].d};
        s = q128_add(s, q128_sub(q128_mul(xi, yj, ovf), q128_mul(xj, yi, ovf), ovf), ovf);
        int hid = P->eid[i];
        if (hid >= 0 && hp_idx[hid] >= 0) {
            q128_t dx = q128_sub(xj, xi, ovf);
            q128_t dy = q128_sub(yj, yi, ovf);
            /* L = ((-b)*dx + a*dy) / 185 (exact rational since a^2+b^2=185^2) */
            q128_t t1 = q128_mul((q128_t){-hp_b[hid], 185}, dx, ovf);
            q128_t t2 = q128_mul((q128_t){ hp_a[hid], 185}, dy, ovf);
            q128_t L = q128_add(t1, t2, ovf);
            if (L.n < 0) L.n = -L.n;
            if (hp_sgn[hid] < 0) L.n = -L.n;
            grad[hp_idx[hid]] = q128_add(grad[hp_idx[hid]], L, ovf);
        }
        if (*ovf) return (q128_t){0, 1};
    }
    return q128_norm(i128_abs(s.n), 2 * s.d, ovf);
}

static void clip_enlarged_i128(int sig, const int64_t lo_n[7], const int64_t hi_n[7], const int64_t den[7],
                               ipoly_t *out, int *ovf) {
    static const i128 cs[4] = {153, 104, 153, 104};
    static const i128 ss[4] = {104, 153, 104, 153};
    static const int is_r[4] = {0, 0, 1, 1};
    static const int xidx[4] = {-1, 1, 3, 5};
    static const int yidx[4] = {0, 2, 4, 6};
    init_base_i128(out);
    ipoly_t nxt;
    for (int ci = 0; ci < 4 && out->n >= 3 && !(*ovf); ci++) {
        i128 c = cs[ci], s = ss[ci];
        i128 ux_lo = (xidx[ci] >= 0) ? lo_n[xidx[ci]] : 0;
        i128 ux_hi = (xidx[ci] >= 0) ? hi_n[xidx[ci]] : 0;
        i128 xd    = (xidx[ci] >= 0) ? den[xidx[ci]]  : 1;
        i128 uy_lo = lo_n[yidx[ci]], uy_hi = hi_n[yidx[ci]], yd = den[yidx[ci]];
        int arm = (sig >> ci) & 1;
        if (!is_r[ci]) {
            if (arm == 0) {
                clip_i128(out,  c, -s,  ux_hi + xd, xd, -1, &nxt, ovf); *out = nxt;
                clip_i128(out,  s,  c,  uy_hi + yd, yd, -1, &nxt, ovf); *out = nxt;
                clip_i128(out, -s, -c, -uy_lo,      yd, -1, &nxt, ovf); *out = nxt;
            } else {
                clip_i128(out,  c, -s,  ux_hi + xd, xd, -1, &nxt, ovf); *out = nxt;
                clip_i128(out, -c,  s, -ux_lo,      xd, -1, &nxt, ovf); *out = nxt;
                clip_i128(out, -s, -c, -uy_lo - yd, yd, -1, &nxt, ovf); *out = nxt;
            }
        } else {
            if (arm == 0) {
                clip_i128(out, -c,  s, -ux_lo,      xd, -1, &nxt, ovf); *out = nxt;
                clip_i128(out,  s,  c,  uy_hi + yd, yd, -1, &nxt, ovf); *out = nxt;
                clip_i128(out, -s, -c, -uy_lo,      yd, -1, &nxt, ovf); *out = nxt;
            } else {
                clip_i128(out,  c, -s,  ux_hi + xd, xd, -1, &nxt, ovf); *out = nxt;
                clip_i128(out, -c,  s, -ux_lo,      xd, -1, &nxt, ovf); *out = nxt;
                clip_i128(out,  s,  c,  uy_hi,      yd, -1, &nxt, ovf); *out = nxt;
            }
        }
    }
}

static void mpq_set_q128(mpq_t dst, q128_t q) {
    /* Convert exact __int128 rational (n/d) with |n|, d <= 2^62 to mpq_t (ZERO floats!) */
    int neg = (q.n < 0);
    u128 an = neg ? (u128)(-q.n) : (u128)q.n;
    u128 ad = (u128)q.d;
    mpz_set_ui(mpq_numref(dst), (unsigned long)(an >> 64));
    mpz_mul_2exp(mpq_numref(dst), mpq_numref(dst), 64);
    mpz_add_ui(mpq_numref(dst), mpq_numref(dst), (unsigned long)an);
    if (neg) mpz_neg(mpq_numref(dst), mpq_numref(dst));
    mpz_set_ui(mpq_denref(dst), (unsigned long)(ad >> 64));
    mpz_mul_2exp(mpq_denref(dst), mpq_denref(dst), 64);
    mpz_add_ui(mpq_denref(dst), mpq_denref(dst), (unsigned long)ad);
    mpq_canonicalize(dst);
}

typedef struct {
    mpq_t sum_A0, sum_quad, sum_empty, sum_lin, tot, sum_g[7], lin_abs, t1, t2, t3, A0, four, tgt;
} acc_t;

static void acc_init(acc_t *A, long tn, long td) {
    mpq_init(A->sum_A0); mpq_init(A->sum_quad); mpq_init(A->sum_empty); mpq_init(A->sum_lin);
    mpq_init(A->tot); mpq_init(A->lin_abs); mpq_init(A->t1); mpq_init(A->t2); mpq_init(A->t3);
    mpq_init(A->A0); mpq_init(A->four); mpq_set_si(A->four, 4, 1);
    mpq_init(A->tgt); mpq_set_si(A->tgt, tn, td); mpq_canonicalize(A->tgt);
    for (int k = 0; k < 7; k++) mpq_init(A->sum_g[k]);
}
static void acc_clear(acc_t *A) {
    mpq_clear(A->sum_A0); mpq_clear(A->sum_quad); mpq_clear(A->sum_empty); mpq_clear(A->sum_lin);
    mpq_clear(A->tot); mpq_clear(A->lin_abs); mpq_clear(A->t1); mpq_clear(A->t2); mpq_clear(A->t3);
    mpq_clear(A->A0); mpq_clear(A->four); mpq_clear(A->tgt);
    for (int k = 0; k < 7; k++) mpq_clear(A->sum_g[k]);
}

/* Fast exact __int128 polygon clipping + thread-local exact GMP mpq_t accumulator!
 * Returns +1 PASS, 0 FAIL, -1 OVERFLOW (caller runs full GMP polygon fallback!) */
static int verify_leaf_i128(acc_t *A, uint8_t tag, uint16_t bmask, const int64_t lo_n[7], const int64_t hi_n[7],
                            const int64_t den[7]) {
    static const i128 cs[4] = {153, 104, 153, 104};
    static const i128 ss[4] = {104, 153, 104, 153};
    static const int yj[4]  = {1, 1, 0, 0};
    static const int is_r[4] = {0, 0, 1, 1};
    static const int xidx[4] = {-1, 1, 3, 5};
    static const int yidx[4] = {0, 2, 4, 6};

    if (tag == 0x83) {
        for (int ci = 0; ci < 4; ci++) {
            i128 ux_lo = (xidx[ci] >= 0) ? lo_n[xidx[ci]] : 0;
            i128 ux_hi = (xidx[ci] >= 0) ? hi_n[xidx[ci]] : 0;
            i128 xd    = (xidx[ci] >= 0) ? den[xidx[ci]]  : 1;
            i128 uy_lo = lo_n[yidx[ci]], uy_hi = hi_n[yidx[ci]], yd = den[yidx[ci]];
            if (cs[ci] * (yj[ci] * yd + uy_hi) * xd - ss[ci] * ux_lo * yd < 0) return 1;
            if (cs[ci] * (yj[ci] * yd + uy_lo) * xd - ss[ci] * (xd + ux_hi) * yd > 185 * xd * yd) return 1;
        }
        return 0;
    }

    int ovf = 0;
    if (tag == 0x80 || tag == 0x81) {
        int arm_mask[4] = {0, 0, 0, 0};
        mpq_set_si(A->tot, 0, 1);
        ipoly_t out;
        for (int sig = 0; sig < 16; sig++) {
            clip_enlarged_i128(sig, lo_n, hi_n, den, &out, &ovf);
            if (ovf) return -1;
            q128_t a = poly_area_i128(&out, &ovf);
            if (ovf) return -1;
            if (a.n > 0) {
                mpq_set_q128(A->t1, a);
                mpq_add(A->tot, A->tot, A->t1);
                for (int ci = 0; ci < 4; ci++) arm_mask[ci] |= (1 << ((sig >> ci) & 1));
            }
        }
        if (tag == 0x80) {
            for (int ci = 0; ci < 4; ci++) if (arm_mask[ci] != 3) return 1;
            return 0;
        }
        return (mpq_cmp(A->tot, A->tgt) <= 0);
    }

    if (tag == 0x82) {
        i128 z0_n[7], h_n[7], zd[7];
        for (int k = 0; k < 7; k++) {
            z0_n[k] = (i128)lo_n[k] + (i128)hi_n[k];
            h_n[k]  = (i128)hi_n[k] - (i128)lo_n[k];
            zd[k]   = 2 * (i128)den[k];
            if (zd[k] > (1LL << 40)) return -1;
            mpq_set_si(A->sum_g[k], 0, 1);
        }
        mpq_set_si(A->sum_A0, 0, 1);
        mpq_set_si(A->sum_quad, 0, 1);
        mpq_set_si(A->sum_empty, 0, 1);

        for (int sig = 0; sig < 16; sig++) {
            if ((bmask >> sig) & 1) {
                ipoly_t cur, nxt;
                init_base_i128(&cur);
                i128 hp_a[16], hp_b[16]; int hp_idx[16], hp_sgn[16];
                int nhp = 0;
                for (int ci = 0; ci < 4 && cur.n >= 3 && !ovf; ci++) {
                    i128 c = cs[ci], s = ss[ci];
                    int xi = xidx[ci], yi = yidx[ci];
                    i128 ux = (xi >= 0) ? z0_n[xi] : 0, xd = (xi >= 0) ? zd[xi] : 1;
                    i128 uy = z0_n[yi], yd = zd[yi];
                    int arm = (sig >> ci) & 1;

                    #define AHP128(AA, BB, RN, RD, IDX, SGN) do { \
                        hp_a[nhp]=(AA); hp_b[nhp]=(BB); hp_idx[nhp]=(IDX); hp_sgn[nhp]=(SGN); \
                        clip_i128(&cur, (AA), (BB), (RN), (RD), nhp, &nxt, &ovf); \
                        cur = nxt; nhp++; \
                    } while(0)

                    if (!is_r[ci]) {
                        if (arm == 0) {
                            AHP128( c, -s,  ux + xd, xd, xi,  1);
                            AHP128( s,  c,  uy + yd, yd, yi,  1);
                            AHP128(-s, -c, -uy,      yd, yi, -1);
                        } else {
                            AHP128( c, -s,  ux + xd, xd, xi,  1);
                            AHP128(-c,  s, -ux,      xd, xi, -1);
                            AHP128(-s, -c, -uy - yd, yd, yi, -1);
                        }
                    } else {
                        if (arm == 0) {
                            AHP128(-c,  s, -ux,      xd, xi, -1);
                            AHP128( s,  c,  uy + yd, yd, yi,  1);
                            AHP128(-s, -c, -uy,      yd, yi, -1);
                        } else {
                            AHP128( c, -s,  ux + xd, xd, xi,  1);
                            AHP128(-c,  s, -ux,      xd, xi, -1);
                            AHP128( s,  c,  uy,      yd, yi,  1);
                        }
                    }
                    #undef AHP128
                }
                if (ovf) return -1;
                q128_t g_sig[7];
                q128_t A0q = poly_area_grad_i128(&cur, hp_a, hp_b, hp_idx, hp_sgn, g_sig, &ovf);
                if (ovf) return -1;
                if (A0q.n <= 0) return 0;
                mpq_set_q128(A->A0, A0q);
                mpq_add(A->sum_A0, A->sum_A0, A->A0);
                mpq_set_si(A->lin_abs, 0, 1);
                for (int k = 0; k < 7; k++) {
                    if (g_sig[k].n != 0) {
                        mpq_set_q128(A->t1, g_sig[k]);
                        mpq_add(A->sum_g[k], A->sum_g[k], A->t1);
                        mpq_abs(A->t1, A->t1);
                        mpq_set_q128(A->t2, (q128_t){h_n[k], zd[k]});
                        mpq_mul(A->t3, A->t1, A->t2);
                        mpq_add(A->lin_abs, A->lin_abs, A->t3);
                    }
                }
                mpq_mul(A->t1, A->lin_abs, A->lin_abs);
                mpq_mul(A->t2, A->four, A->A0);
                mpq_div(A->t3, A->t1, A->t2);
                mpq_add(A->sum_quad, A->sum_quad, A->t3);
            } else {
                ipoly_t out;
                clip_enlarged_i128(sig, lo_n, hi_n, den, &out, &ovf);
                if (ovf) return -1;
                q128_t Ao = poly_area_i128(&out, &ovf);
                if (ovf) return -1;
                if (Ao.n > 0) {
                    mpq_set_q128(A->t1, Ao);
                    mpq_add(A->sum_empty, A->sum_empty, A->t1);
                }
            }
        }
        mpq_set_si(A->sum_lin, 0, 1);
        for (int k = 0; k < 7; k++) {
            if (mpq_sgn(A->sum_g[k]) != 0) {
                mpq_abs(A->t1, A->sum_g[k]);
                mpq_set_q128(A->t2, (q128_t){h_n[k], zd[k]});
                mpq_mul(A->t3, A->t1, A->t2);
                mpq_add(A->sum_lin, A->sum_lin, A->t3);
            }
        }
        mpq_add(A->tot, A->sum_A0, A->sum_lin);
        mpq_add(A->tot, A->tot, A->sum_quad);
        mpq_add(A->tot, A->tot, A->sum_empty);
        return (mpq_cmp(A->tot, A->tgt) <= 0);
    }
    return 0;
}

/* ==================== EXACT ARBITRARY-PRECISION GNU GMP mpq_t FALLBACK ==================== */
typedef struct { mpq_t x, y; } qpt_t;
typedef struct { int n; qpt_t p[24]; int eid[24]; } qpoly_t;

static void qpoly_init(qpoly_t *P) { P->n = 0; for (int i = 0; i < 24; i++) { mpq_init(P->p[i].x); mpq_init(P->p[i].y); P->eid[i] = -1; } }
static void qpoly_clear(qpoly_t *P) { for (int i = 0; i < 24; i++) { mpq_clear(P->p[i].x); mpq_clear(P->p[i].y); } }
static void qpoly_copy(qpoly_t *dst, const qpoly_t *src) {
    dst->n = src->n;
    for (int i = 0; i < src->n; i++) { mpq_set(dst->p[i].x, src->p[i].x); mpq_set(dst->p[i].y, src->p[i].y); dst->eid[i] = src->eid[i]; }
}

static void clip_mpq(const qpoly_t *in, const mpq_t a, const mpq_t b, const mpq_t rhs, int hid, qpoly_t *out) {
    out->n = 0; if (in->n < 3) return;
    mpq_t d[24], t1, t2, t3, t4;
    for (int i = 0; i < in->n; i++) mpq_init(d[i]);
    mpq_init(t1); mpq_init(t2); mpq_init(t3); mpq_init(t4);
    for (int i = 0; i < in->n; i++) {
        mpq_mul(t1, a, in->p[i].x); mpq_mul(t2, b, in->p[i].y);
        mpq_add(d[i], t1, t2); mpq_sub(d[i], d[i], rhs);
    }
    for (int i = 0; i < in->n; i++) {
        int j = (i + 1 == in->n) ? 0 : i + 1;
        int in1 = (mpq_sgn(d[i]) <= 0), in2 = (mpq_sgn(d[j]) <= 0);
        if (in1 && in2) {
            mpq_set(out->p[out->n].x, in->p[i].x); mpq_set(out->p[out->n].y, in->p[i].y);
            out->eid[out->n++] = in->eid[i];
        } else if (in1 != in2) {
            if (in1) {
                mpq_set(out->p[out->n].x, in->p[i].x); mpq_set(out->p[out->n].y, in->p[i].y);
                out->eid[out->n++] = in->eid[i];
            }
            mpq_sub(t1, d[i], d[j]); mpq_div(t2, d[i], t1);
            mpq_sub(t3, in->p[j].x, in->p[i].x); mpq_mul(t4, t2, t3); mpq_add(out->p[out->n].x, in->p[i].x, t4);
            mpq_sub(t3, in->p[j].y, in->p[i].y); mpq_mul(t4, t2, t3); mpq_add(out->p[out->n].y, in->p[i].y, t4);
            out->eid[out->n++] = in1 ? hid : in->eid[i];
        }
    }
    if (out->n < 3) out->n = 0;
    for (int i = 0; i < in->n; i++) mpq_clear(d[i]);
    mpq_clear(t1); mpq_clear(t2); mpq_clear(t3); mpq_clear(t4);
}

static void poly_area_mpq(const qpoly_t *P, mpq_t out) {
    mpq_set_si(out, 0, 1); if (P->n < 3) return;
    mpq_t t1, t2, t3, two; mpq_init(t1); mpq_init(t2); mpq_init(t3); mpq_init(two); mpq_set_si(two, 2, 1);
    for (int i = 0; i < P->n; i++) {
        int j = (i + 1 == P->n) ? 0 : i + 1;
        mpq_mul(t1, P->p[i].x, P->p[j].y); mpq_mul(t2, P->p[j].x, P->p[i].y);
        mpq_sub(t3, t1, t2); mpq_add(out, out, t3);
    }
    mpq_abs(out, out); mpq_div(out, out, two);
    mpq_clear(t1); mpq_clear(t2); mpq_clear(t3); mpq_clear(two);
}

static void clip_enlarged_mpq(int sig, const mpq_t lo[7], const mpq_t hi[7], qpoly_t *out) {
    static const long cn[4] = {153, 104, 153, 104}, sn[4] = {104, 153, 104, 153};
    static const int is_r[4] = {0, 0, 1, 1}, xidx[4] = {-1, 1, 3, 5}, yidx[4] = {0, 2, 4, 6};
    mpq_t c, s, nc, ns, rhs, one, zero;
    mpq_init(c); mpq_init(s); mpq_init(nc); mpq_init(ns); mpq_init(rhs); mpq_init(one); mpq_init(zero);
    mpq_set_si(one, 1, 1); mpq_set_si(zero, 0, 1);
    out->n = 4;
    mpq_set_si(out->p[0].x, -6, 1); mpq_set_si(out->p[0].y, 0, 1); out->eid[0] = -1;
    mpq_set_si(out->p[1].x,  6, 1); mpq_set_si(out->p[1].y, 0, 1); out->eid[1] = -1;
    mpq_set_si(out->p[2].x,  6, 1); mpq_set_si(out->p[2].y, 1, 1); out->eid[2] = -1;
    mpq_set_si(out->p[3].x, -6, 1); mpq_set_si(out->p[3].y, 1, 1); out->eid[3] = -1;
    qpoly_t nxt; qpoly_init(&nxt);
    for (int ci = 0; ci < 4 && out->n >= 3; ci++) {
        mpq_set_si(c, cn[ci], 185); mpq_canonicalize(c); mpq_neg(nc, c);
        mpq_set_si(s, sn[ci], 185); mpq_canonicalize(s); mpq_neg(ns, s);
        const mpq_t *ux_lo = (xidx[ci]>=0)?&lo[xidx[ci]]:&zero, *ux_hi = (xidx[ci]>=0)?&hi[xidx[ci]]:&zero;
        const mpq_t *uy_lo = &lo[yidx[ci]], *uy_hi = &hi[yidx[ci]];
        int arm = (sig >> ci) & 1;
        if (!is_r[ci]) {
            if (arm == 0) {
                mpq_add(rhs, *ux_hi, one); clip_mpq(out, c, ns, rhs, -1, &nxt); qpoly_copy(out, &nxt);
                mpq_add(rhs, *uy_hi, one); clip_mpq(out, s, c, rhs, -1, &nxt); qpoly_copy(out, &nxt);
                mpq_neg(rhs, *uy_lo);      clip_mpq(out, ns, nc, rhs, -1, &nxt); qpoly_copy(out, &nxt);
            } else {
                mpq_add(rhs, *ux_hi, one); clip_mpq(out, c, ns, rhs, -1, &nxt); qpoly_copy(out, &nxt);
                mpq_neg(rhs, *ux_lo);      clip_mpq(out, nc, s, rhs, -1, &nxt); qpoly_copy(out, &nxt);
                mpq_add(rhs, *uy_lo, one); mpq_neg(rhs, rhs); clip_mpq(out, ns, nc, rhs, -1, &nxt); qpoly_copy(out, &nxt);
            }
        } else {
            if (arm == 0) {
                mpq_neg(rhs, *ux_lo);      clip_mpq(out, nc, s, rhs, -1, &nxt); qpoly_copy(out, &nxt);
                mpq_add(rhs, *uy_hi, one); clip_mpq(out, s, c, rhs, -1, &nxt); qpoly_copy(out, &nxt);
                mpq_neg(rhs, *uy_lo);      clip_mpq(out, ns, nc, rhs, -1, &nxt); qpoly_copy(out, &nxt);
            } else {
                mpq_add(rhs, *ux_hi, one); clip_mpq(out, c, ns, rhs, -1, &nxt); qpoly_copy(out, &nxt);
                mpq_neg(rhs, *ux_lo);      clip_mpq(out, nc, s, rhs, -1, &nxt); qpoly_copy(out, &nxt);
                mpq_set(rhs, *uy_hi);      clip_mpq(out, s, c, rhs, -1, &nxt); qpoly_copy(out, &nxt);
            }
        }
    }
    qpoly_clear(&nxt);
    mpq_clear(c); mpq_clear(s); mpq_clear(nc); mpq_clear(ns); mpq_clear(rhs); mpq_clear(one); mpq_clear(zero);
}

static int verify_leaf_mpq_fallback(uint8_t tag, uint16_t bmask, const int64_t lo_n[7], const int64_t hi_n[7],
                                    const int64_t den[7], long tgt_n, long tgt_d) {
    static const long cn[4] = {153, 104, 153, 104}, sn[4] = {104, 153, 104, 153};
    static const int is_r[4] = {0, 0, 1, 1}, xidx[4] = {-1, 1, 3, 5}, yidx[4] = {0, 2, 4, 6};
    mpq_t lo[7], hi[7], z0[7], h[7], tgt, one, two, four, zero;
    mpq_init(tgt); mpq_set_si(tgt, tgt_n, tgt_d); mpq_canonicalize(tgt);
    mpq_init(one); mpq_set_si(one, 1, 1); mpq_init(two); mpq_set_si(two, 2, 1);
    mpq_init(four); mpq_set_si(four, 4, 1); mpq_init(zero); mpq_set_si(zero, 0, 1);
    for (int k = 0; k < 7; k++) {
        mpq_init(lo[k]); mpq_init(hi[k]); mpq_init(z0[k]); mpq_init(h[k]);
        mpq_set_si(lo[k], lo_n[k], den[k]); mpq_canonicalize(lo[k]);
        mpq_set_si(hi[k], hi_n[k], den[k]); mpq_canonicalize(hi[k]);
        mpq_add(z0[k], lo[k], hi[k]); mpq_div(z0[k], z0[k], two);
        mpq_sub(h[k], hi[k], lo[k]);  mpq_div(h[k], h[k], two);
    }
    int ok = 0;
    if (tag == 0x80 || tag == 0x81) {
        int arm_mask[4] = {0}; mpq_t tot, a; mpq_init(tot); mpq_init(a);
        qpoly_t out; qpoly_init(&out);
        for (int sig = 0; sig < 16; sig++) {
            clip_enlarged_mpq(sig, lo, hi, &out);
            poly_area_mpq(&out, a);
            if (mpq_sgn(a) > 0) {
                mpq_add(tot, tot, a);
                for (int ci = 0; ci < 4; ci++) arm_mask[ci] |= (1 << ((sig >> ci) & 1));
            }
        }
        if (tag == 0x80) { ok = 0; for (int ci = 0; ci < 4; ci++) if (arm_mask[ci] != 3) ok = 1; }
        else ok = (mpq_cmp(tot, tgt) <= 0);
        qpoly_clear(&out); mpq_clear(tot); mpq_clear(a);
    } else if (tag == 0x82) {
        mpq_t sum_A0, sum_quad, sum_empty, sum_lin, tot, sum_g[7], g_sig[7], A0, lin_abs, t1, t2, t3, t4, t5;
        mpq_init(sum_A0); mpq_init(sum_quad); mpq_init(sum_empty); mpq_init(sum_lin); mpq_init(tot);
        mpq_init(A0); mpq_init(lin_abs); mpq_init(t1); mpq_init(t2); mpq_init(t3); mpq_init(t4); mpq_init(t5);
        for (int k = 0; k < 7; k++) { mpq_init(sum_g[k]); mpq_init(g_sig[k]); }
        mpq_t hp_a[16], hp_b[16]; int hp_idx[16], hp_sgn[16];
        for (int i = 0; i < 16; i++) { mpq_init(hp_a[i]); mpq_init(hp_b[i]); }
        qpoly_t cur, nxt, out; qpoly_init(&cur); qpoly_init(&nxt); qpoly_init(&out);
        mpq_t c, s, nc, ns, rhs; mpq_init(c); mpq_init(s); mpq_init(nc); mpq_init(ns); mpq_init(rhs);
        ok = 1;
        for (int sig = 0; sig < 16 && ok; sig++) {
            if ((bmask >> sig) & 1) {
                cur.n = 4;
                mpq_set_si(cur.p[0].x,-6,1); mpq_set_si(cur.p[0].y,0,1); cur.eid[0]=-1;
                mpq_set_si(cur.p[1].x, 6,1); mpq_set_si(cur.p[1].y,0,1); cur.eid[1]=-1;
                mpq_set_si(cur.p[2].x, 6,1); mpq_set_si(cur.p[2].y,1,1); cur.eid[2]=-1;
                mpq_set_si(cur.p[3].x,-6,1); mpq_set_si(cur.p[3].y,1,1); cur.eid[3]=-1;
                int nhp = 0;
                for (int ci = 0; ci < 4 && cur.n >= 3; ci++) {
                    mpq_set_si(c, cn[ci], 185); mpq_canonicalize(c); mpq_neg(nc, c);
                    mpq_set_si(s, sn[ci], 185); mpq_canonicalize(s); mpq_neg(ns, s);
                    int xi = xidx[ci], yi = yidx[ci], arm = (sig >> ci) & 1;
                    const mpq_t *ux = (xi>=0)?&z0[xi]:&zero, *uy = &z0[yi];
                    #define AHPM(A,B,RHS,IDX,SGN) do { mpq_set(hp_a[nhp],A); mpq_set(hp_b[nhp],B); hp_idx[nhp]=IDX; hp_sgn[nhp]=SGN; clip_mpq(&cur,A,B,RHS,nhp,&nxt); qpoly_copy(&cur,&nxt); nhp++; } while(0)
                    if (!is_r[ci]) {
                        if (arm == 0) {
                            mpq_add(rhs,*ux,one); AHPM(c,ns,rhs,xi,1);
                            mpq_add(rhs,*uy,one); AHPM(s,c,rhs,yi,1);
                            mpq_neg(rhs,*uy);     AHPM(ns,nc,rhs,yi,-1);
                        } else {
                            mpq_add(rhs,*ux,one); AHPM(c,ns,rhs,xi,1);
                            mpq_neg(rhs,*ux);     AHPM(nc,s,rhs,xi,-1);
                            mpq_add(rhs,*uy,one); mpq_neg(rhs,rhs); AHPM(ns,nc,rhs,yi,-1);
                        }
                    } else {
                        if (arm == 0) {
                            mpq_neg(rhs,*ux);     AHPM(nc,s,rhs,xi,-1);
                            mpq_add(rhs,*uy,one); AHPM(s,c,rhs,yi,1);
                            mpq_neg(rhs,*uy);     AHPM(ns,nc,rhs,yi,-1);
                        } else {
                            mpq_add(rhs,*ux,one); AHPM(c,ns,rhs,xi,1);
                            mpq_neg(rhs,*ux);     AHPM(nc,s,rhs,xi,-1);
                            mpq_set(rhs,*uy);     AHPM(s,c,rhs,yi,1);
                        }
                    }
                    #undef AHPM
                }
                poly_area_mpq(&cur, A0);
                if (mpq_sgn(A0) <= 0) { ok = 0; break; }
                for (int k = 0; k < 7; k++) mpq_set_si(g_sig[k], 0, 1);
                for (int i = 0; i < cur.n; i++) {
                    int hid = cur.eid[i];
                    if (hid >= 0 && hp_idx[hid] >= 0) {
                        int j = (i + 1 == cur.n) ? 0 : i + 1;
                        mpq_sub(t1, cur.p[j].x, cur.p[i].x); mpq_sub(t2, cur.p[j].y, cur.p[i].y);
                        mpq_mul(t3, hp_b[hid], t1); mpq_neg(t3, t3);
                        mpq_mul(t4, hp_a[hid], t2); mpq_add(t5, t3, t4); mpq_abs(t5, t5);
                        if (hp_sgn[hid] < 0) mpq_neg(t5, t5);
                        mpq_add(g_sig[hp_idx[hid]], g_sig[hp_idx[hid]], t5);
                    }
                }
                mpq_add(sum_A0, sum_A0, A0);
                mpq_set_si(lin_abs, 0, 1);
                for (int k = 0; k < 7; k++) {
                    mpq_add(sum_g[k], sum_g[k], g_sig[k]);
                    mpq_abs(t1, g_sig[k]); mpq_mul(t2, t1, h[k]); mpq_add(lin_abs, lin_abs, t2);
                }
                mpq_mul(t1, lin_abs, lin_abs); mpq_mul(t2, four, A0); mpq_div(t3, t1, t2);
                mpq_add(sum_quad, sum_quad, t3);
            } else {
                clip_enlarged_mpq(sig, lo, hi, &out);
                poly_area_mpq(&out, A0);
                mpq_add(sum_empty, sum_empty, A0);
            }
        }
        if (ok) {
            mpq_set_si(sum_lin, 0, 1);
            for (int k = 0; k < 7; k++) { mpq_abs(t1, sum_g[k]); mpq_mul(t2, t1, h[k]); mpq_add(sum_lin, sum_lin, t2); }
            mpq_add(tot, sum_A0, sum_lin); mpq_add(tot, tot, sum_quad); mpq_add(tot, tot, sum_empty);
            ok = (mpq_cmp(tot, tgt) <= 0);
        }
        mpq_clear(sum_A0); mpq_clear(sum_quad); mpq_clear(sum_empty); mpq_clear(sum_lin); mpq_clear(tot);
        mpq_clear(A0); mpq_clear(lin_abs); mpq_clear(t1); mpq_clear(t2); mpq_clear(t3); mpq_clear(t4); mpq_clear(t5);
        for (int k = 0; k < 7; k++) { mpq_clear(sum_g[k]); mpq_clear(g_sig[k]); }
        for (int i = 0; i < 16; i++) { mpq_clear(hp_a[i]); mpq_clear(hp_b[i]); }
        qpoly_clear(&cur); qpoly_clear(&nxt); qpoly_clear(&out);
        mpq_clear(c); mpq_clear(s); mpq_clear(nc); mpq_clear(ns); mpq_clear(rhs);
    }
    mpq_clear(tgt); mpq_clear(one); mpq_clear(two); mpq_clear(four); mpq_clear(zero);
    for (int k = 0; k < 7; k++) { mpq_clear(lo[k]); mpq_clear(hi[k]); mpq_clear(z0[k]); mpq_clear(h[k]); }
    return ok;
}

typedef struct { size_t start, end; int64_t lo_n[7], hi_n[7], den[7]; } slice_t;

static int scan_skip(const uint8_t *buf, size_t len, size_t *pos) {
    if (*pos >= len) return 0;
    uint8_t b = buf[(*pos)++];
    if (b < 7) return scan_skip(buf, len, pos) && scan_skip(buf, len, pos);
    if (b == 0x80 || b == 0x81 || b == 0x83) return 1;
    if (b == 0x82) { if (*pos + 2 > len) return 0; *pos += 2; return 1; }
    return 0;
}

static int collect_balanced_slices(const uint8_t *buf, size_t len, size_t *pos, int depth,
                                   int64_t lo_n[7], int64_t hi_n[7], int64_t den[7],
                                   slice_t **slices, int *nslices, int *cap, size_t max_bytes) {
    size_t start = *pos;
    if (depth >= 14) {
        size_t probe = start;
        if (!scan_skip(buf, len, &probe)) return 0;
        if (probe - start <= max_bytes || depth >= 36 || buf[start] >= 7) {
            if (*nslices == *cap) { *cap = (*cap) ? (*cap) * 2 : 32768; *slices = (slice_t *)realloc(*slices, (*cap) * sizeof(slice_t)); }
            int id = (*nslices)++;
            (*slices)[id].start = start; (*slices)[id].end = probe;
            memcpy((*slices)[id].lo_n, lo_n, sizeof((*slices)[id].lo_n));
            memcpy((*slices)[id].hi_n, hi_n, sizeof((*slices)[id].hi_n));
            memcpy((*slices)[id].den, den, sizeof((*slices)[id].den));
            *pos = probe;
            return 1;
        }
    }
    if (*pos >= len) return 0;
    uint8_t b = buf[(*pos)++];
    if (b >= 7) return 0;
    int64_t L_lo[7], L_hi[7], R_lo[7], R_hi[7], n_den[7];
    memcpy(L_lo, lo_n, sizeof(L_lo)); memcpy(L_hi, hi_n, sizeof(L_hi));
    memcpy(R_lo, lo_n, sizeof(R_lo)); memcpy(R_hi, hi_n, sizeof(R_hi));
    memcpy(n_den, den, sizeof(n_den));
    n_den[b] = den[b] * 2;
    int64_t lo2 = lo_n[b] * 2, hi2 = hi_n[b] * 2, mid2 = lo_n[b] + hi_n[b];
    L_lo[b] = lo2; L_hi[b] = mid2;
    R_lo[b] = mid2; R_hi[b] = hi2;
    return collect_balanced_slices(buf, len, pos, depth + 1, L_lo, L_hi, n_den, slices, nslices, cap, max_bytes)
        && collect_balanced_slices(buf, len, pos, depth + 1, R_lo, R_hi, n_den, slices, nslices, cap, max_bytes);
}

static int verify_rec(acc_t *A, const uint8_t *buf, size_t end, size_t *pos,
                      int64_t lo_n[7], int64_t hi_n[7], int64_t den[7],
                      long tgt_n, long tgt_d,
                      long long *leaves, long long *jl, long long *sapl, long long *el, long long *bml, long long *gmp_fb) {
    if (*pos >= end) return 0;
    uint8_t b = buf[(*pos)++];
    if (b < 7) {
        int64_t o_lo = lo_n[b], o_hi = hi_n[b], o_d = den[b];
        if (o_d > (1LL << 36)) return 0;
        den[b] = o_d * 2;
        lo_n[b] = o_lo * 2; hi_n[b] = o_lo + o_hi;
        int okL = verify_rec(A, buf, end, pos, lo_n, hi_n, den, tgt_n, tgt_d, leaves, jl, sapl, el, bml, gmp_fb);
        if (!okL) { lo_n[b] = o_lo; hi_n[b] = o_hi; den[b] = o_d; return 0; }
        lo_n[b] = o_lo + o_hi; hi_n[b] = o_hi * 2;
        int okR = verify_rec(A, buf, end, pos, lo_n, hi_n, den, tgt_n, tgt_d, leaves, jl, sapl, el, bml, gmp_fb);
        lo_n[b] = o_lo; hi_n[b] = o_hi; den[b] = o_d;
        return okR;
    } else if (b == 0x83 || b == 0x80 || b == 0x81 || b == 0x82) {
        uint16_t bmask = 0;
        if (b == 0x82) {
            if (*pos + 2 > end) return 0;
            bmask = (uint16_t)buf[*pos] | ((uint16_t)buf[*pos + 1] << 8);
            *pos += 2;
        }
        int r = verify_leaf_i128(A, b, bmask, lo_n, hi_n, den);
        if (r == -1) {
            (*gmp_fb)++;
            r = verify_leaf_mpq_fallback(b, bmask, lo_n, hi_n, den, tgt_n, tgt_d);
        }
        if (r != 1) return 0;
        (*leaves)++;
        if (b == 0x83) (*jl)++; else if (b == 0x80) (*sapl)++; else if (b == 0x81) (*el)++; else (*bml)++;
        return 1;
    }
    return 0;
}

/* Case 2 exact GMP mpq_t 2D verifier */
static int verify_2d_mpq(const qpoly_t *trap, const mpq_t c, const mpq_t s,
                         const mpq_t x0, const mpq_t x1, const mpq_t y0, const mpq_t y1,
                         const mpq_t tgt, const char *tree, size_t *pos, long long *leaves) {
    char ch = tree[(*pos)++];
    mpq_t one, two; mpq_init(one); mpq_set_si(one, 1, 1); mpq_init(two); mpq_set_si(two, 2, 1);
    int ok = 0;
    if (ch == 'L') {
        mpq_t nc, ns, r1, r2, r3, a0, a1, tot;
        mpq_init(nc); mpq_init(ns); mpq_init(r1); mpq_init(r2); mpq_init(r3);
        mpq_init(a0); mpq_init(a1); mpq_init(tot);
        mpq_neg(nc, c); mpq_neg(ns, s);
        qpoly_t p1, p2, p3; qpoly_init(&p1); qpoly_init(&p2); qpoly_init(&p3);
        mpq_add(r1, x1, one); mpq_add(r2, y1, one); mpq_neg(r3, y0);
        clip_mpq(trap, c, ns, r1, -1, &p1); clip_mpq(&p1, s, c, r2, -1, &p2); clip_mpq(&p2, ns, nc, r3, -1, &p3);
        poly_area_mpq(&p3, a0);
        mpq_neg(r2, x0); mpq_add(r3, y0, one); mpq_neg(r3, r3);
        clip_mpq(trap, c, ns, r1, -1, &p1); clip_mpq(&p1, nc, s, r2, -1, &p2); clip_mpq(&p2, ns, nc, r3, -1, &p3);
        poly_area_mpq(&p3, a1);
        mpq_add(tot, a0, a1);
        ok = (mpq_cmp(tot, tgt) <= 0);
        (*leaves)++;
        qpoly_clear(&p1); qpoly_clear(&p2); qpoly_clear(&p3);
        mpq_clear(nc); mpq_clear(ns); mpq_clear(r1); mpq_clear(r2); mpq_clear(r3);
        mpq_clear(a0); mpq_clear(a1); mpq_clear(tot);
    } else if (ch == '0') {
        mpq_t mid; mpq_init(mid); mpq_add(mid, x0, x1); mpq_div(mid, mid, two);
        ok = verify_2d_mpq(trap, c, s, x0, mid, y0, y1, tgt, tree, pos, leaves)
          && verify_2d_mpq(trap, c, s, mid, x1, y0, y1, tgt, tree, pos, leaves);
        mpq_clear(mid);
    } else if (ch == '1') {
        mpq_t mid; mpq_init(mid); mpq_add(mid, y0, y1); mpq_div(mid, mid, two);
        ok = verify_2d_mpq(trap, c, s, x0, x1, y0, mid, tgt, tree, pos, leaves)
          && verify_2d_mpq(trap, c, s, x0, x1, mid, y1, tgt, tree, pos, leaves);
        mpq_clear(mid);
    }
    mpq_clear(one); mpq_clear(two);
    return ok;
}

static int run_strip_lemma(const char *json_path, long tgt_n, long tgt_d, long long *out_leaves) {
    FILE *fp = fopen(json_path, "rb"); if (!fp) return 0;
    fseek(fp, 0, SEEK_END); long fsz = ftell(fp); fseek(fp, 0, SEEK_SET);
    char *txt = (char *)malloc(fsz + 1);
    if (fread(txt, 1, fsz, fp) != (size_t)fsz) { fclose(fp); free(txt); return 0; }
    txt[fsz] = 0; fclose(fp);
    mpq_t c, s, sL, cL, cR, tgt, one, inv_sL, top_r, top_l;
    mpq_init(c); mpq_init(s); mpq_init(sL); mpq_init(cL); mpq_init(cR); mpq_init(tgt); mpq_init(one);
    mpq_init(inv_sL); mpq_init(top_r); mpq_init(top_l);
    mpq_set_si(one, 1, 1); mpq_set_si(c, 21, 29); mpq_set_si(s, 20, 29);
    mpq_set_si(sL, 104, 185); mpq_set_si(cL, 4, 5); mpq_set_si(cR, 153, 185);
    mpq_set_si(tgt, tgt_n, tgt_d); mpq_canonicalize(tgt);
    mpq_inv(inv_sL, sL); mpq_sub(top_r, one, cL); mpq_div(top_r, top_r, sL); mpq_div(top_l, cR, sL);
    qpoly_t traps[2]; qpoly_init(&traps[0]); qpoly_init(&traps[1]);
    traps[0].n = 4;
    mpq_set_si(traps[0].p[0].x, 0, 1); mpq_set_si(traps[0].p[0].y, 0, 1);
    mpq_set(traps[0].p[1].x, inv_sL);  mpq_set_si(traps[0].p[1].y, 0, 1);
    mpq_set(traps[0].p[2].x, top_r);   mpq_set_si(traps[0].p[2].y, 1, 1);
    mpq_neg(traps[0].p[3].x, top_l);   mpq_set_si(traps[0].p[3].y, 1, 1);
    traps[1].n = 4;
    mpq_neg(traps[1].p[0].x, inv_sL);  mpq_set_si(traps[1].p[0].y, 0, 1);
    mpq_set_si(traps[1].p[1].x, 0, 1); mpq_set_si(traps[1].p[1].y, 0, 1);
    mpq_set(traps[1].p[2].x, top_l);   mpq_set_si(traps[1].p[2].y, 1, 1);
    mpq_neg(traps[1].p[3].x, top_r);   mpq_set_si(traps[1].p[3].y, 1, 1);
    const char *names[2] = {"\"T_minus\"", "\"T_plus\""};
    int roots[2][4] = {{-3, 2, -2, 2}, {-3, 1, -3, 2}};
    long long tot_l = 0; int all_ok = 1;
    for (int k = 0; k < 2; k++) {
        mpq_t x0, x1, y0, y1, xv, yv, t1, t2;
        mpq_init(x0); mpq_init(x1); mpq_init(y0); mpq_init(y1);
        mpq_init(xv); mpq_init(yv); mpq_init(t1); mpq_init(t2);
        mpq_set_si(x0, roots[k][0], 1); mpq_set_si(x1, roots[k][1], 1);
        mpq_set_si(y0, roots[k][2], 1); mpq_set_si(y1, roots[k][3], 1);
        for (int vi = 0; vi < 4; vi++) {
            mpq_mul(t1, c, traps[k].p[vi].x); mpq_mul(t2, s, traps[k].p[vi].y); mpq_sub(xv, t1, t2);
            mpq_mul(t1, s, traps[k].p[vi].x); mpq_mul(t2, c, traps[k].p[vi].y); mpq_add(yv, t1, t2);
            mpq_sub(t1, xv, one); if (mpq_cmp(x0, t1) > 0 || mpq_cmp(x1, xv) < 0) all_ok = 0;
            mpq_sub(t2, yv, one); if (mpq_cmp(y0, t2) > 0 || mpq_cmp(y1, yv) < 0) all_ok = 0;
        }
        char *p = strstr(txt, names[k]); if (p) p = strstr(p, "\"tree\":"); if (p) p = strchr(p + 7, '\"');
        if (!p) { all_ok = 0; }
        else {
            p++; char *q = strchr(p, '\"'); size_t tlen = q ? (size_t)(q - p) : 0; size_t pos = 0; long long l = 0;
            if (!q || !verify_2d_mpq(&traps[k], c, s, x0, x1, y0, y1, tgt, p, &pos, &l) || pos != tlen) all_ok = 0;
            tot_l += l;
        }
        mpq_clear(x0); mpq_clear(x1); mpq_clear(y0); mpq_clear(y1);
        mpq_clear(xv); mpq_clear(yv); mpq_clear(t1); mpq_clear(t2);
    }
    if (out_leaves) *out_leaves = tot_l;
    qpoly_clear(&traps[0]); qpoly_clear(&traps[1]);
    mpq_clear(c); mpq_clear(s); mpq_clear(sL); mpq_clear(cL); mpq_clear(cR); mpq_clear(tgt); mpq_clear(one);
    mpq_clear(inv_sL); mpq_clear(top_r); mpq_clear(top_l); free(txt);
    return all_ok;
}

static int check_root_containment(const int64_t rlo[7], const int64_t rhi[7], const int64_t rden[7]) {
    mpq_t s1, c1, s2, c2, xmin, xmax, lo[7], hi[7], req_lo, req_hi, t1, t2, one;
    mpq_init(s1); mpq_init(c1); mpq_init(s2); mpq_init(c2); mpq_init(xmin); mpq_init(xmax);
    mpq_init(req_lo); mpq_init(req_hi); mpq_init(t1); mpq_init(t2); mpq_init(one); mpq_set_si(one, 1, 1);
    mpq_set_si(s1, 104, 185); mpq_set_si(c1, 153, 185); mpq_set(s2, c1); mpq_set(c2, s1);
    mpq_set_si(xmin, -13, 4); mpq_set_si(xmax, 17, 9);
    for (int k = 0; k < 7; k++) {
        mpq_init(lo[k]); mpq_init(hi[k]);
        mpq_set_si(lo[k], rlo[k], rden[k]); mpq_canonicalize(lo[k]);
        mpq_set_si(hi[k], rhi[k], rden[k]); mpq_canonicalize(hi[k]);
    }
    int ok = 1;
    mpq_set_si(req_lo, -1, 1); mpq_set_si(req_hi, 8, 9);
    if (mpq_cmp(lo[0], req_lo) > 0 || mpq_cmp(hi[0], req_hi) < 0) ok = 0;
    const mpq_t *cs[3] = {&c2, &c1, &c2}, *ss[3] = {&s2, &s1, &s2}; int yjs[3] = {1, 0, 0};
    for (int j = 0; j < 3; j++) {
        int xi = 1 + 2*j, yi = 2 + 2*j;
        mpq_mul(t1, *cs[j], xmin); mpq_sub(t1, t1, *ss[j]); mpq_sub(req_lo, t1, one);
        mpq_mul(req_hi, *cs[j], xmax);
        if (mpq_cmp(lo[xi], req_lo) > 0 || mpq_cmp(hi[xi], req_hi) < 0) ok = 0;
        mpq_set_si(t2, yjs[j], 1);
        mpq_mul(t1, *ss[j], xmin); mpq_sub(req_lo, t1, t2);
        mpq_mul(t1, *ss[j], xmax); mpq_add(t1, t1, *cs[j]); mpq_sub(req_hi, t1, t2);
        if (mpq_cmp(lo[yi], req_lo) > 0 || mpq_cmp(hi[yi], req_hi) < 0) ok = 0;
    }
    mpq_clear(one); mpq_clear(s1); mpq_clear(c1); mpq_clear(s2); mpq_clear(c2);
    mpq_clear(xmin); mpq_clear(xmax); mpq_clear(req_lo); mpq_clear(req_hi); mpq_clear(t1); mpq_clear(t2);
    for (int k = 0; k < 7; k++) { mpq_clear(lo[k]); mpq_clear(hi[k]); }
    return ok;
}

static int verify_full_7d(const uint8_t *buf, size_t len, long tgt_n, long tgt_d,
                          const int64_t rlo[7], const int64_t rhi[7], const int64_t rden[7],
                          long long *out_l, long long *out_jl, long long *out_sapl, long long *out_el,
                          long long *out_bml, long long *out_gmp) {
    if (!check_root_containment(rlo, rhi, rden)) return 0;
    slice_t *slices = NULL;
    int nslices = 0, scap = 0; size_t pos = 0;
    int64_t lo_c[7], hi_c[7], den_c[7];
    memcpy(lo_c, rlo, sizeof(lo_c)); memcpy(hi_c, rhi, sizeof(hi_c)); memcpy(den_c, rden, sizeof(den_c));
    int scan_ok = collect_balanced_slices(buf, len, &pos, 0, lo_c, hi_c, den_c, &slices, &nslices, &scap, 25000);
    if (!scan_ok || pos != len || nslices < 1) { free(slices); return 0; }
    long long tot_l = 0, tot_jl = 0, tot_sapl = 0, tot_el = 0, tot_bml = 0, tot_gmp = 0;
    int all_ok = 1;
    #pragma omp parallel
    {
        acc_t A; acc_init(&A, tgt_n, tgt_d);
        #pragma omp for schedule(dynamic, 4) reduction(+:tot_l,tot_jl,tot_sapl,tot_el,tot_bml,tot_gmp)
        for (int i = 0; i < nslices; i++) {
            int ok_flag;
            #pragma omp atomic read
            ok_flag = all_ok;
            if (!ok_flag) continue;
            int64_t l_n[7], h_n[7], d_n[7];
            memcpy(l_n, slices[i].lo_n, sizeof(l_n)); memcpy(h_n, slices[i].hi_n, sizeof(h_n)); memcpy(d_n, slices[i].den, sizeof(d_n));
            size_t p = slices[i].start;
            long long l = 0, jl = 0, sapl = 0, el = 0, bml = 0, gfb = 0;
            int ok = verify_rec(&A, buf, slices[i].end, &p, l_n, h_n, d_n, tgt_n, tgt_d, &l, &jl, &sapl, &el, &bml, &gfb);
            if (!ok || p != slices[i].end) {
                #pragma omp atomic write
                all_ok = 0;
            }
            tot_l += l; tot_jl += jl; tot_sapl += sapl; tot_el += el; tot_bml += bml; tot_gmp += gfb;
        }
        acc_clear(&A);
    }
    free(slices);
    if (out_l) *out_l = tot_l; if (out_jl) *out_jl = tot_jl; if (out_sapl) *out_sapl = tot_sapl;
    if (out_el) *out_el = tot_el; if (out_bml) *out_bml = tot_bml; if (out_gmp) *out_gmp = tot_gmp;
    return all_ok;
}

int main(int argc, char **argv) {
    printf("=== ENGINE 2: Standalone C99 Exact __int128 + GMP mpq_t Verifier for C_41b UB <= 17263/10000 ===\n");
    if (104L*104L + 153L*153L != 185L*185L) return 10;
    if (20L*20L + 21L*21L != 29L*29L) return 11;
    if (3L*3L + 4L*4L != 5L*5L) return 12;
    if (!(5L * 10000L < 17263L * 3L)) return 13;
    if (!(185L * 10000L < 17263L * 153L)) return 14;
    if (!(29L * 10L < 17L * 20L)) return 15;
    if (!(29L * 10L < 17L * 21L)) return 16;
    if (!(17L * 10000L < 17263L * 10L)) return 17;
    if (!(17263L * 2500L < 4317L * 10000L)) return 18;
    printf("[1] Exact Pythagorean & elementary strip/arm inequalities (17263/10000 < 4317/2500): PASS\n");

    const char *s2_path = (argc > 1) ? argv[1] : "c41b_strip_lemma_cert.json";
    long long s2_leaves = 0;
    if (!run_strip_lemma(s2_path, 17, 10, &s2_leaves)) return 20;
    printf("[2] Case 2 Strip+L_left(20/29) Lemma (<= 17/10 < 17263/10000): PASS (%lld exact mpq_t leaves)\n", s2_leaves);

    const char *t_path = (argc > 2) ? argv[2] : "c41b_ub_tree.bin.gz";
    gzFile gz = gzopen(t_path, "rb"); if (!gz) { perror("gzopen"); return 21; }
    size_t cap = 16 * 1024 * 1024, len = 0; uint8_t *buf = (uint8_t *)malloc(cap); int nr;
    while ((nr = gzread(gz, buf + len, (unsigned)(cap - len))) > 0) {
        len += (size_t)nr; if (len == cap) { cap *= 2; buf = (uint8_t *)realloc(buf, cap); }
    }
    gzclose(gz);
    int64_t rlo[7] = {-2, -8, -8, -9, -4, -8, -6}, rhi[7] = {2, 3, 3, 4, 4, 3, 5}, rden[7] = {2, 2, 2, 2, 2, 2, 2};
    long long l = 0, jl = 0, sapl = 0, el = 0, bml = 0, gfb = 0;
    double t0 = omp_get_wtime();
    int ok_full = verify_full_7d(buf, len, 17263, 10000, rlo, rhi, rden, &l, &jl, &sapl, &el, &bml, &gfb);
    double dt = omp_get_wtime() - t0;
    if (!ok_full) { printf("FAIL: 7D exact verification FAILED!\n"); free(buf); return 22; }
    printf("[3] Case 3 Full 7D Tree (<= 17263/10000 = 1.7263): PASS in %.2fs!\n", dt);
    printf("    leaves=%lld (junc=%lld, sap=%lld, enl=%lld, BM=%lld, exact_GMP_fallback=%lld)\n", l, jl, sapl, el, bml, gfb);

    /* Positive control: exact GMP interior point near (104,153,185) peak (area ~ 1.7248 > 1.70 and < 1.7263!) */
    {
        mpq_t lo[7], hi[7], tot, a, lb, ub;
        mpq_init(tot); mpq_init(a); mpq_init(lb); mpq_init(ub);
        mpq_set_si(lb, 16, 10); mpq_set_si(ub, 17263, 10000);
        int64_t pnum[7] = {-414, -444, -659, -1244, 242, -1277, 330};
        for (int k = 0; k < 7; k++) { mpq_init(lo[k]); mpq_init(hi[k]); mpq_set_si(lo[k], pnum[k], 1000); mpq_canonicalize(lo[k]); mpq_set(hi[k], lo[k]); }
        qpoly_t out; qpoly_init(&out);
        for (int sig = 0; sig < 16; sig++) { clip_enlarged_mpq(sig, lo, hi, &out); poly_area_mpq(&out, a); mpq_add(tot, tot, a); }
        printf("[4] Positive Control (exact GMP interior peak sample): area=%.8f (in (1.6, 1.7263))\n", mpq_get_d(tot));
        fflush(stdout);
        if (mpq_cmp(tot, lb) <= 0 || mpq_cmp(tot, ub) >= 0) return 23;
        qpoly_clear(&out); mpq_clear(tot); mpq_clear(a); mpq_clear(lb); mpq_clear(ub);
        for (int k = 0; k < 7; k++) { mpq_clear(lo[k]); mpq_clear(hi[k]); }
    }

    int nc = 0;
    if (!verify_full_7d(buf, len, 172, 100, rlo, rhi, rden, NULL,NULL,NULL,NULL,NULL,NULL)) { printf("  NC1 (target 172/100): REJECTED\n"); nc++; }
    if (!verify_full_7d(buf, len - 1, 17263, 10000, rlo, rhi, rden, NULL,NULL,NULL,NULL,NULL,NULL)) { printf("  NC2 (truncated tree): REJECTED\n"); nc++; }
    { int64_t bh[7]; memcpy(bh, rhi, sizeof(bh)); bh[0] = 1;
      if (!verify_full_7d(buf, len, 17263, 10000, rlo, bh, rden, NULL,NULL,NULL,NULL,NULL,NULL)) { printf("  NC3 (shrunk root box): REJECTED\n"); nc++; } }
    { uint8_t *m = malloc(len); memcpy(m, buf, len);
      for (size_t i = 100; i < len - 3; i++) if (m[i] == 0x82) { m[i+1] ^= 0xFF; m[i+2] ^= 0xFF; break; }
      if (!verify_full_7d(m, len, 17263, 10000, rlo, rhi, rden, NULL,NULL,NULL,NULL,NULL,NULL)) { printf("  NC4 (forged BM mask): REJECTED\n"); nc++; }
      free(m); }
    if (!run_strip_lemma(s2_path, 3, 2, NULL)) { printf("  NC5 (Case 2 target 3/2): REJECTED\n"); nc++; }
    { uint8_t *m = malloc(len); memcpy(m, buf, len);
      for (size_t i = 100; i < len; i++) if (m[i] == 0x81) { m[i] = 0x80; break; }
      if (!verify_full_7d(m, len, 17263, 10000, rlo, rhi, rden, NULL,NULL,NULL,NULL,NULL,NULL)) { printf("  NC6 (0x81 forged as 0x80): REJECTED\n"); nc++; }
      free(m); }
    free(buf);
    printf("[5] Hostile Negative Controls: %d/6 REJECTED\n", nc);
    if (nc != 6) return 99;
    printf("ENGINE 2 ALL CHECKS PASSED: C_41b <= 17263/10000 = 1.7263 CERTIFIED IN EXACT ARITHMETIC!\n");
    return 0;
}
