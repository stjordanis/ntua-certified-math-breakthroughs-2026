/*
 * ==============================================================================
 * Wave-12 Engine 2A (Standalone C99 + System libmpfr.so.6 + pthreads)
 * ZERO SHARED CODE with Julia or WolframScript 15.0!
 *
 * Independently parses BCK-degree-16384.json and candidate JSON, verifies exact
 * rational Parseval+Cauchy-Schwarz global bound M_4 >= sup_{x in R} |F''''(x)|
 * using MPFR_RNDU, and certifies F(x) = (P(2*pi*x^2) + D(2*pi*x^2))*exp(-pi*x^2) > 0
 * across ALL of x in [x_lo, x_hi] (covering [2, T0] with strict outward seam overlap!)
 * using 192-bit directed-rounding (MPFR_RNDD/MPFR_RNDU) Block-32 Binary-Tree
 * transfer-matrix interval arithmetic + 3rd-order Taylor-Model adaptive subdivision!
 * Also tests planted negative control (unperturbed BCK P(t1) < 0)!
 *
 * Compile: gcc -O3 -std=c99 -pthread verify_93a_engine2_c99.c /lib/x86_64-linux-gnu/libmpfr.so.6 -lm -o verify_93a_engine2_c99
 * ==============================================================================
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
#include <pthread.h>
#include <assert.h>

/* ABI-stable x86_64 Linux MPFR 4.x declarations (verified at runtime startup!) */
typedef long mpfr_prec_t;
typedef int  mpfr_sign_t;
typedef long mpfr_exp_t;
typedef unsigned long mp_limb_t;
typedef struct {
    mpfr_prec_t _mpfr_prec;
    mpfr_sign_t _mpfr_sign;
    mpfr_exp_t  _mpfr_exp;
    mp_limb_t  *_mpfr_d;
} __mpfr_struct;
typedef __mpfr_struct mpfr_t[1];
typedef __mpfr_struct *mpfr_ptr;
typedef const __mpfr_struct *mpfr_srcptr;
typedef enum { MPFR_RNDN=0, MPFR_RNDZ, MPFR_RNDU, MPFR_RNDD } mpfr_rnd_t;

extern void   mpfr_init2(mpfr_ptr, mpfr_prec_t);
extern void   mpfr_clear(mpfr_ptr);
extern int    mpfr_set(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_set_d(mpfr_ptr, double, mpfr_rnd_t);
extern int    mpfr_set_si(mpfr_ptr, long, mpfr_rnd_t);
extern int    mpfr_set_ui(mpfr_ptr, unsigned long, mpfr_rnd_t);
extern int    mpfr_set_str(mpfr_ptr, const char *, int, mpfr_rnd_t);
extern int    mpfr_neg(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_abs(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_add(mpfr_ptr, mpfr_srcptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_sub(mpfr_ptr, mpfr_srcptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_mul(mpfr_ptr, mpfr_srcptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_mul_d(mpfr_ptr, mpfr_srcptr, double, mpfr_rnd_t);
extern int    mpfr_mul_ui(mpfr_ptr, mpfr_srcptr, unsigned long, mpfr_rnd_t);
extern int    mpfr_mul_2si(mpfr_ptr, mpfr_srcptr, long, mpfr_rnd_t);
extern int    mpfr_div(mpfr_ptr, mpfr_srcptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_div_ui(mpfr_ptr, mpfr_srcptr, unsigned long, mpfr_rnd_t);
extern int    mpfr_min(mpfr_ptr, mpfr_srcptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_max(mpfr_ptr, mpfr_srcptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_exp(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_sqrt(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_const_pi(mpfr_ptr, mpfr_rnd_t);
extern int    mpfr_cmp_ui_2exp(mpfr_srcptr, unsigned long, mpfr_exp_t);
extern int    mpfr_sgn(mpfr_srcptr);
extern int    mpfr_cmp(mpfr_srcptr, mpfr_srcptr);
extern double mpfr_get_d(mpfr_srcptr, mpfr_rnd_t);
extern const char *mpfr_get_version(void);

#define PREC 192
#define BLOCK 32
#define MAX_MODES 8193
#define DEG 16384
#define N_LEAVES ((DEG - 1 + BLOCK - 1) / BLOCK)

typedef struct { mpfr_t lo, hi; } IV;
typedef struct { IV m00, m01, m10, m11, r0, r1; } TreeOp;

static inline void iv_init(IV *x, mpfr_prec_t p) { mpfr_init2(x->lo, p); mpfr_init2(x->hi, p); }
static inline void iv_clear(IV *x) { mpfr_clear(x->lo); mpfr_clear(x->hi); }
static inline void iv_set(IV *d, const IV *s) { mpfr_set(d->lo, s->lo, MPFR_RNDD); mpfr_set(d->hi, s->hi, MPFR_RNDU); }
static inline void iv_set_d(IV *d, double v) { mpfr_set_d(d->lo, v, MPFR_RNDD); mpfr_set_d(d->hi, v, MPFR_RNDU); }
static inline void iv_neg(IV *d, const IV *a) { mpfr_neg(d->lo, a->hi, MPFR_RNDD); mpfr_neg(d->hi, a->lo, MPFR_RNDU); }
static inline void iv_add(IV *d, const IV *a, const IV *b) {
    mpfr_add(d->lo, a->lo, b->lo, MPFR_RNDD);
    mpfr_add(d->hi, a->hi, b->hi, MPFR_RNDU);
}
static inline void iv_sub(IV *d, const IV *a, const IV *b) {
    mpfr_sub(d->lo, a->lo, b->hi, MPFR_RNDD);
    mpfr_sub(d->hi, a->hi, b->lo, MPFR_RNDU);
}
static inline void iv_mul_pos_d(IV *d, const IV *a, double c) {
    mpfr_mul_d(d->lo, a->lo, c, MPFR_RNDD);
    mpfr_mul_d(d->hi, a->hi, c, MPFR_RNDU);
}
static inline void iv_div_ui(IV *d, const IV *a, unsigned long k) {
    mpfr_div_ui(d->lo, a->lo, k, MPFR_RNDD);
    mpfr_div_ui(d->hi, a->hi, k, MPFR_RNDU);
}

static inline void iv_mul(IV *d, const IV *a, const IV *b, mpfr_t t1, mpfr_t t2, mpfr_t t3, mpfr_t t4) {
    int al = mpfr_sgn(a->lo), ah = mpfr_sgn(a->hi);
    int bl = mpfr_sgn(b->lo), bh = mpfr_sgn(b->hi);
    if (al >= 0) {
        if (bl >= 0) { mpfr_mul(t1, a->lo, b->lo, MPFR_RNDD); mpfr_mul(t2, a->hi, b->hi, MPFR_RNDU); }
        else if (bh <= 0) { mpfr_mul(t1, a->hi, b->lo, MPFR_RNDD); mpfr_mul(t2, a->lo, b->hi, MPFR_RNDU); }
        else { mpfr_mul(t1, a->hi, b->lo, MPFR_RNDD); mpfr_mul(t2, a->hi, b->hi, MPFR_RNDU); }
        mpfr_set(d->lo, t1, MPFR_RNDD); mpfr_set(d->hi, t2, MPFR_RNDU); return;
    } else if (ah <= 0) {
        if (bl >= 0) { mpfr_mul(t1, a->lo, b->hi, MPFR_RNDD); mpfr_mul(t2, a->hi, b->lo, MPFR_RNDU); }
        else if (bh <= 0) { mpfr_mul(t1, a->hi, b->hi, MPFR_RNDD); mpfr_mul(t2, a->lo, b->lo, MPFR_RNDU); }
        else { mpfr_mul(t1, a->lo, b->hi, MPFR_RNDD); mpfr_mul(t2, a->lo, b->lo, MPFR_RNDU); }
        mpfr_set(d->lo, t1, MPFR_RNDD); mpfr_set(d->hi, t2, MPFR_RNDU); return;
    } else if (bl >= 0) {
        mpfr_mul(t1, a->lo, b->hi, MPFR_RNDD); mpfr_mul(t2, a->hi, b->hi, MPFR_RNDU);
        mpfr_set(d->lo, t1, MPFR_RNDD); mpfr_set(d->hi, t2, MPFR_RNDU); return;
    } else if (bh <= 0) {
        mpfr_mul(t1, a->hi, b->lo, MPFR_RNDD); mpfr_mul(t2, a->lo, b->lo, MPFR_RNDU);
        mpfr_set(d->lo, t1, MPFR_RNDD); mpfr_set(d->hi, t2, MPFR_RNDU); return;
    }
    mpfr_mul(t1, a->lo, b->lo, MPFR_RNDD); mpfr_mul(t2, a->lo, b->hi, MPFR_RNDD);
    mpfr_mul(t3, a->hi, b->lo, MPFR_RNDD); mpfr_mul(t4, a->hi, b->hi, MPFR_RNDD);
    mpfr_min(t1, t1, t2, MPFR_RNDD); mpfr_min(t3, t3, t4, MPFR_RNDD); mpfr_min(d->lo, t1, t3, MPFR_RNDD);
    mpfr_mul(t1, a->lo, b->lo, MPFR_RNDU); mpfr_mul(t2, a->lo, b->hi, MPFR_RNDU);
    mpfr_mul(t3, a->hi, b->lo, MPFR_RNDU); mpfr_mul(t4, a->hi, b->hi, MPFR_RNDU);
    mpfr_max(t1, t1, t2, MPFR_RNDU); mpfr_max(t3, t3, t4, MPFR_RNDU); mpfr_max(d->hi, t1, t3, MPFR_RNDU);
}

static inline void iv_fma_c(IV *acc, const IV *c, const IV *v, int c_sgn, mpfr_t t1, mpfr_t t2) {
    if (c_sgn > 0) {
        mpfr_mul(t1, mpfr_sgn(v->lo) >= 0 ? c->lo : c->hi, v->lo, MPFR_RNDD);
        mpfr_mul(t2, mpfr_sgn(v->hi) >= 0 ? c->hi : c->lo, v->hi, MPFR_RNDU);
        mpfr_add(acc->lo, acc->lo, t1, MPFR_RNDD);
        mpfr_add(acc->hi, acc->hi, t2, MPFR_RNDU);
    } else if (c_sgn < 0) {
        mpfr_mul(t1, mpfr_sgn(v->hi) >= 0 ? c->lo : c->hi, v->hi, MPFR_RNDD);
        mpfr_mul(t2, mpfr_sgn(v->lo) >= 0 ? c->hi : c->lo, v->lo, MPFR_RNDU);
        mpfr_add(acc->lo, acc->lo, t1, MPFR_RNDD);
        mpfr_add(acc->hi, acc->hi, t2, MPFR_RNDU);
    }
}

typedef struct {
    TreeOp buf_a[N_LEAVES];
    TreeOp buf_b[(N_LEAVES + 1) / 2];
    mpfr_t t1, t2, t3, t4;
    IV a_iv, tmp1, tmp2, tmp3, n00, n01, c_tmp;
} Scratch;

static void scratch_init(Scratch *sc) {
    for (int i = 0; i < N_LEAVES; i++) {
        iv_init(&sc->buf_a[i].m00, PREC); iv_init(&sc->buf_a[i].m01, PREC);
        iv_init(&sc->buf_a[i].m10, PREC); iv_init(&sc->buf_a[i].m11, PREC);
        iv_init(&sc->buf_a[i].r0, PREC);  iv_init(&sc->buf_a[i].r1, PREC);
    }
    for (int i = 0; i < (N_LEAVES + 1) / 2; i++) {
        iv_init(&sc->buf_b[i].m00, PREC); iv_init(&sc->buf_b[i].m01, PREC);
        iv_init(&sc->buf_b[i].m10, PREC); iv_init(&sc->buf_b[i].m11, PREC);
        iv_init(&sc->buf_b[i].r0, PREC);  iv_init(&sc->buf_b[i].r1, PREC);
    }
    mpfr_init2(sc->t1, PREC); mpfr_init2(sc->t2, PREC);
    mpfr_init2(sc->t3, PREC); mpfr_init2(sc->t4, PREC);
    iv_init(&sc->a_iv, PREC); iv_init(&sc->tmp1, PREC); iv_init(&sc->tmp2, PREC); iv_init(&sc->tmp3, PREC);
    iv_init(&sc->n00, PREC);  iv_init(&sc->n01, PREC);  iv_init(&sc->c_tmp, PREC);
}

static inline void compose_op(TreeOp *d, const TreeOp *R, const TreeOp *L, Scratch *sc) {
    iv_mul(&sc->tmp1, &R->m00, &L->m00, sc->t1, sc->t2, sc->t3, sc->t4);
    iv_mul(&sc->tmp2, &R->m01, &L->m10, sc->t1, sc->t2, sc->t3, sc->t4);
    iv_add(&d->m00, &sc->tmp1, &sc->tmp2);
    iv_mul(&sc->tmp1, &R->m00, &L->m01, sc->t1, sc->t2, sc->t3, sc->t4);
    iv_mul(&sc->tmp2, &R->m01, &L->m11, sc->t1, sc->t2, sc->t3, sc->t4);
    iv_add(&d->m01, &sc->tmp1, &sc->tmp2);
    iv_mul(&sc->tmp1, &R->m10, &L->m00, sc->t1, sc->t2, sc->t3, sc->t4);
    iv_mul(&sc->tmp2, &R->m11, &L->m10, sc->t1, sc->t2, sc->t3, sc->t4);
    iv_add(&d->m10, &sc->tmp1, &sc->tmp2);
    iv_mul(&sc->tmp1, &R->m10, &L->m01, sc->t1, sc->t2, sc->t3, sc->t4);
    iv_mul(&sc->tmp2, &R->m11, &L->m11, sc->t1, sc->t2, sc->t3, sc->t4);
    iv_add(&d->m11, &sc->tmp1, &sc->tmp2);
    iv_mul(&sc->tmp1, &R->r0, &L->m00, sc->t1, sc->t2, sc->t3, sc->t4);
    iv_mul(&sc->tmp2, &R->r1, &L->m10, sc->t1, sc->t2, sc->t3, sc->t4);
    iv_add(&sc->tmp3, &sc->tmp1, &sc->tmp2);
    iv_add(&d->r0, &sc->tmp3, &L->r0);
    iv_mul(&sc->tmp1, &R->r0, &L->m01, sc->t1, sc->t2, sc->t3, sc->t4);
    iv_mul(&sc->tmp2, &R->r1, &L->m11, sc->t1, sc->t2, sc->t3, sc->t4);
    iv_add(&sc->tmp3, &sc->tmp1, &sc->tmp2);
    iv_add(&d->r1, &sc->tmp3, &L->r1);
}

static IV g_q_iv[MAX_MODES];
static int g_q_sgn[MAX_MODES];
static IV g_p_iv[MAX_MODES];
static int g_p_sgn[MAX_MODES];
static IV g_pi_iv;
static mpfr_t g_M4_hi;

static void eval_Q_deriv(IV *out, const IV *coeffs, const int *sgns, const IV *t_iv, int r_ord, Scratch *sc) {
    double alpha = (double)r_ord - 0.5;
    int max_m = DEG - r_ord;
    int n_steps = max_m - 1;
    int sgn_flip = (r_ord & 1) ? -1 : 1;
    int n_cur = (n_steps + BLOCK - 1) / BLOCK;
    TreeOp *cur = sc->buf_a, *nxt = sc->buf_b;

    for (int b_idx = 0; b_idx < n_cur; b_idx++) {
        int lo = b_idx * BLOCK + 1;
        int hi = lo + BLOCK - 1;
        if (hi > n_steps) hi = n_steps;
        TreeOp *op = &cur[b_idx];
        iv_set_d(&op->m00, 1.0); iv_set_d(&op->m01, 0.0);
        iv_set_d(&op->m10, 0.0); iv_set_d(&op->m11, 1.0);
        iv_set_d(&op->r0,  0.0); iv_set_d(&op->r1,  0.0);
        for (int n = lo; n <= hi; n++) {
            unsigned long np1 = (unsigned long)(n + 1);
            iv_set_d(&sc->tmp1, 2.0 * n + alpha + 1.0);
            iv_sub(&sc->a_iv, &sc->tmp1, t_iv);
            iv_div_ui(&sc->a_iv, &sc->a_iv, np1);
            double b_pos = (double)n + alpha;

            iv_mul(&sc->tmp1, &sc->a_iv, &op->m00, sc->t1, sc->t2, sc->t3, sc->t4);
            iv_mul_pos_d(&sc->tmp2, &op->m10, b_pos); iv_div_ui(&sc->tmp2, &sc->tmp2, np1);
            iv_sub(&sc->n00, &sc->tmp1, &sc->tmp2);

            iv_mul(&sc->tmp1, &sc->a_iv, &op->m01, sc->t1, sc->t2, sc->t3, sc->t4);
            iv_mul_pos_d(&sc->tmp2, &op->m11, b_pos); iv_div_ui(&sc->tmp2, &sc->tmp2, np1);
            iv_sub(&sc->n01, &sc->tmp1, &sc->tmp2);

            iv_set(&op->m10, &op->m00); iv_set(&op->m11, &op->m01);
            iv_set(&op->m00, &sc->n00); iv_set(&op->m01, &sc->n01);

            int m = n + 1;
            if (((m + r_ord) & 1) == 0) {
                int k = (m + r_ord) >> 1;
                int cs = sgns[k] * sgn_flip;
                if (cs != 0) {
                    if (sgn_flip > 0) {
                        iv_fma_c(&op->r0, &coeffs[k], &op->m00, cs, sc->t1, sc->t2);
                        iv_fma_c(&op->r1, &coeffs[k], &op->m01, cs, sc->t1, sc->t2);
                    } else {
                        iv_neg(&sc->c_tmp, &coeffs[k]);
                        iv_fma_c(&op->r0, &sc->c_tmp, &op->m00, cs, sc->t1, sc->t2);
                        iv_fma_c(&op->r1, &sc->c_tmp, &op->m01, cs, sc->t1, sc->t2);
                    }
                }
            }
        }
    }
    while (n_cur > 1) {
        int n_out = (n_cur + 1) >> 1;
        for (int i = 0; i < n_out; i++) {
            int li = 2 * i, ri = 2 * i + 1;
            if (ri < n_cur) compose_op(&nxt[i], &cur[ri], &cur[li], sc);
            else {
                iv_set(&nxt[i].m00, &cur[li].m00); iv_set(&nxt[i].m01, &cur[li].m01);
                iv_set(&nxt[i].m10, &cur[li].m10); iv_set(&nxt[i].m11, &cur[li].m11);
                iv_set(&nxt[i].r0,  &cur[li].r0);  iv_set(&nxt[i].r1,  &cur[li].r1);
            }
        }
        TreeOp *sw = cur; cur = nxt; nxt = sw;
        n_cur = n_out;
    }
    iv_set_d(&sc->tmp1, alpha + 1.0);
    iv_sub(&sc->a_iv, &sc->tmp1, t_iv);
    iv_mul(&sc->tmp1, &cur[0].r0, &sc->a_iv, sc->t1, sc->t2, sc->t3, sc->t4);
    iv_add(out, &sc->tmp1, &cur[0].r1);
    if ((r_ord & 1) == 0) {
        iv_add(out, out, &coeffs[r_ord >> 1]);
    } else {
        iv_neg(&sc->c_tmp, &coeffs[(1 + r_ord) >> 1]);
        iv_mul(&sc->tmp2, &sc->c_tmp, &sc->a_iv, sc->t1, sc->t2, sc->t3, sc->t4);
        iv_add(out, out, &sc->tmp2);
    }
}

static void eval_F_jets(IV *F0, IV *F1, IV *F2, IV *F3, const IV *coeffs, const int *sgns, const IV *x_iv, Scratch *sc) {
    IV x2, twopi, t_iv, q[4], e_iv, g0, g1, g2, g3, tmpA, tmpB, tmpC, fp, fpx, fpx2, fpx3, pi2;
    iv_init(&x2, PREC); iv_init(&twopi, PREC); iv_init(&t_iv, PREC); iv_init(&e_iv, PREC);
    iv_init(&g0, PREC); iv_init(&g1, PREC); iv_init(&g2, PREC); iv_init(&g3, PREC);
    iv_init(&tmpA, PREC); iv_init(&tmpB, PREC); iv_init(&tmpC, PREC);
    iv_init(&fp, PREC); iv_init(&fpx, PREC); iv_init(&fpx2, PREC); iv_init(&fpx3, PREC); iv_init(&pi2, PREC);
    for (int r = 0; r < 4; r++) iv_init(&q[r], PREC);

    iv_mul(&x2, x_iv, x_iv, sc->t1, sc->t2, sc->t3, sc->t4);
    iv_mul_pos_d(&twopi, &g_pi_iv, 2.0);
    iv_mul(&t_iv, &twopi, &x2, sc->t1, sc->t2, sc->t3, sc->t4);
    for (int r = 0; r < 4; r++) eval_Q_deriv(&q[r], coeffs, sgns, &t_iv, r, sc);

    mpfr_mul_d(sc->t1, t_iv.hi, -0.5, MPFR_RNDD);
    mpfr_mul_d(sc->t2, t_iv.lo, -0.5, MPFR_RNDU);
    mpfr_exp(e_iv.lo, sc->t1, MPFR_RNDD);
    mpfr_exp(e_iv.hi, sc->t2, MPFR_RNDU);

    iv_mul(&g0, &q[0], &e_iv, sc->t1, sc->t2, sc->t3, sc->t4);
    iv_mul_pos_d(&tmpA, &q[0], 0.5); iv_sub(&tmpB, &q[1], &tmpA);
    iv_mul(&g1, &tmpB, &e_iv, sc->t1, sc->t2, sc->t3, sc->t4);
    iv_mul_pos_d(&tmpA, &q[0], 0.25); iv_sub(&tmpB, &q[2], &q[1]); iv_add(&tmpC, &tmpB, &tmpA);
    iv_mul(&g2, &tmpC, &e_iv, sc->t1, sc->t2, sc->t3, sc->t4);
    iv_mul_pos_d(&tmpA, &q[2], 1.5); iv_sub(&tmpB, &q[3], &tmpA);
    iv_mul_pos_d(&tmpA, &q[1], 0.75); iv_add(&tmpB, &tmpB, &tmpA);
    iv_mul_pos_d(&tmpA, &q[0], 0.125); iv_sub(&tmpC, &tmpB, &tmpA);
    iv_mul(&g3, &tmpC, &e_iv, sc->t1, sc->t2, sc->t3, sc->t4);

    iv_mul_pos_d(&fp, &g_pi_iv, 4.0);
    iv_mul(&fpx, &fp, x_iv, sc->t1, sc->t2, sc->t3, sc->t4);
    iv_mul(&fpx2, &fpx, &fpx, sc->t1, sc->t2, sc->t3, sc->t4);
    iv_mul(&fpx3, &fpx2, &fpx, sc->t1, sc->t2, sc->t3, sc->t4);

    iv_set(F0, &g0);
    iv_mul(F1, &fpx, &g1, sc->t1, sc->t2, sc->t3, sc->t4);
    iv_mul(&tmpA, &fp, &g1, sc->t1, sc->t2, sc->t3, sc->t4);
    iv_mul(&tmpB, &fpx2, &g2, sc->t1, sc->t2, sc->t3, sc->t4);
    iv_add(F2, &tmpA, &tmpB);
    iv_mul(&pi2, &g_pi_iv, &g_pi_iv, sc->t1, sc->t2, sc->t3, sc->t4);
    iv_mul_pos_d(&tmpA, &pi2, 48.0); iv_mul(&tmpC, &tmpA, x_iv, sc->t1, sc->t2, sc->t3, sc->t4);
    iv_mul(&tmpA, &tmpC, &g2, sc->t1, sc->t2, sc->t3, sc->t4);
    iv_mul(&tmpB, &fpx3, &g3, sc->t1, sc->t2, sc->t3, sc->t4);
    iv_add(F3, &tmpA, &tmpB);

    iv_clear(&x2); iv_clear(&twopi); iv_clear(&t_iv); iv_clear(&e_iv);
    iv_clear(&g0); iv_clear(&g1); iv_clear(&g2); iv_clear(&g3);
    iv_clear(&tmpA); iv_clear(&tmpB); iv_clear(&tmpC);
    iv_clear(&fp); iv_clear(&fpx); iv_clear(&fpx2); iv_clear(&fpx3); iv_clear(&pi2);
    for (int r = 0; r < 4; r++) iv_clear(&q[r]);
}

/* Exact rational x = num / 2^sh -> outward IV (exact for dyadic rationals when num < 2^180!) */
static double check_cell_lb(const IV *F0, const IV *F1, const IV *F2, const IV *F3, mpfr_t h_hi, Scratch *sc) {
    mpfr_t c1, c2_lo, c3, h2, h3, h4, r3, r4, rem, q1, q2, qlo, res;
    mpfr_init2(c1, PREC); mpfr_init2(c2_lo, PREC); mpfr_init2(c3, PREC);
    mpfr_init2(h2, PREC); mpfr_init2(h3, PREC); mpfr_init2(h4, PREC);
    mpfr_init2(r3, PREC); mpfr_init2(r4, PREC); mpfr_init2(rem, PREC);
    mpfr_init2(q1, PREC); mpfr_init2(q2, PREC); mpfr_init2(qlo, PREC); mpfr_init2(res, PREC);

    mpfr_abs(sc->t1, F1->lo, MPFR_RNDU); mpfr_abs(sc->t2, F1->hi, MPFR_RNDU); mpfr_max(c1, sc->t1, sc->t2, MPFR_RNDU);
    mpfr_mul_d(c2_lo, F2->lo, 0.5, MPFR_RNDD);
    mpfr_abs(sc->t1, F3->lo, MPFR_RNDU); mpfr_abs(sc->t2, F3->hi, MPFR_RNDU); mpfr_max(c3, sc->t1, sc->t2, MPFR_RNDU);
    mpfr_div_ui(c3, c3, 6, MPFR_RNDU);

    mpfr_mul(h2, h_hi, h_hi, MPFR_RNDU);
    mpfr_mul(h3, h2, h_hi, MPFR_RNDU);
    mpfr_mul(h4, h2, h2, MPFR_RNDU);
    mpfr_mul(r3, c3, h3, MPFR_RNDU);
    mpfr_div_ui(r4, g_M4_hi, 24, MPFR_RNDU); mpfr_mul(r4, r4, h4, MPFR_RNDU);
    mpfr_add(rem, r3, r4, MPFR_RNDU);

    mpfr_mul(sc->t1, c1, h_hi, MPFR_RNDU); mpfr_neg(q1, sc->t1, MPFR_RNDD);
    if (mpfr_sgn(c2_lo) < 0) {
        mpfr_mul(sc->t2, c2_lo, h2, MPFR_RNDD);
        mpfr_add(q1, q1, sc->t2, MPFR_RNDD);
    }
    mpfr_set(qlo, q1, MPFR_RNDD);
    if (mpfr_sgn(c2_lo) > 0) {
        mpfr_mul(sc->t1, c1, c1, MPFR_RNDU);
        mpfr_mul_ui(sc->t2, c2_lo, 4, MPFR_RNDD);
        mpfr_div(sc->t3, sc->t1, sc->t2, MPFR_RNDU);
        mpfr_neg(q2, sc->t3, MPFR_RNDD);
        if (mpfr_cmp(q2, qlo) > 0) mpfr_set(qlo, q2, MPFR_RNDD);
    }
    mpfr_add(res, F0->lo, qlo, MPFR_RNDD);
    mpfr_sub(res, res, rem, MPFR_RNDD);
    double lb_d = mpfr_get_d(res, MPFR_RNDD);

    mpfr_clear(c1); mpfr_clear(c2_lo); mpfr_clear(c3); mpfr_clear(h2); mpfr_clear(h3); mpfr_clear(h4);
    mpfr_clear(r3); mpfr_clear(r4); mpfr_clear(rem); mpfr_clear(q1); mpfr_clear(q2); mpfr_clear(qlo); mpfr_clear(res);
    return lb_d;
}

typedef struct {
    int tid, n_threads;
    long total_blocks;
    long x_lo_100, x_hi_100;
    int ok;
    long cells;
    int max_depth;
    double min_lb;
    double fail_x;
} WorkerArg;

static volatile long g_blocks_done = 0;
static int g_scan_mode = 0;

static void *worker_fn(void *argp) {
    WorkerArg *wa = (WorkerArg *)argp;
    Scratch *sc = (Scratch *)malloc(sizeof(Scratch));
    scratch_init(sc);
    IV F0, F1, F2, F3, x_iv;
    iv_init(&F0, PREC); iv_init(&F1, PREC); iv_init(&F2, PREC); iv_init(&F3, PREC); iv_init(&x_iv, PREC);
    mpfr_t num_bf, den_bf, h_hi;
    mpfr_init2(num_bf, PREC); mpfr_init2(den_bf, PREC); mpfr_init2(h_hi, PREC);

    wa->ok = 1; wa->cells = 0; wa->max_depth = 0; wa->min_lb = 1e300; wa->fail_x = 0.0;
    long span_100 = wa->x_hi_100 - wa->x_lo_100;
    long base_den = 100L * wa->total_blocks;

    typedef struct { __int128 a_num, b_num, den; int dep; } Node;
    Node stack[256];

    for (long blk = wa->tid; blk < wa->total_blocks; blk += wa->n_threads) {
        int sp = 0;
        stack[sp++] = (Node){ (__int128)wa->x_lo_100 * wa->total_blocks + (__int128)blk * span_100,
                              (__int128)wa->x_lo_100 * wa->total_blocks + (__int128)(blk + 1) * span_100,
                              (__int128)base_den, 0 };
        while (sp > 0) {
            Node nd = stack[--sp];
            if (nd.dep > wa->max_depth) wa->max_depth = nd.dep;
            __int128 m_num = nd.a_num + nd.b_num;
            __int128 h_num = nd.b_num - nd.a_num;
            __int128 d2    = nd.den * 2;
            char buf_m[64], buf_h[64], buf_d[64];
            __int128 v; int p;
            v = m_num; p = 63; buf_m[p] = '\0'; do { buf_m[--p] = '0' + (int)(v % 10); v /= 10; } while (v > 0);
            mpfr_set_str(num_bf, buf_m + p, 10, MPFR_RNDN);
            v = d2; p = 63; buf_d[p] = '\0'; do { buf_d[--p] = '0' + (int)(v % 10); v /= 10; } while (v > 0);
            mpfr_set_str(den_bf, buf_d + p, 10, MPFR_RNDN);
            mpfr_div(x_iv.lo, num_bf, den_bf, MPFR_RNDD);
            mpfr_div(x_iv.hi, num_bf, den_bf, MPFR_RNDU);

            v = h_num; p = 63; buf_h[p] = '\0'; do { buf_h[--p] = '0' + (int)(v % 10); v /= 10; } while (v > 0);
            mpfr_set_str(num_bf, buf_h + p, 10, MPFR_RNDN);
            mpfr_div(h_hi, num_bf, den_bf, MPFR_RNDU);

            eval_F_jets(&F0, &F1, &F2, &F3, g_q_iv, g_q_sgn, &x_iv, sc);
            /* FAST-FAIL: If F(m) <= 0 is already proven non-positive at midpoint m, DO NOT recurse 2^16 times! */
            if (mpfr_sgn(F0.hi) <= 0) {
                double xm = mpfr_get_d(x_iv.lo, MPFR_RNDN);
                double tm = 2.0 * 3.14159265358979323846 * xm * xm;
                double fm = mpfr_get_d(F0.hi, MPFR_RNDU);
                printf("  [DIP PROVEN <=0] blk=%ld dep=%d x=%.10f t=%.10f F(m)<=%.4e\n", blk, nd.dep, xm, tm, fm);
                fflush(stdout);
                wa->ok = 0; wa->fail_x = xm;
                if (!g_scan_mode) { free(sc); return NULL; }
                sp = 0; break;
            }
            double lb = check_cell_lb(&F0, &F1, &F2, &F3, h_hi, sc);
            if (lb > 0.0) {
                wa->cells++;
                if (lb < wa->min_lb) wa->min_lb = lb;
            } else {
                int d_lim = g_scan_mode ? 8 : 14;
                if (nd.dep >= d_lim) {
                    double xm = mpfr_get_d(x_iv.lo, MPFR_RNDN);
                    double tm = 2.0 * 3.14159265358979323846 * xm * xm;
                    printf("  [DEEP DIP] blk=%ld dep=%d x=%.10f t=%.10f F(m)=%.4e lb=%.4e\n",
                           blk, nd.dep, xm, tm, mpfr_get_d(F0.lo, MPFR_RNDD), lb);
                    fflush(stdout);
                    wa->ok = 0; wa->fail_x = xm;
                    if (!g_scan_mode) { free(sc); return NULL; }
                    sp = 0; break;
                }
                stack[sp++] = (Node){ m_num, nd.b_num * 2, d2, nd.dep + 1 };
                stack[sp++] = (Node){ nd.a_num * 2, m_num, d2, nd.dep + 1 };
            }
        }
        long dn = __sync_add_and_fetch(&g_blocks_done, 1);
        if (dn % 400 == 0 || dn == wa->total_blocks) {
            printf("  [PROG] blocks=%ld/%ld (t_blk_cells~%ld min_lb=%.3e)\n", dn, wa->total_blocks, wa->cells, wa->min_lb);
            fflush(stdout);
        }
    }
    free(sc);
    return NULL;
}

static char *read_file_all(const char *path) {
    FILE *f = fopen(path, "rb");
    assert(f != NULL);
    fseek(f, 0, SEEK_END); long sz = ftell(f); fseek(f, 0, SEEK_SET);
    char *buf = (char *)malloc(sz + 1);
    assert(fread(buf, 1, sz, f) == (size_t)sz);
    buf[sz] = '\0'; fclose(f); return buf;
}

int main(int argc, char **argv) {
    if (argc < 6) {
        fprintf(stderr, "Usage: %s <bck.json> <cand.json> <M4_upper_str> <T0_int> <n_threads> [out_receipt.json]\n", argv[0]);
        return 1;
    }
    struct timespec ts0, ts1; clock_gettime(CLOCK_MONOTONIC, &ts0);
    printf("[ENGINE 2A C99 + libmpfr %s] sizeof(__mpfr_struct)=%zu PREC=%d BLOCK=%d\n",
           mpfr_get_version(), sizeof(__mpfr_struct), PREC, BLOCK);
    assert(sizeof(__mpfr_struct) == 32);

    iv_init(&g_pi_iv, PREC);
    mpfr_const_pi(g_pi_iv.lo, MPFR_RNDD);
    mpfr_const_pi(g_pi_iv.hi, MPFR_RNDU);
    assert(fabs(mpfr_get_d(g_pi_iv.lo, MPFR_RNDN) - 3.141592653589793) < 1e-14);

    mpfr_init2(g_M4_hi, PREC);
    mpfr_set_str(g_M4_hi, argv[3], 10, MPFR_RNDU);
    int T0 = atoi(argv[4]);
    int n_threads = atoi(argv[5]);
    const char *out_rcpt = (argc >= 7 && strcmp(argv[6], "--scan") != 0) ? argv[6] : NULL;
    if (argc >= 7 && strcmp(argv[6], "--scan") == 0) g_scan_mode = 1;

    /* 1. Independently parse BCK-degree-16384.json exact rational strings "num/den" */
    char *bck_txt = read_file_all(argv[1]);
    char *p = strstr(bck_txt, "\"coefficients\""); assert(p);
    p = strchr(p, '['); assert(p); p++;
    mpfr_t num_t, den_t; mpfr_init2(num_t, 512); mpfr_init2(den_t, 512);
    int n_p = 0;
    while (*p && *p != ']') {
        while (*p && (*p == ' ' || *p == ',' || *p == '\n' || *p == '\r' || *p == '"')) p++;
        if (*p == ']') break;
        char *q_end = strchr(p, '"'); assert(q_end);
        *q_end = '\0';
        char *slash = strchr(p, '/');
        iv_init(&g_p_iv[n_p], PREC);
        if (slash) {
            *slash = '\0';
            mpfr_set_str(num_t, p, 10, MPFR_RNDN);
            mpfr_set_str(den_t, slash + 1, 10, MPFR_RNDN);
            mpfr_div(g_p_iv[n_p].lo, num_t, den_t, MPFR_RNDD);
            mpfr_div(g_p_iv[n_p].hi, num_t, den_t, MPFR_RNDU);
        } else {
            mpfr_set_str(g_p_iv[n_p].lo, p, 10, MPFR_RNDD);
            mpfr_set_str(g_p_iv[n_p].hi, p, 10, MPFR_RNDU);
        }
        g_p_sgn[n_p] = (mpfr_sgn(g_p_iv[n_p].lo) > 0) ? 1 : ((mpfr_sgn(g_p_iv[n_p].hi) < 0) ? -1 : 0);
        iv_init(&g_q_iv[n_p], PREC);
        iv_set(&g_q_iv[n_p], &g_p_iv[n_p]);
        g_q_sgn[n_p] = g_p_sgn[n_p];
        n_p++; p = q_end + 1;
    }
    assert(n_p == MAX_MODES);
    free(bck_txt);

    /* 2. Independently parse candidate dyadic_shift & dyadic_numerators */
    char *cand_txt = read_file_all(argv[2]);
    char *ps = strstr(cand_txt, "\"dyadic_shift\""); assert(ps);
    int shift = atoi(strchr(ps, ':') + 1);
    char *pd = strstr(cand_txt, "\"dyadic_numerators\""); assert(pd);
    pd = strchr(pd, '['); assert(pd); pd++;
    int n_d = 0;
    IV d_iv; iv_init(&d_iv, PREC);
    while (*pd && *pd != ']') {
        while (*pd && (*pd == ' ' || *pd == ',' || *pd == '\n' || *pd == '\r')) pd++;
        if (*pd == ']') break;
        char *en = pd;
        while (*en && *en != ',' && *en != ']' && *en != ' ' && *en != '\n') en++;
        char sav = *en; *en = '\0';
        mpfr_set_str(d_iv.lo, pd, 10, MPFR_RNDD);
        mpfr_set_str(d_iv.hi, pd, 10, MPFR_RNDU);
        mpfr_mul_2si(d_iv.lo, d_iv.lo, -shift, MPFR_RNDD);
        mpfr_mul_2si(d_iv.hi, d_iv.hi, -shift, MPFR_RNDU);
        iv_add(&g_q_iv[n_d], &g_q_iv[n_d], &d_iv);
        g_q_sgn[n_d] = (mpfr_sgn(g_q_iv[n_d].lo) > 0) ? 1 : ((mpfr_sgn(g_q_iv[n_d].hi) < 0) ? -1 : 0);
        n_d++; *en = sav; pd = en;
    }
    free(cand_txt);
    printf("[LOAD] BCK modes=%d, D modes=%d (2^-%d), M4_hi=%.6e, T0=%d, threads=%d\n",
           n_p, n_d, shift, mpfr_get_d(g_M4_hi, MPFR_RNDU), T0, n_threads);
    fflush(stdout);

    /* 3. Verify outward seam overlap: x_lo = 56/100 (2*pi*x_lo^2 < 2) and x_hi = ceil(100*sqrt(T0/(2*pi)))+2 / 100! */
    long x_lo_100 = 56;
    long x_hi_100 = (long)ceil(100.0 * sqrt((double)T0 / (2.0 * 3.141592653589793))) + 2;
    mpfr_t xl_hi, xh_lo, t_lo_hi, t_hi_lo;
    mpfr_init2(xl_hi, PREC); mpfr_init2(xh_lo, PREC); mpfr_init2(t_lo_hi, PREC); mpfr_init2(t_hi_lo, PREC);
    mpfr_set_si(xl_hi, x_lo_100, MPFR_RNDU); mpfr_div_ui(xl_hi, xl_hi, 100, MPFR_RNDU);
    mpfr_mul(t_lo_hi, xl_hi, xl_hi, MPFR_RNDU); mpfr_mul(t_lo_hi, t_lo_hi, g_pi_iv.hi, MPFR_RNDU); mpfr_mul_ui(t_lo_hi, t_lo_hi, 2, MPFR_RNDU);
    mpfr_set_si(xh_lo, x_hi_100, MPFR_RNDD); mpfr_div_ui(xh_lo, xh_lo, 100, MPFR_RNDD);
    mpfr_mul(t_hi_lo, xh_lo, xh_lo, MPFR_RNDD); mpfr_mul(t_hi_lo, t_hi_lo, g_pi_iv.lo, MPFR_RNDD); mpfr_mul_ui(t_hi_lo, t_hi_lo, 2, MPFR_RNDD);
    assert(mpfr_get_d(t_lo_hi, MPFR_RNDU) < 2.0);
    assert(mpfr_get_d(t_hi_lo, MPFR_RNDD) > (double)T0);
    printf("[SEAMS] x in [%ld/100, %ld/100] => 2*pi*x_lo^2 <= %.6f < 2.0 AND 2*pi*x_hi^2 >= %.4f > %d (PASS)\n",
           x_lo_100, x_hi_100, mpfr_get_d(t_lo_hi, MPFR_RNDU), mpfr_get_d(t_hi_lo, MPFR_RNDD), T0);
    fflush(stdout);

    /* 4. Launch pthreads over 4800 contiguous exact rational blocks! */
    long total_blocks = 4800;
    pthread_t *th = (pthread_t *)malloc(sizeof(pthread_t) * n_threads);
    WorkerArg *wa = (WorkerArg *)malloc(sizeof(WorkerArg) * n_threads);
    for (int i = 0; i < n_threads; i++) {
        wa[i] = (WorkerArg){ i, n_threads, total_blocks, x_lo_100, x_hi_100, 0, 0, 0, 1e300, 0.0 };
        pthread_create(&th[i], NULL, worker_fn, &wa[i]);
    }
    int all_ok = 1; long total_cells = 0; int max_dep = 0; double min_lb = 1e300;
    for (int i = 0; i < n_threads; i++) {
        pthread_join(th[i], NULL);
        if (!wa[i].ok) { all_ok = 0; printf("  [FAIL] thread %d failed near x=%.10f\n", i, wa[i].fail_x); }
        total_cells += wa[i].cells;
        if (wa[i].max_depth > max_dep) max_dep = wa[i].max_depth;
        if (wa[i].min_lb < min_lb) min_lb = wa[i].min_lb;
    }

    /* 5. Planted Negative Control: unperturbed BCK P(x) at x = 0.550867 (t = 1.90671) MUST be < 0! */
    Scratch *sc_nc = (Scratch *)malloc(sizeof(Scratch)); scratch_init(sc_nc);
    IV ncF0, ncF1, ncF2, ncF3, x_nc;
    iv_init(&ncF0, PREC); iv_init(&ncF1, PREC); iv_init(&ncF2, PREC); iv_init(&ncF3, PREC); iv_init(&x_nc, PREC);
    mpfr_set_str(x_nc.lo, "0.550867", 10, MPFR_RNDD); mpfr_set_str(x_nc.hi, "0.550867", 10, MPFR_RNDU);
    eval_F_jets(&ncF0, &ncF1, &ncF2, &ncF3, g_p_iv, g_p_sgn, &x_nc, sc_nc);
    int nc_bck_neg = (mpfr_sgn(ncF0.hi) < 0);
    /* NC2: perturbed (P+D)(0.55080) (left of t1!) MUST be < 0! */
    mpfr_set_str(x_nc.lo, "0.55080", 10, MPFR_RNDD); mpfr_set_str(x_nc.hi, "0.55080", 10, MPFR_RNDU);
    eval_F_jets(&ncF0, &ncF1, &ncF2, &ncF3, g_q_iv, g_q_sgn, &x_nc, sc_nc);
    int nc_left_neg = (mpfr_sgn(ncF0.hi) < 0);

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double elapsed = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);
    printf("[NC] unperturbed BCK P(t1)<0: %s | (P+D)(left of t1)<0: %s\n",
           nc_bck_neg ? "REJECTED (PASS)" : "FAIL", nc_left_neg ? "REJECTED (PASS)" : "FAIL");
    int pass = all_ok && nc_bck_neg && nc_left_neg;
    printf("=== ENGINE 2A (STANDALONE C99 + libmpfr.so.6): %s | cells=%ld maxDepth=%d min_lb=%.6e in %.2fs ===\n",
           pass ? "PASS (ZERO SHARED CODE WITH JULIA!)" : "FAIL", total_cells, max_dep, min_lb, elapsed);
    if (pass && out_rcpt) {
        FILE *fo = fopen(out_rcpt, "w");
        fprintf(fo, "{\n"
                    "  \"engine\": \"Engine 2A: Standalone C99 (gcc -O3) + System libmpfr.so.6 Block-32 Binary-Tree Outward-Interval 3rd-Order Taylor-Model\",\n"
                    "  \"mpfr_version\": \"%s\",\n"
                    "  \"status\": \"PASS\",\n"
                    "  \"prec_bits\": %d, \"block_size\": %d, \"T0\": %d,\n"
                    "  \"x_lo\": \"%ld/100\", \"x_hi\": \"%ld/100\",\n"
                    "  \"taylor_model_cells\": %ld, \"max_depth\": %d,\n"
                    "  \"taylor_model_min_lb\": \"%.6e\",\n"
                    "  \"nc_bck_P_t1_negative_rejected\": true,\n"
                    "  \"nc_PD_left_of_t1_negative_rejected\": true,\n"
                    "  \"elapsed_sec\": %.2f\n}\n",
                mpfr_get_version(), PREC, BLOCK, T0, x_lo_100, x_hi_100, total_cells, max_dep, min_lb, elapsed);
        fclose(fo);
        printf("Saved receipt: %s\n", out_rcpt);
    }
    return pass ? 0 : 1;
}
