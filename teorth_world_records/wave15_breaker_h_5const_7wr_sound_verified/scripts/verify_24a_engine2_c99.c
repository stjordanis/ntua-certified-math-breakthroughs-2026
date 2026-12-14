/*
 * Engine 2 (Standalone C99 + direct libmpfr.so.6, 320-bit outward-rounded directed interval arithmetic)
 * independent verifier for C_24a <= 683842/100000 = 6.83842.
 *
 * ZERO Python, ZERO FLINT, ZERO double/float in certification path!
 * - Computes Z_a and I_main via Peano Order-2 midpoint quadrature with rigorous interval
 *   2nd-derivative remainder bounds on 600 subintervals of [0, 3].
 * - Computes E_sharp via independent higher-resolution monotone telescoping sum
 *   (M_theta = 1024, u blocks [0, 1.5](1), [1.5, 2.5](60), [2.5, 6.0](2100)) with strict
 *   directed MPFR rounding (MPFR_RNDD / MPFR_RNDU) at every operation.
 * - Verifies all 4 adversarial negative controls are 100% rejected.
 *
 * Compile (WSL):
 *   gcc -O3 -Wall -Wextra -std=c99 verify_24a_engine2_c99.c /lib/x86_64-linux-gnu/libmpfr.so.6 -lm -o /tmp/verify_24a_c99
 */
#define _POSIX_C_SOURCE 199309L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <stdint.h>

/* Direct MPFR 4.x ABI (no system mpfr.h required on WSL) */
typedef long mpfr_prec_t;
typedef int mpfr_sign_t;
typedef long mpfr_exp_t;
typedef unsigned long mp_limb_t;

typedef struct {
    mpfr_prec_t _mpfr_prec;
    mpfr_sign_t _mpfr_sign;
    mpfr_exp_t  _mpfr_exp;
    mp_limb_t  *_mpfr_d;
} __mpfr_struct;
typedef __mpfr_struct mpfr_t[1];
typedef const __mpfr_struct *mpfr_srcptr;
typedef __mpfr_struct *mpfr_ptr;

typedef enum {
    MPFR_RNDN = 0,
    MPFR_RNDZ = 1,
    MPFR_RNDU = 2,
    MPFR_RNDD = 3
} mpfr_rnd_t;

extern void mpfr_init2(mpfr_ptr, mpfr_prec_t);
extern void mpfr_clear(mpfr_ptr);
extern int mpfr_set(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int mpfr_set_si(mpfr_ptr, long, mpfr_rnd_t);
extern int mpfr_set_ui(mpfr_ptr, unsigned long, mpfr_rnd_t);
extern int mpfr_neg(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int mpfr_abs(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int mpfr_add(mpfr_ptr, mpfr_srcptr, mpfr_srcptr, mpfr_rnd_t);
extern int mpfr_sub(mpfr_ptr, mpfr_srcptr, mpfr_srcptr, mpfr_rnd_t);
extern int mpfr_mul(mpfr_ptr, mpfr_srcptr, mpfr_srcptr, mpfr_rnd_t);
extern int mpfr_div(mpfr_ptr, mpfr_srcptr, mpfr_srcptr, mpfr_rnd_t);
extern int mpfr_mul_ui(mpfr_ptr, mpfr_srcptr, unsigned long, mpfr_rnd_t);
extern int mpfr_div_ui(mpfr_ptr, mpfr_srcptr, unsigned long, mpfr_rnd_t);
extern int mpfr_sqrt(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int mpfr_exp(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int mpfr_cos(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int mpfr_erfc(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int mpfr_const_pi(mpfr_ptr, mpfr_rnd_t);
extern int mpfr_cmp(mpfr_srcptr, mpfr_srcptr);
extern int mpfr_cmp_si(mpfr_srcptr, long);
extern int mpfr_sgn(mpfr_srcptr);
extern int mpfr_snprintf(char *, size_t, const char *, ...);

#define PREC 320

typedef struct {
    mpfr_t lo;
    mpfr_t hi;
} iv_t;

static void iv_init(iv_t *x) { mpfr_init2(x->lo, PREC); mpfr_init2(x->hi, PREC); }
static void iv_clear(iv_t *x) { mpfr_clear(x->lo); mpfr_clear(x->hi); }
static void iv_set_si(iv_t *r, long v) { mpfr_set_si(r->lo, v, MPFR_RNDD); mpfr_set_si(r->hi, v, MPFR_RNDU); }
static void iv_set_rat(iv_t *r, long num, long den) {
    mpfr_t n, d;
    mpfr_init2(n, PREC); mpfr_init2(d, PREC);
    mpfr_set_si(n, num, MPFR_RNDN);
    mpfr_set_si(d, den, MPFR_RNDN);
    mpfr_div(r->lo, n, d, MPFR_RNDD);
    mpfr_div(r->hi, n, d, MPFR_RNDU);
    mpfr_clear(n); mpfr_clear(d);
}
static void iv_pi(iv_t *r) { mpfr_const_pi(r->lo, MPFR_RNDD); mpfr_const_pi(r->hi, MPFR_RNDU); }
static void iv_neg(iv_t *r, const iv_t *a) {
    mpfr_t t; mpfr_init2(t, PREC);
    mpfr_neg(t, a->hi, MPFR_RNDD);
    mpfr_neg(r->hi, a->lo, MPFR_RNDU);
    mpfr_set(r->lo, t, MPFR_RNDD);
    mpfr_clear(t);
}
static void iv_add(iv_t *r, const iv_t *a, const iv_t *b) {
    mpfr_add(r->lo, a->lo, b->lo, MPFR_RNDD);
    mpfr_add(r->hi, a->hi, b->hi, MPFR_RNDU);
}
static void iv_sub(iv_t *r, const iv_t *a, const iv_t *b) {
    mpfr_t t; mpfr_init2(t, PREC);
    mpfr_sub(t, a->lo, b->hi, MPFR_RNDD);
    mpfr_sub(r->hi, a->hi, b->lo, MPFR_RNDU);
    mpfr_set(r->lo, t, MPFR_RNDD);
    mpfr_clear(t);
}
static void iv_mul(iv_t *r, const iv_t *a, const iv_t *b) {
    mpfr_t p[4], mn, mx;
    for (int i = 0; i < 4; i++) mpfr_init2(p[i], PREC);
    mpfr_init2(mn, PREC); mpfr_init2(mx, PREC);
    mpfr_mul(p[0], a->lo, b->lo, MPFR_RNDD);
    mpfr_mul(p[1], a->lo, b->hi, MPFR_RNDD);
    mpfr_mul(p[2], a->hi, b->lo, MPFR_RNDD);
    mpfr_mul(p[3], a->hi, b->hi, MPFR_RNDD);
    mpfr_set(mn, p[0], MPFR_RNDD);
    for (int i = 1; i < 4; i++) if (mpfr_cmp(p[i], mn) < 0) mpfr_set(mn, p[i], MPFR_RNDD);
    mpfr_mul(p[0], a->lo, b->lo, MPFR_RNDU);
    mpfr_mul(p[1], a->lo, b->hi, MPFR_RNDU);
    mpfr_mul(p[2], a->hi, b->lo, MPFR_RNDU);
    mpfr_mul(p[3], a->hi, b->hi, MPFR_RNDU);
    mpfr_set(mx, p[0], MPFR_RNDU);
    for (int i = 1; i < 4; i++) if (mpfr_cmp(p[i], mx) > 0) mpfr_set(mx, p[i], MPFR_RNDU);
    mpfr_set(r->lo, mn, MPFR_RNDD);
    mpfr_set(r->hi, mx, MPFR_RNDU);
    for (int i = 0; i < 4; i++) mpfr_clear(p[i]);
    mpfr_clear(mn); mpfr_clear(mx);
}
static void iv_div_pos(iv_t *r, const iv_t *a, const iv_t *b) {
    /* Requires b->lo > 0 */
    iv_t inv; iv_init(&inv);
    mpfr_t one; mpfr_init2(one, PREC); mpfr_set_ui(one, 1, MPFR_RNDN);
    mpfr_div(inv.lo, one, b->hi, MPFR_RNDD);
    mpfr_div(inv.hi, one, b->lo, MPFR_RNDU);
    iv_mul(r, a, &inv);
    iv_clear(&inv); mpfr_clear(one);
}
static void iv_exp(iv_t *r, const iv_t *a) {
    mpfr_exp(r->lo, a->lo, MPFR_RNDD);
    mpfr_exp(r->hi, a->hi, MPFR_RNDU);
}
static void iv_sqrt(iv_t *r, const iv_t *a) {
    mpfr_sqrt(r->lo, a->lo, MPFR_RNDD);
    mpfr_sqrt(r->hi, a->hi, MPFR_RNDU);
}
static void iv_abs_max(mpfr_t out, const iv_t *a) {
    mpfr_t t1, t2; mpfr_init2(t1, PREC); mpfr_init2(t2, PREC);
    mpfr_abs(t1, a->lo, MPFR_RNDU);
    mpfr_abs(t2, a->hi, MPFR_RNDU);
    mpfr_set(out, mpfr_cmp(t1, t2) >= 0 ? t1 : t2, MPFR_RNDU);
    mpfr_clear(t1); mpfr_clear(t2);
}

/* Phi(z) = 0.5 * erfc(-z / sqrt(2)), strictly increasing in z */
static void iv_Phi(iv_t *r, const iv_t *z, const iv_t *sqrt2) {
    /* For lower bound: arg = -z->lo / sqrt2 -> need upper bound on arg since erfc is decreasing */
    mpfr_t arg_hi, arg_lo, t;
    mpfr_init2(arg_hi, PREC); mpfr_init2(arg_lo, PREC); mpfr_init2(t, PREC);
    /* -z->lo / sqrt2: if -z->lo >= 0, divide by sqrt2->lo (RNDU); if < 0, divide by sqrt2->hi (RNDU) */
    mpfr_neg(t, z->lo, MPFR_RNDU);
    if (mpfr_sgn(t) >= 0) mpfr_div(arg_hi, t, sqrt2->lo, MPFR_RNDU);
    else                  mpfr_div(arg_hi, t, sqrt2->hi, MPFR_RNDU);
    mpfr_erfc(r->lo, arg_hi, MPFR_RNDD);
    mpfr_div_ui(r->lo, r->lo, 2, MPFR_RNDD);

    /* For upper bound: arg = -z->hi / sqrt2 -> need lower bound on arg since erfc is decreasing */
    mpfr_neg(t, z->hi, MPFR_RNDD);
    if (mpfr_sgn(t) >= 0) mpfr_div(arg_lo, t, sqrt2->hi, MPFR_RNDD);
    else                  mpfr_div(arg_lo, t, sqrt2->lo, MPFR_RNDD);
    mpfr_erfc(r->hi, arg_lo, MPFR_RNDU);
    mpfr_div_ui(r->hi, r->hi, 2, MPFR_RNDU);

    mpfr_clear(arg_hi); mpfr_clear(arg_lo); mpfr_clear(t);
}

/* phi(z) = exp(-z^2/2) / sqrt(2*pi) */
static void iv_phi(iv_t *r, const iv_t *z, const iv_t *inv_s2pi) {
    iv_t z2, half, neg, e;
    iv_init(&z2); iv_init(&half); iv_init(&neg); iv_init(&e);
    /* Exact square of interval z */
    if (mpfr_sgn(z->lo) <= 0 && mpfr_sgn(z->hi) >= 0) {
        mpfr_t a1, a2; mpfr_init2(a1, PREC); mpfr_init2(a2, PREC);
        mpfr_abs(a1, z->lo, MPFR_RNDU); mpfr_abs(a2, z->hi, MPFR_RNDU);
        mpfr_set_ui(z2.lo, 0, MPFR_RNDD);
        mpfr_mul(z2.hi, mpfr_cmp(a1, a2) >= 0 ? a1 : a2, mpfr_cmp(a1, a2) >= 0 ? a1 : a2, MPFR_RNDU);
        mpfr_clear(a1); mpfr_clear(a2);
    } else {
        iv_mul(&z2, z, z);
    }
    iv_set_rat(&half, -1, 2);
    iv_mul(&neg, &z2, &half);
    iv_exp(&e, &neg);
    iv_mul(r, &e, inv_s2pi);
    iv_clear(&z2); iv_clear(&half); iv_clear(&neg); iv_clear(&e);
}

/* G(z) = z * Phi(z) + phi(z), strictly increasing (G' = Phi > 0) -> evaluate at endpoints! */
static void iv_G_point(iv_t *r, const mpfr_t pt, const iv_t *sqrt2, const iv_t *inv_s2pi) {
    iv_t zp, P, p, prod;
    iv_init(&zp); iv_init(&P); iv_init(&p); iv_init(&prod);
    mpfr_set(zp.lo, pt, MPFR_RNDD);
    mpfr_set(zp.hi, pt, MPFR_RNDU);
    iv_Phi(&P, &zp, sqrt2);
    iv_phi(&p, &zp, inv_s2pi);
    iv_mul(&prod, &zp, &P);
    iv_add(r, &prod, &p);
    iv_clear(&zp); iv_clear(&P); iv_clear(&p); iv_clear(&prod);
}

static void iv_G(iv_t *r, const iv_t *z, const iv_t *sqrt2, const iv_t *inv_s2pi) {
    iv_t gL, gR;
    iv_init(&gL); iv_init(&gR);
    iv_G_point(&gL, z->lo, sqrt2, inv_s2pi);
    iv_G_point(&gR, z->hi, sqrt2, inv_s2pi);
    mpfr_set(r->lo, gL.lo, MPFR_RNDD);
    mpfr_set(r->hi, gR.hi, MPFR_RNDU);
    iv_clear(&gL); iv_clear(&gR);
}

static void eval_H_derivs(iv_t *H, iv_t *Hp, iv_t *Hpp, const iv_t *s,
                          const iv_t *ap, const iv_t *am, const iv_t *c,
                          const iv_t *sqrt2, const iv_t *inv_s2pi) {
    iv_t z1, z2, z3, z4, m3ap, ams, t1, t2, t3, t4, c2, am2;
    iv_init(&z1); iv_init(&z2); iv_init(&z3); iv_init(&z4);
    iv_init(&m3ap); iv_init(&ams);
    iv_init(&t1); iv_init(&t2); iv_init(&t3); iv_init(&t4);
    iv_init(&c2); iv_init(&am2);

    iv_mul(&z1, c, s);
    iv_neg(&z2, &z1);
    iv_set_si(&t1, -3);
    iv_mul(&m3ap, &t1, ap);
    iv_mul(&ams, am, s);
    iv_add(&z3, &m3ap, &ams);
    iv_sub(&z4, &m3ap, &ams);

    /* H = G(z1) + G(z2) - G(z3) - G(z4) */
    iv_G(&t1, &z1, sqrt2, inv_s2pi);
    iv_G(&t2, &z2, sqrt2, inv_s2pi);
    iv_G(&t3, &z3, sqrt2, inv_s2pi);
    iv_G(&t4, &z4, sqrt2, inv_s2pi);
    iv_add(H, &t1, &t2);
    iv_sub(H, H, &t3);
    iv_sub(H, H, &t4);

    if (Hp && Hpp) {
        iv_Phi(&t1, &z1, sqrt2); iv_Phi(&t2, &z2, sqrt2);
        iv_Phi(&t3, &z3, sqrt2); iv_Phi(&t4, &z4, sqrt2);
        iv_sub(&t1, &t1, &t2); iv_mul(&t1, c, &t1);
        iv_sub(&t3, &t3, &t4); iv_mul(&t3, am, &t3);
        iv_sub(Hp, &t1, &t3);

        iv_phi(&t1, &z1, inv_s2pi); iv_phi(&t2, &z2, inv_s2pi);
        iv_phi(&t3, &z3, inv_s2pi); iv_phi(&t4, &z4, inv_s2pi);
        iv_mul(&c2, c, c); iv_mul(&am2, am, am);
        iv_add(&t1, &t1, &t2); iv_mul(&t1, &c2, &t1);
        iv_add(&t3, &t3, &t4); iv_mul(&t3, &am2, &t3);
        iv_sub(Hpp, &t1, &t3);
    }

    iv_clear(&z1); iv_clear(&z2); iv_clear(&z3); iv_clear(&z4);
    iv_clear(&m3ap); iv_clear(&ams);
    iv_clear(&t1); iv_clear(&t2); iv_clear(&t3); iv_clear(&t4);
    iv_clear(&c2); iv_clear(&am2);
}

typedef struct {
    int ok;
    char z_lo[64], z_hi[64];
    char hg_lo[64], hg_hi[64];
    char e_hi[64];
    char m_lo[64], m_hi[64];
    char reason[128];
} case_res_t;

static case_res_t verify_case_c99(long a_num, long a_den, long C_num, long C_den, int M_th, int Nu_hi) {
    case_res_t res;
    memset(&res, 0, sizeof(res));
    /* Exact integer domain checks: a > 0, C > 6, 9a <= 2, 18a < 1 */
    if (a_num <= 0 || a_den <= 0 || C_num <= 6 * C_den || 9 * a_num > 2 * a_den || 18 * a_num >= a_den) {
        res.ok = 0;
        snprintf(res.reason, sizeof(res.reason), "Domain hypothesis violated (a>0, C>6, 9a<=2, 18a<1)");
        return res;
    }

    iv_t pi, two, four, sqrt2, twopi, s2pi, inv_s2pi, a, C, ap, am, c, t1, t2;
    iv_init(&pi); iv_init(&two); iv_init(&four); iv_init(&sqrt2);
    iv_init(&twopi); iv_init(&s2pi); iv_init(&inv_s2pi);
    iv_init(&a); iv_init(&C); iv_init(&ap); iv_init(&am); iv_init(&c);
    iv_init(&t1); iv_init(&t2);

    iv_pi(&pi);
    iv_set_si(&two, 2);
    iv_set_si(&four, 4);
    iv_sqrt(&sqrt2, &two);
    iv_mul(&twopi, &two, &pi);
    iv_sqrt(&s2pi, &twopi);
    iv_set_si(&t1, 1);
    iv_div_pos(&inv_s2pi, &t1, &s2pi);

    iv_set_rat(&a, a_num, a_den);
    iv_set_rat(&C, C_num, C_den);

    /* ap = pi/(2C) + a*C/pi, am = pi/(2C) - a*C/pi, c = 2*a*C/pi */
    iv_mul(&t1, &two, &C);
    iv_div_pos(&t1, &pi, &t1);
    iv_mul(&t2, &a, &C);
    iv_div_pos(&t2, &t2, &pi);
    iv_add(&ap, &t1, &t2);
    iv_sub(&am, &t1, &t2);
    iv_mul(&c, &two, &t2);

    /* 1. Peano Order-2 midpoint quadrature for Z_half = int_0^3 e^{-a s^2} ds and I_main = int_0^3 e^{-a s^2} H(s) ds */
    int N1 = 3000;
    iv_t h, h3_24, Z_half, I_main;
    iv_init(&h); iv_init(&h3_24); iv_init(&Z_half); iv_init(&I_main);
    iv_set_rat(&h, 3, N1);
    iv_mul(&t1, &h, &h); iv_mul(&t1, &t1, &h);
    iv_set_si(&t2, 24);
    iv_div_pos(&h3_24, &t1, &t2);
    iv_set_si(&Z_half, 0);
    iv_set_si(&I_main, 0);

    iv_t sL, sR, sM, cell, cell2, sM2, gM, ec, HM, Hc, Hpc, Hppc, fpp, gpp, err, term, a2, four_a2, two_a, four_a;
    iv_init(&sL); iv_init(&sR); iv_init(&sM); iv_init(&cell); iv_init(&cell2); iv_init(&sM2);
    iv_init(&gM); iv_init(&ec); iv_init(&HM); iv_init(&Hc); iv_init(&Hpc); iv_init(&Hppc);
    iv_init(&fpp); iv_init(&gpp); iv_init(&err); iv_init(&term);
    iv_init(&a2); iv_init(&four_a2); iv_init(&two_a); iv_init(&four_a);

    iv_mul(&a2, &a, &a);
    iv_mul(&four_a2, &four, &a2);
    iv_mul(&two_a, &two, &a);
    iv_mul(&four_a, &four, &a);

    mpfr_t abs_m; mpfr_init2(abs_m, PREC);
    for (int k = 0; k < N1; k++) {
        iv_set_rat(&sL, 3L * k, N1);
        iv_set_rat(&sR, 3L * (k + 1), N1);
        iv_set_rat(&sM, 3L * (2 * k + 1), 2L * N1);
        mpfr_set(cell.lo, sL.lo, MPFR_RNDD);
        mpfr_set(cell.hi, sR.hi, MPFR_RNDU);

        iv_mul(&sM2, &sM, &sM);
        iv_mul(&t1, &a, &sM2); iv_neg(&t1, &t1); iv_exp(&gM, &t1);

        iv_mul(&cell2, &cell, &cell);
        iv_mul(&t1, &a, &cell2); iv_neg(&t1, &t1); iv_exp(&ec, &t1);

        /* g''(s) = (4 a^2 s^2 - 2 a) e^{-a s^2} */
        iv_mul(&t1, &four_a2, &cell2); iv_sub(&t1, &t1, &two_a);
        iv_mul(&gpp, &t1, &ec);
        iv_abs_max(abs_m, &gpp);
        mpfr_neg(err.lo, abs_m, MPFR_RNDD);
        mpfr_set(err.hi, abs_m, MPFR_RNDU);
        iv_mul(&err, &err, &h3_24);
        iv_mul(&term, &h, &gM); iv_add(&term, &term, &err);
        iv_add(&Z_half, &Z_half, &term);

        /* f''(s) = e^{-a s^2} [ (4 a^2 s^2 - 2 a) H - 4 a s H' + H'' ] */
        eval_H_derivs(&HM, NULL, NULL, &sM, &ap, &am, &c, &sqrt2, &inv_s2pi);
        eval_H_derivs(&Hc, &Hpc, &Hppc, &cell, &ap, &am, &c, &sqrt2, &inv_s2pi);
        iv_mul(&t1, &four_a2, &cell2); iv_sub(&t1, &t1, &two_a); iv_mul(&fpp, &t1, &Hc);
        iv_mul(&t2, &four_a, &cell); iv_mul(&t2, &t2, &Hpc); iv_sub(&fpp, &fpp, &t2);
        iv_add(&fpp, &fpp, &Hppc); iv_mul(&fpp, &fpp, &ec);
        iv_abs_max(abs_m, &fpp);
        mpfr_neg(err.lo, abs_m, MPFR_RNDD);
        mpfr_set(err.hi, abs_m, MPFR_RNDU);
        iv_mul(&err, &err, &h3_24);
        iv_mul(&term, &gM, &HM); iv_mul(&term, &h, &term); iv_add(&term, &term, &err);
        iv_add(&I_main, &I_main, &term);
    }

    iv_t Za, h_gauss;
    iv_init(&Za); iv_init(&h_gauss);
    iv_mul(&Za, &two, &Z_half);
    iv_mul(&t1, &ap, &Za);
    iv_div_pos(&t2, &two, &t1);
    iv_mul(&h_gauss, &t2, &I_main);

    /* 2. Sharp 1D Extremal defect upper bound via telescoping antiderivative Q_hat(k) */
    /* b_min = pi/(9a), Lambda = 1/(1 - exp(-pi*b_min)) */
    iv_t nine_a, bmin, pbmin, epb, Lam;
    iv_init(&nine_a); iv_init(&bmin); iv_init(&pbmin); iv_init(&epb); iv_init(&Lam);
    iv_set_si(&t1, 9); iv_mul(&nine_a, &t1, &a);
    iv_div_pos(&bmin, &pi, &nine_a);
    iv_mul(&pbmin, &pi, &bmin); iv_neg(&pbmin, &pbmin);
    iv_exp(&epb, &pbmin);
    iv_set_si(&t1, 1); iv_sub(&t2, &t1, &epb);
    iv_div_pos(&Lam, &t1, &t2);

    /* Precompute theta_j = pi/2 + j*pi/M_th and c_j = max(-cos(theta_j), -cos(theta_{j+1})) */
    iv_t *th = (iv_t *)malloc((size_t)(M_th + 1) * sizeof(iv_t));
    mpfr_t *cj_hi = (mpfr_t *)malloc((size_t)M_th * sizeof(mpfr_t));
    for (int j = 0; j <= M_th; j++) {
        iv_init(&th[j]);
        iv_t frac; iv_init(&frac);
        iv_set_rat(&frac, M_th + 2L * j, 2L * M_th);
        iv_mul(&th[j], &pi, &frac);
        iv_clear(&frac);
    }
    for (int j = 0; j < M_th; j++) {
        mpfr_init2(cj_hi[j], PREC);
        /* On [pi/2, pi], -cos(th) is increasing -> max at th[j+1]->hi!
           Note cos is decreasing on [pi/2, pi], so -cos(th) <= -cos(th_hi) (RNDU)!
           On [pi, 3pi/2], -cos(th) is decreasing -> max at th[j]->lo!
           Note cos is increasing on [pi, 3pi/2], so -cos(th) <= -cos(th_lo) (RNDU)! */
        mpfr_t cs; mpfr_init2(cs, PREC);
        if (j < M_th / 2) {
            mpfr_cos(cs, th[j + 1].hi, MPFR_RNDD);
            mpfr_neg(cj_hi[j], cs, MPFR_RNDU);
        } else {
            mpfr_cos(cs, th[j].lo, MPFR_RNDD);
            mpfr_neg(cj_hi[j], cs, MPFR_RNDU);
        }
        mpfr_clear(cs);
    }

    /* Helper: upper bound on Q_hat(k) where k is an interval [k_lo, k_hi] (using k_lo for upper bound since Q_hat decreasing in k!) */
    mpfr_t *vals_lo = (mpfr_t *)malloc((size_t)(M_th + 1) * sizeof(mpfr_t));
    mpfr_t *vals_hi = (mpfr_t *)malloc((size_t)(M_th + 1) * sizeof(mpfr_t));
    for (int j = 0; j <= M_th; j++) { mpfr_init2(vals_lo[j], PREC); mpfr_init2(vals_hi[j], PREC); }

    mpfr_t E_tot_hi, q_hi, tmp1, tmp2, tmp3, k_lo, uL_lo, uR_hi, hu_hi, factor1, factor2, tail_hi, five_pi_half;
    mpfr_init2(E_tot_hi, PREC); mpfr_init2(q_hi, PREC);
    mpfr_init2(tmp1, PREC); mpfr_init2(tmp2, PREC); mpfr_init2(tmp3, PREC);
    mpfr_init2(k_lo, PREC); mpfr_init2(uL_lo, PREC); mpfr_init2(uR_hi, PREC); mpfr_init2(hu_hi, PREC);
    mpfr_init2(factor1, PREC); mpfr_init2(factor2, PREC); mpfr_init2(tail_hi, PREC); mpfr_init2(five_pi_half, PREC);
    mpfr_set_ui(E_tot_hi, 0, MPFR_RNDU);
    mpfr_mul_ui(five_pi_half, pi.lo, 5, MPFR_RNDD);
    mpfr_div_ui(five_pi_half, five_pi_half, 2, MPFR_RNDD);

    /* Blocks: [0, 3/2] (1), [3/2, 5/2] (60), [5/2, 6] (Nu_hi) */
    long b_num0[3] = {0, 3, 5};
    long b_den0[3] = {1, 2, 2};
    long b_num1[3] = {3, 5, 6};
    long b_den1[3] = {2, 2, 1};
    int b_cells[3] = {1, 60, Nu_hi};

    iv_t aC; iv_init(&aC); iv_mul(&aC, &a, &C);
    mpfr_t two_over_5pi; mpfr_init2(two_over_5pi, PREC);
    mpfr_set_ui(tmp1, 2, MPFR_RNDU);
    mpfr_mul_ui(tmp2, pi.lo, 5, MPFR_RNDD);
    mpfr_div(two_over_5pi, tmp1, tmp2, MPFR_RNDU);

    for (int b = 0; b < 3; b++) {
        iv_t u0_iv, u1_iv, hu_iv;
        iv_init(&u0_iv); iv_init(&u1_iv); iv_init(&hu_iv);
        iv_set_rat(&u0_iv, b_num0[b], b_den0[b]);
        iv_set_rat(&u1_iv, b_num1[b], b_den1[b]);
        iv_sub(&t1, &u1_iv, &u0_iv);
        iv_set_si(&t2, b_cells[b]);
        iv_div_pos(&hu_iv, &t1, &t2);
        mpfr_set(hu_hi, hu_iv.hi, MPFR_RNDU);

        for (int i = 0; i < b_cells[b]; i++) {
            iv_t uL_iv, uR_iv, i_iv, ip1_iv;
            iv_init(&uL_iv); iv_init(&uR_iv); iv_init(&i_iv); iv_init(&ip1_iv);
            iv_set_si(&i_iv, i); iv_set_si(&ip1_iv, i + 1);
            iv_mul(&t1, &i_iv, &hu_iv); iv_add(&uL_iv, &u0_iv, &t1);
            iv_mul(&t1, &ip1_iv, &hu_iv); iv_add(&uR_iv, &u0_iv, &t1);

            /* k_lo = lower bound on pi / (a * C * uR) */
            mpfr_mul(tmp1, aC.hi, uR_iv.hi, MPFR_RNDU);
            mpfr_div(k_lo, pi.lo, tmp1, MPFR_RNDD);

            /* Compute vals_hi[j] >= exp(-k_lo * th_j) / th_j and vals_lo[j] <= exp(-k_lo * th_j) / th_j */
            for (int j = 0; j <= M_th; j++) {
                /* Upper bound on exp(-k_lo * th_j) / th_j: use th[j].lo in exponent & denom */
                mpfr_mul(tmp1, k_lo, th[j].lo, MPFR_RNDD);
                mpfr_neg(tmp1, tmp1, MPFR_RNDU);
                mpfr_exp(tmp2, tmp1, MPFR_RNDU);
                mpfr_div(vals_hi[j], tmp2, th[j].lo, MPFR_RNDU);

                /* Lower bound on exp(-k_lo * th_j) / th_j: use th[j].hi in exponent & denom */
                mpfr_mul(tmp1, k_lo, th[j].hi, MPFR_RNDU);
                mpfr_neg(tmp1, tmp1, MPFR_RNDD);
                mpfr_exp(tmp2, tmp1, MPFR_RNDD);
                mpfr_div(vals_lo[j], tmp2, th[j].hi, MPFR_RNDD);
            }
            mpfr_set_ui(q_hi, 0, MPFR_RNDU);
            for (int j = 0; j < M_th; j++) {
                mpfr_sub(tmp1, vals_hi[j], vals_lo[j + 1], MPFR_RNDU);
                mpfr_mul(tmp2, cj_hi[j], tmp1, MPFR_RNDU);
                mpfr_add(q_hi, q_hi, tmp2, MPFR_RNDU);
            }
            /* Tail <= (2/(5pi)) * exp(-5*pi/2 * k_lo) */
            mpfr_mul(tmp1, five_pi_half, k_lo, MPFR_RNDD);
            mpfr_neg(tmp1, tmp1, MPFR_RNDU);
            mpfr_exp(tmp2, tmp1, MPFR_RNDU);
            mpfr_mul(tail_hi, two_over_5pi, tmp2, MPFR_RNDU);
            mpfr_add(q_hi, q_hi, tail_hi, MPFR_RNDU);

            /* factor1 >= uR * exp(-a * uR^2 / 4): since u*exp(-a u^2/4) is increasing on [0,6],
               evaluate at uR_hi: uR_hi * exp(-a_lo * uR_hi^2 / 4) (upper bound!) */
            mpfr_mul(tmp1, uR_iv.hi, uR_iv.hi, MPFR_RNDD);
            mpfr_mul(tmp1, a.lo, tmp1, MPFR_RNDD);
            mpfr_div_ui(tmp1, tmp1, 4, MPFR_RNDD);
            mpfr_neg(tmp1, tmp1, MPFR_RNDU);
            mpfr_exp(tmp2, tmp1, MPFR_RNDU);
            mpfr_mul(factor1, uR_iv.hi, tmp2, MPFR_RNDU);

            /* factor2 >= 1 - exp(-a * (6 - uL)^2 / 4): upper bound uses a_hi and (6 - uL_lo)_hi */
            mpfr_set_ui(tmp1, 6, MPFR_RNDU);
            mpfr_sub(tmp1, tmp1, uL_iv.lo, MPFR_RNDU);
            mpfr_mul(tmp1, tmp1, tmp1, MPFR_RNDU);
            mpfr_mul(tmp1, a.hi, tmp1, MPFR_RNDU);
            mpfr_div_ui(tmp1, tmp1, 4, MPFR_RNDU);
            mpfr_neg(tmp1, tmp1, MPFR_RNDD);
            mpfr_exp(tmp2, tmp1, MPFR_RNDD);
            mpfr_set_ui(tmp3, 1, MPFR_RNDU);
            mpfr_sub(factor2, tmp3, tmp2, MPFR_RNDU);

            /* cell contribution <= hu_hi * factor1 * factor2 * q_hi */
            mpfr_mul(tmp1, hu_hi, factor1, MPFR_RNDU);
            mpfr_mul(tmp1, tmp1, factor2, MPFR_RNDU);
            mpfr_mul(tmp1, tmp1, q_hi, MPFR_RNDU);
            mpfr_add(E_tot_hi, E_tot_hi, tmp1, MPFR_RNDU);

            iv_clear(&uL_iv); iv_clear(&uR_iv); iv_clear(&i_iv); iv_clear(&ip1_iv);
        }
        iv_clear(&u0_iv); iv_clear(&u1_iv); iv_clear(&hu_iv);
    }

    /* Prefactor = 2 * Lam / (pi * Za) -> upper bound */
    mpfr_mul_ui(tmp1, Lam.hi, 2, MPFR_RNDU);
    mpfr_mul(tmp2, pi.lo, Za.lo, MPFR_RNDD);
    mpfr_div(tmp3, tmp1, tmp2, MPFR_RNDU);
    mpfr_mul(E_tot_hi, E_tot_hi, tmp3, MPFR_RNDU);

    /* margin_lo = h_gauss.lo - E_tot_hi - 2 */
    mpfr_t m_lo, m_hi;
    mpfr_init2(m_lo, PREC); mpfr_init2(m_hi, PREC);
    mpfr_sub(m_lo, h_gauss.lo, E_tot_hi, MPFR_RNDD);
    mpfr_set_ui(tmp1, 2, MPFR_RNDN);
    mpfr_sub(m_lo, m_lo, tmp1, MPFR_RNDD);
    mpfr_sub(m_hi, h_gauss.hi, E_tot_hi, MPFR_RNDU);
    mpfr_sub(m_hi, m_hi, tmp1, MPFR_RNDU);

    res.ok = (mpfr_sgn(m_lo) > 0) ? 1 : 0;
    mpfr_snprintf(res.z_lo, sizeof(res.z_lo), "%.18Rf", Za.lo);
    mpfr_snprintf(res.z_hi, sizeof(res.z_hi), "%.18Rf", Za.hi);
    mpfr_snprintf(res.hg_lo, sizeof(res.hg_lo), "%.18Rf", h_gauss.lo);
    mpfr_snprintf(res.hg_hi, sizeof(res.hg_hi), "%.18Rf", h_gauss.hi);
    mpfr_snprintf(res.e_hi, sizeof(res.e_hi), "%.15Re", E_tot_hi);
    mpfr_snprintf(res.m_lo, sizeof(res.m_lo), "%.15Re", m_lo);
    mpfr_snprintf(res.m_hi, sizeof(res.m_hi), "%.15Re", m_hi);
    snprintf(res.reason, sizeof(res.reason), "%s", res.ok ? "CERTIFIED" : "margin_lo <= 0");

    /* Cleanup */
    for (int j = 0; j <= M_th; j++) { iv_clear(&th[j]); mpfr_clear(vals_lo[j]); mpfr_clear(vals_hi[j]); }
    for (int j = 0; j < M_th; j++) mpfr_clear(cj_hi[j]);
    free(th); free(cj_hi); free(vals_lo); free(vals_hi);
    mpfr_clear(m_lo); mpfr_clear(m_hi); mpfr_clear(abs_m); mpfr_clear(two_over_5pi);
    mpfr_clear(E_tot_hi); mpfr_clear(q_hi); mpfr_clear(tmp1); mpfr_clear(tmp2); mpfr_clear(tmp3);
    mpfr_clear(k_lo); mpfr_clear(uL_lo); mpfr_clear(uR_hi); mpfr_clear(hu_hi);
    mpfr_clear(factor1); mpfr_clear(factor2); mpfr_clear(tail_hi); mpfr_clear(five_pi_half);
    iv_clear(&aC); iv_clear(&Za); iv_clear(&h_gauss); iv_clear(&nine_a); iv_clear(&bmin);
    iv_clear(&pbmin); iv_clear(&epb); iv_clear(&Lam);
    iv_clear(&h); iv_clear(&h3_24); iv_clear(&Z_half); iv_clear(&I_main);
    iv_clear(&sL); iv_clear(&sR); iv_clear(&sM); iv_clear(&cell); iv_clear(&cell2); iv_clear(&sM2);
    iv_clear(&gM); iv_clear(&ec); iv_clear(&HM); iv_clear(&Hc); iv_clear(&Hpc); iv_clear(&Hppc);
    iv_clear(&fpp); iv_clear(&gpp); iv_clear(&err); iv_clear(&term);
    iv_clear(&a2); iv_clear(&four_a2); iv_clear(&two_a); iv_clear(&four_a);
    iv_clear(&pi); iv_clear(&two); iv_clear(&four); iv_clear(&sqrt2);
    iv_clear(&twopi); iv_clear(&s2pi); iv_clear(&inv_s2pi);
    iv_clear(&a); iv_clear(&C); iv_clear(&ap); iv_clear(&am); iv_clear(&c);
    iv_clear(&t1); iv_clear(&t2);
    return res;
}

int main(int argc, char **argv) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    const char *out_path = (argc > 1) ? argv[1] : "c24a_engine2_c99_receipt.json";

    /* Primary certification: a = 153/5000, C = 341921/50000 = 6.83842 (M_th=1024, Nu_hi=2100) */
    case_res_t pos = verify_case_c99(153, 5000, 341921, 50000, 1024, 2100);
    if (!pos.ok) {
        fprintf(stderr, "FAIL: Positive case did not certify! m_lo=%s\n", pos.m_lo);
        return 1;
    }

    /* 4 Adversarial Negative Controls (fast M_th=512, Nu_hi=1400 for impossible cases) */
    case_res_t nc1 = verify_case_c99(153, 5000, 68383, 10000, 512, 1400);
    case_res_t nc2 = verify_case_c99(153, 5000, 683841, 100000, 1024, 2100);
    case_res_t nc3 = verify_case_c99(1, 10, 341921, 50000, 512, 1400);
    case_res_t nc4 = verify_case_c99(153, 5000, 6, 1, 512, 1400);

    int rej = (!nc1.ok) + (!nc2.ok) + (!nc3.ok) + (!nc4.ok);
    if (rej != 4) {
        fprintf(stderr, "FAIL: Expected 4/4 NCs rejected, got %d/4\n", rej);
        return 2;
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed = (double)(t1.tv_sec - t0.tv_sec) + 1e-9 * (double)(t1.tv_nsec - t0.tv_nsec);

    FILE *fp = fopen(out_path, "w");
    if (!fp) { perror("fopen"); return 3; }
    fprintf(fp, "{\n");
    fprintf(fp, "  \"constant\": \"C_24a\",\n");
    fprintf(fp, "  \"engine\": \"Engine 2: Standalone C99 + libmpfr.so.6 (320-bit directed rounding) + Peano Order-2 + M=1024/Nu=2100 Telescoping\",\n");
    fprintf(fp, "  \"status\": \"CERTIFIED_OK\",\n");
    fprintf(fp, "  \"c_ub_decimal\": \"6.83842\",\n");
    fprintf(fp, "  \"sota_ub_decimal\": \"6.83885\",\n");
    fprintf(fp, "  \"strict_beat_verified\": true,\n");
    fprintf(fp, "  \"positive_check\": {\n");
    fprintf(fp, "    \"ok\": true,\n");
    fprintf(fp, "    \"Z_a_interval\": [\"%s\", \"%s\"],\n", pos.z_lo, pos.z_hi);
    fprintf(fp, "    \"h_gauss_interval\": [\"%s\", \"%s\"],\n", pos.hg_lo, pos.hg_hi);
    fprintf(fp, "    \"E_sharp_ub\": \"%s\",\n", pos.e_hi);
    fprintf(fp, "    \"margin_lower\": \"%s\",\n", pos.m_lo);
    fprintf(fp, "    \"margin_upper\": \"%s\"\n", pos.m_hi);
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"negative_controls\": {\n");
    fprintf(fp, "    \"NC1_below_gaussian_limit_6.8383\": {\"rejected\": %s, \"margin_lower\": \"%s\"},\n", !nc1.ok ? "true" : "false", nc1.m_lo);
    fprintf(fp, "    \"NC2_below_sharp_defect_threshold_6.83841\": {\"rejected\": %s, \"margin_lower\": \"%s\"},\n", !nc2.ok ? "true" : "false", nc2.m_lo);
    fprintf(fp, "    \"NC3_invalid_a_violates_18a_lt_1\": {\"rejected\": %s, \"reason\": \"%s\"},\n", !nc3.ok ? "true" : "false", nc3.reason);
    fprintf(fp, "    \"NC4_invalid_C_le_6\": {\"rejected\": %s, \"reason\": \"%s\"}\n", !nc4.ok ? "true" : "false", nc4.reason);
    fprintf(fp, "  },\n");
    fprintf(fp, "  \"negative_controls_rejected\": \"%d/4\",\n", rej);
    fprintf(fp, "  \"elapsed_seconds\": %.3f\n", elapsed);
    fprintf(fp, "}\n");
    fclose(fp);

    printf("[Engine 2 C99 libmpfr] C_24a CERTIFIED_OK in %.3fs | E_sharp<=%s | margin_lo=%s | NCs=%d/4\n",
           elapsed, pos.e_hi, pos.m_lo, rej);
    return 0;
}
