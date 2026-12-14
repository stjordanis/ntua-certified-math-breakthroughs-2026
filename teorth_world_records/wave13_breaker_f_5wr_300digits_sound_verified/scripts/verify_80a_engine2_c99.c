/*
 * C_{80a} (Zero-margin Ising Perceptron Capacity Threshold)
 * Independent Zero-Float Verifier — Engine 2:
 *   Standalone C99 + GNU libmpfr 4.2.1 + GMP + pthreads
 *   Order-32 Real Directed-Rounding Outward-Interval Taylor-Series Quadrature
 *   using exact 1-line Riccati ODE r' = -u r (u z + r) and tanh ODE T' = sigma (1 - T^2).
 *
 * ZERO shared code with Engine 1 (python-flint). ZERO float64. ZERO complex quadrature.
 * Every cell [c - h, c + h] on [-L, L] uses exact Lagrange Taylor remainder
 * int_{-h}^{h} f(c + t) dt in sum_{m=0}^{K/2-1} a_{2m} * 2 h^{2m+1}/(2m+1) + U_K * 2 h^{K+1}/(K+1)
 * with K = 32 (even => t^32 >= 0 everywhere on [-h, h]), plus exact Mills-ratio tails on |z| >= L.
 *
 * Compile in WSL:
 *   gcc -O3 -Wall verify_80a_engine2_c99.c -lmpfr -lgmp -lm -lpthread -o verify_80a_engine2_c99
 */
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <pthread.h>
#include <time.h>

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
extern int    mpfr_div(mpfr_ptr, mpfr_srcptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_div_ui(mpfr_ptr, mpfr_srcptr, unsigned long, mpfr_rnd_t);
extern int    mpfr_ui_div(mpfr_ptr, unsigned long, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_min(mpfr_ptr, mpfr_srcptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_max(mpfr_ptr, mpfr_srcptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_sqrt(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_exp(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_log(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_tanh(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_erfc(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_const_pi(mpfr_ptr, mpfr_rnd_t);
extern int    mpfr_const_log2(mpfr_ptr, mpfr_rnd_t);
extern int    mpfr_sgn(mpfr_srcptr);
extern double mpfr_get_d(mpfr_srcptr, mpfr_rnd_t);
extern const char *mpfr_get_version(void);

#define PREC 320
#define KORD 32
#define NTHREADS 8

typedef struct {
    mpfr_t lo, hi;
} iv_t;

static void iv_init(iv_t *x) {
    mpfr_init2(x->lo, PREC);
    mpfr_init2(x->hi, PREC);
}
static void iv_clear(iv_t *x) {
    mpfr_clear(x->lo);
    mpfr_clear(x->hi);
}
static void iv_set(iv_t *r, const iv_t *a) {
    mpfr_set(r->lo, a->lo, MPFR_RNDD);
    mpfr_set(r->hi, a->hi, MPFR_RNDU);
}
static void iv_set_si(iv_t *r, long v) {
    mpfr_set_si(r->lo, v, MPFR_RNDD);
    mpfr_set_si(r->hi, v, MPFR_RNDU);
}
static void iv_set_q_str(iv_t *r, const char *num_s, const char *den_s) {
    /* Outward-rounded rational num/den in 512-bit intermediate then rounded outward to PREC */
    mpfr_t nlo, nhi, dlo, dhi;
    mpfr_init2(nlo, 512); mpfr_init2(nhi, 512);
    mpfr_init2(dlo, 512); mpfr_init2(dhi, 512);
    mpfr_set_str(nlo, num_s, 10, MPFR_RNDD);
    mpfr_set_str(nhi, num_s, 10, MPFR_RNDU);
    mpfr_set_str(dlo, den_s, 10, MPFR_RNDD);
    mpfr_set_str(dhi, den_s, 10, MPFR_RNDU);
    /* Assumes den > 0 and num >= 0 */
    mpfr_div(r->lo, nlo, dhi, MPFR_RNDD);
    mpfr_div(r->hi, nhi, dlo, MPFR_RNDU);
    mpfr_clear(nlo); mpfr_clear(nhi); mpfr_clear(dlo); mpfr_clear(dhi);
}
static void iv_set_si_frac(iv_t *r, long num, long den) {
    mpfr_t n, d;
    mpfr_init2(n, PREC); mpfr_init2(d, PREC);
    mpfr_set_si(n, num, MPFR_RNDN);
    mpfr_set_si(d, den, MPFR_RNDN);
    mpfr_div(r->lo, n, d, MPFR_RNDD);
    mpfr_div(r->hi, n, d, MPFR_RNDU);
    mpfr_clear(n); mpfr_clear(d);
}
static void iv_add(iv_t *r, const iv_t *a, const iv_t *b) {
    mpfr_add(r->lo, a->lo, b->lo, MPFR_RNDD);
    mpfr_add(r->hi, a->hi, b->hi, MPFR_RNDU);
}
static void iv_sub(iv_t *r, const iv_t *a, const iv_t *b) {
    mpfr_t tlo, thi;
    mpfr_init2(tlo, PREC); mpfr_init2(thi, PREC);
    mpfr_sub(tlo, a->lo, b->hi, MPFR_RNDD);
    mpfr_sub(thi, a->hi, b->lo, MPFR_RNDU);
    mpfr_set(r->lo, tlo, MPFR_RNDD);
    mpfr_set(r->hi, thi, MPFR_RNDU);
    mpfr_clear(tlo); mpfr_clear(thi);
}
static void iv_neg(iv_t *r, const iv_t *a) {
    mpfr_t tlo, thi;
    mpfr_init2(tlo, PREC); mpfr_init2(thi, PREC);
    mpfr_neg(tlo, a->hi, MPFR_RNDD);
    mpfr_neg(thi, a->lo, MPFR_RNDU);
    mpfr_set(r->lo, tlo, MPFR_RNDD);
    mpfr_set(r->hi, thi, MPFR_RNDU);
    mpfr_clear(tlo); mpfr_clear(thi);
}
static void iv_mul(iv_t *r, const iv_t *a, const iv_t *b) {
    mpfr_t p[4], mn, mx;
    for (int i = 0; i < 4; i++) mpfr_init2(p[i], PREC);
    mpfr_init2(mn, PREC); mpfr_init2(mx, PREC);
    /* Lower bounds */
    mpfr_mul(p[0], a->lo, b->lo, MPFR_RNDD);
    mpfr_mul(p[1], a->lo, b->hi, MPFR_RNDD);
    mpfr_mul(p[2], a->hi, b->lo, MPFR_RNDD);
    mpfr_mul(p[3], a->hi, b->hi, MPFR_RNDD);
    mpfr_min(mn, p[0], p[1], MPFR_RNDD);
    mpfr_min(mn, mn, p[2], MPFR_RNDD);
    mpfr_min(mn, mn, p[3], MPFR_RNDD);
    /* Upper bounds */
    mpfr_mul(p[0], a->lo, b->lo, MPFR_RNDU);
    mpfr_mul(p[1], a->lo, b->hi, MPFR_RNDU);
    mpfr_mul(p[2], a->hi, b->lo, MPFR_RNDU);
    mpfr_mul(p[3], a->hi, b->hi, MPFR_RNDU);
    mpfr_max(mx, p[0], p[1], MPFR_RNDU);
    mpfr_max(mx, mx, p[2], MPFR_RNDU);
    mpfr_max(mx, mx, p[3], MPFR_RNDU);
    mpfr_set(r->lo, mn, MPFR_RNDD);
    mpfr_set(r->hi, mx, MPFR_RNDU);
    for (int i = 0; i < 4; i++) mpfr_clear(p[i]);
    mpfr_clear(mn); mpfr_clear(mx);
}
static void iv_div(iv_t *r, const iv_t *a, const iv_t *b) {
    if (mpfr_sgn(b->lo) <= 0 && mpfr_sgn(b->hi) >= 0) {
        fprintf(stderr, "FATAL: interval division by zero!\n");
        exit(2);
    }
    iv_t invb;
    iv_init(&invb);
    mpfr_ui_div(invb.lo, 1, b->hi, MPFR_RNDD);
    mpfr_ui_div(invb.hi, 1, b->lo, MPFR_RNDU);
    iv_mul(r, a, &invb);
    iv_clear(&invb);
}
static void iv_div_ui(iv_t *r, const iv_t *a, unsigned long d) {
    mpfr_div_ui(r->lo, a->lo, d, MPFR_RNDD);
    mpfr_div_ui(r->hi, a->hi, d, MPFR_RNDU);
}
static void iv_mul_ui(iv_t *r, const iv_t *a, unsigned long m) {
    mpfr_mul_ui(r->lo, a->lo, m, MPFR_RNDD);
    mpfr_mul_ui(r->hi, a->hi, m, MPFR_RNDU);
}
static void iv_sqrt(iv_t *r, const iv_t *a) {
    mpfr_sqrt(r->lo, a->lo, MPFR_RNDD);
    mpfr_sqrt(r->hi, a->hi, MPFR_RNDU);
}
static void iv_exp(iv_t *r, const iv_t *a) {
    mpfr_exp(r->lo, a->lo, MPFR_RNDD);
    mpfr_exp(r->hi, a->hi, MPFR_RNDU);
}
static void iv_log(iv_t *r, const iv_t *a) {
    mpfr_log(r->lo, a->lo, MPFR_RNDD);
    mpfr_log(r->hi, a->hi, MPFR_RNDU);
}
static void iv_tanh(iv_t *r, const iv_t *a) {
    mpfr_tanh(r->lo, a->lo, MPFR_RNDD);
    mpfr_tanh(r->hi, a->hi, MPFR_RNDU);
}

/* Exact interval constants */
static iv_t IV_PI, IV_INV_S2PI, IV_INV_S2, IV_HALF, IV_LOG2;

static void init_globals(void) {
    iv_init(&IV_PI); iv_init(&IV_INV_S2PI); iv_init(&IV_INV_S2);
    iv_init(&IV_HALF); iv_init(&IV_LOG2);
    mpfr_const_pi(IV_PI.lo, MPFR_RNDD);
    mpfr_const_pi(IV_PI.hi, MPFR_RNDU);
    mpfr_const_log2(IV_LOG2.lo, MPFR_RNDD);
    mpfr_const_log2(IV_LOG2.hi, MPFR_RNDU);
    mpfr_set_d(IV_HALF.lo, 0.5, MPFR_RNDD);
    mpfr_set_d(IV_HALF.hi, 0.5, MPFR_RNDU);

    iv_t two, two_pi, s2pi, s2, one;
    iv_init(&two); iv_init(&two_pi); iv_init(&s2pi); iv_init(&s2); iv_init(&one);
    iv_set_si(&one, 1); iv_set_si(&two, 2);
    iv_mul(&two_pi, &two, &IV_PI);
    iv_sqrt(&s2pi, &two_pi);
    iv_div(&IV_INV_S2PI, &one, &s2pi);
    iv_sqrt(&s2, &two);
    iv_div(&IV_INV_S2, &one, &s2);
    iv_clear(&two); iv_clear(&two_pi); iv_clear(&s2pi); iv_clear(&s2); iv_clear(&one);
}

/* Exact monotone evaluation of phi(x) = exp(-x^2/2)/sqrt(2*pi) on interval x */
static void iv_phi_scalar(iv_t *r, const iv_t *x) {
    iv_t x2, arg, e;
    iv_init(&x2); iv_init(&arg); iv_init(&e);
    /* x^2 on interval */
    if (mpfr_sgn(x->lo) <= 0 && mpfr_sgn(x->hi) >= 0) {
        mpfr_set_ui(x2.lo, 0, MPFR_RNDD);
        mpfr_t a1, a2;
        mpfr_init2(a1, PREC); mpfr_init2(a2, PREC);
        mpfr_abs(a1, x->lo, MPFR_RNDU); mpfr_abs(a2, x->hi, MPFR_RNDU);
        mpfr_max(a1, a1, a2, MPFR_RNDU);
        mpfr_mul(x2.hi, a1, a1, MPFR_RNDU);
        mpfr_clear(a1); mpfr_clear(a2);
    } else {
        iv_mul(&x2, x, x);
    }
    iv_mul(&arg, &x2, &IV_HALF);
    iv_neg(&arg, &arg);
    iv_exp(&e, &arg);
    iv_mul(r, &e, &IV_INV_S2PI);
    iv_clear(&x2); iv_clear(&arg); iv_clear(&e);
}

/* Exact monotone Phi(x) = 0.5 * erfc(-x / sqrt(2)) (strictly increasing in x!) */
static void iv_Phi_scalar(iv_t *r, const iv_t *x) {
    mpfr_t tlo, thi, elo, ehi;
    mpfr_init2(tlo, PREC); mpfr_init2(thi, PREC);
    mpfr_init2(elo, PREC); mpfr_init2(ehi, PREC);
    /* Phi(x) is increasing, so Phi([a,b]) = [Phi(a), Phi(b)]!
       For lower bound Phi(a) = 0.5 * erfc(-a / sqrt(2)):
       erfc is decreasing, so we need UPPER bound on (-a / sqrt(2))! */
    iv_t neg_a, arg_a, neg_b, arg_b;
    iv_init(&neg_a); iv_init(&arg_a); iv_init(&neg_b); iv_init(&arg_b);
    mpfr_neg(neg_a.lo, x->lo, MPFR_RNDD); mpfr_neg(neg_a.hi, x->lo, MPFR_RNDU);
    iv_mul(&arg_a, &neg_a, &IV_INV_S2);
    mpfr_erfc(elo, arg_a.hi, MPFR_RNDD);
    mpfr_mul_d(r->lo, elo, 0.5, MPFR_RNDD);

    mpfr_neg(neg_b.lo, x->hi, MPFR_RNDD); mpfr_neg(neg_b.hi, x->hi, MPFR_RNDU);
    iv_mul(&arg_b, &neg_b, &IV_INV_S2);
    mpfr_erfc(ehi, arg_b.lo, MPFR_RNDU);
    mpfr_mul_d(r->hi, ehi, 0.5, MPFR_RNDU);

    iv_clear(&neg_a); iv_clear(&arg_a); iv_clear(&neg_b); iv_clear(&arg_b);
    mpfr_clear(tlo); mpfr_clear(thi); mpfr_clear(elo); mpfr_clear(ehi);
}

/* Exact monotone inverse Mills ratio R(x) = phi(x)/Phi(x) (strictly DECREASING in x!) */
static void iv_R_scalar(iv_t *r, const iv_t *x) {
    /* Since R'(x) = -R(x)(x + R(x)) < 0 everywhere on R,
       R([a, b]) = [R(b), R(a)]! Evaluate at endpoints a and b separately! */
    iv_t xa, xb, pha, Pha, phb, Phb, Ra, Rb;
    iv_init(&xa); iv_init(&xb); iv_init(&pha); iv_init(&Pha);
    iv_init(&phb); iv_init(&Phb); iv_init(&Ra); iv_init(&Rb);
    mpfr_set(xa.lo, x->lo, MPFR_RNDD); mpfr_set(xa.hi, x->lo, MPFR_RNDU);
    mpfr_set(xb.lo, x->hi, MPFR_RNDD); mpfr_set(xb.hi, x->hi, MPFR_RNDU);
    iv_phi_scalar(&pha, &xa); iv_Phi_scalar(&Pha, &xa); iv_div(&Ra, &pha, &Pha);
    iv_phi_scalar(&phb, &xb); iv_Phi_scalar(&Phb, &xb); iv_div(&Rb, &phb, &Phb);
    mpfr_set(r->lo, Rb.lo, MPFR_RNDD);
    mpfr_set(r->hi, Ra.hi, MPFR_RNDU);
    iv_clear(&xa); iv_clear(&xb); iv_clear(&pha); iv_clear(&Pha);
    iv_clear(&phb); iv_clear(&Phb); iv_clear(&Ra); iv_clear(&Rb);
}

/* Compute Taylor jet of order K of phi(Z + t), R(u(Z+t))^2 * phi(Z+t), and log(Phi(u(Z+t))) * phi(Z+t) */
static void jet_I2_E2(const iv_t *Z, const iv_t *u, int K, iv_t *out_I2, iv_t *out_E2) {
    iv_t phi_j[KORD + 1], r_j[KORD + 1], r2_j[KORD + 1], lp_j[KORD + 1];
    for (int k = 0; k <= K; k++) {
        iv_init(&phi_j[k]); iv_init(&r_j[k]); iv_init(&r2_j[k]); iv_init(&lp_j[k]);
    }
    iv_t tmp, tmp2, uz, Ph0, u2;
    iv_init(&tmp); iv_init(&tmp2); iv_init(&uz); iv_init(&Ph0); iv_init(&u2);
    iv_mul(&uz, u, Z);
    iv_mul(&u2, u, u);

    /* 1. phi(Z + t): phi_k = -(Z * phi_{k-1} + phi_{k-2}) / k */
    iv_phi_scalar(&phi_j[0], Z);
    iv_mul(&tmp, Z, &phi_j[0]);
    iv_neg(&phi_j[1], &tmp);
    for (int k = 2; k <= K; k++) {
        iv_mul(&tmp, Z, &phi_j[k - 1]);
        iv_add(&tmp, &tmp, &phi_j[k - 2]);
        iv_neg(&tmp, &tmp);
        iv_div_ui(&phi_j[k], &tmp, (unsigned long)k);
    }

    /* 2. R(u(Z+t)) via exact Riccati ODE r' = -u r (u Z + u t + r):
          r_0 = R(u Z)
          r_1 = -u r_0 (u Z + r_0)
          r_k = -(u/k) * (u Z r_{k-1} + u r_{k-2} + sum_{j=0}^{k-1} r_j r_{k-1-j})  */
    iv_R_scalar(&r_j[0], &uz);
    iv_add(&tmp, &uz, &r_j[0]);
    iv_mul(&tmp2, &r_j[0], &tmp);
    iv_mul(&tmp, u, &tmp2);
    iv_neg(&r_j[1], &tmp);

    /* Also store r2_j[m] = sum_{j=0}^m r_j r_{m-j} on the fly! */
    iv_mul(&r2_j[0], &r_j[0], &r_j[0]);
    for (int k = 2; k <= K; k++) {
        /* Compute r2_j[k-1] = sum_{j=0}^{k-1} r_j * r_{k-1-j} */
        iv_set_si(&r2_j[k - 1], 0);
        for (int j = 0; j <= k - 1; j++) {
            iv_mul(&tmp, &r_j[j], &r_j[k - 1 - j]);
            iv_add(&r2_j[k - 1], &r2_j[k - 1], &tmp);
        }
        /* sum_term = uZ * r_{k-1} + u * r_{k-2} + r2_{k-1} */
        iv_mul(&tmp, &uz, &r_j[k - 1]);
        iv_mul(&tmp2, u, &r_j[k - 2]);
        iv_add(&tmp, &tmp, &tmp2);
        iv_add(&tmp, &tmp, &r2_j[k - 1]);
        iv_mul(&tmp2, u, &tmp);
        iv_neg(&tmp2, &tmp2);
        iv_div_ui(&r_j[k], &tmp2, (unsigned long)k);
    }
    /* Compute r2_j[K] */
    iv_set_si(&r2_j[K], 0);
    for (int j = 0; j <= K; j++) {
        iv_mul(&tmp, &r_j[j], &r_j[K - j]);
        iv_add(&r2_j[K], &r2_j[K], &tmp);
    }

    /* 3. log Phi(u(Z+t)): lp_0 = log Phi(u Z), lp_k = (u / k) * r_{k-1} */
    iv_Phi_scalar(&Ph0, &uz);
    iv_log(&lp_j[0], &Ph0);
    for (int k = 1; k <= K; k++) {
        iv_mul(&tmp, u, &r_j[k - 1]);
        iv_div_ui(&lp_j[k], &tmp, (unsigned long)k);
    }

    /* 4. Products: out_I2 = phi * r2, out_E2 = phi * lp */
    for (int k = 0; k <= K; k++) {
        iv_set_si(&out_I2[k], 0);
        iv_set_si(&out_E2[k], 0);
        for (int j = 0; j <= k; j++) {
            iv_mul(&tmp, &phi_j[j], &r2_j[k - j]);
            iv_add(&out_I2[k], &out_I2[k], &tmp);
            iv_mul(&tmp2, &phi_j[j], &lp_j[k - j]);
            iv_add(&out_E2[k], &out_E2[k], &tmp2);
        }
    }

    for (int k = 0; k <= K; k++) {
        iv_clear(&phi_j[k]); iv_clear(&r_j[k]); iv_clear(&r2_j[k]); iv_clear(&lp_j[k]);
    }
    iv_clear(&tmp); iv_clear(&tmp2); iv_clear(&uz); iv_clear(&Ph0); iv_clear(&u2);
}

/* Compute Taylor jet of order K of phi(Z+t)*tanh^2(sq*(Z+t)) and phi(Z+t)*log(2 cosh(sq*(Z+t))) for Z >= 0 */
static void jet_Qnew_E1(const iv_t *Z, const iv_t *sq, int K, iv_t *out_Q, iv_t *out_E1) {
    iv_t phi_j[KORD + 1], T_j[KORD + 1], T2_j[KORD + 1], L_j[KORD + 1];
    for (int k = 0; k <= K; k++) {
        iv_init(&phi_j[k]); iv_init(&T_j[k]); iv_init(&T2_j[k]); iv_init(&L_j[k]);
    }
    iv_t tmp, tmp2, w, one;
    iv_init(&tmp); iv_init(&tmp2); iv_init(&w); iv_init(&one);
    iv_set_si(&one, 1);
    iv_mul(&w, sq, Z);

    /* 1. phi(Z+t) */
    iv_phi_scalar(&phi_j[0], Z);
    iv_mul(&tmp, Z, &phi_j[0]);
    iv_neg(&phi_j[1], &tmp);
    for (int k = 2; k <= K; k++) {
        iv_mul(&tmp, Z, &phi_j[k - 1]);
        iv_add(&tmp, &tmp, &phi_j[k - 2]);
        iv_neg(&tmp, &tmp);
        iv_div_ui(&phi_j[k], &tmp, (unsigned long)k);
    }

    /* 2. T(t) = tanh(sq*(Z+t)): T' = sq*(1 - T^2) */
    iv_tanh(&T_j[0], &w);
    iv_mul(&T2_j[0], &T_j[0], &T_j[0]);
    iv_sub(&tmp, &one, &T2_j[0]);
    iv_mul(&T_j[1], sq, &tmp);
    for (int k = 2; k <= K; k++) {
        iv_set_si(&T2_j[k - 1], 0);
        for (int j = 0; j <= k - 1; j++) {
            iv_mul(&tmp, &T_j[j], &T_j[k - 1 - j]);
            iv_add(&T2_j[k - 1], &T2_j[k - 1], &tmp);
        }
        iv_mul(&tmp, sq, &T2_j[k - 1]);
        iv_neg(&tmp, &tmp);
        iv_div_ui(&T_j[k], &tmp, (unsigned long)k);
    }
    iv_set_si(&T2_j[K], 0);
    for (int j = 0; j <= K; j++) {
        iv_mul(&tmp, &T_j[j], &T_j[K - j]);
        iv_add(&T2_j[K], &T2_j[K], &tmp);
    }

    /* 3. L(t) = log(2 cosh(sq*(Z+t))) for Z >= 0: L_0 = w + log(1 + exp(-2w)), L_k = (sq/k)*T_{k-1} */
    /* Note w + log(1 + exp(-2w)) is strictly increasing in w >= 0! Use endpoints of w! */
    {
        iv_t wl, wh, e1, e2, s1, s2, l1, l2;
        iv_init(&wl); iv_init(&wh); iv_init(&e1); iv_init(&e2);
        iv_init(&s1); iv_init(&s2); iv_init(&l1); iv_init(&l2);
        mpfr_set(wl.lo, w.lo, MPFR_RNDD); mpfr_set(wl.hi, w.lo, MPFR_RNDU);
        mpfr_set(wh.lo, w.hi, MPFR_RNDD); mpfr_set(wh.hi, w.hi, MPFR_RNDU);
        iv_mul_ui(&tmp, &wl, 2); iv_neg(&tmp, &tmp); iv_exp(&e1, &tmp);
        iv_add(&s1, &one, &e1); iv_log(&l1, &s1); iv_add(&s1, &wl, &l1);
        iv_mul_ui(&tmp, &wh, 2); iv_neg(&tmp, &tmp); iv_exp(&e2, &tmp);
        iv_add(&s2, &one, &e2); iv_log(&l2, &s2); iv_add(&s2, &wh, &l2);
        mpfr_set(L_j[0].lo, s1.lo, MPFR_RNDD);
        mpfr_set(L_j[0].hi, s2.hi, MPFR_RNDU);
        iv_clear(&wl); iv_clear(&wh); iv_clear(&e1); iv_clear(&e2);
        iv_clear(&s1); iv_clear(&s2); iv_clear(&l1); iv_clear(&l2);
    }
    for (int k = 1; k <= K; k++) {
        iv_mul(&tmp, sq, &T_j[k - 1]);
        iv_div_ui(&L_j[k], &tmp, (unsigned long)k);
    }

    /* 4. Products */
    for (int k = 0; k <= K; k++) {
        iv_set_si(&out_Q[k], 0);
        iv_set_si(&out_E1[k], 0);
        for (int j = 0; j <= k; j++) {
            iv_mul(&tmp, &phi_j[j], &T2_j[k - j]);
            iv_add(&out_Q[k], &out_Q[k], &tmp);
            iv_mul(&tmp2, &phi_j[j], &L_j[k - j]);
            iv_add(&out_E1[k], &out_E1[k], &tmp2);
        }
    }

    for (int k = 0; k <= K; k++) {
        iv_clear(&phi_j[k]); iv_clear(&T_j[k]); iv_clear(&T2_j[k]); iv_clear(&L_j[k]);
    }
    iv_clear(&tmp); iv_clear(&tmp2); iv_clear(&w); iv_clear(&one);
}

typedef struct {
    int tid;
    int start_idx, end_idx;
    int n_cells;
    int L;
    int mode; /* 0 = I2+E2 on [-L, L], 1 = Qnew+E1 on [0, L] */
    iv_t param;
    iv_t sum1, sum2;
} worker_t;

static void *worker_fn(void *arg) {
    worker_t *w = (worker_t *)arg;
    iv_t h, h_pow[KORD + 2], c, cell, a1[KORD + 1], a2[KORD + 1], u1[KORD + 1], u2[KORD + 1], term, wgt;
    iv_init(&h); iv_init(&c); iv_init(&cell); iv_init(&term); iv_init(&wgt);
    for (int k = 0; k <= KORD + 1; k++) iv_init(&h_pow[k]);
    for (int k = 0; k <= KORD; k++) {
        iv_init(&a1[k]); iv_init(&a2[k]); iv_init(&u1[k]); iv_init(&u2[k]);
    }

    /* Cell half-width h */
    if (w->mode == 0) {
        iv_set_si_frac(&h, w->L, w->n_cells);
    } else {
        iv_set_si_frac(&h, w->L, 2L * w->n_cells);
    }

    iv_set_si(&h_pow[0], 1);
    for (int k = 1; k <= KORD + 1; k++) iv_mul(&h_pow[k], &h_pow[k - 1], &h);

    iv_set_si(&w->sum1, 0);
    iv_set_si(&w->sum2, 0);

    iv_t ql_iv, qr_iv;
    iv_init(&ql_iv); iv_init(&qr_iv);
    for (int idx = w->start_idx; idx < w->end_idx; idx++) {
        if (w->mode == 0) {
            iv_set_si_frac(&ql_iv, -w->L * (long)w->n_cells + 2L * idx * w->L, w->n_cells);
            iv_set_si_frac(&qr_iv, -w->L * (long)w->n_cells + 2L * (idx + 1) * w->L, w->n_cells);
            iv_set_si_frac(&c, -w->L * (long)w->n_cells + (2L * idx + 1) * w->L, w->n_cells);
        } else {
            iv_set_si_frac(&ql_iv, (long)idx * w->L, w->n_cells);
            iv_set_si_frac(&qr_iv, (long)(idx + 1) * w->L, w->n_cells);
            iv_set_si_frac(&c, (2L * idx + 1) * w->L, 2L * w->n_cells);
        }
        mpfr_set(cell.lo, ql_iv.lo, MPFR_RNDD); mpfr_set(cell.hi, qr_iv.hi, MPFR_RNDU);

        if (w->mode == 0) {
            jet_I2_E2(&c, &w->param, KORD - 1, a1, a2);
            jet_I2_E2(&cell, &w->param, KORD, u1, u2);
        } else {
            jet_Qnew_E1(&c, &w->param, KORD - 1, a1, a2);
            jet_Qnew_E1(&cell, &w->param, KORD, u1, u2);
        }

        /* Integrate even terms m = 0, 2, ..., KORD-2 plus remainder term KORD (even!) */
        for (int k = 0; k < KORD; k += 2) {
            iv_mul_ui(&wgt, &h_pow[k + 1], 2);
            iv_div_ui(&wgt, &wgt, (unsigned long)(k + 1));
            iv_mul(&term, &a1[k], &wgt);
            iv_add(&w->sum1, &w->sum1, &term);
            iv_mul(&term, &a2[k], &wgt);
            iv_add(&w->sum2, &w->sum2, &term);
        }
        /* Exact Lagrange remainder for KORD = 32 (even!) */
        iv_mul_ui(&wgt, &h_pow[KORD + 1], 2);
        iv_div_ui(&wgt, &wgt, (unsigned long)(KORD + 1));
        iv_mul(&term, &u1[KORD], &wgt);
        iv_add(&w->sum1, &w->sum1, &term);
        iv_mul(&term, &u2[KORD], &wgt);
        iv_add(&w->sum2, &w->sum2, &term);
    }

    iv_clear(&ql_iv); iv_clear(&qr_iv);
    iv_clear(&h); iv_clear(&c); iv_clear(&cell); iv_clear(&term); iv_clear(&wgt);
    for (int k = 0; k <= KORD + 1; k++) iv_clear(&h_pow[k]);
    for (int k = 0; k <= KORD; k++) {
        iv_clear(&a1[k]); iv_clear(&a2[k]); iv_clear(&u1[k]); iv_clear(&u2[k]);
    }
    return NULL;
}

static void integrate_parallel(int mode, const iv_t *param, int L, int n_cells, iv_t *out1, iv_t *out2) {
    pthread_t th[NTHREADS];
    worker_t ws[NTHREADS];
    for (int t = 0; t < NTHREADS; t++) {
        ws[t].tid = t;
        ws[t].start_idx = (t * n_cells) / NTHREADS;
        ws[t].end_idx = ((t + 1) * n_cells) / NTHREADS;
        ws[t].n_cells = n_cells;
        ws[t].L = L;
        ws[t].mode = mode;
        iv_init(&ws[t].param); iv_set(&ws[t].param, param);
        iv_init(&ws[t].sum1); iv_init(&ws[t].sum2);
        pthread_create(&th[t], NULL, worker_fn, &ws[t]);
    }
    iv_set_si(out1, 0);
    iv_set_si(out2, 0);
    for (int t = 0; t < NTHREADS; t++) {
        pthread_join(th[t], NULL);
        iv_add(out1, out1, &ws[t].sum1);
        iv_add(out2, out2, &ws[t].sum2);
        iv_clear(&ws[t].param); iv_clear(&ws[t].sum1); iv_clear(&ws[t].sum2);
    }
}

static void eval_gardner_c99(const iv_t *alpha, const iv_t *q, int L, int n_cells_half,
                             iv_t *out_g, iv_t *out_F, iv_t *out_E2) {
    iv_t one, onemq, q_over, u, L_iv, phi_L, I2, E2, qhat, sq, Qn, E1;
    iv_t tmp, tmp2, tail, A1, A2, L_plus_invL;
    iv_init(&one); iv_init(&onemq); iv_init(&q_over); iv_init(&u);
    iv_init(&L_iv); iv_init(&phi_L); iv_init(&I2); iv_init(&E2);
    iv_init(&qhat); iv_init(&sq); iv_init(&Qn); iv_init(&E1);
    iv_init(&tmp); iv_init(&tmp2); iv_init(&tail); iv_init(&A1); iv_init(&A2); iv_init(&L_plus_invL);

    iv_set_si(&one, 1);
    iv_set_si(&L_iv, L);
    iv_sub(&onemq, &one, q);
    iv_div(&q_over, q, &onemq);
    iv_sqrt(&u, &q_over);
    iv_phi_scalar(&phi_L, &L_iv);
    iv_div(&tmp, &one, &L_iv);
    iv_add(&L_plus_invL, &L_iv, &tmp);

    /* Mode 0: I2 and E2 on [-L, L] with 2 * n_cells_half cells (cell width L / n_cells_half) */
    integrate_parallel(0, &u, L, 2 * n_cells_half, &I2, &E2);

    /* Exact analytic Mills tail for I2 in [0, (2/(pi*L) + A1^2*(L+1/L))*phi(L)] */
    iv_mul(&tmp, &u, &L_iv); iv_mul(&tmp, &tmp, &L_iv);
    iv_div(&tmp2, &one, &tmp);
    iv_add(&A1, &u, &tmp2);
    iv_mul(&tmp, &A1, &A1); iv_mul(&tmp, &tmp, &L_plus_invL);
    iv_mul(&tmp2, &IV_PI, &L_iv); iv_div(&tail, &one, &tmp2); iv_mul_ui(&tail, &tail, 2);
    iv_add(&tail, &tail, &tmp);
    iv_mul(&tail, &tail, &phi_L);
    mpfr_set_ui(tail.lo, 0, MPFR_RNDD);
    iv_add(&I2, &I2, &tail);

    /* Exact analytic Mills tail for E2 in [-tail_mag, 0] */
    iv_mul(&A2, &u, &u); iv_mul(&A2, &A2, &IV_HALF);
    iv_mul_ui(&tmp, &u, 3); iv_div(&tmp, &tmp, &L_iv); iv_add(&A2, &A2, &tmp);
    iv_mul(&tmp, &u, &L_iv); iv_mul(&tmp, &tmp, &L_iv); iv_mul(&tmp, &tmp, &L_iv);
    iv_div(&tmp2, &one, &tmp); iv_mul_ui(&tmp2, &tmp2, 3); iv_add(&A2, &A2, &tmp2);
    iv_mul(&tmp, &A2, &L_plus_invL);
    iv_div(&tmp2, &IV_LOG2, &L_iv);
    iv_add(&tail, &tmp, &tmp2);
    iv_mul(&tail, &tail, &phi_L);
    mpfr_neg(tail.lo, tail.hi, MPFR_RNDD);
    mpfr_set_ui(tail.hi, 0, MPFR_RNDU);
    iv_add(&E2, &E2, &tail);

    /* qhat = alpha / (1 - q) * I2 */
    iv_div(&tmp, alpha, &onemq);
    iv_mul(&qhat, &tmp, &I2);
    iv_sqrt(&sq, &qhat);

    /* Mode 1: Qnew and E1 on [0, L] (even => multiply by 2) */
    integrate_parallel(1, &sq, L, n_cells_half, &Qn, &E1);
    iv_mul_ui(&Qn, &Qn, 2);
    iv_mul_ui(&E1, &E1, 2);

    /* Tail for Qnew in [0, (2/L)*phi(L)] */
    iv_div(&tail, &phi_L, &L_iv); iv_mul_ui(&tail, &tail, 2);
    mpfr_set_ui(tail.lo, 0, MPFR_RNDD);
    iv_add(&Qn, &Qn, &tail);

    /* Tail for E1 in [0, 2*(sq + log2/L)*phi(L)] */
    iv_div(&tmp, &IV_LOG2, &L_iv); iv_add(&tmp, &sq, &tmp);
    iv_mul(&tail, &tmp, &phi_L); iv_mul_ui(&tail, &tail, 2);
    mpfr_set_ui(tail.lo, 0, MPFR_RNDD);
    iv_add(&E1, &E1, &tail);

    /* g = Qn - q */
    iv_sub(out_g, &Qn, q);
    /* F = -0.5 * qhat * (1 - q) + E1 + alpha * E2 */
    iv_mul(&tmp, &qhat, &onemq);
    iv_mul(&tmp, &tmp, &IV_HALF);
    iv_sub(&tmp2, &E1, &tmp);
    iv_mul(&tmp, alpha, &E2);
    iv_add(out_F, &tmp2, &tmp);
    if (out_E2) iv_set(out_E2, &E2);

    iv_clear(&one); iv_clear(&onemq); iv_clear(&q_over); iv_clear(&u);
    iv_clear(&L_iv); iv_clear(&phi_L); iv_clear(&I2); iv_clear(&E2);
    iv_clear(&qhat); iv_clear(&sq); iv_clear(&Qn); iv_clear(&E1);
    iv_clear(&tmp); iv_clear(&tmp2); iv_clear(&tail); iv_clear(&A1); iv_clear(&A2); iv_clear(&L_plus_invL);
}

static int run_check(const char *label,
                     const char *a_num, const char *a_den,
                     const char *ql_num, const char *ql_den,
                     const char *qh_num, const char *qh_den,
                     int want_pos, int L, int n_half) {
    iv_t alpha, ql, qh, qiv, glo, ghi, Fiv, g_dummy;
    iv_init(&alpha); iv_init(&ql); iv_init(&qh); iv_init(&qiv);
    iv_init(&glo); iv_init(&ghi); iv_init(&Fiv); iv_init(&g_dummy);

    iv_set_q_str(&alpha, a_num, a_den);
    iv_set_q_str(&ql, ql_num, ql_den);
    iv_set_q_str(&qh, qh_num, qh_den);
    mpfr_set(qiv.lo, ql.lo, MPFR_RNDD);
    mpfr_set(qiv.hi, qh.hi, MPFR_RNDU);

    eval_gardner_c99(&alpha, &ql, L, n_half, &glo, &g_dummy, NULL);
    eval_gardner_c99(&alpha, &qh, L, n_half, &ghi, &g_dummy, NULL);
    eval_gardner_c99(&alpha, &qiv, L, n_half, &g_dummy, &Fiv, NULL);

    int ok_lo = (mpfr_sgn(glo.lo) > 0);
    int ok_hi = (mpfr_sgn(ghi.hi) < 0);
    int ok_F = want_pos ? (mpfr_sgn(Fiv.lo) > 0) : (mpfr_sgn(Fiv.hi) < 0);
    int pass = ok_lo && ok_hi && ok_F;

    printf("[%s] pass=%d  g(q_lo)=[%.6e, %.6e] (>0:%d)  g(q_hi)=[%.6e, %.6e] (<0:%d)  F=[%.8e, %.8e] (sign_ok:%d)\n",
           label, pass,
           mpfr_get_d(glo.lo, MPFR_RNDD), mpfr_get_d(glo.hi, MPFR_RNDU), ok_lo,
           mpfr_get_d(ghi.lo, MPFR_RNDD), mpfr_get_d(ghi.hi, MPFR_RNDU), ok_hi,
           mpfr_get_d(Fiv.lo, MPFR_RNDD), mpfr_get_d(Fiv.hi, MPFR_RNDU), ok_F);

    iv_clear(&alpha); iv_clear(&ql); iv_clear(&qh); iv_clear(&qiv);
    iv_clear(&glo); iv_clear(&ghi); iv_clear(&Fiv); iv_clear(&g_dummy);
    return pass;
}

int main(int argc, char **argv) {
    if (argc < 14) {
        fprintf(stderr, "Usage: %s L n_half aL_n aL_d qLl_n qLl_d qLh_n qLh_d aU_n aU_d qUl_n qUl_d qUh_n qUh_d\n", argv[0]);
        return 1;
    }
    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);
    init_globals();

    int L = atoi(argv[1]);
    int n_half = atoi(argv[2]);
    const char *aL_n = argv[3], *aL_d = argv[4];
    const char *qLl_n = argv[5], *qLl_d = argv[6];
    const char *qLh_n = argv[7], *qLh_d = argv[8];
    const char *aU_n = argv[9], *aU_d = argv[10];
    const char *qUl_n = argv[11], *qUl_d = argv[12];
    const char *qUh_n = argv[13], *qUh_d = argv[14];

    int pass_lb = run_check("MAIN_LB", aL_n, aL_d, qLl_n, qLl_d, qLh_n, qLh_d, 1, L, n_half);
    int pass_ub = run_check("MAIN_UB", aU_n, aU_d, qUl_n, qUl_d, qUh_n, qUh_d, 0, L, n_half);

    /* Negative controls:
       NC1: test LB predicate (F > 0) at alpha_ub -> MUST REJECT!
       NC2: test UB predicate (F < 0) at alpha_lb -> MUST REJECT!
       NC3: test shifted q bracket [q_hi, q_hi + 1e-58] at alpha_lb -> MUST REJECT (IVT fails)! */
    int nc1_ok = run_check("NC1_LB_at_alpha_ub", aU_n, aU_d, qUl_n, qUl_d, qUh_n, qUh_d, 1, L, n_half);
    int nc2_ok = run_check("NC2_UB_at_alpha_lb", aL_n, aL_d, qLl_n, qLl_d, qLh_n, qLh_d, 0, L, n_half);
    int nc3_ok = run_check("NC3_bad_q_bracket", aL_n, aL_d, qLh_n, qLh_d, qLh_n, qLh_d, 1, L, n_half);

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double elapsed = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);
    int all_ok = pass_lb && pass_ub && (!nc1_ok) && (!nc2_ok) && (!nc3_ok);
    printf("SUMMARY: main_lb=%d main_ub=%d nc_rejected=%d/3 all_ok=%d elapsed=%.3fs\n",
           pass_lb, pass_ub, (!nc1_ok) + (!nc2_ok) + (!nc3_ok), all_ok, elapsed);
    return all_ok ? 0 : 1;
}
