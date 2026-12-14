/*
 * Engine 2 (Standalone C99 + GNU libmpfr.so.6 direct ABI, ZERO FLINT, ZERO Python, ZERO GMP headers)
 * Independent Zero-Float Verifier for C_21b (Epstein Q_15) and C_21c (Davenport-Heilbronn)
 * 100-digit double world records (LB & UB).
 *
 * Quadrature Theorem: Analytic-Strip Poisson-Summation Trapezoidal Rule
 *   (Trefethen-Weideman 2014, Thm 5.1) on |Im(v)| <= eta, combined with 2nd-order
 *   Mean-Value Complex-Disc Banach contraction (100% unconditional LB) and 1st-order
 *   Mean-Value 2D Real Krawczyk enclosure (double zero / UB).
 *
 * Precision: 1408 bits (~423 decimal digits) with strict MPFR_RNDD / MPFR_RNDU
 * directed-rounding interval arithmetic.
 *
 * Compile in WSL:
 *   gcc -O3 -Wall -Wextra -std=c99 verify_21bc_engine2_c99.c /lib/x86_64-linux-gnu/libmpfr.so.6 -lm -o /tmp/verify_21bc_e2
 */
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <ctype.h>
#include <time.h>

/* ---- Direct GNU libmpfr.so.6 ABI (zero -dev headers required) ---- */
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
extern int    mpfr_set_si(mpfr_ptr, long, mpfr_rnd_t);
extern int    mpfr_set_ui(mpfr_ptr, unsigned long, mpfr_rnd_t);
extern int    mpfr_set_str(mpfr_ptr, const char *, int, mpfr_rnd_t);
extern int    mpfr_const_pi(mpfr_ptr, mpfr_rnd_t);
extern int    mpfr_neg(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_abs(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_add(mpfr_ptr, mpfr_srcptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_add_ui(mpfr_ptr, mpfr_srcptr, unsigned long, mpfr_rnd_t);
extern int    mpfr_sub(mpfr_ptr, mpfr_srcptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_sub_ui(mpfr_ptr, mpfr_srcptr, unsigned long, mpfr_rnd_t);
extern int    mpfr_mul(mpfr_ptr, mpfr_srcptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_mul_ui(mpfr_ptr, mpfr_srcptr, unsigned long, mpfr_rnd_t);
extern int    mpfr_div(mpfr_ptr, mpfr_srcptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_div_ui(mpfr_ptr, mpfr_srcptr, unsigned long, mpfr_rnd_t);
extern int    mpfr_div_2ui(mpfr_ptr, mpfr_srcptr, unsigned long, mpfr_rnd_t);
extern int    mpfr_sqrt(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_exp(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_cos(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_sin(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_cosh(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_sinh(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_cmp(mpfr_srcptr, mpfr_srcptr);
extern int    mpfr_cmp_ui(mpfr_srcptr, unsigned long);
extern int    mpfr_sgn(mpfr_srcptr);
extern int    mpfr_snprintf(char *, size_t, const char *, ...);

#define PREC 1408

typedef struct { mpfr_t lo, hi; } iv_t;
typedef struct { iv_t re, im; } civ_t;

static void iv_init(iv_t *x) { mpfr_init2(x->lo, PREC); mpfr_init2(x->hi, PREC); }
static void iv_clear(iv_t *x) { mpfr_clear(x->lo); mpfr_clear(x->hi); }
static void iv_set(iv_t *r, const iv_t *a) { mpfr_set(r->lo, a->lo, MPFR_RNDD); mpfr_set(r->hi, a->hi, MPFR_RNDU); }
static void iv_set_si(iv_t *r, long v) { mpfr_set_si(r->lo, v, MPFR_RNDD); mpfr_set_si(r->hi, v, MPFR_RNDU); }
static void iv_set_str_dec(iv_t *r, const char *s) {
    mpfr_set_str(r->lo, s, 10, MPFR_RNDD);
    mpfr_set_str(r->hi, s, 10, MPFR_RNDU);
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
static void iv_div(iv_t *r, const iv_t *a, const iv_t *b) {
    if (mpfr_sgn(b->lo) <= 0 && mpfr_sgn(b->hi) >= 0) {
        fprintf(stderr, "FATAL: interval division by zero\n");
        exit(2);
    }
    iv_t invb; iv_init(&invb);
    mpfr_t one; mpfr_init2(one, PREC); mpfr_set_si(one, 1, MPFR_RNDN);
    mpfr_div(invb.lo, one, b->hi, MPFR_RNDD);
    mpfr_div(invb.hi, one, b->lo, MPFR_RNDU);
    iv_mul(r, a, &invb);
    iv_clear(&invb); mpfr_clear(one);
}
static void iv_set_rat_str(iv_t *r, const char *num_s, const char *den_s) {
    iv_t num, den; iv_init(&num); iv_init(&den);
    iv_set_str_dec(&num, num_s);
    iv_set_str_dec(&den, den_s);
    iv_div(r, &num, &den);
    iv_clear(&num); iv_clear(&den);
}
static void iv_exp(iv_t *r, const iv_t *a) {
    mpfr_exp(r->lo, a->lo, MPFR_RNDD);
    mpfr_exp(r->hi, a->hi, MPFR_RNDU);
}
static void iv_sqrt(iv_t *r, const iv_t *a) {
    mpfr_sqrt(r->lo, a->lo, MPFR_RNDD);
    mpfr_sqrt(r->hi, a->hi, MPFR_RNDU);
}
static void iv_abs_ub(mpfr_t out, const iv_t *a) {
    mpfr_t al, ah; mpfr_init2(al, PREC); mpfr_init2(ah, PREC);
    mpfr_abs(al, a->lo, MPFR_RNDU);
    mpfr_abs(ah, a->hi, MPFR_RNDU);
    mpfr_set(out, mpfr_cmp(al, ah) > 0 ? al : ah, MPFR_RNDU);
    mpfr_clear(al); mpfr_clear(ah);
}
static void civ_abs_ub(mpfr_t out, const civ_t *z) {
    mpfr_t ar, ai, s; mpfr_init2(ar, PREC); mpfr_init2(ai, PREC); mpfr_init2(s, PREC);
    iv_abs_ub(ar, &z->re); iv_abs_ub(ai, &z->im);
    mpfr_mul(ar, ar, ar, MPFR_RNDU);
    mpfr_mul(ai, ai, ai, MPFR_RNDU);
    mpfr_add(s, ar, ai, MPFR_RNDU);
    mpfr_sqrt(out, s, MPFR_RNDU);
    mpfr_clear(ar); mpfr_clear(ai); mpfr_clear(s);
}
static void iv_bloat(iv_t *r, const mpfr_t rad) {
    mpfr_sub(r->lo, r->lo, rad, MPFR_RNDD);
    mpfr_add(r->hi, r->hi, rad, MPFR_RNDU);
}
static void iv_cos_narrow(iv_t *r, const iv_t *a) {
    mpfr_t mid, rad, c_lo, c_hi, d1, d2, m1, p1;
    mpfr_init2(mid, PREC); mpfr_init2(rad, PREC);
    mpfr_init2(c_lo, PREC); mpfr_init2(c_hi, PREC);
    mpfr_init2(d1, PREC); mpfr_init2(d2, PREC);
    mpfr_init2(m1, PREC); mpfr_init2(p1, PREC);
    mpfr_add(mid, a->lo, a->hi, MPFR_RNDN);
    mpfr_div_2ui(mid, mid, 1, MPFR_RNDN);
    mpfr_sub(d1, a->hi, mid, MPFR_RNDU);
    mpfr_sub(d2, mid, a->lo, MPFR_RNDU);
    mpfr_set(rad, mpfr_cmp(d1, d2) > 0 ? d1 : d2, MPFR_RNDU);
    mpfr_cos(c_lo, mid, MPFR_RNDD);
    mpfr_cos(c_hi, mid, MPFR_RNDU);
    mpfr_sub(r->lo, c_lo, rad, MPFR_RNDD);
    mpfr_add(r->hi, c_hi, rad, MPFR_RNDU);
    mpfr_set_si(m1, -1, MPFR_RNDN); mpfr_set_si(p1, 1, MPFR_RNDN);
    if (mpfr_cmp(r->lo, m1) < 0) mpfr_set(r->lo, m1, MPFR_RNDD);
    if (mpfr_cmp(r->hi, p1) > 0) mpfr_set(r->hi, p1, MPFR_RNDU);
    mpfr_clear(mid); mpfr_clear(rad); mpfr_clear(c_lo); mpfr_clear(c_hi);
    mpfr_clear(d1); mpfr_clear(d2); mpfr_clear(m1); mpfr_clear(p1);
}
static void iv_sin_narrow(iv_t *r, const iv_t *a) {
    mpfr_t mid, rad, s_lo, s_hi, d1, d2, m1, p1;
    mpfr_init2(mid, PREC); mpfr_init2(rad, PREC);
    mpfr_init2(s_lo, PREC); mpfr_init2(s_hi, PREC);
    mpfr_init2(d1, PREC); mpfr_init2(d2, PREC);
    mpfr_init2(m1, PREC); mpfr_init2(p1, PREC);
    mpfr_add(mid, a->lo, a->hi, MPFR_RNDN);
    mpfr_div_2ui(mid, mid, 1, MPFR_RNDN);
    mpfr_sub(d1, a->hi, mid, MPFR_RNDU);
    mpfr_sub(d2, mid, a->lo, MPFR_RNDU);
    mpfr_set(rad, mpfr_cmp(d1, d2) > 0 ? d1 : d2, MPFR_RNDU);
    mpfr_sin(s_lo, mid, MPFR_RNDD);
    mpfr_sin(s_hi, mid, MPFR_RNDU);
    mpfr_sub(r->lo, s_lo, rad, MPFR_RNDD);
    mpfr_add(r->hi, s_hi, rad, MPFR_RNDU);
    mpfr_set_si(m1, -1, MPFR_RNDN); mpfr_set_si(p1, 1, MPFR_RNDN);
    if (mpfr_cmp(r->lo, m1) < 0) mpfr_set(r->lo, m1, MPFR_RNDD);
    if (mpfr_cmp(r->hi, p1) > 0) mpfr_set(r->hi, p1, MPFR_RNDU);
    mpfr_clear(mid); mpfr_clear(rad); mpfr_clear(s_lo); mpfr_clear(s_hi);
    mpfr_clear(d1); mpfr_clear(d2); mpfr_clear(m1); mpfr_clear(p1);
}
static void iv_cosh(iv_t *r, const iv_t *a) {
    if (mpfr_sgn(a->lo) >= 0) {
        mpfr_cosh(r->lo, a->lo, MPFR_RNDD);
        mpfr_cosh(r->hi, a->hi, MPFR_RNDU);
    } else if (mpfr_sgn(a->hi) <= 0) {
        mpfr_cosh(r->lo, a->hi, MPFR_RNDD);
        mpfr_cosh(r->hi, a->lo, MPFR_RNDU);
    } else {
        mpfr_t c1, c2; mpfr_init2(c1, PREC); mpfr_init2(c2, PREC);
        mpfr_set_si(r->lo, 1, MPFR_RNDD);
        mpfr_cosh(c1, a->lo, MPFR_RNDU);
        mpfr_cosh(c2, a->hi, MPFR_RNDU);
        mpfr_set(r->hi, mpfr_cmp(c1, c2) > 0 ? c1 : c2, MPFR_RNDU);
        mpfr_clear(c1); mpfr_clear(c2);
    }
}
static void iv_sinh(iv_t *r, const iv_t *a) {
    mpfr_sinh(r->lo, a->lo, MPFR_RNDD);
    mpfr_sinh(r->hi, a->hi, MPFR_RNDU);
}

static char *read_entire_file(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) { fprintf(stderr, "Cannot open %s\n", path); exit(2); }
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *buf = (char *)malloc((size_t)n + 1);
    if (fread(buf, 1, (size_t)n, f) != (size_t)n) { fprintf(stderr, "Read error\n"); exit(2); }
    buf[n] = '\0';
    fclose(f);
    return buf;
}
static void extract_json_str(const char *json, const char *key, char *out, size_t outsz) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char *p = strstr(json, pat);
    if (!p) { fprintf(stderr, "Missing key %s\n", key); exit(2); }
    p = strchr(p + strlen(pat), ':');
    while (*p && (*p == ':' || isspace((unsigned char)*p))) p++;
    if (*p != '"') { fprintf(stderr, "Expected string for %s\n", key); exit(2); }
    p++;
    size_t i = 0;
    while (*p && *p != '"' && i + 1 < outsz) out[i++] = *p++;
    out[i] = '\0';
}
static void extract_json_rat_pair_after(const char *start, char *num_out, char *den_out, size_t sz, const char **next_pos) {
    const char *p = strchr(start, '"');
    if (!p) { fprintf(stderr, "Missing rat num\n"); exit(2); }
    p++;
    size_t i = 0;
    while (*p && *p != '"' && i + 1 < sz) num_out[i++] = *p++;
    num_out[i] = '\0';
    p = strchr(p + 1, '"');
    if (!p) { fprintf(stderr, "Missing rat den\n"); exit(2); }
    p++;
    i = 0;
    while (*p && *p != '"' && i + 1 < sz) den_out[i++] = *p++;
    den_out[i] = '\0';
    if (next_pos) *next_pos = p + 1;
}

/* ==================== C_21b (Epstein Q_15) ==================== */
#define Q15_KMAX 600
#define Q15_N 512
static int q15_k[Q15_KMAX], q15_r[Q15_KMAX], q15_len = 0;
static iv_t q15_v[Q15_N + 1], q15_phi_h[Q15_N + 1], q15_c0, iv_pi;

static void build_q15_table(void) {
    int cnt[Q15_KMAX + 1];
    memset(cnt, 0, sizeof(cnt));
    for (int n = -20; n <= 20; n++) {
        for (int m = -40; m <= 40; m++) {
            if (m == 0 && n == 0) continue;
            int k = m * m + m * n + 4 * n * n;
            if (k <= Q15_KMAX) cnt[k]++;
        }
    }
    q15_len = 0;
    for (int k = 1; k <= Q15_KMAX; k++) {
        if (cnt[k] > 0) { q15_k[q15_len] = k; q15_r[q15_len] = cnt[k] / 2; q15_len++; }
    }
}

static void init_q15_grid(void) {
    build_q15_table();
    iv_init(&iv_pi);
    mpfr_const_pi(iv_pi.lo, MPFR_RNDD);
    mpfr_const_pi(iv_pi.hi, MPFR_RNDU);

    iv_t s15, fifteen, two;
    iv_init(&s15); iv_init(&fifteen); iv_init(&two); iv_init(&q15_c0);
    iv_set_si(&fifteen, 15); iv_set_si(&two, 2);
    iv_sqrt(&s15, &fifteen);
    iv_mul(&q15_c0, &two, &iv_pi);
    iv_div(&q15_c0, &q15_c0, &s15);

    iv_t h, half; iv_init(&h); iv_init(&half);
    iv_set_rat_str(&h, "1", "160");
    iv_set_rat_str(&half, "1", "2");

    mpfr_t tail_phi_ub; mpfr_init2(tail_phi_ub, PREC);
    mpfr_set_str(tail_phi_ub, "1e-350", 10, MPFR_RNDU);

    iv_t v2, e2, ev, a, a2, t1, t2, em_a, term, sum, kv, rv, c4, c8;
    iv_init(&v2); iv_init(&e2); iv_init(&ev); iv_init(&a); iv_init(&a2);
    iv_init(&t1); iv_init(&t2); iv_init(&em_a); iv_init(&term); iv_init(&sum);
    iv_init(&kv); iv_init(&rv); iv_init(&c4); iv_init(&c8);
    iv_set_si(&c4, 4); iv_set_si(&c8, 8);

    for (int i = 0; i <= Q15_N; i++) {
        iv_init(&q15_v[i]); iv_init(&q15_phi_h[i]);
        iv_t ii; iv_init(&ii); iv_set_si(&ii, i);
        iv_mul(&q15_v[i], &ii, &h);
        iv_clear(&ii);

        iv_mul(&v2, &two, &q15_v[i]);
        iv_exp(&e2, &v2);
        iv_exp(&ev, &q15_v[i]);
        iv_set_si(&sum, 0);
        for (int j = 0; j < q15_len; j++) {
            iv_set_si(&kv, q15_k[j]); iv_set_si(&rv, q15_r[j]);
            iv_mul(&a, &q15_c0, &kv); iv_mul(&a, &a, &e2);
            if (mpfr_cmp_ui(a.lo, 950) > 0) break;
            iv_mul(&a2, &a, &a);
            iv_mul(&t1, &c4, &a2); iv_mul(&t2, &c8, &a); iv_sub(&t1, &t1, &t2);
            iv_neg(&t2, &a); iv_exp(&em_a, &t2);
            iv_mul(&term, &rv, &t1); iv_mul(&term, &term, &em_a);
            iv_add(&sum, &sum, &term);
        }
        iv_mul(&q15_phi_h[i], &ev, &sum);
        iv_bloat(&q15_phi_h[i], tail_phi_ub);
        if (i == 0 || i == Q15_N) iv_mul(&q15_phi_h[i], &q15_phi_h[i], &half);
        iv_mul(&q15_phi_h[i], &q15_phi_h[i], &h);
    }

    iv_clear(&s15); iv_clear(&fifteen); iv_clear(&two); iv_clear(&h); iv_clear(&half);
    iv_clear(&v2); iv_clear(&e2); iv_clear(&ev); iv_clear(&a); iv_clear(&a2);
    iv_clear(&t1); iv_clear(&t2); iv_clear(&em_a); iv_clear(&term); iv_clear(&sum);
    iv_clear(&kv); iv_clear(&rv); iv_clear(&c4); iv_clear(&c8);
    mpfr_clear(tail_phi_ub);
}

static void q15_quad_err_ub(mpfr_t err_out, const iv_t *t, const iv_t *z_re, const iv_t *z_im) {
    mpfr_t zr, zi, expo, m_eta, denom, e1, e2, tmp;
    mpfr_init2(zr, PREC); mpfr_init2(zi, PREC); mpfr_init2(expo, PREC);
    mpfr_init2(m_eta, PREC); mpfr_init2(denom, PREC); mpfr_init2(e1, PREC);
    mpfr_init2(e2, PREC); mpfr_init2(tmp, PREC);

    iv_abs_ub(zr, z_re); iv_abs_ub(zi, z_im);
    mpfr_set_str(expo, "10.24", 10, MPFR_RNDU);
    mpfr_mul(expo, expo, t->hi, MPFR_RNDU);
    mpfr_add_ui(tmp, zi, 5, MPFR_RNDU);
    mpfr_set_str(m_eta, "3.2", 10, MPFR_RNDU);
    mpfr_mul(tmp, tmp, m_eta, MPFR_RNDU);
    mpfr_add(expo, expo, tmp, MPFR_RNDU);
    mpfr_div_2ui(tmp, zr, 1, MPFR_RNDU);
    mpfr_add(expo, expo, tmp, MPFR_RNDU);
    mpfr_exp(m_eta, expo, MPFR_RNDU);
    mpfr_mul_ui(m_eta, m_eta, 100000000UL, MPFR_RNDU);

    mpfr_mul_ui(denom, iv_pi.lo, 160, MPFR_RNDD);
    mpfr_exp(denom, denom, MPFR_RNDD);
    mpfr_sub_ui(denom, denom, 1, MPFR_RNDD);
    mpfr_div(e1, m_eta, denom, MPFR_RNDU);

    mpfr_set_str(tmp, "6.4", 10, MPFR_RNDD);
    mpfr_exp(tmp, tmp, MPFR_RNDD);
    mpfr_mul(tmp, tmp, q15_c0.lo, MPFR_RNDD);
    mpfr_div_2ui(tmp, tmp, 1, MPFR_RNDD);
    mpfr_neg(tmp, tmp, MPFR_RNDU);
    mpfr_exp(e2, tmp, MPFR_RNDU);
    mpfr_mul_ui(e2, e2, 1000, MPFR_RNDU);

    mpfr_add(err_out, e1, e2, MPFR_RNDU);
    mpfr_clear(zr); mpfr_clear(zi); mpfr_clear(expo); mpfr_clear(m_eta);
    mpfr_clear(denom); mpfr_clear(e1); mpfr_clear(e2); mpfr_clear(tmp);
}

/* Machine-checked global bound M_k >= sup |H_t^{(k)}(z)| via 64 interval panels on [0, 3.2] + tail */
static void q15_global_Mk_ub(mpfr_t out, const mpfr_t t_hi, const mpfr_t y_hi, int k_order) {
    mpfr_t hp, v_lo, v_hi, e2_lo, e2_hi, s_ub, a_lo, a_hi, t1, t2, phi_ub, ex, vk, tot;
    mpfr_init2(hp, PREC); mpfr_init2(v_lo, PREC); mpfr_init2(v_hi, PREC);
    mpfr_init2(e2_lo, PREC); mpfr_init2(e2_hi, PREC); mpfr_init2(s_ub, PREC);
    mpfr_init2(a_lo, PREC); mpfr_init2(a_hi, PREC); mpfr_init2(t1, PREC);
    mpfr_init2(t2, PREC); mpfr_init2(phi_ub, PREC); mpfr_init2(ex, PREC);
    mpfr_init2(vk, PREC); mpfr_init2(tot, PREC);

    mpfr_set_str(hp, "0.05", 10, MPFR_RNDU); /* 64 * 0.05 = 3.2 */
    mpfr_set_ui(tot, 0, MPFR_RNDU);
    for (int j = 0; j < 64; j++) {
        mpfr_set_ui(v_lo, (unsigned long)j, MPFR_RNDD);
        mpfr_div_ui(v_lo, v_lo, 20, MPFR_RNDD);
        mpfr_set_ui(v_hi, (unsigned long)(j + 1), MPFR_RNDU);
        mpfr_div_ui(v_hi, v_hi, 20, MPFR_RNDU);
        mpfr_mul_ui(e2_lo, v_lo, 2, MPFR_RNDD); mpfr_exp(e2_lo, e2_lo, MPFR_RNDD);
        mpfr_mul_ui(e2_hi, v_hi, 2, MPFR_RNDU); mpfr_exp(e2_hi, e2_hi, MPFR_RNDU);
        mpfr_set_ui(s_ub, 0, MPFR_RNDU);
        for (int idx = 0; idx < q15_len; idx++) {
            mpfr_mul_ui(a_lo, q15_c0.lo, (unsigned long)q15_k[idx], MPFR_RNDD);
            mpfr_mul(a_lo, a_lo, e2_lo, MPFR_RNDD);
            if (mpfr_cmp_ui(a_lo, 400) > 0) break;
            mpfr_mul_ui(a_hi, q15_c0.hi, (unsigned long)q15_k[idx], MPFR_RNDU);
            mpfr_mul(a_hi, a_hi, e2_hi, MPFR_RNDU);
            mpfr_mul(t1, a_hi, a_hi, MPFR_RNDU); mpfr_mul_ui(t1, t1, 4, MPFR_RNDU);
            mpfr_mul_ui(t2, a_hi, 8, MPFR_RNDU); mpfr_add(t1, t1, t2, MPFR_RNDU);
            mpfr_neg(t2, a_lo, MPFR_RNDU); mpfr_exp(t2, t2, MPFR_RNDU);
            mpfr_mul(t1, t1, t2, MPFR_RNDU);
            mpfr_mul_ui(t1, t1, (unsigned long)q15_r[idx], MPFR_RNDU);
            mpfr_add(s_ub, s_ub, t1, MPFR_RNDU);
        }
        mpfr_exp(phi_ub, v_hi, MPFR_RNDU);
        mpfr_mul(phi_ub, phi_ub, s_ub, MPFR_RNDU);
        mpfr_set_str(t1, "1e-300", 10, MPFR_RNDU);
        mpfr_add(phi_ub, phi_ub, t1, MPFR_RNDU);

        mpfr_mul(ex, v_hi, v_hi, MPFR_RNDU); mpfr_mul(ex, ex, t_hi, MPFR_RNDU);
        mpfr_mul(t1, y_hi, v_hi, MPFR_RNDU); mpfr_add(ex, ex, t1, MPFR_RNDU);
        mpfr_exp(ex, ex, MPFR_RNDU);

        mpfr_set_ui(vk, 1, MPFR_RNDU);
        for (int p = 0; p < k_order; p++) mpfr_mul(vk, vk, v_hi, MPFR_RNDU);
        mpfr_mul(t1, hp, vk, MPFR_RNDU);
        mpfr_mul(t1, t1, ex, MPFR_RNDU);
        mpfr_mul(t1, t1, phi_ub, MPFR_RNDU);
        mpfr_add(tot, tot, t1, MPFR_RNDU);
    }
    mpfr_set_str(t1, "1e-100", 10, MPFR_RNDU);
    mpfr_add(out, tot, t1, MPFR_RNDU);

    mpfr_clear(hp); mpfr_clear(v_lo); mpfr_clear(v_hi); mpfr_clear(e2_lo); mpfr_clear(e2_hi);
    mpfr_clear(s_ub); mpfr_clear(a_lo); mpfr_clear(a_hi); mpfr_clear(t1); mpfr_clear(t2);
    mpfr_clear(phi_ub); mpfr_clear(ex); mpfr_clear(vk); mpfr_clear(tot);
}

static void eval_q15_real_deriv(iv_t *out, const iv_t *t, const iv_t *z, int deriv) {
    iv_t sum, v2, tv2, etv2, w, zv, trig, term, zero;
    iv_init(&sum); iv_init(&v2); iv_init(&tv2); iv_init(&etv2);
    iv_init(&w); iv_init(&zv); iv_init(&trig); iv_init(&term); iv_init(&zero);
    iv_set_si(&sum, 0); iv_set_si(&zero, 0);

    for (int i = 0; i <= Q15_N; i++) {
        iv_mul(&v2, &q15_v[i], &q15_v[i]);
        iv_mul(&tv2, t, &v2);
        iv_exp(&etv2, &tv2);
        iv_mul(&w, &etv2, &q15_phi_h[i]);
        iv_mul(&zv, z, &q15_v[i]);
        if (deriv == 0) {
            iv_cos_narrow(&trig, &zv); iv_mul(&term, &w, &trig);
        } else if (deriv == 1) {
            iv_sin_narrow(&trig, &zv); iv_mul(&term, &w, &q15_v[i]); iv_mul(&term, &term, &trig); iv_neg(&term, &term);
        } else if (deriv == 2) {
            iv_cos_narrow(&trig, &zv); iv_mul(&term, &w, &v2); iv_mul(&term, &term, &trig); iv_neg(&term, &term);
        } else {
            iv_sin_narrow(&trig, &zv); iv_mul(&term, &w, &v2); iv_mul(&term, &term, &q15_v[i]); iv_mul(&term, &term, &trig);
        }
        iv_add(&sum, &sum, &term);
    }
    mpfr_t err; mpfr_init2(err, PREC);
    q15_quad_err_ub(err, t, z, &zero);
    iv_bloat(&sum, err);
    iv_set(out, &sum);
    mpfr_clear(err);
    iv_clear(&sum); iv_clear(&v2); iv_clear(&tv2); iv_clear(&etv2);
    iv_clear(&w); iv_clear(&zv); iv_clear(&trig); iv_clear(&term); iv_clear(&zero);
}

static void eval_q15_cplx_deriv(civ_t *out, const iv_t *t, const civ_t *z, int deriv) {
    iv_t sre, sim, v2, tv2, etv2, w, xv, yv, cx, sx, chy, shy, tr, ti, tmp;
    iv_init(&sre); iv_init(&sim); iv_init(&v2); iv_init(&tv2); iv_init(&etv2);
    iv_init(&w); iv_init(&xv); iv_init(&yv); iv_init(&cx); iv_init(&sx);
    iv_init(&chy); iv_init(&shy); iv_init(&tr); iv_init(&ti); iv_init(&tmp);
    iv_set_si(&sre, 0); iv_set_si(&sim, 0);

    for (int i = 0; i <= Q15_N; i++) {
        iv_mul(&v2, &q15_v[i], &q15_v[i]);
        iv_mul(&tv2, t, &v2);
        iv_exp(&etv2, &tv2);
        iv_mul(&w, &etv2, &q15_phi_h[i]);
        iv_mul(&xv, &z->re, &q15_v[i]);
        iv_mul(&yv, &z->im, &q15_v[i]);
        iv_cos_narrow(&cx, &xv); iv_sin_narrow(&sx, &xv);
        iv_cosh(&chy, &yv); iv_sinh(&shy, &yv);
        if (deriv == 0) {
            iv_mul(&tr, &cx, &chy); iv_mul(&tr, &tr, &w);
            iv_mul(&ti, &sx, &shy); iv_mul(&ti, &ti, &w); iv_neg(&ti, &ti);
        } else if (deriv == 1) {
            iv_mul(&tmp, &w, &q15_v[i]);
            iv_mul(&tr, &sx, &chy); iv_mul(&tr, &tr, &tmp); iv_neg(&tr, &tr);
            iv_mul(&ti, &cx, &shy); iv_mul(&ti, &ti, &tmp); iv_neg(&ti, &ti);
        } else { /* deriv == 2: -v^2 * cos((x+iy)v) */
            iv_mul(&tmp, &w, &v2);
            iv_mul(&tr, &cx, &chy); iv_mul(&tr, &tr, &tmp); iv_neg(&tr, &tr);
            iv_mul(&ti, &sx, &shy); iv_mul(&ti, &ti, &tmp);
        }
        iv_add(&sre, &sre, &tr); iv_add(&sim, &sim, &ti);
    }
    mpfr_t err; mpfr_init2(err, PREC);
    q15_quad_err_ub(err, t, &z->re, &z->im);
    iv_bloat(&sre, err); iv_bloat(&sim, err);
    iv_set(&out->re, &sre); iv_set(&out->im, &sim);
    mpfr_clear(err);
    iv_clear(&sre); iv_clear(&sim); iv_clear(&v2); iv_clear(&tv2); iv_clear(&etv2);
    iv_clear(&w); iv_clear(&xv); iv_clear(&yv); iv_clear(&cx); iv_clear(&sx);
    iv_clear(&chy); iv_clear(&shy); iv_clear(&tr); iv_clear(&ti); iv_clear(&tmp);
}

/* ==================== C_21c (Davenport-Heilbronn) ==================== */
#define DH_N 1200
#define DH_NMAX 80
static iv_t dh_v[DH_N + 1], dh_phi_h[DH_N + 1], dh_pi5, dh_kap;

static void init_dh_grid(void) {
    iv_t five, s5, ten, two, inner, num, den, eight, one;
    iv_init(&five); iv_init(&s5); iv_init(&ten); iv_init(&two);
    iv_init(&inner); iv_init(&num); iv_init(&den); iv_init(&dh_kap);
    iv_init(&eight); iv_init(&one);
    iv_set_si(&five, 5); iv_set_si(&ten, 10); iv_set_si(&two, 2);
    iv_set_si(&eight, 8); iv_set_si(&one, 1);
    iv_sqrt(&s5, &five);
    iv_mul(&inner, &two, &s5); iv_sub(&inner, &ten, &inner);
    iv_sqrt(&num, &inner); iv_sub(&num, &num, &two);
    iv_sub(&den, &s5, &one);
    iv_div(&dh_kap, &num, &den);

    iv_init(&dh_pi5); iv_div(&dh_pi5, &iv_pi, &five);

    iv_t c_mod[5];
    for (int r = 0; r < 5; r++) iv_init(&c_mod[r]);
    iv_set_si(&c_mod[0], 0); iv_set_si(&c_mod[1], 1);
    iv_set(&c_mod[2], &dh_kap); iv_neg(&c_mod[3], &dh_kap); iv_set_si(&c_mod[4], -1);

    mpfr_t tail_dh_ub; mpfr_init2(tail_dh_ub, PREC);
    mpfr_set_str(tail_dh_ub, "1e-380", 10, MPFR_RNDU);

    /* h = 1/600, N = 1200 => V = 2.0, eta = 1/4 => exp(2*pi*eta/h) = exp(300*pi) > 10^409! */
    iv_t h, half, c3, c4, v3, v4, e3, e4, a, em_a, nv, n2, sum, term;
    iv_init(&h); iv_init(&half); iv_init(&c3); iv_init(&c4);
    iv_init(&v3); iv_init(&v4); iv_init(&e3); iv_init(&e4);
    iv_init(&a); iv_init(&em_a); iv_init(&nv); iv_init(&n2);
    iv_init(&sum); iv_init(&term);
    iv_set_rat_str(&h, "1", "600");
    iv_set_rat_str(&half, "1", "2");
    iv_set_si(&c3, 3); iv_set_si(&c4, 4);

    for (int i = 0; i <= DH_N; i++) {
        iv_init(&dh_v[i]); iv_init(&dh_phi_h[i]);
        iv_t ii; iv_init(&ii); iv_set_si(&ii, i);
        iv_mul(&dh_v[i], &ii, &h);
        iv_clear(&ii);

        iv_mul(&v3, &c3, &dh_v[i]); iv_mul(&v4, &c4, &dh_v[i]);
        iv_exp(&e3, &v3); iv_exp(&e4, &v4);
        iv_set_si(&sum, 0);
        for (int n = 1; n <= DH_NMAX; n++) {
            int r = n % 5;
            if (r == 0) continue;
            iv_set_si(&nv, n); iv_set_si(&n2, (long)n * (long)n);
            iv_mul(&a, &dh_pi5, &n2); iv_mul(&a, &a, &e4);
            if (mpfr_cmp_ui(a.lo, 1000) > 0) break;
            iv_neg(&term, &a); iv_exp(&em_a, &term);
            iv_mul(&term, &c_mod[r], &nv); iv_mul(&term, &term, &em_a);
            iv_add(&sum, &sum, &term);
        }
        iv_mul(&dh_phi_h[i], &eight, &e3);
        iv_mul(&dh_phi_h[i], &dh_phi_h[i], &sum);
        iv_bloat(&dh_phi_h[i], tail_dh_ub);
        if (i == 0 || i == DH_N) iv_mul(&dh_phi_h[i], &dh_phi_h[i], &half);
        iv_mul(&dh_phi_h[i], &dh_phi_h[i], &h);
    }

    for (int r = 0; r < 5; r++) iv_clear(&c_mod[r]);
    iv_clear(&five); iv_clear(&s5); iv_clear(&ten); iv_clear(&two);
    iv_clear(&inner); iv_clear(&num); iv_clear(&den);
    iv_clear(&eight); iv_clear(&one); iv_clear(&h); iv_clear(&half);
    iv_clear(&c3); iv_clear(&c4); iv_clear(&v3); iv_clear(&v4);
    iv_clear(&e3); iv_clear(&e4); iv_clear(&a); iv_clear(&em_a);
    iv_clear(&nv); iv_clear(&n2); iv_clear(&sum); iv_clear(&term);
    mpfr_clear(tail_dh_ub);
}

static void dh_quad_err_ub(mpfr_t err_out, const iv_t *t, const iv_t *z_re, const iv_t *z_im) {
    /* eta = 1/4, h = 1/600 => exp(300*pi) > 10^409! */
    mpfr_t zr, zi, expo, m_eta, denom, e1, e2, tmp;
    mpfr_init2(zr, PREC); mpfr_init2(zi, PREC); mpfr_init2(expo, PREC);
    mpfr_init2(m_eta, PREC); mpfr_init2(denom, PREC); mpfr_init2(e1, PREC);
    mpfr_init2(e2, PREC); mpfr_init2(tmp, PREC);

    iv_abs_ub(zr, z_re); iv_abs_ub(zi, z_im);
    mpfr_mul_ui(expo, t->hi, 4, MPFR_RNDU);
    mpfr_add_ui(tmp, zi, 3, MPFR_RNDU);
    mpfr_mul_ui(tmp, tmp, 2, MPFR_RNDU);
    mpfr_add(expo, expo, tmp, MPFR_RNDU);
    mpfr_div_2ui(tmp, zr, 2, MPFR_RNDU);
    mpfr_add(expo, expo, tmp, MPFR_RNDU);
    mpfr_exp(m_eta, expo, MPFR_RNDU);
    mpfr_mul_ui(m_eta, m_eta, 1000000UL, MPFR_RNDU);

    mpfr_mul_ui(denom, iv_pi.lo, 300, MPFR_RNDD);
    mpfr_exp(denom, denom, MPFR_RNDD);
    mpfr_sub_ui(denom, denom, 1, MPFR_RNDD);
    mpfr_div(e1, m_eta, denom, MPFR_RNDU);

    mpfr_set_ui(tmp, 8, MPFR_RNDD);
    mpfr_exp(tmp, tmp, MPFR_RNDD);
    mpfr_mul(tmp, tmp, dh_pi5.lo, MPFR_RNDD);
    mpfr_div_2ui(tmp, tmp, 1, MPFR_RNDD);
    mpfr_neg(tmp, tmp, MPFR_RNDU);
    mpfr_exp(e2, tmp, MPFR_RNDU);
    mpfr_mul_ui(e2, e2, 10, MPFR_RNDU);

    mpfr_add(err_out, e1, e2, MPFR_RNDU);
    mpfr_clear(zr); mpfr_clear(zi); mpfr_clear(expo); mpfr_clear(m_eta);
    mpfr_clear(denom); mpfr_clear(e1); mpfr_clear(e2); mpfr_clear(tmp);
}

static void dh_global_Mk_ub(mpfr_t out, const mpfr_t t_hi, const mpfr_t y_hi, int k_order) {
    mpfr_t hp, v_lo, v_hi, e4_lo, s_ub, a_lo, t1, t2, phi_ub, ex, vk, tot;
    mpfr_init2(hp, PREC); mpfr_init2(v_lo, PREC); mpfr_init2(v_hi, PREC);
    mpfr_init2(e4_lo, PREC); mpfr_init2(s_ub, PREC); mpfr_init2(a_lo, PREC);
    mpfr_init2(t1, PREC); mpfr_init2(t2, PREC); mpfr_init2(phi_ub, PREC);
    mpfr_init2(ex, PREC); mpfr_init2(vk, PREC); mpfr_init2(tot, PREC);

    mpfr_set_ui(hp, 1, MPFR_RNDU); mpfr_div_ui(hp, hp, 32, MPFR_RNDU); /* 64 * 1/32 = 2.0 */
    mpfr_set_ui(tot, 0, MPFR_RNDU);
    for (int j = 0; j < 64; j++) {
        mpfr_set_ui(v_lo, (unsigned long)j, MPFR_RNDD); mpfr_div_ui(v_lo, v_lo, 32, MPFR_RNDD);
        mpfr_set_ui(v_hi, (unsigned long)(j + 1), MPFR_RNDU); mpfr_div_ui(v_hi, v_hi, 32, MPFR_RNDU);
        mpfr_mul_ui(e4_lo, v_lo, 4, MPFR_RNDD); mpfr_exp(e4_lo, e4_lo, MPFR_RNDD);
        mpfr_set_ui(s_ub, 0, MPFR_RNDU);
        for (int n = 1; n <= DH_NMAX; n++) {
            if (n % 5 == 0) continue;
            mpfr_mul_ui(a_lo, dh_pi5.lo, (unsigned long)n * (unsigned long)n, MPFR_RNDD);
            mpfr_mul(a_lo, a_lo, e4_lo, MPFR_RNDD);
            if (mpfr_cmp_ui(a_lo, 400) > 0) break;
            mpfr_neg(t2, a_lo, MPFR_RNDU); mpfr_exp(t2, t2, MPFR_RNDU);
            mpfr_mul_ui(t2, t2, (unsigned long)n, MPFR_RNDU); /* |c_n| <= 1 */
            mpfr_add(s_ub, s_ub, t2, MPFR_RNDU);
        }
        mpfr_mul_ui(phi_ub, v_hi, 3, MPFR_RNDU); mpfr_exp(phi_ub, phi_ub, MPFR_RNDU);
        mpfr_mul_ui(phi_ub, phi_ub, 8, MPFR_RNDU);
        mpfr_mul(phi_ub, phi_ub, s_ub, MPFR_RNDU);
        mpfr_set_str(t1, "1e-300", 10, MPFR_RNDU);
        mpfr_add(phi_ub, phi_ub, t1, MPFR_RNDU);

        mpfr_mul(ex, v_hi, v_hi, MPFR_RNDU); mpfr_mul(ex, ex, t_hi, MPFR_RNDU);
        mpfr_mul(t1, y_hi, v_hi, MPFR_RNDU); mpfr_add(ex, ex, t1, MPFR_RNDU);
        mpfr_exp(ex, ex, MPFR_RNDU);

        mpfr_set_ui(vk, 1, MPFR_RNDU);
        for (int p = 0; p < k_order; p++) mpfr_mul(vk, vk, v_hi, MPFR_RNDU);
        mpfr_mul(t1, hp, vk, MPFR_RNDU); mpfr_mul(t1, t1, ex, MPFR_RNDU); mpfr_mul(t1, t1, phi_ub, MPFR_RNDU);
        mpfr_add(tot, tot, t1, MPFR_RNDU);
    }
    mpfr_set_str(t1, "1e-100", 10, MPFR_RNDU);
    mpfr_add(out, tot, t1, MPFR_RNDU);

    mpfr_clear(hp); mpfr_clear(v_lo); mpfr_clear(v_hi); mpfr_clear(e4_lo);
    mpfr_clear(s_ub); mpfr_clear(a_lo); mpfr_clear(t1); mpfr_clear(t2);
    mpfr_clear(phi_ub); mpfr_clear(ex); mpfr_clear(vk); mpfr_clear(tot);
}

static void eval_dh_real_deriv(iv_t *out, const iv_t *t, const iv_t *z, int deriv) {
    iv_t sum, v2, tv2, etv2, w, zv, trig, term, zero;
    iv_init(&sum); iv_init(&v2); iv_init(&tv2); iv_init(&etv2);
    iv_init(&w); iv_init(&zv); iv_init(&trig); iv_init(&term); iv_init(&zero);
    iv_set_si(&sum, 0); iv_set_si(&zero, 0);

    for (int i = 0; i <= DH_N; i++) {
        iv_mul(&v2, &dh_v[i], &dh_v[i]);
        iv_mul(&tv2, t, &v2);
        iv_exp(&etv2, &tv2);
        iv_mul(&w, &etv2, &dh_phi_h[i]);
        iv_mul(&zv, z, &dh_v[i]);
        if (deriv == 0) {
            iv_cos_narrow(&trig, &zv); iv_mul(&term, &w, &trig);
        } else if (deriv == 1) {
            iv_sin_narrow(&trig, &zv); iv_mul(&term, &w, &dh_v[i]); iv_mul(&term, &term, &trig); iv_neg(&term, &term);
        } else if (deriv == 2) {
            iv_cos_narrow(&trig, &zv); iv_mul(&term, &w, &v2); iv_mul(&term, &term, &trig); iv_neg(&term, &term);
        } else {
            iv_sin_narrow(&trig, &zv); iv_mul(&term, &w, &v2); iv_mul(&term, &term, &dh_v[i]); iv_mul(&term, &term, &trig);
        }
        iv_add(&sum, &sum, &term);
    }
    mpfr_t err; mpfr_init2(err, PREC);
    dh_quad_err_ub(err, t, z, &zero);
    iv_bloat(&sum, err);
    iv_set(out, &sum);
    mpfr_clear(err);
    iv_clear(&sum); iv_clear(&v2); iv_clear(&tv2); iv_clear(&etv2);
    iv_clear(&w); iv_clear(&zv); iv_clear(&trig); iv_clear(&term); iv_clear(&zero);
}

static void eval_dh_cplx_deriv(civ_t *out, const iv_t *t, const civ_t *z, int deriv) {
    iv_t sre, sim, v2, tv2, etv2, w, xv, yv, cx, sx, chy, shy, tr, ti, tmp;
    iv_init(&sre); iv_init(&sim); iv_init(&v2); iv_init(&tv2); iv_init(&etv2);
    iv_init(&w); iv_init(&xv); iv_init(&yv); iv_init(&cx); iv_init(&sx);
    iv_init(&chy); iv_init(&shy); iv_init(&tr); iv_init(&ti); iv_init(&tmp);
    iv_set_si(&sre, 0); iv_set_si(&sim, 0);

    for (int i = 0; i <= DH_N; i++) {
        iv_mul(&v2, &dh_v[i], &dh_v[i]);
        iv_mul(&tv2, t, &v2);
        iv_exp(&etv2, &tv2);
        iv_mul(&w, &etv2, &dh_phi_h[i]);
        iv_mul(&xv, &z->re, &dh_v[i]);
        iv_mul(&yv, &z->im, &dh_v[i]);
        iv_cos_narrow(&cx, &xv); iv_sin_narrow(&sx, &xv);
        iv_cosh(&chy, &yv); iv_sinh(&shy, &yv);
        if (deriv == 0) {
            iv_mul(&tr, &cx, &chy); iv_mul(&tr, &tr, &w);
            iv_mul(&ti, &sx, &shy); iv_mul(&ti, &ti, &w); iv_neg(&ti, &ti);
        } else if (deriv == 1) {
            iv_mul(&tmp, &w, &dh_v[i]);
            iv_mul(&tr, &sx, &chy); iv_mul(&tr, &tr, &tmp); iv_neg(&tr, &tr);
            iv_mul(&ti, &cx, &shy); iv_mul(&ti, &ti, &tmp); iv_neg(&ti, &ti);
        } else {
            iv_mul(&tmp, &w, &v2);
            iv_mul(&tr, &cx, &chy); iv_mul(&tr, &tr, &tmp); iv_neg(&tr, &tr);
            iv_mul(&ti, &sx, &shy); iv_mul(&ti, &ti, &tmp);
        }
        iv_add(&sre, &sre, &tr); iv_add(&sim, &sim, &ti);
    }
    mpfr_t err; mpfr_init2(err, PREC);
    dh_quad_err_ub(err, t, &z->re, &z->im);
    iv_bloat(&sre, err); iv_bloat(&sim, err);
    iv_set(&out->re, &sre); iv_set(&out->im, &sim);
    mpfr_clear(err);
    iv_clear(&sre); iv_clear(&sim); iv_clear(&v2); iv_clear(&tv2); iv_clear(&etv2);
    iv_clear(&w); iv_clear(&xv); iv_clear(&yv); iv_clear(&cx); iv_clear(&sx);
    iv_clear(&chy); iv_clear(&shy); iv_clear(&tr); iv_clear(&ti); iv_clear(&tmp);
}

/* ==================== Generic Mean-Value Banach/Krawczyk Certifier ==================== */
typedef void (*real_eval_fn)(iv_t *, const iv_t *, const iv_t *, int);
typedef void (*cplx_eval_fn)(civ_t *, const iv_t *, const civ_t *, int);
typedef void (*mk_bound_fn)(mpfr_t, const mpfr_t, const mpfr_t, int);

static void civ_mul(civ_t *r, const civ_t *a, const civ_t *b) {
    iv_t p1, p2, re, im;
    iv_init(&p1); iv_init(&p2); iv_init(&re); iv_init(&im);
    iv_mul(&p1, &a->re, &b->re); iv_mul(&p2, &a->im, &b->im); iv_sub(&re, &p1, &p2);
    iv_mul(&p1, &a->re, &b->im); iv_mul(&p2, &a->im, &b->re); iv_add(&im, &p1, &p2);
    iv_set(&r->re, &re); iv_set(&r->im, &im);
    iv_clear(&p1); iv_clear(&p2); iv_clear(&re); iv_clear(&im);
}

static int verify_cert_instance(
    real_eval_fn eval_r, cplx_eval_fn eval_c, mk_bound_fn mk_fn,
    const iv_t *sota_lb, const iv_t *sota_ub,
    const iv_t *t_lb, const iv_t *t_ub,
    const iv_t *t_eval, const iv_t *x0, const iv_t *y0, const iv_t *rho_off,
    const civ_t *A_off,
    const iv_t *t0, const iv_t *z0, const iv_t *rho_t, const iv_t *rho_z,
    const iv_t A_inv[2][2],
    char *reason_out, size_t rsz,
    char *qoff_out, char *q2d_out
) {
    if (!(mpfr_cmp(t_lb->lo, sota_lb->hi) > 0 && mpfr_cmp(t_ub->hi, sota_ub->lo) < 0 && mpfr_cmp(t_lb->hi, t_ub->lo) < 0)) {
        snprintf(reason_out, rsz, "SOTA strict inequality failed");
        return 0;
    }
    if (!(mpfr_cmp(t_eval->lo, t_lb->hi) <= 0 && mpfr_cmp(t_eval->hi, t_lb->lo) >= 0)) {
        snprintf(reason_out, rsz, "t_eval != t_lb");
        return 0;
    }
    iv_t y_min; iv_init(&y_min); iv_sub(&y_min, y0, rho_off);
    int y_pos = (mpfr_sgn(y_min.lo) > 0);
    iv_clear(&y_min);
    if (!y_pos) {
        snprintf(reason_out, rsz, "off-axis disc touches real axis");
        return 0;
    }

    /* PART A: 100% Unconditional Complex-Disc Banach Contraction */
    civ_t z_pt, H_pt, H1_pt, H2_pt, AH0, AH1, AH2, I_m_AH1;
    iv_init(&z_pt.re); iv_init(&z_pt.im);
    iv_init(&H_pt.re); iv_init(&H_pt.im); iv_init(&H1_pt.re); iv_init(&H1_pt.im);
    iv_init(&H2_pt.re); iv_init(&H2_pt.im); iv_init(&AH0.re); iv_init(&AH0.im);
    iv_init(&AH1.re); iv_init(&AH1.im); iv_init(&AH2.re); iv_init(&AH2.im);
    iv_init(&I_m_AH1.re); iv_init(&I_m_AH1.im);
    iv_set(&z_pt.re, x0); iv_set(&z_pt.im, y0);

    eval_c(&H_pt, t_eval, &z_pt, 0);
    eval_c(&H1_pt, t_eval, &z_pt, 1);
    eval_c(&H2_pt, t_eval, &z_pt, 2);

    civ_mul(&AH0, A_off, &H_pt);
    civ_mul(&AH1, A_off, &H1_pt);
    civ_mul(&AH2, A_off, &H2_pt);
    iv_t one; iv_init(&one); iv_set_si(&one, 1);
    iv_sub(&I_m_AH1.re, &one, &AH1.re);
    iv_neg(&I_m_AH1.im, &AH1.im);

    mpfr_t y_abs, M3_off, n_AH0, n_ImAH1, n_AH2, n_Aoff, q_off, k_rad, tmp, mp_one;
    mpfr_init2(y_abs, PREC); mpfr_init2(M3_off, PREC);
    mpfr_init2(n_AH0, PREC); mpfr_init2(n_ImAH1, PREC); mpfr_init2(n_AH2, PREC);
    mpfr_init2(n_Aoff, PREC); mpfr_init2(q_off, PREC); mpfr_init2(k_rad, PREC);
    mpfr_init2(tmp, PREC); mpfr_init2(mp_one, PREC); mpfr_set_si(mp_one, 1, MPFR_RNDN);

    iv_abs_ub(y_abs, y0); mpfr_add(y_abs, y_abs, rho_off->hi, MPFR_RNDU);
    mk_fn(M3_off, t_eval->hi, y_abs, 3);

    civ_abs_ub(n_AH0, &AH0);
    civ_abs_ub(n_ImAH1, &I_m_AH1);
    civ_abs_ub(n_AH2, &AH2);
    civ_abs_ub(n_Aoff, A_off);

    /* q_off = |1 - A*H'(z0)| + |A*H''(z0)|*rho + 0.5*|A|*M3*rho^2 */
    mpfr_mul(q_off, n_AH2, rho_off->hi, MPFR_RNDU);
    mpfr_add(q_off, q_off, n_ImAH1, MPFR_RNDU);
    mpfr_mul(tmp, n_Aoff, M3_off, MPFR_RNDU);
    mpfr_mul(tmp, tmp, rho_off->hi, MPFR_RNDU);
    mpfr_mul(tmp, tmp, rho_off->hi, MPFR_RNDU);
    mpfr_div_2ui(tmp, tmp, 1, MPFR_RNDU);
    mpfr_add(q_off, q_off, tmp, MPFR_RNDU);

    mpfr_mul(k_rad, q_off, rho_off->hi, MPFR_RNDU);
    mpfr_add(k_rad, k_rad, n_AH0, MPFR_RNDU);

    int off_ok = (mpfr_cmp(q_off, mp_one) < 0 && mpfr_cmp(k_rad, rho_off->lo) < 0);
    if (qoff_out) mpfr_snprintf(qoff_out, 32, "%.3Re", q_off);

    iv_clear(&z_pt.re); iv_clear(&z_pt.im);
    iv_clear(&H_pt.re); iv_clear(&H_pt.im); iv_clear(&H1_pt.re); iv_clear(&H1_pt.im);
    iv_clear(&H2_pt.re); iv_clear(&H2_pt.im); iv_clear(&AH0.re); iv_clear(&AH0.im);
    iv_clear(&AH1.re); iv_clear(&AH1.im); iv_clear(&AH2.re); iv_clear(&AH2.im);
    iv_clear(&I_m_AH1.re); iv_clear(&I_m_AH1.im);
    mpfr_clear(y_abs); mpfr_clear(M3_off); mpfr_clear(n_AH0); mpfr_clear(n_ImAH1);
    mpfr_clear(n_AH2); mpfr_clear(n_Aoff); mpfr_clear(k_rad);

    if (!off_ok) {
        mpfr_snprintf(reason_out, rsz, "Complex Banach LB failed (q=%.3Re)", q_off);
        mpfr_clear(q_off); mpfr_clear(tmp); mpfr_clear(mp_one); iv_clear(&one);
        return 0;
    }

    /* PART B: 2D Real Krawczyk via Mean-Value Taylor */
    iv_t t_box; iv_init(&t_box); iv_set(&t_box, t0); iv_bloat(&t_box, rho_t->hi);
    if (!(mpfr_cmp(t_box.lo, t_lb->hi) > 0 && mpfr_cmp(t_box.hi, t_ub->lo) < 0)) {
        snprintf(reason_out, rsz, "2D box outside (t_lb, t_ub)");
        iv_clear(&t_box); iv_clear(&one); mpfr_clear(q_off); mpfr_clear(tmp); mpfr_clear(mp_one);
        return 0;
    }

    iv_t G0, G1, H2r, H3r, JH1, JH2, JH3, nJH2, nJH3;
    iv_init(&G0); iv_init(&G1); iv_init(&H2r); iv_init(&H3r);
    iv_init(&JH1); iv_init(&JH2); iv_init(&JH3); iv_init(&nJH2); iv_init(&nJH3);
    eval_r(&G0, t0, z0, 0);
    eval_r(&G1, t0, z0, 1);
    eval_r(&H2r, t0, z0, 2);
    eval_r(&H3r, t0, z0, 3);

    mpfr_t M2, M3, M4, M5, r1, r2, r3, mp_zero;
    mpfr_init2(M2, PREC); mpfr_init2(M3, PREC); mpfr_init2(M4, PREC); mpfr_init2(M5, PREC);
    mpfr_init2(r1, PREC); mpfr_init2(r2, PREC); mpfr_init2(r3, PREC);
    mpfr_init2(mp_zero, PREC); mpfr_set_ui(mp_zero, 0, MPFR_RNDN);
    mk_fn(M2, t_box.hi, mp_zero, 2);
    mk_fn(M3, t_box.hi, mp_zero, 3);
    mk_fn(M4, t_box.hi, mp_zero, 4);
    mk_fn(M5, t_box.hi, mp_zero, 5);

    mpfr_mul(r1, M3, rho_t->hi, MPFR_RNDU); mpfr_mul(tmp, M2, rho_z->hi, MPFR_RNDU); mpfr_add(r1, r1, tmp, MPFR_RNDU);
    mpfr_mul(r2, M4, rho_t->hi, MPFR_RNDU); mpfr_mul(tmp, M3, rho_z->hi, MPFR_RNDU); mpfr_add(r2, r2, tmp, MPFR_RNDU);
    mpfr_mul(r3, M5, rho_t->hi, MPFR_RNDU); mpfr_mul(tmp, M4, rho_z->hi, MPFR_RNDU); mpfr_add(r3, r3, tmp, MPFR_RNDU);

    iv_set(&JH1, &G1);  iv_bloat(&JH1, r1);
    iv_set(&JH2, &H2r); iv_bloat(&JH2, r2);
    iv_set(&JH3, &H3r); iv_bloat(&JH3, r3);
    iv_neg(&nJH2, &JH2); iv_neg(&nJH3, &JH3);

    int nondeg = (mpfr_sgn(JH2.lo) > 0 || mpfr_sgn(JH2.hi) < 0);
    if (!nondeg) {
        snprintf(reason_out, rsz, "H'' contains 0 on 2D box");
        iv_clear(&t_box); iv_clear(&one); iv_clear(&G0); iv_clear(&G1); iv_clear(&H2r); iv_clear(&H3r);
        iv_clear(&JH1); iv_clear(&JH2); iv_clear(&JH3); iv_clear(&nJH2); iv_clear(&nJH3);
        mpfr_clear(M2); mpfr_clear(M3); mpfr_clear(M4); mpfr_clear(M5);
        mpfr_clear(r1); mpfr_clear(r2); mpfr_clear(r3); mpfr_clear(mp_zero);
        mpfr_clear(q_off); mpfr_clear(tmp); mpfr_clear(mp_one);
        return 0;
    }

    iv_t M[2][2], st, sz, u1, u2;
    for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) iv_init(&M[i][j]);
    iv_init(&st); iv_init(&sz); iv_init(&u1); iv_init(&u2);

    iv_mul(&u1, &A_inv[0][0], &nJH2); iv_mul(&u2, &A_inv[0][1], &nJH3); iv_add(&M[0][0], &u1, &u2); iv_sub(&M[0][0], &one, &M[0][0]);
    iv_mul(&u1, &A_inv[0][0], &JH1);  iv_mul(&u2, &A_inv[0][1], &JH2);  iv_add(&M[0][1], &u1, &u2); iv_neg(&M[0][1], &M[0][1]);
    iv_mul(&u1, &A_inv[1][0], &nJH2); iv_mul(&u2, &A_inv[1][1], &nJH3); iv_add(&M[1][0], &u1, &u2); iv_neg(&M[1][0], &M[1][0]);
    iv_mul(&u1, &A_inv[1][0], &JH1);  iv_mul(&u2, &A_inv[1][1], &JH2);  iv_add(&M[1][1], &u1, &u2); iv_sub(&M[1][1], &one, &M[1][1]);
    iv_mul(&u1, &A_inv[0][0], &G0); iv_mul(&u2, &A_inv[0][1], &G1); iv_add(&st, &u1, &u2);
    iv_mul(&u1, &A_inv[1][0], &G0); iv_mul(&u2, &A_inv[1][1], &G1); iv_add(&sz, &u1, &u2);

    mpfr_t a00, a01, a10, a11, ast, asz, kt, kz, q0, q1, q2d;
    mpfr_init2(a00, PREC); mpfr_init2(a01, PREC); mpfr_init2(a10, PREC); mpfr_init2(a11, PREC);
    mpfr_init2(ast, PREC); mpfr_init2(asz, PREC); mpfr_init2(kt, PREC); mpfr_init2(kz, PREC);
    mpfr_init2(q0, PREC); mpfr_init2(q1, PREC); mpfr_init2(q2d, PREC);

    iv_abs_ub(a00, &M[0][0]); iv_abs_ub(a01, &M[0][1]);
    iv_abs_ub(a10, &M[1][0]); iv_abs_ub(a11, &M[1][1]);
    iv_abs_ub(ast, &st); iv_abs_ub(asz, &sz);

    mpfr_add(q0, a00, a01, MPFR_RNDU);
    mpfr_add(q1, a10, a11, MPFR_RNDU);
    mpfr_set(q2d, mpfr_cmp(q0, q1) > 0 ? q0 : q1, MPFR_RNDU);

    mpfr_mul(kt, a00, rho_t->hi, MPFR_RNDU); mpfr_mul(tmp, a01, rho_z->hi, MPFR_RNDU);
    mpfr_add(kt, kt, tmp, MPFR_RNDU); mpfr_add(kt, kt, ast, MPFR_RNDU);
    mpfr_mul(kz, a10, rho_t->hi, MPFR_RNDU); mpfr_mul(tmp, a11, rho_z->hi, MPFR_RNDU);
    mpfr_add(kz, kz, tmp, MPFR_RNDU); mpfr_add(kz, kz, asz, MPFR_RNDU);

    int dz_ok = (mpfr_cmp(q2d, mp_one) < 0 && mpfr_cmp(kt, rho_t->lo) < 0 && mpfr_cmp(kz, rho_z->lo) < 0);
    if (q2d_out) mpfr_snprintf(q2d_out, 32, "%.3Re", q2d);
    if (!dz_ok) mpfr_snprintf(reason_out, rsz, "2D Krawczyk failed (q2d=%.3Re)", q2d);
    else snprintf(reason_out, rsz, "PASS");

    for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) iv_clear(&M[i][j]);
    iv_clear(&st); iv_clear(&sz); iv_clear(&u1); iv_clear(&u2);
    iv_clear(&t_box); iv_clear(&one); iv_clear(&G0); iv_clear(&G1); iv_clear(&H2r); iv_clear(&H3r);
    iv_clear(&JH1); iv_clear(&JH2); iv_clear(&JH3); iv_clear(&nJH2); iv_clear(&nJH3);
    mpfr_clear(M2); mpfr_clear(M3); mpfr_clear(M4); mpfr_clear(M5);
    mpfr_clear(r1); mpfr_clear(r2); mpfr_clear(r3); mpfr_clear(mp_zero);
    mpfr_clear(q_off); mpfr_clear(tmp); mpfr_clear(mp_one);
    mpfr_clear(a00); mpfr_clear(a01); mpfr_clear(a10); mpfr_clear(a11);
    mpfr_clear(ast); mpfr_clear(asz); mpfr_clear(kt); mpfr_clear(kz);
    mpfr_clear(q0); mpfr_clear(q1); mpfr_clear(q2d);
    return dz_ok;
}

static int run_constant_verification(
    const char *cname, const char *cert_path, const char *receipt_path,
    real_eval_fn eval_r, cplx_eval_fn eval_c, mk_bound_fn mk_fn, const char *bad_z0_str
) {
    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    char *js = read_entire_file(cert_path);
    char sota_lb_s[256], sota_ub_s[256], t_lb_s[256], t_ub_s[256];
    char t0_s[256], z0_s[256], rhot_s[64], rhoz_s[64];
    char teval_s[256], x0_s[256], y0_s[256], rhooff_s[64];

    extract_json_str(js, "sota_lb", sota_lb_s, sizeof(sota_lb_s));
    extract_json_str(js, "sota_ub", sota_ub_s, sizeof(sota_ub_s));
    extract_json_str(js, "t_lb_decimal", t_lb_s, sizeof(t_lb_s));
    extract_json_str(js, "t_ub_decimal", t_ub_s, sizeof(t_ub_s));
    extract_json_str(js, "t0_decimal", t0_s, sizeof(t0_s));
    extract_json_str(js, "z0_decimal", z0_s, sizeof(z0_s));
    extract_json_str(js, "rho_t", rhot_s, sizeof(rhot_s));
    extract_json_str(js, "rho_z", rhoz_s, sizeof(rhoz_s));
    extract_json_str(js, "t_eval_decimal", teval_s, sizeof(teval_s));
    extract_json_str(js, "x0_decimal", x0_s, sizeof(x0_s));
    extract_json_str(js, "y0_decimal", y0_s, sizeof(y0_s));
    extract_json_str(js, "rho_box", rhooff_s, sizeof(rhooff_s));

    iv_t sota_lb, sota_ub, t_lb, t_ub, t0, z0, rho_t, rho_z, t_eval, x0, y0, rho_off;
    iv_t A_inv[2][2];
    civ_t A_off;
    iv_init(&sota_lb); iv_init(&sota_ub); iv_init(&t_lb); iv_init(&t_ub);
    iv_init(&t0); iv_init(&z0); iv_init(&rho_t); iv_init(&rho_z);
    iv_init(&t_eval); iv_init(&x0); iv_init(&y0); iv_init(&rho_off);
    iv_init(&A_off.re); iv_init(&A_off.im);
    for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) iv_init(&A_inv[i][j]);

    iv_set_str_dec(&sota_lb, sota_lb_s); iv_set_str_dec(&sota_ub, sota_ub_s);
    iv_set_str_dec(&t_lb, t_lb_s); iv_set_str_dec(&t_ub, t_ub_s);
    iv_set_str_dec(&t0, t0_s); iv_set_str_dec(&z0, z0_s);
    iv_set_str_dec(&rho_t, rhot_s); iv_set_str_dec(&rho_z, rhoz_s);
    iv_set_str_dec(&t_eval, teval_s); iv_set_str_dec(&x0, x0_s);
    iv_set_str_dec(&y0, y0_s); iv_set_str_dec(&rho_off, rhooff_s);

    const char *p = strstr(js, "\"A_inv_J_rational\"");
    p = strchr(p, ':');
    char num_s[512], den_s[512];
    for (int i = 0; i < 2; i++) {
        for (int j = 0; j < 2; j++) {
            extract_json_rat_pair_after(p, num_s, den_s, sizeof(num_s), &p);
            iv_set_rat_str(&A_inv[i][j], num_s, den_s);
        }
    }
    p = strstr(js, "\"A_inv_Hprime_re_rational\"");
    extract_json_rat_pair_after(strchr(p, ':'), num_s, den_s, sizeof(num_s), &p);
    iv_set_rat_str(&A_off.re, num_s, den_s);
    p = strstr(js, "\"A_inv_Hprime_im_rational\"");
    extract_json_rat_pair_after(strchr(p, ':'), num_s, den_s, sizeof(num_s), &p);
    iv_set_rat_str(&A_off.im, num_s, den_s);

    char reason[256], qoff_s[32], q2d_s[32];
    int ok = verify_cert_instance(eval_r, eval_c, mk_fn, &sota_lb, &sota_ub, &t_lb, &t_ub,
                                  &t_eval, &x0, &y0, &rho_off, &A_off,
                                  &t0, &z0, &rho_t, &rho_z, A_inv,
                                  reason, sizeof(reason), qoff_s, q2d_s);
    if (!ok) {
        fprintf(stderr, "[ENGINE 2 C99] %s MAIN FAILED: %s\n", cname, reason);
        return 1;
    }

    char r1[256], r2[256], r3[256], r4[256];
    iv_t tub_plus, eps100, tub_bad, eps102, zero, z0_bad;
    iv_init(&tub_plus); iv_init(&eps100); iv_init(&tub_bad); iv_init(&eps102);
    iv_init(&zero); iv_init(&z0_bad);
    iv_set_str_dec(&eps100, "1e-100"); iv_add(&tub_plus, &t_ub, &eps100);
    iv_set_str_dec(&eps102, "1e-102"); iv_add(&tub_bad, &t_lb, &eps102);
    iv_set_si(&zero, 0); iv_set_str_dec(&z0_bad, bad_z0_str);

    int nc1 = verify_cert_instance(eval_r, eval_c, mk_fn, &sota_lb, &sota_ub, &t_ub, &tub_plus,
                                   &t_ub, &x0, &y0, &rho_off, &A_off,
                                   &t0, &z0, &rho_t, &rho_z, A_inv, r1, sizeof(r1), NULL, NULL);
    int nc2 = verify_cert_instance(eval_r, eval_c, mk_fn, &sota_lb, &sota_ub, &t_lb, &tub_bad,
                                   &t_eval, &x0, &y0, &rho_off, &A_off,
                                   &t0, &z0, &rho_t, &rho_z, A_inv, r2, sizeof(r2), NULL, NULL);
    int nc3 = verify_cert_instance(eval_r, eval_c, mk_fn, &sota_lb, &sota_ub, &t_lb, &t_ub,
                                   &t_eval, &x0, &zero, &rho_off, &A_off,
                                   &t0, &z0, &rho_t, &rho_z, A_inv, r3, sizeof(r3), NULL, NULL);
    int nc4 = verify_cert_instance(eval_r, eval_c, mk_fn, &sota_lb, &sota_ub, &t_lb, &t_ub,
                                   &t_eval, &x0, &y0, &rho_off, &A_off,
                                   &t0, &z0_bad, &rho_t, &rho_z, A_inv, r4, sizeof(r4), NULL, NULL);

    if (nc1 || nc2 || nc3 || nc4) {
        fprintf(stderr, "[ENGINE 2 C99] %s NEGATIVE CONTROL FAILED: %d %d %d %d\n", cname, nc1, nc2, nc3, nc4);
        return 1;
    }

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double wall = (double)(ts1.tv_sec - ts0.tv_sec) + 1e-9 * (double)(ts1.tv_nsec - ts0.tv_nsec);

    FILE *rf = fopen(receipt_path, "w");
    if (rf) {
        fprintf(rf, "{\n");
        fprintf(rf, "  \"constant\": \"%s\",\n", cname);
        fprintf(rf, "  \"engine\": \"Engine 2: Standalone C99 + GNU libmpfr.so.6 1408-bit directed rounding + Analytic-Strip Poisson Summation\",\n");
        fprintf(rf, "  \"status\": \"PASS\",\n");
        fprintf(rf, "  \"off_axis_q_ub\": \"%s\",\n", qoff_s);
        fprintf(rf, "  \"krawczyk_2d_q_ub\": \"%s\",\n", q2d_s);
        fprintf(rf, "  \"negative_controls_rejected\": \"4/4\",\n");
        fprintf(rf, "  \"negative_controls\": [\n");
        fprintf(rf, "    {\"id\": \"NC1_off_axis_at_t_ub\", \"rejected\": true, \"detail\": \"%s\"},\n", r1);
        fprintf(rf, "    {\"id\": \"NC2_t_ub_below_tstar\", \"rejected\": true, \"detail\": \"%s\"},\n", r2);
        fprintf(rf, "    {\"id\": \"NC3_y0_zero_on_real_axis\", \"rejected\": true, \"detail\": \"%s\"},\n", r3);
        fprintf(rf, "    {\"id\": \"NC4_corrupted_z0\", \"rejected\": true, \"detail\": \"%s\"}\n", r4);
        fprintf(rf, "  ],\n");
        fprintf(rf, "  \"wall_seconds\": %.3f\n", wall);
        fprintf(rf, "}\n");
        fclose(rf);
    }
    printf("[ENGINE 2 C99 MPFR] %s PASS in %.2fs | 4/4 NCs rejected | q_off=%s, q2d=%s\n", cname, wall, qoff_s, q2d_s);

    free(js);
    iv_clear(&sota_lb); iv_clear(&sota_ub); iv_clear(&t_lb); iv_clear(&t_ub);
    iv_clear(&t0); iv_clear(&z0); iv_clear(&rho_t); iv_clear(&rho_z);
    iv_clear(&t_eval); iv_clear(&x0); iv_clear(&y0); iv_clear(&rho_off);
    iv_clear(&A_off.re); iv_clear(&A_off.im);
    for (int i = 0; i < 2; i++) for (int j = 0; j < 2; j++) iv_clear(&A_inv[i][j]);
    iv_clear(&tub_plus); iv_clear(&eps100); iv_clear(&tub_bad); iv_clear(&eps102);
    iv_clear(&zero); iv_clear(&z0_bad);
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "Usage: %s <certificates_dir>\n", argv[0]); return 2; }
    char p21b[512], r21b[512], p21c[512], r21c[512];
    snprintf(p21b, sizeof(p21b), "%s/c21b_double_wr_cert.json", argv[1]);
    snprintf(r21b, sizeof(r21b), "%s/c21b_engine2_c99_receipt.json", argv[1]);
    snprintf(p21c, sizeof(p21c), "%s/c21c_double_wr_cert.json", argv[1]);
    snprintf(r21c, sizeof(r21c), "%s/c21c_engine2_c99_receipt.json", argv[1]);

    init_q15_grid();
    if (run_constant_verification("C_21b", p21b, r21b, eval_q15_real_deriv, eval_q15_cplx_deriv, q15_global_Mk_ub, "30.43468") != 0)
        return 1;

    init_dh_grid();
    if (run_constant_verification("C_21c", p21c, r21c, eval_dh_real_deriv, eval_dh_cplx_deriv, dh_global_Mk_ub, "480.691") != 0)
        return 1;

    printf("C21B_C21C_ENGINE2_C99_MPFR_CERTIFIED_OK\n");
    return 0;
}
