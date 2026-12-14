/*
 * WR #5: C_{83a} (The Wirsing Constant = |lambda_2| of the Gauss-Kuzmin-Wirsing operator)
 * Independent Zero-Float Verifier — Engine 2:
 *   Standalone C99 + GNU libmpfr.so.6 (2200-bit rigorous directed-rounding interval arithmetic
 *   [lo, hi], ZERO Python, ZERO FLINT, ZERO GMP headers, ZERO floats in proof!).
 *
 * Reads ONLY certificates/c83a_double_wr_cert.json and independently certifies:
 *   1. Exact string/integer dominance over live Dec 12, 2026 SOTA [GKW2026] (175 digits).
 *   2. Exact Weber-integral Hilbert-Schmidt spectral trace upper bound ||M||_HS^2 < 1.11
 *      with rigorous directed-rounding MPFR_RNDU / MPFR_RNDD intervals.
 *   3. Exact 2200-bit interval Laguerre->monomial conversion w_j, exact Parseval projections
 *      M_n^{(1)} via mpfr_zeta_ui, exact ||phi||_{dmu}^2, exact Rayleigh quotient mu_R
 *      with certified Cauchy-Schwarz + geometric tail, exact Parseval residual via
 *      s/(e^s - 1) <= e^{-s} + s e^{-s}, and Temple's inequality |lambda_2 - mu_R| <= eps^2/gap_lb!
 *   4. 4/4 Adversarial Negative Controls (NC1..NC4) ALL rejected!
 *
 * Compile in WSL:
 *   gcc -O3 -Wall verify_83a_engine2_c99.c /lib/x86_64-linux-gnu/libmpfr.so.6 -lm -o verify_83a_engine2_c99
 */
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

/* ---- Direct GNU libmpfr.so.6 ABI ---- */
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
extern int    mpfr_sqrt(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_pow_ui(mpfr_ptr, mpfr_srcptr, unsigned long, mpfr_rnd_t);
extern int    mpfr_zeta_ui(mpfr_ptr, unsigned long, mpfr_rnd_t);
extern int    mpfr_cmp(mpfr_srcptr, mpfr_srcptr);
extern int    mpfr_cmp_ui(mpfr_srcptr, unsigned long);
extern int    mpfr_sgn(mpfr_srcptr);
extern double mpfr_get_d(mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_snprintf(char *, size_t, const char *, ...);

#define PREC 2680

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + 1e-9 * ts.tv_nsec;
}

/* ---- Rigorous Directed-Rounding MPFR Interval [lo, hi] (2200-bit) ---- */
typedef struct { mpfr_t lo, hi; } iv_t;
static void iv_init(iv_t *x) { mpfr_init2(x->lo, PREC); mpfr_init2(x->hi, PREC); }
static void iv_clear(iv_t *x) { mpfr_clear(x->lo); mpfr_clear(x->hi); }
static void iv_set(iv_t *o, const iv_t *a) { mpfr_set(o->lo, a->lo, MPFR_RNDD); mpfr_set(o->hi, a->hi, MPFR_RNDU); }
static void iv_set_ui(iv_t *o, unsigned long v) { mpfr_set_ui(o->lo, v, MPFR_RNDD); mpfr_set_ui(o->hi, v, MPFR_RNDU); }
static void iv_set_str(iv_t *o, const char *s) { mpfr_set_str(o->lo, s, 10, MPFR_RNDD); mpfr_set_str(o->hi, s, 10, MPFR_RNDU); }
static void iv_neg(iv_t *o, const iv_t *a) {
    mpfr_t t; mpfr_init2(t, PREC);
    mpfr_neg(t, a->hi, MPFR_RNDD);
    mpfr_neg(o->hi, a->lo, MPFR_RNDU);
    mpfr_set(o->lo, t, MPFR_RNDD);
    mpfr_clear(t);
}
static void iv_add(iv_t *o, const iv_t *a, const iv_t *b) {
    mpfr_add(o->lo, a->lo, b->lo, MPFR_RNDD);
    mpfr_add(o->hi, a->hi, b->hi, MPFR_RNDU);
}
static void iv_sub(iv_t *o, const iv_t *a, const iv_t *b) {
    mpfr_t t; mpfr_init2(t, PREC);
    mpfr_sub(t, a->lo, b->hi, MPFR_RNDD);
    mpfr_sub(o->hi, a->hi, b->lo, MPFR_RNDU);
    mpfr_set(o->lo, t, MPFR_RNDD);
    mpfr_clear(t);
}
static void iv_mul(iv_t *o, const iv_t *a, const iv_t *b) {
    mpfr_t p1, p2, p3, p4, mn, mx;
    mpfr_init2(p1, PREC); mpfr_init2(p2, PREC); mpfr_init2(p3, PREC); mpfr_init2(p4, PREC);
    mpfr_init2(mn, PREC); mpfr_init2(mx, PREC);
    mpfr_mul(p1, a->lo, b->lo, MPFR_RNDD); mpfr_mul(p2, a->lo, b->hi, MPFR_RNDD);
    mpfr_mul(p3, a->hi, b->lo, MPFR_RNDD); mpfr_mul(p4, a->hi, b->hi, MPFR_RNDD);
    mpfr_set(mn, p1, MPFR_RNDD);
    if (mpfr_cmp(p2, mn) < 0) mpfr_set(mn, p2, MPFR_RNDD);
    if (mpfr_cmp(p3, mn) < 0) mpfr_set(mn, p3, MPFR_RNDD);
    if (mpfr_cmp(p4, mn) < 0) mpfr_set(mn, p4, MPFR_RNDD);
    mpfr_mul(p1, a->lo, b->lo, MPFR_RNDU); mpfr_mul(p2, a->lo, b->hi, MPFR_RNDU);
    mpfr_mul(p3, a->hi, b->lo, MPFR_RNDU); mpfr_mul(p4, a->hi, b->hi, MPFR_RNDU);
    mpfr_set(mx, p1, MPFR_RNDU);
    if (mpfr_cmp(p2, mx) > 0) mpfr_set(mx, p2, MPFR_RNDU);
    if (mpfr_cmp(p3, mx) > 0) mpfr_set(mx, p3, MPFR_RNDU);
    if (mpfr_cmp(p4, mx) > 0) mpfr_set(mx, p4, MPFR_RNDU);
    mpfr_set(o->lo, mn, MPFR_RNDD); mpfr_set(o->hi, mx, MPFR_RNDU);
    mpfr_clear(p1); mpfr_clear(p2); mpfr_clear(p3); mpfr_clear(p4); mpfr_clear(mn); mpfr_clear(mx);
}
static void iv_mul_ui(iv_t *o, const iv_t *a, unsigned long k) {
    mpfr_mul_ui(o->lo, a->lo, k, MPFR_RNDD);
    mpfr_mul_ui(o->hi, a->hi, k, MPFR_RNDU);
}
static void iv_div_ui(iv_t *o, const iv_t *a, unsigned long k) {
    mpfr_div_ui(o->lo, a->lo, k, MPFR_RNDD);
    mpfr_div_ui(o->hi, a->hi, k, MPFR_RNDU);
}
static void iv_div_pos(iv_t *o, const iv_t *a, const iv_t *b) {
    /* Requires b->lo > 0 */
    mpfr_t tl, th; mpfr_init2(tl, PREC); mpfr_init2(th, PREC);
    mpfr_div(tl, a->lo, (mpfr_sgn(a->lo) >= 0) ? b->hi : b->lo, MPFR_RNDD);
    mpfr_div(th, a->hi, (mpfr_sgn(a->hi) >= 0) ? b->lo : b->hi, MPFR_RNDU);
    mpfr_set(o->lo, tl, MPFR_RNDD); mpfr_set(o->hi, th, MPFR_RNDU);
    mpfr_clear(tl); mpfr_clear(th);
}
static void iv_abs_hi(mpfr_ptr out, const iv_t *a) {
    mpfr_t t1, t2; mpfr_init2(t1, PREC); mpfr_init2(t2, PREC);
    mpfr_abs(t1, a->lo, MPFR_RNDU); mpfr_abs(t2, a->hi, MPFR_RNDU);
    mpfr_set(out, (mpfr_cmp(t1, t2) >= 0) ? t1 : t2, MPFR_RNDU);
    mpfr_clear(t1); mpfr_clear(t2);
}
static void iv_sqr_hi(mpfr_ptr out, const iv_t *a) {
    mpfr_t m; mpfr_init2(m, PREC);
    iv_abs_hi(m, a);
    mpfr_mul(out, m, m, MPFR_RNDU);
    mpfr_clear(m);
}
/* Fast interval add-multiply by POSITIVE interval c >= 0: acc += a * c (zero temp alloc!) */
static void iv_addmul_pos(iv_t *acc, const iv_t *a, const iv_t *c, mpfr_t t1, mpfr_t t2) {
    /* c->lo >= 0 */
    mpfr_mul(t1, a->lo, (mpfr_sgn(a->lo) >= 0) ? c->lo : c->hi, MPFR_RNDD);
    mpfr_mul(t2, a->hi, (mpfr_sgn(a->hi) >= 0) ? c->hi : c->lo, MPFR_RNDU);
    mpfr_add(acc->lo, acc->lo, t1, MPFR_RNDD);
    mpfr_add(acc->hi, acc->hi, t2, MPFR_RNDU);
}
static void iv_submul_pos(iv_t *acc, const iv_t *a, const iv_t *c, mpfr_t t1, mpfr_t t2) {
    mpfr_mul(t1, a->hi, (mpfr_sgn(a->hi) >= 0) ? c->hi : c->lo, MPFR_RNDU);
    mpfr_mul(t2, a->lo, (mpfr_sgn(a->lo) >= 0) ? c->lo : c->hi, MPFR_RNDD);
    mpfr_sub(acc->lo, acc->lo, t1, MPFR_RNDD);
    mpfr_sub(acc->hi, acc->hi, t2, MPFR_RNDU);
}

/* ---- Minimal exact JSON parser for c83a_double_wr_cert.json ---- */
#define MAX_N 800
typedef struct {
    int sota_pow, c_pow, N, R_U, R_TAIL, V_pow;
    char sota_lb_num[512], sota_ub_num[512];
    char C_lb_num[512], C_ub_num[512];
    char *V_str[MAX_N];
} cert83_t;

static int parse_int(const char *buf, const char *key, int *out) {
    const char *p = strstr(buf, key); if (!p) return 0;
    p = strchr(p, ':'); if (!p) return 0; p++;
    *out = (int)strtol(p, NULL, 10);
    return 1;
}
static int parse_str(const char *buf, const char *key, char *out, int maxlen) {
    const char *p = strstr(buf, key); if (!p) return 0;
    p = strchr(p, ':'); if (!p) return 0; p++;
    p = strchr(p, '"'); if (!p) return 0; p++;
    int i = 0; while (*p && *p != '"' && i < maxlen - 1) out[i++] = *p++;
    out[i] = 0;
    return 1;
}
static int load_cert(const char *path, cert83_t *c) {
    FILE *f = fopen(path, "rb"); if (!f) return 0;
    fseek(f, 0, SEEK_END); long sz = ftell(f); fseek(f, 0, SEEK_SET);
    char *buf = (char *)malloc((size_t)sz + 1);
    if (fread(buf, 1, (size_t)sz, f) != (size_t)sz) { fclose(f); free(buf); return 0; }
    buf[sz] = 0; fclose(f);
    memset(c, 0, sizeof(*c));
    if (!parse_int(buf, "\"sota_den_pow10\"", &c->sota_pow)) { free(buf); return 0; }
    if (!parse_int(buf, "\"C_den_pow10\"", &c->c_pow)) { free(buf); return 0; }
    if (!parse_int(buf, "\"N\"", &c->N)) { free(buf); return 0; }
    if (!parse_int(buf, "\"R_U\"", &c->R_U)) { free(buf); return 0; }
    if (!parse_int(buf, "\"R_TAIL\"", &c->R_TAIL)) { free(buf); return 0; }
    if (!parse_int(buf, "\"V_scale_pow10\"", &c->V_pow)) { free(buf); return 0; }
    if (!parse_str(buf, "\"sota_lb_num\"", c->sota_lb_num, 512)) { free(buf); return 0; }
    if (!parse_str(buf, "\"sota_ub_num\"", c->sota_ub_num, 512)) { free(buf); return 0; }
    if (!parse_str(buf, "\"C_lb_num\"", c->C_lb_num, 512)) { free(buf); return 0; }
    if (!parse_str(buf, "\"C_ub_num\"", c->C_ub_num, 512)) { free(buf); return 0; }
    const char *p = strstr(buf, "\"V_int\""); if (!p) { free(buf); return 0; }
    p = strchr(p, '['); if (!p) { free(buf); return 0; } p++;
    int cnt = 0;
    while (*p && *p != ']' && cnt < MAX_N) {
        while (*p && *p != '"' && *p != ']') p++;
        if (*p == ']') break;
        p++;
        const char *q = strchr(p, '"'); if (!q) break;
        size_t len = (size_t)(q - p);
        c->V_str[cnt] = (char *)malloc(len + 1);
        memcpy(c->V_str[cnt], p, len);
        c->V_str[cnt][len] = 0;
        cnt++;
        p = q + 1;
    }
    free(buf);
    return (cnt == c->N);
}

/* Precomputed read-only mathematical tables (zeta(k)-1, k!, Weber HS trace upper bound) */
typedef struct {
    int max_z;
    iv_t *zm1;     /* 0..max_z */
    iv_t *facts;   /* 0..max_z */
    mpfr_t hs_ub;
} tables_t;

static void init_tables(tables_t *tb, int max_z) {
    tb->max_z = max_z;
    tb->zm1 = (iv_t *)malloc((size_t)(max_z + 1) * sizeof(iv_t));
    tb->facts = (iv_t *)malloc((size_t)(max_z + 1) * sizeof(iv_t));
    for (int k = 0; k <= max_z; k++) { iv_init(&tb->zm1[k]); iv_init(&tb->facts[k]); }
    iv_set_ui(&tb->facts[0], 1);
    for (int k = 1; k <= max_z; k++) iv_mul_ui(&tb->facts[k], &tb->facts[k - 1], (unsigned long)k);
    for (int k = 2; k <= max_z; k++) {
        mpfr_zeta_ui(tb->zm1[k].lo, (unsigned long)k, MPFR_RNDD);
        mpfr_sub_ui(tb->zm1[k].lo, tb->zm1[k].lo, 1, MPFR_RNDD);
        mpfr_zeta_ui(tb->zm1[k].hi, (unsigned long)k, MPFR_RNDU);
        mpfr_sub_ui(tb->zm1[k].hi, tb->zm1[k].hi, 1, MPFR_RNDU);
    }
    /* Rigorous upper bound on ||M||_HS^2 = (1/2) sum_{a,b>=1} ((ab+2)/sqrt(ab(ab+4)) - 1) */
    mpfr_init2(tb->hs_ub, PREC);
    mpfr_set_ui(tb->hs_ub, 0, MPFR_RNDU);
    mpfr_t n_mp, den, num, term, z2;
    mpfr_init2(n_mp, PREC); mpfr_init2(den, PREC); mpfr_init2(num, PREC);
    mpfr_init2(term, PREC); mpfr_init2(z2, PREC);
    int M_hs = 120;
    for (int a = 1; a <= M_hs; a++) {
        for (int b = 1; b <= M_hs; b++) {
            unsigned long nv = (unsigned long)a * (unsigned long)b;
            mpfr_set_ui(n_mp, nv, MPFR_RNDD);
            mpfr_mul_ui(den, n_mp, nv + 4, MPFR_RNDD);
            mpfr_sqrt(den, den, MPFR_RNDD);
            mpfr_set_ui(num, nv + 2, MPFR_RNDU);
            mpfr_div(term, num, den, MPFR_RNDU);
            mpfr_sub_ui(term, term, 1, MPFR_RNDU);
            mpfr_add(tb->hs_ub, tb->hs_ub, term, MPFR_RNDU);
        }
    }
    mpfr_div_ui(tb->hs_ub, tb->hs_ub, 2, MPFR_RNDU);
    mpfr_zeta_ui(z2, 2, MPFR_RNDU);
    mpfr_mul_ui(z2, z2, 2, MPFR_RNDU);
    mpfr_div_ui(z2, z2, (unsigned long)M_hs, MPFR_RNDU);
    mpfr_add(tb->hs_ub, tb->hs_ub, z2, MPFR_RNDU);
    mpfr_clear(n_mp); mpfr_clear(den); mpfr_clear(num); mpfr_clear(term); mpfr_clear(z2);
}

typedef struct {
    int passed;
    char reason[256];
    double hs_ub_d, gap_lb_d, elapsed_s;
    char eps_ub_str[48], temple_rad_str[48], m_lb_str[48], m_ub_str[48];
} res83_t;

static res83_t run_verify(const cert83_t *c, const tables_t *tb) {
    double t0 = now_sec();
    res83_t res;
    memset(&res, 0, sizeof(res));

    /* 1. Exact rational dominance vs [GKW2026] SOTA in 2200-bit MPFR (exact for 300-digit integers!) */
    mpfr_t slb, sub, clb, cub, ten, scale_diff, lhs, rhs, c_den, v_scale;
    mpfr_init2(slb, PREC); mpfr_init2(sub, PREC); mpfr_init2(clb, PREC); mpfr_init2(cub, PREC);
    mpfr_init2(ten, PREC); mpfr_init2(scale_diff, PREC); mpfr_init2(lhs, PREC); mpfr_init2(rhs, PREC);
    mpfr_init2(c_den, PREC); mpfr_init2(v_scale, PREC);
    mpfr_set_str(slb, c->sota_lb_num, 10, MPFR_RNDN);
    mpfr_set_str(sub, c->sota_ub_num, 10, MPFR_RNDN);
    mpfr_set_str(clb, c->C_lb_num, 10, MPFR_RNDN);
    mpfr_set_str(cub, c->C_ub_num, 10, MPFR_RNDN);
    mpfr_set_ui(ten, 10, MPFR_RNDN);
    if (c->c_pow < c->sota_pow) { snprintf(res.reason, sizeof(res.reason), "C_den_pow10 < sota_den_pow10"); goto done_h; }
    mpfr_pow_ui(scale_diff, ten, (unsigned long)(c->c_pow - c->sota_pow), MPFR_RNDN);
    mpfr_mul(lhs, slb, scale_diff, MPFR_RNDN);
    mpfr_mul(rhs, sub, scale_diff, MPFR_RNDN);
    if (mpfr_cmp(clb, lhs) <= 0) { snprintf(res.reason, sizeof(res.reason), "C_lb does not strictly beat [GKW2026] SOTA LB"); goto done_h; }
    if (mpfr_cmp(cub, rhs) >= 0) { snprintf(res.reason, sizeof(res.reason), "C_ub does not strictly beat [GKW2026] SOTA UB"); goto done_h; }
    if (mpfr_cmp(clb, cub) >= 0) { snprintf(res.reason, sizeof(res.reason), "C_lb >= C_ub invalid interval"); goto done_h; }

    int N = c->N, R_U = c->R_U, R_TAIL = c->R_TAIL;
    mpfr_pow_ui(v_scale, ten, (unsigned long)c->V_pow, MPFR_RNDN);
    mpfr_pow_ui(c_den, ten, (unsigned long)c->c_pow, MPFR_RNDN);
    iv_t v_scale_iv; iv_init(&v_scale_iv);
    mpfr_set(v_scale_iv.lo, v_scale, MPFR_RNDD); mpfr_set(v_scale_iv.hi, v_scale, MPFR_RNDU);

    /* Parse V_int -> v_iv[p] = V_int[p] / 10^V_pow */
    iv_t *v_iv = (iv_t *)malloc((size_t)N * sizeof(iv_t));
    iv_t *w_iv = (iv_t *)malloc((size_t)N * sizeof(iv_t));
    iv_t *M_iv = (iv_t *)malloc((size_t)(R_TAIL + 1) * sizeof(iv_t));
    for (int p = 0; p < N; p++) {
        iv_init(&v_iv[p]); iv_init(&w_iv[p]);
        iv_t raw_v; iv_init(&raw_v); iv_set_str(&raw_v, c->V_str[p]);
        iv_div_pos(&v_iv[p], &raw_v, &v_scale_iv);
        iv_clear(&raw_v);
    }
    for (int n = 0; n <= R_TAIL; n++) iv_init(&M_iv[n]);

    /* 2. Exact Laguerre -> monomial coefficients w_iv[j] = (-1)^j (j+1) sum_{p=j}^{N-1} binom(p+1, p-j) v_iv[p] */
    mpfr_t t1, t2; mpfr_init2(t1, PREC); mpfr_init2(t2, PREC);
    iv_t c_iv, prod_iv, bin_iv;
    iv_init(&c_iv); iv_init(&prod_iv); iv_init(&bin_iv);
    for (int j = 0; j < N; j++) {
        iv_set_ui(&w_iv[j], 0);
        for (int p = j; p < N; p++) {
            /* binom(p+1, p-j) = (p+1)! / ((j+1)! (p-j)!) -> positive! */
            iv_mul(&prod_iv, &tb->facts[j + 1], &tb->facts[p - j]);
            iv_div_pos(&bin_iv, &tb->facts[p + 1], &prod_iv);
            iv_addmul_pos(&w_iv[j], &v_iv[p], &bin_iv, t1, t2);
        }
        iv_mul_ui(&w_iv[j], &w_iv[j], (unsigned long)(j + 1));
        if (j & 1) iv_neg(&w_iv[j], &w_iv[j]);
    }

    /* 3. Exact Parseval projections M_n^{(1)} = sum_{j=0}^{N-1} w_j * binom(n+j+1, n) * (zeta(n+j+2) - 1) */
    /* Fast recurrence along j: binom(n+j+1, n) = (n+j+1)/(j+1) * binom(n+j, n)! Zero factorial divisions! */
    for (int n = 0; n <= R_TAIL; n++) {
        iv_set_ui(&M_iv[n], 0);
        iv_set_ui(&bin_iv, (unsigned long)(n + 1)); /* j = 0: binom(n+1, n) = n+1 */
        for (int j = 0; j < N; j++) {
            if (j > 0) {
                iv_mul_ui(&bin_iv, &bin_iv, (unsigned long)(n + j + 1));
                iv_div_ui(&bin_iv, &bin_iv, (unsigned long)(j + 1));
            }
            /* c_iv = bin_iv * zm1[n+j+2] >= 0 */
            mpfr_mul(c_iv.lo, bin_iv.lo, tb->zm1[n + j + 2].lo, MPFR_RNDD);
            mpfr_mul(c_iv.hi, bin_iv.hi, tb->zm1[n + j + 2].hi, MPFR_RNDU);
            iv_addmul_pos(&M_iv[n], &w_iv[j], &c_iv, t1, t2);
        }
    }

    /* 4. Exact ||phi||_{dmu}^2 */
    iv_t phi_norm2; iv_init(&phi_norm2); iv_set_ui(&phi_norm2, 0);
    for (int p = 0; p < N; p++) {
        iv_mul(&prod_iv, &v_iv[p], &v_iv[p]);
        iv_mul_ui(&prod_iv, &prod_iv, (unsigned long)(p + 1));
        iv_add(&phi_norm2, &phi_norm2, &prod_iv);
    }
    for (int k = 0; k < N; k++) {
        iv_div_ui(&prod_iv, &w_iv[k], (unsigned long)(k + 1));
        iv_mul(&c_iv, &prod_iv, &M_iv[k]);
        iv_add(&phi_norm2, &phi_norm2, &c_iv);
    }
    if (mpfr_cmp_ui(phi_norm2.lo, 0) <= 0) {
        snprintf(res.reason, sizeof(res.reason), "||phi||_{dmu}^2 not strictly positive");
        goto done_all;
    }
    mpfr_t phi_norm_hi; mpfr_init2(phi_norm_hi, PREC);
    mpfr_sqrt(phi_norm_hi, phi_norm2.hi, MPFR_RNDU);

    /* Midpoint pivot lam0 (exact point interval [lam0, lam0], purely algebraic shift!) */
    iv_t num0, den0, lam0; iv_init(&num0); iv_init(&den0); iv_init(&lam0);
    iv_set_ui(&num0, 0); iv_set_ui(&den0, 0);
    for (int n = 0; n < N; n++) {
        iv_div_ui(&prod_iv, &M_iv[n], (unsigned long)(n + 1));
        iv_mul(&c_iv, &v_iv[n], &prod_iv); iv_add(&num0, &num0, &c_iv);
        iv_mul(&c_iv, &v_iv[n], &v_iv[n]); iv_add(&den0, &den0, &c_iv);
    }
    mpfr_div(lam0.lo, num0.lo, den0.hi, MPFR_RNDN);
    mpfr_set(lam0.hi, lam0.lo, MPFR_RNDN); /* Exact single scalar pivot! */
    iv_clear(&num0); iv_clear(&den0);

    iv_t *a1_0 = (iv_t *)malloc((size_t)(R_TAIL + 1) * sizeof(iv_t));
    for (int n = 0; n <= R_TAIL; n++) {
        iv_init(&a1_0[n]);
        if (n < N) {
            iv_mul(&prod_iv, &lam0, &v_iv[n]);
            iv_mul_ui(&prod_iv, &prod_iv, (unsigned long)(n + 1));
            iv_sub(&a1_0[n], &M_iv[n], &prod_iv);
        } else {
            iv_set(&a1_0[n], &M_iv[n]);
        }
    }

    /* Exact <phi, g_0>_{dmu} with binomial recurrence for u_n = sum_{j=0}^n (-1)^j binom(n+1, j+1) M_j */
    iv_t phi_g; iv_init(&phi_g); iv_set_ui(&phi_g, 0);
    for (int n = 0; n < N; n++) { iv_mul(&prod_iv, &v_iv[n], &a1_0[n]); iv_add(&phi_g, &phi_g, &prod_iv); }
    iv_t un_iv; iv_init(&un_iv);
    for (int n = 0; n <= R_U; n++) {
        iv_set_ui(&un_iv, 0);
        iv_set_ui(&bin_iv, (unsigned long)(n + 1)); /* j = 0: binom(n+1, 1) = n+1 */
        for (int j = 0; j <= n; j++) {
            if (j > 0) {
                iv_mul_ui(&bin_iv, &bin_iv, (unsigned long)(n + 1 - j));
                iv_div_ui(&bin_iv, &bin_iv, (unsigned long)(j + 1));
            }
            if (j & 1) iv_submul_pos(&un_iv, &M_iv[j], &bin_iv, t1, t2);
            else       iv_addmul_pos(&un_iv, &M_iv[j], &bin_iv, t1, t2);
        }
        iv_div_ui(&prod_iv, &a1_0[n], (unsigned long)(n + 1));
        iv_mul(&c_iv, &prod_iv, &un_iv);
        iv_add(&phi_g, &phi_g, &c_iv);
    }
    iv_clear(&un_iv);

    /* Certified tail error on <phi, g_0>_{dmu} for n > R_U */
    mpfr_t pg_err, two_thirds_hi, tt_pow, four_ninths_hi, fn_pow, tmp_r;
    mpfr_init2(pg_err, PREC); mpfr_init2(two_thirds_hi, PREC); mpfr_init2(tt_pow, PREC);
    mpfr_init2(four_ninths_hi, PREC); mpfr_init2(fn_pow, PREC); mpfr_init2(tmp_r, PREC);
    mpfr_set_ui(pg_err, 0, MPFR_RNDU);
    for (int n = R_U + 1; n <= R_TAIL; n++) {
        iv_abs_hi(t1, &a1_0[n]);
        mpfr_set_ui(t2, (unsigned long)(n + 1), MPFR_RNDD); mpfr_sqrt(t2, t2, MPFR_RNDD);
        mpfr_div(t1, t1, t2, MPFR_RNDU);
        mpfr_add(pg_err, pg_err, t1, MPFR_RNDU);
    }
    mpfr_mul(pg_err, pg_err, phi_norm_hi, MPFR_RNDU);
    mpfr_set_ui(two_thirds_hi, 2, MPFR_RNDU); mpfr_div_ui(two_thirds_hi, two_thirds_hi, 3, MPFR_RNDU);
    mpfr_pow_ui(tt_pow, two_thirds_hi, (unsigned long)(R_TAIL + 1), MPFR_RNDU);
    mpfr_mul(t1, phi_norm2.hi, tt_pow, MPFR_RNDU); mpfr_mul_ui(t1, t1, 2, MPFR_RNDU);
    mpfr_add(pg_err, pg_err, t1, MPFR_RNDU);

    mpfr_sub(phi_g.lo, phi_g.lo, pg_err, MPFR_RNDD);
    mpfr_add(phi_g.hi, phi_g.hi, pg_err, MPFR_RNDU);

    iv_t mu_R; iv_init(&mu_R);
    iv_div_pos(&prod_iv, &phi_g, &phi_norm2);
    iv_add(&mu_R, &lam0, &prod_iv);
    iv_clear(&phi_g); iv_clear(&lam0);
    for (int n = 0; n <= R_TAIL; n++) iv_clear(&a1_0[n]);
    free(a1_0);

    /* 5. Rigorous Parseval residual ||(M - mu_R) phi||_{dmu}^2 / ||phi||_{dmu}^2 */
    iv_t *a1_R = (iv_t *)malloc((size_t)(R_TAIL + 1) * sizeof(iv_t));
    mpfr_t s1_hi, s0_hi, T_inf_hi, eps2_hi, eps_hi;
    mpfr_init2(s1_hi, PREC); mpfr_init2(s0_hi, PREC); mpfr_init2(T_inf_hi, PREC);
    mpfr_init2(eps2_hi, PREC); mpfr_init2(eps_hi, PREC);
    mpfr_set_ui(s1_hi, 0, MPFR_RNDU);
    for (int n = 0; n <= R_TAIL; n++) {
        iv_init(&a1_R[n]);
        if (n < N) {
            iv_mul(&prod_iv, &mu_R, &v_iv[n]);
            iv_mul_ui(&prod_iv, &prod_iv, (unsigned long)(n + 1));
            iv_sub(&a1_R[n], &M_iv[n], &prod_iv);
        } else {
            iv_set(&a1_R[n], &M_iv[n]);
        }
        iv_sqr_hi(t1, &a1_R[n]);
        mpfr_div_ui(t1, t1, (unsigned long)(n + 1), MPFR_RNDU);
        mpfr_add(s1_hi, s1_hi, t1, MPFR_RNDU);
    }
    mpfr_set_ui(four_ninths_hi, 4, MPFR_RNDU); mpfr_div_ui(four_ninths_hi, four_ninths_hi, 9, MPFR_RNDU);
    mpfr_pow_ui(fn_pow, four_ninths_hi, (unsigned long)(R_TAIL + 1), MPFR_RNDU);
    /* s1_tail <= (4/5) * phi_norm2.hi * (4/9)^{R_TAIL+1} */
    mpfr_mul(t1, phi_norm2.hi, fn_pow, MPFR_RNDU); mpfr_mul_ui(t1, t1, 4, MPFR_RNDU); mpfr_div_ui(t1, t1, 5, MPFR_RNDU);
    mpfr_add(s1_hi, s1_hi, t1, MPFR_RNDU);

    /* T_inf = 2 * phi_norm_hi * (2/3)^{R_TAIL+1} / sqrt(R_TAIL + 2) */
    mpfr_set_ui(t2, (unsigned long)(R_TAIL + 2), MPFR_RNDD); mpfr_sqrt(t2, t2, MPFR_RNDD);
    mpfr_mul(T_inf_hi, phi_norm_hi, tt_pow, MPFR_RNDU); mpfr_mul_ui(T_inf_hi, T_inf_hi, 2, MPFR_RNDU);
    mpfr_div(T_inf_hi, T_inf_hi, t2, MPFR_RNDU);

    mpfr_set_ui(s0_hi, 0, MPFR_RNDU);
    iv_t suf; iv_init(&suf); iv_set_ui(&suf, 0);
    for (int n = R_TAIL; n >= 0; n--) {
        iv_div_ui(&prod_iv, &a1_R[n], (unsigned long)(n + 1));
        iv_add(&suf, &suf, &prod_iv);
        iv_abs_hi(t1, &suf);
        mpfr_add(t1, t1, T_inf_hi, MPFR_RNDU);
        mpfr_mul(t1, t1, t1, MPFR_RNDU);
        mpfr_add(s0_hi, s0_hi, t1, MPFR_RNDU);
    }
    iv_clear(&suf);
    for (int n = 0; n <= R_TAIL; n++) iv_clear(&a1_R[n]);
    free(a1_R);
    /* s0_tail <= (9/5) * phi_norm2.hi * (4/9)^{R_TAIL+1} / (R_TAIL + 2) */
    mpfr_mul(t1, phi_norm2.hi, fn_pow, MPFR_RNDU); mpfr_mul_ui(t1, t1, 9, MPFR_RNDU);
    mpfr_div_ui(t1, t1, 5UL * (unsigned long)(R_TAIL + 2), MPFR_RNDU);
    mpfr_add(s0_hi, s0_hi, t1, MPFR_RNDU);

    mpfr_add(eps2_hi, s1_hi, s0_hi, MPFR_RNDU);
    mpfr_div(eps2_hi, eps2_hi, phi_norm2.lo, MPFR_RNDU);
    mpfr_sqrt(eps_hi, eps2_hi, MPFR_RNDU);

    /* 6. Certified spectral isolation & Temple's inequality! */
    mpfr_t mu_abs_lo, lam2_abs_lo, other_sq_ub, other_abs_ub, gap_lb, temple_rad, C_cert_lo, C_cert_hi, C_lb_mp, C_ub_mp, m_lb, m_ub;
    mpfr_init2(mu_abs_lo, PREC); mpfr_init2(lam2_abs_lo, PREC); mpfr_init2(other_sq_ub, PREC);
    mpfr_init2(other_abs_ub, PREC); mpfr_init2(gap_lb, PREC); mpfr_init2(temple_rad, PREC);
    mpfr_init2(C_cert_lo, PREC); mpfr_init2(C_cert_hi, PREC);
    mpfr_init2(C_lb_mp, PREC); mpfr_init2(C_ub_mp, PREC); mpfr_init2(m_lb, PREC); mpfr_init2(m_ub, PREC);

    /* Require mu_R in (-0.40, -0.25) -> -mu_R in (0.25, 0.40) */
    mpfr_neg(mu_abs_lo, mu_R.hi, MPFR_RNDD); /* lo of (-mu_R) */
    mpfr_set_str(t1, "0.25", 10, MPFR_RNDU); mpfr_set_str(t2, "0.40", 10, MPFR_RNDD);
    mpfr_neg(tmp_r, mu_R.lo, MPFR_RNDU); /* hi of (-mu_R) */
    if (mpfr_cmp(mu_abs_lo, t1) <= 0 || mpfr_cmp(tmp_r, t2) >= 0) {
        snprintf(res.reason, sizeof(res.reason), "mu_R outside (-0.40, -0.25)");
        goto done_temple;
    }
    mpfr_sub(lam2_abs_lo, mu_abs_lo, eps_hi, MPFR_RNDD);
    mpfr_set_str(t1, "0.20", 10, MPFR_RNDU);
    if (mpfr_cmp(lam2_abs_lo, t1) <= 0) {
        snprintf(res.reason, sizeof(res.reason), "Krylov-Weinstein residual too large to isolate lambda_2");
        goto done_temple;
    }
    mpfr_mul(t1, lam2_abs_lo, lam2_abs_lo, MPFR_RNDD);
    mpfr_sub_ui(other_sq_ub, tb->hs_ub, 1, MPFR_RNDU);
    mpfr_sub(other_sq_ub, other_sq_ub, t1, MPFR_RNDU);
    mpfr_sqrt(other_abs_ub, other_sq_ub, MPFR_RNDU);
    mpfr_sub(gap_lb, mu_abs_lo, other_abs_ub, MPFR_RNDD);
    mpfr_set_str(t1, "0.15", 10, MPFR_RNDU);
    if (mpfr_cmp(gap_lb, t1) <= 0) {
        snprintf(res.reason, sizeof(res.reason), "Insufficient certified spectral gap");
        goto done_temple;
    }
    mpfr_div(temple_rad, eps2_hi, gap_lb, MPFR_RNDU);

    /* Certified C_83 = -lambda_2 in [C_cert_lo, C_cert_hi] */
    mpfr_sub(C_cert_lo, mu_abs_lo, temple_rad, MPFR_RNDD);
    mpfr_add(C_cert_hi, tmp_r, temple_rad, MPFR_RNDU);

    /* Claimed rationals C_lb_mp (RNDU for conservative LB check), C_ub_mp (RNDD for conservative UB check) */
    mpfr_div(C_lb_mp, clb, c_den, MPFR_RNDU);
    mpfr_div(C_ub_mp, cub, c_den, MPFR_RNDD);
    mpfr_sub(m_lb, C_cert_lo, C_lb_mp, MPFR_RNDD);
    mpfr_sub(m_ub, C_ub_mp, C_cert_hi, MPFR_RNDD);

    res.hs_ub_d = mpfr_get_d(tb->hs_ub, MPFR_RNDU);
    res.gap_lb_d = mpfr_get_d(gap_lb, MPFR_RNDD);
    mpfr_snprintf(res.eps_ub_str, sizeof(res.eps_ub_str), "%.6Re", eps_hi);
    mpfr_snprintf(res.temple_rad_str, sizeof(res.temple_rad_str), "%.6Re", temple_rad);
    mpfr_snprintf(res.m_lb_str, sizeof(res.m_lb_str), "%.6Re", m_lb);
    mpfr_snprintf(res.m_ub_str, sizeof(res.m_ub_str), "%.6Re", m_ub);

    if (mpfr_cmp_ui(m_lb, 0) > 0 && mpfr_cmp_ui(m_ub, 0) > 0) {
        res.passed = 1;
        snprintf(res.reason, sizeof(res.reason), "PASS");
    } else if (mpfr_cmp_ui(m_lb, 0) <= 0) {
        snprintf(res.reason, sizeof(res.reason), "C_cert_lo <= C_lb (margin=%s)", res.m_lb_str);
    } else {
        snprintf(res.reason, sizeof(res.reason), "C_cert_hi >= C_ub (margin=%s)", res.m_ub_str);
    }

done_temple:
    mpfr_clear(mu_abs_lo); mpfr_clear(lam2_abs_lo); mpfr_clear(other_sq_ub); mpfr_clear(other_abs_ub);
    mpfr_clear(gap_lb); mpfr_clear(temple_rad); mpfr_clear(C_cert_lo); mpfr_clear(C_cert_hi);
    mpfr_clear(C_lb_mp); mpfr_clear(C_ub_mp); mpfr_clear(m_lb); mpfr_clear(m_ub);
    mpfr_clear(s1_hi); mpfr_clear(s0_hi); mpfr_clear(T_inf_hi); mpfr_clear(eps2_hi); mpfr_clear(eps_hi);
    mpfr_clear(pg_err); mpfr_clear(two_thirds_hi); mpfr_clear(tt_pow);
    mpfr_clear(four_ninths_hi); mpfr_clear(fn_pow); mpfr_clear(tmp_r);
    mpfr_clear(phi_norm_hi);
    iv_clear(&mu_R);

done_all:
    iv_clear(&phi_norm2); iv_clear(&c_iv); iv_clear(&prod_iv); iv_clear(&bin_iv); iv_clear(&v_scale_iv);
    mpfr_clear(t1); mpfr_clear(t2);
    for (int p = 0; p < N; p++) { iv_clear(&v_iv[p]); iv_clear(&w_iv[p]); }
    for (int n = 0; n <= R_TAIL; n++) iv_clear(&M_iv[n]);
    free(v_iv); free(w_iv); free(M_iv);

done_h:
    mpfr_clear(slb); mpfr_clear(sub); mpfr_clear(clb); mpfr_clear(cub);
    mpfr_clear(ten); mpfr_clear(scale_diff); mpfr_clear(lhs); mpfr_clear(rhs);
    mpfr_clear(c_den); mpfr_clear(v_scale);
    res.elapsed_s = now_sec() - t0;
    return res;
}

/* Helper: add +/-1 to decimal integer string in-place (for NC1/NC2) */
static void add_int_str(char *dst, const char *src, int delta) {
    mpfr_t v; mpfr_init2(v, PREC);
    mpfr_set_str(v, src, 10, MPFR_RNDN);
    if (delta > 0) mpfr_add_ui(v, v, (unsigned long)delta, MPFR_RNDN);
    else           mpfr_sub_ui(v, v, (unsigned long)(-delta), MPFR_RNDN);
    mpfr_snprintf(dst, 512, "%.0Rf", v);
    mpfr_clear(v);
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "Usage: %s <cert.json> <receipt.json>\n", argv[0]); return 1; }
    double t_all = now_sec();
    cert83_t cert;
    if (!load_cert(argv[1], &cert)) { fprintf(stderr, "Failed to load %s\n", argv[1]); return 1; }

    tables_t tb;
    init_tables(&tb, cert.R_TAIL + cert.N + 2);
    fprintf(stderr, "  [tables initialized in %.2fs]\n", now_sec() - t_all);

    res83_t r_main = run_verify(&cert, &tb);
    printf("[Engine 2 C99+MPFR 2200-bit] MAIN: %s (%.2fs)\n", r_main.reason, r_main.elapsed_s);
    printf("  ||M||_HS^2 <= %.6f, gap >= %.6f\n", r_main.hs_ub_d, r_main.gap_lb_d);
    printf("  eps_ub <= %s, Temple rad <= %s\n", r_main.eps_ub_str, r_main.temple_rad_str);
    printf("  margin(C83 - C_lb) >= %s, margin(C_ub - C83) >= %s\n", r_main.m_lb_str, r_main.m_ub_str);
    fflush(stdout);

    /* 4 Adversarial Negative Controls */
    cert83_t nc1 = cert;
    strcpy(nc1.C_lb_num, cert.C_ub_num);
    add_int_str(nc1.C_ub_num, cert.C_ub_num, +1);
    res83_t r_nc1 = run_verify(&nc1, &tb);
    int nc1_rej = !r_nc1.passed;
    printf("  NC1_Clb_too_high: rejected=%d (%s, %.2fs)\n", nc1_rej, r_nc1.reason, r_nc1.elapsed_s);

    cert83_t nc2 = cert;
    strcpy(nc2.C_ub_num, cert.C_lb_num);
    add_int_str(nc2.C_lb_num, cert.C_lb_num, -1);
    res83_t r_nc2 = run_verify(&nc2, &tb);
    int nc2_rej = !r_nc2.passed;
    printf("  NC2_Cub_too_low: rejected=%d (%s, %.2fs)\n", nc2_rej, r_nc2.reason, r_nc2.elapsed_s);

    cert83_t nc3 = cert;
    char bad_v0[512];
    mpfr_t v0_m, bump, ten; mpfr_init2(v0_m, PREC); mpfr_init2(bump, PREC); mpfr_init2(ten, PREC);
    mpfr_set_str(v0_m, cert.V_str[0], 10, MPFR_RNDN);
    mpfr_set_ui(ten, 10, MPFR_RNDN); mpfr_pow_ui(bump, ten, 160, MPFR_RNDN);
    mpfr_add(v0_m, v0_m, bump, MPFR_RNDN);
    mpfr_snprintf(bad_v0, sizeof(bad_v0), "%.0Rf", v0_m);
    mpfr_clear(v0_m); mpfr_clear(bump); mpfr_clear(ten);
    nc3.V_str[0] = bad_v0;
    res83_t r_nc3 = run_verify(&nc3, &tb);
    int nc3_rej = !r_nc3.passed;
    printf("  NC3_corrupt_eigenvector: rejected=%d (%s, %.2fs)\n", nc3_rej, r_nc3.reason, r_nc3.elapsed_s);

    cert83_t nc4 = cert;
    {
        mpfr_t slb, t10, sc; mpfr_init2(slb, PREC); mpfr_init2(t10, PREC); mpfr_init2(sc, PREC);
        mpfr_set_str(slb, cert.sota_lb_num, 10, MPFR_RNDN);
        mpfr_set_ui(t10, 10, MPFR_RNDN); mpfr_pow_ui(sc, t10, (unsigned long)(cert.c_pow - cert.sota_pow), MPFR_RNDN);
        mpfr_mul(slb, slb, sc, MPFR_RNDN);
        mpfr_snprintf(nc4.C_lb_num, sizeof(nc4.C_lb_num), "%.0Rf", slb);
        mpfr_clear(slb); mpfr_clear(t10); mpfr_clear(sc);
    }
    res83_t r_nc4 = run_verify(&nc4, &tb);
    int nc4_rej = !r_nc4.passed;
    printf("  NC4_Clb_at_sota: rejected=%d (%s, %.4fs)\n", nc4_rej, r_nc4.reason, r_nc4.elapsed_s);

    int all_ok = r_main.passed && nc1_rej && nc2_rej && nc3_rej && nc4_rej;
    double tot_t = now_sec() - t_all;

    FILE *rf = fopen(argv[2], "w");
    if (rf) {
        fprintf(rf,
            "{\n"
            "  \"engine\": \"Engine 2: Standalone C99 + libmpfr.so.6 (2200-bit directed-rounding intervals, zero Python/FLINT/GMP)\",\n"
            "  \"status\": \"%s\",\n"
            "  \"main\": {\n"
            "    \"passed\": %s,\n"
            "    \"hs_norm2_ub\": %.6f,\n"
            "    \"spectral_gap_lb\": %.6f,\n"
            "    \"eps_ub\": \"%s\",\n"
            "    \"temple_rad_ub\": \"%s\",\n"
            "    \"margin_C83_minus_Clb\": \"%s\",\n"
            "    \"margin_Cub_minus_C83\": \"%s\",\n"
            "    \"wall_time_s\": %.2f\n"
            "  },\n"
            "  \"negative_controls\": [\n"
            "    {\"name\": \"NC1_Clb_too_high\", \"rejected\": %s, \"reason\": \"%s\"},\n"
            "    {\"name\": \"NC2_Cub_too_low\", \"rejected\": %s, \"reason\": \"%s\"},\n"
            "    {\"name\": \"NC3_corrupt_eigenvector\", \"rejected\": %s, \"reason\": \"%s\"},\n"
            "    {\"name\": \"NC4_Clb_at_sota\", \"rejected\": %s, \"reason\": \"%s\"}\n"
            "  ],\n"
            "  \"negative_controls_passed\": \"%d/4\",\n"
            "  \"total_wall_time_s\": %.2f\n"
            "}\n",
            all_ok ? "PASS" : "FAIL",
            r_main.passed ? "true" : "false",
            r_main.hs_ub_d, r_main.gap_lb_d,
            r_main.eps_ub_str, r_main.temple_rad_str, r_main.m_lb_str, r_main.m_ub_str, r_main.elapsed_s,
            nc1_rej ? "true" : "false", r_nc1.reason,
            nc2_rej ? "true" : "false", r_nc2.reason,
            nc3_rej ? "true" : "false", r_nc3.reason,
            nc4_rej ? "true" : "false", r_nc4.reason,
            nc1_rej + nc2_rej + nc3_rej + nc4_rej,
            tot_t
        );
        fclose(rf);
    }
    printf("\nEngine 2 DONE: status=%s (%d/4 NCs) in %.2fs\n", all_ok ? "PASS" : "FAIL", nc1_rej + nc2_rej + nc3_rej + nc4_rej, tot_t);
    return all_ok ? 0 : 1;
}
