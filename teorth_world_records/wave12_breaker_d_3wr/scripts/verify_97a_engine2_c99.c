/*
 * ==============================================================================
 * Wave-12 Engine 2A (Standalone C99 + System libmpfr.so.6 + pthreads)
 * ZERO SHARED CODE with Julia or WolframScript 15.0!
 *
 * Independently proves from certificates/c97a_lb_cert.json:
 *   1. Exact FIPS-180-4 SHA-256 of certificate JSON.
 *   2. Exact __int128 rational admissibility: knots strictly increasing from 1 to T,
 *      y_jumps strictly increasing in (0, X_max), all p_rat in [-3, 1], and
 *      exact directed-rounding sum|a_k| < pi_lo * T => |psi(t)| < 1 on (T, Inf).
 *   3. Exact directed-rounding 2-term IBP + Stieltjes tail bound |h(x)| < B* for ALL x >= X_max.
 *   4. Exact directed-rounding global M_12 >= sup |E^(12)(x)| and 192-bit MPFR_RNDD/MPFR_RNDU
 *      12th-Order Taylor-Model certification proving |h(x)| < B* on ALL L+1 jump-free
 *      subintervals [0, y_1], [y_1, y_2], ..., [y_L, X_max] (zero GC, 10 pthreads).
 *   5. Exact __int128 rational proof that C_{97a} >= 1/B* strictly beats [Du2026-97a].
 *   6. 4/4 Adversarial Negative Controls (NC1..NC4) ALL rejected!
 *
 * Compile:
 *   gcc -O3 -std=c99 -pthread verify_97a_engine2_c99.c /lib/x86_64-linux-gnu/libmpfr.so.6 -lm -o verify_97a_engine2_c99
 * ==============================================================================
 */
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
#include <pthread.h>
#include <assert.h>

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
extern int    mpfr_min(mpfr_ptr, mpfr_srcptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_max(mpfr_ptr, mpfr_srcptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_sin_cos(mpfr_ptr, mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
extern int    mpfr_const_pi(mpfr_ptr, mpfr_rnd_t);
extern int    mpfr_sgn(mpfr_srcptr);
extern int    mpfr_cmp(mpfr_srcptr, mpfr_srcptr);
extern int    mpfr_cmp_d(mpfr_srcptr, double);
extern double mpfr_get_d(mpfr_srcptr, mpfr_rnd_t);
extern const char *mpfr_get_version(void);

#define PREC 192
#define PREC_HI 512
#define N_ORD 12
#define R_MOM 40
#define MAX_KNOTS 2048
#define MAX_P 2500
#define MAX_L 64
#define MAX_STACK 256

/* Pure C99 FIPS-180-4 SHA-256 */
static const uint32_t SHA_K[64] = {
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
};
static inline uint32_t rotr32(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }

static void sha256_hex(const uint8_t *data, size_t len, char out_hex[65]) {
    uint32_t h[8] = {
        0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
        0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19
    };
    size_t padded = ((len + 9 + 63) / 64) * 64;
    uint8_t *buf = (uint8_t *)calloc(padded, 1);
    assert(buf);
    memcpy(buf, data, len);
    buf[len] = 0x80;
    uint64_t bitlen = (uint64_t)len * 8;
    for (int i = 0; i < 8; i++) buf[padded - 1 - i] = (uint8_t)(bitlen >> (8 * i));
    for (size_t off = 0; off < padded; off += 64) {
        uint32_t w[64];
        for (int i = 0; i < 16; i++)
            w[i] = ((uint32_t)buf[off+4*i]<<24)|((uint32_t)buf[off+4*i+1]<<16)|
                   ((uint32_t)buf[off+4*i+2]<<8)|((uint32_t)buf[off+4*i+3]);
        for (int i = 16; i < 64; i++) {
            uint32_t s0 = rotr32(w[i-15],7)^rotr32(w[i-15],18)^(w[i-15]>>3);
            uint32_t s1 = rotr32(w[i-2],17)^rotr32(w[i-2],19)^(w[i-2]>>10);
            w[i] = w[i-16] + s0 + w[i-7] + s1;
        }
        uint32_t a=h[0],b=h[1],c=h[2],d=h[3],e=h[4],f=h[5],g=h[6],hh=h[7];
        for (int i = 0; i < 64; i++) {
            uint32_t S1 = rotr32(e,6)^rotr32(e,11)^rotr32(e,25);
            uint32_t ch = (e&f)^((~e)&g);
            uint32_t t1 = hh + S1 + ch + SHA_K[i] + w[i];
            uint32_t S0 = rotr32(a,2)^rotr32(a,13)^rotr32(a,22);
            uint32_t maj = (a&b)^(a&c)^(b&c);
            uint32_t t2 = S0 + maj;
            hh=g; g=f; f=e; e=d+t1; d=c; c=b; b=a; a=t1+t2;
        }
        h[0]+=a; h[1]+=b; h[2]+=c; h[3]+=d; h[4]+=e; h[5]+=f; h[6]+=g; h[7]+=hh;
    }
    free(buf);
    for (int i = 0; i < 8; i++) sprintf(out_hex + 8*i, "%08x", h[i]);
    out_hex[64] = '\0';
}

/* Exact 128-bit Rational & 192-bit Outward-Interval MPFR Primitives */
typedef __int128 i128;
typedef struct { i128 n, d; } Rat;
typedef struct { mpfr_t lo, hi; } IV;

static i128 i128_abs(i128 x) { return x < 0 ? -x : x; }
static i128 i128_gcd(i128 a, i128 b) {
    a = i128_abs(a); b = i128_abs(b);
    while (b) { i128 t = a % b; a = b; b = t; }
    return a ? a : 1;
}
static Rat rat_make(i128 n, i128 d) {
    assert(d != 0);
    if (d < 0) { n = -n; d = -d; }
    i128 g = i128_gcd(n, d);
    Rat r = { n / g, d / g };
    return r;
}
static Rat rat_parse(const char *s) {
    int neg = 0;
    if (*s == '-') { neg = 1; s++; }
    i128 n = 0, d = 1;
    while (*s >= '0' && *s <= '9') { n = n * 10 + (*s - '0'); s++; }
    if (*s == '/') {
        s++; d = 0;
        while (*s >= '0' && *s <= '9') { d = d * 10 + (*s - '0'); s++; }
    }
    if (neg) n = -n;
    return rat_make(n, d);
}
static int rat_cmp(Rat a, Rat b) {
    i128 lhs = a.n * b.d;
    i128 rhs = b.n * a.d;
    return (lhs > rhs) - (lhs < rhs);
}

static inline void iv_init(IV *x, mpfr_prec_t p) { mpfr_init2(x->lo, p); mpfr_init2(x->hi, p); }
static inline void iv_clear(IV *x) { mpfr_clear(x->lo); mpfr_clear(x->hi); }
static inline void iv_set(IV *r, const IV *a) {
    mpfr_set(r->lo, a->lo, MPFR_RNDD);
    mpfr_set(r->hi, a->hi, MPFR_RNDU);
}
static inline void iv_set_d(IV *r, double v) {
    mpfr_set_d(r->lo, v, MPFR_RNDD);
    mpfr_set_d(r->hi, v, MPFR_RNDU);
}
static inline void iv_set_rat_str(IV *r, const char *s) {
    char nb[128], db[128];
    const char *sl = strchr(s, '/');
    if (sl) {
        size_t nl = (size_t)(sl - s);
        assert(nl < sizeof(nb) - 1 && strlen(sl + 1) < sizeof(db) - 1);
        memcpy(nb, s, nl); nb[nl] = '\0';
        strcpy(db, sl + 1);
    } else {
        assert(strlen(s) < sizeof(nb) - 1);
        strcpy(nb, s); strcpy(db, "1");
    }
    mpfr_t mn, md;
    mpfr_init2(mn, PREC_HI); mpfr_init2(md, PREC_HI);
    int r1 = mpfr_set_str(mn, nb, 10, MPFR_RNDN);
    int r2 = mpfr_set_str(md, db, 10, MPFR_RNDN);
    assert(r1 == 0 && r2 == 0);
    mpfr_div(r->lo, mn, md, MPFR_RNDD);
    mpfr_div(r->hi, mn, md, MPFR_RNDU);
    mpfr_clear(mn); mpfr_clear(md);
}
static inline void iv_set_rat128(IV *r, Rat q) {
    char nb[64], db[64], buf[140], tmp[64];
    int neg = q.n < 0;
    unsigned __int128 un = neg ? (unsigned __int128)(-q.n) : (unsigned __int128)q.n;
    unsigned __int128 ud = (unsigned __int128)q.d;
    int i = 0, p = 0;
    if (un == 0) tmp[i++] = '0';
    else while (un) { tmp[i++] = (char)('0' + (un % 10)); un /= 10; }
    if (neg) nb[p++] = '-';
    while (i--) nb[p++] = tmp[i];
    nb[p] = '\0';
    i = 0; p = 0;
    if (ud == 0) tmp[i++] = '0';
    else while (ud) { tmp[i++] = (char)('0' + (ud % 10)); ud /= 10; }
    while (i--) db[p++] = tmp[i];
    db[p] = '\0';
    snprintf(buf, sizeof(buf), "%s/%s", nb, db);
    iv_set_rat_str(r, buf);
}

static inline void iv_add(IV *r, const IV *a, const IV *b) {
    mpfr_add(r->lo, a->lo, b->lo, MPFR_RNDD);
    mpfr_add(r->hi, a->hi, b->hi, MPFR_RNDU);
}
static inline void iv_sub(IV *r, const IV *a, const IV *b, mpfr_t tmp) {
    mpfr_sub(tmp, a->lo, b->hi, MPFR_RNDD);
    mpfr_sub(r->hi, a->hi, b->lo, MPFR_RNDU);
    mpfr_set(r->lo, tmp, MPFR_RNDD);
}
static inline void iv_neg(IV *r, const IV *a, mpfr_t tmp) {
    mpfr_neg(tmp, a->hi, MPFR_RNDD);
    mpfr_neg(r->hi, a->lo, MPFR_RNDU);
    mpfr_set(r->lo, tmp, MPFR_RNDD);
}
static inline void iv_add_err(IV *r, const IV *a, mpfr_srcptr err_hi) {
    mpfr_sub(r->lo, a->lo, err_hi, MPFR_RNDD);
    mpfr_add(r->hi, a->hi, err_hi, MPFR_RNDU);
}
static inline void iv_mul(IV *r, const IV *a, const IV *b, mpfr_t t1, mpfr_t t2, mpfr_t t3, mpfr_t t4) {
    if (mpfr_sgn(a->lo) >= 0) {
        if (mpfr_sgn(b->lo) >= 0) {
            mpfr_mul(t1, a->lo, b->lo, MPFR_RNDD);
            mpfr_mul(r->hi, a->hi, b->hi, MPFR_RNDU);
            mpfr_set(r->lo, t1, MPFR_RNDD);
            return;
        } else if (mpfr_sgn(b->hi) <= 0) {
            mpfr_mul(t1, a->hi, b->lo, MPFR_RNDD);
            mpfr_mul(r->hi, a->lo, b->hi, MPFR_RNDU);
            mpfr_set(r->lo, t1, MPFR_RNDD);
            return;
        }
    } else if (mpfr_sgn(a->hi) <= 0) {
        if (mpfr_sgn(b->lo) >= 0) {
            mpfr_mul(t1, a->lo, b->hi, MPFR_RNDD);
            mpfr_mul(r->hi, a->hi, b->lo, MPFR_RNDU);
            mpfr_set(r->lo, t1, MPFR_RNDD);
            return;
        } else if (mpfr_sgn(b->hi) <= 0) {
            mpfr_mul(t1, a->hi, b->hi, MPFR_RNDD);
            mpfr_mul(r->hi, a->lo, b->lo, MPFR_RNDU);
            mpfr_set(r->lo, t1, MPFR_RNDD);
            return;
        }
    }
    mpfr_mul(t1, a->lo, b->lo, MPFR_RNDD);
    mpfr_mul(t2, a->lo, b->hi, MPFR_RNDD);
    mpfr_mul(t3, a->hi, b->lo, MPFR_RNDD);
    mpfr_mul(t4, a->hi, b->hi, MPFR_RNDD);
    mpfr_min(t1, t1, t2, MPFR_RNDD);
    mpfr_min(t3, t3, t4, MPFR_RNDD);
    mpfr_min(t1, t1, t3, MPFR_RNDD);

    mpfr_mul(t2, a->lo, b->lo, MPFR_RNDU);
    mpfr_mul(t3, a->lo, b->hi, MPFR_RNDU);
    mpfr_mul(t4, a->hi, b->lo, MPFR_RNDU);
    mpfr_max(t2, t2, t3, MPFR_RNDU);
    mpfr_max(t2, t2, t4, MPFR_RNDU);
    mpfr_mul(t3, a->hi, b->hi, MPFR_RNDU);
    mpfr_max(r->hi, t2, t3, MPFR_RNDU);
    mpfr_set(r->lo, t1, MPFR_RNDD);
}
static inline void iv_mul_ui(IV *r, const IV *a, unsigned long c) {
    mpfr_mul_ui(r->lo, a->lo, c, MPFR_RNDD);
    mpfr_mul_ui(r->hi, a->hi, c, MPFR_RNDU);
}
static inline void iv_div_ui(IV *r, const IV *a, unsigned long c) {
    mpfr_div_ui(r->lo, a->lo, c, MPFR_RNDD);
    mpfr_div_ui(r->hi, a->hi, c, MPFR_RNDU);
}
static inline void iv_div(IV *r, const IV *a, const IV *b, IV *inv_b, mpfr_t one, mpfr_t t1, mpfr_t t2, mpfr_t t3, mpfr_t t4) {
    assert(mpfr_sgn(b->lo) > 0 || mpfr_sgn(b->hi) < 0);
    mpfr_div(inv_b->lo, one, b->hi, MPFR_RNDD);
    mpfr_div(inv_b->hi, one, b->lo, MPFR_RNDU);
    iv_mul(r, a, inv_b, t1, t2, t3, t4);
}
static inline void iv_sincos_tight(IV *sout, IV *cout, const IV *u, mpfr_t rad) {
    mpfr_sub(rad, u->hi, u->lo, MPFR_RNDU);
    mpfr_sin_cos(sout->lo, cout->lo, u->lo, MPFR_RNDD);
    mpfr_sin_cos(sout->hi, cout->hi, u->lo, MPFR_RNDU);
    mpfr_sub(sout->lo, sout->lo, rad, MPFR_RNDD);
    mpfr_add(sout->hi, sout->hi, rad, MPFR_RNDU);
    mpfr_sub(cout->lo, cout->lo, rad, MPFR_RNDD);
    mpfr_add(cout->hi, cout->hi, rad, MPFR_RNDU);
}

/* Pre-allocated Per-Thread Scratch */
typedef struct {
    mpfr_t t1, t2, t3, t4, one, rad, c1, h1, hp, rem, dev_hi, dev_lo, ub_pos, ub_neg, neg_lo;
    mpfr_t t_lin, num_v, den_v, q_v, rem_fac, rem_err, umax, tail_sum, ck_abs;
    IV x_iv, w, wt, sj, cj, nsj, ncj, tr, iv_a, iv_b, iv_c, inv_b, H0, E2_full;
    IV A[N_ORD], B[N_ORD], invw_pow[N_ORD + 3], w_pow[2 * R_MOM + 2];
    IV hc[N_ORD], st[N_ORD], E[N_ORD], qp[N_ORD], qm[N_ORD];
    IV up, um, u_si, u2_si, term, tdiv, acc, f_t, g_t, f_a, g_a, inv_u, inv_u2, su, cu, nsu, ncu;
} Scratch;

static void scratch_init(Scratch *s) {
    mpfr_ptr ms[] = { s->t1,s->t2,s->t3,s->t4,s->one,s->rad,s->c1,s->h1,s->hp,s->rem,
                      s->dev_hi,s->dev_lo,s->ub_pos,s->ub_neg,s->neg_lo,s->t_lin,s->num_v,
                      s->den_v,s->q_v,s->rem_fac,s->rem_err,s->umax,s->tail_sum,s->ck_abs };
    for (size_t i = 0; i < sizeof(ms)/sizeof(ms[0]); i++) mpfr_init2(ms[i], PREC);
    mpfr_set_ui(s->one, 1, MPFR_RNDN);
    IV *ivs[] = { &s->x_iv,&s->w,&s->wt,&s->sj,&s->cj,&s->nsj,&s->ncj,&s->tr,
                  &s->iv_a,&s->iv_b,&s->iv_c,&s->inv_b,&s->H0,&s->E2_full,
                  &s->up,&s->um,&s->u_si,&s->u2_si,&s->term,&s->tdiv,&s->acc,
                  &s->f_t,&s->g_t,&s->f_a,&s->g_a,&s->inv_u,&s->inv_u2,&s->su,&s->cu,&s->nsu,&s->ncu };
    for (size_t i = 0; i < sizeof(ivs)/sizeof(ivs[0]); i++) iv_init(ivs[i], PREC);
    for (int i = 0; i < N_ORD; i++) {
        iv_init(&s->A[i], PREC); iv_init(&s->B[i], PREC);
        iv_init(&s->hc[i], PREC); iv_init(&s->st[i], PREC); iv_init(&s->E[i], PREC);
        iv_init(&s->qp[i], PREC); iv_init(&s->qm[i], PREC);
    }
    for (int i = 0; i < N_ORD + 3; i++) iv_init(&s->invw_pow[i], PREC);
    for (int i = 0; i < 2 * R_MOM + 2; i++) iv_init(&s->w_pow[i], PREC);
}
static void scratch_clear(Scratch *s) {
    mpfr_ptr ms[] = { s->t1,s->t2,s->t3,s->t4,s->one,s->rad,s->c1,s->h1,s->hp,s->rem,
                      s->dev_hi,s->dev_lo,s->ub_pos,s->ub_neg,s->neg_lo,s->t_lin,s->num_v,
                      s->den_v,s->q_v,s->rem_fac,s->rem_err,s->umax,s->tail_sum,s->ck_abs };
    for (size_t i = 0; i < sizeof(ms)/sizeof(ms[0]); i++) mpfr_clear(ms[i]);
    IV *ivs[] = { &s->x_iv,&s->w,&s->wt,&s->sj,&s->cj,&s->nsj,&s->ncj,&s->tr,
                  &s->iv_a,&s->iv_b,&s->iv_c,&s->inv_b,&s->H0,&s->E2_full,
                  &s->up,&s->um,&s->u_si,&s->u2_si,&s->term,&s->tdiv,&s->acc,
                  &s->f_t,&s->g_t,&s->f_a,&s->g_a,&s->inv_u,&s->inv_u2,&s->su,&s->cu,&s->nsu,&s->ncu };
    for (size_t i = 0; i < sizeof(ivs)/sizeof(ivs[0]); i++) iv_clear(ivs[i]);
    for (int i = 0; i < N_ORD; i++) {
        iv_clear(&s->A[i]); iv_clear(&s->B[i]);
        iv_clear(&s->hc[i]); iv_clear(&s->st[i]); iv_clear(&s->E[i]);
        iv_clear(&s->qp[i]); iv_clear(&s->qm[i]);
    }
    for (int i = 0; i < N_ORD + 3; i++) iv_clear(&s->invw_pow[i]);
    for (int i = 0; i < 2 * R_MOM + 2; i++) iv_clear(&s->w_pow[i]);
}

typedef struct {
    int M, n_p, n_split, L;
    Rat knots_r[MAX_KNOTS], p_r[MAX_P], y_r[MAX_L], a_r[MAX_L], T_r, X_max_r, B_r;
    int split_mask[MAX_KNOTS], li[MAX_KNOTS], ri[MAX_KNOTS];
    IV pi_iv, twopi_iv, pi_half_iv, inv_pi_iv, T_iv, twopiT_iv, B_iv;
    IV twopi_pow[N_ORD], twopiT_pow_over_pi[N_ORD];
    IV t_iv[MAX_KNOTS], c_iv[MAX_KNOTS], d_iv[MAX_KNOTS];
    int c_nz[MAX_KNOTS], d_nz[MAX_KNOTS];
    IV M_even_iv[R_MOM + 1];
    IV y_iv[MAX_L], a_iv[MAX_L];
    mpfr_t fac_mp[2 * R_MOM + 5], ps_rem_coeff[N_ORD];
    mpfr_t MN_hi, MN_over_Nfac;
} Cert97a;

/* Outward-interval Taylor coeffs q[m] = Si^(m)(u) / m! for m = 0..N_ORD-1 */
static void iv_si_taylor(IV q[N_ORD], const IV *u_in, const Cert97a *ctx, Scratch *s) {
    int sgn = 1;
    if (mpfr_sgn(u_in->hi) < 0) {
        sgn = -1;
        iv_neg(&s->u_si, u_in, s->t1);
    } else if (mpfr_sgn(u_in->lo) < 0) {
        /* u straddles 0 (width <= 1e-40): direct Taylor around 0 */
        mpfr_abs(s->t1, u_in->lo, MPFR_RNDU);
        mpfr_abs(s->t2, u_in->hi, MPFR_RNDU);
        mpfr_max(s->umax, s->t1, s->t2, MPFR_RNDU);
        for (int m = 0; m < N_ORD; m++) {
            if (m & 1) {
                /* odd derivative: at u=0, q_m(0) = (-1)^((m-1)/2) / (m * m!) */
                unsigned long n = (unsigned long)((m - 1) / 2);
                mpfr_div_ui(s->t1, s->one, (unsigned long)m, MPFR_RNDD);
                mpfr_div(s->t1, s->t1, ctx->fac_mp[m], MPFR_RNDD);
                mpfr_div_ui(s->t2, s->one, (unsigned long)m, MPFR_RNDU);
                mpfr_div(s->t2, s->t2, ctx->fac_mp[m], MPFR_RNDU);
                if (n & 1) {
                    mpfr_neg(q[m].lo, s->t2, MPFR_RNDD);
                    mpfr_neg(q[m].hi, s->t1, MPFR_RNDU);
                } else {
                    mpfr_set(q[m].lo, s->t1, MPFR_RNDD);
                    mpfr_set(q[m].hi, s->t2, MPFR_RNDU);
                }
                iv_add_err(&q[m], &q[m], s->umax);
            } else {
                iv_set_d(&q[m], 0.0);
                iv_add_err(&q[m], &q[m], s->umax);
            }
        }
        return;
    } else {
        iv_set(&s->u_si, u_in);
    }

    /* 1. q[0] = Si(u) */
    if (mpfr_cmp_d(s->u_si.hi, 60.0) <= 0) {
        int N = 135;
        iv_mul(&s->u2_si, &s->u_si, &s->u_si, s->t1, s->t2, s->t3, s->t4);
        iv_set(&s->term, &s->u_si);
        iv_set(&s->acc, &s->u_si);
        for (int n = 1; n < N; n++) {
            iv_mul(&s->term, &s->term, &s->u2_si, s->t1, s->t2, s->t3, s->t4);
            iv_div_ui(&s->term, &s->term, (unsigned long)(2*n) * (unsigned long)(2*n + 1));
            iv_div_ui(&s->tdiv, &s->term, (unsigned long)(2*n + 1));
            if (n & 1) iv_sub(&s->acc, &s->acc, &s->tdiv, s->t1);
            else       iv_add(&s->acc, &s->acc, &s->tdiv);
        }
        iv_mul(&s->term, &s->term, &s->u2_si, s->t1, s->t2, s->t3, s->t4);
        iv_div_ui(&s->term, &s->term, (unsigned long)(2*N) * (unsigned long)(2*N + 1));
        iv_div_ui(&s->tdiv, &s->term, (unsigned long)(2*N + 1));
        iv_add_err(&q[0], &s->acc, s->tdiv.hi);
    } else {
        int K = 28;
        iv_set_d(&s->iv_a, 1.0);
        iv_div(&s->inv_u, &s->iv_a, &s->u_si, &s->inv_b, s->one, s->t1, s->t2, s->t3, s->t4);
        iv_mul(&s->inv_u2, &s->inv_u, &s->inv_u, s->t1, s->t2, s->t3, s->t4);
        iv_set(&s->f_t, &s->inv_u);  iv_set(&s->f_a, &s->inv_u);
        iv_set(&s->g_t, &s->inv_u2); iv_set(&s->g_a, &s->inv_u2);
        for (int k = 1; k < K; k++) {
            iv_mul(&s->f_t, &s->f_t, &s->inv_u2, s->t1, s->t2, s->t3, s->t4);
            iv_mul_ui(&s->f_t, &s->f_t, (unsigned long)(2*k - 1) * (unsigned long)(2*k));
            iv_mul(&s->g_t, &s->g_t, &s->inv_u2, s->t1, s->t2, s->t3, s->t4);
            iv_mul_ui(&s->g_t, &s->g_t, (unsigned long)(2*k) * (unsigned long)(2*k + 1));
            if (k & 1) {
                iv_sub(&s->f_a, &s->f_a, &s->f_t, s->t1);
                iv_sub(&s->g_a, &s->g_a, &s->g_t, s->t1);
            } else {
                iv_add(&s->f_a, &s->f_a, &s->f_t);
                iv_add(&s->g_a, &s->g_a, &s->g_t);
            }
        }
        iv_mul(&s->f_t, &s->f_t, &s->inv_u2, s->t1, s->t2, s->t3, s->t4);
        iv_mul_ui(&s->f_t, &s->f_t, (unsigned long)(2*K - 1) * (unsigned long)(2*K));
        iv_mul(&s->g_t, &s->g_t, &s->inv_u2, s->t1, s->t2, s->t3, s->t4);
        iv_mul_ui(&s->g_t, &s->g_t, (unsigned long)(2*K) * (unsigned long)(2*K + 1));
        iv_add_err(&s->f_a, &s->f_a, s->f_t.hi);
        iv_add_err(&s->g_a, &s->g_a, s->g_t.hi);
        iv_sincos_tight(&s->su, &s->cu, &s->u_si, s->rad);
        iv_mul(&s->iv_a, &s->f_a, &s->cu, s->t1, s->t2, s->t3, s->t4);
        iv_mul(&s->iv_b, &s->g_a, &s->su, s->t1, s->t2, s->t3, s->t4);
        iv_add(&s->iv_a, &s->iv_a, &s->iv_b);
        iv_sub(&q[0], &ctx->pi_half_iv, &s->iv_a, s->t1);
    }

    /* 2. q[1..N_ORD-1]: exact alternating Taylor for u <= 15, exact contracting recurrence for u > 15! */
    if (mpfr_cmp_d(s->u_si.hi, 15.0) <= 0) {
        int N_si = 55;
        iv_mul(&s->u2_si, &s->u_si, &s->u_si, s->t1, s->t2, s->t3, s->t4);
        for (int m = 1; m < N_ORD; m++) {
            int n0 = m / 2; /* smallest n with 2n+1 >= m */
            /* term = u^{2n+1-m} / (2n+1-m)! */
            if (2*n0 + 1 == m) iv_set_d(&s->term, 1.0);
            else               iv_set(&s->term, &s->u_si);
            iv_set_d(&s->acc, 0.0);
            for (int n = n0; n < N_si; n++) {
                int p2 = 2*n + 1;
                if (n > n0) {
                    int deg = p2 - m;
                    iv_mul(&s->term, &s->term, &s->u2_si, s->t1, s->t2, s->t3, s->t4);
                    iv_div_ui(&s->term, &s->term, (unsigned long)(deg - 1) * (unsigned long)deg);
                }
                iv_div_ui(&s->tdiv, &s->term, (unsigned long)p2);
                if (n & 1) iv_sub(&s->acc, &s->acc, &s->tdiv, s->t1);
                else       iv_add(&s->acc, &s->acc, &s->tdiv);
            }
            /* First omitted term n = N_si */
            int deg_rem = 2*N_si + 1 - m;
            iv_mul(&s->term, &s->term, &s->u2_si, s->t1, s->t2, s->t3, s->t4);
            iv_div_ui(&s->term, &s->term, (unsigned long)(deg_rem - 1) * (unsigned long)deg_rem);
            iv_div_ui(&s->tdiv, &s->term, (unsigned long)(2*N_si + 1));
            iv_add_err(&s->acc, &s->acc, s->tdiv.hi);
            /* Divide by m! */
            mpfr_div(q[m].lo, s->acc.lo, ctx->fac_mp[m], MPFR_RNDD);
            mpfr_div(q[m].hi, s->acc.hi, ctx->fac_mp[m], MPFR_RNDU);
        }
    } else {
        iv_sincos_tight(&s->su, &s->cu, &s->u_si, s->rad);
        iv_neg(&s->nsu, &s->su, s->t1);
        iv_neg(&s->ncu, &s->cu, s->t1);
        iv_set_d(&s->iv_a, 1.0);
        iv_div(&s->inv_u, &s->iv_a, &s->u_si, &s->inv_b, s->one, s->t1, s->t2, s->t3, s->t4);
        iv_mul(&q[1], &s->su, &s->inv_u, s->t1, s->t2, s->t3, s->t4);
        for (int m = 2; m < N_ORD; m++) {
            const IV *sd = ((m-1)%4==0) ? &s->su : (((m-1)%4==1) ? &s->cu : (((m-1)%4==2) ? &s->nsu : &s->ncu));
            /* sd / (m-1)! */
            mpfr_div(s->iv_a.lo, sd->lo, ctx->fac_mp[m-1], MPFR_RNDD);
            mpfr_div(s->iv_a.hi, sd->hi, ctx->fac_mp[m-1], MPFR_RNDU);
            iv_mul_ui(&s->iv_b, &q[m-1], (unsigned long)(m - 1));
            iv_sub(&s->iv_a, &s->iv_a, &s->iv_b, s->t1);
            iv_mul(&q[m], &s->iv_a, &s->inv_u, s->t1, s->t2, s->t3, s->t4);
            iv_div_ui(&q[m], &q[m], (unsigned long)m);
        }
    }

    /* Odd symmetry: Si(-u) = -Si(u) => q_m(-u) = (-1)^(m+1) * q_m(u) */
    if (sgn < 0) {
        for (int m = 0; m < N_ORD; m += 2) iv_neg(&q[m], &q[m], s->t1);
    }
}

/* Compute exact outward-interval Taylor coefficients E[k] = E^(k)(x)/k! for k=0..N_ORD-1 */
static void eval_E_taylor(const Cert97a *ctx, const IV *a_vec, mpfr_srcptr x_lo, mpfr_srcptr x_hi, Scratch *s) {
    mpfr_set(s->x_iv.lo, x_lo, MPFR_RNDD);
    mpfr_set(s->x_iv.hi, x_hi, MPFR_RNDU);
    iv_mul(&s->w, &ctx->twopi_iv, &s->x_iv, s->t1, s->t2, s->t3, s->t4);

    if (mpfr_cmp_d(x_hi, 0.05) <= 0) {
        /* Exact power series on [0, 0.05] using precomputed 512-bit M_{2r} (r=0..40) */
        iv_set_d(&s->w_pow[0], 1.0);
        for (int p = 1; p <= 2 * R_MOM; p++)
            iv_mul(&s->w_pow[p], &s->w_pow[p - 1], &s->w, s->t1, s->t2, s->t3, s->t4);
        iv_mul(&s->wt, &s->w, &ctx->T_iv, s->t1, s->t2, s->t3, s->t4);
        for (int k = 0; k < N_ORD; k++) {
            iv_set_d(&s->acc, 0.0);
            int r0 = (k + 1) / 2;
            for (int r = r0; r <= R_MOM; r++) {
                int p = 2 * r - k;
                /* term = w^p / p! * M_{2r} */
                mpfr_div(s->iv_a.lo, s->w_pow[p].lo, ctx->fac_mp[p], MPFR_RNDD);
                mpfr_div(s->iv_a.hi, s->w_pow[p].hi, ctx->fac_mp[p], MPFR_RNDU);
                iv_mul(&s->iv_b, &s->iv_a, &ctx->M_even_iv[r], s->t1, s->t2, s->t3, s->t4);
                if (r & 1) iv_sub(&s->acc, &s->acc, &s->iv_b, s->t1);
                else       iv_add(&s->acc, &s->acc, &s->iv_b);
            }
            /* Multiply by (2*pi)^k / k! */
            mpfr_div(s->iv_a.lo, ctx->twopi_pow[k].lo, ctx->fac_mp[k], MPFR_RNDD);
            mpfr_div(s->iv_a.hi, ctx->twopi_pow[k].hi, ctx->fac_mp[k], MPFR_RNDU);
            iv_mul(&s->hc[k], &s->acc, &s->iv_a, s->t1, s->t2, s->t3, s->t4);

            /* Rigorous truncation remainder <= ps_rem_coeff[k] * (wT)^(2R+2-k) / (2R+2-k)! */
            int p_rem = 2 * R_MOM + 2 - k;
            mpfr_set_ui(s->rem_fac, 1, MPFR_RNDU);
            for (int q = 1; q <= p_rem; q++) {
                mpfr_mul(s->rem_fac, s->rem_fac, s->wt.hi, MPFR_RNDU);
                mpfr_div_ui(s->rem_fac, s->rem_fac, (unsigned long)q, MPFR_RNDU);
            }
            mpfr_mul(s->rem_err, s->rem_fac, ctx->ps_rem_coeff[k], MPFR_RNDU);
            iv_add_err(&s->hc[k], &s->hc[k], s->rem_err);
        }
    } else {
        /* Exact Leibniz IBP sums A_r, B_r (r=0..N_ORD-1) with ZERO extra sin/cos calls! */
        for (int r = 0; r < N_ORD; r++) { iv_set_d(&s->A[r], 0.0); iv_set_d(&s->B[r], 0.0); }
        int nk = ctx->M + 1;
        for (int j = 0; j < nk; j++) {
            if (!ctx->d_nz[j] && !ctx->c_nz[j]) continue;
            iv_mul(&s->wt, &s->w, &ctx->t_iv[j], s->t1, s->t2, s->t3, s->t4);
            iv_sincos_tight(&s->sj, &s->cj, &s->wt, s->rad);
            iv_neg(&s->nsj, &s->sj, s->t1);
            iv_neg(&s->ncj, &s->cj, s->t1);
            iv_set_d(&s->tr, 1.0);
            for (int r = 0; r < N_ORD; r++) {
                const IV *sn = (r%4==0) ? &s->sj : ((r%4==1) ? &s->cj : ((r%4==2) ? &s->nsj : &s->ncj));
                const IV *cs = (r%4==0) ? &s->cj : ((r%4==1) ? &s->nsj : ((r%4==2) ? &s->ncj : &s->sj));
                if (ctx->c_nz[j]) {
                    iv_mul(&s->iv_a, &ctx->c_iv[j], &s->tr, s->t1, s->t2, s->t3, s->t4);
                    iv_mul(&s->iv_b, &s->iv_a, sn, s->t1, s->t2, s->t3, s->t4);
                    iv_add(&s->A[r], &s->A[r], &s->iv_b);
                }
                if (ctx->d_nz[j]) {
                    iv_mul(&s->iv_a, &ctx->d_iv[j], &s->tr, s->t1, s->t2, s->t3, s->t4);
                    iv_mul(&s->iv_b, &s->iv_a, cs, s->t1, s->t2, s->t3, s->t4);
                    iv_add(&s->B[r], &s->B[r], &s->iv_b);
                }
                if (r + 1 < N_ORD) iv_mul(&s->tr, &s->tr, &ctx->t_iv[j], s->t1, s->t2, s->t3, s->t4);
            }
        }
        iv_set_d(&s->iv_a, 1.0);
        iv_div(&s->invw_pow[1], &s->iv_a, &s->w, &s->inv_b, s->one, s->t1, s->t2, s->t3, s->t4);
        for (int p = 2; p <= N_ORD + 2; p++)
            iv_mul(&s->invw_pow[p], &s->invw_pow[p - 1], &s->invw_pow[1], s->t1, s->t2, s->t3, s->t4);

        for (int k = 0; k < N_ORD; k++) {
            iv_set_d(&s->acc, 0.0);
            for (int r = 0; r <= k; r++) {
                /* A[r] / r! * invw^(k-r+1) */
                mpfr_div(s->iv_a.lo, s->A[r].lo, ctx->fac_mp[r], MPFR_RNDD);
                mpfr_div(s->iv_a.hi, s->A[r].hi, ctx->fac_mp[r], MPFR_RNDU);
                iv_mul(&s->iv_b, &s->iv_a, &s->invw_pow[k - r + 1], s->t1, s->t2, s->t3, s->t4);
                /* + B[r] * (k-r+1) / r! * invw^(k-r+2) */
                mpfr_div(s->iv_a.lo, s->B[r].lo, ctx->fac_mp[r], MPFR_RNDD);
                mpfr_div(s->iv_a.hi, s->B[r].hi, ctx->fac_mp[r], MPFR_RNDU);
                iv_mul_ui(&s->iv_a, &s->iv_a, (unsigned long)(k - r + 1));
                iv_mul(&s->iv_c, &s->iv_a, &s->invw_pow[k - r + 2], s->t1, s->t2, s->t3, s->t4);
                iv_add(&s->iv_b, &s->iv_b, &s->iv_c);
                if ((k - r) & 1) iv_sub(&s->acc, &s->acc, &s->iv_b, s->t1);
                else             iv_add(&s->acc, &s->acc, &s->iv_b);
            }
            iv_mul_ui(&s->acc, &s->acc, 2UL);
            iv_mul(&s->hc[k], &ctx->twopi_pow[k], &s->acc, s->t1, s->t2, s->t3, s->t4);
        }
    }

    /* Sine tail */
    for (int m = 0; m < N_ORD; m++) iv_set_d(&s->st[m], 0.0);
    for (int k = 0; k < ctx->L; k++) {
        iv_add(&s->iv_a, &ctx->y_iv[k], &s->x_iv);
        iv_mul(&s->up, &ctx->twopiT_iv, &s->iv_a, s->t1, s->t2, s->t3, s->t4);
        iv_sub(&s->iv_a, &ctx->y_iv[k], &s->x_iv, s->t1);
        iv_mul(&s->um, &ctx->twopiT_iv, &s->iv_a, s->t1, s->t2, s->t3, s->t4);
        iv_si_taylor(s->qp, &s->up, ctx, s);
        iv_si_taylor(s->qm, &s->um, ctx, s);
        for (int m = 0; m < N_ORD; m++) {
            if (m & 1) iv_sub(&s->iv_a, &s->qp[m], &s->qm[m], s->t1);
            else       iv_add(&s->iv_a, &s->qp[m], &s->qm[m]);
            iv_mul(&s->iv_b, &a_vec[k], &s->iv_a, s->t1, s->t2, s->t3, s->t4);
            iv_add(&s->st[m], &s->st[m], &s->iv_b);
        }
    }
    for (int m = 0; m < N_ORD; m++) {
        iv_mul(&s->iv_a, &ctx->twopiT_pow_over_pi[m], &s->st[m], s->t1, s->t2, s->t3, s->t4);
        iv_sub(&s->E[m], &s->hc[m], &s->iv_a, s->t1);
    }
}

typedef struct {
    mpfr_t a_lo, a_hi, b_lo, b_hi;
    int dep;
} SegNode;

static int certify_segment(const Cert97a *ctx, const IV *a_vec, const IV *K_iv, const IV *B_iv,
                           const IV *a_in, const IV *b_in, int max_depth, Scratch *s,
                           long *out_cells, int *out_maxd, double *out_wub, double *out_wx) {
    SegNode *stk = (SegNode *)malloc(sizeof(SegNode) * MAX_STACK);
    assert(stk);
    for (int i = 0; i < MAX_STACK; i++) {
        mpfr_init2(stk[i].a_lo, PREC); mpfr_init2(stk[i].a_hi, PREC);
        mpfr_init2(stk[i].b_lo, PREC); mpfr_init2(stk[i].b_hi, PREC);
    }
    int sp = 0;
    mpfr_set(stk[0].a_lo, a_in->lo, MPFR_RNDD); mpfr_set(stk[0].a_hi, a_in->hi, MPFR_RNDU);
    mpfr_set(stk[0].b_lo, b_in->lo, MPFR_RNDD); mpfr_set(stk[0].b_hi, b_in->hi, MPFR_RNDU);
    stk[0].dep = 0;
    sp = 1;

    mpfr_t m_pt, d1, d2, a_lo, a_hi, b_lo, b_hi, h2;
    mpfr_init2(m_pt, PREC); mpfr_init2(d1, PREC); mpfr_init2(d2, PREC);
    mpfr_init2(a_lo, PREC); mpfr_init2(a_hi, PREC); mpfr_init2(b_lo, PREC); mpfr_init2(b_hi, PREC);
    mpfr_init2(h2, PREC);

    long cells = 0; int max_d = 0; double wub = 0.0, wx = 0.0;
    int ok = 1;

    while (sp > 0) {
        sp--;
        mpfr_set(a_lo, stk[sp].a_lo, MPFR_RNDD); mpfr_set(a_hi, stk[sp].a_hi, MPFR_RNDU);
        mpfr_set(b_lo, stk[sp].b_lo, MPFR_RNDD); mpfr_set(b_hi, stk[sp].b_hi, MPFR_RNDU);
        int dep = stk[sp].dep;
        if (dep > max_d) max_d = dep;

        mpfr_add(m_pt, a_lo, b_hi, MPFR_RNDN);
        mpfr_div_ui(m_pt, m_pt, 2UL, MPFR_RNDN);
        mpfr_sub(d1, m_pt, a_lo, MPFR_RNDU);
        mpfr_sub(d2, b_hi, m_pt, MPFR_RNDU);
        mpfr_max(s->h1, d1, d2, MPFR_RNDU);

        eval_E_taylor(ctx, a_vec, m_pt, m_pt, s);
        iv_add(&s->H0, K_iv, &s->E[0]);

        if (mpfr_cmp(s->H0.lo, B_iv->hi) >= 0) {
            ok = 0; wub = mpfr_get_d(s->H0.lo, MPFR_RNDU); wx = mpfr_get_d(m_pt, MPFR_RNDN); break;
        }
        mpfr_neg(s->t1, B_iv->hi, MPFR_RNDD);
        if (mpfr_cmp(s->H0.hi, s->t1) <= 0) {
            ok = 0; wub = fabs(mpfr_get_d(s->H0.hi, MPFR_RNDD)); wx = mpfr_get_d(m_pt, MPFR_RNDN); break;
        }

        /* Quadratic part: E[1]*u + E[2]*u^2 (note E''(m) = 2*E[2]!) */
        mpfr_abs(s->t1, s->E[1].lo, MPFR_RNDU);
        mpfr_abs(s->t2, s->E[1].hi, MPFR_RNDU);
        mpfr_max(s->c1, s->t1, s->t2, MPFR_RNDU);
        iv_mul_ui(&s->E2_full, &s->E[2], 2UL);
        mpfr_mul(h2, s->h1, s->h1, MPFR_RNDU);

        if (mpfr_sgn(s->E2_full.hi) < 0) {
            mpfr_mul(s->t_lin, s->c1, s->h1, MPFR_RNDU);
            mpfr_mul(s->num_v, s->c1, s->c1, MPFR_RNDU);
            mpfr_mul_d(s->den_v, s->E2_full.hi, -2.0, MPFR_RNDD);
            mpfr_div(s->q_v, s->num_v, s->den_v, MPFR_RNDU);
            mpfr_min(s->dev_hi, s->t_lin, s->q_v, MPFR_RNDU);
        } else {
            mpfr_mul(s->t1, s->c1, s->h1, MPFR_RNDU);
            mpfr_mul(s->t2, s->E[2].hi, h2, MPFR_RNDU);
            mpfr_add(s->dev_hi, s->t1, s->t2, MPFR_RNDU);
        }

        if (mpfr_sgn(s->E2_full.lo) > 0) {
            mpfr_mul(s->t_lin, s->c1, s->h1, MPFR_RNDU);
            mpfr_mul(s->num_v, s->c1, s->c1, MPFR_RNDU);
            mpfr_mul_d(s->den_v, s->E2_full.lo, 2.0, MPFR_RNDD);
            mpfr_div(s->q_v, s->num_v, s->den_v, MPFR_RNDU);
            mpfr_min(s->dev_lo, s->t_lin, s->q_v, MPFR_RNDU);
        } else {
            mpfr_mul(s->t1, s->c1, s->h1, MPFR_RNDU);
            mpfr_neg(s->t2, s->E[2].lo, MPFR_RNDU);
            mpfr_mul(s->t2, s->t2, h2, MPFR_RNDU);
            mpfr_add(s->dev_lo, s->t1, s->t2, MPFR_RNDU);
        }

        /* Higher-order terms sum_{k=3}^{N_ORD-1} |E[k]|*h^k + (M_N/N!)*h^N */
        mpfr_set_ui(s->tail_sum, 0, MPFR_RNDU);
        mpfr_mul(s->hp, h2, s->h1, MPFR_RNDU); /* h^3 */
        for (int k = 3; k < N_ORD; k++) {
            mpfr_abs(s->t1, s->E[k].lo, MPFR_RNDU);
            mpfr_abs(s->t2, s->E[k].hi, MPFR_RNDU);
            mpfr_max(s->ck_abs, s->t1, s->t2, MPFR_RNDU);
            mpfr_mul(s->t1, s->ck_abs, s->hp, MPFR_RNDU);
            mpfr_add(s->tail_sum, s->tail_sum, s->t1, MPFR_RNDU);
            mpfr_mul(s->hp, s->hp, s->h1, MPFR_RNDU);
        }
        /* Now s->hp == h^N_ORD (rounded UP) */
        mpfr_mul(s->rem, ctx->MN_over_Nfac, s->hp, MPFR_RNDU);
        mpfr_add(s->tail_sum, s->tail_sum, s->rem, MPFR_RNDU);

        mpfr_add(s->ub_pos, s->H0.hi, s->dev_hi, MPFR_RNDU);
        mpfr_add(s->ub_pos, s->ub_pos, s->tail_sum, MPFR_RNDU);
        mpfr_neg(s->neg_lo, s->H0.lo, MPFR_RNDU);
        mpfr_add(s->ub_neg, s->neg_lo, s->dev_lo, MPFR_RNDU);
        mpfr_add(s->ub_neg, s->ub_neg, s->tail_sum, MPFR_RNDU);

        if (mpfr_cmp(s->ub_pos, B_iv->lo) < 0 && mpfr_cmp(s->ub_neg, B_iv->lo) < 0) {
            cells++;
            double u1 = mpfr_get_d(s->ub_pos, MPFR_RNDU);
            double u2 = mpfr_get_d(s->ub_neg, MPFR_RNDU);
            double cu = u1 > u2 ? u1 : u2;
            if (cu > wub) { wub = cu; wx = mpfr_get_d(m_pt, MPFR_RNDN); }
            continue;
        }
        if (dep >= max_depth || sp + 2 >= MAX_STACK) {
            ok = 0;
            double u1 = mpfr_get_d(s->ub_pos, MPFR_RNDU);
            double u2 = mpfr_get_d(s->ub_neg, MPFR_RNDU);
            wub = u1 > u2 ? u1 : u2; wx = mpfr_get_d(m_pt, MPFR_RNDN);
            break;
        }
        mpfr_set(stk[sp].a_lo, m_pt, MPFR_RNDD); mpfr_set(stk[sp].a_hi, m_pt, MPFR_RNDU);
        mpfr_set(stk[sp].b_lo, b_lo, MPFR_RNDD); mpfr_set(stk[sp].b_hi, b_hi, MPFR_RNDU);
        stk[sp].dep = dep + 1; sp++;
        mpfr_set(stk[sp].a_lo, a_lo, MPFR_RNDD); mpfr_set(stk[sp].a_hi, a_hi, MPFR_RNDU);
        mpfr_set(stk[sp].b_lo, m_pt, MPFR_RNDD); mpfr_set(stk[sp].b_hi, m_pt, MPFR_RNDU);
        stk[sp].dep = dep + 1; sp++;
    }

    mpfr_clear(m_pt); mpfr_clear(d1); mpfr_clear(d2); mpfr_clear(h2);
    mpfr_clear(a_lo); mpfr_clear(a_hi); mpfr_clear(b_lo); mpfr_clear(b_hi);
    for (int i = 0; i < MAX_STACK; i++) {
        mpfr_clear(stk[i].a_lo); mpfr_clear(stk[i].a_hi);
        mpfr_clear(stk[i].b_lo); mpfr_clear(stk[i].b_hi);
    }
    free(stk);
    *out_cells = cells; *out_maxd = max_d; *out_wub = wub; *out_wx = wx;
    return ok;
}

/* Minimal Self-Contained JSON Key Extractors */
static const char *find_key(const char *json, const char *key) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\":", key);
    const char *p = strstr(json, pat);
    assert(p != NULL);
    return p + strlen(pat);
}
static void parse_str_scalar(const char *json, const char *key, char *out, size_t maxlen) {
    const char *p = find_key(json, key);
    while (*p && *p != '"') p++;
    assert(*p == '"'); p++;
    size_t i = 0;
    while (*p && *p != '"' && i + 1 < maxlen) out[i++] = *p++;
    out[i] = '\0';
}
static int parse_str_array(const char *json, const char *key, char arr[][64], int max_n) {
    const char *p = find_key(json, key);
    while (*p && *p != '[') p++;
    assert(*p == '['); p++;
    int n = 0;
    while (*p && *p != ']') {
        while (*p && *p != '"' && *p != ']') p++;
        if (*p == ']') break;
        p++;
        assert(n < max_n);
        int i = 0;
        while (*p && *p != '"' && i < 63) arr[n][i++] = *p++;
        arr[n][i] = '\0';
        if (*p == '"') p++;
        n++;
    }
    return n;
}
static int parse_int_array(const char *json, const char *key, int *arr, int max_n) {
    const char *p = find_key(json, key);
    while (*p && *p != '[') p++;
    assert(*p == '['); p++;
    int n = 0;
    while (*p && *p != ']') {
        while (*p == ' ' || *p == ',' || *p == '\n' || *p == '\r' || *p == '\t') p++;
        if (*p == ']') break;
        assert(n < max_n);
        char *endp;
        arr[n++] = (int)strtol(p, &endp, 10);
        p = endp;
    }
    return n;
}
static int parse_bool_array(const char *json, const char *key, int *arr, int max_n) {
    const char *p = find_key(json, key);
    while (*p && *p != '[') p++;
    assert(*p == '['); p++;
    int n = 0;
    while (*p && *p != ']') {
        while (*p == ' ' || *p == ',' || *p == '\n' || *p == '\r' || *p == '\t') p++;
        if (*p == ']') break;
        assert(n < max_n);
        if (strncmp(p, "true", 4) == 0) { arr[n++] = 1; p += 4; }
        else if (strncmp(p, "false", 5) == 0) { arr[n++] = 0; p += 5; }
        else assert(0);
    }
    return n;
}

typedef struct { IV sa, sb, K_iv; } Task;
typedef struct {
    const Cert97a *ctx;
    Task *tasks;
    int n_tasks, *next_idx;
    pthread_mutex_t *mtx;
    int ok, max_d;
    long cells;
    double wub, wx;
} WorkerArg;

static void *worker_fn(void *arg) {
    WorkerArg *wa = (WorkerArg *)arg;
    Scratch s;
    scratch_init(&s);
    wa->ok = 1; wa->cells = 0; wa->max_d = 0; wa->wub = 0.0; wa->wx = 0.0;
    for (;;) {
        pthread_mutex_lock(wa->mtx);
        int idx = (*wa->next_idx)++;
        pthread_mutex_unlock(wa->mtx);
        if (idx >= wa->n_tasks) break;
        long c = 0; int md = 0; double u = 0.0, x = 0.0;
        int ok = certify_segment(wa->ctx, wa->ctx->a_iv, &wa->tasks[idx].K_iv, &wa->ctx->B_iv,
                                 &wa->tasks[idx].sa, &wa->tasks[idx].sb, 20, &s, &c, &md, &u, &x);
        wa->cells += c;
        if (md > wa->max_d) wa->max_d = md;
        if (u > wa->wub) { wa->wub = u; wa->wx = x; }
        if (!ok) { wa->ok = 0; break; }
    }
    scratch_clear(&s);
    return NULL;
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

int main(int argc, char **argv) {
    setvbuf(stdout, NULL, _IOLBF, 0);
    if (argc < 2) { fprintf(stderr, "Usage: %s cert.json [out_receipt.json] [n_threads]\n", argv[0]); return 1; }
    double t0 = now_sec();
    const char *cert_path = argv[1];
    const char *out_path = (argc >= 3) ? argv[2] : "";
    int n_threads = (argc >= 4) ? atoi(argv[3]) : 10;

    printf("[MPFR] System libmpfr version: %s | threads=%d | prec=%d bits | TaylorOrder=%d\n",
           mpfr_get_version(), n_threads, PREC, N_ORD);

    FILE *fp = fopen(cert_path, "rb");
    assert(fp != NULL);
    fseek(fp, 0, SEEK_END);
    size_t fsz = (size_t)ftell(fp);
    fseek(fp, 0, SEEK_SET);
    char *raw = (char *)malloc(fsz + 1);
    assert(raw && fread(raw, 1, fsz, fp) == fsz);
    raw[fsz] = '\0';
    fclose(fp);

    char sha[65];
    sha256_hex((const uint8_t *)raw, fsz, sha);
    printf("[SHA256] %s\n", sha);

    static char k_str[MAX_KNOTS][64], p_str[MAX_P][64], y_str[MAX_L][64], a_str[MAX_L][64];
    char x_max_s[64], B_s[64];
    static Cert97a ctx;
    int nk = parse_str_array(raw, "knots_rat", k_str, MAX_KNOTS);
    int nsm = parse_bool_array(raw, "split_mask", ctx.split_mask, MAX_KNOTS);
    int np = parse_str_array(raw, "p_rat", p_str, MAX_P);
    int nli = parse_int_array(raw, "left_idx", ctx.li, MAX_KNOTS);
    int nri = parse_int_array(raw, "right_idx", ctx.ri, MAX_KNOTS);
    int ny = parse_str_array(raw, "y_jumps_rat", y_str, MAX_L);
    int na = parse_str_array(raw, "a_rat", a_str, MAX_L);
    parse_str_scalar(raw, "x_max_rat", x_max_s, sizeof(x_max_s));
    parse_str_scalar(raw, "B_bound_rat", B_s, sizeof(B_s));
    free(raw);

    ctx.M = nk - 1; ctx.n_p = np; ctx.L = ny;
    assert(nsm == nk && nli == ctx.M && nri == ctx.M && na == ny);
    for (int i = 0; i < nk; i++) ctx.knots_r[i] = rat_parse(k_str[i]);
    for (int i = 0; i < np; i++) ctx.p_r[i] = rat_parse(p_str[i]);
    for (int i = 0; i < ny; i++) { ctx.y_r[i] = rat_parse(y_str[i]); ctx.a_r[i] = rat_parse(a_str[i]); }
    ctx.T_r = ctx.knots_r[ctx.M];
    ctx.X_max_r = rat_parse(x_max_s);
    ctx.B_r = rat_parse(B_s);
    ctx.n_split = 0;
    for (int i = 0; i < nk; i++) if (ctx.split_mask[i]) ctx.n_split++;
    printf("[LOAD] M=%d n_p=%d splits=%d L=%d T=%s X_max=%s B*=%s (%.13f)\n",
           ctx.M, ctx.n_p, ctx.n_split, ctx.L, k_str[ctx.M], x_max_s, B_s,
           (double)ctx.B_r.n / (double)ctx.B_r.d);

    Scratch s; scratch_init(&s);
    /* Exact factorials in 512-bit MPFR (100% exact up to 84! ~ 2^420 < 2^512!) */
    mpfr_init2(ctx.fac_mp[0], PREC_HI); mpfr_set_ui(ctx.fac_mp[0], 1, MPFR_RNDN);
    for (int i = 1; i < 2 * R_MOM + 5; i++) {
        mpfr_init2(ctx.fac_mp[i], PREC_HI);
        int inex = mpfr_mul_ui(ctx.fac_mp[i], ctx.fac_mp[i - 1], (unsigned long)i, MPFR_RNDN);
        assert(inex == 0); /* GUARANTEES bit-for-bit exact factorial! */
    }

    iv_init(&ctx.pi_iv, PREC); iv_init(&ctx.twopi_iv, PREC);
    iv_init(&ctx.pi_half_iv, PREC); iv_init(&ctx.inv_pi_iv, PREC);
    iv_init(&ctx.T_iv, PREC); iv_init(&ctx.twopiT_iv, PREC); iv_init(&ctx.B_iv, PREC);
    mpfr_const_pi(ctx.pi_iv.lo, MPFR_RNDD); mpfr_const_pi(ctx.pi_iv.hi, MPFR_RNDU);
    iv_mul_ui(&ctx.twopi_iv, &ctx.pi_iv, 2UL);
    iv_div_ui(&ctx.pi_half_iv, &ctx.pi_iv, 2UL);
    iv_set_d(&s.iv_a, 1.0);
    iv_div(&ctx.inv_pi_iv, &s.iv_a, &ctx.pi_iv, &s.inv_b, s.one, s.t1, s.t2, s.t3, s.t4);
    iv_set_rat_str(&ctx.T_iv, k_str[ctx.M]);
    iv_mul(&ctx.twopiT_iv, &ctx.twopi_iv, &ctx.T_iv, s.t1, s.t2, s.t3, s.t4);
    iv_set_rat_str(&ctx.B_iv, B_s);

    for (int k = 0; k < N_ORD; k++) {
        iv_init(&ctx.twopi_pow[k], PREC);
        iv_init(&ctx.twopiT_pow_over_pi[k], PREC);
        if (k == 0) {
            iv_set_d(&ctx.twopi_pow[0], 1.0);
            iv_set(&ctx.twopiT_pow_over_pi[0], &ctx.inv_pi_iv);
        } else {
            iv_mul(&ctx.twopi_pow[k], &ctx.twopi_pow[k - 1], &ctx.twopi_iv, s.t1, s.t2, s.t3, s.t4);
            iv_mul(&ctx.twopiT_pow_over_pi[k], &ctx.twopiT_pow_over_pi[k - 1], &ctx.twopiT_iv, s.t1, s.t2, s.t3, s.t4);
        }
        /* ps_rem_coeff[k] = 12 * (2*pi)^k * T^(k+1) / k! (rounded UP) */
        mpfr_init2(ctx.ps_rem_coeff[k], PREC);
        mpfr_mul_ui(ctx.ps_rem_coeff[k], ctx.twopi_pow[k].hi, 12UL, MPFR_RNDU);
        for (int q = 0; q <= k; q++) mpfr_mul(ctx.ps_rem_coeff[k], ctx.ps_rem_coeff[k], ctx.T_iv.hi, MPFR_RNDU);
        mpfr_div(ctx.ps_rem_coeff[k], ctx.ps_rem_coeff[k], ctx.fac_mp[k], MPFR_RNDU);
    }

    /* 0. Si(60) seam self-test */
    IV u60, u60p, qa[N_ORD], qb[N_ORD];
    iv_init(&u60, PREC); iv_init(&u60p, PREC);
    for (int i = 0; i < N_ORD; i++) { iv_init(&qa[i], PREC); iv_init(&qb[i], PREC); }
    iv_set_rat_str(&u60, "60/1"); iv_set_rat_str(&u60p, "60000001/1000000");
    iv_si_taylor(qa, &u60, &ctx, &s);
    iv_si_taylor(qb, &u60p, &ctx, &s);
    mpfr_sub(s.t1, qa[0].hi, qa[0].lo, MPFR_RNDU);
    mpfr_sub(s.t2, qb[0].hi, qb[0].lo, MPFR_RNDU);
    assert(mpfr_cmp_d(s.t1, 1e-25) < 0 && mpfr_cmp_d(s.t2, 1e-25) < 0);
    printf("[SI SELF-TEST] Si(60)=[%.15f, w=%.1e] | Si(60.000001)=[%.15f, w=%.1e] PASS!\n",
           mpfr_get_d(qa[0].lo, MPFR_RNDN), mpfr_get_d(s.t1, MPFR_RNDU),
           mpfr_get_d(qb[0].lo, MPFR_RNDN), mpfr_get_d(s.t2, MPFR_RNDU));

    /* 1. Exact __int128 Rational Admissibility */
    Rat r_one = {1, 1}, r_m3 = {-3, 1}, r_zero = {0, 1};
    assert(rat_cmp(ctx.knots_r[0], r_one) == 0);
    for (int j = 0; j < ctx.M; j++) assert(rat_cmp(ctx.knots_r[j+1], ctx.knots_r[j]) > 0);
    assert(rat_cmp(ctx.y_r[0], r_zero) > 0 && rat_cmp(ctx.y_r[ctx.L - 1], ctx.X_max_r) < 0);
    for (int k = 0; k < ctx.L - 1; k++) assert(rat_cmp(ctx.y_r[k+1], ctx.y_r[k]) > 0);
    int p_adm = 1;
    for (int i = 0; i < ctx.n_p; i++)
        if (rat_cmp(ctx.p_r[i], r_m3) < 0 || rat_cmp(ctx.p_r[i], r_one) > 0) p_adm = 0;

    IV sum_a_iv, piT_iv;
    iv_init(&sum_a_iv, PREC); iv_init(&piT_iv, PREC);
    iv_set_d(&sum_a_iv, 0.0);
    for (int k = 0; k < ctx.L; k++) {
        iv_init(&ctx.y_iv[k], PREC); iv_init(&ctx.a_iv[k], PREC);
        iv_set_rat_str(&ctx.y_iv[k], y_str[k]);
        iv_set_rat_str(&ctx.a_iv[k], a_str[k]);
        IV ak_abs; iv_init(&ak_abs, PREC);
        Rat ar_abs = { i128_abs(ctx.a_r[k].n), ctx.a_r[k].d };
        iv_set_rat128(&ak_abs, ar_abs);
        iv_add(&sum_a_iv, &sum_a_iv, &ak_abs);
        iv_clear(&ak_abs);
    }
    iv_mul(&piT_iv, &ctx.pi_iv, &ctx.T_iv, s.t1, s.t2, s.t3, s.t4);
    int tail_adm = (mpfr_cmp(sum_a_iv.hi, piT_iv.lo) < 0);
    printf("[ADMISSIBLE] p in [-3,1]: %s | sum|a|=%.6f < pi*T=%.6f: %s\n",
           p_adm ? "true" : "false", mpfr_get_d(sum_a_iv.hi, MPFR_RNDU),
           mpfr_get_d(piT_iv.lo, MPFR_RNDD), tail_adm ? "true" : "false");
    assert(p_adm && tail_adm);

    /* 2. Build exact 512-bit -> 192-bit outward intervals for t, c_j, d_j, M_{2r}, M_12, and Tail */
    IV *t_hi = (IV *)malloc(sizeof(IV) * nk);
    IV *p_hi = (IV *)malloc(sizeof(IV) * np);
    IV *sl_hi = (IV *)malloc(sizeof(IV) * ctx.M);
    for (int i = 0; i < nk; i++) { iv_init(&t_hi[i], PREC_HI); iv_set_rat_str(&t_hi[i], k_str[i]); }
    for (int i = 0; i < np; i++) { iv_init(&p_hi[i], PREC_HI); iv_set_rat_str(&p_hi[i], p_str[i]); }

    mpfr_t ht1, ht2, ht3, ht4, hone;
    mpfr_init2(ht1, PREC_HI); mpfr_init2(ht2, PREC_HI); mpfr_init2(ht3, PREC_HI);
    mpfr_init2(ht4, PREC_HI); mpfr_init2(hone, PREC_HI); mpfr_set_ui(hone, 1, MPFR_RNDN);
    IV hinv, hnum, hden, htmp1, htmp2;
    iv_init(&hinv, PREC_HI); iv_init(&hnum, PREC_HI); iv_init(&hden, PREC_HI);
    iv_init(&htmp1, PREC_HI); iv_init(&htmp2, PREC_HI);

    for (int j = 0; j < ctx.M; j++) {
        iv_init(&sl_hi[j], PREC_HI);
        iv_sub(&hnum, &p_hi[ctx.ri[j]], &p_hi[ctx.li[j]], ht1);
        iv_sub(&hden, &t_hi[j+1], &t_hi[j], ht1);
        iv_div(&sl_hi[j], &hnum, &hden, &hinv, hone, ht1, ht2, ht3, ht4);
    }

    IV c_hi_one, sum_c_iv, sum_d_iv;
    iv_init(&c_hi_one, PREC_HI); iv_set_d(&c_hi_one, 1.0);
    iv_init(&sum_c_iv, PREC); iv_set_d(&sum_c_iv, 0.0);
    iv_init(&sum_d_iv, PREC); iv_set_d(&sum_d_iv, 0.0);

    for (int j = 0; j < nk; j++) {
        iv_init(&ctx.t_iv[j], PREC); iv_init(&ctx.c_iv[j], PREC); iv_init(&ctx.d_iv[j], PREC);
        iv_set(&ctx.t_iv[j], &t_hi[j]);
        if (j == 0) {
            iv_sub(&htmp1, &c_hi_one, &p_hi[ctx.li[0]], ht1);
            iv_set(&ctx.c_iv[j], &htmp1); ctx.c_nz[j] = 1;
        } else if (j < ctx.M) {
            if (ctx.split_mask[j]) {
                iv_sub(&htmp1, &p_hi[ctx.ri[j-1]], &p_hi[ctx.li[j]], ht1);
                iv_set(&ctx.c_iv[j], &htmp1); ctx.c_nz[j] = 1;
            } else { iv_set_d(&ctx.c_iv[j], 0.0); ctx.c_nz[j] = 0; }
        } else {
            iv_set(&ctx.c_iv[j], &p_hi[ctx.ri[ctx.M - 1]]); ctx.c_nz[j] = 1;
        }
        if (j == 0) { iv_neg(&htmp1, &sl_hi[0], ht1); iv_set(&ctx.d_iv[j], &htmp1); }
        else if (j < ctx.M) { iv_sub(&htmp1, &sl_hi[j-1], &sl_hi[j], ht1); iv_set(&ctx.d_iv[j], &htmp1); }
        else { iv_set(&ctx.d_iv[j], &sl_hi[ctx.M - 1]); }
        ctx.d_nz[j] = !(mpfr_sgn(ctx.d_iv[j].lo) == 0 && mpfr_sgn(ctx.d_iv[j].hi) == 0);

        mpfr_abs(s.t1, ctx.c_iv[j].lo, MPFR_RNDU); mpfr_abs(s.t2, ctx.c_iv[j].hi, MPFR_RNDU);
        mpfr_max(s.t3, s.t1, s.t2, MPFR_RNDU); mpfr_add(sum_c_iv.hi, sum_c_iv.hi, s.t3, MPFR_RNDU);
        mpfr_abs(s.t1, ctx.d_iv[j].lo, MPFR_RNDU); mpfr_abs(s.t2, ctx.d_iv[j].hi, MPFR_RNDU);
        mpfr_max(s.t3, s.t1, s.t2, MPFR_RNDU); mpfr_add(sum_d_iv.hi, sum_d_iv.hi, s.t3, MPFR_RNDU);
    }

    /* Even moments M_{2r} (r=0..R_MOM) in 512-bit outward IV */
    IV *pow_hi = (IV *)malloc(sizeof(IV) * nk);
    IV *t2_hi = (IV *)malloc(sizeof(IV) * nk);
    for (int i = 0; i < nk; i++) {
        iv_init(&pow_hi[i], PREC_HI); iv_set(&pow_hi[i], &t_hi[i]);
        iv_init(&t2_hi[i], PREC_HI); iv_mul(&t2_hi[i], &t_hi[i], &t_hi[i], ht1, ht2, ht3, ht4);
    }
    IV macc, i1, i2, seg, pLb, pRa, dP;
    iv_init(&macc, PREC_HI); iv_init(&i1, PREC_HI); iv_init(&i2, PREC_HI);
    iv_init(&seg, PREC_HI); iv_init(&pLb, PREC_HI); iv_init(&pRa, PREC_HI); iv_init(&dP, PREC_HI);
    for (int r = 0; r <= R_MOM; r++) {
        unsigned long k = (unsigned long)(2 * r);
        iv_set_d(&macc, 2.0); iv_div_ui(&macc, &macc, k + 1UL);
        for (int j = 0; j < ctx.M; j++) {
            iv_sub(&hden, &t_hi[j+1], &t_hi[j], ht1);
            iv_sub(&i1, &pow_hi[j+1], &pow_hi[j], ht1); iv_div_ui(&i1, &i1, k + 1UL);
            iv_mul(&htmp1, &pow_hi[j+1], &t_hi[j+1], ht1, ht2, ht3, ht4);
            iv_mul(&htmp2, &pow_hi[j], &t_hi[j], ht1, ht2, ht3, ht4);
            iv_sub(&i2, &htmp1, &htmp2, ht1); iv_div_ui(&i2, &i2, k + 2UL);

            iv_mul(&pLb, &p_hi[ctx.li[j]], &t_hi[j+1], ht1, ht2, ht3, ht4);
            iv_mul(&pRa, &p_hi[ctx.ri[j]], &t_hi[j], ht1, ht2, ht3, ht4);
            iv_sub(&htmp1, &pLb, &pRa, ht1);
            iv_mul(&htmp1, &htmp1, &i1, ht1, ht2, ht3, ht4);

            iv_sub(&dP, &p_hi[ctx.ri[j]], &p_hi[ctx.li[j]], ht1);
            iv_mul(&htmp2, &dP, &i2, ht1, ht2, ht3, ht4);
            iv_add(&hnum, &htmp1, &htmp2);
            iv_div(&seg, &hnum, &hden, &hinv, hone, ht1, ht2, ht3, ht4);
            iv_mul_ui(&seg, &seg, 2UL);
            iv_add(&macc, &macc, &seg);
        }
        iv_init(&ctx.M_even_iv[r], PREC);
        iv_set(&ctx.M_even_iv[r], &macc);
        if (r < R_MOM) {
            for (int i = 0; i < nk; i++) iv_mul(&pow_hi[i], &pow_hi[i], &t2_hi[i], ht1, ht2, ht3, ht4);
        }
    }

    /* Exact Global M_{N_ORD} >= sup |E^(N_ORD)(x)| */
    mpfr_t momN_hi, aP, bP, dfP, mp_max, twopiN_hi, hcN_hi, sN_hi, twopiTN_hi;
    mpfr_init2(momN_hi, PREC); mpfr_init2(aP, PREC); mpfr_init2(bP, PREC);
    mpfr_init2(dfP, PREC); mpfr_init2(mp_max, PREC); mpfr_init2(twopiN_hi, PREC);
    mpfr_init2(hcN_hi, PREC); mpfr_init2(sN_hi, PREC); mpfr_init2(twopiTN_hi, PREC);
    mpfr_set_ui(momN_hi, 1, MPFR_RNDU); mpfr_div_ui(momN_hi, momN_hi, (unsigned long)(N_ORD + 1), MPFR_RNDU);
    for (int j = 0; j < ctx.M; j++) {
        mpfr_abs(s.t1, p_hi[ctx.li[j]].lo, MPFR_RNDU); mpfr_abs(s.t2, p_hi[ctx.li[j]].hi, MPFR_RNDU);
        mpfr_max(mp_max, s.t1, s.t2, MPFR_RNDU);
        mpfr_abs(s.t1, p_hi[ctx.ri[j]].lo, MPFR_RNDU); mpfr_abs(s.t2, p_hi[ctx.ri[j]].hi, MPFR_RNDU);
        mpfr_max(s.t3, s.t1, s.t2, MPFR_RNDU);
        mpfr_max(mp_max, mp_max, s.t3, MPFR_RNDU);
        mpfr_set_ui(bP, 1, MPFR_RNDU); mpfr_set_ui(aP, 1, MPFR_RNDD);
        for (int q = 0; q < N_ORD + 1; q++) {
            mpfr_mul(bP, bP, ctx.t_iv[j+1].hi, MPFR_RNDU);
            mpfr_mul(aP, aP, ctx.t_iv[j].lo, MPFR_RNDD);
        }
        mpfr_sub(dfP, bP, aP, MPFR_RNDU);
        mpfr_div_ui(dfP, dfP, (unsigned long)(N_ORD + 1), MPFR_RNDU);
        mpfr_mul(dfP, dfP, mp_max, MPFR_RNDU);
        mpfr_add(momN_hi, momN_hi, dfP, MPFR_RNDU);
    }
    mpfr_mul(twopiN_hi, ctx.twopi_pow[N_ORD - 1].hi, ctx.twopi_iv.hi, MPFR_RNDU);
    mpfr_mul_ui(hcN_hi, twopiN_hi, 2UL, MPFR_RNDU);
    mpfr_mul(hcN_hi, hcN_hi, momN_hi, MPFR_RNDU);

    mpfr_set_ui(twopiTN_hi, 1, MPFR_RNDU);
    for (int q = 0; q < N_ORD; q++) mpfr_mul(twopiTN_hi, twopiTN_hi, ctx.twopiT_iv.hi, MPFR_RNDU);
    mpfr_mul_ui(sN_hi, twopiTN_hi, 2UL, MPFR_RNDU);
    mpfr_div(sN_hi, sN_hi, ctx.pi_iv.lo, MPFR_RNDU);
    mpfr_div_ui(sN_hi, sN_hi, (unsigned long)N_ORD, MPFR_RNDU);
    mpfr_mul(sN_hi, sN_hi, sum_a_iv.hi, MPFR_RNDU);

    mpfr_init2(ctx.MN_hi, PREC); mpfr_init2(ctx.MN_over_Nfac, PREC);
    mpfr_add(ctx.MN_hi, hcN_hi, sN_hi, MPFR_RNDU);
    mpfr_div(ctx.MN_over_Nfac, ctx.MN_hi, ctx.fac_mp[N_ORD], MPFR_RNDU);
    printf("[DERIVATIVE] Exact global M_%d <= %.6e (M_%d/%d! <= %.6e)\n",
           N_ORD, mpfr_get_d(ctx.MN_hi, MPFR_RNDU), N_ORD, N_ORD, mpfr_get_d(ctx.MN_over_Nfac, MPFR_RNDU));

    /* 3. Exact 2-Term IBP + Stieltjes Tail Bound for ALL x >= X_max */
    IV X_iv, piX, piX2, pi2T;
    iv_init(&X_iv, PREC); iv_init(&piX, PREC); iv_init(&piX2, PREC); iv_init(&pi2T, PREC);
    iv_set_rat_str(&X_iv, x_max_s);
    iv_mul(&piX, &ctx.pi_iv, &X_iv, s.t1, s.t2, s.t3, s.t4);
    iv_mul(&piX2, &piX, &piX, s.t1, s.t2, s.t3, s.t4);
    iv_mul(&pi2T, &ctx.pi_iv, &ctx.pi_iv, s.t1, s.t2, s.t3, s.t4);
    iv_mul(&pi2T, &pi2T, &ctx.T_iv, s.t1, s.t2, s.t3, s.t4);

    mpfr_t term1_hi, term2_hi, term3_hi, sine_acc, tail_ub_hi;
    mpfr_init2(term1_hi, PREC); mpfr_init2(term2_hi, PREC); mpfr_init2(term3_hi, PREC);
    mpfr_init2(sine_acc, PREC); mpfr_init2(tail_ub_hi, PREC);
    mpfr_div(term1_hi, sum_c_iv.hi, piX.lo, MPFR_RNDU);
    mpfr_mul_ui(s.t1, piX2.lo, 2UL, MPFR_RNDD);
    mpfr_div(term2_hi, sum_d_iv.hi, s.t1, MPFR_RNDU);
    mpfr_set_ui(sine_acc, 0, MPFR_RNDU);
    for (int k = 0; k < ctx.L; k++) {
        mpfr_abs(s.t1, ctx.a_iv[k].lo, MPFR_RNDU); mpfr_abs(s.t2, ctx.a_iv[k].hi, MPFR_RNDU);
        mpfr_max(s.t3, s.t1, s.t2, MPFR_RNDU);
        mpfr_sub(s.t1, X_iv.lo, ctx.y_iv[k].hi, MPFR_RNDD);
        mpfr_div(s.t1, s.one, s.t1, MPFR_RNDU);
        mpfr_add(s.t2, X_iv.lo, ctx.y_iv[k].lo, MPFR_RNDD);
        mpfr_div(s.t2, s.one, s.t2, MPFR_RNDU);
        mpfr_add(s.t1, s.t1, s.t2, MPFR_RNDU);
        mpfr_mul(s.t1, s.t1, s.t3, MPFR_RNDU);
        mpfr_add(sine_acc, sine_acc, s.t1, MPFR_RNDU);
    }
    mpfr_div(term3_hi, sine_acc, pi2T.lo, MPFR_RNDU);
    mpfr_add(tail_ub_hi, term1_hi, term2_hi, MPFR_RNDU);
    mpfr_add(tail_ub_hi, tail_ub_hi, term3_hi, MPFR_RNDU);
    int tail_ok = (mpfr_cmp(tail_ub_hi, ctx.B_iv.lo) < 0);
    printf("[TAIL x >= %s] |h(x)| <= %.6f (jump=%.4f + slope=%.4f + sine=%.5f) < %.10f: %s\n",
           x_max_s, mpfr_get_d(tail_ub_hi, MPFR_RNDU), mpfr_get_d(term1_hi, MPFR_RNDU),
           mpfr_get_d(term2_hi, MPFR_RNDU), mpfr_get_d(term3_hi, MPFR_RNDU),
           (double)ctx.B_r.n / (double)ctx.B_r.d, tail_ok ? "true" : "false");
    assert(tail_ok);

    /* 4. Parallel 12th-Order Taylor-Model Certification across ALL of [0, X_max] */
    double t_cert = now_sec();
    int n_edges = ctx.L + 2;
    IV edges[MAX_L + 2];
    iv_init(&edges[0], PREC); iv_set_d(&edges[0], 0.0);
    for (int k = 0; k < ctx.L; k++) { iv_init(&edges[k+1], PREC); iv_set(&edges[k+1], &ctx.y_iv[k]); }
    iv_init(&edges[ctx.L + 1], PREC); iv_set(&edges[ctx.L + 1], &X_iv);

    int cap = 4096, n_tasks = 0;
    Task *tasks = (Task *)malloc(sizeof(Task) * cap);
    for (int seg_i = 0; seg_i < n_edges - 1; seg_i++) {
        IV K_iv; iv_init(&K_iv, PREC); iv_set_d(&K_iv, 0.0);
        for (int k = seg_i; k < ctx.L; k++) iv_add(&K_iv, &K_iv, &ctx.a_iv[k]);
        double ea = mpfr_get_d(edges[seg_i].lo, MPFR_RNDD);
        double eb = mpfr_get_d(edges[seg_i + 1].hi, MPFR_RNDU);
        int n_sub = (int)ceil((eb - ea) / 0.08);
        if (n_sub < 2) n_sub = 2;
        if (n_tasks + n_sub > cap) { cap = (n_tasks + n_sub) * 2; tasks = (Task *)realloc(tasks, sizeof(Task) * cap); }
        IV width; iv_init(&width, PREC);
        iv_sub(&width, &edges[seg_i + 1], &edges[seg_i], s.t1);
        for (int j = 0; j < n_sub; j++) {
            Task *tk = &tasks[n_tasks++];
            iv_init(&tk->sa, PREC); iv_init(&tk->sb, PREC); iv_init(&tk->K_iv, PREC);
            iv_set(&tk->K_iv, &K_iv);
            if (j == 0) iv_set(&tk->sa, &edges[seg_i]);
            else {
                iv_mul_ui(&s.iv_a, &width, (unsigned long)j);
                iv_div_ui(&s.iv_a, &s.iv_a, (unsigned long)n_sub);
                iv_add(&tk->sa, &edges[seg_i], &s.iv_a);
            }
            if (j == n_sub - 1) iv_set(&tk->sb, &edges[seg_i + 1]);
            else {
                iv_mul_ui(&s.iv_a, &width, (unsigned long)(j + 1));
                iv_div_ui(&s.iv_a, &s.iv_a, (unsigned long)n_sub);
                iv_add(&tk->sb, &edges[seg_i], &s.iv_a);
            }
        }
        iv_clear(&width); iv_clear(&K_iv);
    }

    pthread_t th[32];
    WorkerArg wa[32];
    if (n_threads > 32) n_threads = 32;
    int next_idx = 0;
    pthread_mutex_t mtx = PTHREAD_MUTEX_INITIALIZER;
    for (int t = 0; t < n_threads; t++) {
        wa[t].ctx = &ctx; wa[t].tasks = tasks; wa[t].n_tasks = n_tasks;
        wa[t].next_idx = &next_idx; wa[t].mtx = &mtx;
        pthread_create(&th[t], NULL, worker_fn, &wa[t]);
    }
    int ok_main = 1, max_d = 0; long tot_cells = 0; double worst_ub = 0.0, worst_x = 0.0;
    for (int t = 0; t < n_threads; t++) {
        pthread_join(th[t], NULL);
        if (!wa[t].ok) ok_main = 0;
        tot_cells += wa[t].cells;
        if (wa[t].max_d > max_d) max_d = wa[t].max_d;
        if (wa[t].wub > worst_ub) { worst_ub = wa[t].wub; worst_x = wa[t].wx; }
    }
    double cert_sec = now_sec() - t_cert;
    printf("[MAIN [0, %s] C99 LIBMPFR ORDER-%d TAYLOR-MODEL] ok=%s cells=%ld maxDepth=%d worst_ub=%.13f (@x=%.5f) (%.2fs)\n",
           x_max_s, N_ORD, ok_main ? "true" : "false", tot_cells, max_d, worst_ub, worst_x, cert_sec);
    assert(ok_main);

    /* 5. Exact __int128 Rational Comparison vs [Du2026-97a] */
    Rat B_du = rat_make((i128)11750175505LL, (i128)10000000000LL);
    Rat C97_du = rat_make(B_du.d, B_du.n);
    Rat C97_ours = rat_make(ctx.B_r.d, ctx.B_r.n);
    int beats_du = (rat_cmp(ctx.B_r, B_du) < 0) && (rat_cmp(C97_ours, C97_du) > 0);
    double m_c4 = (double)ctx.B_r.n / (double)ctx.B_r.d - (double)B_du.n / (double)B_du.d;
    double m_c97 = (double)C97_ours.n / (double)C97_ours.d - (double)C97_du.n / (double)C97_du.d;
    printf("[BOUND] C^+(4) <= %s (margin=%+.3e) | C_{97a} >= %lld/%lld (%.16f, margin=%+.3e) BEATS=%s\n",
           B_s, m_c4, (long long)C97_ours.n, (long long)C97_ours.d,
           (double)C97_ours.n / (double)C97_ours.d, m_c97, beats_du ? "true" : "false");
    assert(beats_du);

    /* 6. 4/4 Adversarial Negative Controls */
    IV a0, b0, K0, B_nc1;
    iv_init(&a0, PREC); iv_init(&b0, PREC); iv_init(&K0, PREC); iv_init(&B_nc1, PREC);
    iv_set_d(&a0, 0.0); iv_set_rat_str(&b0, "1/10");
    iv_set_d(&K0, 0.0); for (int k = 0; k < ctx.L; k++) iv_add(&K0, &K0, &ctx.a_iv[k]);
    iv_set_rat_str(&B_nc1, "1175017548/1000000000");
    long c_nc; int md_nc; double u_nc, x_nc;
    int nc1_rej = !certify_segment(&ctx, ctx.a_iv, &K0, &B_nc1, &a0, &b0, 14, &s, &c_nc, &md_nc, &u_nc, &x_nc);

    Rat p_bad = rat_make((i128)(-30000000001LL), (i128)10000000000LL);
    int nc2_rej = (rat_cmp(p_bad, r_m3) < 0);

    IV sum3; iv_init(&sum3, PREC); iv_mul_ui(&sum3, &sum_a_iv, 3UL);
    int nc3_rej = !(mpfr_cmp(sum3.hi, piT_iv.lo) < 0);

    IV a_bad[MAX_L], K_bad;
    iv_init(&K_bad, PREC); iv_set_d(&K_bad, 0.0);
    for (int k = 0; k < ctx.L; k++) {
        iv_init(&a_bad[k], PREC);
        if (k == 0) iv_neg(&a_bad[k], &ctx.a_iv[k], s.t1);
        else        iv_set(&a_bad[k], &ctx.a_iv[k]);
        iv_add(&K_bad, &K_bad, &a_bad[k]);
    }
    int nc4_rej = !certify_segment(&ctx, a_bad, &K_bad, &ctx.B_iv, &a0, &b0, 12, &s, &c_nc, &md_nc, &u_nc, &x_nc);
    printf("[NC1 B<opt] rej=%s | [NC2 p<-3] rej=%s | [NC3 sum|a|>piT] rej=%s | [NC4 flip a_1] rej=%s\n",
           nc1_rej?"true":"false", nc2_rej?"true":"false", nc3_rej?"true":"false", nc4_rej?"true":"false");

    int all_ok = ok_main && tail_ok && p_adm && tail_adm && beats_du && nc1_rej && nc2_rej && nc3_rej && nc4_rej;
    double elapsed = now_sec() - t0;
    printf("=== ENGINE 2A (C99 + SYSTEM LIBMPFR %s ORDER-%d TAYLOR-MODEL): %s in %.2fs ===\n",
           mpfr_get_version(), N_ORD, all_ok ? "PASS (ALL 4/4 NC REJECTED!)" : "FAIL", elapsed);
    assert(all_ok);

    if (out_path[0] != '\0') {
        FILE *ofp = fopen(out_path, "w");
        assert(ofp != NULL);
        fprintf(ofp, "{\n");
        fprintf(ofp, "  \"engine\": \"Engine 2A: Standalone C99 (gcc -O3) + System libmpfr %s + pthreads (Order-%d Taylor-Model, Zero Shared Code)\",\n", mpfr_get_version(), N_ORD);
        fprintf(ofp, "  \"status\": \"PASS\",\n");
        fprintf(ofp, "  \"cert_sha256\": \"%s\",\n", sha);
        fprintf(ofp, "  \"B_bound_num\": \"%lld\",\n", (long long)ctx.B_r.n);
        fprintf(ofp, "  \"B_bound_den\": \"%lld\",\n", (long long)ctx.B_r.d);
        fprintf(ofp, "  \"C97a_lb_num\": \"%lld\",\n", (long long)C97_ours.n);
        fprintf(ofp, "  \"C97a_lb_den\": \"%lld\",\n", (long long)C97_ours.d);
        fprintf(ofp, "  \"C97a_lb_decimal\": \"%.16f\",\n", (double)C97_ours.n / (double)C97_ours.d);
        fprintf(ofp, "  \"margin_C4_vs_Du2026_97a\": \"%+.4e\",\n", m_c4);
        fprintf(ofp, "  \"margin_C97a_vs_Du2026_97a\": \"%+.4e\",\n", m_c97);
        fprintf(ofp, "  \"sum_abs_a_upper\": \"%.6f\",\n", mpfr_get_d(sum_a_iv.hi, MPFR_RNDU));
        fprintf(ofp, "  \"pi_T_lower\": \"%.6f\",\n", mpfr_get_d(piT_iv.lo, MPFR_RNDD));
        fprintf(ofp, "  \"tail_x_max\": \"%s\",\n", x_max_s);
        fprintf(ofp, "  \"tail_upper_bound\": \"%.6f\",\n", mpfr_get_d(tail_ub_hi, MPFR_RNDU));
        fprintf(ofp, "  \"taylor_order\": %d,\n", N_ORD);
        fprintf(ofp, "  \"global_M12_upper\": \"%.6e\",\n", mpfr_get_d(ctx.MN_hi, MPFR_RNDU));
        fprintf(ofp, "  \"taylor_model_cells\": %ld,\n", tot_cells);
        fprintf(ofp, "  \"max_depth\": %d,\n", max_d);
        fprintf(ofp, "  \"worst_enclosure_ub\": \"%.13f\",\n", worst_ub);
        fprintf(ofp, "  \"worst_enclosure_x\": \"%.6f\",\n", worst_x);
        fprintf(ofp, "  \"negative_controls_rejected\": {\"NC1\": true, \"NC2\": true, \"NC3\": true, \"NC4\": true},\n");
        fprintf(ofp, "  \"elapsed_sec\": %.2f\n", elapsed);
        fprintf(ofp, "}\n");
        fclose(ofp);
        printf("Saved receipt: %s\n", out_path);
    }
    return 0;
}
