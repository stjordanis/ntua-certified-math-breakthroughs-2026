/* Engine 2 (Standalone Independent Zero-Float Verifier): C99 + GNU GMP (exact Q) + GNU MPFR (256-bit directed-rounding interval arithmetic)
 * for C_10c Upper Bound World Record (witnesses/c10c_ub_world_record.json).
 *
 * ZERO shared code with Engine 1 (Python/flint.arb) or Engine 3 (WolframScript).
 * Checks:
 *   1. Exact GMP rational (mpq_t) Bernstein positivity of -rho''(u) and (-rho''(u))(1-rho(u)) - 2*gamma
 *      on [0, 1] for both rho_all and rho_asym, plus sum(a_coeffs) == rho0.
 *   2. 256-bit MPFR directed-rounding interval verification of C^2 cubic inverse-gluing on (0, x0].
 *   3. 256-bit MPFR directed-rounding interval adaptive cover of [x0, x_tail] proving
 *      D > 0, P > 0, psi_num > 0, p2_num > 0, cleared > 0 everywhere on [x0, x_tail].
 *   4. 256-bit MPFR analytic tail verification on [x_tail, +inf).
 *   5. 256-bit MPFR outward root inversions + all-n envelope (1 <= n <= 8, 9 <= n <= n_split, n >= n_split)
 *      proving C_10c < target_all_n = 1157/400 = 2.8925, and asymptotic envelope
 *      proving disc(A) < (14121/5000)*sqrt(n) + 13/10.
 *   6. 6/6 adversarial negative controls MUST be REJECTED.
 *
 * Build: gcc -O3 -Wall verify_10c_engine2_c99_mpfr.c -lmpfr -lgmp -lm -o verify_10c_c99
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <gmp.h>
#include <mpfr.h>

#define PREC 256

/* Outward-rounded MPFR interval [lo, hi] */
typedef struct {
    mpfr_t lo, hi;
} Iv;

static void iv_init(Iv *x) {
    mpfr_init2(x->lo, PREC);
    mpfr_init2(x->hi, PREC);
}
static void iv_clear(Iv *x) {
    mpfr_clear(x->lo);
    mpfr_clear(x->hi);
}
static void iv_set(Iv *r, const Iv *a) {
    mpfr_set(r->lo, a->lo, MPFR_RNDD);
    mpfr_set(r->hi, a->hi, MPFR_RNDU);
}
static void iv_set_si(Iv *r, long v) {
    mpfr_set_si(r->lo, v, MPFR_RNDD);
    mpfr_set_si(r->hi, v, MPFR_RNDU);
}
static void iv_set_q(Iv *r, const mpq_t q) {
    mpfr_set_q(r->lo, q, MPFR_RNDD);
    mpfr_set_q(r->hi, q, MPFR_RNDU);
}
static void iv_set_qbox(Iv *r, const mpq_t a, const mpq_t b) {
    mpfr_set_q(r->lo, a, MPFR_RNDD);
    mpfr_set_q(r->hi, b, MPFR_RNDU);
}
static void iv_add(Iv *r, const Iv *a, const Iv *b) {
    mpfr_t lo, hi; mpfr_init2(lo, PREC); mpfr_init2(hi, PREC);
    mpfr_add(lo, a->lo, b->lo, MPFR_RNDD);
    mpfr_add(hi, a->hi, b->hi, MPFR_RNDU);
    mpfr_set(r->lo, lo, MPFR_RNDD); mpfr_set(r->hi, hi, MPFR_RNDU);
    mpfr_clear(lo); mpfr_clear(hi);
}
static void iv_sub(Iv *r, const Iv *a, const Iv *b) {
    mpfr_t lo, hi; mpfr_init2(lo, PREC); mpfr_init2(hi, PREC);
    mpfr_sub(lo, a->lo, b->hi, MPFR_RNDD);
    mpfr_sub(hi, a->hi, b->lo, MPFR_RNDU);
    mpfr_set(r->lo, lo, MPFR_RNDD); mpfr_set(r->hi, hi, MPFR_RNDU);
    mpfr_clear(lo); mpfr_clear(hi);
}
static void iv_neg(Iv *r, const Iv *a) {
    mpfr_t lo, hi; mpfr_init2(lo, PREC); mpfr_init2(hi, PREC);
    mpfr_neg(lo, a->hi, MPFR_RNDD);
    mpfr_neg(hi, a->lo, MPFR_RNDU);
    mpfr_set(r->lo, lo, MPFR_RNDD); mpfr_set(r->hi, hi, MPFR_RNDU);
    mpfr_clear(lo); mpfr_clear(hi);
}
static void iv_mul(Iv *r, const Iv *a, const Iv *b) {
    mpfr_t p[4], lo, hi;
    for (int i = 0; i < 4; i++) mpfr_init2(p[i], PREC);
    mpfr_init2(lo, PREC); mpfr_init2(hi, PREC);
    mpfr_mul(p[0], a->lo, b->lo, MPFR_RNDD);
    mpfr_mul(p[1], a->lo, b->hi, MPFR_RNDD);
    mpfr_mul(p[2], a->hi, b->lo, MPFR_RNDD);
    mpfr_mul(p[3], a->hi, b->hi, MPFR_RNDD);
    mpfr_set(lo, p[0], MPFR_RNDD);
    for (int i = 1; i < 4; i++) if (mpfr_cmp(p[i], lo) < 0) mpfr_set(lo, p[i], MPFR_RNDD);

    mpfr_mul(p[0], a->lo, b->lo, MPFR_RNDU);
    mpfr_mul(p[1], a->lo, b->hi, MPFR_RNDU);
    mpfr_mul(p[2], a->hi, b->lo, MPFR_RNDU);
    mpfr_mul(p[3], a->hi, b->hi, MPFR_RNDU);
    mpfr_set(hi, p[0], MPFR_RNDU);
    for (int i = 1; i < 4; i++) if (mpfr_cmp(p[i], hi) > 0) mpfr_set(hi, p[i], MPFR_RNDU);

    mpfr_set(r->lo, lo, MPFR_RNDD); mpfr_set(r->hi, hi, MPFR_RNDU);
    for (int i = 0; i < 4; i++) mpfr_clear(p[i]);
    mpfr_clear(lo); mpfr_clear(hi);
}
static void iv_mul_si(Iv *r, const Iv *a, long k) {
    Iv bk; iv_init(&bk); iv_set_si(&bk, k);
    iv_mul(r, a, &bk);
    iv_clear(&bk);
}
static int iv_div(Iv *r, const Iv *a, const Iv *b) {
    if (mpfr_cmp_si(b->lo, 0) <= 0 && mpfr_cmp_si(b->hi, 0) >= 0) return 0; /* zero in denom */
    Iv inv; iv_init(&inv);
    mpfr_t one; mpfr_init2(one, PREC); mpfr_set_si(one, 1, MPFR_RNDN);
    mpfr_div(inv.lo, one, b->hi, MPFR_RNDD);
    mpfr_div(inv.hi, one, b->lo, MPFR_RNDU);
    iv_mul(r, a, &inv);
    mpfr_clear(one); iv_clear(&inv);
    return 1;
}
static void iv_sqr(Iv *r, const Iv *a) {
    mpfr_t lo, hi, t1, t2;
    mpfr_init2(lo, PREC); mpfr_init2(hi, PREC); mpfr_init2(t1, PREC); mpfr_init2(t2, PREC);
    if (mpfr_cmp_si(a->lo, 0) >= 0) {
        mpfr_sqr(lo, a->lo, MPFR_RNDD);
        mpfr_sqr(hi, a->hi, MPFR_RNDU);
    } else if (mpfr_cmp_si(a->hi, 0) <= 0) {
        mpfr_sqr(lo, a->hi, MPFR_RNDD);
        mpfr_sqr(hi, a->lo, MPFR_RNDU);
    } else {
        mpfr_set_si(lo, 0, MPFR_RNDD);
        mpfr_sqr(t1, a->lo, MPFR_RNDU);
        mpfr_sqr(t2, a->hi, MPFR_RNDU);
        mpfr_set(hi, mpfr_cmp(t1, t2) > 0 ? t1 : t2, MPFR_RNDU);
    }
    mpfr_set(r->lo, lo, MPFR_RNDD); mpfr_set(r->hi, hi, MPFR_RNDU);
    mpfr_clear(lo); mpfr_clear(hi); mpfr_clear(t1); mpfr_clear(t2);
}
static void iv_pow_ui(Iv *r, const Iv *a, unsigned long k) {
    /* For non-negative interval a->lo >= 0, exact monotone power! */
    if (k == 0) { iv_set_si(r, 1); return; }
    if (k == 1) { iv_set(r, a); return; }
    if (mpfr_cmp_si(a->lo, 0) >= 0) {
        mpfr_t lo, hi; mpfr_init2(lo, PREC); mpfr_init2(hi, PREC);
        mpfr_pow_ui(lo, a->lo, k, MPFR_RNDD);
        mpfr_pow_ui(hi, a->hi, k, MPFR_RNDU);
        mpfr_set(r->lo, lo, MPFR_RNDD); mpfr_set(r->hi, hi, MPFR_RNDU);
        mpfr_clear(lo); mpfr_clear(hi);
    } else {
        Iv acc, base; iv_init(&acc); iv_init(&base);
        iv_set_si(&acc, 1); iv_set(&base, a);
        unsigned long e = k;
        while (e > 0) {
            if (e & 1) iv_mul(&acc, &acc, &base);
            e >>= 1;
            if (e) iv_sqr(&base, &base);
        }
        iv_set(r, &acc);
        iv_clear(&acc); iv_clear(&base);
    }
}
static void iv_exp(Iv *r, const Iv *a) {
    mpfr_t lo, hi; mpfr_init2(lo, PREC); mpfr_init2(hi, PREC);
    mpfr_exp(lo, a->lo, MPFR_RNDD);
    mpfr_exp(hi, a->hi, MPFR_RNDU);
    mpfr_set(r->lo, lo, MPFR_RNDD); mpfr_set(r->hi, hi, MPFR_RNDU);
    mpfr_clear(lo); mpfr_clear(hi);
}
static int iv_sqrt(Iv *r, const Iv *a) {
    if (mpfr_cmp_si(a->lo, 0) < 0) return 0;
    mpfr_t lo, hi; mpfr_init2(lo, PREC); mpfr_init2(hi, PREC);
    mpfr_sqrt(lo, a->lo, MPFR_RNDD);
    mpfr_sqrt(hi, a->hi, MPFR_RNDU);
    mpfr_set(r->lo, lo, MPFR_RNDD); mpfr_set(r->hi, hi, MPFR_RNDU);
    mpfr_clear(lo); mpfr_clear(hi);
    return 1;
}
static int iv_pos(const Iv *a) { return mpfr_cmp_si(a->lo, 0) > 0; }
static int iv_nonneg(const Iv *a) { return mpfr_cmp_si(a->lo, 0) >= 0; }
static int iv_neg_strict(const Iv *a) { return mpfr_cmp_si(a->hi, 0) < 0; }
static int iv_lt(const Iv *a, const Iv *b) { return mpfr_cmp(a->hi, b->lo) < 0; }
static int iv_gt(const Iv *a, const Iv *b) { return mpfr_cmp(a->lo, b->hi) > 0; }

/* Minimal strict JSON parser for our certificate format */
static char *read_entire_file(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) { fprintf(stderr, "Cannot open %s\n", path); exit(2); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    char *buf = (char *)malloc(sz + 1);
    if (!buf) exit(2);
    size_t nr = fread(buf, 1, sz, f);
    buf[nr] = '\0';
    fclose(f);
    return buf;
}

static void parse_mpq_str(mpq_t q, const char *s) {
    if (mpq_set_str(q, s, 10) != 0) {
        fprintf(stderr, "Bad rational string: %s\n", s);
        exit(2);
    }
    mpq_canonicalize(q);
}

static const char *find_key(const char *start, const char *key) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char *p = strstr(start, pat);
    if (!p) { fprintf(stderr, "Missing JSON key %s\n", key); exit(2); }
    p += strlen(pat);
    while (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r' || *p == ':') p++;
    return p;
}

static void parse_json_str(const char *p, char *out, size_t maxlen) {
    if (*p != '"') { fprintf(stderr, "Expected string\n"); exit(2); }
    p++;
    size_t i = 0;
    while (*p && *p != '"' && i + 1 < maxlen) out[i++] = *p++;
    out[i] = '\0';
}

static int parse_json_int_array(const char *p, int *arr, int maxn) {
    if (*p != '[') exit(2);
    p++;
    int n = 0;
    while (*p && *p != ']') {
        while (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r' || *p == ',') p++;
        if (*p == ']') break;
        char *endp;
        arr[n++] = (int)strtol(p, &endp, 10);
        p = endp;
        if (n >= maxn) break;
    }
    return n;
}

static int parse_json_mpq_array(const char *p, mpq_t *arr, int maxn) {
    if (*p != '[') exit(2);
    p++;
    int n = 0;
    while (*p && *p != ']') {
        while (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r' || *p == ',') p++;
        if (*p == ']') break;
        char buf[256];
        parse_json_str(p, buf, sizeof(buf));
        parse_mpq_str(arr[n], buf);
        n++;
        p = strchr(p + 1, '"') + 1;
        if (n >= maxn) break;
    }
    return n;
}

typedef struct {
    mpq_t rho0, gamma, delta;
    int M;
    mpq_t a[16];
    int bern_npp, bern_bud;
    int n_split;
} BarrierSpec;

typedef struct {
    mpq_t c, x0, x_tail, g3;
    int K;
    int exps[16];
    mpq_t d[16];
    BarrierSpec b_all, b_asym;
    mpq_t target_all_n, target_asym_coeff, target_asym_add;
} CertSpec;

static void init_barrier(BarrierSpec *b) {
    mpq_init(b->rho0); mpq_init(b->gamma); mpq_init(b->delta);
    for (int i = 0; i < 16; i++) mpq_init(b->a[i]);
    b->M = 0; b->bern_npp = 0; b->bern_bud = 0; b->n_split = 0;
}
static void clear_barrier(BarrierSpec *b) {
    mpq_clear(b->rho0); mpq_clear(b->gamma); mpq_clear(b->delta);
    for (int i = 0; i < 16; i++) mpq_clear(b->a[i]);
}
static void init_cert(CertSpec *c) {
    mpq_init(c->c); mpq_init(c->x0); mpq_init(c->x_tail); mpq_init(c->g3);
    for (int i = 0; i < 16; i++) mpq_init(c->d[i]);
    init_barrier(&c->b_all); init_barrier(&c->b_asym);
    mpq_init(c->target_all_n); mpq_init(c->target_asym_coeff); mpq_init(c->target_asym_add);
}
static void clear_cert(CertSpec *c) {
    mpq_clear(c->c); mpq_clear(c->x0); mpq_clear(c->x_tail); mpq_clear(c->g3);
    for (int i = 0; i < 16; i++) mpq_clear(c->d[i]);
    clear_barrier(&c->b_all); clear_barrier(&c->b_asym);
    mpq_clear(c->target_all_n); mpq_clear(c->target_asym_coeff); mpq_clear(c->target_asym_add);
}
static void copy_barrier(BarrierSpec *dst, const BarrierSpec *src) {
    mpq_set(dst->rho0, src->rho0); mpq_set(dst->gamma, src->gamma); mpq_set(dst->delta, src->delta);
    dst->M = src->M;
    for (int i = 0; i < src->M; i++) mpq_set(dst->a[i], src->a[i]);
    dst->bern_npp = src->bern_npp; dst->bern_bud = src->bern_bud; dst->n_split = src->n_split;
}
static void copy_cert(CertSpec *dst, const CertSpec *src) {
    mpq_set(dst->c, src->c); mpq_set(dst->x0, src->x0); mpq_set(dst->x_tail, src->x_tail); mpq_set(dst->g3, src->g3);
    dst->K = src->K;
    for (int i = 0; i < src->K; i++) { dst->exps[i] = src->exps[i]; mpq_set(dst->d[i], src->d[i]); }
    copy_barrier(&dst->b_all, &src->b_all);
    copy_barrier(&dst->b_asym, &src->b_asym);
    mpq_set(dst->target_all_n, src->target_all_n);
    mpq_set(dst->target_asym_coeff, src->target_asym_coeff);
    mpq_set(dst->target_asym_add, src->target_asym_add);
}

static void load_barrier(const char *sec, BarrierSpec *b, int has_nsplit) {
    char tmp[256];
    parse_json_str(find_key(sec, "rho0"), tmp, sizeof(tmp)); parse_mpq_str(b->rho0, tmp);
    b->M = parse_json_mpq_array(find_key(sec, "a_coeffs"), b->a, 16);
    parse_json_str(find_key(sec, "gamma"), tmp, sizeof(tmp)); parse_mpq_str(b->gamma, tmp);
    parse_json_str(find_key(sec, "delta"), tmp, sizeof(tmp)); parse_mpq_str(b->delta, tmp);
    b->bern_npp = (int)strtol(find_key(sec, "bern_deg_npp"), NULL, 10);
    b->bern_bud = (int)strtol(find_key(sec, "bern_deg_budget"), NULL, 10);
    if (has_nsplit) b->n_split = (int)strtol(find_key(sec, "n_split"), NULL, 10);
}

static void load_cert(const char *path, CertSpec *c) {
    char *txt = read_entire_file(path);
    char tmp[256];
    parse_json_str(find_key(txt, "target_all_n"), tmp, sizeof(tmp)); parse_mpq_str(c->target_all_n, tmp);
    parse_json_str(find_key(txt, "target_asym_coeff"), tmp, sizeof(tmp)); parse_mpq_str(c->target_asym_coeff, tmp);
    parse_json_str(find_key(txt, "target_asym_add"), tmp, sizeof(tmp)); parse_mpq_str(c->target_asym_add, tmp);

    const char *pp = find_key(txt, "phi_plus");
    parse_json_str(find_key(pp, "c"), tmp, sizeof(tmp)); parse_mpq_str(c->c, tmp);
    c->K = parse_json_int_array(find_key(pp, "exps"), c->exps, 16);
    int kd = parse_json_mpq_array(find_key(pp, "d_coeffs"), c->d, 16);
    if (kd != c->K) { fprintf(stderr, "exps/d_coeffs mismatch\n"); exit(2); }
    parse_json_str(find_key(pp, "x0"), tmp, sizeof(tmp)); parse_mpq_str(c->x0, tmp);
    parse_json_str(find_key(pp, "x_tail"), tmp, sizeof(tmp)); parse_mpq_str(c->x_tail, tmp);
    parse_json_str(find_key(pp, "g3_gluing"), tmp, sizeof(tmp)); parse_mpq_str(c->g3, tmp);

    load_barrier(find_key(txt, "rho_all"), &c->b_all, 1);
    load_barrier(find_key(txt, "rho_asym"), &c->b_asym, 0);
    free(txt);
}

/* Exact GMP rational Bernstein positivity test for P(y) = sum_{k=0}^deg_p coeffs[k] y^k on [0, 1] */
static int exact_bernstein_pos(const mpq_t *coeffs, int deg_p, int target_deg, mpq_t min_out) {
    if (target_deg < deg_p) return 0;
    int ok = 1;
    mpz_t b_jk, b_nk; mpz_init(b_jk); mpz_init(b_nk);
    mpq_t term, sum, ratio; mpq_init(term); mpq_init(sum); mpq_init(ratio);
    for (int j = 0; j <= target_deg; j++) {
        mpq_set_si(sum, 0, 1);
        int kmax = (j < deg_p) ? j : deg_p;
        for (int k = 0; k <= kmax; k++) {
            mpz_bin_uiui(b_jk, (unsigned long)j, (unsigned long)k);
            mpz_bin_uiui(b_nk, (unsigned long)target_deg, (unsigned long)k);
            mpq_set_num(ratio, b_jk);
            mpq_set_den(ratio, b_nk);
            mpq_canonicalize(ratio);
            mpq_mul(term, coeffs[k], ratio);
            mpq_add(sum, sum, term);
        }
        if (j == 0 || mpq_cmp(sum, min_out) < 0) mpq_set(min_out, sum);
        if (mpq_sgn(sum) <= 0) ok = 0;
    }
    mpz_clear(b_jk); mpz_clear(b_nk);
    mpq_clear(term); mpq_clear(sum); mpq_clear(ratio);
    return ok;
}

static int verify_barrier_exact(const char *name, const BarrierSpec *b, int quiet, char *err, size_t elen) {
    mpq_t sum_a; mpq_init(sum_a); mpq_set_si(sum_a, 0, 1);
    for (int i = 0; i < b->M; i++) mpq_add(sum_a, sum_a, b->a[i]);
    if (!mpq_equal(sum_a, b->rho0)) {
        snprintf(err, elen, "%s: sum(a_coeffs) != rho0", name);
        mpq_clear(sum_a); return 0;
    }
    mpq_clear(sum_a);
    if (mpq_sgn(b->rho0) <= 0 || mpq_cmp_si(b->rho0, 1, 1) >= 0 || mpq_sgn(b->gamma) <= 0 || mpq_sgn(b->delta) <= 0) {
        snprintf(err, elen, "%s: invalid parameter signs", name); return 0;
    }

    int M = b->M;
    mpq_t one_m_rho[32], npp[32], diff[64];
    for (int i = 0; i < 32; i++) { mpq_init(one_m_rho[i]); mpq_init(npp[i]); }
    for (int i = 0; i < 64; i++) mpq_init(diff[i]);

    mpq_t one, tmp; mpq_init(one); mpq_init(tmp); mpq_set_si(one, 1, 1);
    mpq_sub(one_m_rho[0], one, b->rho0);
    for (int m = 1; m <= M; m++) mpq_set(one_m_rho[m], b->a[m - 1]);
    for (int m = 1; m <= M; m++) {
        mpq_set_si(tmp, (long)(2 * m * (2 * m - 1)), 1);
        mpq_mul(npp[m - 1], b->a[m - 1], tmp);
    }
    for (int i = 0; i < M; i++) {
        for (int j = 0; j <= M; j++) {
            mpq_mul(tmp, npp[i], one_m_rho[j]);
            mpq_add(diff[i + j], diff[i + j], tmp);
        }
    }
    mpq_set_si(tmp, 2, 1);
    mpq_mul(tmp, tmp, b->gamma);
    mpq_sub(diff[0], diff[0], tmp);

    mpq_t min_npp, min_bud; mpq_init(min_npp); mpq_init(min_bud);
    int ok1 = exact_bernstein_pos(npp, M - 1, b->bern_npp, min_npp);
    int ok2 = exact_bernstein_pos(diff, 2 * M - 1, b->bern_bud, min_bud);
    if (!ok1) snprintf(err, elen, "%s: exact Bernstein -rho'' > 0 FAILED (min=%.3e)", name, mpq_get_d(min_npp));
    else if (!ok2) snprintf(err, elen, "%s: exact Bernstein budget (-rho'')(1-rho)-2*gamma > 0 FAILED (min=%.3e)", name, mpq_get_d(min_bud));
    else if (!quiet) {
        printf("  [PASS] C99 GMP exact Bernstein %s: min(-rho'')=%.6f > 0, min(budget)=%.3e > 0\n",
               name, mpq_get_d(min_npp), mpq_get_d(min_bud));
    }

    mpq_clear(one); mpq_clear(tmp); mpq_clear(min_npp); mpq_clear(min_bud);
    for (int i = 0; i < 32; i++) { mpq_clear(one_m_rho[i]); mpq_clear(npp[i]); }
    for (int i = 0; i < 64; i++) mpq_clear(diff[i]);
    return ok1 && ok2;
}

/* Phi parts evaluated in 256-bit MPFR interval arithmetic */
typedef struct {
    Iv w, D, P, Q, cleared, phi, phi_p, phi_pp, psi, psi_num, p2_num;
} PhiEval;

static void phieval_init(PhiEval *e) {
    iv_init(&e->w); iv_init(&e->D); iv_init(&e->P); iv_init(&e->Q);
    iv_init(&e->cleared); iv_init(&e->phi); iv_init(&e->phi_p);
    iv_init(&e->phi_pp); iv_init(&e->psi); iv_init(&e->psi_num); iv_init(&e->p2_num);
}
static void phieval_clear(PhiEval *e) {
    iv_clear(&e->w); iv_clear(&e->D); iv_clear(&e->P); iv_clear(&e->Q);
    iv_clear(&e->cleared); iv_clear(&e->phi); iv_clear(&e->phi_p);
    iv_clear(&e->phi_pp); iv_clear(&e->psi); iv_clear(&e->psi_num); iv_clear(&e->p2_num);
}

/* Note: w(x) = c * x * exp(-x^2/2) is STRICTLY DECREASING on [1, +inf)!
 * For interval x in [a, b] with a >= 1, we use exact monotonicity of w(x) for tight w enclosure! */
static int eval_phi_iv(PhiEval *e, const Iv *x, const Iv *c_iv, const int *exps, const Iv *d_iv, int K, int need_derivs) {
    Iv x2, x4, half, neg_x2h, ex, t1, t2, t3;
    iv_init(&x2); iv_init(&x4); iv_init(&half); iv_init(&neg_x2h);
    iv_init(&ex); iv_init(&t1); iv_init(&t2); iv_init(&t3);
    mpfr_t one; mpfr_init2(one, PREC); mpfr_set_si(one, 1, MPFR_RNDN);
    mpfr_set_d(half.lo, 0.5, MPFR_RNDD); mpfr_set_d(half.hi, 0.5, MPFR_RNDU);

    iv_sqr(&x2, x);
    iv_sqr(&x4, &x2);

    if (mpfr_cmp_si(x->lo, 1) >= 0) {
        /* w(x) strictly decreasing on [1, +inf): w([a,b]) = [w(b), w(a)]! */
        Iv xa, xb, ea, eb, wa, wb;
        iv_init(&xa); iv_init(&xb); iv_init(&ea); iv_init(&eb); iv_init(&wa); iv_init(&wb);
        mpfr_set(xa.lo, x->lo, MPFR_RNDD); mpfr_set(xa.hi, x->lo, MPFR_RNDU);
        mpfr_set(xb.lo, x->hi, MPFR_RNDD); mpfr_set(xb.hi, x->hi, MPFR_RNDU);
        iv_sqr(&t1, &xa); iv_mul(&t1, &t1, &half); iv_neg(&t1, &t1); iv_exp(&ea, &t1);
        iv_mul(&wa, c_iv, &xa); iv_mul(&wa, &wa, &ea);
        iv_sqr(&t1, &xb); iv_mul(&t1, &t1, &half); iv_neg(&t1, &t1); iv_exp(&eb, &t1);
        iv_mul(&wb, c_iv, &xb); iv_mul(&wb, &wb, &eb);
        mpfr_set(e->w.lo, wb.lo, MPFR_RNDD);
        mpfr_set(e->w.hi, wa.hi, MPFR_RNDU);
        iv_clear(&xa); iv_clear(&xb); iv_clear(&ea); iv_clear(&eb); iv_clear(&wa); iv_clear(&wb);
    } else {
        iv_mul(&t1, &x2, &half); iv_neg(&neg_x2h, &t1); iv_exp(&ex, &neg_x2h);
        iv_mul(&e->w, c_iv, x); iv_mul(&e->w, &e->w, &ex);
    }

    Iv Dp, Dpp, wk, term;
    iv_init(&Dp); iv_init(&Dpp); iv_init(&wk); iv_init(&term);
    iv_set_si(&e->D, 1); iv_set_si(&Dp, 0); iv_set_si(&Dpp, 0);
    for (int i = 0; i < K; i++) {
        int k = exps[i];
        iv_pow_ui(&wk, &e->w, (unsigned long)k);
        iv_mul(&term, &d_iv[i], &wk);
        iv_sub(&e->D, &e->D, &term);

        iv_pow_ui(&wk, &e->w, (unsigned long)(k - 1));
        iv_mul(&term, &d_iv[i], &wk);
        iv_mul_si(&term, &term, k);
        iv_sub(&Dp, &Dp, &term);

        if (k >= 2) {
            iv_pow_ui(&wk, &e->w, (unsigned long)(k - 2));
            iv_mul(&term, &d_iv[i], &wk);
            iv_mul_si(&term, &term, (long)k * (k - 1));
            iv_sub(&Dpp, &Dpp, &term);
        }
    }

    /* P = D - w * Dp */
    iv_mul(&t1, &e->w, &Dp);
    iv_sub(&e->P, &e->D, &t1);

    /* Q = -w * Dpp * D - 2 * Dp * P */
    iv_mul(&t1, &e->w, &Dpp); iv_mul(&t1, &t1, &e->D); iv_neg(&t1, &t1);
    iv_mul(&t2, &Dp, &e->P); iv_mul_si(&t2, &t2, 2);
    iv_sub(&e->Q, &t1, &t2);

    /* A2 = D*P - (D-w)*Q */
    Iv Dmw, DP, DmwQ, A2, A0, Am2;
    iv_init(&Dmw); iv_init(&DP); iv_init(&DmwQ); iv_init(&A2); iv_init(&A0); iv_init(&Am2);
    iv_sub(&Dmw, &e->D, &e->w);
    iv_mul(&DP, &e->D, &e->P);
    iv_mul(&DmwQ, &Dmw, &e->Q);
    iv_sub(&A2, &DP, &DmwQ);

    /* A0 = -2*D^2*Dp - 3*D*P + 2*(D-w)*Q */
    iv_sqr(&t1, &e->D); iv_mul(&t1, &t1, &Dp); iv_mul_si(&t1, &t1, -2);
    iv_mul_si(&t2, &DP, 3); iv_sub(&t1, &t1, &t2);
    iv_mul_si(&t3, &DmwQ, 2); iv_add(&A0, &t1, &t3);

    /* Am2 = -(D-w)*Q */
    iv_neg(&Am2, &DmwQ);

    /* cleared = A2*x^4 + A0*x^2 + Am2 */
    iv_mul(&t1, &A2, &x4); iv_mul(&t2, &A0, &x2); iv_add(&t1, &t1, &t2); iv_add(&e->cleared, &t1, &Am2);

    /* psi_num = (x^2 - 1)*P - 2*D */
    Iv iv1, iv3, x2m1, x2m3;
    iv_init(&iv1); iv_init(&iv3); iv_init(&x2m1); iv_init(&x2m3);
    iv_set_si(&iv1, 1); iv_set_si(&iv3, 3);
    iv_sub(&x2m1, &x2, &iv1);
    iv_sub(&x2m3, &x2, &iv3);
    iv_mul(&t1, &x2m1, &e->P); iv_mul_si(&t2, &e->D, 2); iv_sub(&e->psi_num, &t1, &t2);

    /* p2_num = w*Q*(x^2 - 1)^2 + D*P*x^2*(x^2 - 3) */
    iv_sqr(&t1, &x2m1); iv_mul(&t1, &t1, &e->Q); iv_mul(&t1, &t1, &e->w);
    iv_mul(&t2, &DP, &x2); iv_mul(&t2, &t2, &x2m3);
    iv_add(&e->p2_num, &t1, &t2);

    int ok = 1;
    if (need_derivs) {
        if (!iv_div(&e->phi, &e->w, &e->D)) ok = 0;
        else {
            Iv invx, wp, wpp, D2, D3, g1, g2;
            iv_init(&invx); iv_init(&wp); iv_init(&wpp); iv_init(&D2); iv_init(&D3); iv_init(&g1); iv_init(&g2);
            ok = ok && iv_div(&invx, &iv1, x);
            iv_sub(&t1, &invx, x); iv_mul(&wp, &e->w, &t1);
            iv_mul(&wpp, &e->w, &x2m3);
            iv_sqr(&D2, &e->D); iv_mul(&D3, &D2, &e->D);
            ok = ok && iv_div(&g1, &e->P, &D2);
            ok = ok && iv_div(&g2, &e->Q, &D3);
            iv_mul(&e->phi_p, &g1, &wp);
            iv_sqr(&t1, &wp); iv_mul(&t1, &t1, &g2); iv_mul(&t2, &g1, &wpp); iv_add(&e->phi_pp, &t1, &t2);
            iv_mul(&t1, x, &e->phi_p); iv_neg(&t1, &t1); iv_mul_si(&t2, &e->phi, 2); iv_sub(&e->psi, &t1, &t2);
            iv_clear(&invx); iv_clear(&wp); iv_clear(&wpp); iv_clear(&D2); iv_clear(&D3); iv_clear(&g1); iv_clear(&g2);
        }
    }

    iv_clear(&iv1); iv_clear(&iv3); iv_clear(&x2m1); iv_clear(&x2m3);
    iv_clear(&Dmw); iv_clear(&DP); iv_clear(&DmwQ); iv_clear(&A2); iv_clear(&A0); iv_clear(&Am2);
    iv_clear(&Dp); iv_clear(&Dpp); iv_clear(&wk); iv_clear(&term);
    mpfr_clear(one);
    iv_clear(&x2); iv_clear(&x4); iv_clear(&half); iv_clear(&neg_x2h);
    iv_clear(&ex); iv_clear(&t1); iv_clear(&t2); iv_clear(&t3);
    return ok;
}

/* Outward root inversion for phi_+(x) = target on [x0, 10] */
static int invert_phi_iv(Iv *out, const mpq_t target, const mpq_t x0, const Iv *c_iv, const int *exps, const Iv *d_iv, int K) {
    mpq_t lo, hi, mid;
    mpq_init(lo); mpq_init(hi); mpq_init(mid);
    mpq_set(lo, x0); mpq_set_si(hi, 10, 1);
    Iv t_iv, xm; iv_init(&t_iv); iv_init(&xm);
    iv_set_q(&t_iv, target);
    PhiEval ev; phieval_init(&ev);

    iv_set_q(&xm, lo); eval_phi_iv(&ev, &xm, c_iv, exps, d_iv, K, 1);
    int ok = iv_gt(&ev.phi, &t_iv);
    iv_set_q(&xm, hi); eval_phi_iv(&ev, &xm, c_iv, exps, d_iv, K, 1);
    ok = ok && iv_lt(&ev.phi, &t_iv);
    if (!ok) {
        mpq_clear(lo); mpq_clear(hi); mpq_clear(mid); iv_clear(&t_iv); iv_clear(&xm); phieval_clear(&ev);
        return 0;
    }
    for (int it = 0; it < 80; it++) {
        mpq_add(mid, lo, hi); mpq_div_2exp(mid, mid, 1);
        iv_set_q(&xm, mid);
        eval_phi_iv(&ev, &xm, c_iv, exps, d_iv, K, 1);
        if (iv_gt(&ev.phi, &t_iv)) mpq_set(lo, mid);
        else if (iv_lt(&ev.phi, &t_iv)) mpq_set(hi, mid);
        else break;
    }
    iv_set_qbox(out, lo, hi);
    mpq_clear(lo); mpq_clear(hi); mpq_clear(mid); iv_clear(&t_iv); iv_clear(&xm); phieval_clear(&ev);
    return 1;
}

/* Exact rational root inversion for rho(u) = rem on [0, 1] */
static void invert_rho_iv(Iv *out, const mpq_t rem, const BarrierSpec *b) {
    mpq_t lo, hi, mid, val, y, yp, term, one;
    mpq_init(lo); mpq_init(hi); mpq_init(mid); mpq_init(val);
    mpq_init(y); mpq_init(yp); mpq_init(term); mpq_init(one);
    mpq_set_si(lo, 0, 1); mpq_set_si(hi, 1, 1); mpq_set_si(one, 1, 1);
    for (int it = 0; it < 80; it++) {
        mpq_add(mid, lo, hi); mpq_div_2exp(mid, mid, 1);
        mpq_mul(y, mid, mid);
        mpq_set(yp, y);
        mpq_set_si(val, 0, 1);
        for (int m = 0; m < b->M; m++) {
            mpq_sub(term, one, yp);
            mpq_mul(term, term, b->a[m]);
            mpq_add(val, val, term);
            mpq_mul(yp, yp, y);
        }
        if (mpq_cmp(val, rem) > 0) mpq_set(lo, mid);
        else mpq_set(hi, mid);
    }
    iv_set_qbox(out, lo, hi);
    mpq_clear(lo); mpq_clear(hi); mpq_clear(mid); mpq_clear(val);
    mpq_clear(y); mpq_clear(yp); mpq_clear(term); mpq_clear(one);
}

typedef struct {
    mpq_t a, b;
    int depth;
} BoxItem;

static int verify_certificate(const CertSpec *cert, int quiet, char *err, size_t elen) {
    if (mpq_sgn(cert->c) <= 0 || mpq_cmp_si(cert->x0, 1, 1) <= 0 ||
        mpq_cmp(cert->x_tail, cert->x0) <= 0 || mpq_sgn(cert->g3) <= 0) {
        snprintf(err, elen, "Invalid phi_plus parameters"); return 0;
    }
    for (int i = 0; i < cert->K; i++) {
        if (mpq_sgn(cert->d[i]) < 0 || cert->exps[i] < 1) {
            snprintf(err, elen, "Negative d_coeff or invalid exponent"); return 0;
        }
    }

    /* 1. Exact GMP rational Bernstein checks */
    if (!verify_barrier_exact("rho_all", &cert->b_all, quiet, err, elen)) return 0;
    if (!verify_barrier_exact("rho_asym", &cert->b_asym, quiet, err, elen)) return 0;

    Iv c_iv, x0_iv, xt_iv, g3_iv, d_iv[16];
    iv_init(&c_iv); iv_init(&x0_iv); iv_init(&xt_iv); iv_init(&g3_iv);
    iv_set_q(&c_iv, cert->c); iv_set_q(&x0_iv, cert->x0);
    iv_set_q(&xt_iv, cert->x_tail); iv_set_q(&g3_iv, cert->g3);
    for (int i = 0; i < cert->K; i++) { iv_init(&d_iv[i]); iv_set_q(&d_iv[i], cert->d[i]); }

    int ok = 1;
    PhiEval p0; phieval_init(&p0);
    eval_phi_iv(&p0, &x0_iv, &c_iv, cert->exps, d_iv, cert->K, 1);

    /* 2. C^2 inverse-gluing on (0, x0] */
    {
        Iv iv1, b1, b2, x0_2, x0_4, t1, t2, cU0, cU1, cU2, q0, q1, q2, disc;
        iv_init(&iv1); iv_init(&b1); iv_init(&b2); iv_init(&x0_2); iv_init(&x0_4);
        iv_init(&t1); iv_init(&t2); iv_init(&cU0); iv_init(&cU1); iv_init(&cU2);
        iv_init(&q0); iv_init(&q1); iv_init(&q2); iv_init(&disc);
        iv_set_si(&iv1, 1);
        if (!(iv_pos(&p0.D) && iv_gt(&p0.phi, &iv1) && iv_neg_strict(&p0.phi_p) && iv_pos(&p0.phi_pp) && iv_pos(&p0.psi))) {
            snprintf(err, elen, "Gluing boundary conditions at x0 FAILED (phi_lo=%.6f)", mpfr_get_d(p0.phi.lo, MPFR_RNDN));
            ok = 0;
        }
        if (ok) {
            iv_sqr(&x0_2, &x0_iv); iv_sqr(&x0_4, &x0_2);
            iv_mul(&b1, &x0_2, &p0.phi_p); iv_neg(&b1, &b1);
            Iv two; iv_init(&two); iv_set_si(&two, 2);
            iv_mul(&t1, &x0_4, &p0.phi_pp); iv_div(&t1, &t1, &two);
            iv_mul(&t2, &x0_iv, &b1); iv_sub(&b2, &t1, &t2);
            iv_clear(&two);

            /* phi_left' < 0: b1 > 0 and (b2 >= 0 or b2^2 < 3*b1*g3) */
            iv_sqr(&t1, &b2); iv_mul(&t2, &b1, &g3_iv); iv_mul_si(&t2, &t2, 3); iv_sub(&disc, &t1, &t2);
            if (!(iv_pos(&b1) && (iv_nonneg(&b2) || iv_neg_strict(&disc)))) {
                snprintf(err, elen, "Gluing phi_left' < 0 FAILED"); ok = 0;
            }
            /* psi_left > 0 */
            iv_set(&cU0, &p0.psi);
            iv_mul_si(&t1, &b2, 2); iv_div(&t1, &t1, &x0_iv); iv_sub(&cU1, &t1, &b1);
            iv_mul_si(&t1, &g3_iv, 3); iv_div(&cU2, &t1, &x0_iv);
            iv_sqr(&t1, &cU1); iv_mul(&t2, &cU0, &cU2); iv_mul_si(&t2, &t2, 4); iv_sub(&disc, &t1, &t2);
            if (ok && !(iv_pos(&cU0) && (iv_nonneg(&cU1) || iv_neg_strict(&disc)))) {
                snprintf(err, elen, "Gluing psi_left > 0 FAILED"); ok = 0;
            }
            /* phi_left'' > 0 */
            iv_mul_si(&t1, &b1, 2); iv_div(&t1, &t1, &x0_iv); iv_mul_si(&t2, &b2, 2); iv_add(&q0, &t1, &t2);
            iv_mul_si(&t1, &b1, 2); iv_mul_si(&t2, &b2, 4); iv_div(&t2, &t2, &x0_iv); iv_add(&q1, &t1, &t2);
            iv_mul_si(&t1, &g3_iv, 6); iv_add(&q1, &q1, &t1);
            iv_mul_si(&t1, &b2, 4); iv_mul_si(&t2, &g3_iv, 6); iv_div(&t2, &t2, &x0_iv); iv_add(&q2, &t1, &t2);
            if (ok && !(iv_pos(&q0) && iv_pos(&q1) && iv_pos(&q2))) {
                snprintf(err, elen, "Gluing phi_left'' > 0 FAILED"); ok = 0;
            }
            if (ok && !quiet) {
                printf("  [PASS] C99 MPFR 256-bit C^2 gluing on (0, x0]: phi(x0)>=%.8f > 1\n", mpfr_get_d(p0.phi.lo, MPFR_RNDD));
            }
        }
        iv_clear(&iv1); iv_clear(&b1); iv_clear(&b2); iv_clear(&x0_2); iv_clear(&x0_4);
        iv_clear(&t1); iv_clear(&t2); iv_clear(&cU0); iv_clear(&cU1); iv_clear(&cU2);
        iv_clear(&q0); iv_clear(&q1); iv_clear(&q2); iv_clear(&disc);
    }

    /* 3. Adaptive compact cover of [x0, x_tail] */
    if (ok) {
        int cap = 1024, sp = 0;
        BoxItem *stk = (BoxItem *)malloc(cap * sizeof(BoxItem));
        mpq_init(stk[0].a); mpq_init(stk[0].b);
        mpq_set(stk[0].a, cert->x0); mpq_set(stk[0].b, cert->x_tail); stk[0].depth = 0;
        sp = 1;
        long leaves = 0; int max_depth = 0;
        double min_cl = 1e30;
        Iv xb, xm; iv_init(&xb); iv_init(&xm);
        PhiEval ev; phieval_init(&ev);
        mpq_t mid; mpq_init(mid);

        while (sp > 0) {
            sp--;
            mpq_t a, b; mpq_init(a); mpq_init(b);
            mpq_set(a, stk[sp].a); mpq_set(b, stk[sp].b);
            int dep = stk[sp].depth;
            mpq_clear(stk[sp].a); mpq_clear(stk[sp].b);

            if (dep > 20) {
                snprintf(err, elen, "Compact cover exceeded max depth at [%.6f, %.6f]", mpq_get_d(a), mpq_get_d(b));
                ok = 0; mpq_clear(a); mpq_clear(b); break;
            }
            iv_set_qbox(&xb, a, b);
            eval_phi_iv(&ev, &xb, &c_iv, cert->exps, d_iv, cert->K, 0);
            if (iv_pos(&ev.D) && iv_pos(&ev.P) && iv_pos(&ev.psi_num) && iv_pos(&ev.p2_num) && iv_pos(&ev.cleared)) {
                leaves++;
                if (dep > max_depth) max_depth = dep;
                double cl = mpfr_get_d(ev.cleared.lo, MPFR_RNDD);
                if (cl < min_cl) min_cl = cl;
                mpq_clear(a); mpq_clear(b);
                continue;
            }
            mpq_add(mid, a, b); mpq_div_2exp(mid, mid, 1);
            iv_set_q(&xm, mid);
            eval_phi_iv(&ev, &xm, &c_iv, cert->exps, d_iv, cert->K, 0);
            if (!(iv_pos(&ev.D) && iv_pos(&ev.P) && iv_pos(&ev.psi_num) && iv_pos(&ev.p2_num) && iv_pos(&ev.cleared))) {
                snprintf(err, elen, "Pointwise ODE violation at x=%.8f (cl=%.3e)", mpq_get_d(mid), mpfr_get_d(ev.cleared.lo, MPFR_RNDN));
                ok = 0; mpq_clear(a); mpq_clear(b); break;
            }
            if (sp + 2 >= cap) { cap *= 2; stk = (BoxItem *)realloc(stk, cap * sizeof(BoxItem)); }
            mpq_init(stk[sp].a); mpq_init(stk[sp].b); mpq_set(stk[sp].a, mid); mpq_set(stk[sp].b, b); stk[sp].depth = dep + 1; sp++;
            mpq_init(stk[sp].a); mpq_init(stk[sp].b); mpq_set(stk[sp].a, a); mpq_set(stk[sp].b, mid); stk[sp].depth = dep + 1; sp++;
            mpq_clear(a); mpq_clear(b);
        }
        while (sp > 0) { sp--; mpq_clear(stk[sp].a); mpq_clear(stk[sp].b); }
        free(stk); mpq_clear(mid); iv_clear(&xb); iv_clear(&xm); phieval_clear(&ev);
        if (ok && !quiet) {
            printf("  [PASS] C99 MPFR 256-bit compact cover [x0, x_tail]: %ld leaves (max_depth=%d, min_cleared_lb=%.6e > 0)\n",
                   leaves, max_depth, min_cl);
        }
    }

    /* 4. Analytic tail [x_tail, +inf) */
    if (ok) {
        Iv half, xt2, xt4, ex, wxt, wb, Dt, Dpt, Dppt, Pt, Qt, Dmw, DP, DmwQ, A2, A0, Am2, t1, t2, t3, tval, tslope, iv1, iv3, psi_t;
        iv_init(&half); iv_init(&xt2); iv_init(&xt4); iv_init(&ex); iv_init(&wxt); iv_init(&wb);
        iv_init(&Dt); iv_init(&Dpt); iv_init(&Dppt); iv_init(&Pt); iv_init(&Qt);
        iv_init(&Dmw); iv_init(&DP); iv_init(&DmwQ); iv_init(&A2); iv_init(&A0); iv_init(&Am2);
        iv_init(&t1); iv_init(&t2); iv_init(&t3); iv_init(&tval); iv_init(&tslope); iv_init(&iv1); iv_init(&iv3); iv_init(&psi_t);

        mpfr_set_d(half.lo, 0.5, MPFR_RNDD); mpfr_set_d(half.hi, 0.5, MPFR_RNDU);
        iv_set_si(&iv1, 1); iv_set_si(&iv3, 3);
        iv_sqr(&xt2, &xt_iv); iv_sqr(&xt4, &xt2);
        iv_mul(&t1, &xt2, &half); iv_neg(&t1, &t1); iv_exp(&ex, &t1);
        iv_mul(&wxt, &c_iv, &xt_iv); iv_mul(&wxt, &wxt, &ex);
        mpfr_set_si(wb.lo, 0, MPFR_RNDD); mpfr_set(wb.hi, wxt.hi, MPFR_RNDU);

        iv_set_si(&Dt, 1); iv_set_si(&Dpt, 0); iv_set_si(&Dppt, 0);
        for (int i = 0; i < cert->K; i++) {
            int k = cert->exps[i];
            iv_pow_ui(&t1, &wb, (unsigned long)k); iv_mul(&t2, &d_iv[i], &t1); iv_sub(&Dt, &Dt, &t2);
            iv_pow_ui(&t1, &wb, (unsigned long)(k - 1)); iv_mul(&t2, &d_iv[i], &t1); iv_mul_si(&t2, &t2, k); iv_sub(&Dpt, &Dpt, &t2);
            if (k >= 2) {
                iv_pow_ui(&t1, &wb, (unsigned long)(k - 2)); iv_mul(&t2, &d_iv[i], &t1); iv_mul_si(&t2, &t2, (long)k*(k-1)); iv_sub(&Dppt, &Dppt, &t2);
            }
        }
        iv_mul(&t1, &wb, &Dpt); iv_sub(&Pt, &Dt, &t1);
        iv_mul(&t1, &wb, &Dppt); iv_mul(&t1, &t1, &Dt); iv_neg(&t1, &t1);
        iv_mul(&t2, &Dpt, &Pt); iv_mul_si(&t2, &t2, 2); iv_sub(&Qt, &t1, &t2);
        iv_sub(&Dmw, &Dt, &wb); iv_mul(&DP, &Dt, &Pt); iv_mul(&DmwQ, &Dmw, &Qt);
        iv_sub(&A2, &DP, &DmwQ);
        iv_sqr(&t1, &Dt); iv_mul(&t1, &t1, &Dpt); iv_mul_si(&t1, &t1, -2);
        iv_mul_si(&t2, &DP, 3); iv_sub(&t1, &t1, &t2);
        iv_mul_si(&t3, &DmwQ, 2); iv_add(&A0, &t1, &t3);
        iv_neg(&Am2, &DmwQ);

        iv_mul(&t1, &A2, &xt4); iv_mul(&t2, &A0, &xt2); iv_add(&t1, &t1, &t2); iv_add(&tval, &t1, &Am2);
        iv_mul(&t1, &A2, &xt2); iv_mul_si(&t1, &t1, 2); iv_add(&tslope, &t1, &A0);
        iv_sub(&t1, &xt2, &iv1); iv_mul(&t1, &t1, &Pt); iv_mul_si(&t2, &Dt, 2); iv_sub(&psi_t, &t1, &t2);

        if (!(mpfr_cmp_si(xt2.lo, 3) >= 0 && iv_pos(&Dt) && iv_pos(&Pt) && iv_nonneg(&Qt) &&
              iv_pos(&psi_t) && iv_pos(&A2) && iv_pos(&tslope) && iv_pos(&tval))) {
            snprintf(err, elen, "Analytic tail [x_tail, +inf) FAILED (A2_lo=%.3e, tval_lo=%.3e)",
                     mpfr_get_d(A2.lo, MPFR_RNDD), mpfr_get_d(tval.lo, MPFR_RNDD));
            ok = 0;
        } else if (!quiet) {
            printf("  [PASS] C99 MPFR 256-bit analytic tail [%.2f, +inf): A2_lb=%.6f > 0, tail_val_lb=%.4f > 0\n",
                   mpq_get_d(cert->x_tail), mpfr_get_d(A2.lo, MPFR_RNDD), mpfr_get_d(tval.lo, MPFR_RNDD));
        }

        iv_clear(&half); iv_clear(&xt2); iv_clear(&xt4); iv_clear(&ex); iv_clear(&wxt); iv_clear(&wb);
        iv_clear(&Dt); iv_clear(&Dpt); iv_clear(&Dppt); iv_clear(&Pt); iv_clear(&Qt);
        iv_clear(&Dmw); iv_clear(&DP); iv_clear(&DmwQ); iv_clear(&A2); iv_clear(&A0); iv_clear(&Am2);
        iv_clear(&t1); iv_clear(&t2); iv_clear(&t3); iv_clear(&tval); iv_clear(&tslope); iv_clear(&iv1); iv_clear(&iv3); iv_clear(&psi_t);
    }

    /* 5. All-n and asymptotic envelopes */
    if (ok) {
        Iv u_all, c_asy, add_asy, iv8, s8;
        iv_init(&u_all); iv_init(&c_asy); iv_init(&add_asy); iv_init(&iv8); iv_init(&s8);
        iv_set_q(&u_all, cert->target_all_n);
        iv_set_q(&c_asy, cert->target_asym_coeff);
        iv_set_q(&add_asy, cert->target_asym_add);
        iv_set_si(&iv8, 8); iv_sqrt(&s8, &iv8);
        if (!iv_lt(&s8, &u_all)) { snprintf(err, elen, "sqrt(8) < target_all_n FAILED"); ok = 0; }

        /* All-n barrier */
        const BarrierSpec *ba = &cert->b_all;
        Iv xd, dg, sdg, mar, us, B, net, iv1, t1, t2;
        iv_init(&xd); iv_init(&dg); iv_init(&sdg); iv_init(&mar); iv_init(&us);
        iv_init(&B); iv_init(&net); iv_init(&iv1); iv_init(&t1); iv_init(&t2);
        iv_set_si(&iv1, 1);

        if (ok && !invert_phi_iv(&xd, ba->delta, cert->x0, &c_iv, cert->exps, d_iv, cert->K)) {
            snprintf(err, elen, "invert_phi(delta_all) FAILED"); ok = 0;
        }
        if (ok) {
            mpq_t qtmp, s_q, rem_q, k_q;
            mpq_init(qtmp); mpq_init(s_q); mpq_init(rem_q); mpq_init(k_q);
            mpq_div(qtmp, ba->delta, ba->gamma); iv_set_q(&dg, qtmp); iv_sqrt(&sdg, &dg);
            iv_mul(&mar, &sdg, &xd);
            mpq_set_si(qtmp, 1, 1); mpq_add(s_q, qtmp, ba->delta);
            mpq_div(qtmp, s_q, ba->rho0);
            mpz_t kz; mpz_init(kz);
            mpz_fdiv_q(kz, mpq_numref(qtmp), mpq_denref(qtmp));
            long k_int = mpz_get_si(kz);
            mpq_set_si(k_q, k_int, 1);
            mpq_mul(qtmp, k_q, ba->rho0); mpq_sub(rem_q, s_q, qtmp);
            if (mpq_sgn(rem_q) > 0) invert_rho_iv(&us, rem_q, ba);
            else iv_set_si(&us, 1);
            iv_sub(&t1, &iv1, &us); iv_set_si(&t2, k_int); iv_add(&B, &t2, &t1);
            iv_sub(&net, &B, &mar);
            if (!iv_pos(&net)) { snprintf(err, elen, "Expected net_all > 0"); ok = 0; }

            double peak_ub = 0.0; int peak_n = 0;
            mpq_t tn_q, half_tn, inv_n, lhs_q;
            mpq_init(tn_q); mpq_init(half_tn); mpq_init(inv_n); mpq_init(lhs_q);
            for (int n = 9; n <= ba->n_split && ok; n++) {
                mpq_set_si(lhs_q, n, 1); mpq_mul(lhs_q, lhs_q, ba->rho0);
                if (mpq_cmp(lhs_q, s_q) <= 0) { snprintf(err, elen, "n*rho0 <= 1+delta at n=%d", n); ok = 0; break; }
                mpq_set_si(inv_n, 1, n); mpq_sub(tn_q, ba->rho0, inv_n);
                mpq_div_2exp(half_tn, tn_q, 1);
                Iv xn, tng, stng, sn, ivn, dn;
                iv_init(&xn); iv_init(&tng); iv_init(&stng); iv_init(&sn); iv_init(&ivn); iv_init(&dn);
                if (!invert_phi_iv(&xn, half_tn, cert->x0, &c_iv, cert->exps, d_iv, cert->K)) {
                    snprintf(err, elen, "invert_phi failed at n=%d", n); ok = 0;
                } else {
                    mpq_div(qtmp, tn_q, ba->gamma); iv_set_q(&tng, qtmp); iv_sqrt(&stng, &tng);
                    iv_mul(&t1, &stng, &xn);
                    iv_set_si(&ivn, n); iv_sqrt(&sn, &ivn);
                    iv_div(&t2, &net, &sn);
                    iv_add(&dn, &t1, &t2);
                    if (!iv_lt(&dn, &u_all)) {
                        snprintf(err, elen, "All-n bound FAILED at n=%d: %.9f not < %.9f",
                                 n, mpfr_get_d(dn.hi, MPFR_RNDU), mpfr_get_d(u_all.lo, MPFR_RNDD));
                        ok = 0;
                    }
                    double dhi = mpfr_get_d(dn.hi, MPFR_RNDU);
                    if (dhi > peak_ub) { peak_ub = dhi; peak_n = n; }
                }
                iv_clear(&xn); iv_clear(&tng); iv_clear(&stng); iv_clear(&sn); iv_clear(&ivn); iv_clear(&dn);
            }
            /* Large-n monotone tail n >= n_split */
            double tail_ub = 0.0;
            if (ok) {
                mpq_div_2exp(half_tn, ba->rho0, 1);
                Iv xinf, rg, srg, sn, ivn, tail;
                iv_init(&xinf); iv_init(&rg); iv_init(&srg); iv_init(&sn); iv_init(&ivn); iv_init(&tail);
                if (!invert_phi_iv(&xinf, half_tn, cert->x0, &c_iv, cert->exps, d_iv, cert->K)) {
                    snprintf(err, elen, "invert_phi(rho0/2) failed"); ok = 0;
                } else {
                    mpq_div(qtmp, ba->rho0, ba->gamma); iv_set_q(&rg, qtmp); iv_sqrt(&srg, &rg);
                    iv_mul(&t1, &srg, &xinf);
                    iv_set_si(&ivn, ba->n_split); iv_sqrt(&sn, &ivn);
                    iv_div(&t2, &net, &sn);
                    iv_add(&tail, &t1, &t2);
                    tail_ub = mpfr_get_d(tail.hi, MPFR_RNDU);
                    if (!iv_lt(&tail, &u_all)) {
                        snprintf(err, elen, "Large-n tail FAILED: %.9f", tail_ub); ok = 0;
                    }
                }
                iv_clear(&xinf); iv_clear(&rg); iv_clear(&srg); iv_clear(&sn); iv_clear(&ivn); iv_clear(&tail);
            }
            if (ok && !quiet) {
                printf("  [PASS] C99 MPFR all-n envelope: peak=%.9f (@n=%d), n>=%d ub=%.9f < %.6f\n",
                       peak_ub, peak_n, ba->n_split, tail_ub, mpq_get_d(cert->target_all_n));
            }
            mpz_clear(kz); mpq_clear(qtmp); mpq_clear(s_q); mpq_clear(rem_q); mpq_clear(k_q);
            mpq_clear(tn_q); mpq_clear(half_tn); mpq_clear(inv_n); mpq_clear(lhs_q);
        }

        /* Asymptotic barrier */
        if (ok) {
            const BarrierSpec *bs = &cert->b_asym;
            mpq_t qtmp, s_q, rem_q, k_q, half_r0;
            mpq_init(qtmp); mpq_init(s_q); mpq_init(rem_q); mpq_init(k_q); mpq_init(half_r0);
            mpz_t kz; mpz_init(kz);
            if (!invert_phi_iv(&xd, bs->delta, cert->x0, &c_iv, cert->exps, d_iv, cert->K)) {
                snprintf(err, elen, "invert_phi(delta_asym) failed"); ok = 0;
            }
            if (ok) {
                mpq_div(qtmp, bs->delta, bs->gamma); iv_set_q(&dg, qtmp); iv_sqrt(&sdg, &dg);
                iv_mul(&mar, &sdg, &xd);
                mpq_set_si(qtmp, 1, 1); mpq_add(s_q, qtmp, bs->delta);
                mpq_div(qtmp, s_q, bs->rho0);
                mpz_fdiv_q(kz, mpq_numref(qtmp), mpq_denref(qtmp));
                long k_int = mpz_get_si(kz);
                mpq_set_si(k_q, k_int, 1);
                mpq_mul(qtmp, k_q, bs->rho0); mpq_sub(rem_q, s_q, qtmp);
                if (mpq_sgn(rem_q) > 0) invert_rho_iv(&us, rem_q, bs);
                else iv_set_si(&us, 1);
                iv_sub(&t1, &iv1, &us); iv_set_si(&t2, k_int); iv_add(&B, &t2, &t1);
                iv_sub(&net, &B, &mar);

                mpq_div_2exp(half_r0, bs->rho0, 1);
                Iv xinf, rg, srg, cval;
                iv_init(&xinf); iv_init(&rg); iv_init(&srg); iv_init(&cval);
                if (!invert_phi_iv(&xinf, half_r0, cert->x0, &c_iv, cert->exps, d_iv, cert->K)) {
                    snprintf(err, elen, "invert_phi(rho0_asym/2) failed"); ok = 0;
                } else {
                    mpq_div(qtmp, bs->rho0, bs->gamma); iv_set_q(&rg, qtmp); iv_sqrt(&srg, &rg);
                    iv_mul(&cval, &srg, &xinf);
                    if (!(iv_lt(&cval, &c_asy) && iv_lt(&net, &add_asy))) {
                        snprintf(err, elen, "Asymptotic bound FAILED: c=%.9f, add=%.6f",
                                 mpfr_get_d(cval.hi, MPFR_RNDU), mpfr_get_d(net.hi, MPFR_RNDU));
                        ok = 0;
                    } else if (!quiet) {
                        printf("  [PASS] C99 MPFR asymptotic envelope: %.9f*sqrt(n) + %.6f < %.6f*sqrt(n) + %.4f\n",
                               mpfr_get_d(cval.hi, MPFR_RNDU), mpfr_get_d(net.hi, MPFR_RNDU),
                               mpq_get_d(cert->target_asym_coeff), mpq_get_d(cert->target_asym_add));
                    }
                }
                iv_clear(&xinf); iv_clear(&rg); iv_clear(&srg); iv_clear(&cval);
            }
            mpz_clear(kz); mpq_clear(qtmp); mpq_clear(s_q); mpq_clear(rem_q); mpq_clear(k_q); mpq_clear(half_r0);
        }
        iv_clear(&xd); iv_clear(&dg); iv_clear(&sdg); iv_clear(&mar); iv_clear(&us);
        iv_clear(&B); iv_clear(&net); iv_clear(&iv1); iv_clear(&t1); iv_clear(&t2);
        iv_clear(&u_all); iv_clear(&c_asy); iv_clear(&add_asy); iv_clear(&iv8); iv_clear(&s8);
    }

    phieval_clear(&p0);
    iv_clear(&c_iv); iv_clear(&x0_iv); iv_clear(&xt_iv); iv_clear(&g3_iv);
    for (int i = 0; i < cert->K; i++) iv_clear(&d_iv[i]);
    return ok;
}

int main(int argc, char **argv) {
    const char *path = (argc > 1) ? argv[1]
        : "outputs/wave13_20261213/teorth_combinatorial_breaker_g/witnesses/c10c_ub_world_record.json";

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    printf("=== Engine 2 (Standalone C99 + GNU GMP exact Q + GNU MPFR 256-bit Interval) ===\n");
    CertSpec cert; init_cert(&cert);
    load_cert(path, &cert);
    char err[512] = "";
    if (!verify_certificate(&cert, 0, err, sizeof(err))) {
        fprintf(stderr, "VERIFICATION FAILED: %s\n", err);
        clear_cert(&cert);
        return 1;
    }

    /* 6/6 Adversarial Negative Controls */
    int nc_pass = 0;
    for (int nc = 1; nc <= 6; nc++) {
        CertSpec bad; init_cert(&bad); copy_cert(&bad, &cert);
        const char *label = "";
        if (nc == 1) { label = "NC1_inflated_gamma_all"; parse_mpq_str(bad.b_all.gamma, "279/1000"); }
        if (nc == 2) { label = "NC2_lower_c_below_cmin"; parse_mpq_str(bad.c, "11/10"); }
        if (nc == 3) { label = "NC3_tail_d1_gt_half"; parse_mpq_str(bad.d[0], "501/1000"); }
        if (nc == 4) { label = "NC4_false_target_all_n"; parse_mpq_str(bad.target_all_n, "28915/10000"); }
        if (nc == 5) { label = "NC5_weak_g3_gluing"; parse_mpq_str(bad.g3, "1/100"); }
        if (nc == 6) { label = "NC6_bad_x0_phi_lt_1"; parse_mpq_str(bad.x0, "3/2"); }
        err[0] = '\0';
        int res = verify_certificate(&bad, 1, err, sizeof(err));
        if (res) {
            fprintf(stderr, "FATAL: Negative control %s PASSED!\n", label);
            clear_cert(&bad); clear_cert(&cert); return 1;
        }
        printf("  [PASS] Negative control %s REJECTED: %s\n", label, err);
        nc_pass++;
        clear_cert(&bad);
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    printf("\nC10C_ENGINE2_C99_MPFR_GMP_CERTIFIED_OK (%d/6 negative controls rejected, %.2fs)\n", nc_pass, dt);
    clear_cert(&cert);
    return 0;
}
