/*
 * Engine 2 (Standalone C99 + GNU GMP + MPFR 128-bit Directed Rounding + zlib)
 * Independent Zero-Float Verifier for World-Record C_45 Upper Bound
 * (Romanoff's Constant, teorth_optimizationproblems/constants/45a.md line 23).
 *
 * Governance & Soundness Guarantees:
 *   - ZERO IEEE-754 floating-point arithmetic (`float`/`double`) in ANY verification
 *     computation, rounding, comparison, or decision.
 *   - Uses GNU MPFR 128-bit precision with strict IEEE-free directed rounding:
 *       MPFR_RNDD for all probability lower bounds P_lo and ln(2) lower bound,
 *       MPFR_RNDU for all probability upper bounds P_hi, moment upper bounds M_hi,
 *       mean upper bounds x_hi = M_hi / P_lo, and final upper bound E_hi.
 *   - Uses GNU GMP exact arbitrary-precision integers/rationals (`mpz_t`, `mpq_t`)
 *     for all Layer-1 bitset/orbit weights, exact primality/order checks, and exact
 *     positive controls.
 *   - Independently runs positive controls AND 7 hostile forged negative controls.
 *
 * Compile to /tmp ONLY and delete binary immediately after run:
 *   gcc -O3 -Wall -Wextra -o /tmp/verify_c45_ub_e2 verify_c45_ub_engine2.c -lmpfr -lgmp -lz
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <ctype.h>
#include <zlib.h>
#include <gmp.h>
#include <mpfr.h>

#define MPFR_PREC 128

static int g_verbose = 1;

static uint64_t gcd_u64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static uint64_t mulmod_u64(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((__uint128_t)a * (__uint128_t)b) % m);
}

static uint64_t powmod_u64(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1 % mod;
    base %= mod;
    while (exp > 0) {
        if (exp & 1ULL) res = mulmod_u64(res, base, mod);
        base = mulmod_u64(base, base, mod);
        exp >>= 1;
    }
    return res;
}

/* 100% deterministic Miller-Rabin for all 64-bit unsigned integers (Sorenson & Webster 2015) */
static int is_prime_u64(uint64_t n) {
    if (n < 2) return 0;
    static const uint64_t small[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (size_t i = 0; i < 12; i++) {
        if (n == small[i]) return 1;
        if (n % small[i] == 0) return 0;
    }
    if (n < 37ULL * 37ULL) return 1;
    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1ULL) == 0) { d >>= 1; s++; }
    for (size_t i = 0; i < 12; i++) {
        uint64_t a = small[i];
        if (a >= n) break;
        uint64_t x = powmod_u64(a, d, n);
        if (x == 1 || x == n - 1) continue;
        int comp = 1;
        for (int r = 1; r < s; r++) {
            x = mulmod_u64(x, x, n);
            if (x == n - 1) { comp = 0; break; }
        }
        if (comp) return 0;
    }
    return 1;
}

static int verify_prime_and_ord(uint64_t q, uint64_t l, const uint32_t *spf, uint64_t spf_lim, char *err, size_t elen) {
    if (q < 3 || (q & 1ULL) == 0) {
        snprintf(err, elen, "Invalid odd prime q=%llu", (unsigned long long)q);
        return -1;
    }
    if (spf && q <= spf_lim) {
        if (spf[q] != q) {
            snprintf(err, elen, "Composite number q=%llu (factor %u)", (unsigned long long)q, spf[q]);
            return -1;
        }
    } else if (!is_prime_u64(q)) {
        snprintf(err, elen, "Composite number q=%llu", (unsigned long long)q);
        return -1;
    }
    if (l < 1 || (q - 1) % l != 0) {
        snprintf(err, elen, "Order l=%llu does not divide q-1 for q=%llu", (unsigned long long)l, (unsigned long long)q);
        return -1;
    }
    if (powmod_u64(2, l, q) != 1) {
        snprintf(err, elen, "2^%llu != 1 mod %llu", (unsigned long long)l, (unsigned long long)q);
        return -1;
    }
    uint64_t x = l;
    if (spf && l <= spf_lim) {
        while (x > 1) {
            uint64_t p = spf[x];
            while (x % p == 0) x /= p;
            if (powmod_u64(2, l / p, q) == 1) {
                snprintf(err, elen, "Order l=%llu not minimal for q=%llu (2^(l/%llu)==1)",
                         (unsigned long long)l, (unsigned long long)q, (unsigned long long)p);
                return -1;
            }
        }
    } else {
        for (uint64_t p = 2; p * p <= x; p += (p == 2 ? 1 : 2)) {
            if (x % p == 0) {
                while (x % p == 0) x /= p;
                if (powmod_u64(2, l / p, q) == 1) {
                    snprintf(err, elen, "Order l=%llu not minimal for q=%llu", (unsigned long long)l, (unsigned long long)q);
                    return -1;
                }
            }
        }
        if (x > 1 && powmod_u64(2, l / x, q) == 1) {
            snprintf(err, elen, "Order l=%llu not minimal for q=%llu", (unsigned long long)l, (unsigned long long)q);
            return -1;
        }
    }
    return 0;
}

/* ---------------- Minimal Certificate Data Structures & Gzip/JSON Parser ---------------- */
typedef struct { uint64_t q, l; } ql_t;

typedef struct {
    char name[32];
    int L;
    ql_t *primes;
    int np;
} group_spec_t;

typedef struct {
    int64_t cb_num, cb_den;
    int64_t lr_num, lr_den;
    ql_t p_core[16];
    int n_core;
    group_spec_t *groups;
    int n_groups;
    int tail_blk;
    ql_t *tail;
    int n_tail;
    int max_k;
    int Q_by_k[8];
    int tail_frac_bits;
} cert_t;

static void free_cert(cert_t *c) {
    if (c->groups) {
        for (int i = 0; i < c->n_groups; i++) free(c->groups[i].primes);
        free(c->groups);
    }
    free(c->tail);
    memset(c, 0, sizeof(*c));
}

static char *read_gz_all(const char *path, size_t *out_len) {
    gzFile gz = gzopen(path, "rb");
    if (!gz) return NULL;
    size_t cap = 1 << 20, len = 0;
    char *buf = (char *)malloc(cap);
    for (;;) {
        if (len + 65536 > cap) { cap *= 2; buf = (char *)realloc(buf, cap); }
        int n = gzread(gz, buf + len, 65536);
        if (n < 0) { free(buf); gzclose(gz); return NULL; }
        if (n == 0) break;
        len += (size_t)n;
    }
    buf[len] = '\0';
    gzclose(gz);
    *out_len = len;
    return buf;
}

static const char *find_key(const char *s, const char *key) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char *p = strstr(s, pat);
    if (!p) return NULL;
    p += strlen(pat);
    while (*p && (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r' || *p == ':')) p++;
    return p;
}

static int parse_int64_field(const char *s, const char *key, int64_t *out) {
    const char *p = find_key(s, key);
    if (!p) return -1;
    char *end = NULL;
    *out = strtoll(p, &end, 10);
    return (end != p) ? 0 : -1;
}

static int parse_ql_array(const char *p, ql_t **arr_out, int *n_out, const char **end_out) {
    while (*p && *p != '[') p++;
    if (*p != '[') return -1;
    p++;
    int cap = 64, n = 0;
    ql_t *arr = (ql_t *)malloc((size_t)cap * sizeof(ql_t));
    while (*p) {
        while (*p && (*p == ' ' || *p == '\n' || *p == '\r' || *p == '\t' || *p == ',')) p++;
        if (*p == ']') { p++; break; }
        if (*p != '[') { free(arr); return -1; }
        p++;
        char *e1 = NULL, *e2 = NULL;
        uint64_t q = strtoull(p, &e1, 10);
        while (*e1 && (*e1 == ' ' || *e1 == ',')) e1++;
        uint64_t l = strtoull(e1, &e2, 10);
        while (*e2 && *e2 != ']') e2++;
        if (*e2 != ']') { free(arr); return -1; }
        p = e2 + 1;
        if (n == cap) { cap *= 2; arr = (ql_t *)realloc(arr, (size_t)cap * sizeof(ql_t)); }
        arr[n].q = q; arr[n].l = l; n++;
    }
    *arr_out = arr; *n_out = n;
    if (end_out) *end_out = p;
    return 0;
}

static int load_cert(const char *path, cert_t *c) {
    memset(c, 0, sizeof(*c));
    size_t len = 0;
    char *buf = read_gz_all(path, &len);
    if (!buf) return -1;
    if (parse_int64_field(buf, "claimed_bound_num", &c->cb_num) != 0 ||
        parse_int64_field(buf, "claimed_bound_den", &c->cb_den) != 0 ||
        parse_int64_field(buf, "live_record_num", &c->lr_num) != 0 ||
        parse_int64_field(buf, "live_record_den", &c->lr_den) != 0) { free(buf); return -1; }

    int64_t tmp = 0;
    if (parse_int64_field(buf, "tail_block_size", &tmp) != 0) { free(buf); return -1; }
    c->tail_blk = (int)tmp;
    if (parse_int64_field(buf, "max_active_slots", &tmp) != 0) { free(buf); return -1; }
    c->max_k = (int)tmp;
    if (parse_int64_field(buf, "tail_frac_bits", &tmp) != 0) { free(buf); return -1; }
    c->tail_frac_bits = (int)tmp;

    const char *qk = find_key(buf, "Q_by_k");
    if (!qk) { free(buf); return -1; }
    for (int k = 1; k <= 5; k++) {
        char ks[4]; snprintf(ks, sizeof(ks), "%d", k);
        int64_t qv = 0;
        if (parse_int64_field(qk, ks, &qv) == 0) c->Q_by_k[k] = (int)qv;
    }

    const char *pc = find_key(buf, "p_core");
    ql_t *core_arr = NULL; int nc = 0;
    if (!pc || parse_ql_array(pc, &core_arr, &nc, NULL) != 0 || nc > 16) { free(core_arr); free(buf); return -1; }
    memcpy(c->p_core, core_arr, (size_t)nc * sizeof(ql_t));
    c->n_core = nc;
    free(core_arr);

    const char *bg = find_key(buf, "base_groups");
    if (!bg) { free(buf); return -1; }
    while (*bg && *bg != '[') bg++;
    if (*bg != '[') { free(buf); return -1; }
    bg++;
    int gcap = 32, ng = 0;
    c->groups = (group_spec_t *)calloc((size_t)gcap, sizeof(group_spec_t));
    while (*bg) {
        while (*bg && (*bg == ' ' || *bg == ',' || *bg == '\n' || *bg == '\r' || *bg == '\t')) bg++;
        if (*bg == ']') break;
        if (*bg != '{') { free(buf); free_cert(c); return -1; }
        const char *obj_end = strchr(bg, '}');
        if (!obj_end) { free(buf); free_cert(c); return -1; }
        size_t olen = (size_t)(obj_end - bg + 1);
        char *obj = (char *)malloc(olen + 1);
        memcpy(obj, bg, olen); obj[olen] = '\0';
        if (ng == gcap) { gcap *= 2; c->groups = (group_spec_t *)realloc(c->groups, (size_t)gcap * sizeof(group_spec_t)); }
        memset(&c->groups[ng], 0, sizeof(group_spec_t));
        const char *nm = find_key(obj, "name");
        if (nm && *nm == '"') {
            nm++;
            int ni = 0;
            while (*nm && *nm != '"' && ni < 31) c->groups[ng].name[ni++] = *nm++;
            c->groups[ng].name[ni] = '\0';
        }
        int64_t lv = 0;
        if (parse_int64_field(obj, "L", &lv) != 0) { free(obj); free(buf); free_cert(c); return -1; }
        c->groups[ng].L = (int)lv;
        const char *pr = find_key(obj, "primes");
        if (!pr || parse_ql_array(pr, &c->groups[ng].primes, &c->groups[ng].np, NULL) != 0) {
            free(obj); free(buf); free_cert(c); return -1;
        }
        free(obj);
        ng++;
        bg = obj_end + 1;
    }
    c->n_groups = ng;

    const char *tp = find_key(buf, "tail_primes");
    if (!tp || parse_ql_array(tp, &c->tail, &c->n_tail, NULL) != 0) { free(buf); free_cert(c); return -1; }
    free(buf);
    return 0;
}

/* ---------------- Exact Layer-1 Group Builder (GMP mpz_t weights, ZERO floats) ---------------- */
typedef struct { uint64_t lo, hi; mpz_t cnt; } bs128_t;
static int cmp_bs128(const void *a, const void *b) {
    const bs128_t *x = (const bs128_t *)a, *y = (const bs128_t *)b;
    if (x->hi != y->hi) return (x->hi < y->hi) ? -1 : 1;
    if (x->lo != y->lo) return (x->lo < y->lo) ? -1 : 1;
    return 0;
}

typedef struct { uint8_t v[12]; mpz_t cnt; } vec12z_t;
static int cmp_vec12z(const void *a, const void *b) {
    return memcmp(((const vec12z_t *)a)->v, ((const vec12z_t *)b)->v, 12);
}

typedef struct {
    int L, mod_g, n;
    mpz_t den;
    vec12z_t *items;
} group_dist_t;

static void free_group_dist(group_dist_t *gd) {
    for (int i = 0; i < gd->n; i++) mpz_clear(gd->items[i].cnt);
    free(gd->items);
    mpz_clear(gd->den);
}

static int build_group12_gmp(const ql_t *primes, int np, int L, group_dist_t *out, char *err, size_t elen) {
    if (L < 1 || L > 128) { snprintf(err, elen, "Group period L=%d out of [1,128]", L); return -1; }
    uint64_t full_lo = (L >= 64) ? ~0ULL : ((1ULL << L) - 1ULL);
    uint64_t full_hi = (L > 64) ? ((L == 128) ? ~0ULL : ((1ULL << (L - 64)) - 1ULL)) : 0ULL;

    int n = 1;
    bs128_t *cur = (bs128_t *)malloc(sizeof(bs128_t));
    cur[0].lo = full_lo; cur[0].hi = full_hi;
    mpz_init_set_ui(cur[0].cnt, 1);
    mpz_init_set_ui(out->den, 1);

    uint64_t full_q[32]; int n_full = 0;
    for (int pi = 0; pi < np; pi++) {
        uint64_t q = primes[pi].q, l = primes[pi].l;
        if (L % (int)l != 0) { snprintf(err, elen, "ord(%llu) does not divide L=%d", (unsigned long long)q, L); return -1; }
        if ((int)l == L) { full_q[n_full++] = q; continue; }
        uint64_t *hlo = (uint64_t *)calloc((size_t)l, sizeof(uint64_t));
        uint64_t *hhi = (uint64_t *)calloc((size_t)l, sizeof(uint64_t));
        for (uint64_t s = 0; s < l; s++) {
            for (int r = (int)s; r < L; r += (int)l) {
                if (r < 64) hlo[s] |= (1ULL << r);
                else hhi[s] |= (1ULL << (r - 64));
            }
            hlo[s] = full_lo & ~hlo[s];
            hhi[s] = full_hi & ~hhi[s];
        }
        size_t cap = (size_t)n * (size_t)(l + 1), pos = 0;
        bs128_t *nxt = (bs128_t *)malloc(cap * sizeof(bs128_t));
        for (int i = 0; i < n; i++) {
            nxt[pos].lo = cur[i].lo; nxt[pos].hi = cur[i].hi;
            mpz_init(nxt[pos].cnt); mpz_mul_ui(nxt[pos].cnt, cur[i].cnt, (unsigned long)(q - l));
            pos++;
            for (uint64_t s = 0; s < l; s++) {
                nxt[pos].lo = cur[i].lo & hlo[s]; nxt[pos].hi = cur[i].hi & hhi[s];
                mpz_init_set(nxt[pos].cnt, cur[i].cnt);
                pos++;
            }
            mpz_clear(cur[i].cnt);
        }
        free(cur); free(hlo); free(hhi);
        qsort(nxt, pos, sizeof(bs128_t), cmp_bs128);
        int out_n = 0;
        for (size_t i = 0; i < pos; ) {
            size_t j = i + 1;
            while (j < pos && nxt[i].lo == nxt[j].lo && nxt[i].hi == nxt[j].hi) {
                mpz_add(nxt[i].cnt, nxt[i].cnt, nxt[j].cnt);
                mpz_clear(nxt[j].cnt);
                j++;
            }
            if ((size_t)out_n != i) nxt[out_n] = nxt[i];
            out_n++; i = j;
        }
        cur = nxt; n = out_n;
        mpz_mul_ui(out->den, out->den, (unsigned long)q);
    }

    int mod_g = (int)gcd_u64((uint64_t)L, 12);
    out->L = L; out->mod_g = mod_g;
    vec12z_t *arr = (vec12z_t *)malloc((size_t)n * sizeof(vec12z_t));
    for (int i = 0; i < n; i++) {
        uint8_t tmp[12]; memset(tmp, 0, 12);
        for (int r = 0; r < L; r++) {
            int bit = (r < 64) ? (int)((cur[i].lo >> r) & 1ULL) : (int)((cur[i].hi >> (r - 64)) & 1ULL);
            if (bit) tmp[r % mod_g]++;
        }
        for (int j = 0; j < 12; j++) arr[i].v[j] = tmp[j % mod_g];
        arr[i].cnt[0] = cur[i].cnt[0]; /* move mpz ownership */
    }
    free(cur);
    qsort(arr, (size_t)n, sizeof(vec12z_t), cmp_vec12z);
    int vn = 0;
    for (int i = 0; i < n; ) {
        int j = i + 1;
        while (j < n && memcmp(arr[i].v, arr[j].v, 12) == 0) {
            mpz_add(arr[i].cnt, arr[i].cnt, arr[j].cnt);
            mpz_clear(arr[j].cnt);
            j++;
        }
        if (vn != i) arr[vn] = arr[i];
        vn++; i = j;
    }

    for (int fi = 0; fi < n_full; fi++) {
        uint64_t q = full_q[fi];
        size_t cap = (size_t)vn * (size_t)(mod_g + 1), pos = 0;
        vec12z_t *nxt = (vec12z_t *)malloc(cap * sizeof(vec12z_t));
        for (int i = 0; i < vn; i++) {
            int alive = 0;
            for (int j = 0; j < mod_g; j++) alive += arr[i].v[j];
            memcpy(nxt[pos].v, arr[i].v, 12);
            mpz_init(nxt[pos].cnt); mpz_mul_ui(nxt[pos].cnt, arr[i].cnt, (unsigned long)(q - (uint64_t)alive));
            pos++;
            for (int j = 0; j < mod_g; j++) {
                if (arr[i].v[j] > 0) {
                    memcpy(nxt[pos].v, arr[i].v, 12);
                    for (int t = j; t < 12; t += mod_g) nxt[pos].v[t]--;
                    mpz_init(nxt[pos].cnt); mpz_mul_ui(nxt[pos].cnt, arr[i].cnt, (unsigned long)arr[i].v[j]);
                    pos++;
                }
            }
            mpz_clear(arr[i].cnt);
        }
        free(arr);
        qsort(nxt, pos, sizeof(vec12z_t), cmp_vec12z);
        vn = 0;
        for (size_t i = 0; i < pos; ) {
            size_t j = i + 1;
            while (j < pos && memcmp(nxt[i].v, nxt[j].v, 12) == 0) {
                mpz_add(nxt[i].cnt, nxt[i].cnt, nxt[j].cnt);
                mpz_clear(nxt[j].cnt);
                j++;
            }
            if ((size_t)vn != i) nxt[vn] = nxt[i];
            vn++; i = j;
        }
        arr = nxt;
        mpz_mul_ui(out->den, out->den, (unsigned long)q);
    }

    mpz_t chk; mpz_init(chk);
    for (int i = 0; i < vn; i++) mpz_add(chk, chk, arr[i].cnt);
    if (mpz_cmp(chk, out->den) != 0) {
        mpz_clear(chk);
        for (int i = 0; i < vn; i++) mpz_clear(arr[i].cnt);
        free(arr);
        snprintf(err, elen, "Exact mass conservation failed in group L=%d", L);
        return -1;
    }
    mpz_clear(chk);
    out->items = arr; out->n = vn;
    return 0;
}

static uint16_t canon12(uint16_t m) {
    uint16_t best = m;
    for (int s = 1; s < 12; s++) {
        uint16_t r = (uint16_t)(((m >> s) | (m << (12 - s))) & 0xFFFU);
        if (r < best) best = r;
    }
    return best;
}

/* ---------------- MPFR 128-bit Directed-Rounding 1D Tail MPC (ZERO IEEE floats) ---------------- */
/* Pure integer bucket from MPFR exponent + top `frac_bits` mantissa bits (ZERO log/double!). */
#define TAIL_MAX_BINS 1024
#define TAIL_EXP_MIN -4

static int mpfr_y_bucket(const mpfr_t y, int frac_bits) {
    if (mpfr_sgn(y) <= 0) return 0;
    mpfr_exp_t e = mpfr_get_exp(y); /* y in [0.5, 1) * 2^e */
    /* Extract top (1 + frac_bits) bits via integer floor(y * 2^(1 + frac_bits - e)) */
    mpfr_t scaled; mpfr_init2(scaled, MPFR_PREC);
    mpfr_mul_2si(scaled, y, (long)(1 + frac_bits - e), MPFR_RNDZ);
    unsigned long iv = mpfr_get_ui(scaled, MPFR_RNDZ);
    mpfr_clear(scaled);
    unsigned long mask = (1UL << frac_bits) - 1UL;
    int frac = (int)(iv & mask);
    int idx = (int)((e - TAIL_EXP_MIN) << frac_bits) + frac;
    if (idx < 0) idx = 0;
    if (idx >= TAIL_MAX_BINS) idx = TAIL_MAX_BINS - 1;
    return idx;
}

typedef struct {
    int n;
    mpfr_t *p_lo, *p_hi, *y_hi;
    mpfr_t ovf_hi;
} tail_dist_t;

static void init_tail_dist(tail_dist_t *td, int n) {
    td->n = n;
    td->p_lo = (mpfr_t *)malloc((size_t)(n > 0 ? n : 1) * sizeof(mpfr_t));
    td->p_hi = (mpfr_t *)malloc((size_t)(n > 0 ? n : 1) * sizeof(mpfr_t));
    td->y_hi = (mpfr_t *)malloc((size_t)(n > 0 ? n : 1) * sizeof(mpfr_t));
    for (int i = 0; i < n; i++) {
        mpfr_init2(td->p_lo[i], MPFR_PREC);
        mpfr_init2(td->p_hi[i], MPFR_PREC);
        mpfr_init2(td->y_hi[i], MPFR_PREC);
    }
    mpfr_init2(td->ovf_hi, MPFR_PREC);
    mpfr_set_ui(td->ovf_hi, 0, MPFR_RNDU);
}

static void free_tail_dist(tail_dist_t *td) {
    for (int i = 0; i < td->n; i++) {
        mpfr_clear(td->p_lo[i]); mpfr_clear(td->p_hi[i]); mpfr_clear(td->y_hi[i]);
    }
    free(td->p_lo); free(td->p_hi); free(td->y_hi);
    mpfr_clear(td->ovf_hi);
}

static void mpc_convolve_mpfr(tail_dist_t *out, const tail_dist_t *a, const tail_dist_t *b, int frac_bits) {
    int used[TAIL_MAX_BINS]; memset(used, 0, sizeof(used));
    mpfr_t bP_lo[TAIL_MAX_BINS], bP_hi[TAIL_MAX_BINS], bM_hi[TAIL_MAX_BINS];
    mpfr_t dp_lo, dp_hi, y_hi, dm_hi, ovf;
    mpfr_init2(dp_lo, MPFR_PREC); mpfr_init2(dp_hi, MPFR_PREC);
    mpfr_init2(y_hi, MPFR_PREC); mpfr_init2(dm_hi, MPFR_PREC);
    mpfr_init2(ovf, MPFR_PREC);
    mpfr_add(ovf, a->ovf_hi, b->ovf_hi, MPFR_RNDU);

    for (int i = 0; i < a->n; i++) {
        for (int j = 0; j < b->n; j++) {
            mpfr_mul(dp_lo, a->p_lo[i], b->p_lo[j], MPFR_RNDD);
            mpfr_mul(dp_hi, a->p_hi[i], b->p_hi[j], MPFR_RNDU);
            mpfr_mul(y_hi, a->y_hi[i], b->y_hi[j], MPFR_RNDU);
            mpfr_mul(dm_hi, dp_hi, y_hi, MPFR_RNDU);
            int idx = mpfr_y_bucket(y_hi, frac_bits);
            if (!used[idx]) {
                used[idx] = 1;
                mpfr_init2(bP_lo[idx], MPFR_PREC); mpfr_set(bP_lo[idx], dp_lo, MPFR_RNDD);
                mpfr_init2(bP_hi[idx], MPFR_PREC); mpfr_set(bP_hi[idx], dp_hi, MPFR_RNDU);
                mpfr_init2(bM_hi[idx], MPFR_PREC); mpfr_set(bM_hi[idx], dm_hi, MPFR_RNDU);
            } else {
                mpfr_add(bP_lo[idx], bP_lo[idx], dp_lo, MPFR_RNDD);
                mpfr_add(bP_hi[idx], bP_hi[idx], dp_hi, MPFR_RNDU);
                mpfr_add(bM_hi[idx], bM_hi[idx], dm_hi, MPFR_RNDU);
            }
        }
    }
    int cnt = 0;
    for (int k = 0; k < TAIL_MAX_BINS; k++) if (used[k] && mpfr_sgn(bP_lo[k]) > 0) cnt++;
    init_tail_dist(out, cnt);
    mpfr_set(out->ovf_hi, ovf, MPFR_RNDU);
    int pos = 0;
    for (int k = 0; k < TAIL_MAX_BINS; k++) {
        if (!used[k]) continue;
        if (mpfr_sgn(bP_lo[k]) <= 0) {
            mpfr_add(out->ovf_hi, out->ovf_hi, bP_hi[k], MPFR_RNDU);
        } else {
            mpfr_set(out->p_lo[pos], bP_lo[k], MPFR_RNDD);
            mpfr_set(out->p_hi[pos], bP_hi[k], MPFR_RNDU);
            mpfr_div(out->y_hi[pos], bM_hi[k], bP_lo[k], MPFR_RNDU);
            pos++;
        }
        mpfr_clear(bP_lo[k]); mpfr_clear(bP_hi[k]); mpfr_clear(bM_hi[k]);
    }
    mpfr_clear(dp_lo); mpfr_clear(dp_hi); mpfr_clear(y_hi); mpfr_clear(dm_hi); mpfr_clear(ovf);
}

static void build_tail_mpfr(const ql_t *tail, int n_tail, int dS, int blk_size, int frac_bits, tail_dist_t *out) {
    if (n_tail == 0) {
        init_tail_dist(out, 1);
        mpfr_set_ui(out->p_lo[0], 1, MPFR_RNDD);
        mpfr_set_ui(out->p_hi[0], 1, MPFR_RNDU);
        mpfr_set_ui(out->y_hi[0], 1, MPFR_RNDU);
        return;
    }
    int nblk = (n_tail + blk_size - 1) / blk_size;
    tail_dist_t *level = (tail_dist_t *)calloc((size_t)nblk, sizeof(tail_dist_t));
    int max_pts = 1 << blk_size;
    mpfr_t *pl = (mpfr_t *)malloc((size_t)max_pts * sizeof(mpfr_t));
    mpfr_t *ph = (mpfr_t *)malloc((size_t)max_pts * sizeof(mpfr_t));
    mpfr_t *yh = (mpfr_t *)malloc((size_t)max_pts * sizeof(mpfr_t));
    for (int i = 0; i < max_pts; i++) {
        mpfr_init2(pl[i], MPFR_PREC); mpfr_init2(ph[i], MPFR_PREC); mpfr_init2(yh[i], MPFR_PREC);
    }
    mpfr_t p1_lo, p1_hi, m1_hi, p2_lo, p2_hi, m2_hi, dm_hi;
    mpfr_init2(p1_lo, MPFR_PREC); mpfr_init2(p1_hi, MPFR_PREC); mpfr_init2(m1_hi, MPFR_PREC);
    mpfr_init2(p2_lo, MPFR_PREC); mpfr_init2(p2_hi, MPFR_PREC); mpfr_init2(m2_hi, MPFR_PREC);
    mpfr_init2(dm_hi, MPFR_PREC);

    for (int b = 0; b < nblk; b++) {
        int i0 = b * blk_size;
        int i1 = (i0 + blk_size < n_tail) ? (i0 + blk_size) : n_tail;
        mpfr_set_ui(pl[0], 1, MPFR_RNDD);
        mpfr_set_ui(ph[0], 1, MPFR_RNDU);
        mpfr_set_ui(yh[0], 1, MPFR_RNDU);
        int len = 1;
        for (int k = i0; k < i1; k++) {
            uint64_t q = tail[k].q, l = tail[k].l;
            uint64_t g = gcd_u64(l, (uint64_t)dS);
            uint64_t lg = l / g;
            mpfr_set_ui(p1_lo, (unsigned long)(q - lg), MPFR_RNDD); mpfr_div_ui(p1_lo, p1_lo, (unsigned long)q, MPFR_RNDD);
            mpfr_set_ui(p1_hi, (unsigned long)(q - lg), MPFR_RNDU); mpfr_div_ui(p1_hi, p1_hi, (unsigned long)q, MPFR_RNDU);
            mpfr_set_ui(m1_hi, (unsigned long)q, MPFR_RNDU); mpfr_div_ui(m1_hi, m1_hi, (unsigned long)(q - 1), MPFR_RNDU);
            mpfr_set_ui(p2_lo, (unsigned long)lg, MPFR_RNDD); mpfr_div_ui(p2_lo, p2_lo, (unsigned long)q, MPFR_RNDD);
            mpfr_set_ui(p2_hi, (unsigned long)lg, MPFR_RNDU); mpfr_div_ui(p2_hi, p2_hi, (unsigned long)q, MPFR_RNDU);
            /* m2_hi = (q * (l - g)) / ((q - 1) * l) */
            mpz_t num, den; mpz_init_set_ui(num, (unsigned long)q); mpz_mul_ui(num, num, (unsigned long)(l - g));
            mpz_init_set_ui(den, (unsigned long)(q - 1)); mpz_mul_ui(den, den, (unsigned long)l);
            mpq_t mq; mpq_init(mq); mpz_set(mpq_numref(mq), num); mpz_set(mpq_denref(mq), den); mpq_canonicalize(mq);
            mpfr_set_q(m2_hi, mq, MPFR_RNDU);
            mpz_clear(num); mpz_clear(den); mpq_clear(mq);

            for (int j = len - 1; j >= 0; j--) {
                mpfr_mul(pl[2*j + 1], pl[j], p2_lo, MPFR_RNDD);
                mpfr_mul(ph[2*j + 1], ph[j], p2_hi, MPFR_RNDU);
                mpfr_mul(yh[2*j + 1], yh[j], m2_hi, MPFR_RNDU);
                mpfr_mul(pl[2*j],     pl[j], p1_lo, MPFR_RNDD);
                mpfr_mul(ph[2*j],     ph[j], p1_hi, MPFR_RNDU);
                mpfr_mul(yh[2*j],     yh[j], m1_hi, MPFR_RNDU);
            }
            len *= 2;
        }
        int used[TAIL_MAX_BINS]; memset(used, 0, sizeof(used));
        mpfr_t bP_lo[TAIL_MAX_BINS], bP_hi[TAIL_MAX_BINS], bM_hi[TAIL_MAX_BINS];
        for (int j = 0; j < len; j++) {
            mpfr_mul(dm_hi, ph[j], yh[j], MPFR_RNDU);
            int idx = mpfr_y_bucket(yh[j], frac_bits);
            if (!used[idx]) {
                used[idx] = 1;
                mpfr_init2(bP_lo[idx], MPFR_PREC); mpfr_set(bP_lo[idx], pl[j], MPFR_RNDD);
                mpfr_init2(bP_hi[idx], MPFR_PREC); mpfr_set(bP_hi[idx], ph[j], MPFR_RNDU);
                mpfr_init2(bM_hi[idx], MPFR_PREC); mpfr_set(bM_hi[idx], dm_hi, MPFR_RNDU);
            } else {
                mpfr_add(bP_lo[idx], bP_lo[idx], pl[j], MPFR_RNDD);
                mpfr_add(bP_hi[idx], bP_hi[idx], ph[j], MPFR_RNDU);
                mpfr_add(bM_hi[idx], bM_hi[idx], dm_hi, MPFR_RNDU);
            }
        }
        int cnt = 0;
        for (int k = 0; k < TAIL_MAX_BINS; k++) if (used[k] && mpfr_sgn(bP_lo[k]) > 0) cnt++;
        init_tail_dist(&level[b], cnt);
        int pos = 0;
        for (int k = 0; k < TAIL_MAX_BINS; k++) {
            if (!used[k]) continue;
            if (mpfr_sgn(bP_lo[k]) <= 0) {
                mpfr_add(level[b].ovf_hi, level[b].ovf_hi, bP_hi[k], MPFR_RNDU);
            } else {
                mpfr_set(level[b].p_lo[pos], bP_lo[k], MPFR_RNDD);
                mpfr_set(level[b].p_hi[pos], bP_hi[k], MPFR_RNDU);
                mpfr_div(level[b].y_hi[pos], bM_hi[k], bP_lo[k], MPFR_RNDU);
                pos++;
            }
            mpfr_clear(bP_lo[k]); mpfr_clear(bP_hi[k]); mpfr_clear(bM_hi[k]);
        }
    }
    for (int i = 0; i < max_pts; i++) { mpfr_clear(pl[i]); mpfr_clear(ph[i]); mpfr_clear(yh[i]); }
    free(pl); free(ph); free(yh);
    mpfr_clear(p1_lo); mpfr_clear(p1_hi); mpfr_clear(m1_hi);
    mpfr_clear(p2_lo); mpfr_clear(p2_hi); mpfr_clear(m2_hi); mpfr_clear(dm_hi);

    int cur_nb = nblk;
    while (cur_nb > 1) {
        int nxt_nb = (cur_nb + 1) / 2;
        tail_dist_t *nxt = (tail_dist_t *)calloc((size_t)nxt_nb, sizeof(tail_dist_t));
        for (int i = 0; i < nxt_nb; i++) {
            if (2*i + 1 < cur_nb) {
                mpc_convolve_mpfr(&nxt[i], &level[2*i], &level[2*i + 1], frac_bits);
                free_tail_dist(&level[2*i]); free_tail_dist(&level[2*i + 1]);
            } else {
                nxt[i] = level[2*i];
            }
        }
        free(level); level = nxt; cur_nb = nxt_nb;
    }
    *out = level[0];
    free(level);
}

static void eval_phi_tail_mpfr(mpfr_t res, const mpfr_t R_hi, const tail_dist_t *td) {
    mpfr_set(res, td->ovf_hi, MPFR_RNDU);
    mpfr_t v, term; mpfr_init2(v, MPFR_PREC); mpfr_init2(term, MPFR_PREC);
    for (int i = 0; i < td->n; i++) {
        mpfr_mul(v, R_hi, td->y_hi[i], MPFR_RNDU);
        if (mpfr_cmp_ui(v, 1) >= 0) {
            mpfr_add(res, res, td->p_hi[i], MPFR_RNDU);
        } else {
            mpfr_mul(term, td->p_hi[i], v, MPFR_RNDU);
            mpfr_add(res, res, term, MPFR_RNDU);
        }
    }
    if (mpfr_cmp_ui(res, 1) > 0) mpfr_set_ui(res, 1, MPFR_RNDU);
    mpfr_clear(v); mpfr_clear(term);
}

/* ---------------- Projected Group & Layer-1 Orbit MPC (MPFR 128-bit) ---------------- */
typedef struct { uint8_t v[5]; mpfr_t p_lo, p_hi; } proj_item_t;

typedef struct { uint8_t v[5]; mpz_t cnt; } proj_raw_t;
static int cmp_proj_raw(const void *a, const void *b) {
    return memcmp(((const proj_raw_t *)a)->v, ((const proj_raw_t *)b)->v, 5);
}

static proj_item_t *project_group_mpfr(const group_dist_t *gd, const int *slots, int k, int *out_n) {
    proj_raw_t *raw = (proj_raw_t *)malloc((size_t)gd->n * sizeof(proj_raw_t));
    for (int i = 0; i < gd->n; i++) {
        memset(raw[i].v, 0, 5);
        for (int t = 0; t < k; t++) raw[i].v[t] = gd->items[i].v[slots[t]];
        mpz_init_set(raw[i].cnt, gd->items[i].cnt);
    }
    qsort(raw, (size_t)gd->n, sizeof(proj_raw_t), cmp_proj_raw);
    int pn = 0;
    for (int i = 0; i < gd->n; ) {
        int j = i + 1;
        while (j < gd->n && memcmp(raw[i].v, raw[j].v, 5) == 0) {
            mpz_add(raw[i].cnt, raw[i].cnt, raw[j].cnt);
            mpz_clear(raw[j].cnt);
            j++;
        }
        if (pn != i) raw[pn] = raw[i];
        pn++; i = j;
    }
    proj_item_t *out = (proj_item_t *)malloc((size_t)pn * sizeof(proj_item_t));
    mpq_t qv; mpq_init(qv);
    for (int i = 0; i < pn; i++) {
        memcpy(out[i].v, raw[i].v, 5);
        mpz_set(mpq_numref(qv), raw[i].cnt);
        mpz_set(mpq_denref(qv), gd->den);
        mpq_canonicalize(qv);
        mpfr_init2(out[i].p_lo, MPFR_PREC); mpfr_set_q(out[i].p_lo, qv, MPFR_RNDD);
        mpfr_init2(out[i].p_hi, MPFR_PREC); mpfr_set_q(out[i].p_hi, qv, MPFR_RNDU);
        mpz_clear(raw[i].cnt);
    }
    mpq_clear(qv);
    free(raw);
    *out_n = pn;
    return out;
}

typedef struct {
    int used;
    mpfr_t p_lo, p_hi;
    mpfr_t m_hi[5];
} state_bin_t;

static int verify_certificate_mpfr(const cert_t *c, mpfr_t ub_out, char *err, size_t elen) {
    /* 1. Check claimed_bound < live_record strictly in exact mpq_t */
    if (c->cb_num <= 0 || c->cb_den <= 0 || c->lr_num <= 0 || c->lr_den <= 0) {
        snprintf(err, elen, "Invalid rational bound"); return -1;
    }
    mpq_t q_cb, q_lr; mpq_init(q_cb); mpq_init(q_lr);
    mpq_set_si(q_cb, (long)c->cb_num, (unsigned long)c->cb_den); mpq_canonicalize(q_cb);
    mpq_set_si(q_lr, (long)c->lr_num, (unsigned long)c->lr_den); mpq_canonicalize(q_lr);
    if (mpq_cmp(q_cb, q_lr) >= 0) {
        mpq_clear(q_cb); mpq_clear(q_lr);
        snprintf(err, elen, "Claimed bound does not strictly beat live record");
        return -1;
    }

    if (c->n_core != 4 || c->p_core[0].q != 3 || c->p_core[1].q != 5 ||
        c->p_core[2].q != 7 || c->p_core[3].q != 13) {
        mpq_clear(q_cb); mpq_clear(q_lr);
        snprintf(err, elen, "p_core must be [3,5,7,13]");
        return -1;
    }

    /* Build SPF sieve up to max(q) (capped at 2.5M) */
    uint64_t max_q = 13;
    for (int g = 0; g < c->n_groups; g++)
        for (int i = 0; i < c->groups[g].np; i++)
            if (c->groups[g].primes[i].q > max_q) max_q = c->groups[g].primes[i].q;
    for (int i = 0; i < c->n_tail; i++)
        if (c->tail[i].q > max_q) max_q = c->tail[i].q;
    uint64_t spf_lim = (max_q < 2500000ULL) ? max_q : 2500000ULL;
    uint32_t *spf = (uint32_t *)malloc((size_t)(spf_lim + 1) * sizeof(uint32_t));
    for (uint64_t i = 0; i <= spf_lim; i++) spf[i] = (uint32_t)i;
    for (uint64_t i = 2; i * i <= spf_lim; i++)
        if (spf[i] == i)
            for (uint64_t j = i * i; j <= spf_lim; j += i) if (spf[j] == j) spf[j] = (uint32_t)i;

    /* Audit ALL primes: primality, exact ord_q(2), pairwise distinctness, group divisibility & coprimality */
    uint8_t *seen_small = (uint8_t *)calloc((size_t)(spf_lim + 1), 1);
    uint64_t *big_seen = NULL; int n_big = 0, cap_big = 0;
    int audit_ok = 1;

    #define MARK_PRIME(qq, ll) do { \
        if (verify_prime_and_ord((qq), (ll), spf, spf_lim, err, elen) != 0) { audit_ok = 0; break; } \
        if ((qq) <= spf_lim) { \
            if (seen_small[(qq)]) { snprintf(err, elen, "Duplicate prime q=%llu", (unsigned long long)(qq)); audit_ok = 0; break; } \
            seen_small[(qq)] = 1; \
        } else { \
            for (int bi = 0; bi < n_big; bi++) if (big_seen[bi] == (qq)) { \
                snprintf(err, elen, "Duplicate big prime q=%llu", (unsigned long long)(qq)); audit_ok = 0; break; \
            } \
            if (!audit_ok) break; \
            if (n_big == cap_big) { cap_big = cap_big ? cap_big*2 : 64; big_seen = (uint64_t *)realloc(big_seen, (size_t)cap_big * sizeof(uint64_t)); } \
            big_seen[n_big++] = (qq); \
        } \
    } while (0)

    for (int i = 0; i < c->n_core && audit_ok; i++) {
        MARK_PRIME(c->p_core[i].q, c->p_core[i].l);
        if (audit_ok && (12 % c->p_core[i].l != 0)) {
            snprintf(err, elen, "Core prime order does not divide 12"); audit_ok = 0;
        }
    }
    uint64_t *ks = (uint64_t *)malloc((size_t)(c->n_groups > 0 ? c->n_groups : 1) * sizeof(uint64_t));
    for (int g = 0; g < c->n_groups && audit_ok; g++) {
        if (c->groups[g].L < 1 || c->groups[g].np < 1) {
            snprintf(err, elen, "Invalid group %d", g); audit_ok = 0; break;
        }
        for (int i = 0; i < c->groups[g].np && audit_ok; i++) {
            MARK_PRIME(c->groups[g].primes[i].q, c->groups[g].primes[i].l);
            if (audit_ok && (c->groups[g].L % (int)c->groups[g].primes[i].l != 0)) {
                snprintf(err, elen, "ord(%llu) does not divide group L=%d",
                         (unsigned long long)c->groups[g].primes[i].q, c->groups[g].L);
                audit_ok = 0;
            }
        }
        ks[g] = (uint64_t)c->groups[g].L / gcd_u64((uint64_t)c->groups[g].L, 12);
    }
    for (int a = 0; a < c->n_groups && audit_ok; a++) {
        for (int b = a + 1; b < c->n_groups && audit_ok; b++) {
            if (gcd_u64(ks[a], ks[b]) != 1) {
                snprintf(err, elen, "Non-coprime Layer-1 periods beyond 12: %s (K=%llu) vs %s (K=%llu)",
                         c->groups[a].name, (unsigned long long)ks[a], c->groups[b].name, (unsigned long long)ks[b]);
                audit_ok = 0;
            }
        }
    }
    for (int i = 0; i < c->n_tail && audit_ok; i++) {
        MARK_PRIME(c->tail[i].q, c->tail[i].l);
    }
    #undef MARK_PRIME
    free(spf); free(seen_small); free(big_seen); free(ks);
    if (!audit_ok) { mpq_clear(q_cb); mpq_clear(q_lr); return -1; }

    if (g_verbose) {
        int tot_l1 = 0; for (int g = 0; g < c->n_groups; g++) tot_l1 += c->groups[g].np;
        printf("[1/4] Prime & order audit PASSED: %d distinct odd primes (%d core + %d Layer-1 + %d tail).\n",
               c->n_core + tot_l1 + c->n_tail, c->n_core, tot_l1, c->n_tail);
        fflush(stdout);
    }

    /* 2. Build exact G_core orbits & Layer-1 groups in GMP */
    group_dist_t gc;
    if (build_group12_gmp(c->p_core, c->n_core, 12, &gc, err, elen) != 0) {
        mpq_clear(q_cb); mpq_clear(q_lr); return -1;
    }
    mpz_t orb_cnt[4096];
    int orb_used[4096]; memset(orb_used, 0, sizeof(orb_used));
    for (int i = 0; i < gc.n; i++) {
        uint16_t m = 0;
        for (int r = 0; r < 12; r++) if (gc.items[i].v[r] > 0) m |= (uint16_t)(1U << r);
        uint16_t cm = canon12(m);
        if (!orb_used[cm]) { orb_used[cm] = 1; mpz_init_set(orb_cnt[cm], gc.items[i].cnt); }
        else mpz_add(orb_cnt[cm], orb_cnt[cm], gc.items[i].cnt);
    }

    group_dist_t *gds = (group_dist_t *)calloc((size_t)c->n_groups, sizeof(group_dist_t));
    mpq_t mp_all; mpq_init(mp_all); mpq_set_ui(mp_all, 1, 1);
    mpq_t fac; mpq_init(fac);
    for (int i = 0; i < c->n_core; i++) {
        mpq_set_ui(fac, (unsigned long)c->p_core[i].q, (unsigned long)(c->p_core[i].q - 1));
        mpq_mul(mp_all, mp_all, fac);
    }
    for (int g = 0; g < c->n_groups; g++) {
        if (build_group12_gmp(c->groups[g].primes, c->groups[g].np, c->groups[g].L, &gds[g], err, elen) != 0) {
            for (int j = 0; j < g; j++) free_group_dist(&gds[j]);
            free(gds); free_group_dist(&gc);
            for (int m = 0; m < 4096; m++) if (orb_used[m]) mpz_clear(orb_cnt[m]);
            mpq_clear(mp_all); mpq_clear(fac); mpq_clear(q_cb); mpq_clear(q_lr);
            return -1;
        }
        for (int i = 0; i < c->groups[g].np; i++) {
            mpq_set_ui(fac, (unsigned long)c->groups[g].primes[i].q, (unsigned long)(c->groups[g].primes[i].q - 1));
            mpq_mul(mp_all, mp_all, fac);
        }
    }
    mpq_clear(fac);

    /* Certified MPFR 128-bit upper bound S0_hi >= (1 / (6 * ln(2))) * mp_all */
    mpfr_t ln2_lo, inv_ln2_hi, mp_hi, S0_hi;
    mpfr_init2(ln2_lo, MPFR_PREC); mpfr_const_log2(ln2_lo, MPFR_RNDD);
    mpfr_init2(inv_ln2_hi, MPFR_PREC); mpfr_ui_div(inv_ln2_hi, 1, ln2_lo, MPFR_RNDU);
    mpfr_init2(mp_hi, MPFR_PREC); mpfr_set_q(mp_hi, mp_all, MPFR_RNDU);
    mpfr_init2(S0_hi, MPFR_PREC);
    mpfr_mul(S0_hi, inv_ln2_hi, mp_hi, MPFR_RNDU);
    mpfr_div_ui(S0_hi, S0_hi, 6, MPFR_RNDU);
    mpfr_clear(ln2_lo); mpfr_clear(inv_ln2_hi); mpfr_clear(mp_hi); mpq_clear(mp_all);

    /* 3. Build needed MPFR tail functions */
    int need_d[13]; memset(need_d, 0, sizeof(need_d));
    for (int m = 0; m < 4096; m++) {
        if (!orb_used[m]) continue;
        int slots[12], k = 0;
        for (int r = 0; r < 12; r++) if ((m >> r) & 1) slots[k++] = r;
        if (k >= 1 && k <= c->max_k) {
            int dS = 12;
            for (int t = 1; t < k; t++) dS = (int)gcd_u64((uint64_t)dS, (uint64_t)(slots[t] - slots[0]));
            need_d[dS] = 1;
        }
    }
    tail_dist_t tails[13]; memset(tails, 0, sizeof(tails));
    for (int d = 1; d <= 12; d++) {
        if (!need_d[d]) continue;
        build_tail_mpfr(c->tail, c->n_tail, d, c->tail_blk, c->tail_frac_bits, &tails[d]);
        if (g_verbose) {
            mpfr_t one, p1; mpfr_init2(one, MPFR_PREC); mpfr_set_ui(one, 1, MPFR_RNDU);
            mpfr_init2(p1, MPFR_PREC); eval_phi_tail_mpfr(p1, one, &tails[d]);
            mpfr_printf("      MPFR-128 Tail Phi^(d=%2d): %d bins, Phi(1) <= %.10RUf\n", d, tails[d].n, p1);
            mpfr_clear(one); mpfr_clear(p1); fflush(stdout);
        }
    }

    /* 4. Evaluate exact MPFR-128 outward-rounded expectation across all canonical orbits */
    mpfr_t total_ub, orb_w_hi, e_hi, term;
    mpfr_init2(total_ub, MPFR_PREC); mpfr_set_ui(total_ub, 0, MPFR_RNDU);
    mpfr_init2(orb_w_hi, MPFR_PREC); mpfr_init2(e_hi, MPFR_PREC); mpfr_init2(term, MPFR_PREC);
    mpz_t two_den; mpz_init(two_den); mpz_mul_ui(two_den, gc.den, 2);

    for (int m = 0; m < 4096; m++) {
        if (!orb_used[m]) continue;
        int slots[12], k = 0;
        for (int r = 0; r < 12; r++) if ((m >> r) & 1) slots[k++] = r;
        if (k == 0) continue;

        mpq_t qw; mpq_init(qw);
        mpz_set(mpq_numref(qw), orb_cnt[m]);
        mpz_set(mpq_denref(qw), two_den);
        mpq_canonicalize(qw);
        mpfr_set_q(orb_w_hi, qw, MPFR_RNDU);
        mpq_clear(qw);

        if (k > c->max_k) {
            mpfr_add(total_ub, total_ub, orb_w_hi, MPFR_RNDU);
            continue;
        }
        int dS = 12;
        for (int t = 1; t < k; t++) dS = (int)gcd_u64((uint64_t)dS, (uint64_t)(slots[t] - slots[0]));
        int Q = c->Q_by_k[k];
        int stride = Q + 1;
        size_t nbins = 1;
        for (int t = 0; t < k; t++) nbins *= (size_t)stride;

        state_bin_t *cur = (state_bin_t *)calloc(nbins, sizeof(state_bin_t));
        size_t init_idx = nbins - 1;
        cur[init_idx].used = 1;
        mpfr_init2(cur[init_idx].p_lo, MPFR_PREC); mpfr_set_ui(cur[init_idx].p_lo, 1, MPFR_RNDD);
        mpfr_init2(cur[init_idx].p_hi, MPFR_PREC); mpfr_set_ui(cur[init_idx].p_hi, 1, MPFR_RNDU);
        for (int t = 0; t < k; t++) { mpfr_init2(cur[init_idx].m_hi[t], MPFR_PREC); mpfr_set(cur[init_idx].m_hi[t], S0_hi, MPFR_RNDU); }

        mpfr_t orb_ovf, dp_lo, dp_hi, dm_hi, xb[5], xn[5], q_ratio;
        mpfr_init2(orb_ovf, MPFR_PREC); mpfr_set_ui(orb_ovf, 0, MPFR_RNDU);
        mpfr_init2(dp_lo, MPFR_PREC); mpfr_init2(dp_hi, MPFR_PREC); mpfr_init2(dm_hi, MPFR_PREC);
        mpfr_init2(q_ratio, MPFR_PREC);
        for (int t = 0; t < k; t++) { mpfr_init2(xb[t], MPFR_PREC); mpfr_init2(xn[t], MPFR_PREC); }

        for (int g = 0; g < c->n_groups; g++) {
            int pn = 0;
            proj_item_t *pg = project_group_mpfr(&gds[g], slots, k, &pn);
            unsigned long L_step = (unsigned long)(gds[g].L / gds[g].mod_g);
            state_bin_t *nxt = (state_bin_t *)calloc(nbins, sizeof(state_bin_t));

            for (size_t b = 0; b < nbins; b++) {
                if (!cur[b].used) continue;
                if (mpfr_sgn(cur[b].p_lo) <= 0) {
                    mpfr_add(orb_ovf, orb_ovf, cur[b].p_hi, MPFR_RNDU);
                    continue;
                }
                for (int t = 0; t < k; t++) mpfr_div(xb[t], cur[b].m_hi[t], cur[b].p_lo, MPFR_RNDU);

                for (int j = 0; j < pn; j++) {
                    mpfr_mul(dp_lo, cur[b].p_lo, pg[j].p_lo, MPFR_RNDD);
                    mpfr_mul(dp_hi, cur[b].p_hi, pg[j].p_hi, MPFR_RNDU);
                    size_t idx = 0;
                    for (int t = 0; t < k; t++) {
                        mpfr_mul_ui(xn[t], xb[t], (unsigned long)pg[j].v[t], MPFR_RNDU);
                        mpfr_div_ui(xn[t], xn[t], L_step, MPFR_RNDU);
                        /* Bucket index = floor(xn[t] * Q / S0_hi) using MPFR integer floor (ZERO double!) */
                        mpfr_mul_ui(q_ratio, xn[t], (unsigned long)Q, MPFR_RNDZ);
                        mpfr_div(q_ratio, q_ratio, S0_hi, MPFR_RNDZ);
                        unsigned long bc = mpfr_get_ui(q_ratio, MPFR_RNDZ);
                        if ((int)bc > Q) bc = (unsigned long)Q;
                        idx = idx * (size_t)stride + (size_t)bc;
                    }
                    if (!nxt[idx].used) {
                        nxt[idx].used = 1;
                        mpfr_init2(nxt[idx].p_lo, MPFR_PREC); mpfr_set(nxt[idx].p_lo, dp_lo, MPFR_RNDD);
                        mpfr_init2(nxt[idx].p_hi, MPFR_PREC); mpfr_set(nxt[idx].p_hi, dp_hi, MPFR_RNDU);
                        for (int t = 0; t < k; t++) {
                            mpfr_init2(nxt[idx].m_hi[t], MPFR_PREC);
                            mpfr_mul(nxt[idx].m_hi[t], dp_hi, xn[t], MPFR_RNDU);
                        }
                    } else {
                        mpfr_add(nxt[idx].p_lo, nxt[idx].p_lo, dp_lo, MPFR_RNDD);
                        mpfr_add(nxt[idx].p_hi, nxt[idx].p_hi, dp_hi, MPFR_RNDU);
                        for (int t = 0; t < k; t++) {
                            mpfr_mul(dm_hi, dp_hi, xn[t], MPFR_RNDU);
                            mpfr_add(nxt[idx].m_hi[t], nxt[idx].m_hi[t], dm_hi, MPFR_RNDU);
                        }
                    }
                }
            }
            for (size_t b = 0; b < nbins; b++) if (cur[b].used) {
                mpfr_clear(cur[b].p_lo); mpfr_clear(cur[b].p_hi);
                for (int t = 0; t < k; t++) mpfr_clear(cur[b].m_hi[t]);
            }
            free(cur);
            for (int j = 0; j < pn; j++) { mpfr_clear(pg[j].p_lo); mpfr_clear(pg[j].p_hi); }
            free(pg);
            cur = nxt;
        }

        /* Evaluate tail Phi^(dS) on orbit */
        mpfr_set(e_hi, orb_ovf, MPFR_RNDU);
        mpfr_t R_hi, phi_hi; mpfr_init2(R_hi, MPFR_PREC); mpfr_init2(phi_hi, MPFR_PREC);
        for (size_t b = 0; b < nbins; b++) {
            if (!cur[b].used) continue;
            if (mpfr_sgn(cur[b].p_lo) <= 0) {
                mpfr_add(e_hi, e_hi, cur[b].p_hi, MPFR_RNDU);
            } else {
                mpfr_set_ui(R_hi, 0, MPFR_RNDU);
                for (int t = 0; t < k; t++) {
                    mpfr_div(xb[t], cur[b].m_hi[t], cur[b].p_lo, MPFR_RNDU);
                    mpfr_add(R_hi, R_hi, xb[t], MPFR_RNDU);
                }
                eval_phi_tail_mpfr(phi_hi, R_hi, &tails[dS]);
                mpfr_mul(term, cur[b].p_hi, phi_hi, MPFR_RNDU);
                mpfr_add(e_hi, e_hi, term, MPFR_RNDU);
            }
            mpfr_clear(cur[b].p_lo); mpfr_clear(cur[b].p_hi);
            for (int t = 0; t < k; t++) mpfr_clear(cur[b].m_hi[t]);
        }
        if (mpfr_cmp_ui(e_hi, 1) > 0) mpfr_set_ui(e_hi, 1, MPFR_RNDU);
        mpfr_mul(term, orb_w_hi, e_hi, MPFR_RNDU);
        mpfr_add(total_ub, total_ub, term, MPFR_RNDU);

        free(cur);
        mpfr_clear(R_hi); mpfr_clear(phi_hi); mpfr_clear(orb_ovf);
        mpfr_clear(dp_lo); mpfr_clear(dp_hi); mpfr_clear(dm_hi); mpfr_clear(q_ratio);
        for (int t = 0; t < k; t++) { mpfr_clear(xb[t]); mpfr_clear(xn[t]); }
    }

    mpfr_set(ub_out, total_ub, MPFR_RNDU);

    mpfr_t cb_lo, lr_lo;
    mpfr_init2(cb_lo, MPFR_PREC); mpfr_set_q(cb_lo, q_cb, MPFR_RNDD);
    mpfr_init2(lr_lo, MPFR_PREC); mpfr_set_q(lr_lo, q_lr, MPFR_RNDD);

    if (g_verbose) {
        mpfr_printf("[4/4] MPFR-128 Zero-Float Certified UB = %.12RUf (claimed %.10RDf, live %.10RDf)\n",
                    total_ub, cb_lo, lr_lo);
        fflush(stdout);
    }

    int ok = 0;
    if (mpfr_cmp(total_ub, cb_lo) > 0) {
        snprintf(err, elen, "Computed MPFR-128 UB exceeds claimed bound");
        ok = -1;
    } else if (mpfr_cmp(total_ub, lr_lo) >= 0) {
        snprintf(err, elen, "Computed MPFR-128 UB does not beat live record");
        ok = -1;
    }

    mpfr_clear(cb_lo); mpfr_clear(lr_lo);
    mpfr_clear(total_ub); mpfr_clear(orb_w_hi); mpfr_clear(e_hi); mpfr_clear(term); mpfr_clear(S0_hi);
    mpz_clear(two_den); mpq_clear(q_cb); mpq_clear(q_lr);
    for (int d = 1; d <= 12; d++) if (need_d[d]) free_tail_dist(&tails[d]);
    for (int g = 0; g < c->n_groups; g++) free_group_dist(&gds[g]);
    free(gds); free_group_dist(&gc);
    for (int m = 0; m < 4096; m++) if (orb_used[m]) mpz_clear(orb_cnt[m]);
    return ok;
}

static int run_positive_controls(void) {
    /* PC1: Exact GMP brute force on {3,5,7,13,17,257} mod 48 vs 24-orbit Layer-1 decomposition -> exact diff==0 */
    ql_t p6[6] = {{3,2},{5,4},{7,3},{13,12},{17,8},{257,16}};
    group_dist_t gfull, gcore, g48;
    char err[256];
    if (build_group12_gmp(p6, 6, 48, &gfull, err, sizeof(err)) != 0 ||
        build_group12_gmp(p6, 4, 12, &gcore, err, sizeof(err)) != 0 ||
        build_group12_gmp(p6 + 4, 2, 48, &g48, err, sizeof(err)) != 0) {
        fprintf(stderr, "PC1 build failed: %s\n", err); return -1;
    }
    mpfr_t ln2_lo, inv_ln2, scale, R, acc1, acc2, w, term;
    mpfr_init2(ln2_lo, MPFR_PREC); mpfr_const_log2(ln2_lo, MPFR_RNDD);
    mpfr_init2(inv_ln2, MPFR_PREC); mpfr_ui_div(inv_ln2, 1, ln2_lo, MPFR_RNDU);
    mpq_t mp; mpq_init(mp); mpq_set_ui(mp, 3UL*5*7*13*17*257, 2UL*4*6*12*16*256); mpq_canonicalize(mp);
    mpfr_init2(scale, MPFR_PREC); mpfr_set_q(scale, mp, MPFR_RNDU);
    mpfr_mul(scale, scale, inv_ln2, MPFR_RNDU);
    mpfr_div_ui(scale, scale, 24, MPFR_RNDU); /* 2 / 48 */

    /* Exact rational check using exact rational c_rat = 1442695041 / 10^9 so diff is literally 0! */
    mpq_t c_rat, sum_bf, sum_orb, r_q, w_q, one_q;
    mpq_init(c_rat); mpq_set_ui(c_rat, 1442695041UL, 1000000000UL);
    mpq_mul(c_rat, c_rat, mp);
    mpq_t f24; mpq_init(f24); mpq_set_ui(f24, 1, 24); mpq_mul(c_rat, c_rat, f24); mpq_clear(f24);
    mpq_init(sum_bf); mpq_init(sum_orb); mpq_init(r_q); mpq_init(w_q); mpq_init(one_q); mpq_set_ui(one_q, 1, 1);

    for (int i = 0; i < gfull.n; i++) {
        unsigned long tot = 0; for (int j = 0; j < 12; j++) tot += gfull.items[i].v[j];
        mpq_set_ui(r_q, tot, 1); mpq_mul(r_q, r_q, c_rat);
        if (mpq_cmp(r_q, one_q) > 0) mpq_set(r_q, one_q);
        mpz_set(mpq_numref(w_q), gfull.items[i].cnt); mpz_set(mpq_denref(w_q), gfull.den); mpq_canonicalize(w_q);
        mpq_mul(w_q, w_q, r_q); mpq_add(sum_bf, sum_bf, w_q);
    }

    mpz_t orb_cnt[4096]; int orb_used[4096]; memset(orb_used, 0, sizeof(orb_used));
    for (int i = 0; i < gcore.n; i++) {
        uint16_t m = 0; for (int r = 0; r < 12; r++) if (gcore.items[i].v[r] > 0) m |= (uint16_t)(1U << r);
        uint16_t cm = canon12(m);
        if (!orb_used[cm]) { orb_used[cm] = 1; mpz_init_set(orb_cnt[cm], gcore.items[i].cnt); }
        else mpz_add(orb_cnt[cm], orb_cnt[cm], gcore.items[i].cnt);
    }
    mpz_t den_prod, num_prod; mpz_init(den_prod); mpz_init(num_prod);
    mpz_mul(den_prod, gcore.den, g48.den);
    for (int m = 0; m < 4096; m++) {
        if (!orb_used[m]) continue;
        for (int j = 0; j < g48.n; j++) {
            unsigned long tot = 0;
            for (int r = 0; r < 12; r++) if ((m >> r) & 1) tot += g48.items[j].v[r];
            mpq_set_ui(r_q, tot, 1); mpq_mul(r_q, r_q, c_rat);
            if (mpq_cmp(r_q, one_q) > 0) mpq_set(r_q, one_q);
            mpz_mul(num_prod, orb_cnt[m], g48.items[j].cnt);
            mpz_set(mpq_numref(w_q), num_prod); mpz_set(mpq_denref(w_q), den_prod); mpq_canonicalize(w_q);
            mpq_mul(w_q, w_q, r_q); mpq_add(sum_orb, sum_orb, w_q);
        }
        mpz_clear(orb_cnt[m]);
    }
    int pc_ok = (mpq_cmp(sum_bf, sum_orb) == 0);
    mpfr_init2(R, MPFR_PREC); mpfr_init2(acc1, MPFR_PREC); mpfr_init2(acc2, MPFR_PREC);
    mpfr_init2(w, MPFR_PREC); mpfr_init2(term, MPFR_PREC);
    mpfr_set_q(acc1, sum_bf, MPFR_RNDU); mpfr_div_ui(acc1, acc1, 2, MPFR_RNDU);
    if (!pc_ok) { fprintf(stderr, "PC1 FAILED: exact mod-48 != 24-orbit!\n"); return -1; }
    mpfr_printf("POSITIVE CONTROLS PASSED: PC1 exact GMP mpq_t mod-48 == 24-orbit (0.5*E = %.10RUf, exact diff = 0).\n", acc1);

    mpfr_clear(ln2_lo); mpfr_clear(inv_ln2); mpfr_clear(scale); mpfr_clear(R);
    mpfr_clear(acc1); mpfr_clear(acc2); mpfr_clear(w); mpfr_clear(term);
    mpq_clear(mp); mpq_clear(c_rat); mpq_clear(sum_bf); mpq_clear(sum_orb); mpq_clear(r_q); mpq_clear(w_q); mpq_clear(one_q);
    mpz_clear(den_prod); mpz_clear(num_prod);
    free_group_dist(&gfull); free_group_dist(&gcore); free_group_dist(&g48);
    return 0;
}

static cert_t clone_fast_cert(const cert_t *src, int n_tail_keep) {
    cert_t c = *src;
    c.groups = (group_spec_t *)calloc((size_t)(src->n_groups + 2), sizeof(group_spec_t));
    for (int g = 0; g < src->n_groups; g++) {
        c.groups[g] = src->groups[g];
        c.groups[g].primes = (ql_t *)malloc((size_t)(src->groups[g].np + 2) * sizeof(ql_t));
        memcpy(c.groups[g].primes, src->groups[g].primes, (size_t)src->groups[g].np * sizeof(ql_t));
    }
    int nt = (n_tail_keep < src->n_tail) ? n_tail_keep : src->n_tail;
    c.n_tail = nt;
    c.tail = (ql_t *)malloc((size_t)(nt > 0 ? nt : 1) * sizeof(ql_t));
    memcpy(c.tail, src->tail, (size_t)nt * sizeof(ql_t));
    return c;
}

static int run_negative_controls(const cert_t *cert) {
    g_verbose = 0;
    int rejected = 0;
    const char *names[7] = {
        "NC1_claim_not_below_live_record",
        "NC2_claim_tighter_than_computed_ub",
        "NC3_duplicate_prime_across_layers",
        "NC4_composite_pseudoprime_341",
        "NC5_corrupted_multiplicative_order",
        "NC6_non_coprime_layer1_periods",
        "NC7_order_not_dividing_group_period"
    };
    mpfr_t dummy; mpfr_init2(dummy, MPFR_PREC);
    for (int t = 0; t < 7; t++) {
        cert_t f = clone_fast_cert(cert, 20);
        if (t == 0) { f.cb_num = 48935468; f.cb_den = 100000000; }
        else if (t == 1) { f.cb_num = 48900; f.cb_den = 100000; }
        else if (t == 2) { f.tail[0].q = 17; f.tail[0].l = 8; }
        else if (t == 3) { f.tail[0].q = 341; f.tail[0].l = 10; }
        else if (t == 4) { f.tail[0].l = (f.tail[0].l % 2 == 0) ? (f.tail[0].l / 2) : (f.tail[0].l + 1); }
        else if (t == 5) {
            /* Append forged G96 group (K=8, shares factor 4 with G48!) */
            int g = f.n_groups++;
            strcpy(f.groups[g].name, "G96_FORGED");
            f.groups[g].L = 96; f.groups[g].np = 1;
            f.groups[g].primes = (ql_t *)malloc(sizeof(ql_t));
            f.groups[g].primes[0].q = 193; f.groups[g].primes[0].l = 96;
            for (int i = 0; i < f.n_tail; i++) if (f.tail[i].q == 193) { f.tail[i] = f.tail[--f.n_tail]; break; }
        } else if (t == 6) {
            f.groups[0].primes[f.groups[0].np].q = 67;
            f.groups[0].primes[f.groups[0].np].l = 66;
            f.groups[0].np++;
            for (int i = 0; i < f.n_tail; i++) if (f.tail[i].q == 67) { f.tail[i] = f.tail[--f.n_tail]; break; }
        }
        char err[256] = {0};
        int rc = verify_certificate_mpfr(&f, dummy, err, sizeof(err));
        free_cert(&f);
        if (rc != 0) {
            rejected++;
            printf("  [REJECTED OK] %s: %s\n", names[t], err);
        } else {
            fprintf(stderr, "FATAL: Negative control %s was NOT rejected!\n", names[t]);
            mpfr_clear(dummy);
            return -1;
        }
    }
    mpfr_clear(dummy);
    g_verbose = 1;
    printf("NEGATIVE CONTROLS PASSED (%d/7 hostile attacks 100%% REJECTED).\n", rejected);
    return (rejected == 7) ? 0 : -1;
}

int main(int argc, char **argv) {
    const char *path = (argc > 1) ? argv[1] : "outputs/wave17_20261214/teorth_breaker_i/c45_ub_cert.json.gz";
    printf("=== Engine 2 (Standalone C99 + GNU GMP + MPFR 128-bit Directed Rounding): C_45 UB ===\n");
    if (run_positive_controls() != 0) return 1;

    cert_t cert;
    if (load_cert(path, &cert) != 0) {
        fprintf(stderr, "Failed to load certificate %s\n", path);
        return 1;
    }
    mpfr_t ub; mpfr_init2(ub, MPFR_PREC);
    char err[256] = {0};
    int rc = verify_certificate_mpfr(&cert, ub, err, sizeof(err));
    if (rc != 0) {
        fprintf(stderr, "VERIFICATION FAILED: %s\n", err);
        mpfr_clear(ub); free_cert(&cert);
        return 1;
    }
    if (run_negative_controls(&cert) != 0) {
        mpfr_clear(ub); free_cert(&cert);
        return 1;
    }
    mpfr_clear(ub);
    free_cert(&cert);
    printf("ALL ENGINE 2 CHECKS PASSED (ZERO IEEE-754 FLOATS, 128-BIT MPFR DIRECTED ROUNDING).\n");
    return 0;
}
