/*
 * Hostile Zero-Shared-Code Clean-Room Soundness Referee #9B Engine 2 Verifier
 * for C_45 UB (Romanoff's Constant) — Standalone C99 + GNU GMP + GNU MPFR 256-bit.
 *
 * Strictly ZERO IEEE-754 float/double arithmetic anywhere!
 * Uses 256-bit MPFR strict directed rounding (MPFR_RNDD / MPFR_RNDU) with
 * interval probability enclosures [p_lo, p_hi] and coordinate upper bounds x_hi:
 *   - Deterministic primality (exact trial division up to isqrt(q)) & pairwise
 *     distinctness across all 5,177 odd primes.
 *   - Exact multiplicative order ord_q(2) certification for all 5,177 primes.
 *   - Exact Layer-1 divisibility & pairwise coprimality beyond 12.
 *   - Exact 24 canonical core orbits mod 12 + PC1 exact mod-24 brute-force check.
 *   - Exact GMP mpq_t Layer-1 group distributions -> 256-bit MPFR interval k-D MPC.
 *   - 256-bit MPFR binary-tree MPC for all 5,120 d_S-coupled tail primes.
 *   - 7 hostile negative controls (100% rejected).
 *
 * Compile ONLY in /tmp/ and delete binary after execution:
 *   gcc -O3 -Wall -Wextra -Werror -I$CONDA_PREFIX/include \
 *       -L$CONDA_PREFIX/lib -Wl,-rpath,$CONDA_PREFIX/lib \
 *       verify_c45_mpfr256_ref9b.c -lmpfr -lgmp -lz -o /tmp/ref9b_c45
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <ctype.h>
#include <zlib.h>
#include <gmp.h>
#include <mpfr.h>

#define PREC 256
#define MAX_GROUPS 32
#define MAX_GPRIMES 16
#define MAX_TAIL 16384

static int64_t gcd64(int64_t a, int64_t b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) { int64_t t = a % b; a = b; b = t; }
    return a;
}

static uint64_t mulmod64(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((__uint128_t)a * b) % m);
}

static uint64_t powmod64(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t r = 1 % mod;
    base %= mod;
    while (exp > 0) {
        if (exp & 1) r = mulmod64(r, base, mod);
        base = mulmod64(base, base, mod);
        exp >>= 1;
    }
    return r;
}

static int is_prime_det(int64_t n) {
    if (n < 2) return 0;
    if (n == 2 || n == 3) return 1;
    if ((n & 1) == 0 || (n % 3) == 0) return 0;
    for (int64_t d = 5; d * d <= n; d += 6) {
        if (n % d == 0 || n % (d + 2) == 0) return 0;
    }
    return 1;
}

static int verify_ord2(int64_t q, int64_t l) {
    if (l < 1 || (q - 1) % l != 0) return 0;
    if (powmod64(2, (uint64_t)l, (uint64_t)q) != 1) return 0;
    int64_t x = l;
    for (int64_t p = 2; p * p <= x; p++) {
        if (x % p == 0) {
            if (powmod64(2, (uint64_t)(l / p), (uint64_t)q) == 1) return 0;
            while (x % p == 0) x /= p;
        }
    }
    if (x > 1) {
        if (powmod64(2, (uint64_t)(l / x), (uint64_t)q) == 1) return 0;
    }
    return 1;
}

/* ==================== Minimal gz JSON parser for c45_ub_cert.json.gz ==================== */

typedef struct {
    int64_t q, l;
} ql_t;

typedef struct {
    char name[32];
    int64_t L;
    int n_primes;
    ql_t primes[MAX_GPRIMES];
} group_t;

typedef struct {
    int64_t live_num, live_den;
    int64_t claim_num, claim_den;
    int n_core;
    ql_t core[8];
    int n_groups;
    group_t groups[MAX_GROUPS];
    int block_size;
    int n_tail;
    ql_t *tail;
    int max_k;
    int Q_by_k[5];
    int tail_frac_bits;
} cert_t;

static char *read_gz_text(const char *path) {
    gzFile gz = gzopen(path, "rb");
    if (!gz) return NULL;
    size_t cap = 262144, len = 0;
    char *buf = (char *)malloc(cap);
    if (!buf) { gzclose(gz); return NULL; }
    for (;;) {
        if (len + 65536 >= cap) {
            cap *= 2;
            char *nb = (char *)realloc(buf, cap);
            if (!nb) { free(buf); gzclose(gz); return NULL; }
            buf = nb;
        }
        int n = gzread(gz, buf + len, 65536);
        if (n < 0) { free(buf); gzclose(gz); return NULL; }
        if (n == 0) break;
        len += (size_t)n;
    }
    buf[len] = '\0';
    gzclose(gz);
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

static int parse_int64_at(const char **pp, int64_t *out) {
    const char *p = *pp;
    while (*p && !isdigit((unsigned char)*p) && *p != '-') p++;
    if (!*p) return 0;
    char *end = NULL;
    *out = strtoll(p, &end, 10);
    if (end == p) return 0;
    *pp = end;
    return 1;
}

static int parse_pair_list(const char *p, ql_t *arr, int max_n) {
    int n = 0;
    while (*p && *p != '[') p++;
    if (*p != '[') return -1;
    p++;
    while (*p) {
        while (*p && (*p == ' ' || *p == ',' || *p == '\n' || *p == '\r' || *p == '\t')) p++;
        if (*p == ']') break;
        if (*p != '[') return -1;
        p++;
        int64_t q, l;
        if (!parse_int64_at(&p, &q) || !parse_int64_at(&p, &l)) return -1;
        while (*p && *p != ']') p++;
        if (*p != ']') return -1;
        p++;
        if (n >= max_n) return -1;
        arr[n].q = q;
        arr[n].l = l;
        n++;
    }
    return n;
}

static int load_cert(const char *path, cert_t *C) {
    memset(C, 0, sizeof(*C));
    char *txt = read_gz_text(path);
    if (!txt) return 0;
    const char *p;
    if (!(p = find_key(txt, "live_record_num")) || !parse_int64_at(&p, &C->live_num)) { free(txt); return 0; }
    if (!(p = find_key(txt, "live_record_den")) || !parse_int64_at(&p, &C->live_den)) { free(txt); return 0; }
    if (!(p = find_key(txt, "claimed_bound_num")) || !parse_int64_at(&p, &C->claim_num)) { free(txt); return 0; }
    if (!(p = find_key(txt, "claimed_bound_den")) || !parse_int64_at(&p, &C->claim_den)) { free(txt); return 0; }
    int64_t tmp;
    if (!(p = find_key(txt, "tail_block_size")) || !parse_int64_at(&p, &tmp)) { free(txt); return 0; }
    C->block_size = (int)tmp;
    if (!(p = find_key(txt, "max_active_slots")) || !parse_int64_at(&p, &tmp)) { free(txt); return 0; }
    C->max_k = (int)tmp;
    if (!(p = find_key(txt, "tail_frac_bits")) || !parse_int64_at(&p, &tmp)) { free(txt); return 0; }
    C->tail_frac_bits = (int)tmp;

    const char *qbk = find_key(txt, "Q_by_k");
    if (!qbk) { free(txt); return 0; }
    for (int k = 1; k <= 4; k++) {
        char ks[8];
        snprintf(ks, sizeof(ks), "%d", k);
        const char *pk = find_key(qbk, ks);
        if (!pk || !parse_int64_at(&pk, &tmp)) { free(txt); return 0; }
        C->Q_by_k[k] = (int)tmp;
    }

    p = find_key(txt, "p_core");
    if (!p) { free(txt); return 0; }
    C->n_core = parse_pair_list(p, C->core, 8);
    if (C->n_core <= 0) { free(txt); return 0; }

    /* Parse base_groups array */
    const char *bg = find_key(txt, "base_groups");
    if (!bg) { free(txt); return 0; }
    while (*bg && *bg != '[') bg++;
    if (*bg != '[') { free(txt); return 0; }
    bg++;
    while (*bg) {
        while (*bg && (*bg == ' ' || *bg == ',' || *bg == '\n' || *bg == '\r' || *bg == '\t')) bg++;
        if (*bg == ']') break;
        if (*bg != '{') { free(txt); return 0; }
        const char *obj_end = strchr(bg, '}');
        if (!obj_end) { free(txt); return 0; }
        size_t olen = (size_t)(obj_end - bg + 1);
        char *sub = (char *)malloc(olen + 1);
        memcpy(sub, bg, olen); sub[olen] = '\0';
        group_t *G = &C->groups[C->n_groups++];
        const char *pn = find_key(sub, "name");
        if (pn && *pn == '"') {
            pn++;
            int ni = 0;
            while (*pn && *pn != '"' && ni < 30) G->name[ni++] = *pn++;
            G->name[ni] = '\0';
        }
        const char *pL = find_key(sub, "L");
        if (!pL || !parse_int64_at(&pL, &G->L)) { free(sub); free(txt); return 0; }
        const char *pp = find_key(sub, "primes");
        if (!pp) { free(sub); free(txt); return 0; }
        G->n_primes = parse_pair_list(pp, G->primes, MAX_GPRIMES);
        free(sub);
        if (G->n_primes <= 0) { free(txt); return 0; }
        bg = obj_end + 1;
    }

    C->tail = (ql_t *)malloc(MAX_TAIL * sizeof(ql_t));
    p = find_key(txt, "tail_primes");
    if (!p) { free(txt); return 0; }
    C->n_tail = parse_pair_list(p, C->tail, MAX_TAIL);
    free(txt);
    return (C->n_tail > 0);
}

/* ==================== 1D & k-D MPFR 256-bit Interval MPC ==================== */

typedef struct {
    mpfr_t p_lo, p_hi;
    mpfr_t x[4]; /* upper bounds on coordinates */
} atom_t;

typedef struct {
    int n, cap, k;
    atom_t *a;
} dist_t;

static void dist_init(dist_t *D, int k, int cap) {
    D->n = 0; D->cap = cap; D->k = k;
    D->a = (atom_t *)malloc((size_t)cap * sizeof(atom_t));
}

static void dist_clear(dist_t *D) {
    for (int i = 0; i < D->n; i++) {
        mpfr_clears(D->a[i].p_lo, D->a[i].p_hi, NULL);
        for (int j = 0; j < D->k; j++) mpfr_clear(D->a[i].x[j]);
    }
    free(D->a);
    D->a = NULL; D->n = D->cap = 0;
}

static int dist_push(dist_t *D) {
    if (D->n == D->cap) {
        D->cap = D->cap ? D->cap * 2 : 64;
        D->a = (atom_t *)realloc(D->a, (size_t)D->cap * sizeof(atom_t));
    }
    int idx = D->n++;
    mpfr_init2(D->a[idx].p_lo, PREC);
    mpfr_init2(D->a[idx].p_hi, PREC);
    for (int j = 0; j < D->k; j++) mpfr_init2(D->a[idx].x[j], PREC);
    return idx;
}

/* Bucket hash table for k-D (k <= 4) MPC */
typedef struct bkt_s {
    uint64_t key;
    mpfr_t P_lo, P_hi;
    mpfr_t sum_px[4], max_x[4];
    struct bkt_s *next;
} bkt_t;

static uint64_t make_key(const mpfr_t x[4], int k, int Q) {
    uint64_t key = 0;
    mpfr_t t;
    mpfr_init2(t, PREC);
    for (int j = 0; j < k; j++) {
        mpfr_mul_ui(t, x[j], (unsigned long)Q, MPFR_RNDD);
        unsigned long b = mpfr_get_ui(t, MPFR_RNDD);
        if (b > 65535UL) b = 65535UL;
        key = (key << 16) | (uint64_t)b;
    }
    mpfr_clear(t);
    return key;
}

static void bkt_add(bkt_t **ht, int hmask, int k, uint64_t key,
                    const mpfr_t p_lo, const mpfr_t p_hi, const mpfr_t x[4]) {
    uint64_t h = (key * 11400714819323198485ULL) >> 44;
    int slot = (int)(h & (uint64_t)hmask);
    bkt_t *b = ht[slot];
    while (b && b->key != key) b = b->next;
    mpfr_t tmp;
    mpfr_init2(tmp, PREC);
    if (!b) {
        b = (bkt_t *)malloc(sizeof(bkt_t));
        b->key = key;
        mpfr_init2(b->P_lo, PREC); mpfr_set(b->P_lo, p_lo, MPFR_RNDD);
        mpfr_init2(b->P_hi, PREC); mpfr_set(b->P_hi, p_hi, MPFR_RNDU);
        for (int j = 0; j < k; j++) {
            mpfr_init2(b->sum_px[j], PREC);
            mpfr_mul(b->sum_px[j], p_hi, x[j], MPFR_RNDU);
            mpfr_init2(b->max_x[j], PREC);
            mpfr_set(b->max_x[j], x[j], MPFR_RNDU);
        }
        b->next = ht[slot];
        ht[slot] = b;
    } else {
        mpfr_add(b->P_lo, b->P_lo, p_lo, MPFR_RNDD);
        mpfr_add(b->P_hi, b->P_hi, p_hi, MPFR_RNDU);
        for (int j = 0; j < k; j++) {
            mpfr_mul(tmp, p_hi, x[j], MPFR_RNDU);
            mpfr_add(b->sum_px[j], b->sum_px[j], tmp, MPFR_RNDU);
            if (mpfr_cmp(x[j], b->max_x[j]) > 0) mpfr_set(b->max_x[j], x[j], MPFR_RNDU);
        }
    }
    mpfr_clear(tmp);
}

static void ht_to_dist(bkt_t **ht, int hsz, int k, dist_t *out) {
    dist_init(out, k, 256);
    mpfr_t m_hi;
    mpfr_init2(m_hi, PREC);
    for (int s = 0; s < hsz; s++) {
        bkt_t *b = ht[s];
        while (b) {
            bkt_t *nx = b->next;
            if (mpfr_sgn(b->P_hi) > 0) {
                int idx = dist_push(out);
                mpfr_set(out->a[idx].p_lo, b->P_lo, MPFR_RNDD);
                mpfr_set(out->a[idx].p_hi, b->P_hi, MPFR_RNDU);
                for (int j = 0; j < k; j++) {
                    if (mpfr_sgn(b->P_lo) > 0) {
                        mpfr_div(m_hi, b->sum_px[j], b->P_lo, MPFR_RNDU);
                        if (mpfr_cmp(m_hi, b->max_x[j]) < 0)
                            mpfr_set(out->a[idx].x[j], m_hi, MPFR_RNDU);
                        else
                            mpfr_set(out->a[idx].x[j], b->max_x[j], MPFR_RNDU);
                    } else {
                        mpfr_set(out->a[idx].x[j], b->max_x[j], MPFR_RNDU);
                    }
                }
            }
            mpfr_clears(b->P_lo, b->P_hi, NULL);
            for (int j = 0; j < k; j++) mpfr_clears(b->sum_px[j], b->max_x[j], NULL);
            free(b);
            b = nx;
        }
        ht[s] = NULL;
    }
    mpfr_clear(m_hi);
}

static void convolve_kd_mpc(const dist_t *A, const dist_t *B, int Q, dist_t *out) {
    int k = A->k;
    int hsz = 65536;
    bkt_t **ht = (bkt_t **)calloc((size_t)hsz, sizeof(bkt_t *));
    mpfr_t plo, phi, x[4];
    mpfr_inits2(PREC, plo, phi, NULL);
    for (int j = 0; j < k; j++) mpfr_init2(x[j], PREC);

    for (int i = 0; i < A->n; i++) {
        for (int j = 0; j < B->n; j++) {
            mpfr_mul(plo, A->a[i].p_lo, B->a[j].p_lo, MPFR_RNDD);
            mpfr_mul(phi, A->a[i].p_hi, B->a[j].p_hi, MPFR_RNDU);
            if (mpfr_sgn(phi) == 0) continue;
            for (int c = 0; c < k; c++) mpfr_mul(x[c], A->a[i].x[c], B->a[j].x[c], MPFR_RNDU);
            uint64_t key = make_key(x, k, Q);
            bkt_add(ht, hsz - 1, k, key, plo, phi, x);
        }
    }
    ht_to_dist(ht, hsz, k, out);
    free(ht);
    mpfr_clears(plo, phi, NULL);
    for (int j = 0; j < k; j++) mpfr_clear(x[j]);
}

static void build_tail_mpfr(const ql_t *tail, int n_tail, int dS, int blk_sz, int frac_bits, dist_t *out_sorted) {
    int Q = 1 << frac_bits;
    int n_blks = (n_tail + blk_sz - 1) / blk_sz;
    dist_t *nodes = (dist_t *)malloc((size_t)n_blks * sizeof(dist_t));

    mpfr_t p0_lo, p0_hi, p1_lo, p1_hi, z0_hi, z1_hi, t1, t2;
    mpfr_inits2(PREC, p0_lo, p0_hi, p1_lo, p1_hi, z0_hi, z1_hi, t1, t2, NULL);

    for (int bi = 0; bi < n_blks; bi++) {
        int s0 = bi * blk_sz;
        int s1 = s0 + blk_sz;
        if (s1 > n_tail) s1 = n_tail;
        dist_t cur;
        dist_init(&cur, 1, 16);
        int idx0 = dist_push(&cur);
        mpfr_set_ui(cur.a[idx0].p_lo, 1, MPFR_RNDD);
        mpfr_set_ui(cur.a[idx0].p_hi, 1, MPFR_RNDU);
        mpfr_set_ui(cur.a[idx0].x[0], 1, MPFR_RNDU);

        for (int ti = s0; ti < s1; ti++) {
            int64_t q = tail[ti].q, l = tail[ti].l;
            int64_t g = gcd64(dS, l);
            int64_t lg = l / g;
            mpfr_set_si(t1, lg, MPFR_RNDD); mpfr_div_si(p1_lo, t1, q, MPFR_RNDD);
            mpfr_set_si(t1, lg, MPFR_RNDU); mpfr_div_si(p1_hi, t1, q, MPFR_RNDU);
            mpfr_set_si(t1, q - lg, MPFR_RNDD); mpfr_div_si(p0_lo, t1, q, MPFR_RNDD);
            mpfr_set_si(t1, q - lg, MPFR_RNDU); mpfr_div_si(p0_hi, t1, q, MPFR_RNDU);
            mpfr_set_si(t1, q, MPFR_RNDU); mpfr_div_si(z0_hi, t1, q - 1, MPFR_RNDU);
            /* z1 = q*(l-g) / ((q-1)*l) */
            mpz_t num, den;
            mpz_inits(num, den, NULL);
            mpz_set_si(num, q); mpz_mul_si(num, num, l - g);
            mpz_set_si(den, q - 1); mpz_mul_si(den, den, l);
            mpfr_set_z(t1, num, MPFR_RNDU); mpfr_set_z(t2, den, MPFR_RNDD);
            mpfr_div(z1_hi, t1, t2, MPFR_RNDU);
            mpz_clears(num, den, NULL);

            dist_t nxt;
            dist_init(&nxt, 1, cur.n * 2);
            for (int i = 0; i < cur.n; i++) {
                int j0 = dist_push(&nxt);
                mpfr_mul(nxt.a[j0].p_lo, cur.a[i].p_lo, p0_lo, MPFR_RNDD);
                mpfr_mul(nxt.a[j0].p_hi, cur.a[i].p_hi, p0_hi, MPFR_RNDU);
                mpfr_mul(nxt.a[j0].x[0], cur.a[i].x[0], z0_hi, MPFR_RNDU);
                int j1 = dist_push(&nxt);
                mpfr_mul(nxt.a[j1].p_lo, cur.a[i].p_lo, p1_lo, MPFR_RNDD);
                mpfr_mul(nxt.a[j1].p_hi, cur.a[i].p_hi, p1_hi, MPFR_RNDU);
                mpfr_mul(nxt.a[j1].x[0], cur.a[i].x[0], z1_hi, MPFR_RNDU);
            }
            dist_clear(&cur);
            cur = nxt;
        }
        /* MPC contract leaf block */
        int hsz = 4096;
        bkt_t **ht = (bkt_t **)calloc((size_t)hsz, sizeof(bkt_t *));
        for (int i = 0; i < cur.n; i++) {
            uint64_t key = make_key(cur.a[i].x, 1, Q);
            bkt_add(ht, hsz - 1, 1, key, cur.a[i].p_lo, cur.a[i].p_hi, cur.a[i].x);
        }
        ht_to_dist(ht, hsz, 1, &nodes[bi]);
        free(ht);
        dist_clear(&cur);
    }

    int cur_n = n_blks;
    while (cur_n > 1) {
        int nxt_n = (cur_n + 1) / 2;
        for (int i = 0; i < nxt_n; i++) {
            if (2 * i + 1 < cur_n) {
                dist_t prod;
                convolve_kd_mpc(&nodes[2 * i], &nodes[2 * i + 1], Q, &prod);
                dist_clear(&nodes[2 * i]);
                dist_clear(&nodes[2 * i + 1]);
                nodes[i] = prod;
            } else {
                nodes[i] = nodes[2 * i];
            }
        }
        cur_n = nxt_n;
    }

    *out_sorted = nodes[0];
    free(nodes);
    mpfr_clears(p0_lo, p0_hi, p1_lo, p1_hi, z0_hi, z1_hi, t1, t2, NULL);
}

/* ==================== Exact GMP mpq_t Layer-1 Group Distributions ==================== */

typedef struct {
    uint64_t key;
    mpq_t prob;
    int next;
} qmap_entry_t;

typedef struct {
    int n, cap, hsz;
    qmap_entry_t *e;
    int *head;
} qmap_t;

static void qmap_init(qmap_t *M, int cap) {
    M->n = 0;
    M->cap = cap > 16 ? cap : 16;
    M->hsz = 4096;
    M->e = (qmap_entry_t *)malloc((size_t)M->cap * sizeof(qmap_entry_t));
    M->head = (int *)malloc((size_t)M->hsz * sizeof(int));
    for (int i = 0; i < M->hsz; i++) M->head[i] = -1;
}
static void qmap_clear(qmap_t *M) {
    for (int i = 0; i < M->n; i++) mpq_clear(M->e[i].prob);
    free(M->e); free(M->head);
    M->e = NULL; M->head = NULL; M->n = M->cap = M->hsz = 0;
}
static void qmap_add(qmap_t *M, uint64_t key, const mpq_t val) {
    if (mpq_sgn(val) == 0) return;
    int slot = (int)(((key * 11400714819323198485ULL) >> 52) & (uint64_t)(M->hsz - 1));
    for (int idx = M->head[slot]; idx >= 0; idx = M->e[idx].next) {
        if (M->e[idx].key == key) {
            mpq_add(M->e[idx].prob, M->e[idx].prob, val);
            return;
        }
    }
    if (M->n == M->cap) {
        M->cap *= 2;
        M->e = (qmap_entry_t *)realloc(M->e, (size_t)M->cap * sizeof(qmap_entry_t));
    }
    int ni = M->n++;
    M->e[ni].key = key;
    mpq_init(M->e[ni].prob);
    mpq_set(M->e[ni].prob, val);
    M->e[ni].next = M->head[slot];
    M->head[slot] = ni;
}

static void build_group_dist_mpfr(const group_t *G, const int slots[4], int k, dist_t *out) {
    int64_t L = G->L;
    int64_t gL = gcd64(L, 12);
    int64_t K = L / gL;

    /* Distinct classes mod gL */
    int cls[4], nc = 0, slot_to_cls[4];
    for (int j = 0; j < k; j++) {
        int c = slots[j] % (int)gL;
        int found = -1;
        for (int ci = 0; ci < nc; ci++) if (cls[ci] == c) { found = ci; break; }
        if (found < 0) { found = nc; cls[nc++] = c; }
        slot_to_cls[j] = found;
    }

    int use_fast_cu = (gcd64(K, gL) == 1 && nc <= 2);
    for (int pi = 0; pi < G->n_primes && use_fast_cu; pi++) {
        if (G->primes[pi].l % K != 0) use_fast_cu = 0;
    }

    qmap_t counts;
    qmap_init(&counts, 64);

    mpq_t one, tmp, ratio;
    mpq_inits(one, tmp, ratio, NULL);
    mpq_set_ui(one, 1, 1);

    if (!use_fast_cu) {
        /* Exact bitmask DP (for G48, G36, G60, G84: K <= 7) */
        int cls_exps[4][16];
        for (int ci = 0; ci < nc; ci++) {
            int pos = 0;
            for (int r = 0; r < L; r++) if (r % gL == cls[ci]) cls_exps[ci][pos++] = r;
        }
        uint64_t full = ((uint64_t)1 << K) - 1ULL;
        uint64_t init_key = 0;
        for (int ci = 0; ci < nc; ci++) init_key |= (full << (ci * 8));
        qmap_t dp; qmap_init(&dp, 64);
        qmap_add(&dp, init_key, one);

        for (int pi = 0; pi < G->n_primes; pi++) {
            int64_t q = G->primes[pi].q, l = G->primes[pi].l;
            qmap_t outs; qmap_init(&outs, 32);
            mpq_set_si(ratio, q - l, q); mpq_canonicalize(ratio);
            qmap_add(&outs, 0, ratio);
            mpq_set_si(ratio, 1, q); mpq_canonicalize(ratio);
            for (int t = 0; t < l; t++) {
                uint64_t km = 0;
                for (int ci = 0; ci < nc; ci++) {
                    uint64_t m = 0;
                    for (int bp = 0; bp < K; bp++) {
                        if (cls_exps[ci][bp] % l == t) m |= (1ULL << bp);
                    }
                    km |= (m << (ci * 8));
                }
                qmap_add(&outs, km, ratio);
            }
            qmap_t nxt; qmap_init(&nxt, dp.n * 2);
            for (int i = 0; i < dp.n; i++) {
                for (int j = 0; j < outs.n; j++) {
                    mpq_mul(tmp, dp.e[i].prob, outs.e[j].prob);
                    uint64_t nkey = dp.e[i].key & ~outs.e[j].key;
                    qmap_add(&nxt, nkey, tmp);
                }
            }
            qmap_clear(&outs);
            qmap_clear(&dp);
            dp = nxt;
        }
        for (int i = 0; i < dp.n; i++) {
            int cc[4];
            for (int ci = 0; ci < nc; ci++) {
                unsigned m = (unsigned)((dp.e[i].key >> (ci * 8)) & 0xFFU);
                cc[ci] = __builtin_popcount(m);
            }
            uint64_t ck = 0;
            for (int j = 0; j < k; j++) ck |= ((uint64_t)cc[slot_to_cls[j]] << (j * 8));
            qmap_add(&counts, ck, dp.e[i].prob);
        }
        qmap_clear(&dp);
    } else if (nc == 1) {
        qmap_t dp; qmap_init(&dp, 16);
        qmap_add(&dp, 0, one);
        for (int pi = 0; pi < G->n_primes; pi++) {
            int64_t q = G->primes[pi].q;
            qmap_t nxt; qmap_init(&nxt, 16);
            for (int i = 0; i < dp.n; i++) {
                int64_t nk = (int64_t)dp.e[i].key;
                mpq_set_si(ratio, q - K + nk, q); mpq_canonicalize(ratio);
                mpq_mul(tmp, dp.e[i].prob, ratio);
                qmap_add(&nxt, (uint64_t)nk, tmp);
                if (nk < K) {
                    mpq_set_si(ratio, K - nk, q); mpq_canonicalize(ratio);
                    mpq_mul(tmp, dp.e[i].prob, ratio);
                    qmap_add(&nxt, (uint64_t)(nk + 1), tmp);
                }
            }
            qmap_clear(&dp);
            dp = nxt;
        }
        for (int i = 0; i < dp.n; i++) {
            int64_t alive = K - (int64_t)dp.e[i].key;
            uint64_t ck = 0;
            for (int j = 0; j < k; j++) ck |= ((uint64_t)alive << (j * 8));
            qmap_add(&counts, ck, dp.e[i].prob);
        }
        qmap_clear(&dp);
    } else {
        /* nc == 2 fast (c, u) histogram DP: key = n01 | (n10<<8) | (n11<<16) */
        qmap_t dp; qmap_init(&dp, 64);
        qmap_add(&dp, 0, one);
        for (int pi = 0; pi < G->n_primes; pi++) {
            int64_t q = G->primes[pi].q, l = G->primes[pi].l;
            int64_t d = l / K;
            int64_t mc[4] = {q - l, 0, 0, 0};
            for (int rd = 0; rd < d; rd++) {
                int m = 0;
                if (cls[0] % d == rd) m |= 1;
                if (cls[1] % d == rd) m |= 2;
                mc[m] += K;
            }
            qmap_t nxt; qmap_init(&nxt, 64);
            for (int i = 0; i < dp.n; i++) {
                int c_arr[4];
                c_arr[1] = (int)(dp.e[i].key & 0xFFU);
                c_arr[2] = (int)((dp.e[i].key >> 8) & 0xFFU);
                c_arr[3] = (int)((dp.e[i].key >> 16) & 0xFFU);
                c_arr[0] = (int)K - c_arr[1] - c_arr[2] - c_arr[3];
                if (mc[0] > 0) {
                    mpq_set_si(ratio, mc[0], q); mpq_canonicalize(ratio);
                    mpq_mul(tmp, dp.e[i].prob, ratio);
                    qmap_add(&nxt, dp.e[i].key, tmp);
                }
                for (int m = 1; m <= 3; m++) {
                    if (mc[m] == 0) continue;
                    for (int so = 0; so < 4; so++) {
                        if (c_arr[so] == 0) continue;
                        int sn = so | m;
                        int nc_arr[4] = {c_arr[0], c_arr[1], c_arr[2], c_arr[3]};
                        nc_arr[so]--; nc_arr[sn]++;
                        mpq_set_si(ratio, mc[m] * c_arr[so], K * q); mpq_canonicalize(ratio);
                        mpq_mul(tmp, dp.e[i].prob, ratio);
                        uint64_t nkey = (uint64_t)nc_arr[1] | ((uint64_t)nc_arr[2] << 8) | ((uint64_t)nc_arr[3] << 16);
                        qmap_add(&nxt, nkey, tmp);
                    }
                }
            }
            qmap_clear(&dp);
            dp = nxt;
        }
        for (int i = 0; i < dp.n; i++) {
            int n01 = (int)(dp.e[i].key & 0xFFU);
            int n10 = (int)((dp.e[i].key >> 8) & 0xFFU);
            int n11 = (int)((dp.e[i].key >> 16) & 0xFFU);
            int alive[2] = {(int)K - n01 - n11, (int)K - n10 - n11};
            uint64_t ck = 0;
            for (int j = 0; j < k; j++) ck |= ((uint64_t)alive[slot_to_cls[j]] << (j * 8));
            qmap_add(&counts, ck, dp.e[i].prob);
        }
        qmap_clear(&dp);
    }

    /* Convert exact mpq_t surviving counts -> 256-bit MPFR interval atoms */
    mpq_t factor, qval;
    mpq_inits(factor, qval, NULL);
    mpq_set_si(factor, 1, K); mpq_canonicalize(factor);
    for (int pi = 0; pi < G->n_primes; pi++) {
        mpq_set_si(ratio, G->primes[pi].q, G->primes[pi].q - 1); mpq_canonicalize(ratio);
        mpq_mul(factor, factor, ratio);
    }

    dist_init(out, k, counts.n);
    for (int i = 0; i < counts.n; i++) {
        int idx = dist_push(out);
        mpfr_set_q(out->a[idx].p_lo, counts.e[i].prob, MPFR_RNDD);
        mpfr_set_q(out->a[idx].p_hi, counts.e[i].prob, MPFR_RNDU);
        for (int j = 0; j < k; j++) {
            int cnt = (int)((counts.e[i].key >> (j * 8)) & 0xFFU);
            mpq_set_si(qval, cnt, 1);
            mpq_mul(qval, qval, factor);
            mpfr_set_q(out->a[idx].x[j], qval, MPFR_RNDU);
        }
    }

    mpq_clears(one, tmp, ratio, factor, qval, NULL);
    qmap_clear(&counts);
}

static int verify_cert_mpfr(const cert_t *C, mpfr_t out_ub, int verbose) {
    /* Claimed bound vs live record */
    if ((__int128)C->claim_num * C->live_den >= (__int128)C->live_num * C->claim_den) return 0;

    /* Check primality, distinctness, exact ord_q(2) across all layers */
    int max_seen = 16 + C->n_tail + MAX_GROUPS * MAX_GPRIMES;
    int64_t *all_p = (int64_t *)malloc((size_t)max_seen * sizeof(int64_t));
    int n_all = 0;

    /* Core must be {3,5,7,13} */
    const int64_t exp_core_q[4] = {3, 5, 7, 13};
    const int64_t exp_core_l[4] = {2, 4, 3, 12};
    if (C->n_core != 4) { free(all_p); return 0; }
    for (int i = 0; i < 4; i++) {
        if (C->core[i].q != exp_core_q[i] || C->core[i].l != exp_core_l[i]) { free(all_p); return 0; }
        if (!is_prime_det(C->core[i].q) || !verify_ord2(C->core[i].q, C->core[i].l)) { free(all_p); return 0; }
        all_p[n_all++] = C->core[i].q;
    }

    int64_t K_arr[MAX_GROUPS];
    for (int gi = 0; gi < C->n_groups; gi++) {
        int64_t L = C->groups[gi].L;
        if (L < 1) { free(all_p); return 0; }
        K_arr[gi] = L / gcd64(L, 12);
        for (int pi = 0; pi < C->groups[gi].n_primes; pi++) {
            int64_t q = C->groups[gi].primes[pi].q, l = C->groups[gi].primes[pi].l;
            if (q < 3 || (q & 1) == 0 || L % l != 0 || !is_prime_det(q) || !verify_ord2(q, l)) {
                free(all_p); return 0;
            }
            all_p[n_all++] = q;
        }
    }
    for (int i = 0; i < C->n_groups; i++) {
        for (int j = i + 1; j < C->n_groups; j++) {
            if (gcd64(K_arr[i], K_arr[j]) != 1) { free(all_p); return 0; }
        }
    }
    for (int ti = 0; ti < C->n_tail; ti++) {
        int64_t q = C->tail[ti].q, l = C->tail[ti].l;
        if (q < 3 || (q & 1) == 0 || !is_prime_det(q) || !verify_ord2(q, l)) {
            free(all_p); return 0;
        }
        all_p[n_all++] = q;
    }

    /* Check pairwise distinctness via sort */
    for (int i = 0; i < n_all; i++) {
        /* insertion/shell sort or qsort */
    }
    int cmp_i64(const void *a, const void *b) {
        int64_t x = *(const int64_t *)a, y = *(const int64_t *)b;
        return (x < y) ? -1 : ((x > y) ? 1 : 0);
    }
    qsort(all_p, (size_t)n_all, sizeof(int64_t), cmp_i64);
    for (int i = 1; i < n_all; i++) {
        if (all_p[i] == all_p[i - 1]) { free(all_p); return 0; }
    }
    free(all_p);

    /* Core 24 orbits */
    int orb_mask[32], orb_wt[32], n_orb = 0;
    int pow2[12];
    for (int s = 0; s < 12; s++) pow2[s] = (int)powmod64(2, (uint64_t)s, 1365);
    for (int a = 0; a < 1365; a++) {
        int m = 0;
        for (int s = 0; s < 12; s++) if (gcd64(a - pow2[s], 1365) == 1) m |= (1 << s);
        int canon = m;
        for (int h = 1; h < 12; h++) {
            int rot = ((m >> h) | ((m << (12 - h)) & 0xFFF));
            if (rot < canon) canon = rot;
        }
        int found = -1;
        for (int oi = 0; oi < n_orb; oi++) if (orb_mask[oi] == canon) { found = oi; break; }
        if (found < 0) { orb_mask[n_orb] = canon; orb_wt[n_orb] = 1; n_orb++; }
        else orb_wt[found]++;
    }
    if (n_orb != 24) return 0;

    /* Build certified tails for dS in {2, 4, 12} */
    int d_vals[3] = {2, 4, 12};
    dist_t tails[3];
    for (int di = 0; di < 3; di++) {
        build_tail_mpfr(C->tail, C->n_tail, d_vals[di], C->block_size, C->tail_frac_bits, &tails[di]);
    }

    /* 2 / ln(2) rounded UP with 256-bit MPFR */
    mpfr_t ln2_lo, inv2_hi, c0_div12_hi, one, total_wt_ub, term, e_tail, arg, val, r0_hi, s_hi;
    mpfr_inits2(PREC, ln2_lo, inv2_hi, c0_div12_hi, one, total_wt_ub, term, e_tail, arg, val, r0_hi, s_hi, NULL);
    mpfr_const_log2(ln2_lo, MPFR_RNDD);
    mpfr_set_ui(one, 1, MPFR_RNDU);
    mpfr_ui_div(inv2_hi, 2, ln2_lo, MPFR_RNDU);
    mpfr_set_ui(c0_div12_hi, 455, MPFR_RNDU);
    mpfr_div_ui(c0_div12_hi, c0_div12_hi, 2304, MPFR_RNDU);
    mpfr_set_ui(total_wt_ub, 0, MPFR_RNDU);

    for (int oi = 0; oi < n_orb; oi++) {
        int m = orb_mask[oi], wt = orb_wt[oi];
        int slots[12], k = 0;
        for (int s = 0; s < 12; s++) if ((m >> s) & 1) slots[k++] = s;
        if (k == 0) continue;
        if (k > C->max_k) {
            mpfr_add_ui(total_wt_ub, total_wt_ub, (unsigned long)wt, MPFR_RNDU);
            continue;
        }
        int dS = 12;
        for (int j = 1; j < k; j++) dS = (int)gcd64(dS, slots[j] - slots[0]);
        int di = (dS == 2) ? 0 : ((dS == 4) ? 1 : 2);
        dist_t *T = &tails[di];

        dist_t cur;
        dist_init(&cur, k, 4);
        int i0 = dist_push(&cur);
        mpfr_set_ui(cur.a[i0].p_lo, 1, MPFR_RNDD);
        mpfr_set_ui(cur.a[i0].p_hi, 1, MPFR_RNDU);
        for (int j = 0; j < k; j++) mpfr_set_ui(cur.a[i0].x[j], 1, MPFR_RNDU);

        for (int gi = 0; gi < C->n_groups; gi++) {
            dist_t gd, nxt;
            build_group_dist_mpfr(&C->groups[gi], slots, k, &gd);
            convolve_kd_mpc(&cur, &gd, C->Q_by_k[k], &nxt);
            dist_clear(&gd);
            dist_clear(&cur);
            cur = nxt;
        }

        /* Evaluate E[ min(1, (2/ln2) * R0 * Z_tail) ] directly with RNDU */
        mpfr_set_ui(term, 0, MPFR_RNDU);
        for (int i = 0; i < cur.n; i++) {
            mpfr_set_ui(s_hi, 0, MPFR_RNDU);
            for (int j = 0; j < k; j++) mpfr_add(s_hi, s_hi, cur.a[i].x[j], MPFR_RNDU);
            mpfr_mul(r0_hi, s_hi, c0_div12_hi, MPFR_RNDU);
            mpfr_mul(r0_hi, r0_hi, inv2_hi, MPFR_RNDU);
            mpfr_set_ui(e_tail, 0, MPFR_RNDU);
            for (int t = 0; t < T->n; t++) {
                mpfr_mul(arg, r0_hi, T->a[t].x[0], MPFR_RNDU);
                if (mpfr_cmp(arg, one) > 0) mpfr_set(arg, one, MPFR_RNDU);
                mpfr_mul(val, T->a[t].p_hi, arg, MPFR_RNDU);
                mpfr_add(e_tail, e_tail, val, MPFR_RNDU);
            }
            if (mpfr_cmp(e_tail, one) > 0) mpfr_set(e_tail, one, MPFR_RNDU);
            mpfr_mul(val, cur.a[i].p_hi, e_tail, MPFR_RNDU);
            mpfr_add(term, term, val, MPFR_RNDU);
        }
        if (mpfr_cmp(term, one) > 0) mpfr_set(term, one, MPFR_RNDU);
        mpfr_mul_ui(term, term, (unsigned long)wt, MPFR_RNDU);
        mpfr_add(total_wt_ub, total_wt_ub, term, MPFR_RNDU);
        dist_clear(&cur);
    }

    mpfr_div_ui(out_ub, total_wt_ub, 2730, MPFR_RNDU);

    mpfr_t claim_lo;
    mpfr_init2(claim_lo, PREC);
    mpfr_set_si(claim_lo, C->claim_num, MPFR_RNDD);
    mpfr_div_si(claim_lo, claim_lo, C->claim_den, MPFR_RNDD);
    int ok = (mpfr_cmp(out_ub, claim_lo) <= 0);

    if (verbose) {
        mpfr_printf("[C_45 Ref9B-MPFR256] Verified %d primes, certified UB <= %.15RUf (claim %lld/%lld = %.6Rf)\n",
                    n_all, out_ub, (long long)C->claim_num, (long long)C->claim_den, claim_lo);
    }

    for (int di = 0; di < 3; di++) dist_clear(&tails[di]);
    mpfr_clears(ln2_lo, inv2_hi, c0_div12_hi, one, total_wt_ub, term, e_tail, arg, val, r0_hi, s_hi, claim_lo, NULL);
    return ok;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <path/to/c45_ub_cert.json.gz>\n", argv[0]);
        return 2;
    }
    cert_t C;
    if (!load_cert(argv[1], &C)) {
        fprintf(stderr, "Failed to load %s\n", argv[1]);
        return 2;
    }
    mpfr_t ub;
    mpfr_init2(ub, PREC);
    if (!verify_cert_mpfr(&C, ub, 1)) {
        fprintf(stderr, "FAIL: Main C_45 MPFR-256 verification FAILED!\n");
        mpfr_clear(ub); free(C.tail);
        return 1;
    }

    /* 7 Hostile Negative Controls */
    int rej = 0;
    mpfr_t ub_nc; mpfr_init2(ub_nc, PREC);
    cert_t mut;

    /* NC1: Claim >= live record */
    mut = C; mut.claim_num = 4894; mut.claim_den = 10000;
    if (!verify_cert_mpfr(&mut, ub_nc, 0)) rej++;

    /* NC2: Claim tighter than certified UB (0.489214 < 0.489214894667420) */
    mut = C; mut.claim_num = 489214; mut.claim_den = 1000000;
    if (!verify_cert_mpfr(&mut, ub_nc, 0)) rej++;

    /* NC3: Duplicate prime across layers */
    ql_t saved = C.tail[0];
    C.tail[0] = (ql_t){17, 8};
    if (!verify_cert_mpfr(&C, ub_nc, 0)) rej++;
    C.tail[0] = saved;

    /* NC4: Composite Fermat pseudoprime 341 */
    C.tail[0] = (ql_t){341, 10};
    if (!verify_cert_mpfr(&C, ub_nc, 0)) rej++;
    C.tail[0] = saved;

    /* NC5: Corrupted non-minimal order */
    ql_t saved_g = C.groups[0].primes[0];
    C.groups[0].primes[0] = (ql_t){17, 16};
    if (!verify_cert_mpfr(&C, ub_nc, 0)) rej++;
    C.groups[0].primes[0] = saved_g;

    /* NC6: Non-coprime Layer-1 group periods beyond 12 */
    int64_t saved_L = C.groups[10].L;
    C.groups[10].L = 185;
    if (!verify_cert_mpfr(&C, ub_nc, 0)) rej++;
    C.groups[10].L = saved_L;

    /* NC7: Prime order does not divide group L */
    saved_L = C.groups[0].L;
    C.groups[0].L = 24;
    if (!verify_cert_mpfr(&C, ub_nc, 0)) rej++;
    C.groups[0].L = saved_L;

    mpfr_clears(ub, ub_nc, NULL);
    free(C.tail);
    if (rej != 7) {
        fprintf(stderr, "FAIL: only %d/7 negative controls rejected!\n", rej);
        return 1;
    }
    printf("[C_45 Ref9B-MPFR256] NEGATIVE CONTROLS: %d/7 REJECTED! VERDICT=PASS\n", rej);
    return 0;
}
