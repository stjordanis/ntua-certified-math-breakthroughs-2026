#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/* ============================================================================
 * Zenodo v1.1 Hardened Engine 1: Standalone Zero-Float C99 BigU + u256
 * Certifier for C_91a Lower Bound (Average Binary Edit Distance)
 *
 * Author: Stylianos Iordanis (NTUA) / JordanSolver Verification Suite (v1.1)
 *
 * ZERO floating-point arithmetic (no float, no double, no <math.h>) ANYWHERE!
 *
 * CRITICAL SOUNDNESS FIXES OVER WAVE-13 verify_91a_engine1_c99_int128.c:
 *   1. FIXES THE SIGNED __int128 OVERFLOW BUG ON SUBSTITUTION EDGES:
 *      Legacy Engine 1 computed `num_f = ex_ub * pt * pt * px` in signed __int128.
 *      For c91a_lb_world_record.json (ex_ub ~ 10^15, pt = 111488653, px = 44663232),
 *      num_f ~ 5.55e38 > INT128_MAX (~1.70e38), silently wrapping NEGATIVE and
 *      corrupting EVERY substitution transition weight W_ub[xy][2..3] so that
 *      forged invalid majorants (e.g., c91a_forged_v_poc.bin) FALSELY PASSED!
 *      This v1.1 verifier computes ALL rational weights W_ub[xy][op], ALL Taylor
 *      exponentials exp_rat_scaled_ub(), and prefix convergence using exact
 *      arbitrary-precision unsigned BigU arithmetic with exact ceiling division!
 *   2. OVERFLOW-PROOF u256 COLLATZ-WIELANDT ACCUMULATOR:
 *      Uses exact unsigned 256-bit (u256) multiply-accumulate for
 *        sum_{op} W_ub[xy_i][op] * v[nxt_i[op]] < SCALE_W * v[i],
 *      making overflow impossible for ANY valid positive int64_t majorant v[].
 *   3. STRICT MATHEMATICAL HYPOTHESIS & WALSH MASK INVARIANT CHECKS:
 *      - Verifies 0 < px < qx (strictly required for x^{d_E} >= x^{gamma*n}!).
 *      - Verifies pt > 0, qt > 0, pg > 0, qg > 0, th_den > 0, 1 <= W,R <= 5.
 *      - Verifies EVERY Walsh mask is nonzero, has EVEN popcount (bit-complement
 *        invariance!), has bit 0 set, lies strictly below 2^(R+1), and is unique.
 *      - Verifies exact v.bin byte length == n_states * sizeof(int64_t).
 *   4. 6/6 BUILT-IN ADVERSARIAL NEGATIVE CONTROLS + LIVE REJECTION OF
 *      c91a_forged_v_poc.bin!
 *
 * Build:
 *   gcc -O3 -fopenmp -Wall -Wextra verify_91a_engine1_hardened_v1_1.c -o verify_91a_engine1_hardened_v1_1
 * ============================================================================ */

typedef unsigned __int128 u128;

#define SCALE_W ((u128)1000000000000000ULL) /* 10^15 fixed-point integer scale */

static const int E_DX[8]   = {1, 1, 1, 1, 1, 1, 0, 0};
static const int E_DY[8]   = {1, 1, 1, 1, 0, 0, 1, 1};
static const int E_XB[8]   = {0, 1, 0, 1, 0, 1,-1,-1};
static const int E_YB[8]   = {0, 1, 1, 0,-1,-1, 0, 1};
static const int E_COST[8] = {0, 0, 1, 1, 1, 1, 1, 1};

/* ----------------------------------------------------------------------------
 * Exact unsigned 256-bit integer (u256) for overflow-proof Collatz-Wielandt
 * ---------------------------------------------------------------------------- */
typedef struct {
    u128 lo;
    u128 hi;
} u256;

static inline u256 u256_zero(void) {
    u256 r = {0, 0};
    return r;
}

static inline u256 u256_mul_u128(u128 a, u128 b) {
    u128 a0 = (uint64_t)a, a1 = a >> 64;
    u128 b0 = (uint64_t)b, b1 = b >> 64;
    u128 p00 = a0 * b0;
    u128 p01 = a0 * b1;
    u128 p10 = a1 * b0;
    u128 p11 = a1 * b1;
    u128 mid = (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
    u256 r;
    r.lo = (p00 & 0xffffffffffffffffULL) | (mid << 64);
    r.hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
    return r;
}

static inline u256 u256_add(u256 a, u256 b) {
    u256 r;
    r.lo = a.lo + b.lo;
    r.hi = a.hi + b.hi + (r.lo < a.lo ? (u128)1 : (u128)0);
    return r;
}

static inline int u256_cmp(u256 a, u256 b) {
    if (a.hi != b.hi) return (a.hi > b.hi) ? 1 : -1;
    if (a.lo != b.lo) return (a.lo > b.lo) ? 1 : -1;
    return 0;
}

static inline u256 u256_sub(u256 a, u256 b) {
    u256 r;
    r.hi = a.hi - b.hi - (a.lo < b.lo ? (u128)1 : (u128)0);
    r.lo = a.lo - b.lo;
    return r;
}

/* ----------------------------------------------------------------------------
 * Exact arbitrary-precision unsigned big integer (base 2^32)
 * Used for exact Taylor exp, exact W_ub ceiling division, exact prefix check,
 * and exact big-integer exponent inequality t^(2*qg) * x^(pg) > 1.
 * ---------------------------------------------------------------------------- */
#define BIG_MAX 70000
typedef struct {
    uint32_t d[BIG_MAX];
    int len;
} BigU;

static uint64_t gcd_u64(uint64_t a, uint64_t b) {
    while (b) { uint64_t r = a % b; a = b; b = r; }
    return a;
}

static void big_norm(BigU *b) {
    while (b->len > 1 && b->d[b->len - 1] == 0) b->len--;
}

static void big_from_u64(BigU *b, uint64_t v) {
    b->len = 0;
    if (v == 0) { b->d[0] = 0; b->len = 1; return; }
    while (v > 0) {
        b->d[b->len++] = (uint32_t)(v & 0xffffffffULL);
        v >>= 32;
    }
}

static void big_from_u128(BigU *b, u128 v) {
    b->len = 0;
    if (v == 0) { b->d[0] = 0; b->len = 1; return; }
    while (v > 0) {
        b->d[b->len++] = (uint32_t)(v & 0xffffffffULL);
        v >>= 32;
    }
}

static void big_copy(BigU *dst, const BigU *src) {
    dst->len = src->len;
    memcpy(dst->d, src->d, (size_t)src->len * sizeof(uint32_t));
}

static int big_cmp(const BigU *a, const BigU *b) {
    if (a->len != b->len) return (a->len > b->len) ? 1 : -1;
    for (int i = a->len - 1; i >= 0; i--) {
        if (a->d[i] != b->d[i]) return (a->d[i] > b->d[i]) ? 1 : -1;
    }
    return 0;
}

static void big_add_in_place(BigU *a, const BigU *b) {
    int n = (a->len > b->len) ? a->len : b->len;
    uint64_t carry = 0;
    for (int i = 0; i < n; i++) {
        uint64_t av = (i < a->len) ? a->d[i] : 0;
        uint64_t bv = (i < b->len) ? b->d[i] : 0;
        uint64_t s = av + bv + carry;
        a->d[i] = (uint32_t)(s & 0xffffffffULL);
        carry = s >> 32;
    }
    a->len = n;
    if (carry) {
        if (a->len >= BIG_MAX) { fprintf(stderr, "FATAL: BigU add overflow\n"); exit(1); }
        a->d[a->len++] = (uint32_t)carry;
    }
    big_norm(a);
}

static void big_add_u64(BigU *a, uint64_t v) {
    BigU tmp;
    big_from_u64(&tmp, v);
    big_add_in_place(a, &tmp);
}

static void big_sub_in_place(BigU *a, const BigU *b) {
    if (big_cmp(a, b) < 0) { fprintf(stderr, "FATAL: BigU sub underflow\n"); exit(1); }
    int64_t borrow = 0;
    for (int i = 0; i < a->len; i++) {
        int64_t av = (int64_t)a->d[i];
        int64_t bv = (i < b->len) ? (int64_t)b->d[i] : 0;
        int64_t diff = av - bv - borrow;
        if (diff < 0) {
            diff += ((int64_t)1 << 32);
            borrow = 1;
        } else {
            borrow = 0;
        }
        a->d[i] = (uint32_t)diff;
    }
    if (borrow != 0) { fprintf(stderr, "FATAL: BigU sub borrow\n"); exit(1); }
    big_norm(a);
}

static void big_sub_u64(BigU *a, uint64_t v) {
    BigU tmp;
    big_from_u64(&tmp, v);
    big_sub_in_place(a, &tmp);
}

static void big_mul_u64(BigU *b, uint64_t m) {
    if (m == 0) { big_from_u64(b, 0); return; }
    if (m == 1) return;
    u128 carry = 0;
    for (int i = 0; i < b->len; i++) {
        u128 cur = (u128)b->d[i] * (u128)m + carry;
        b->d[i] = (uint32_t)(cur & 0xffffffffULL);
        carry = cur >> 32;
    }
    while (carry > 0) {
        if (b->len >= BIG_MAX) { fprintf(stderr, "FATAL: BigU mul_u64 overflow\n"); exit(1); }
        b->d[b->len++] = (uint32_t)(carry & 0xffffffffULL);
        carry >>= 32;
    }
    big_norm(b);
}

/* Safe multiply by u128 m strictly bounded by m <= 2^95 (so d[i]*m < 2^127 < 2^128) */
static void big_mul_u128_small(BigU *b, u128 m) {
    if (m == 0) { big_from_u64(b, 0); return; }
    if (m == 1) return;
    u128 carry = 0;
    for (int i = 0; i < b->len; i++) {
        u128 cur = (u128)b->d[i] * m + carry;
        b->d[i] = (uint32_t)(cur & 0xffffffffULL);
        carry = cur >> 32;
    }
    while (carry > 0) {
        if (b->len >= BIG_MAX) { fprintf(stderr, "FATAL: BigU mul_u128 overflow\n"); exit(1); }
        b->d[b->len++] = (uint32_t)(carry & 0xffffffffULL);
        carry >>= 32;
    }
    big_norm(b);
}

static void big_pow_u64(BigU *out, uint64_t base, int exp) {
    big_from_u64(out, 1);
    if (exp == 0 || base == 1) return;
    if (base == 0) { big_from_u64(out, 0); return; }
    /* Dynamically pack up to several powers into a u128 chunk <= 2^94 (overflow-proof!) */
    const u128 CHUNK_LIM = ((u128)1 << 94);
    int rem = exp;
    while (rem > 0) {
        u128 chunk = 1;
        while (rem > 0 && chunk <= CHUNK_LIM / (u128)base) {
            chunk *= (u128)base;
            rem--;
        }
        if (chunk == 1) {
            /* base itself > 2^94 is impossible since base is uint64_t (< 2^64) */
            big_mul_u64(out, base);
            rem--;
        } else {
            big_mul_u128_small(out, chunk);
        }
    }
}

static int big_bitlen(const BigU *a) {
    if (a->len == 1 && a->d[0] == 0) return 0;
    uint32_t top = a->d[a->len - 1];
    int b = 0;
    while (top > 0) { b++; top >>= 1; }
    return (a->len - 1) * 32 + b;
}

static void big_shl1(BigU *a) {
    if (a->len == 1 && a->d[0] == 0) return;
    uint32_t carry = 0;
    for (int i = 0; i < a->len; i++) {
        uint32_t nc = a->d[i] >> 31;
        a->d[i] = (a->d[i] << 1) | carry;
        carry = nc;
    }
    if (carry) {
        if (a->len >= BIG_MAX) { fprintf(stderr, "FATAL: BigU shl1 overflow\n"); exit(1); }
        a->d[a->len++] = carry;
    }
}

/* Exact floor division quot = floor(num / den) for arbitrary BigU num >= 0, den > 0.
 * Uses bitwise shift-subtract (exact, zero approximation, zero overflow). */
static void big_div_big_floor(const BigU *num, const BigU *den, BigU *quot) {
    if (den->len == 1 && den->d[0] == 0) { fprintf(stderr, "FATAL: BigU divide by zero\n"); exit(1); }
    int nbits = big_bitlen(num);
    if (nbits == 0 || big_cmp(num, den) < 0) {
        big_from_u64(quot, 0);
        return;
    }
    int qlen = (nbits + 31) / 32;
    if (qlen > BIG_MAX) { fprintf(stderr, "FATAL: BigU quot overflow\n"); exit(1); }
    quot->len = qlen;
    memset(quot->d, 0, (size_t)qlen * sizeof(uint32_t));

    BigU *rem = (BigU *)malloc(sizeof(BigU));
    if (!rem) { fprintf(stderr, "FATAL: OOM\n"); exit(1); }
    big_from_u64(rem, 0);

    for (int bit = nbits - 1; bit >= 0; bit--) {
        big_shl1(rem);
        if ((num->d[bit >> 5] >> (bit & 31)) & 1u) {
            rem->d[0] |= 1u;
        }
        if (big_cmp(rem, den) >= 0) {
            big_sub_in_place(rem, den);
            quot->d[bit >> 5] |= (1u << (bit & 31));
        }
    }
    free(rem);
    big_norm(quot);
}

/* Exact ceiling division quot = ceil(num / den) = floor((num + den - 1) / den). */
static void big_div_big_ceil(const BigU *num, const BigU *den, BigU *quot) {
    if (den->len == 1 && den->d[0] == 0) { fprintf(stderr, "FATAL: BigU divide by zero\n"); exit(1); }
    if (num->len == 1 && num->d[0] == 0) {
        big_from_u64(quot, 0);
        return;
    }
    BigU *adj = (BigU *)malloc(sizeof(BigU));
    if (!adj) { fprintf(stderr, "FATAL: OOM\n"); exit(1); }
    big_copy(adj, num);
    big_add_in_place(adj, den);
    big_sub_u64(adj, 1);
    big_div_big_floor(adj, den, quot);
    free(adj);
}

static int big_to_u128(const BigU *b, u128 *out) {
    if (b->len > 4) return 0;
    u128 v = 0;
    for (int i = b->len - 1; i >= 0; i--) {
        v = (v << 32) | (u128)b->d[i];
    }
    *out = v;
    return 1;
}

/* Overflow-proof exact rational ceiling of SCALE_W * exp(num / den) via BigU Taylor (K=22).
 * Requires den > 0 and 2*|num| <= den (|u| <= 1/2), giving |R_22(u)| < 10^-29 << 10^-15. */
static int exp_rat_scaled_ub_big(int64_t num, int64_t den, BigU *out) {
    if (den <= 0) return 0;
    uint64_t abs_n = (num < 0) ? (uint64_t)(-(num + 1)) + 1ULL : (uint64_t)num;
    if ((u128)abs_n * 2 > (u128)(uint64_t)den) return 0;

    BigU *sum  = (BigU *)malloc(sizeof(BigU));
    BigU *t_lo = (BigU *)malloc(sizeof(BigU));
    BigU *t_hi = (BigU *)malloc(sizeof(BigU));
    BigU *kd   = (BigU *)malloc(sizeof(BigU));
    BigU *tmp  = (BigU *)malloc(sizeof(BigU));
    if (!sum || !t_lo || !t_hi || !kd || !tmp) { fprintf(stderr, "FATAL: OOM\n"); exit(1); }

    const u128 S_EXT = (u128)1000000000000000ULL * (u128)1000000000ULL; /* 10^24 */
    big_from_u128(sum, S_EXT);
    big_from_u128(t_lo, S_EXT);
    big_from_u128(t_hi, S_EXT);
    int neg_u = (num < 0);

    for (int k = 1; k <= 22; k++) {
        big_from_u64(kd, (uint64_t)den);
        big_mul_u64(kd, (uint64_t)k);

        big_mul_u64(t_lo, abs_n);
        big_div_big_floor(t_lo, kd, tmp);
        big_copy(t_lo, tmp);

        big_mul_u64(t_hi, abs_n);
        big_div_big_ceil(t_hi, kd, tmp);
        big_copy(t_hi, tmp);

        int term_is_neg = neg_u && (k & 1);
        if (term_is_neg) {
            big_sub_in_place(sum, t_lo);
        } else {
            big_add_in_place(sum, t_hi);
        }
    }
    /* Strict Taylor tail bound for k >= 23 when |u| <= 1/2: sum_{k>=23} |u|^k/k! <= (1/45)*|u|^22/22! < 2*t_hi */
    big_add_in_place(sum, t_hi);
    big_add_in_place(sum, t_hi);
    big_add_u64(sum, 10);

    big_from_u64(kd, 1000000000ULL); /* 10^9 */
    big_div_big_ceil(sum, kd, out);

    free(sum); free(t_lo); free(t_hi); free(kd); free(tmp);
    return 1;
}

/* Exact big-integer exponent check: (pt/qt)^(2*qg) * (px/qx)^(pg) > 1 strictly! */
static int check_exponent_exact_int(uint64_t pt, uint64_t qt, uint64_t px, uint64_t qx, int pg, int qg) {
    if (pt == 0 || qt == 0 || px == 0 || qx == 0 || pg <= 0 || qg <= 0) return 0;
    uint64_t gt = gcd_u64(pt, qt); pt /= gt; qt /= gt;
    uint64_t gx = gcd_u64(px, qx); px /= gx; qx /= gx;
    int a = pg, b = qg;
    while (b) { int r = a % b; a = b; b = r; }
    pg /= a; qg /= a;

    BigU *lhs = (BigU *)malloc(sizeof(BigU));
    BigU *rhs = (BigU *)malloc(sizeof(BigU));
    if (!lhs || !rhs) { fprintf(stderr, "FATAL: OOM\n"); exit(1); }

    big_pow_u64(lhs, pt, 2 * qg);
    const u128 CHUNK_LIM = ((u128)1 << 94);
    int rem = pg;
    while (rem > 0) {
        u128 chunk = 1;
        while (rem > 0 && chunk <= CHUNK_LIM / (u128)px) { chunk *= (u128)px; rem--; }
        big_mul_u128_small(lhs, chunk);
    }

    big_pow_u64(rhs, qt, 2 * qg);
    rem = pg;
    while (rem > 0) {
        u128 chunk = 1;
        while (rem > 0 && chunk <= CHUNK_LIM / (u128)qx) { chunk *= (u128)qx; rem--; }
        big_mul_u128_small(rhs, chunk);
    }

    int res = big_cmp(lhs, rhs) > 0;
    free(lhs); free(rhs);
    return res;
}

/* ----------------------------------------------------------------------------
 * Independent gap-debt + canonical op_lex state & transition
 * ---------------------------------------------------------------------------- */
typedef struct {
    int8_t u[6], v[6], run;
    uint8_t xw, yw;
} GState;

static inline int gmax(int a, int b) { return a > b ? a : b; }
static inline int gmin(int a, int b) { return a < b ? a : b; }

static GState g_init(int W) {
    GState s; memset(&s, 0, sizeof(s));
    for (int k = 1; k <= W; k++) { s.u[k] = (int8_t)(-2 * k); s.v[k] = (int8_t)(-2 * k); }
    return s;
}

static int g_step(const GState *s, int op, int W, int R, int xa, int ya, GState *out) {
    int dx = E_DX[op], dy = E_DY[op], xb = E_XB[op], yb = E_YB[op], c = E_COST[op];
    int rw = (dx && dy) ? 0 : (dx ? 1 : 2);
    const int NINF = -60;
    int us[6][3], vs[6][3];
    for (int r = 0; r < 3; r++) {
        us[0][r] = vs[0][r] = (r == rw) ? NINF : (r < rw ? 1 : 0);
        for (int a = 1; a <= W; a++) {
            int val = s->u[a];
            if (s->run >= a && r != 1) { int ex = 2 * a + (r < 1 ? 1 : 0); if (ex > val) val = ex; }
            us[a][r] = val;
        }
        for (int b = 1; b <= W; b++) {
            int val = s->v[b];
            if (-s->run >= b && r != 2) { int ex = 2 * b + (r < 2 ? 1 : 0); if (ex > val) val = ex; }
            vs[b][r] = val;
        }
    }
    int un[6] = {NINF, NINF, NINF, NINF, NINF, NINF};
    int vn[6] = {NINF, NINF, NINF, NINF, NINF, NINF};
    uint8_t rmask = (uint8_t)((1u << R) - 1u);

    if (dx == 1 && dy == 0) {
        un[1] = -2;
        for (int a = 2; a <= W; a++) un[a] = s->u[a - 1] + 2;
        for (int b = W; b >= 0; b--) {
            int best = vs[b][1];
            if (b < W && b < ya) { int mc = (xb == ((s->yw >> b) & 1)) ? 0 : 1; best = gmax(best, vs[b + 1][0] + 2 - 2 * mc); }
            if (b < W && vn[b + 1] > NINF / 2) best = gmax(best, vn[b + 1] - 2);
            vn[b] = best;
        }
        for (int a = W - 1; a >= 1; a--) un[a] = gmax(un[a], un[a + 1] - 2);
        if (vn[0] > 0) return 0;
        for (int k = 1; k <= W; k++) if (un[k] > 2 * k || vn[k] > 2 * k) return 0;
        out->run = (s->run >= 0) ? (int8_t)gmin(W, s->run + 1) : 1;
        out->xw = (uint8_t)(((s->xw << 1) | xb) & rmask);
        out->yw = s->yw;
    } else if (dx == 0 && dy == 1) {
        vn[1] = -2;
        for (int b = 2; b <= W; b++) vn[b] = s->v[b - 1] + 2;
        for (int a = W; a >= 0; a--) {
            int best = us[a][2];
            if (a < W && a < xa) { int mc = (((s->xw >> a) & 1) == yb) ? 0 : 1; best = gmax(best, us[a + 1][0] + 2 - 2 * mc); }
            if (a < W && un[a + 1] > NINF / 2) best = gmax(best, un[a + 1] - 2);
            un[a] = best;
        }
        for (int b = W - 1; b >= 1; b--) vn[b] = gmax(vn[b], vn[b + 1] - 2);
        if (un[0] > 0) return 0;
        for (int k = 1; k <= W; k++) if (un[k] > 2 * k || vn[k] > 2 * k) return 0;
        out->run = (s->run <= 0) ? (int8_t)gmax(-W, s->run - 1) : -1;
        out->xw = s->xw;
        out->yw = (uint8_t)(((s->yw << 1) | yb) & rmask);
    } else {
        int rm[6], cm[6];
        for (int b = W; b >= 0; b--) {
            int best = vs[b][1] - 2;
            if (b < W && b < ya) { int mc = (xb == ((s->yw >> b) & 1)) ? 0 : 1; best = gmax(best, vs[b + 1][0] - 2 * mc); }
            if (b < W && rm[b + 1] > NINF / 2) best = gmax(best, rm[b + 1] - 2);
            rm[b] = best;
        }
        for (int a = W; a >= 0; a--) {
            int best = us[a][2] - 2;
            if (a < W && a < xa) { int mc = (((s->xw >> a) & 1) == yb) ? 0 : 1; best = gmax(best, us[a + 1][0] - 2 * mc); }
            if (a < W && cm[a + 1] > NINF / 2) best = gmax(best, cm[a + 1] - 2);
            cm[a] = best;
        }
        for (int a = 1; a <= W; a++) un[a] = cm[a - 1] + 2 * c;
        for (int b = 1; b <= W; b++) vn[b] = rm[b - 1] + 2 * c;
        if (gmax(un[1] - 2, vn[1] - 2) > 0) return 0;
        for (int k = 1; k <= W; k++) if (un[k] > 2 * k || vn[k] > 2 * k) return 0;
        out->run = 0;
        out->xw = (uint8_t)(((s->xw << 1) | xb) & rmask);
        out->yw = (uint8_t)(((s->yw << 1) | yb) & rmask);
    }
    out->u[0] = out->v[0] = 0;
    for (int k = 1; k <= W; k++) { out->u[k] = (int8_t)gmax(-2 * k, un[k]); out->v[k] = (int8_t)gmax(-2 * k, vn[k]); }
    return 1;
}

static inline uint64_t g_pack(const GState *s, int W, int R) {
    uint64_t h = 0;
    for (int a = 1; a <= W; a++) h = (h << 5) | (uint64_t)(s->u[a] + 16);
    for (int b = 1; b <= W; b++) h = (h << 5) | (uint64_t)(s->v[b] + 16);
    h = (h << 4) | (uint64_t)(s->run + 8);
    h = (h << R) | s->xw;
    h = (h << R) | s->yw;
    return h;
}

static void g_canon(GState *s, int R) {
    if (s->xw & 1) {
        uint8_t mask = (uint8_t)((1u << R) - 1u);
        s->xw ^= mask; s->yw ^= mask;
    }
}

static void audit_soundness(int W, int R) {
    printf("  [1/5] Exhaustive exact-DP soundness audit on ALL |X|,|Y| <= 8 + 100,000 long pairs (n=12..60)...\n");
    long long n_ex = 0, fail = 0;
    for (int nx = 0; nx <= 8; nx++) {
        for (int ny = 0; ny <= 8; ny++) {
            for (int xm = 0; xm < (1 << nx); xm++) {
                for (int ym = 0; ym < (1 << ny); ym++) {
                    n_ex++;
                    int dp[10][10], ch[10][10];
                    for (int i = nx; i >= 0; i--) for (int j = ny; j >= 0; j--) {
                        if (i == nx && j == ny) { dp[i][j] = 0; ch[i][j] = -1; continue; }
                        int bc = 999, bo = -1;
                        if (i < nx && j < ny) {
                            int xb = (xm >> i) & 1, yb = (ym >> j) & 1;
                            int cc = (xb != yb) + dp[i+1][j+1];
                            int op = (xb == yb) ? (xb ? 1 : 0) : (xb ? 3 : 2);
                            if (cc < bc) { bc = cc; bo = op; }
                        }
                        if (i < nx) { int cc = 1 + dp[i+1][j]; if (cc < bc) { bc = cc; bo = ((xm>>i)&1)?5:4; } }
                        if (j < ny) { int cc = 1 + dp[i][j+1]; if (cc < bc) { bc = cc; bo = ((ym>>j)&1)?7:6; } }
                        dp[i][j] = bc; ch[i][j] = bo;
                    }
                    GState st = g_init(W), st_ss = g_init(W);
                    int in_ss = 0, i = 0, j = 0;
                    uint8_t rmask = (uint8_t)((1u << R) - 1u);
                    while (i < nx || j < ny) {
                        int op = ch[i][j];
                        GState nxt;
                        if (!g_step(&st, op, W, R, i, j, &nxt)) { fail++; break; }
                        if (in_ss) {
                            GState n2;
                            if (!g_step(&st_ss, op, W, R, R, R, &n2)) { fail++; break; }
                            st_ss = n2;
                        }
                        st = nxt; i += E_DX[op]; j += E_DY[op];
                        if (!in_ss && i >= R && j >= R) {
                            in_ss = 1;
                            st_ss = g_init(W);
                            st_ss.xw = st.xw & rmask; st_ss.yw = st.yw & rmask;
                        }
                    }
                }
            }
        }
    }
    uint64_t rng = 0x9e3779b97f4a7c15ULL;
    int dp_L[65][65], ch_L[65][65];
    uint8_t xs[64], ys[64];
    long long n_long = 100000;
    for (long long tr = 0; tr < n_long; tr++) {
        rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27;
        int nx = 12 + (int)((rng * 2685821657736338717ULL) % 49);
        rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27;
        int ny = 12 + (int)((rng * 2685821657736338717ULL) % 49);
        for (int k = 0; k < nx; k++) { rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27; xs[k] = (uint8_t)(rng & 1); }
        for (int k = 0; k < ny; k++) { rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27; ys[k] = (uint8_t)(rng & 1); }
        for (int i = nx; i >= 0; i--) for (int j = ny; j >= 0; j--) {
            if (i == nx && j == ny) { dp_L[i][j] = 0; ch_L[i][j] = -1; continue; }
            int bc = 999, bo = -1;
            if (i < nx && j < ny) {
                int cc = (xs[i] != ys[j]) + dp_L[i+1][j+1];
                int op = (xs[i] == ys[j]) ? (xs[i] ? 1 : 0) : (xs[i] ? 3 : 2);
                if (cc < bc) { bc = cc; bo = op; }
            }
            if (i < nx) { int cc = 1 + dp_L[i+1][j]; if (cc < bc) { bc = cc; bo = xs[i]?5:4; } }
            if (j < ny) { int cc = 1 + dp_L[i][j+1]; if (cc < bc) { bc = cc; bo = ys[j]?7:6; } }
            dp_L[i][j] = bc; ch_L[i][j] = bo;
        }
        GState st = g_init(W), st_ss = g_init(W);
        int in_ss = 0, i = 0, j = 0;
        uint8_t rmask = (uint8_t)((1u << R) - 1u);
        while (i < nx || j < ny) {
            int op = ch_L[i][j];
            GState nxt;
            if (!g_step(&st, op, W, R, i, j, &nxt)) { fail++; break; }
            if (in_ss) {
                GState n2;
                if (!g_step(&st_ss, op, W, R, R, R, &n2)) { fail++; break; }
                st_ss = n2;
            }
            st = nxt; i += E_DX[op]; j += E_DY[op];
            if (!in_ss && i >= R && j >= R) {
                in_ss = 1; st_ss = g_init(W);
                st_ss.xw = st.xw & rmask; st_ss.yw = st.yw & rmask;
            }
        }
    }
    if (fail > 0) { fprintf(stderr, "FATAL: Soundness audit FAILED (%lld failures)!\n", fail); exit(1); }
    printf("  [PASS] Soundness audit: %lld exhaustive + %lld long pairs (both from (0,0) and steady-state split) -> 0 failures!\n", n_ex, n_long);
}

/* Global rebuilt graph */
#define V_HT_BITS 25
#define V_HT_SIZE (1u << V_HT_BITS)
#define V_HT_MASK (V_HT_SIZE - 1u)
static uint64_t *v_htk;
static int32_t  *v_htv;

static inline uint64_t v_mix(uint64_t x) {
    x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27; x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}
static int v_find_ins(uint64_t k, int nid) {
    uint64_t h = v_mix(k) & V_HT_MASK;
    while (v_htv[h] != -1) { if (v_htk[h] == k) return v_htv[h]; h = (h + 1) & V_HT_MASK; }
    v_htk[h] = k; v_htv[h] = nid; return nid;
}

typedef struct { int32_t nxt[8]; uint16_t xy; } VNode;
static VNode *vnodes;
static int v_nstates = 0;

static void rebuild_graph(int W, int R, int expected_n) {
    v_htk = (uint64_t *)malloc((size_t)V_HT_SIZE * sizeof(uint64_t));
    v_htv = (int32_t *)malloc((size_t)V_HT_SIZE * sizeof(int32_t));
    memset(v_htv, -1, (size_t)V_HT_SIZE * sizeof(int32_t));
    GState *st = (GState *)malloc((size_t)(expected_n + 1024) * sizeof(GState));
    vnodes = (VNode *)malloc((size_t)(expected_n + 1024) * sizeof(VNode));
    v_nstates = 0;

    for (uint32_t xh = 0; xh < (1u << (R - 1)); xh++) {
        for (uint32_t yw = 0; yw < (1u << R); yw++) {
            GState s = g_init(W); s.xw = (uint8_t)(xh << 1); s.yw = (uint8_t)yw;
            uint64_t k = g_pack(&s, W, R);
            int id = v_find_ins(k, v_nstates);
            if (id == v_nstates) st[v_nstates++] = s;
        }
    }
    int qh = 0; long long nedges = 0;
    while (qh < v_nstates) {
        GState s = st[qh];
        vnodes[qh].xy = (uint16_t)(((s.xw >> 1) << R) | s.yw);
        for (int op = 0; op < 8; op++) {
            GState ns;
            if (!g_step(&s, op, W, R, R, R, &ns)) { vnodes[qh].nxt[op] = -1; continue; }
            g_canon(&ns, R);
            uint64_t k = g_pack(&ns, W, R);
            int id = v_find_ins(k, v_nstates);
            if (id == v_nstates) {
                if (v_nstates >= expected_n + 1024) {
                    fprintf(stderr, "FATAL: Rebuilt state count exceeds expected_n=%d\n", expected_n);
                    exit(1);
                }
                st[v_nstates++] = ns;
            }
            vnodes[qh].nxt[op] = id; nedges++;
        }
        qh++;
    }
    free(st); free(v_htk); free(v_htv);
    if (v_nstates != expected_n) {
        fprintf(stderr, "FATAL: Rebuilt state count %d != certificate %d\n", v_nstates, expected_n);
        exit(1);
    }
    printf("  [2/5] Independently rebuilt exact automaton (W=%d, R=%d): %d states, %lld edges (MATCH!)\n", W, R, v_nstates, nedges);
}

typedef struct {
    int W, R, n_states, n_walsh;
    uint64_t px, qx, pt, qt;
    int pg, qg;
    uint32_t masks[16];
    int64_t th_num[16], th_den;
} Cert;

/* Full overflow-proof BigU + u256 verification. Returns 0 on PASS, nonzero error code on REJECT:
 *   1: non-positive v[i]
 *   2: exponent check t^(2q)*x^p > 1 failed
 *   3: prefix convergence t*x*exp(sum|th|) < 1 failed
 *   4: Collatz-Wielandt A*v < v failed
 *   5: invalid Walsh mask or parameter invariant (e.g. x >= 1, odd/zero/duplicate/out-of-range mask)
 *   6: exponential range/overflow error
 */
static int verify_cert(const Cert *c, const int64_t *v, int quiet) {
    /* 0. Strict parameter & Walsh mask invariants */
    if (c->W < 1 || c->W > 5 || c->R < 1 || c->R > 5 || c->n_states != v_nstates) {
        if (!quiet) printf("  [FAIL] Invalid automaton parameters (W=%d, R=%d, n=%d)\n", c->W, c->R, c->n_states);
        return 5;
    }
    if (c->px == 0 || c->qx == 0 || c->px >= c->qx) {
        if (!quiet) printf("  [FAIL] Parameter x=%llu/%llu violates strict 0 < x < 1!\n",
                           (unsigned long long)c->px, (unsigned long long)c->qx);
        return 5;
    }
    if (c->pt == 0 || c->qt == 0 || c->pt <= c->qt || c->pg <= 0 || c->qg <= 0 || c->th_den <= 0) {
        if (!quiet) printf("  [FAIL] Invalid positive rational parameters (t, gamma, theta_den)\n");
        return 5;
    }
    if (c->n_walsh < 0 || c->n_walsh > 16) {
        if (!quiet) printf("  [FAIL] Invalid n_walsh=%d\n", c->n_walsh);
        return 5;
    }
    uint32_t span_lim = 1u << (c->R + 1);
    for (int w = 0; w < c->n_walsh; w++) {
        uint32_t m = c->masks[w];
        if (m == 0 || (__builtin_popcount(m) & 1) != 0 || (m & 1u) == 0 || m >= span_lim) {
            if (!quiet) printf("  [FAIL] Invalid Walsh mask[%d]=%u (require nonzero, even popcount, bit0=1, < %u)\n",
                               w, m, span_lim);
            return 5;
        }
        for (int u = 0; u < w; u++) {
            if (c->masks[u] == m) {
                if (!quiet) printf("  [FAIL] Duplicate Walsh mask %u\n", m);
                return 5;
            }
        }
    }

    /* 1. Strict positivity of v[0..n-1] */
    for (int i = 0; i < c->n_states; i++) {
        if (v[i] < 1) {
            if (!quiet) printf("  [FAIL] Non-positive v[%d] = %lld\n", i, (long long)v[i]);
            return 1;
        }
    }

    /* 2. Exact big-integer exponent inequality: t^(2*qg) * x^(pg) > 1 */
    if (!check_exponent_exact_int(c->pt, c->qt, c->px, c->qx, c->pg, c->qg)) {
        if (!quiet) printf("  [FAIL] Exact integer exponent check t^(2q)*x^p > 1 FAILED!\n");
        return 2;
    }

    /* 3. Overflow-proof BigU prefix convergence check: pt * px * exp_abs_ub < qt * qx * SCALE_W */
    int64_t sum_abs_num = 0;
    for (int w = 0; w < c->n_walsh; w++) {
        int64_t av = (c->th_num[w] < 0) ? -c->th_num[w] : c->th_num[w];
        if (av > INT64_MAX - sum_abs_num) return 6;
        sum_abs_num += av;
    }
    BigU *exp_abs_ub = (BigU *)malloc(sizeof(BigU));
    BigU *pref_lhs   = (BigU *)malloc(sizeof(BigU));
    BigU *pref_rhs   = (BigU *)malloc(sizeof(BigU));
    if (!exp_abs_ub || !pref_lhs || !pref_rhs) { fprintf(stderr, "FATAL: OOM\n"); exit(1); }
    if (!exp_rat_scaled_ub_big(sum_abs_num, c->th_den, exp_abs_ub)) {
        free(exp_abs_ub); free(pref_lhs); free(pref_rhs);
        if (!quiet) printf("  [FAIL] Prefix exponential argument out of |u|<=1/2 bound!\n");
        return 6;
    }
    big_copy(pref_lhs, exp_abs_ub);
    big_mul_u64(pref_lhs, c->pt);
    big_mul_u64(pref_lhs, c->px);

    big_from_u128(pref_rhs, SCALE_W);
    big_mul_u64(pref_rhs, c->qt);
    big_mul_u64(pref_rhs, c->qx);
    int pref_ok = (big_cmp(pref_lhs, pref_rhs) < 0);
    free(exp_abs_ub); free(pref_lhs); free(pref_rhs);
    if (!pref_ok) {
        if (!quiet) printf("  [FAIL] Exact BigU prefix convergence t*x*exp(sum|th|) < 1 FAILED!\n");
        return 3;
    }

    /* 4. Overflow-proof exact BigU transition weights W_ub[xy][op] >= ceil(SCALE_W * w)!
     *    COMPLETELY ELIMINATES the Wave-13 signed __int128 overflow on substitution edges! */
    u128 W_ub[1024][8];
    BigU *ex_ub = (BigU *)malloc(sizeof(BigU));
    BigU *num_f = (BigU *)malloc(sizeof(BigU));
    BigU *den_f = (BigU *)malloc(sizeof(BigU));
    BigU *q_ub  = (BigU *)malloc(sizeof(BigU));
    if (!ex_ub || !num_f || !den_f || !q_ub) { fprintf(stderr, "FATAL: OOM\n"); exit(1); }

    for (int xh = 0; xh < (1 << (c->R - 1)); xh++) {
        uint32_t xw = (uint32_t)(xh << 1);
        for (int yw = 0; yw < (1 << c->R); yw++) {
            int idx = (xh << c->R) | yw;
            for (int op = 0; op < 8; op++) {
                uint32_t xf = (xw << 1) | (uint32_t)(E_DX[op] ? E_XB[op] : 0);
                uint32_t yf = ((uint32_t)yw << 1) | (uint32_t)(E_DY[op] ? E_YB[op] : 0);
                int64_t dot_num = 0;
                for (int w = 0; w < c->n_walsh; w++) {
                    int dw = 0;
                    if (E_DX[op]) dw += (__builtin_parity(xf & c->masks[w]) ? -1 : 1);
                    if (E_DY[op]) dw += (__builtin_parity(yf & c->masks[w]) ? -1 : 1);
                    dot_num += (int64_t)dw * c->th_num[w];
                }
                if (!exp_rat_scaled_ub_big(dot_num, c->th_den, ex_ub)) {
                    free(ex_ub); free(num_f); free(den_f); free(q_ub);
                    return 6;
                }
                int deg = E_DX[op] + E_DY[op];
                big_copy(num_f, ex_ub);
                big_from_u64(den_f, 1);
                for (int k = 0; k < deg; k++) {
                    big_mul_u64(num_f, c->pt);
                    big_mul_u64(den_f, 2);
                    big_mul_u64(den_f, c->qt);
                }
                if (E_COST[op]) {
                    big_mul_u64(num_f, c->px);
                    big_mul_u64(den_f, c->qx);
                }
                big_div_big_ceil(num_f, den_f, q_ub);
                u128 w_val = 0;
                if (!big_to_u128(q_ub, &w_val) || w_val == 0) {
                    free(ex_ub); free(num_f); free(den_f); free(q_ub);
                    if (!quiet) printf("  [FAIL] W_ub[%d][%d] invalid or exceeds u128!\n", idx, op);
                    return 6;
                }
                W_ub[idx][op] = w_val;
            }
        }
    }
    free(ex_ub); free(num_f); free(den_f); free(q_ub);

    /* 5. Exact unsigned u256 Collatz-Wielandt check: sum_op W_ub[xy_i][op]*v[nxt] < SCALE_W*v[i] */
    long long violations = 0;
    u128 min_slack_num = ((u128)1 << 120);
    int worst_i = -1;
    #pragma omp parallel
    {
        long long lv = 0;
        u128 lmin = ((u128)1 << 120);
        int lwi = -1;
        #pragma omp for schedule(static)
        for (int i = 0; i < c->n_states; i++) {
            const VNode *nd = &vnodes[i];
            const u128 *wu = W_ub[nd->xy];
            u256 lhs = u256_zero();
            for (int op = 0; op < 8; op++) {
                int j = nd->nxt[op];
                if (j >= 0) {
                    lhs = u256_add(lhs, u256_mul_u128(wu[op], (u128)(uint64_t)v[j]));
                }
            }
            u256 rhs = u256_mul_u128(SCALE_W, (u128)(uint64_t)v[i]);
            if (u256_cmp(lhs, rhs) >= 0) {
                lv++;
            } else {
                u256 slack = u256_sub(rhs, lhs);
                u128 rel = (slack.hi == 0) ? (slack.lo / (u128)(uint64_t)v[i]) : ((u128)1 << 120);
                if (rel < lmin) { lmin = rel; lwi = i; }
            }
        }
        #pragma omp critical
        {
            violations += lv;
            if (lmin < min_slack_num) { min_slack_num = lmin; worst_i = lwi; }
        }
    }
    if (violations > 0) {
        if (!quiet) printf("  [FAIL] Exact BigU+u256 Collatz-Wielandt A*v < v FAILED: %lld violations!\n", violations);
        return 4;
    }
    if (!quiet) {
        printf("  [3/5] Exact BigU exponent & Walsh-mask & prefix checks: (%llu/%llu)^(2*%d) * (%llu/%llu)^%d > 1 [PASS!]\n",
               (unsigned long long)c->pt, (unsigned long long)c->qt, c->qg,
               (unsigned long long)c->px, (unsigned long long)c->qx, c->pg);
        printf("  [4/5] Exact BigU+u256 Collatz-Wielandt check: ALL %d rows satisfy A*v < v! "
               "(0 violations, W_ub[0][2]=%llu > 0, min rel slack = %llu / 10^15 @ i=%d)\n",
               c->n_states, (unsigned long long)W_ub[0][2], (unsigned long long)min_slack_num, worst_i);
    }
    return 0;
}

static uint64_t parse_u64(const char *buf, const char *key) {
    const char *p = strstr(buf, key);
    if (!p) { fprintf(stderr, "Missing key %s\n", key); exit(1); }
    p = strchr(p, ':');
    if (!p) { fprintf(stderr, "Malformed key %s\n", key); exit(1); }
    p++;
    while (*p == ' ' || *p == '"') p++;
    return strtoull(p, NULL, 10);
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s <cert.json> <v.bin> [--skip-nc]\n", argv[0]);
        return 1;
    }
    int skip_nc = (argc >= 4 && strcmp(argv[3], "--skip-nc") == 0);
    printf("=== Hardened Engine 1 (v1.1): Standalone Zero-Float C99 BigU+u256 Certifier for C_91a LB ===\n");

    FILE *fj = fopen(argv[1], "rb");
    if (!fj) { fprintf(stderr, "Cannot open %s\n", argv[1]); return 1; }
    fseek(fj, 0, SEEK_END); long sz = ftell(fj); fseek(fj, 0, SEEK_SET);
    if (sz <= 0) { fprintf(stderr, "Empty cert JSON\n"); fclose(fj); return 1; }
    char *buf = (char *)malloc((size_t)sz + 1);
    size_t nr = fread(buf, 1, (size_t)sz, fj); buf[nr] = '\0'; fclose(fj);

    Cert c; memset(&c, 0, sizeof(c));
    c.W = (int)parse_u64(buf, "\"W_DEP\"");
    c.R = (int)parse_u64(buf, "\"R_WIN\"");
    c.n_states = (int)parse_u64(buf, "\"n_states\"");
    c.n_walsh = (int)parse_u64(buf, "\"n_walsh\"");
    c.px = parse_u64(buf, "\"x_num\""); c.qx = parse_u64(buf, "\"x_den\"");
    c.pt = parse_u64(buf, "\"t_num\""); c.qt = parse_u64(buf, "\"t_den\"");
    c.pg = (int)parse_u64(buf, "\"gamma_num\""); c.qg = (int)parse_u64(buf, "\"gamma_den\"");
    c.th_den = (int64_t)parse_u64(buf, "\"theta_den\"");
    if (c.n_walsh < 0 || c.n_walsh > 16) { fprintf(stderr, "Invalid n_walsh=%d\n", c.n_walsh); free(buf); return 1; }
    const char *p = strchr(strstr(buf, "\"walsh_masks\""), '[') + 1;
    for (int w = 0; w < c.n_walsh; w++) { c.masks[w] = (uint32_t)strtoul(p, (char **)&p, 10); while (*p == ',' || *p == ' ') p++; }
    p = strchr(strstr(buf, "\"theta_num\""), '[') + 1;
    for (int w = 0; w < c.n_walsh; w++) { c.th_num[w] = strtoll(p, (char **)&p, 10); while (*p == ',' || *p == ' ') p++; }
    free(buf);

    FILE *fv = fopen(argv[2], "rb");
    if (!fv) { fprintf(stderr, "Cannot open v.bin: %s\n", argv[2]); return 1; }
    fseek(fv, 0, SEEK_END); long vsz = ftell(fv); fseek(fv, 0, SEEK_SET);
    size_t expected_vsz = (size_t)c.n_states * sizeof(int64_t);
    if (vsz < 0 || (size_t)vsz != expected_vsz) {
        fprintf(stderr, "FATAL: v.bin size %ld != expected %zu\n", vsz, expected_vsz);
        fclose(fv); return 1;
    }
    int64_t *v = (int64_t *)malloc(expected_vsz);
    if (!v || fread(v, sizeof(int64_t), (size_t)c.n_states, fv) != (size_t)c.n_states) {
        fprintf(stderr, "Cannot read v.bin\n"); fclose(fv); free(v); return 1;
    }
    fclose(fv);

    audit_soundness(c.W, c.R);
    rebuild_graph(c.W, c.R, c.n_states);

    int rc = verify_cert(&c, v, 0);
    if (rc != 0) {
        fprintf(stderr, "FATAL: Main certificate REJECTED (error code %d)!\n", rc);
        free(v); free(vnodes);
        return 1;
    }

    if (!skip_nc) {
        printf("  [5/5] Running 6/6 Hardened Adversarial Negative Controls...\n");
        int nc_pass = 0;
        /* NC1: Claimed false gamma_LB raised by +1/1000 */
        Cert nc1 = c; nc1.pg += nc1.qg / 1000 + 1;
        if (verify_cert(&nc1, v, 1) == 2) { printf("    [PASS] NC1 (false higher gamma) REJECTED!\n"); nc_pass++; }
        /* NC2: Non-positive entry v[0] = 0 */
        int64_t save_v0 = v[0]; v[0] = 0;
        if (verify_cert(&c, v, 1) == 1) { printf("    [PASS] NC2 (non-positive v[0]=0) REJECTED!\n"); nc_pass++; }
        v[0] = save_v0;
        /* NC3: Inflated t (+0.1% => rho > 1) */
        Cert nc3 = c; nc3.pt += nc3.qt / 1000;
        if (verify_cert(&nc3, v, 1) == 4) { printf("    [PASS] NC3 (inflated t => rho > 1) REJECTED!\n"); nc_pass++; }
        /* NC4: Corrupted Walsh tilt theta[0] (+5%) */
        Cert nc4 = c; nc4.th_num[0] += nc4.th_den / 20;
        if (verify_cert(&nc4, v, 1) == 4) { printf("    [PASS] NC4 (corrupted Walsh tilt) REJECTED!\n"); nc_pass++; }
        /* NC5: Illegal Walsh mask (odd popcount mask=1, breaking bit-complement quotient) */
        Cert nc5 = c; nc5.masks[0] = 1u;
        if (verify_cert(&nc5, v, 1) == 5) { printf("    [PASS] NC5 (odd-popcount Walsh mask) REJECTED!\n"); nc_pass++; }
        /* NC6: Illegal x >= 1 (px = qx, invalidating x^{d_E} >= x^{gamma*n}) */
        Cert nc6 = c; nc6.px = nc6.qx;
        if (verify_cert(&nc6, v, 1) == 5) { printf("    [PASS] NC6 (invalid x >= 1) REJECTED!\n"); nc_pass++; }

        if (nc_pass != 6) {
            fprintf(stderr, "FATAL: Only %d/6 negative controls rejected!\n", nc_pass);
            free(v); free(vnodes);
            return 1;
        }
    }

    printf("\nC91A_ENGINE1_HARDENED_V1_1_CERTIFIED_OK (C_91a >= %d/%d, %d states, %s, ZERO FLOATS, OVERFLOW-PROOF BigU+u256!)\n",
           c.pg, c.qg, c.n_states, skip_nc ? "skip-nc" : "6/6 NC rejected");
    free(v); free(vnodes);
    return 0;
}
