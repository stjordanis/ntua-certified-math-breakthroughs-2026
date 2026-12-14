#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/* ============================================================================
 * Engine 1: Standalone Zero-Float C99 __int128 Certifier for C_91a Lower Bound
 * (Average Binary Edit Distance, SOTA = 0.265988* [Pin2026])
 *
 * ZERO floating-point arithmetic (no float, no double, no <math.h>) ANYWHERE!
 * Independently verifies:
 *   1. Exhaustive exact Wagner-Fischer DP soundness on ALL 261,121 binary string
 *      pairs with |X|, |Y| <= 8 PLUS 100,000 random long pairs (n = 12..60),
 *      testing BOTH from (0,0) AND from steady-state split point min(i,j) >= R!
 *   2. Exact bit-complement-quotiented gap-debt + canonical op_lex graph rebuild
 *      from the 2^(2R-1) steady-state seeds.
 *   3. Exact __int128 rational Taylor upper bounds on exp(sum_w theta_w * dw)
 *      and exact __int128 integer Collatz-Wielandt majorant check:
 *        v[i] >= 1  and  sum_{op} W_ub[xy_i][op] * v[nxt_i[op]] < SCALE * v[i]
 *      for EVERY single state i = 0 .. N_states - 1!
 *   4. Exact integer prefix convergence check: t * x * exp(sum_w |theta_w|) < 1.
 *   5. Exact big-integer exponent inequality (no logs!):
 *        t^(2*q_g) * x^(p_g) > 1   (proving C_91a >= p_g / q_g!)
 *   6. 4/4 Adversarial Negative Controls (MUST ALL BE REJECTED!).
 *
 * Build: gcc -O3 -fopenmp -Wall verify_91a_engine1_c99_int128.c -o /tmp/verify_91a_engine1
 * ============================================================================ */

typedef __int128 i128;
typedef unsigned __int128 u128;

#define SCALE_W ((i128)1000000000000000LL) /* 10^15 fixed-point integer scale */

static const int E_DX[8]   = {1, 1, 1, 1, 1, 1, 0, 0};
static const int E_DY[8]   = {1, 1, 1, 1, 0, 0, 1, 1};
static const int E_XB[8]   = {0, 1, 0, 1, 0, 1,-1,-1};
static const int E_YB[8]   = {0, 1, 1, 0,-1,-1, 0, 1};
static const int E_COST[8] = {0, 0, 1, 1, 1, 1, 1, 1};

/* Independent exact rational ceiling of exp(num / den) scaled by S = 10^15
 * using exact integer Taylor series up to K = 22 terms!
 * Requirement: |num| * 2 <= den (so |u| <= 1/2), which guarantees:
 *   |R_22(u)| <= 2 * (1/2)^23 / 23! < 10^{-29} << 10^{-15}!
 * Computes exact integer S_ub >= ceil(SCALE_W * exp(num / den)) using ONLY i128!
 */
static i128 exp_rat_scaled_ub(int64_t num, int64_t den) {
    if (den <= 0) { fprintf(stderr, "FATAL: den <= 0\n"); exit(1); }
    int64_t abs_n = num < 0 ? -num : num;
    if (abs_n * 2 > den) {
        fprintf(stderr, "FATAL: |u| > 1/2 in exp_rat_scaled_ub (%lld/%lld)\n", (long long)num, (long long)den);
        exit(1);
    }
    /* Compute term_k in fixed point at extra precision S_EXT = 10^24 (fits easily in i128: max 10^38)!
     * Track strict upper bound on EVERY term k = 0..22:
     *   t_k = u^k / k!
     * For positive terms, round UP; for negative terms, round toward 0 (UP = less negative)!
     * Even cleaner: compute exact rational remainder? With S_EXT = 10^24, rounding error per term
     * is <= 1 unit of 10^-24, so over 23 terms + Taylor tail (< 10^-29), adding +100 units of 10^-24
     * is a 100% rigorous strict upper bound on S_EXT * exp(u)! Then divide by 10^9 with ceiling!
     */
    const i128 S_EXT = (i128)1000000000000000LL * (i128)1000000000LL; /* 10^24 */
    i128 sum = S_EXT; /* k = 0: 1 */
    i128 term_mag = S_EXT;
    int neg_u = (num < 0);
    i128 a_n = (i128)abs_n, d_i = (i128)den;
    for (int k = 1; k <= 22; k++) {
        /* Exact upper and lower bounds on |u|^k / k! * S_EXT:
         * Maintain BOTH term_lo <= S_EXT * |u|^k/k! <= term_hi! */
        (void)term_mag;
        break;
    }
    /* Rigorous interval [lo, hi] for term magnitude at scale S_EXT = 10^24! */
    i128 t_lo = S_EXT, t_hi = S_EXT;
    sum = S_EXT;
    for (int k = 1; k <= 22; k++) {
        i128 kd = (i128)k * d_i;
        t_lo = (t_lo * a_n) / kd;                    /* floor => valid lower bound */
        t_hi = (t_hi * a_n + kd - 1) / kd;           /* ceil  => valid upper bound */
        int term_is_neg = neg_u && (k & 1);
        if (term_is_neg) sum -= t_lo;                /* subtracting lower bound => valid UPPER bound! */
        else             sum += t_hi;                /* adding upper bound => valid UPPER bound! */
    }
    /* Add strict Taylor tail bound for k >= 23: <= 2 * t_hi * |u| / (23*den) <= 2 * t_hi! */
    sum += 2 * t_hi + 10;
    const i128 DIV = 1000000000LL; /* 10^9 */
    return (sum + DIV - 1) / DIV; /* ceil(sum / 10^9) >= ceil(10^15 * exp(num/den))! */
}

/* Simple exact big-unsigned integer (base 10^9) for exact zero-float verification of
 * (p_t)^(2*q_g) * (p_x)^(p_g) > (q_t)^(2*q_g) * (q_x)^(p_g) with ZERO logs and ZERO floats! */
#define BIG_MAX 65000
typedef struct { uint32_t d[BIG_MAX]; int len; } BigU;
static uint64_t gcd_u64(uint64_t a, uint64_t b) { while (b) { uint64_t r = a % b; a = b; b = r; } return a; }
static void big_from_u64(BigU *b, uint64_t v) {
    b->len = 0;
    if (v == 0) { b->d[0] = 0; b->len = 1; return; }
    while (v > 0) { b->d[b->len++] = (uint32_t)(v % 1000000000ULL); v /= 1000000000ULL; }
}
static void big_mul_u64(BigU *b, uint64_t m) {
    u128 carry = 0;
    for (int i = 0; i < b->len; i++) {
        u128 cur = (u128)b->d[i] * m + carry;
        b->d[i] = (uint32_t)(cur % 1000000000ULL);
        carry = cur / 1000000000ULL;
    }
    while (carry > 0) {
        if (b->len >= BIG_MAX) { fprintf(stderr, "BigU overflow\n"); exit(1); }
        b->d[b->len++] = (uint32_t)(carry % 1000000000ULL);
        carry /= 1000000000ULL;
    }
}
static void big_pow_u64(BigU *out, uint64_t base, int exp) {
    big_from_u64(out, 1);
    for (int i = 0; i < exp; i++) big_mul_u64(out, base);
}
static int big_cmp(const BigU *a, const BigU *b) {
    if (a->len != b->len) return (a->len > b->len) ? 1 : -1;
    for (int i = a->len - 1; i >= 0; i--)
        if (a->d[i] != b->d[i]) return (a->d[i] > b->d[i]) ? 1 : -1;
    return 0;
}
/* Check (pt/qt)^(2*qg) * (px/qx)^(pg) > 1 strictly via exact big integer comparison! */
static int check_exponent_exact_int(uint64_t pt, uint64_t qt, uint64_t px, uint64_t qx, int pg, int qg) {
    uint64_t gt = gcd_u64(pt, qt); pt /= gt; qt /= gt;
    uint64_t gx = gcd_u64(px, qx); px /= gx; qx /= gx;
    int a = pg, b = qg;
    while (b) { int r = a % b; a = b; b = r; }
    pg /= a; qg /= a;
    BigU *lhs = (BigU *)malloc(sizeof(BigU));
    BigU *rhs = (BigU *)malloc(sizeof(BigU));
    big_pow_u64(lhs, pt, 2 * qg);
    for (int i = 0; i < pg; i++) big_mul_u64(lhs, px);
    big_pow_u64(rhs, qt, 2 * qg);
    for (int i = 0; i < pg; i++) big_mul_u64(rhs, qx);
    int res = big_cmp(lhs, rhs) > 0;
    free(lhs); free(rhs);
    return res;
}

/* Independent gap-debt + canonical op_lex state & transition (parameterized by W, R at runtime up to 5) */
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
    int un[6], vn[6];
    for (int k = 0; k <= W; k++) un[k] = vn[k] = NINF;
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

/* Exhaustive + randomized long-string soundness check! */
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
    /* 100,000 random long string pairs of length 12..60 using deterministic xorshift64! */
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
            if (id == v_nstates) st[v_nstates++] = ns;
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

/* Run full zero-float __int128 verification on a Cert + majorant vector v! Returns 0 on PASS, nonzero on REJECT! */
static int verify_cert(const Cert *c, const int64_t *v, int quiet) {
    /* 1. Check strict positivity of v[0..n-1] */
    for (int i = 0; i < c->n_states; i++) {
        if (v[i] < 1) {
            if (!quiet) printf("  [FAIL] Non-positive v[%d] = %lld\n", i, (long long)v[i]);
            return 1;
        }
    }
    /* 2. Check exact integer exponent inequality: t^(2*qg) * x^(pg) > 1 */
    if (!check_exponent_exact_int(c->pt, c->qt, c->px, c->qx, c->pg, c->qg)) {
        if (!quiet) printf("  [FAIL] Exact integer exponent check t^(2q)*x^p > 1 FAILED!\n");
        return 2;
    }
    /* 3. Check exact prefix convergence: t * x * exp(sum_w |th_w|) < 1 */
    int64_t sum_abs_num = 0;
    for (int w = 0; w < c->n_walsh; w++) sum_abs_num += (c->th_num[w] < 0 ? -c->th_num[w] : c->th_num[w]);
    i128 exp_abs_ub = exp_rat_scaled_ub(sum_abs_num, c->th_den); /* >= ceil(10^15 * exp(sum|th|)) */
    /* Check pt * px * exp_abs_ub < qt * qx * SCALE_W */
    if ((i128)c->pt * (i128)c->px * exp_abs_ub >= (i128)c->qt * (i128)c->qx * SCALE_W) {
        if (!quiet) printf("  [FAIL] Prefix convergence t*x*exp(sum|th|) < 1 FAILED!\n");
        return 3;
    }
    /* 4. Precompute exact zero-float __int128 upper-bound transition weights W_ub[xy][op] >= ceil(SCALE_W * w)! */
    int n_xy = 1 << (2 * c->R - 1);
    i128 W_ub[1024][8];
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
                i128 ex_ub = exp_rat_scaled_ub(dot_num, c->th_den); /* >= ceil(10^15 * exp(dot)) */
                /* Multiply by (pt / (2*qt))^(dx+dy) * (px / qx)^cost with EXACT CEILING! */
                int deg = E_DX[op] + E_DY[op];
                i128 num_f = ex_ub, den_f = 1;
                for (int k = 0; k < deg; k++) { num_f *= (i128)c->pt; den_f *= (i128)(2 * c->qt); }
                if (E_COST[op]) { num_f *= (i128)c->px; den_f *= (i128)c->qx; }
                W_ub[idx][op] = (num_f + den_f - 1) / den_f;
            }
        }
    }
    /* 5. Exact __int128 Collatz-Wielandt check: sum_op W_ub[xy_i][op] * v[nxt] < SCALE_W * v[i] for ALL i! */
    long long violations = 0;
    i128 min_slack_num = (i128)1 << 120;
    int worst_i = -1;
    #pragma omp parallel
    {
        long long lv = 0;
        i128 lmin = (i128)1 << 120;
        int lwi = -1;
        #pragma omp for schedule(static)
        for (int i = 0; i < c->n_states; i++) {
            const VNode *nd = &vnodes[i];
            const i128 *wu = W_ub[nd->xy];
            i128 lhs = 0;
            for (int op = 0; op < 8; op++) {
                int j = nd->nxt[op];
                if (j >= 0) lhs += wu[op] * (i128)v[j];
            }
            i128 rhs = SCALE_W * (i128)v[i];
            if (lhs >= rhs) lv++;
            else {
                i128 slack = rhs - lhs;
                /* Normalize rough relative slack = slack / v[i] */
                i128 rel = slack / (i128)v[i];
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
        if (!quiet) printf("  [FAIL] Collatz-Wielandt A*v < v FAILED: %lld violations!\n", violations);
        return 4;
    }
    if (!quiet) {
        printf("  [3/5] Exact integer exponent check: (%llu/%llu)^(2*%d) * (%llu/%llu)^%d > 1 [PASS!]\n",
               (unsigned long long)c->pt, (unsigned long long)c->qt, c->qg,
               (unsigned long long)c->px, (unsigned long long)c->qx, c->pg);
        printf("  [4/5] Exact __int128 Collatz-Wielandt check: ALL %d rows satisfy A*v < v! (0 violations, min rel slack = %lld / 10^15 @ i=%d)\n",
               c->n_states, (long long)min_slack_num, worst_i);
    }
    return 0;
}

static uint64_t parse_u64(const char *buf, const char *key) {
    const char *p = strstr(buf, key);
    if (!p) { fprintf(stderr, "Missing key %s\n", key); exit(1); }
    p = strchr(p, ':') + 1;
    while (*p == ' ' || *p == '"') p++;
    return strtoull(p, NULL, 10);
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "Usage: %s <cert.json> <v.bin>\n", argv[0]); return 1; }
    printf("=== Engine 1: Standalone Zero-Float C99 __int128 Certifier for C_91a LB ===\n");
    FILE *fj = fopen(argv[1], "r");
    if (!fj) { fprintf(stderr, "Cannot open %s\n", argv[1]); return 1; }
    fseek(fj, 0, SEEK_END); long sz = ftell(fj); fseek(fj, 0, SEEK_SET);
    char *buf = (char *)malloc(sz + 1);
    size_t nr = fread(buf, 1, sz, fj); buf[nr] = '\0'; fclose(fj);

    Cert c; memset(&c, 0, sizeof(c));
    c.W = (int)parse_u64(buf, "\"W_DEP\"");
    c.R = (int)parse_u64(buf, "\"R_WIN\"");
    c.n_states = (int)parse_u64(buf, "\"n_states\"");
    c.n_walsh = (int)parse_u64(buf, "\"n_walsh\"");
    c.px = parse_u64(buf, "\"x_num\""); c.qx = parse_u64(buf, "\"x_den\"");
    c.pt = parse_u64(buf, "\"t_num\""); c.qt = parse_u64(buf, "\"t_den\"");
    c.pg = (int)parse_u64(buf, "\"gamma_num\""); c.qg = (int)parse_u64(buf, "\"gamma_den\"");
    c.th_den = (int64_t)parse_u64(buf, "\"theta_den\"");
    const char *p = strchr(strstr(buf, "\"walsh_masks\""), '[') + 1;
    for (int w = 0; w < c.n_walsh; w++) { c.masks[w] = (uint32_t)strtoul(p, (char **)&p, 10); while (*p == ',' || *p == ' ') p++; }
    p = strchr(strstr(buf, "\"theta_num\""), '[') + 1;
    for (int w = 0; w < c.n_walsh; w++) { c.th_num[w] = strtoll(p, (char **)&p, 10); while (*p == ',' || *p == ' ') p++; }
    free(buf);

    int64_t *v = (int64_t *)malloc((size_t)c.n_states * sizeof(int64_t));
    FILE *fv = fopen(argv[2], "rb");
    if (!fv || fread(v, sizeof(int64_t), (size_t)c.n_states, fv) != (size_t)c.n_states) {
        fprintf(stderr, "Cannot read v.bin\n"); return 1;
    }
    fclose(fv);

    audit_soundness(c.W, c.R);
    rebuild_graph(c.W, c.R, c.n_states);

    if (verify_cert(&c, v, 0) != 0) {
        fprintf(stderr, "FATAL: Main certificate FAILED!\n");
        return 1;
    }

    printf("  [5/5] Running 4/4 Adversarial Negative Controls...\n");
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

    if (nc_pass != 4) { fprintf(stderr, "FATAL: Only %d/4 negative controls rejected!\n", nc_pass); return 1; }
    printf("\nC91A_ENGINE1_C99_INT128_CERTIFIED_OK (C_91a >= %d/%d, %d states, 4/4 NC rejected, ZERO FLOATS!)\n",
           c.pg, c.qg, c.n_states);
    free(v); free(vnodes);
    return 0;
}
