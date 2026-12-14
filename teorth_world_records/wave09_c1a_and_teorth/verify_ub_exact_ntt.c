#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/*
 * Independent Zero-Float Exact Upper-Bound Verifier #1:
 *   4-prime 53..56-bit NTT (2^50 | p-1) + exact 256-bit Garner CRT
 *   + direct O(N) exact integer re-sum at argmax lag
 *   + exact sum conservation check: sum_k (w*w)_k == S^2.
 * Zero floating-point types or operations anywhere in the binary.
 */

typedef unsigned __int128 u128;

static const uint64_t PRIMES[4] = {
    7881299347898369ULL,
    30399297484750849ULL,
    31525197391593473ULL,
    38280596832649217ULL
};
static const uint64_t ROOTS[4] = {6ULL, 11ULL, 3ULL, 3ULL};

typedef struct { uint64_t w[4]; } u256;

static inline u256 u256_zero(void) { u256 r = {{0,0,0,0}}; return r; }
static inline u256 u256_from_u64(uint64_t x) { u256 r = {{x,0,0,0}}; return r; }

static inline int u256_cmp(u256 a, u256 b) {
    for (int i = 3; i >= 0; i--) {
        if (a.w[i] < b.w[i]) return -1;
        if (a.w[i] > b.w[i]) return 1;
    }
    return 0;
}

static inline u256 u256_add(u256 a, u256 b) {
    u256 r;
    u128 carry = 0;
    for (int i = 0; i < 4; i++) {
        u128 s = (u128)a.w[i] + b.w[i] + carry;
        r.w[i] = (uint64_t)s;
        carry = s >> 64;
    }
    return r;
}

static inline u256 u256_mul_u64(u256 a, uint64_t b) {
    u256 r;
    u128 carry = 0;
    for (int i = 0; i < 4; i++) {
        u128 p = (u128)a.w[i] * b + carry;
        r.w[i] = (uint64_t)p;
        carry = p >> 64;
    }
    return r;
}

static void u256_to_dec(u256 x, char *buf) {
    char tmp[100];
    int len = 0;
    if (x.w[0]==0 && x.w[1]==0 && x.w[2]==0 && x.w[3]==0) {
        buf[0] = '0'; buf[1] = '\0'; return;
    }
    while (x.w[0] || x.w[1] || x.w[2] || x.w[3]) {
        u128 rem = 0;
        for (int i = 3; i >= 0; i--) {
            u128 cur = (rem << 64) | x.w[i];
            x.w[i] = (uint64_t)(cur / 1000000000ULL);
            rem = cur % 1000000000ULL;
        }
        uint64_t chunk = (uint64_t)rem;
        int more = (x.w[0] || x.w[1] || x.w[2] || x.w[3]);
        for (int k = 0; k < 9; k++) {
            tmp[len++] = (char)('0' + (chunk % 10));
            chunk /= 10;
            if (!more && chunk == 0) break;
        }
    }
    for (int i = 0; i < len; i++) buf[i] = tmp[len - 1 - i];
    buf[len] = '\0';
}

static inline uint64_t mul_mod(uint64_t a, uint64_t b, uint64_t mod) {
    return (uint64_t)(((u128)a * b) % mod);
}

static uint64_t pow_mod(uint64_t a, uint64_t e, uint64_t mod) {
    uint64_t r = 1;
    a %= mod;
    while (e) {
        if (e & 1) r = mul_mod(r, a, mod);
        a = mul_mod(a, a, mod);
        e >>= 1;
    }
    return r;
}

static void ntt(uint64_t *a, size_t n, uint64_t mod, uint64_t root, int invert) {
    for (size_t i = 1, j = 0; i < n; i++) {
        size_t bit = n >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) { uint64_t t = a[i]; a[i] = a[j]; a[j] = t; }
    }
    for (size_t len = 2; len <= n; len <<= 1) {
        uint64_t wlen = pow_mod(root, (mod - 1) / len, mod);
        if (invert) wlen = pow_mod(wlen, mod - 2, mod);
        size_t half = len >> 1;
        for (size_t i = 0; i < n; i += len) {
            uint64_t w = 1;
            for (size_t j = 0; j < half; j++) {
                uint64_t u = a[i + j];
                uint64_t v = mul_mod(a[i + j + half], w, mod);
                uint64_t s = u + v; if (s >= mod) s -= mod;
                uint64_t d = (u >= v) ? (u - v) : (u + mod - v);
                a[i + j] = s;
                a[i + j + half] = d;
                w = mul_mod(w, wlen, mod);
            }
        }
    }
    if (invert) {
        uint64_t inv_n = pow_mod((uint64_t)n, mod - 2, mod);
        for (size_t i = 0; i < n; i++) a[i] = mul_mod(a[i], inv_n, mod);
    }
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <raw_i64le_file>\n", argv[0]);
        return 2;
    }
    FILE *fp = fopen(argv[1], "rb");
    if (!fp) { perror("fopen"); return 2; }
    fseek(fp, 0, SEEK_END);
    long fsz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    if (fsz <= 0 || (fsz % 8) != 0) { fprintf(stderr, "Invalid file size %ld\n", fsz); return 2; }
    size_t N = (size_t)(fsz / 8);
    int64_t *raw = (int64_t *)malloc(N * sizeof(int64_t));
    if (!raw || fread(raw, sizeof(int64_t), N, fp) != N) { fprintf(stderr, "Read error\n"); return 2; }
    fclose(fp);

    size_t zeros = 0;
    uint64_t max_w = 0;
    u128 S = 0;
    for (size_t i = 0; i < N; i++) {
        if (raw[i] < 0) { fprintf(stderr, "NEGATIVE WEIGHT at i=%zu\n", i); return 3; }
        uint64_t v = (uint64_t)raw[i];
        if (v == 0) zeros++;
        if (v > max_w) max_w = v;
        S += v;
    }

    size_t M = 1;
    while (M < 2 * N) M <<= 1;
    uint64_t *res[4];
    for (int p = 0; p < 4; p++) {
        res[p] = (uint64_t *)calloc(M, sizeof(uint64_t));
        if (!res[p]) { fprintf(stderr, "OOM\n"); return 2; }
        uint64_t mod = PRIMES[p];
        for (size_t i = 0; i < N; i++) res[p][i] = ((uint64_t)raw[i]) % mod;
        ntt(res[p], M, mod, ROOTS[p], 0);
        for (size_t i = 0; i < M; i++) res[p][i] = mul_mod(res[p][i], res[p][i], mod);
        ntt(res[p], M, mod, ROOTS[p], 1);
    }

    /* Precompute Garner inverses */
    uint64_t p0 = PRIMES[0], p1 = PRIMES[1], p2 = PRIMES[2], p3 = PRIMES[3];
    uint64_t inv01 = pow_mod(p0 % p1, p1 - 2, p1);
    uint64_t inv02 = pow_mod(p0 % p2, p2 - 2, p2);
    uint64_t inv12 = pow_mod(p1 % p2, p2 - 2, p2);
    uint64_t inv03 = pow_mod(p0 % p3, p3 - 2, p3);
    uint64_t inv13 = pow_mod(p1 % p3, p3 - 2, p3);
    uint64_t inv23 = pow_mod(p2 % p3, p3 - 2, p3);

    u256 P01 = u256_mul_u64(u256_from_u64(p0), p1);
    u256 P012 = u256_mul_u64(P01, p2);

    u256 best_val = u256_zero();
    size_t best_lag = 0;
    u256 total_sum = u256_zero();

    size_t L = 2 * N - 1;
    for (size_t k = 0; k < L; k++) {
        uint64_t r0 = res[0][k], r1 = res[1][k], r2 = res[2][k], r3 = res[3][k];
        uint64_t x0 = r0;
        uint64_t t1 = (r1 >= x0 % p1) ? (r1 - x0 % p1) : (r1 + p1 - x0 % p1);
        uint64_t x1 = mul_mod(t1, inv01, p1);

        uint64_t v01_p2 = (x0 % p2 + mul_mod(x1 % p2, p0 % p2, p2)) % p2;
        uint64_t t2 = (r2 >= v01_p2) ? (r2 - v01_p2) : (r2 + p2 - v01_p2);
        uint64_t x2 = mul_mod(mul_mod(t2, inv02, p2), inv12, p2);

        uint64_t p01_p3 = mul_mod(p0 % p3, p1 % p3, p3);
        uint64_t v012_p3 = (x0 % p3 + mul_mod(x1 % p3, p0 % p3, p3) + mul_mod(x2 % p3, p01_p3, p3)) % p3;
        uint64_t t3 = (r3 >= v012_p3) ? (r3 - v012_p3) : (r3 + p3 - v012_p3);
        uint64_t x3 = mul_mod(mul_mod(mul_mod(t3, inv03, p3), inv13, p3), inv23, p3);

        u256 val = u256_from_u64(x0);
        val = u256_add(val, u256_mul_u64(u256_from_u64(p0), x1));
        val = u256_add(val, u256_mul_u64(P01, x2));
        val = u256_add(val, u256_mul_u64(P012, x3));

        total_sum = u256_add(total_sum, val);
        if (u256_cmp(val, best_val) > 0) {
            best_val = val;
            best_lag = k;
        }
    }

    /* Verify exact sum conservation: total_sum == S^2 */
    u256 S_u256 = {{(uint64_t)S, (uint64_t)(S >> 64), 0, 0}};
    /* Compute S^2 = (S_lo + 2^64 S_hi)^2 */
    uint64_t slo = (uint64_t)S, shi = (uint64_t)(S >> 64);
    u128 p_ll = (u128)slo * slo;
    u128 p_lh = (u128)slo * shi;
    u128 p_hh = (u128)shi * shi;
    u256 S2 = u256_zero();
    S2.w[0] = (uint64_t)p_ll;
    u128 mid = (p_ll >> 64) + (uint64_t)p_lh + (uint64_t)p_lh;
    S2.w[1] = (uint64_t)mid;
    u128 hi1 = (mid >> 64) + (p_lh >> 64) + (p_lh >> 64) + (uint64_t)p_hh;
    S2.w[2] = (uint64_t)hi1;
    S2.w[3] = (uint64_t)((hi1 >> 64) + (p_hh >> 64));

    int sum_ok = (u256_cmp(total_sum, S2) == 0);

    /* Direct O(N) re-sum at best_lag */
    u256 direct = u256_zero();
    size_t i_start = (best_lag >= N) ? (best_lag - N + 1) : 0;
    size_t i_end = (best_lag < N) ? best_lag : (N - 1);
    for (size_t i = i_start; i <= i_end; i++) {
        u128 prod = (u128)(uint64_t)raw[i] * (u128)(uint64_t)raw[best_lag - i];
        u256 pv = {{(uint64_t)prod, (uint64_t)(prod >> 64), 0, 0}};
        direct = u256_add(direct, pv);
    }
    int direct_ok = (u256_cmp(direct, best_val) == 0);

    char s_buf[100], s2_buf[100], m_buf[100], d_buf[100];
    u256_to_dec(S_u256, s_buf);
    u256_to_dec(S2, s2_buf);
    u256_to_dec(best_val, m_buf);
    u256_to_dec(direct, d_buf);

    printf("N=%zu\n", N);
    printf("zeros=%zu\n", zeros);
    printf("max_w=%llu\n", (unsigned long long)max_w);
    printf("S=%s\n", s_buf);
    printf("S2=%s\n", s2_buf);
    printf("peak_lag=%zu\n", best_lag);
    printf("peak_M=%s\n", m_buf);
    printf("direct_M=%s\n", d_buf);
    printf("sum_conservation_ok=%d\n", sum_ok);
    printf("direct_peak_ok=%d\n", direct_ok);

    for (int p = 0; p < 4; p++) free(res[p]);
    free(raw);
    return (sum_ok && direct_ok) ? 0 : 1;
}
