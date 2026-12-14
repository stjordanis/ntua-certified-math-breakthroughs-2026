
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <gmp.h>

static const uint64_t PRIMES[5] = {
    4611686017554972673ULL,
    4611686015004835841ULL,
    4611686009971671041ULL,
    4611686007555751937ULL,
    4611686007488643073ULL
};
static const uint64_t ROOTS[5] = { 5ULL, 3ULL, 6ULL, 3ULL, 5ULL };

static inline uint64_t mul_mod(uint64_t a, uint64_t b, uint64_t mod) {
    return (uint64_t)(((__uint128_t)a * b) % mod);
}
static uint64_t pow_mod(uint64_t a, uint64_t e, uint64_t mod) {
    uint64_t r = 1;
    while (e) {
        if (e & 1) r = mul_mod(r, a, mod);
        a = mul_mod(a, a, mod);
        e >>= 1;
    }
    return r;
}
static void ntt(uint64_t *a, size_t n, int invert, uint64_t mod, uint64_t root) {
    for (size_t i = 1, j = 0; i < n; i++) {
        size_t bit = n >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) { uint64_t t = a[i]; a[i] = a[j]; a[j] = t; }
    }
    for (size_t len = 2; len <= n; len <<= 1) {
        uint64_t wlen = pow_mod(root, (mod - 1) / len, mod);
        if (invert) wlen = pow_mod(wlen, mod - 2, mod);
        for (size_t i = 0; i < n; i += len) {
            uint64_t w = 1;
            size_t half = len >> 1;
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
        uint64_t inv_n = pow_mod(n, mod - 2, mod);
        for (size_t i = 0; i < n; i++) a[i] = mul_mod(a[i], inv_n, mod);
    }
}

int main(int argc, char **argv) {
    FILE *fp = fopen(argv[1], "rb");
    fseek(fp, 0, SEEK_END); long fsz = ftell(fp); fseek(fp, 0, SEEK_SET);
    size_t n = (size_t)(fsz / 4);
    uint32_t *a_in = (uint32_t *)malloc(n * sizeof(uint32_t));
    if (fread(a_in, sizeof(uint32_t), n, fp) != n) return 1;
    fclose(fp);

    size_t m = 2 * n - 1, L = 1;
    while (L < m) L <<= 1;

    uint64_t *res[5];
    uint64_t *buf = (uint64_t *)malloc(L * sizeof(uint64_t));
    for (int k = 0; k < 5; k++) {
        uint64_t mod = PRIMES[k], root = ROOTS[k];
        memset(buf, 0, L * sizeof(uint64_t));
        for (size_t i = 0; i < n; i++) buf[i] = a_in[i];
        ntt(buf, L, 0, mod, root);
        for (size_t i = 0; i < L; i++) buf[i] = mul_mod(buf[i], buf[i], mod);
        ntt(buf, L, 1, mod, root);
        res[k] = (uint64_t *)malloc(m * sizeof(uint64_t));
        memcpy(res[k], buf, m * sizeof(uint64_t));
    }
    free(buf);

    uint64_t P0 = PRIMES[0], P1 = PRIMES[1], P2 = PRIMES[2], P3 = PRIMES[3], P4 = PRIMES[4];
    uint64_t inv_P0_mod_P1 = pow_mod(P0 % P1, P1 - 2, P1);

    mpz_t S, S2, sum_c, N_num, M_max, c_cur, c_prev, tmp, den, g, num_red, den_red, scaled, dec40, p10;
    mpz_inits(S, S2, sum_c, N_num, M_max, c_cur, c_prev, tmp, den, g, num_red, den_red, scaled, dec40, p10, NULL);
    for (size_t i = 0; i < n; i++) mpz_add_ui(S, S, a_in[i]);

    size_t check_failures = 0;
    for (size_t r = 0; r < m; r++) {
        uint64_t r0 = res[0][r], r1 = res[1][r];
        uint64_t diff = (r1 >= (r0 % P1)) ? (r1 - (r0 % P1)) : (r1 + P1 - (r0 % P1));
        uint64_t t = mul_mod(diff, inv_P0_mod_P1, P1);
        __uint128_t val = (__uint128_t)r0 + (__uint128_t)t * (__uint128_t)P0;
        if ((uint64_t)(val % P2) != res[2][r] || (uint64_t)(val % P3) != res[3][r] || (uint64_t)(val % P4) != res[4][r]) {
            check_failures++;
        }
        mpz_set_ui(c_cur, (uint64_t)(val >> 64));
        mpz_mul_2exp(c_cur, c_cur, 64);
        mpz_add_ui(c_cur, c_cur, (uint64_t)val);

        mpz_add(sum_c, sum_c, c_cur);
        if (mpz_cmp(c_cur, M_max) > 0) mpz_set(M_max, c_cur);
        mpz_mul(tmp, c_cur, c_cur);
        mpz_mul_2exp(tmp, tmp, 1);
        mpz_add(N_num, N_num, tmp);
        if (r > 0) {
            mpz_mul(tmp, c_prev, c_cur);
            mpz_add(N_num, N_num, tmp);
        }
        mpz_set(c_prev, c_cur);
    }

    mpz_mul(S2, S, S);
    int sum_ok = (mpz_cmp(sum_c, S2) == 0);
    mpz_mul_ui(den, S2, 3);
    mpz_mul(den, den, M_max);
    mpz_gcd(g, N_num, den);
    mpz_divexact(num_red, N_num, g);
    mpz_divexact(den_red, den, g);
    mpz_ui_pow_ui(p10, 10, 40);
    mpz_mul(scaled, num_red, p10);
    mpz_tdiv_q(dec40, scaled, den_red);

    FILE *out = fopen(argv[2], "w");
    fprintf(out, "{\n  \"engine\": \"C99_5prime_62bit_NTT_Garner_CRT_libgmp\",\n");
    fprintf(out, "  \"n\": %zu,\n  \"L_ntt\": %zu,\n  \"check_failures_3_primes\": %zu,\n  \"sum_c_equals_S2\": %s,\n",
            n, L, check_failures, sum_ok ? "true" : "false");
    gmp_fprintf(out, "  \"S\": \"%Zd\",\n  \"M_max\": \"%Zd\",\n  \"N_num\": \"%Zd\",\n  \"D_den\": \"%Zd\",\n", S, M_max, N_num, den);
    gmp_fprintf(out, "  \"num_reduced\": \"%Zd\",\n  \"den_reduced\": \"%Zd\",\n  \"C2_floor_40digits\": \"0.%040Zd\"\n}\n", num_red, den_red, dec40);
    fclose(out);
    gmp_printf("[ENGINE A NTT+CRT] n=%zu check_fail=%zu sum_ok=%d C2=0.%040Zd...\n", n, check_failures, sum_ok, dec40);
    return (check_failures == 0 && sum_ok) ? 0 : 2;
}
