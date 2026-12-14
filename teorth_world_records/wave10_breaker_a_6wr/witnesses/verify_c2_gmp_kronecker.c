
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <gmp.h>

int main(int argc, char **argv) {
    FILE *fp = fopen(argv[1], "rb");
    fseek(fp, 0, SEEK_END); long fsz = ftell(fp); fseek(fp, 0, SEEK_SET);
    size_t n = (size_t)(fsz / 4);
    uint32_t *a_in = (uint32_t *)malloc(n * sizeof(uint32_t));
    if (fread(a_in, sizeof(uint32_t), n, fp) != n) return 1;
    fclose(fp);

    /* Pack a_in into mpz_t A with 128-bit stride (2 64-bit limbs per bin!) via direct mpz_import (little-endian!) */
    size_t n_words = 2 * n;
    uint64_t *pack = (uint64_t *)calloc(n_words, sizeof(uint64_t));
    mpz_t A, C, S, S2, sum_c, N_num, M_max, c_cur, c_prev, tmp, den, g, num_red, den_red, scaled, dec40, p10;
    mpz_inits(A, C, S, S2, sum_c, N_num, M_max, c_cur, c_prev, tmp, den, g, num_red, den_red, scaled, dec40, p10, NULL);
    for (size_t i = 0; i < n; i++) {
        pack[2 * i] = (uint64_t)a_in[i];
        mpz_add_ui(S, S, a_in[i]);
    }
    mpz_import(A, n_words, -1, sizeof(uint64_t), 0, 0, pack);
    free(pack);

    /* Exact GMP Schönhage-Strassen integer squaring: C = A * A! */
    mpz_mul(C, A, A);
    mpz_clear(A);

    size_t m = 2 * n - 1;
    size_t c_words = 2 * m + 4;
    uint64_t *unpack = (uint64_t *)calloc(c_words, sizeof(uint64_t));
    size_t count_out = 0;
    mpz_export(unpack, &count_out, -1, sizeof(uint64_t), 0, 0, C);
    mpz_clear(C);

    for (size_t r = 0; r < m; r++) {
        uint64_t lo = unpack[2 * r];
        uint64_t hi = unpack[2 * r + 1];
        mpz_set_ui(c_cur, hi);
        mpz_mul_2exp(c_cur, c_cur, 64);
        mpz_add_ui(c_cur, c_cur, lo);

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
    free(unpack);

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
    fprintf(out, "{\n  \"engine\": \"libgmp_Kronecker_128bit_mpz_mul\",\n");
    fprintf(out, "  \"n\": %zu,\n  \"sum_c_equals_S2\": %s,\n", n, sum_ok ? "true" : "false");
    gmp_fprintf(out, "  \"S\": \"%Zd\",\n  \"M_max\": \"%Zd\",\n  \"N_num\": \"%Zd\",\n  \"D_den\": \"%Zd\",\n", S, M_max, N_num, den);
    gmp_fprintf(out, "  \"num_reduced\": \"%Zd\",\n  \"den_reduced\": \"%Zd\",\n  \"C2_floor_40digits\": \"0.%040Zd\"\n}\n", num_red, den_red, dec40);
    fclose(out);
    gmp_printf("[ENGINE B GMP-KRONECKER] n=%zu sum_ok=%d C2=0.%040Zd...\n", n, sum_ok, dec40);
    return sum_ok ? 0 : 2;
}
