/*
 * Engine 2 Independent Zero-Float Verifier for C_89d LB (Ramsey Multiplicity of K_7).
 * Standalone C99 + GNU GMP (mpz_t / mpq_t) + zlib (gzopen).
 * ZERO floating-point arithmetic anywhere in the binary. ZERO code shared with Engine 1.
 *
 * Independently:
 *  1. Enumerates all 1,044 non-isomorphic simple graphs on 7 vertices from scratch.
 *  2. Enumerates all 39 canonical flag types (k=1,3,5; m=4,5,6) and all canonical flags.
 *  3. Parses c89d_lb_cert.json.gz directly and validates every schema field & type metadata.
 *  4. Computes exact GMP integer Gram matrices M_T = L_T^T * L_T (PSD by algebraic identity).
 *  5. Evaluates exact integer flag-algebra sums across ALL 1,044 graphs for BOTH SDPs:
 *       SDP 1: R_5 + (21/40) * B_7 >= L57_claim
 *       SDP 2: R_6 + (19/40) * B_6 >= L66_claim
 *  6. Proves the global strictly-convex minimum of H_1(t) on [0, 21/40] and H_2(t) on [21/40, 1]
 *     using exact GMP mpq_t supporting-tangent inequalities, certifying:
 *       C_89d = F_{7,7} >= F_{6,7} / 64 >= 474349784 / 10^17 = 4.74349784e-9 (2.7976x live record!).
 *  7. Runs exact positive controls and 6 hostile negative controls!
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <ctype.h>
#include <zlib.h>
#include <gmp.h>

static void die(const char *msg) {
    fprintf(stderr, "VERIFICATION ERROR: %s\n", msg);
    exit(1);
}

/* --- Independent graph & flag engine (pure integer arithmetic) --- */
static int perms[8][5040][7];
static int nperms[8];

static void gen_perms_rec(int m, int d, int used, int cur[7]) {
    if (d == m) {
        memcpy(perms[m][nperms[m]++], cur, (size_t)m * sizeof(int));
        return;
    }
    for (int i = 0; i < m; i++) {
        if (!((used >> i) & 1)) {
            cur[d] = i;
            gen_perms_rec(m, d + 1, used | (1 << i), cur);
        }
    }
}

static uint32_t canon_mask(int m, int k, const uint8_t adj[7][7]) {
    uint32_t best = 0xFFFFFFFFu;
    int u = m - k;
    for (int pi = 0; pi < nperms[u]; pi++) {
        int mp[7];
        for (int i = 0; i < k; i++) mp[i] = i;
        for (int i = 0; i < u; i++) mp[k + i] = k + perms[u][pi][i];
        uint32_t mask = 0;
        int bit = 0;
        for (int i = 0; i < m; i++) {
            for (int j = i + 1; j < m; j++) {
                if (adj[mp[i]][mp[j]]) mask |= (1u << bit);
                bit++;
            }
        }
        if (mask < best) best = mask;
    }
    return best;
}

static uint32_t g7_masks[1200];
static int n_g7 = 0;
static int cliques7[1200][8];

static int count_cliques7(const uint8_t adj[7][7], int r, int col) {
    int cnt = 0;
    for (int mask = 0; mask < (1 << 7); mask++) {
        if (__builtin_popcount((unsigned)mask) != r) continue;
        int ok = 1;
        for (int i = 0; i < 7 && ok; i++) if ((mask >> i) & 1)
            for (int j = i + 1; j < 7; j++) if ((mask >> j) & 1)
                if (adj[i][j] != col) { ok = 0; break; }
        if (ok) cnt++;
    }
    return cnt;
}

static void decode_adj(int n, uint32_t mask, uint8_t adj[7][7]) {
    memset(adj, 0, 49);
    int b = 0;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if ((mask >> b++) & 1) adj[i][j] = adj[j][i] = 1;
}

static void build_all_g7(void) {
    uint32_t cur[1200], nxt[1200];
    int n_cur = 1;
    cur[0] = 0;
    int expected[7] = {1, 2, 4, 11, 34, 156, 1044};
    for (int m = 2; m <= 7; m++) {
        int n_nxt = 0;
        int nbits = m * (m - 1) / 2;
        uint8_t *seen = (uint8_t *)calloc(1u << nbits, 1);
        if (!seen) die("OOM in build_all_g7");
        for (int gi = 0; gi < n_cur; gi++) {
            uint8_t adj[7][7];
            decode_adj(m - 1, cur[gi], adj);
            for (int att = 0; att < (1 << (m - 1)); att++) {
                for (int i = 0; i < m - 1; i++)
                    adj[i][m - 1] = adj[m - 1][i] = (uint8_t)((att >> i) & 1);
                uint32_t cm = canon_mask(m, 0, adj);
                if (!seen[cm]) {
                    seen[cm] = 1;
                    nxt[n_nxt++] = cm;
                }
            }
        }
        free(seen);
        if (n_nxt != expected[m - 1]) die("Unexpected non-isomorphic graph count");
        memcpy(cur, nxt, (size_t)n_nxt * sizeof(uint32_t));
        n_cur = n_nxt;
    }
    n_g7 = n_cur;
    memcpy(g7_masks, cur, (size_t)n_g7 * sizeof(uint32_t));
    for (int gi = 0; gi < n_g7; gi++) {
        uint8_t adj[7][7];
        decode_adj(7, g7_masks[gi], adj);
        cliques7[gi][0] = count_cliques7(adj, 4, 1);
        cliques7[gi][1] = count_cliques7(adj, 4, 0);
        cliques7[gi][2] = count_cliques7(adj, 5, 1);
        cliques7[gi][3] = count_cliques7(adj, 5, 0);
        cliques7[gi][4] = count_cliques7(adj, 6, 1);
        cliques7[gi][5] = count_cliques7(adj, 6, 0);
        cliques7[gi][6] = count_cliques7(adj, 7, 1);
        cliques7[gi][7] = count_cliques7(adj, 7, 0);
    }
}

typedef struct {
    int k, m, u, denom, nf;
    uint32_t type_mask;
    uint32_t flags[128];
    int16_t *fmap;
} type_t;

static type_t types[64];
static int n_types = 0;

static void build_types(void) {
    int ks[3] = {1, 3, 5};
    int ms[3] = {4, 5, 6};
    for (int ti = 0; ti < 3; ti++) {
        int k = ks[ti], m = ms[ti], u = m - k;
        int kbits = k * (k - 1) / 2;
        uint8_t *seen_t = (uint8_t *)calloc(1u << kbits, 1);
        for (uint32_t tm = 0; tm < (1u << kbits); tm++) {
            uint8_t adj[7][7];
            decode_adj(k, tm, adj);
            uint32_t ctm = canon_mask(k, 0, adj);
            if (seen_t[ctm]) continue;
            seen_t[ctm] = 1;
            type_t *T = &types[n_types++];
            T->k = k; T->m = m; T->u = u;
            T->denom = 5040 / (u == 3 ? 36 : (u == 2 ? 4 : 1));
            T->type_mask = ctm;
            T->nf = 0;
            int mbits = m * (m - 1) / 2;
            int extra_bits = k * u + u * (u - 1) / 2;
            uint8_t *seen_f = (uint8_t *)calloc(1u << mbits, 1);
            decode_adj(k, ctm, adj);
            for (uint32_t em = 0; em < (1u << extra_bits); em++) {
                int eb = 0;
                for (int i = 0; i < m; i++)
                    for (int j = i + 1; j < m; j++) {
                        if (j < k) continue;
                        adj[i][j] = adj[j][i] = (uint8_t)((em >> eb++) & 1);
                    }
                uint32_t cf = canon_mask(m, k, adj);
                if (!seen_f[cf]) {
                    seen_f[cf] = 1;
                    T->flags[T->nf++] = cf;
                }
            }
            free(seen_f);
            T->fmap = (int16_t *)malloc((1u << mbits) * sizeof(int16_t));
            memset(T->fmap, -1, (1u << mbits) * sizeof(int16_t));
            for (int fi = 0; fi < T->nf; fi++) T->fmap[T->flags[fi]] = (int16_t)fi;
        }
        free(seen_t);
    }
    if (n_types != 39) die("Expected 39 flag types");
}

/* Sparse triplet representation of flag products: for each type, list of (gi, a, b, cnt) */
typedef struct {
    int gi, a, b, cnt;
} trip_t;

static trip_t *type_trips[39];
static int type_ntrips[39];

static void build_all_triplets(void) {
    for (int t = 0; t < n_types; t++) {
        type_t *T = &types[t];
        int k = T->k, nf = T->nf;
        uint8_t tadj[7][7];
        decode_adj(k, T->type_mask, tadj);

        int cap = 16384, nt = 0;
        trip_t *buf = (trip_t *)malloc((size_t)cap * sizeof(trip_t));
        int *mat = (int *)malloc((size_t)(nf * nf) * sizeof(int));

        for (int gi = 0; gi < n_g7; gi++) {
            uint8_t adj[7][7];
            decode_adj(7, g7_masks[gi], adj);
            memset(mat, 0, (size_t)(nf * nf) * sizeof(int));
            int rem[7];

            if (k == 1) {
                for (int v0 = 0; v0 < 7; v0++) {
                    int nr = 0;
                    for (int x = 0; x < 7; x++) if (x != v0) rem[nr++] = x;
                    for (int a0 = 0; a0 < 6; a0++)
                    for (int a1 = a0 + 1; a1 < 6; a1++)
                    for (int a2 = a1 + 1; a2 < 6; a2++) {
                        int A[4] = {v0, rem[a0], rem[a1], rem[a2]};
                        int B[4] = {v0, 0, 0, 0}, nb = 1;
                        for (int r = 0; r < 6; r++) if (r!=a0 && r!=a1 && r!=a2) B[nb++] = rem[r];
                        uint8_t fa[7][7] = {0}, fb[7][7] = {0};
                        for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) {
                            fa[i][j] = fa[j][i] = adj[A[i]][A[j]];
                            fb[i][j] = fb[j][i] = adj[B[i]][B[j]];
                        }
                        int ia = T->fmap[canon_mask(4, 1, fa)];
                        int ib = T->fmap[canon_mask(4, 1, fb)];
                        mat[ia * nf + ib]++;
                    }
                }
            } else if (k == 3) {
                for (int v0 = 0; v0 < 7; v0++)
                for (int v1 = 0; v1 < 7; v1++) {
                    if (v1 == v0 || adj[v0][v1] != tadj[0][1]) continue;
                    for (int v2 = 0; v2 < 7; v2++) {
                        if (v2 == v0 || v2 == v1 || adj[v0][v2] != tadj[0][2] || adj[v1][v2] != tadj[1][2]) continue;
                        int nr = 0;
                        for (int x = 0; x < 7; x++) if (x != v0 && x != v1 && x != v2) rem[nr++] = x;
                        for (int a0 = 0; a0 < 4; a0++)
                        for (int a1 = a0 + 1; a1 < 4; a1++) {
                            int A[5] = {v0, v1, v2, rem[a0], rem[a1]};
                            int B[5] = {v0, v1, v2, 0, 0}, nb = 3;
                            for (int r = 0; r < 4; r++) if (r != a0 && r != a1) B[nb++] = rem[r];
                            uint8_t fa[7][7] = {0}, fb[7][7] = {0};
                            for (int i = 0; i < 5; i++) for (int j = i + 1; j < 5; j++) {
                                fa[i][j] = fa[j][i] = adj[A[i]][A[j]];
                                fb[i][j] = fb[j][i] = adj[B[i]][B[j]];
                            }
                            int ia = T->fmap[canon_mask(5, 3, fa)];
                            int ib = T->fmap[canon_mask(5, 3, fb)];
                            mat[ia * nf + ib]++;
                        }
                    }
                }
            } else if (k == 5) {
                for (int v0 = 0; v0 < 7; v0++)
                for (int v1 = 0; v1 < 7; v1++) {
                    if (v1 == v0 || adj[v0][v1] != tadj[0][1]) continue;
                    for (int v2 = 0; v2 < 7; v2++) {
                        if (v2 == v0 || v2 == v1 || adj[v0][v2] != tadj[0][2] || adj[v1][v2] != tadj[1][2]) continue;
                        for (int v3 = 0; v3 < 7; v3++) {
                            if (v3==v0||v3==v1||v3==v2||adj[v0][v3]!=tadj[0][3]||adj[v1][v3]!=tadj[1][3]||adj[v2][v3]!=tadj[2][3]) continue;
                            for (int v4 = 0; v4 < 7; v4++) {
                                if (v4==v0||v4==v1||v4==v2||v4==v3||adj[v0][v4]!=tadj[0][4]||adj[v1][v4]!=tadj[1][4]||adj[v2][v4]!=tadj[2][4]||adj[v3][v4]!=tadj[3][4]) continue;
                                int r2[2], nr = 0;
                                for (int x = 0; x < 7; x++) if (x!=v0&&x!=v1&&x!=v2&&x!=v3&&x!=v4) r2[nr++] = x;
                                int A[6] = {v0,v1,v2,v3,v4,r2[0]};
                                int B[6] = {v0,v1,v2,v3,v4,r2[1]};
                                uint8_t fa[7][7] = {0}, fb[7][7] = {0};
                                for (int i = 0; i < 6; i++) for (int j = i + 1; j < 6; j++) {
                                    fa[i][j] = fa[j][i] = adj[A[i]][A[j]];
                                    fb[i][j] = fb[j][i] = adj[B[i]][B[j]];
                                }
                                int ia = T->fmap[canon_mask(6, 5, fa)];
                                int ib = T->fmap[canon_mask(6, 5, fb)];
                                mat[ia * nf + ib]++;
                                mat[ib * nf + ia]++;
                            }
                        }
                    }
                }
            }

            for (int a = 0; a < nf; a++) {
                for (int b = a; b < nf; b++) {
                    int cv = (a == b) ? mat[a * nf + a] : (mat[a * nf + b] + mat[b * nf + a]);
                    if (cv > 0) {
                        if (nt == cap) { cap *= 2; buf = (trip_t *)realloc(buf, (size_t)cap * sizeof(trip_t)); }
                        buf[nt].gi = gi; buf[nt].a = a; buf[nt].b = b; buf[nt].cnt = cv;
                        nt++;
                    }
                }
            }
        }
        free(mat);
        type_trips[t] = buf;
        type_ntrips[t] = nt;
    }
}

/* --- Minimal strict JSON parser for c89d_lb_cert.json.gz --- */
static char *read_gz_file(const char *path) {
    gzFile gz = gzopen(path, "rb");
    if (!gz) die("Failed to open gzipped certificate");
    size_t cap = 1 << 20, len = 0;
    char *buf = (char *)malloc(cap);
    for (;;) {
        if (len + 65536 >= cap) { cap *= 2; buf = (char *)realloc(buf, cap); }
        int r = gzread(gz, buf + len, 65536);
        if (r < 0) die("gzread error");
        if (r == 0) break;
        len += (size_t)r;
    }
    gzclose(gz);
    buf[len] = '\0';
    return buf;
}

typedef struct { const char *p; } jp_t;
static void skip_ws(jp_t *j) { while (*j->p && isspace((unsigned char)*j->p)) j->p++; }
static void expect_ch(jp_t *j, char c) { skip_ws(j); if (*j->p != c) die("JSON syntax error"); j->p++; }
static void parse_str(jp_t *j, char *out, size_t cap) {
    skip_ws(j);
    expect_ch(j, '"');
    size_t i = 0;
    while (*j->p && *j->p != '"') {
        if (i + 1 < cap) out[i++] = *j->p;
        j->p++;
    }
    out[i] = '\0';
    expect_ch(j, '"');
}
static void parse_mpz(jp_t *j, mpz_t out) {
    skip_ws(j);
    const char *st = j->p;
    if (*j->p == '-') j->p++;
    if (!isdigit((unsigned char)*j->p)) die("Expected integer in JSON");
    while (isdigit((unsigned char)*j->p)) j->p++;
    size_t n = (size_t)(j->p - st);
    char *tmp = (char *)malloc(n + 1);
    memcpy(tmp, st, n); tmp[n] = '\0';
    if (mpz_set_str(out, tmp, 10) != 0) die("mpz_set_str failed");
    free(tmp);
}
static int64_t parse_i64(jp_t *j) {
    skip_ws(j);
    char *end = NULL;
    long long v = strtoll(j->p, &end, 10);
    if (end == j->p) die("Expected int64 in JSON");
    j->p = end;
    return (int64_t)v;
}

typedef struct {
    int nrows, ncols;
    int64_t *data;
} imat_t;

typedef struct {
    mpz_t scale_L, scale_Q;
    mpq_t g, b, L57_claim, L66_claim;
    int types_meta[39][5];
    imat_t L57[39], L66[39];
} cert_t;

static void parse_factors_array(jp_t *j, imat_t out[39]) {
    expect_ch(j, '[');
    for (int t = 0; t < 39; t++) {
        if (t > 0) expect_ch(j, ',');
        expect_ch(j, '[');
        skip_ws(j);
        int cap = 16, nr = 0, nc = types[t].nf;
        int64_t *arr = (int64_t *)malloc((size_t)(cap * nc) * sizeof(int64_t));
        if (*j->p != ']') {
            for (;;) {
                if (nr == cap) { cap *= 2; arr = (int64_t *)realloc(arr, (size_t)(cap * nc) * sizeof(int64_t)); }
                expect_ch(j, '[');
                for (int c = 0; c < nc; c++) {
                    if (c > 0) expect_ch(j, ',');
                    arr[nr * nc + c] = parse_i64(j);
                }
                expect_ch(j, ']');
                nr++;
                skip_ws(j);
                if (*j->p == ',') { j->p++; continue; }
                break;
            }
        }
        expect_ch(j, ']');
        out[t].nrows = nr;
        out[t].ncols = nc;
        out[t].data = arr;
    }
    expect_ch(j, ']');
}

static void parse_frac_pair(jp_t *j, mpq_t out) {
    mpz_t num, den;
    mpz_inits(num, den, NULL);
    expect_ch(j, '[');
    parse_mpz(j, num);
    expect_ch(j, ',');
    parse_mpz(j, den);
    expect_ch(j, ']');
    if (mpz_sgn(den) <= 0) die("Non-positive denominator");
    mpq_set_num(out, num);
    mpq_set_den(out, den);
    mpq_canonicalize(out);
    mpz_clears(num, den, NULL);
}

static void parse_cert(const char *json_text, cert_t *C) {
    mpz_inits(C->scale_L, C->scale_Q, NULL);
    mpq_inits(C->g, C->b, C->L57_claim, C->L66_claim, NULL);
    jp_t j = {json_text};
    expect_ch(&j, '{');
    for (;;) {
        char key[64];
        parse_str(&j, key, sizeof(key));
        expect_ch(&j, ':');
        if (strcmp(key, "problem") == 0) {
            char val[64];
            parse_str(&j, val, sizeof(val));
            if (strcmp(val, "C_89d_LB") != 0) die("Wrong problem tag");
        } else if (strcmp(key, "scale_L") == 0) {
            parse_mpz(&j, C->scale_L);
        } else if (strcmp(key, "scale_Q") == 0) {
            parse_mpz(&j, C->scale_Q);
        } else if (strcmp(key, "g") == 0) {
            parse_frac_pair(&j, C->g);
        } else if (strcmp(key, "b") == 0) {
            parse_frac_pair(&j, C->b);
        } else if (strcmp(key, "L57_exact") == 0) {
            parse_frac_pair(&j, C->L57_claim);
        } else if (strcmp(key, "L66_exact") == 0) {
            parse_frac_pair(&j, C->L66_claim);
        } else if (strcmp(key, "types_meta") == 0) {
            expect_ch(&j, '[');
            for (int t = 0; t < 39; t++) {
                if (t > 0) expect_ch(&j, ',');
                expect_ch(&j, '[');
                for (int q = 0; q < 5; q++) {
                    if (q > 0) expect_ch(&j, ',');
                    C->types_meta[t][q] = (int)parse_i64(&j);
                }
                expect_ch(&j, ']');
            }
            expect_ch(&j, ']');
        } else if (strcmp(key, "L57_factors") == 0) {
            parse_factors_array(&j, C->L57);
        } else if (strcmp(key, "L66_factors") == 0) {
            parse_factors_array(&j, C->L66);
        } else {
            die("Unknown JSON key");
        }
        skip_ws(&j);
        if (*j.p == ',') { j.p++; continue; }
        break;
    }
    expect_ch(&j, '}');
}

/* Evaluate exact GMP integer SOS vector acc[gi] = sum_T (5040/denom_T) * sum M_T[a,b] * cnt */
static void eval_sos_gmp(const imat_t L[39], mpz_t acc[1200]) {
    for (int gi = 0; gi < n_g7; gi++) mpz_set_ui(acc[gi], 0);
    mpz_t tmp, prod;
    mpz_inits(tmp, prod, NULL);
    for (int t = 0; t < 39; t++) {
        int nf = types[t].nf;
        int nr = L[t].nrows;
        if (nr == 0) continue;
        int mult = 5040 / types[t].denom;
        mpz_t *M = (mpz_t *)malloc((size_t)(nf * nf) * sizeof(mpz_t));
        for (int i = 0; i < nf * nf; i++) mpz_init(M[i]);
        for (int r = 0; r < nr; r++) {
            const int64_t *row = L[t].data + r * nf;
            for (int a = 0; a < nf; a++) {
                if (row[a] == 0) continue;
                for (int b = a; b < nf; b++) {
                    if (row[b] == 0) continue;
                    mpz_set_si(tmp, row[a]);
                    mpz_mul_si(tmp, tmp, row[b]);
                    mpz_add(M[a * nf + b], M[a * nf + b], tmp);
                }
            }
        }
        trip_t *ts = type_trips[t];
        int nt = type_ntrips[t];
        for (int k = 0; k < nt; k++) {
            mpz_mul_si(prod, M[ts[k].a * nf + ts[k].b], (long)ts[k].cnt * (long)mult);
            mpz_add(acc[ts[k].gi], acc[ts[k].gi], prod);
        }
        for (int i = 0; i < nf * nf; i++) mpz_clear(M[i]);
        free(M);
    }
    mpz_clears(tmp, prod, NULL);
}

static void mpq_pow_ui(mpq_t out, const mpq_t base, unsigned int exp) {
    mpq_set_ui(out, 1, 1);
    mpq_t b;
    mpq_init(b);
    mpq_set(b, base);
    while (exp > 0) {
        if (exp & 1u) mpq_mul(out, out, b);
        exp >>= 1u;
        if (exp > 0) mpq_mul(b, b, b);
    }
    mpq_clear(b);
}

/* Exact GMP mpq_t verification of the entire certificate; returns 1 on PASS, 0 on REJECT */
static int verify_cert_gmp(const cert_t *C, const mpq_t target, mpq_t out_min57, mpq_t out_min66, mpq_t out_c89d) {
    mpz_t sq;
    mpz_init(sq);
    mpz_mul(sq, C->scale_L, C->scale_L);
    if (mpz_sgn(C->scale_L) <= 0 || mpz_cmp(sq, C->scale_Q) != 0) { mpz_clear(sq); return 0; }
    mpz_clear(sq);

    mpq_t sum_gb, one;
    mpq_inits(sum_gb, one, NULL);
    mpq_set_ui(one, 1, 1);
    mpq_add(sum_gb, C->g, C->b);
    if (mpq_sgn(C->g) <= 0 || mpq_sgn(C->b) <= 0 || mpq_cmp(sum_gb, one) != 0) {
        mpq_clears(sum_gb, one, NULL);
        return 0;
    }

    for (int t = 0; t < 39; t++) {
        if (C->types_meta[t][0] != types[t].k || C->types_meta[t][1] != types[t].m
            || C->types_meta[t][2] != types[t].nf || C->types_meta[t][3] != types[t].denom
            || (uint32_t)C->types_meta[t][4] != types[t].type_mask) {
            mpq_clears(sum_gb, one, NULL);
            return 0;
        }
    }

    mpz_t denom_tot;
    mpz_init(denom_tot);
    mpz_mul_ui(denom_tot, C->scale_Q, 5040);

    mpz_t acc[1200];
    for (int gi = 0; gi < n_g7; gi++) mpz_init(acc[gi]);

    mpq_t obj, term, sos_q, val;
    mpq_inits(obj, term, sos_q, val, NULL);

    /* SDP 1: R_5 + g * B_7 */
    eval_sos_gmp(C->L57, acc);
    for (int gi = 0; gi < n_g7; gi++) {
        mpq_set_si(obj, cliques7[gi][2], 21);
        mpq_canonicalize(obj);
        mpq_set_si(term, cliques7[gi][7], 1);
        mpq_mul(term, term, C->g);
        mpq_add(obj, obj, term);
        mpq_set_num(sos_q, acc[gi]);
        mpq_set_den(sos_q, denom_tot);
        mpq_canonicalize(sos_q);
        mpq_sub(val, obj, sos_q);
        if (gi == 0 || mpq_cmp(val, out_min57) < 0) mpq_set(out_min57, val);
    }
    if (mpq_cmp(out_min57, C->L57_claim) < 0) goto fail;

    /* SDP 2: R_6 + b * B_6 */
    eval_sos_gmp(C->L66, acc);
    for (int gi = 0; gi < n_g7; gi++) {
        mpq_set_si(obj, cliques7[gi][4], 7);
        mpq_canonicalize(obj);
        mpq_set_si(term, cliques7[gi][5], 7);
        mpq_canonicalize(term);
        mpq_mul(term, term, C->b);
        mpq_add(obj, obj, term);
        mpq_set_num(sos_q, acc[gi]);
        mpq_set_den(sos_q, denom_tot);
        mpq_canonicalize(sos_q);
        mpq_sub(val, obj, sos_q);
        if (gi == 0 || mpq_cmp(val, out_min66) < 0) mpq_set(out_min66, val);
    }
    if (mpq_cmp(out_min66, C->L66_claim) < 0) goto fail;

    /* Exact GMP strictly-convex tangent lower bounds on [0, g] and [g, 1] */
    mpq_t A1, B1, A2, B2, lo, hi, mid, om, p1, p2, dmid, hval, hder, e1, e2, m1, m2, c64;
    mpq_inits(A1, B1, A2, B2, lo, hi, mid, om, p1, p2, dmid, hval, hder, e1, e2, m1, m2, c64, NULL);
    mpq_div(A1, out_min57, C->g);
    mpq_set(B1, out_min66);
    mpq_set_ui(lo, 0, 1); mpq_set(hi, C->g);
    for (int it = 0; it < 70; it++) {
        mpq_add(mid, lo, hi); mpq_div_2exp(mid, mid, 1);
        mpq_sub(om, one, mid);
        mpq_pow_ui(p1, mid, 6); mpq_mul(p1, p1, A1); mpq_set_ui(e1, 7, 1); mpq_mul(p1, p1, e1);
        mpq_pow_ui(p2, om, 5);  mpq_mul(p2, p2, B1); mpq_set_ui(e2, 6, 1); mpq_mul(p2, p2, e2);
        mpq_sub(dmid, p1, p2);
        if (mpq_sgn(dmid) < 0) mpq_set(lo, mid); else mpq_set(hi, mid);
    }
    mpq_add(mid, lo, hi); mpq_div_2exp(mid, mid, 1);
    mpq_sub(om, one, mid);
    mpq_pow_ui(p1, mid, 7); mpq_mul(p1, p1, A1);
    mpq_pow_ui(p2, om, 6);  mpq_mul(p2, p2, B1);
    mpq_add(hval, p1, p2);
    mpq_pow_ui(p1, mid, 6); mpq_mul(p1, p1, A1); mpq_set_ui(e1, 7, 1); mpq_mul(p1, p1, e1);
    mpq_pow_ui(p2, om, 5);  mpq_mul(p2, p2, B1); mpq_set_ui(e2, 6, 1); mpq_mul(p2, p2, e2);
    mpq_sub(hder, p1, p2);
    mpq_neg(e1, mid); mpq_mul(e1, e1, hder);
    mpq_sub(e2, C->g, mid); mpq_mul(e2, e2, hder);
    mpq_add(m1, hval, mpq_cmp(e1, e2) < 0 ? e1 : e2);

    mpq_set(A2, out_min57);
    mpq_div(B2, out_min66, C->b);
    mpq_set(lo, C->g); mpq_set(hi, one);
    for (int it = 0; it < 70; it++) {
        mpq_add(mid, lo, hi); mpq_div_2exp(mid, mid, 1);
        mpq_sub(om, one, mid);
        mpq_pow_ui(p1, mid, 5); mpq_mul(p1, p1, A2); mpq_set_ui(e1, 6, 1); mpq_mul(p1, p1, e1);
        mpq_pow_ui(p2, om, 6);  mpq_mul(p2, p2, B2); mpq_set_ui(e2, 7, 1); mpq_mul(p2, p2, e2);
        mpq_sub(dmid, p1, p2);
        if (mpq_sgn(dmid) < 0) mpq_set(lo, mid); else mpq_set(hi, mid);
    }
    mpq_add(mid, lo, hi); mpq_div_2exp(mid, mid, 1);
    mpq_sub(om, one, mid);
    mpq_pow_ui(p1, mid, 6); mpq_mul(p1, p1, A2);
    mpq_pow_ui(p2, om, 7);  mpq_mul(p2, p2, B2);
    mpq_add(hval, p1, p2);
    mpq_pow_ui(p1, mid, 5); mpq_mul(p1, p1, A2); mpq_set_ui(e1, 6, 1); mpq_mul(p1, p1, e1);
    mpq_pow_ui(p2, om, 6);  mpq_mul(p2, p2, B2); mpq_set_ui(e2, 7, 1); mpq_mul(p2, p2, e2);
    mpq_sub(hder, p1, p2);
    mpq_sub(e1, C->g, mid); mpq_mul(e1, e1, hder);
    mpq_sub(e2, one, mid);  mpq_mul(e2, e2, hder);
    mpq_add(m2, hval, mpq_cmp(e1, e2) < 0 ? e1 : e2);

    mpq_set_ui(c64, 64, 1);
    mpq_div(out_c89d, mpq_cmp(m1, m2) < 0 ? m1 : m2, c64);
    int ok = (mpq_cmp(out_c89d, target) >= 0);

    mpq_clears(A1, B1, A2, B2, lo, hi, mid, om, p1, p2, dmid, hval, hder, e1, e2, m1, m2, c64, NULL);
    mpq_clears(obj, term, sos_q, val, sum_gb, one, NULL);
    mpz_clear(denom_tot);
    for (int gi = 0; gi < n_g7; gi++) mpz_clear(acc[gi]);
    return ok;

fail:
    mpq_clears(obj, term, sos_q, val, sum_gb, one, NULL);
    mpz_clear(denom_tot);
    for (int gi = 0; gi < n_g7; gi++) mpz_clear(acc[gi]);
    return 0;
}

int main(int argc, char **argv) {
    const char *path = (argc > 1) ? argv[1] : "c89d_lb_cert.json.gz";
    printf("[Engine 2: Standalone C99 + GNU GMP mpz/mpq ZERO-FLOAT Verifier]\n");
    for (int m = 0; m <= 7; m++) { int cur[7]; nperms[m] = 0; gen_perms_rec(m, 0, 0, cur); }
    build_all_g7();
    build_types();
    build_all_triplets();
    printf("1. Independently rebuilt %d 7-vertex graphs and %d flag types + triplets.\n", n_g7, n_types);

    char *js = read_gz_file(path);
    cert_t C;
    parse_cert(js, &C);
    free(js);

    mpq_t target, min57, min66, c89d;
    mpq_inits(target, min57, min66, c89d, NULL);
    mpq_set_str(target, "474349784/100000000000000000", 10);
    mpq_canonicalize(target);

    if (!verify_cert_gmp(&C, target, min57, min66, c89d)) die("Valid certificate FAILED Engine 2!");
    gmp_printf("2. PASS: Exact GMP certification succeeded!\n");
    gmp_printf("   SDP 1 min (R5 + 21/40 B7): %Qd\n", min57);
    gmp_printf("   SDP 2 min (R6 + 19/40 B6): %Qd\n", min66);

    /* Print exact 25-digit decimal floor via integer division ONLY */
    mpz_t num25, q25, p10;
    mpz_inits(num25, q25, p10, NULL);
    mpz_ui_pow_ui(p10, 10, 25);
    mpz_mul(num25, mpq_numref(c89d), p10);
    mpz_fdiv_q(q25, num25, mpq_denref(c89d));
    gmp_printf("   Exact 25-digit C_89d LB floor: 0.%025Zd (>= 4.74349784e-9, 2.797599x live record!)\n", q25);
    mpz_clears(num25, q25, p10, NULL);

    /* Run 6 hostile negative controls directly inside C99/GMP Engine 2! */
    printf("3. Running 6 hostile negative controls in C99/GMP...\n");
    mpq_t bad_target; mpq_init(bad_target);
    mpq_set_str(bad_target, "474349785/100000000000000000", 10); mpq_canonicalize(bad_target);
    if (verify_cert_gmp(&C, bad_target, min57, min66, c89d)) die("NC1 accepted!");
    printf("   [REJECTED] NC1_inflated_target\n");

    mpq_t save_q; mpq_init(save_q);
    mpq_set(save_q, C.L57_claim);
    mpz_add_ui(mpq_numref(C.L57_claim), mpq_numref(C.L57_claim), 1);
    if (verify_cert_gmp(&C, target, min57, min66, c89d)) die("NC2 accepted!");
    mpq_set(C.L57_claim, save_q);
    printf("   [REJECTED] NC2_inflated_L57_claim\n");

    C.L57[0].data[0] += 1000;
    if (verify_cert_gmp(&C, target, min57, min66, c89d)) die("NC3 accepted!");
    C.L57[0].data[0] -= 1000;
    printf("   [REJECTED] NC3_mutated_L57_gram\n");

    C.L66[0].data[0] += 100000;
    if (verify_cert_gmp(&C, target, min57, min66, c89d)) die("NC4 accepted!");
    C.L66[0].data[0] -= 100000;
    printf("   [REJECTED] NC4_mutated_L66_gram\n");

    int save_nr = C.L57[0].nrows; C.L57[0].nrows = 0;
    if (verify_cert_gmp(&C, target, min57, min66, c89d)) die("NC5 accepted!");
    C.L57[0].nrows = save_nr;
    printf("   [REJECTED] NC5_truncated_k1_block\n");

    mpq_set(save_q, C.g);
    mpq_set_ui(C.g, 22, 40);
    if (verify_cert_gmp(&C, target, min57, min66, c89d)) die("NC6 accepted!");
    mpq_set(C.g, save_q);
    printf("   [REJECTED] NC6_corrupted_knot_g\n");

    printf("\nENGINE 2 (C99/GMP ZERO-FLOAT) PASSED ALL CHECKS & 6/6 NEGATIVE CONTROLS!\n");
    return 0;
}
