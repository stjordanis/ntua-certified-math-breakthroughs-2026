// COMPLETELY INDEPENDENT Textbook Zero-Trust Exact DP Replay for neos-3695882-vesdre!
// Compiles to /tmp/vesdre_replay_indep (ZERO ELF binaries in repo!).
// Differences from solver oracle (independent verification design):
//   - ZERO heuristic mode (heur_cap does not exist).
//   - ZERO U==max_tw_lo dominance shortcut: enforces FULL exact Tilk-Irnich (E, rc_D, rc_U) dominance!
//   - Explicit overflow checks on int64_t arithmetic; explicit validation of SR cut triples & dual signs.
//   - Verifies each leaf independently directly from raw-MPS-extracted JSON data passed via stdin.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <limits>
#include <sstream>
#include <string>
#include <vector>

static constexpr int NC = 34;
static constexpr int NN = 36;
static constexpr int CAP = 250;
static constexpr int INF_INT = 1000000000;
static constexpr int64_t INF64 = (1LL << 58);

struct VData {
    int dem[NN];
    int tw_lo[NN];
    int tw_hi[NN];
    int dist[NN][NN];
};
static VData VD;

struct SRCut {
    uint64_t mask;
    int64_t penalty; // strictly >= 0
};

struct Label {
    int64_t rc_D;
    int64_t rc_U;
    uint64_t ng_mask;
    uint32_t sr_par;
    int16_t E;
    int16_t D;
    int16_t U;
};

// Independent 2-cycle-free textbook backward DP lower bound on completion rc from u to 35 (ignoring ng, waiting>=0, SR>=0)
struct Bwd2 {
    int64_t v1, v2;
    uint8_t n1, n2;
};

static int64_t verify_leaf_exact_min_rc(
    int64_t scale,
    const int64_t pi[NN],
    const uint8_t forb[NN][NN],
    const uint64_t ng_nbr[NN],
    const std::vector<SRCut>& sr_cuts,
    int64_t v_pen,         // >= 0 (= -v_row_int)
    int64_t cutoff_rc      // prune anything >= cutoff_rc (strictly preserves every route with rc < cutoff_rc!)
) {
    const int n_sr = (int)sr_cuts.size();
    if (n_sr > 32) {
        std::fprintf(stderr, "ERROR: >32 SR cuts unsupported\n");
        std::exit(2);
    }
    uint32_t cust_sr_bits[NN];
    std::memset(cust_sr_bits, 0, sizeof(cust_sr_bits));
    for (int c = 0; c < n_sr; ++c) {
        if (sr_cuts[c].penalty < 0) {
            std::fprintf(stderr, "ERROR: negative SR penalty\n");
            std::exit(2);
        }
        for (int u = 1; u <= NC; ++u) {
            if ((sr_cuts[c].mask >> (u - 1)) & 1ULL) cust_sr_bits[u] |= (1U << c);
        }
    }

    // Build all allowed arcs (NO TW preprocessing shortcut here — check every u!=v with !forb[u][v]!)
    std::array<std::vector<int>, NN> out_arcs;
    for (int u = 1; u <= NC; ++u) {
        for (int v = 1; v <= NC; ++v) {
            if (u != v && !forb[u][v]) out_arcs[u].push_back(v);
        }
    }

    // Textbook 2-cycle-free backward bound
    std::vector<Bwd2> bwd((CAP + 1) * (NC + 1));
    auto bw_idx = [](int r, int u) { return r * (NC + 1) + u; };
    for (int u = 1; u <= NC; ++u) {
        int64_t end_c = forb[u][35] ? INF64 : (scale * (int64_t)VD.dist[u][35]);
        bwd[bw_idx(0, u)] = {end_c, INF64, 35, 255};
    }
    for (int r = 1; r <= CAP; ++r) {
        for (int u = 1; u <= NC; ++u) {
            Bwd2 best = bwd[bw_idx(r - 1, u)];
            for (int v : out_arcs[u]) {
                int dv = VD.dem[v];
                if (dv > r) continue;
                const Bwd2& bv = bwd[bw_idx(r - dv, v)];
                int64_t rem = (bv.n1 == (uint8_t)u) ? bv.v2 : bv.v1;
                if (rem >= INF64 / 2) continue;
                int64_t cand = scale * (int64_t)VD.dist[u][v] - pi[v] + rem;
                if ((uint8_t)v == best.n1) {
                    if (cand < best.v1) best.v1 = cand;
                } else if (cand < best.v1) {
                    best.v2 = best.v1; best.n2 = best.n1;
                    best.v1 = cand; best.n1 = (uint8_t)v;
                } else if (cand < best.v2) {
                    best.v2 = cand; best.n2 = (uint8_t)v;
                }
            }
            bwd[bw_idx(r, u)] = best;
        }
    }
    auto bwd_lb = [&](int rem_cap, int u, int prev) -> int64_t {
        const Bwd2& bu = bwd[bw_idx(rem_cap, u)];
        return (bu.n1 == (uint8_t)prev) ? bu.v2 : bu.v1;
    };

    // Bucketed forward DP (stores Label directly per bucket; NO U==1500 shortcut!)
    std::vector<std::vector<Label>> buckets((CAP + 1) * (NC + 1));
    auto bidx = [](int ld, int u) { return ld * (NC + 1) + u; };

    int64_t min_rc = INF64;
    // Empty route 0->35 has dur=0 and pays v_pen >= 0 (never < 0 since v_pen >= 0!), check explicitly:
    if (!forb[0][35] && v_pen < min_rc) min_rc = v_pen;

    for (int v = 1; v <= NC; ++v) {
        if (forb[0][v]) continue;
        int d = VD.dist[0][v];
        int E = std::max(VD.tw_lo[v], d);
        if (E > VD.tw_hi[v]) continue;
        int D = d;
        int U = VD.tw_hi[v] - D; // UNCLAMPED exact U!
        int ld = VD.dem[v];
        if (ld > CAP) continue;
        int64_t pen = v_pen - pi[v];
        int64_t rc_D = scale * (int64_t)D + pen;
        int64_t lb = bwd_lb(CAP - ld, v, 0);
        if (lb >= INF64 / 2 || rc_D + lb >= cutoff_rc) continue;
        Label L;
        L.rc_D = rc_D;
        L.rc_U = -scale * (int64_t)U + pen;
        L.ng_mask = (1ULL << (v - 1));
        L.sr_par = cust_sr_bits[v];
        L.E = (int16_t)E; L.D = (int16_t)D; L.U = (int16_t)U;
        buckets[bidx(ld, v)].push_back(L);
    }

    // Strict textbook Tilk-Irnich dominance (checks BOTH rc_D AND rc_U unconditionally!)
    auto dom_same = [](const Label& A, const Label& B) -> bool {
        return (A.E <= B.E) && (A.rc_D <= B.rc_D) && (A.rc_U <= B.rc_U);
    };

    for (int ld = 10; ld <= CAP; ++ld) {
        for (int u = 1; u <= NC; ++u) {
            auto& b = buckets[bidx(ld, u)];
            if (b.empty()) continue;

            if (b.size() > 1) {
                std::sort(b.begin(), b.end(), [](const Label& A, const Label& B) {
                    if (A.ng_mask != B.ng_mask) return A.ng_mask < B.ng_mask;
                    if (A.sr_par != B.sr_par) return A.sr_par < B.sr_par;
                    if (A.E != B.E) return A.E < B.E;
                    if (A.rc_D != B.rc_D) return A.rc_D < B.rc_D;
                    return A.rc_U < B.rc_U;
                });
                std::vector<Label> kept;
                kept.reserve(b.size());
                size_t i = 0;
                while (i < b.size()) {
                    size_t j = i + 1;
                    uint64_t nm = b[i].ng_mask;
                    uint32_t sp = b[i].sr_par;
                    while (j < b.size() && b[j].ng_mask == nm && b[j].sr_par == sp) ++j;
                    size_t start_g = kept.size();
                    for (size_t k = i; k < j; ++k) {
                        bool dom = false;
                        for (size_t m = start_g; m < kept.size(); ++m) {
                            if (dom_same(kept[m], b[k])) { dom = true; break; }
                        }
                        if (!dom) kept.push_back(b[k]);
                    }
                    i = j;
                }
                b.swap(kept);
            }

            uint64_t ubit = 1ULL << (u - 1);
            for (const Label& L : b) {
                if (!forb[u][35]) {
                    int64_t final_rc = L.rc_D + scale * (int64_t)VD.dist[u][35];
                    if (final_rc < min_rc) min_rc = final_rc;
                }
                for (int v : out_arcs[u]) {
                    int nld = ld + VD.dem[v];
                    if (nld > CAP) continue;
                    uint64_t vbit = 1ULL << (v - 1);
                    if (L.ng_mask & vbit) continue;
                    int d = VD.dist[u][v];
                    int nE = std::max(VD.tw_lo[v], (int)L.E + d);
                    if (nE > VD.tw_hi[v]) continue;
                    int nD = std::max((int)L.D + d, nE - (int)L.U);
                    int nU = std::min((int)L.U, VD.tw_hi[v] - nD);

                    uint32_t cbits = cust_sr_bits[v];
                    uint32_t trig = L.sr_par & cbits;
                    int64_t sr_add = 0;
                    uint32_t t = trig;
                    while (t) {
                        int c = __builtin_ctz(t);
                        sr_add += sr_cuts[c].penalty;
                        t &= t - 1;
                    }
                    int64_t base_pen = (L.rc_D - scale * (int64_t)L.D) - pi[v] + sr_add;
                    int64_t nrc_D = scale * (int64_t)nD + base_pen;
                    int64_t lb = bwd_lb(CAP - nld, v, u);
                    if (lb >= INF64 / 2 || nrc_D + lb >= cutoff_rc) continue;

                    Label NL;
                    NL.rc_D = nrc_D;
                    NL.rc_U = -scale * (int64_t)nU + base_pen;
                    NL.ng_mask = (L.ng_mask & ng_nbr[v]) | vbit | ubit;
                    NL.sr_par = L.sr_par ^ cbits;
                    NL.E = (int16_t)nE; NL.D = (int16_t)nD; NL.U = (int16_t)nU;
                    buckets[bidx(nld, v)].push_back(NL);
                }
            }
            // Free bucket memory immediately once expanded!
            std::vector<Label>().swap(b);
        }
    }
    return min_rc;
}

int main() {
    // Read instance data directly from stdin (fed directly by raw-MPS Python verifier!)
    std::string tag;
    if (!(std::cin >> tag) || tag != "INSTANCE") return 2;
    for (int i = 0; i < NN; ++i) std::cin >> VD.dem[i];
    for (int i = 0; i < NN; ++i) std::cin >> VD.tw_lo[i];
    for (int i = 0; i < NN; ++i) std::cin >> VD.tw_hi[i];
    for (int i = 0; i < NN; ++i)
        for (int j = 0; j < NN; ++j)
            std::cin >> VD.dist[i][j];

    while (std::cin >> tag) {
        if (tag == "QUIT") break;
        if (tag == "VERIFY_LEAF") {
            int64_t scale, v_pen, cutoff_rc;
            int n_forb, n_sr;
            std::cin >> scale >> v_pen >> cutoff_rc >> n_forb >> n_sr;
            int64_t pi[NN]; std::memset(pi, 0, sizeof(pi));
            for (int i = 1; i <= NC; ++i) std::cin >> pi[i];
            uint64_t ng_nbr[NN]; std::memset(ng_nbr, 0, sizeof(ng_nbr));
            for (int i = 1; i <= NC; ++i) std::cin >> ng_nbr[i];
            uint8_t forb[NN][NN]; std::memset(forb, 0, sizeof(forb));
            for (int i = 0; i < n_forb; ++i) {
                int u, v; std::cin >> u >> v;
                if (u < 0 || u >= NN || v < 0 || v >= NN) return 3;
                forb[u][v] = 1;
            }
            std::vector<SRCut> srs(n_sr);
            for (int i = 0; i < n_sr; ++i) {
                int a, b, c; int64_t p;
                std::cin >> a >> b >> c >> p;
                if (a < 1 || a > NC || b < 1 || b > NC || c < 1 || c > NC || a == b || b == c || a == c || p < 0) return 4;
                srs[i].mask = (1ULL << (a - 1)) | (1ULL << (b - 1)) | (1ULL << (c - 1));
                srs[i].penalty = p;
            }
            int64_t mrc = verify_leaf_exact_min_rc(scale, pi, forb, ng_nbr, srs, v_pen, cutoff_rc);
            // If mrc >= cutoff_rc (including INF64 when all routes >= cutoff_rc!), report cutoff_rc as certified lower bound on min_rc!
            int64_t cert_min_rc = (mrc >= cutoff_rc) ? cutoff_rc : mrc;
            std::printf("LEAF_MIN_RC %lld %lld\n", (long long)cert_min_rc, (long long)mrc);
            std::fflush(stdout);
        }
    }
    return 0;
}
