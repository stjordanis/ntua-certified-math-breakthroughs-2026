// Zenodo v1.1 / ZIB Hardened Standalone Single-Threaded Pure-int64 Reference DP Verifier for H <= 16
// (2-half forest-strip Lagrangian dual certificates for MIPLIB 2017 xmas10 & xmas10-2).
//
// CRITICAL SOUNDNESS FIX OVER WAVE-13 xmas10_half16_replay.cpp:
//   Legacy xmas10_half16_replay.cpp packed component IDs into 3 bits per slot (0..7 -> max 8 components),
//   assuming ceil(16/2) = 8. On a BROKEN profile of height H=16 (cells 0..i in col c and i+1..15 in col c-1),
//   diagonal non-adjacency at even i allows up to 9 simultaneous connected components (observed 7 times on
//   xmas10 strip [0,15]!). In 3-bit packing, cid=9 wrote (9-1)=8=0b1000 into bits 45..48, silently aliasing
//   component 9 to component 1 when masked by &7ULL and causing false cycle rejections (unsound underestimates).
//
//   This v1.1 hardened replay uses 4 bits per slot (16 * 4 = 64 bits -> up to 15 components, ZERO extra memory)
//   plus an explicit runtime abort if component count ever reaches 15 or if H < 2 (where a cell would lie on
//   both seams and allow d_in = 0).
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <vector>

static constexpr int N = 30;
static constexpr int64_t NEG_INF = -(1LL << 58);

struct Key {
    uint32_t degs;   // 2 bits * 16 slots = 32 bits
    uint64_t comps;  // 4 bits * 16 slots = 64 bits (0=empty, 1..15=canonical component id)
    bool operator==(const Key &o) const noexcept { return degs == o.degs && comps == o.comps; }
};

struct KeyHash {
    size_t operator()(const Key &k) const noexcept {
        uint64_t h = k.comps ^ (uint64_t(k.degs) * 0x9e3779b97f4a7c15ULL);
        h ^= h >> 30; h *= 0xbf58476d1ce4e5b9ULL;
        h ^= h >> 27; h *= 0x94d049bb133111ebULL;
        return size_t(h ^ (h >> 31));
    }
};

static inline Key pack_canonical(int H, const int *d, const int *c) {
    int mp[16] = {};
    int nxt = 1;
    uint32_t degs = 0;
    uint64_t comps = 0;
    for (int j = 0; j < H; ++j) {
        if (d[j] == 0) continue;
        int nc = mp[c[j]];
        if (!nc) {
            nc = mp[c[j]] = nxt++;
            if (nc >= 15) {
                std::cerr << "FATAL: component count overflow (>= 15)!\n";
                std::abort();
            }
        }
        degs |= uint32_t(d[j]) << (2 * j);
        comps |= uint64_t(nc) << (4 * j);
    }
    return Key{degs, comps};
}

static int64_t run_case_dp(
    int r0, int r1,
    const int fix[16][N],
    const int64_t cw[16][N],
    const int64_t te[N], const int64_t tb[N],
    const int64_t be[N], const int64_t bb[N]
) {
    int H = r1 - r0 + 1;
    bool has_top = (r0 > 0);
    bool has_bot = (r1 < N - 1);

    auto allow_deg = [&](int i, int c) -> int {
        int gr = r0 + i;
        if ((gr == 0 && c == 0) || (gr == N - 1 && c == N - 1)) return (1 << 1);
        if ((i == 0 && has_top) || (i == H - 1 && has_bot)) return (1 << 1) | (1 << 2);
        return (1 << 2);
    };
    auto reward = [&](int i, int c, int df) -> int64_t {
        int64_t w = 0;
        if (i == 0 && has_top) w += (df == 1 ? te[c] : tb[c]);
        if (i == H - 1 && has_bot) w += (df == 1 ? be[c] : bb[c]);
        return w;
    };

    std::unordered_map<Key, int64_t, KeyHash> cur, nxt;
    cur.reserve(8192);
    nxt.reserve(8192);
    cur[Key{0, 0}] = 0;

    int d[16], cp[16];
    for (int c = 0; c < N; ++c) {
        for (int i = 0; i < H; ++i) {
            nxt.clear();
            int fx = fix[i][c];
            int al_left = (c > 0) ? allow_deg(i, c - 1) : 0;

            for (const auto &kv : cur) {
                const Key &st = kv.first;
                int64_t val = kv.second;

                int ld = (c > 0) ? int((st.degs >> (2 * i)) & 3U) : 0;
                int lc = (c > 0) ? int((st.comps >> (4 * i)) & 15ULL) : 0;
                int ud = (i > 0) ? int((st.degs >> (2 * (i - 1))) & 3U) : 0;
                int uc = (i > 0) ? int((st.comps >> (4 * (i - 1))) & 15ULL) : 0;

                for (int x = 0; x <= 1; ++x) {
                    if (fx != -1 && x != fx) continue;

                    int64_t nv = val;
                    if (ld > 0) {
                        int ldf = (ld - 1) + x;
                        if (ldf > 2 || ((al_left & (1 << ldf)) == 0)) continue;
                        nv += reward(i, c - 1, ldf);
                    }
                    if (x == 1 && ud > 0) {
                        if (ud == 3) continue;
                        if (ld > 0 && lc == uc) continue;
                    }

                    for (int j = 0; j < H; ++j) {
                        d[j] = int((st.degs >> (2 * j)) & 3U);
                        cp[j] = int((st.comps >> (4 * j)) & 15ULL);
                    }
                    if (x == 0) {
                        d[i] = 0; cp[i] = 0;
                    } else {
                        nv += cw[i][c];
                        int md = (ld > 0 ? 1 : 0) + (ud > 0 ? 1 : 0);
                        int nc = 15;
                        if (ld > 0 && ud > 0) {
                            nc = lc;
                            for (int j = 0; j < H; ++j) if (cp[j] == uc) cp[j] = lc;
                            d[i - 1] = ud + 1;
                        } else if (ld > 0) {
                            nc = lc;
                        } else if (ud > 0) {
                            nc = uc;
                            d[i - 1] = ud + 1;
                        }
                        d[i] = md + 1; cp[i] = nc;
                    }

                    if (c == N - 1 && i > 0 && d[i - 1] > 0) {
                        int dfu = d[i - 1] - 1;
                        if ((allow_deg(i - 1, N - 1) & (1 << dfu)) == 0) continue;
                        nv += reward(i - 1, N - 1, dfu);
                    }
                    if (c == N - 1 && i == H - 1 && d[H - 1] > 0) {
                        int dfl = d[H - 1] - 1;
                        if ((allow_deg(H - 1, N - 1) & (1 << dfl)) == 0) continue;
                        nv += reward(H - 1, N - 1, dfl);
                    }

                    if (i > 0 && c < N - 1 && d[i - 1] == 1 && ((allow_deg(i - 1, c) & (1 << 1)) == 0)) continue;
                    if (i == H - 1 && c < N - 1 && d[H - 1] == 1 && ((allow_deg(H - 1, c) & (1 << 1)) == 0)) continue;

                    Key nk = pack_canonical(H, d, cp);
                    auto it = nxt.find(nk);
                    if (it == nxt.end() || nv > it->second) nxt[nk] = nv;
                }
            }
            cur.swap(nxt);
        }
    }

    int64_t best = NEG_INF;
    for (const auto &kv : cur) if (kv.second > best) best = kv.second;
    return best;
}

int main() {
    int r0, r1, tp, n_cases;
    if (!(std::cin >> r0 >> r1 >> tp >> n_cases)) return 1;
    int H = r1 - r0 + 1;
    // Require H >= 2 so no cell simultaneously borders top and bottom seams (or holds endpoint on seam)
    if (H < 2 || H > 16) return 2;
    if (tp != 0) return 4;
    int base_fix[16][N];
    int64_t cw[16][N], te[N], tb[N], be[N], bb[N];
    for (int i = 0; i < H; ++i) for (int c = 0; c < N; ++c) std::cin >> base_fix[i][c];
    for (int i = 0; i < H; ++i) for (int c = 0; c < N; ++c) std::cin >> cw[i][c];
    for (int c = 0; c < N; ++c) std::cin >> te[c];
    for (int c = 0; c < N; ++c) std::cin >> tb[c];
    for (int c = 0; c < N; ++c) std::cin >> be[c];
    for (int c = 0; c < N; ++c) std::cin >> bb[c];
    int nu = 0;
    std::cin >> nu;
    if (nu != 0) return 3;

    int64_t overall_best = NEG_INF;
    for (int k = 0; k < n_cases; ++k) {
        int fix[16][N];
        for (int i = 0; i < H; ++i) for (int c = 0; c < N; ++c) fix[i][c] = base_fix[i][c];
        int mf = 0;
        std::cin >> mf;
        bool ok = true;
        for (int f = 0; f < mf; ++f) {
            int li, lc, lv;
            std::cin >> li >> lc >> lv;
            if (fix[li][lc] != -1 && fix[li][lc] != lv) ok = false;
            fix[li][lc] = lv;
        }
        if (ok) {
            int64_t v = run_case_dp(r0, r1, fix, cw, te, tb, be, bb);
            if (v > overall_best) overall_best = v;
        }
    }
    std::cout << overall_best << "\n";
    return 0;
}
