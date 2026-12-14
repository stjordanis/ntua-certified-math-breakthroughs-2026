// Clean-Room Wave-16 Hostile Soundness Referee #8 Exact Integer Broken-Profile DP Verifier
// Written 100% from scratch. Zero shared code with Wave-15 closer or legacy 3-bit code.
//
// Mathematical model for a horizontal strip [r_lo .. r_hi] (height H = r_hi - r_lo + 1 <= 16,
// width W = 30):
//   Maximizes:
//     sum_{r,c} cw[r][c] * x(r,c)
//     + sum_c (w_top_exit[c] * top_exit(c) + w_top_block[c] * top_block(c))     [if has_top_seam]
//     + sum_c (w_bot_exit[c] * bot_exit(c) + w_bot_block[c] * bot_block(c))     [if has_bot_seam]
//   over all x in {0,1}^{H x W} such that:
//     1. Fixed cells respected: fix[r][c] == 0 => x=0, fix[r][c] == 1 => x=1.
//     2. Induced subgraph G[x] is an ACYCLIC FOREST (no cycles => automatically no 2x2 squares).
//     3. Degree constraints for every active cell (r,c) with x(r,c) == 1:
//        - Global endpoints (if inside strip): deg_in_strip == 1.
//        - Interior non-seam cells: deg_in_strip == 2.
//        - Top-seam cells (r == 0 when has_top_seam):
//            deg_in_strip == 1 (top_exit, permitted iff top_exit_ok[c] == 1)
//            OR deg_in_strip == 2 (top_block).
//        - Bot-seam cells (r == H-1 when has_bot_seam):
//            deg_in_strip == 1 (bot_exit, permitted iff bot_exit_ok[c] == 1)
//            OR deg_in_strip == 2 (bot_block).
//
// Overflow safety:
//   - Component IDs packed in uint64_t at 4 bits per slot (supports 1..15 components, strictly > max
//     possible broken-profile component count ceil(16/2)+1 = 9). Hard abort on any ID overflow.
//   - In-strip degrees packed in uint32_t at 2 bits per slot (0..2).
//   - Objective values in int64_t with explicit checked addition against +-4e18 sentinel bounds.

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

namespace {

constexpr int64_t NEG_INF = -(1LL << 61);
constexpr int64_t SCORE_GUARD = (1LL << 58);

struct StateKey {
    uint64_t comp;
    uint32_t deg;
    bool operator==(const StateKey& o) const noexcept {
        return comp == o.comp && deg == o.deg;
    }
};

// Fast dense-entries + sparse-bucket flat hash map for (StateKey -> int64_t max value).
// Iterating over active entries is O(size) linear memory scan; clearing resets only touched buckets
// or shrinks/clears cleanly without scanning huge empty tables!
class FlatStateMap {
public:
    struct Entry {
        uint64_t comp;
        uint32_t deg;
        uint32_t pad;
        int64_t val;
    };

    explicit FlatStateMap(size_t init_cap_pow2 = 4096) {
        init_table(init_cap_pow2);
    }

    void reset_for_hint(size_t expected_entries) {
        size_t need = 4096;
        while (need < expected_entries * 2) need <<= 1;
        // If current bucket array is way bigger than needed (e.g., > 4x), shrink;
        // otherwise clear only used buckets when sparse or memset when dense.
        if (cap_ > need * 4 && cap_ > (1ULL << 18)) {
            init_table(need);
            return;
        }
        if (entries_.size() * 8 < cap_) {
            for (uint32_t b : touched_buckets_) buckets_[b] = 0;
        } else {
            std::memset(buckets_.data(), 0, cap_ * sizeof(uint32_t));
        }
        entries_.clear();
        touched_buckets_.clear();
    }

    size_t size() const noexcept { return entries_.size(); }
    const std::vector<Entry>& entries() const noexcept { return entries_; }

    inline void update_max(uint64_t comp, uint32_t deg, int64_t val) {
        if ((entries_.size() + 1) * 10 >= cap_ * 6) {
            rehash(cap_ << 1);
        }
        size_t idx = hash_key(comp, deg) & mask_;
        while (true) {
            uint32_t pos = buckets_[idx];
            if (pos == 0) {
                uint32_t new_pos = static_cast<uint32_t>(entries_.size()) + 1;
                entries_.push_back(Entry{comp, deg, 0, val});
                buckets_[idx] = new_pos;
                touched_buckets_.push_back(static_cast<uint32_t>(idx));
                return;
            }
            Entry& e = entries_[pos - 1];
            if (e.comp == comp && e.deg == deg) {
                if (val > e.val) e.val = val;
                return;
            }
            idx = (idx + 1) & mask_;
        }
    }

private:
    std::vector<Entry> entries_;
    std::vector<uint32_t> buckets_;
    std::vector<uint32_t> touched_buckets_;
    size_t cap_ = 0;
    size_t mask_ = 0;

    static inline uint64_t mix64(uint64_t x) noexcept {
        x ^= x >> 30;
        x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27;
        x *= 0x94d049bb133111ebULL;
        x ^= x >> 31;
        return x;
    }

    static inline uint64_t hash_key(uint64_t comp, uint32_t deg) noexcept {
        return mix64(comp ^ (mix64(static_cast<uint64_t>(deg) + 0x9e3779b97f4a7c15ULL)));
    }

    void init_table(size_t cap_pow2) {
        cap_ = cap_pow2;
        mask_ = cap_ - 1;
        entries_.clear();
        touched_buckets_.clear();
        buckets_.assign(cap_, 0);
    }

    void rehash(size_t new_cap) {
        cap_ = new_cap;
        mask_ = cap_ - 1;
        buckets_.assign(cap_, 0);
        touched_buckets_.clear();
        touched_buckets_.reserve(entries_.size());
        for (uint32_t i = 0; i < entries_.size(); ++i) {
            const Entry& e = entries_[i];
            size_t idx = hash_key(e.comp, e.deg) & mask_;
            while (buckets_[idx] != 0) idx = (idx + 1) & mask_;
            buckets_[idx] = i + 1;
            touched_buckets_.push_back(static_cast<uint32_t>(idx));
        }
    }
};

inline int64_t checked_add(int64_t a, int64_t b) {
    __int128 s = static_cast<__int128>(a) + static_cast<__int128>(b);
    if (s > SCORE_GUARD || s < -SCORE_GUARD) {
        std::cerr << "FATAL_SCORE_OVERFLOW\n";
        std::exit(98);
    }
    return static_cast<int64_t>(s);
}

struct StripInput {
    int H = 0;
    int W = 0;
    int has_top_seam = 0;
    int has_bot_seam = 0;
    int ep0_r = -1, ep0_c = -1;
    int ep1_r = -1, ep1_c = -1;
    std::vector<std::vector<int>> fix;       // -1 free, 0 fixed 0, 1 fixed 1
    std::vector<std::vector<int64_t>> cw;    // cell weight
    std::vector<int> top_exit_ok;
    std::vector<int64_t> w_top_exit;
    std::vector<int64_t> w_top_block;
    std::vector<int> bot_exit_ok;
    std::vector<int64_t> w_bot_exit;
    std::vector<int64_t> w_bot_block;
};

struct DPResult {
    int64_t best_val = NEG_INF;
    int max_nc_seen = 0;
    uint64_t states_with_nc_ge_9 = 0;
    size_t peak_states = 0;
    bool feasible = false;
};

inline bool is_endpoint(const StripInput& in, int r, int c) noexcept {
    return (r == in.ep0_r && c == in.ep0_c) || (r == in.ep1_r && c == in.ep1_c);
}

inline int max_deg_for_cell(const StripInput& in, int r, int c) noexcept {
    return is_endpoint(in, r, c) ? 1 : 2;
}

inline int min_deg_for_cell(const StripInput& in, int r, int c) noexcept {
    if (is_endpoint(in, r, c)) return 1;
    if (in.has_top_seam && r == 0 && in.top_exit_ok[c]) return 1;
    if (in.has_bot_seam && r == in.H - 1 && in.bot_exit_ok[c]) return 1;
    return 2;
}

// Finalize cell (r, c) once no future neighbors can connect to it.
// Returns true if valid, and adds any seam exit/block weight into bonus_out.
inline bool finalize_cell(const StripInput& in, int r, int c, int final_deg, int64_t& bonus_out) noexcept {
    bonus_out = 0;
    if (is_endpoint(in, r, c)) {
        return final_deg == 1;
    }
    if (in.has_top_seam && r == 0) {
        if (final_deg == 1) {
            if (!in.top_exit_ok[c]) return false;
            bonus_out = in.w_top_exit[c];
            return true;
        }
        if (final_deg == 2) {
            bonus_out = in.w_top_block[c];
            return true;
        }
        return false;
    }
    if (in.has_bot_seam && r == in.H - 1) {
        if (final_deg == 1) {
            if (!in.bot_exit_ok[c]) return false;
            bonus_out = in.w_bot_exit[c];
            return true;
        }
        if (final_deg == 2) {
            bonus_out = in.w_bot_block[c];
            return true;
        }
        return false;
    }
    return final_deg == 2;
}

DPResult solve_strip_dp(const StripInput& in, bool use_sat_sentinel) {
    if (in.H < 2 || in.H > 16) {
        std::cerr << "FATAL_INVALID_H: " << in.H << "\n";
        std::exit(97);
    }
    if (in.has_top_seam && in.has_bot_seam && in.H < 2) {
        std::cerr << "FATAL_OVERLAPPING_SEAMS\n";
        std::exit(97);
    }

    FlatStateMap cur(1024), nxt(1024);
    cur.update_max(0ULL, 0U, 0LL);

    DPResult res;
    res.peak_states = 1;

    const int H = in.H;
    const int W = in.W;

    for (int c = 0; c < W; ++c) {
        for (int r = 0; r < H; ++r) {
            nxt.reset_for_hint(cur.size());
            const int cell_fix = in.fix[r][c];
            const int64_t cell_w = in.cw[r][c];
            const int cur_max_deg = max_deg_for_cell(in, r, c);
            const int cur_min_deg = min_deg_for_cell(in, r, c);
            const int up_max_deg = (r > 0) ? max_deg_for_cell(in, r - 1, c) : 0;
            const int up_min_deg = (r > 0) ? min_deg_for_cell(in, r - 1, c) : 0;
            const int up_rem_right = (r > 0 && c + 1 < W && in.fix[r - 1][c + 1] != 0) ? 1 : 0;
            const int cur_rem_down = (r + 1 < H && in.fix[r + 1][c] != 0) ? 1 : 0;
            const int cur_rem_right = (c + 1 < W && in.fix[r][c + 1] != 0) ? 1 : 0;

            for (const auto& slot : cur.entries()) {
                const uint64_t comp_bits = slot.comp;
                const uint32_t deg_bits = slot.deg;
                const int64_t base_val = slot.val;

                uint8_t comp[16];
                uint8_t deg[16];
                for (int j = 0; j < H; ++j) {
                    comp[j] = static_cast<uint8_t>((comp_bits >> (4 * j)) & 0xFULL);
                    deg[j] = static_cast<uint8_t>((deg_bits >> (2 * j)) & 0x3U);
                }

                const bool left_on = (c > 0) && (comp[r] != 0);
                const bool up_on = (r > 0) && (comp[r - 1] != 0);

                // Branch 0: x(r, c) = 0
                if (cell_fix != 1) {
                    bool ok = true;
                    // Exact future-degree feasibility for UP neighbor (r-1, c):
                    // Since x(r,c)=0, (r-1,c) only has at most up_rem_right future neighbors left!
                    if (up_on && (deg[r - 1] + up_rem_right < up_min_deg)) {
                        ok = false;
                    }
                    int64_t bonus = 0;
                    if (ok && left_on) {
                        ok = finalize_cell(in, r, c - 1, deg[r], bonus);
                    }
                    if (ok) {
                        uint8_t ncomp[16];
                        uint8_t ndeg[16];
                        std::memcpy(ncomp, comp, H);
                        std::memcpy(ndeg, deg, H);
                        ncomp[r] = 0;
                        ndeg[r] = 0;

                        // Canonicalize component IDs strictly in 1..15 (or 1..14 + 15 sentinel)
                        uint8_t remap[16];
                        std::memset(remap, 0, sizeof(remap));
                        uint8_t next_id = 0;
                        uint64_t new_cb = 0;
                        uint32_t new_db = 0;
                        for (int j = 0; j < H; ++j) {
                            uint8_t cid = ncomp[j];
                            uint8_t dj = ndeg[j];
                            if (cid != 0) {
                                if (use_sat_sentinel && cid == 15) {
                                    new_cb |= (15ULL << (4 * j));
                                } else {
                                    uint8_t mapped = remap[cid];
                                    if (mapped == 0) {
                                        ++next_id;
                                        if ((use_sat_sentinel && next_id > 14) || (!use_sat_sentinel && next_id > 15)) {
                                            std::cerr << "FATAL_COMPONENT_OVERFLOW_B0: next_id=" << int(next_id) << "\n";
                                            std::exit(99);
                                        }
                                        mapped = next_id;
                                        remap[cid] = mapped;
                                    }
                                    new_cb |= (static_cast<uint64_t>(mapped) << (4 * j));
                                }
                                new_db |= (static_cast<uint32_t>(dj) << (2 * j));
                            }
                        }
                        if (next_id > res.max_nc_seen) res.max_nc_seen = next_id;
                        if (next_id >= 9) ++res.states_with_nc_ge_9;
                        nxt.update_max(new_cb, new_db, checked_add(base_val, bonus));
                    }
                }

                // Branch 1: x(r, c) = 1
                if (cell_fix != 0) {
                    bool ok = true;
                    int64_t bonus = 0;

                    // Check UP neighbor degree cap and exact future-degree lower bound
                    if (up_on) {
                        if (deg[r - 1] + 1 > up_max_deg) ok = false;
                        if (deg[r - 1] + 1 + up_rem_right < up_min_deg) ok = false;
                        // Sanity: sentinel 15 cannot accept edges
                        if (use_sat_sentinel && comp[r - 1] == 15) ok = false;
                    }
                    // Check LEFT neighbor finalization (gains +1 edge to (r,c))
                    if (ok && left_on) {
                        if (use_sat_sentinel && comp[r] == 15) {
                            ok = false;
                        } else {
                            ok = finalize_cell(in, r, c - 1, deg[r] + 1, bonus);
                        }
                    }
                    // Check current cell initial degree against its max_deg and future-degree feasibility
                    const int new_deg_cur = (up_on ? 1 : 0) + (left_on ? 1 : 0);
                    if (ok && new_deg_cur > cur_max_deg) ok = false;
                    if (ok && new_deg_cur + cur_rem_down + cur_rem_right < cur_min_deg) ok = false;

                    // Cycle check: if both UP and LEFT are on and already share the same component -> CYCLE!
                    if (ok && up_on && left_on && comp[r - 1] == comp[r]) {
                        ok = false;
                    }

                    if (ok) {
                        uint8_t ncomp[16];
                        uint8_t ndeg[16];
                        std::memcpy(ncomp, comp, H);
                        std::memcpy(ndeg, deg, H);

                        uint8_t cur_cid = 0;
                        if (up_on && left_on) {
                            uint8_t c_up = comp[r - 1];
                            uint8_t c_left = comp[r];
                            cur_cid = c_up;
                            for (int j = 0; j < H; ++j) {
                                if (ncomp[j] == c_left) ncomp[j] = c_up;
                            }
                            ndeg[r - 1] = static_cast<uint8_t>(deg[r - 1] + 1);
                        } else if (up_on) {
                            cur_cid = comp[r - 1];
                            ndeg[r - 1] = static_cast<uint8_t>(deg[r - 1] + 1);
                        } else if (left_on) {
                            cur_cid = comp[r];
                        } else {
                            cur_cid = 14; // temporary fresh ID; wait: could 14 already be in use!
                            // Find a guaranteed unused temp ID in 1..16 using uint8_t temp array!
                            bool used[18] = {false};
                            for (int j = 0; j < H; ++j) {
                                if (j != r && ncomp[j] < 18) used[ncomp[j]] = true;
                            }
                            cur_cid = 0;
                            for (uint8_t cand = 1; cand <= 17; ++cand) {
                                if (!used[cand]) { cur_cid = cand; break; }
                            }
                            if (cur_cid == 0) {
                                std::cerr << "FATAL_TEMP_CID_EXHAUSTED\n";
                                std::exit(99);
                            }
                        }

                        ncomp[r] = cur_cid;
                        ndeg[r] = static_cast<uint8_t>(new_deg_cur);

                        // Optional saturation sentinel on UP cell and current cell (both cannot gain more edges)
                        if (use_sat_sentinel) {
                            if (up_on && ndeg[r - 1] == up_max_deg) {
                                ncomp[r - 1] = 15;
                            }
                            if (ndeg[r] == cur_max_deg) {
                                ncomp[r] = 15;
                            }
                        }

                        // Canonicalize component IDs in 1..15 (or 1..14 + 15 sentinel)
                        uint8_t remap[18];
                        std::memset(remap, 0, sizeof(remap));
                        uint8_t next_id = 0;
                        uint64_t new_cb = 0;
                        uint32_t new_db = 0;
                        for (int j = 0; j < H; ++j) {
                            uint8_t cid = ncomp[j];
                            uint8_t dj = ndeg[j];
                            if (cid != 0) {
                                if (use_sat_sentinel && cid == 15) {
                                    new_cb |= (15ULL << (4 * j));
                                } else {
                                    uint8_t mapped = remap[cid];
                                    if (mapped == 0) {
                                        ++next_id;
                                        if ((use_sat_sentinel && next_id > 14) || (!use_sat_sentinel && next_id > 15)) {
                                            std::cerr << "FATAL_COMPONENT_OVERFLOW_B1: next_id=" << int(next_id) << "\n";
                                            std::exit(99);
                                        }
                                        mapped = next_id;
                                        remap[cid] = mapped;
                                    }
                                    new_cb |= (static_cast<uint64_t>(mapped) << (4 * j));
                                }
                                new_db |= (static_cast<uint32_t>(dj) << (2 * j));
                            }
                        }
                        if (next_id > res.max_nc_seen) res.max_nc_seen = next_id;
                        if (next_id >= 9) ++res.states_with_nc_ge_9;
                        int64_t nv = checked_add(checked_add(base_val, cell_w), bonus);
                        nxt.update_max(new_cb, new_db, nv);
                    }
                }
            }
            std::swap(cur, nxt);
            if (cur.size() > res.peak_states) res.peak_states = cur.size();
        }
    }

    // Finalize all H cells on the final column W - 1
    for (const auto& slot : cur.entries()) {
        bool ok = true;
        int64_t total_bonus = 0;
        for (int j = 0; j < H; ++j) {
            uint8_t cid = static_cast<uint8_t>((slot.comp >> (4 * j)) & 0xFULL);
            if (cid != 0) {
                uint8_t dj = static_cast<uint8_t>((slot.deg >> (2 * j)) & 0x3U);
                int64_t b = 0;
                if (!finalize_cell(in, j, W - 1, dj, b)) {
                    ok = false;
                    break;
                }
                total_bonus = checked_add(total_bonus, b);
            }
        }
        if (ok) {
            int64_t fv = checked_add(slot.val, total_bonus);
            if (!res.feasible || fv > res.best_val) {
                res.best_val = fv;
                res.feasible = true;
            }
        }
    }
    return res;
}

// Built-in hostile self-test: constructs an H=16, W=30 grid containing an explicit
// 9-component broken-profile valid induced forest and verifies exact optimality without overflow.
int run_9comp_selftest() {
    // Construct 8 horizontal parallel segments on even rows r = 0,2,4,6,8,10,12,14 (each length 3: c=0..2,
    // all active with endpoints? Better: use has_bot_seam=1 and has_top_seam=1!
    // Wait: make a simple 9-component forest on H=16, W=4 with endpoints/seam:
    // Actually, for a valid induced forest on H=16 with bot_seam (row 15) and top_seam (row 0):
    // Even simpler: build a known fixed grid on H=16, W=30 where 9 distinct components appear
    // simultaneously across column boundary c=1 -> c=2:
    //   rows 0,2,4,6,8,10,12,14 have horizontal U-turns entering from seam? No, row 0..14 interior cells need deg=2!
    //   So create 8 separate closed U-shapes? No, U-shape needs 2 seam exits -> requires connecting to row 15!
    //   To get 9 simultaneous components at column c, row r=14:
    //   Use a zigzag snake that goes up and down across the entire H=16 strip!
    //   Even cleaner: put 9 vertical pillars or 8 horizontal bars that all connect at the right to a comb!
    //   YES! A comb with 8 horizontal tines on rows 0,2,4,6,8,10,12,14 starting at c=1..2 and joining a vertical
    //   spine at c=3 (Wait: a spine vertex has deg 3 -> illegal!).
    //   For deg <= 2 (simple paths!), make 8 concentric nested U-loops (arches) opening to the right,
    //   connecting on the right at c=29..20 and opening to the left? Wait: an arch on rows (0, 2) starts at (0, c)
    //   goes right, turns down at (1, c+k), goes left on row 2! That gives TWO rows per component, wait:
    //   No! Every U-bend on the left side creates ONE new component at the left, and closes at the right!
    //   Wait: at the left edge of a single column, rows (0,1,2) can't have 2 separate components if connected.
    //   To have 9 simultaneous components at broken profile (r=14, c):
    //     Slots 0,2,4,6,8,10,12,14 (in col c) + Slot 15 (in col c-1) must belong to 9 DISTINCT components
    //     in the prefix [cols 0..c-1] U [(0..14, c)]!
    //     How does each of the 8 even rows r = 0, 2, 4, 6, 8, 10, 12, 14 start its OWN component at column c
    //     with deg=2? At column c-1, it bends from row r to row r+1? No, that takes 2 rows!
    //     WAIT: At column c, a single active cell (r, c) with (r-1,c)=0 and (r,c-1)=0 starts a BRAND NEW
    //     component of size 1 (deg = 0 so far! Later it will connect to (r+1, c) and (r, c+1) to get deg = 2!!)!
    //   OH!! YES!! Look at a staircase of 8 arches:
    //     At col c, cells (0,c), (2,c), (4,c), (6,c), (8,c), (10,c), (12,c), (14,c) are ALL newly started
    //     with deg=0 (left neighbor = 0, up neighbor = 0), and (15, c-1) is an active seam exit from earlier!
    //     Then in col c+1, each (2k, c) goes right to (2k, c+1) AND down to (2k+1, c)? No, (2k+1, c) is in col c!
    //     Ah! In col c, if (2k, c) has deg=0 and (2k+1, c)=0, then (2k, c) can ONLY get at most 1 more edge (from (2k, c+1))!
    //     So (2k, c) MUST have had (2k, c-1)=1 (coming from left) so it has deg=1 now and gets deg=2 at (2k, c+1)!
    //     And for (2k, c) and (2k+2, c) to be in DIFFERENT components in the prefix [0..c], they can be 8 disjoint
    //     horizontal lines coming from 8 U-loops? No, a U-loop uses 2 rows -> 8 paths need 16 endpoints on the left?
    //     They come from 8 U-loops whose bottom legs were at different columns? No, 2*8=16 rows!
    //     Wait: at row 0..14 even rows (8 rows), each path goes:
    //       (2k, c) -> (2k, c-1) -> ... -> turns DOWN at column c_k to (2k+1, c_k), then goes RIGHT on row 2k+1
    //       Wait: if it goes right on row 2k+1, then at col c-1 it's STILL on row 2k+1 -> same component!
    //     UNLESS it turns DOWN at col c_k < c-1, goes to row 2k+1, and goes LEFT to join the previous one —
    //     forming a spiral/meander that enters from row 15 (the seam)!!
    //     YES!! Let a path start at seam (15, 0), go up to row 0, zig-zag!
    //     Even better: construct a concrete H=16, W=30 single valid induced forest with 9 components at broken profile
    //     by starting 8 independent paths at top seam (has_top_seam=1) OR bot seam (has_bot_seam=1)!
    //     Wait: with has_top_seam=1 AND has_bot_seam=1:
    //     No, let's use has_bot_seam=1 ONLY (identical to Strip 0 of xmas10!):
    //     Can a valid Strip-0 induced forest have 9 simultaneous components at broken profile (r=14, c)?
    //     YES! Suppose 9 disjoint vertical columns/snakes rise from row 15 (at cols 0, 2, 4, 6, 8, 10, 12, 14, 16)
    //     and bend right onto rows 0, 2, 4, 6, 8, 10, 12, 14, 15 respectively!!
    //     CHECK THAT!!
    //       Path k (for k = 0..7): starts at seam exit (15, 2k) [deg=1], goes straight UP column 2k to row 2k,
    //       then turns RIGHT along row 2k all the way to column 18+2k, then goes straight DOWN column 18+2k
    //       back to seam exit (15, 18+2k) [Wait: crossing! To avoid crossing, nest them!]:
    //       Path k (k=0..7): starts at seam exit (15, 2k), goes UP col 2k to row 2k, goes RIGHT along row 2k
    //       to col (29 - 2k), then goes DOWN col (29 - 2k) to seam exit (15, 29 - 2k)!!
    //       Wait: col 2k for k=0..7 is cols 0,2,4,6,8,10,12,14.
    //       Col (29-2k) for k=0..7 is cols 29,27,25,23,21,19,17,15!
    //       HOLD ON! Look at col 16, row 15!!
    //       At column c = 15 (before processing r=15, right after r=14):
    //       Path 0..7 occupy rows 0, 2, 4, 6, 8, 10, 12, 14 in col 15 -> 8 DISTINCT components!
    //       AND add Path 8: a single cell? No, a 2-cell seam-to-seam horizontal bar at (15, 14)? Wait (15,14) is Path 7!
    //       Shift Path k right legs to cols 29,27,25,23,21,19,17,15? No, make W=34 or pack Path 8 at (15,15)-(15,16)??
    //       WAIT: Path 7 uses col 14 going UP to row 14, then goes RIGHT on row 14 to col 15? No, if col 14..15 has
    //       (15,14)-(14,14)-(14,15)-(15,15) that's a 2x2 square!
    //       Instead, put Path 0..7 left legs at cols 0,2,4,6,8,10,12,14 (Wait: 8*2 = 16 cols) and right legs at
    //       cols 31,29,27,25,23,21,19,17 (W=32 -> Wait: W can be 32 in our self-test, or use W=30 with
    //       Path 8 at (15, 15) going down? No, (15,15) can be a 1-cell? No, deg>=1!).
    //       With W=34 (our DP handles any W!):
    //         Path k (k=0..7): (15, 2k) -> up col 2k to (2k, 2k) -> right row 2k to (2k, 33-2k) -> down col 33-2k to (15, 33-2k).
    //         Path 8: (15, 16) -- (15, 17) (Wait: both have deg=1 -> BOTH are valid seam exits!!).
    //       NOW CHECK COLUMN c = 17, RIGHT AFTER PROCESSING r = 14 (broken profile slots 0..14 in col 17, slot 15 in col 16):
    //         Slots 0,2,4,6,8,10,12,14 in col 17 belong to Paths 0..7 (8 distinct components, ALL with deg=1!).
    //         Slot 15 in col 16 is (15, 16), which belongs to Path 8 (9th distinct component, deg=0 -> will get deg=1 at (15,17))!
    //       ALL 9 COMPONENTS ARE SIMULTANEOUSLY ON THE BROKEN PROFILE AND ALL 9 HAVE deg < 2!!
    //       AND EVERY SINGLE CELL HAS EXACT VALID DEGREE AND ZERO CYCLES!
    const int H = 16, W = 34;
    StripInput in;
    in.H = H; in.W = W;
    in.has_top_seam = 0; in.has_bot_seam = 1;
    in.fix.assign(H, std::vector<int>(W, 0));
    in.cw.assign(H, std::vector<int64_t>(W, 1));
    in.bot_exit_ok.assign(W, 1);
    in.w_bot_exit.assign(W, 0);
    in.w_bot_block.assign(W, 0);

    int expected_cells = 0;
    auto set_on = [&](int r, int c) {
        if (in.fix[r][c] == 0) {
            in.fix[r][c] = 1;
            ++expected_cells;
        }
    };
    for (int k = 0; k < 8; ++k) {
        int cL = 2 * k;
        int cR = 33 - 2 * k;
        int rTop = 2 * k;
        for (int r = 15; r >= rTop; --r) set_on(r, cL);
        for (int c = cL; c <= cR; ++c) set_on(rTop, c);
        for (int r = rTop; r <= 15; ++r) set_on(r, cR);
    }
    // Path 8: 2-cell seam bar at (15, 16) -- (15, 17)
    // Verify separation from Path 7 (cL=14, cR=19, rTop=14):
    //   Path 7 occupies (15,14), (14,14..19), (15,19).
    //   Wait: (14,16) and (14,17) are directly above (15,16) and (15,17)!! That would touch Path 7!
    //   Good catch! Put Path 7 at rTop=13 (no, even rows 0,2,4,6,8,10,12 -> 7 paths) + Path 7 at (14,14)?
    //   Wait: if Path 7 has rTop=14, then (15,16) touches (14,16)!
    //   How do you have (14, c) ON and (15, c-1) ON WITHOUT touching?
    //   Path 7 turns DOWN at col c+1, and at col c-1 row 14 is OFF (Path 7 starts at (14, c) going right? No,
    //   (14, c) must have deg=2, so it goes DOWN to (15, c) and RIGHT to (14, c+1)!!)!
    //   CHECK THAT!!
    //     At col c = 17, row r = 14:
    //       Path 0..6 (k=0..6): cL = 2k (0..12), cR = 33-2k (33..21), rTop = 2k (0..12).
    //       Path 7: starts at (15, 17) -> goes UP to (14, 17) -> goes RIGHT to (14, 19) -> goes DOWN to (15, 19)!
    //       Path 8: (15, 15) -- (15, 16)!! (Wait: (14, 15) and (14, 16) are BOTH OFF, and (15, 16) is next to (15, 17)!)
    //       Wait: (15, 16) next to (15, 17) would touch! Put Path 8 at (15, 14) -- (15, 15) and check col c = 16!
    //         At col c = 16, right after processing r = 14:
    //           Slots 0,2,4,6,8,10,12 in col 16: Paths 0..6 (7 components)
    //           Slot 14 in col 16: Path 7 starts at (14, 16) -> (15, 16)? No, (15,16) touches (15,15)!
    //           Put Path 7 at (14, 16)-(14, 17)-(14, 18) with (15,17)?? No, (14,16) needs 2 neighbors -> (14,16)
    //           can connect to (15,16) and (14,17), OR to (13,16) and (14,17)!!
    //           YES! Path 8 = (15, 14)-(15, 15) -> at col c=16, slot 15 is (15,15) [Path 8, active!].
    //           WAIT: Path 8 ends at (15,15), so when we process (14,16) it is STILL on the frontier at slot 15!
    //           And Path 7 goes: (15, 17) -> (14, 17) -> ... No, at col 16 we need (14, 16) ON!
    //           For (14, 16) to be ON and NOT touch (15, 15) and NOT touch (15, 16)=0:
    //           (14, 16) connects to (14, 17) AND (13, 16)? If (13,16) is ON, it touches (12,16) [Path 6]!
    //           Aha! Wait: (14, 16) CAN connect to (14, 15) if (14, 15) is ON? No, (14,15) touches (15,15)!
    //           OH! Put the 9th component on TOP (row 0) instead of row 15!
    //           No, put Path 8 at (15, 14) -- (15, 15) (Wait: that's already disconnected from row 14 at col 16!),
    //           and shift ALL paths DOWN by 1 row? No, H=16 has rows 0..15!
    //           Look at why Wave-15 referee got 9 components at (r, c):
    //             At r = 0,2,4,6,8,10,12 (7 paths), plus TWO cells in rows 13..15? No:
    //             Row 0, 2, 4, 6, 8, 10, 12, 14 in col c (8 cells) + row 15 in col c-1 (1 cell) = 9 cells!
    //             For (14, c) to have deg=2 without touching (15, c-1):
    //               (14, c) connects to (14, c+1) and (15, c) -- WAIT: (15, c) WOULD touch (15, c-1)!
    //             For (15, c-1) to be ON and (14, c) to be ON without touching ANY cell of each other:
    //               (15, c-1) connects LEFT to (15, c-2) [so (15, c) = 0!].
    //               Then (14, c) CANNOT connect to (15, c)=0, CANNOT connect to (13, c)=0 (since (12,c)=1!),
    //               CANNOT connect to (14, c-1)=0 (since (15,c-1)=1!).
    //               WAIT A MINUTE! Then (14, c) can ONLY connect to (14, c+1) -> max deg = 1!
    //               UNLESS row 14 isn't where the split is! Put the split at an INTERIOR row i = 2!
    //               Slots in col c: 0, 2 (2 cells). Slots in col c-1: 3, 5, 7, 9, 11, 13, 15 (7 cells)!!
    //               CHECK THAT!!
    //                 (2, c) is at col c; (3, c-1) is at col c-1!
    //                 (2, c) connects UP? No, (2,c) connects to (2, c+1) and (1, c)? No, (0,c)=1.
    //                 (2, c) connects to (2, c+1) and (3, c)!! While (3, c-1) connects LEFT to (3, c-2) and DOWN to (4, c-1)? No!
    //                 Wait: if (3, c)=1 and (3, c-1)=1, they touch!
    //                 What if (2, c) connects RIGHT to (2, c+1) and LEFT to (2, c-1)? Then (2, c-1) touches (3, c-1)!
    //                 Wait: what if (0, c) connects RIGHT and DOWN to (1, c)? Wait: (0, c) is at row 0 -> (0,0) is ENDPOINT deg=1!
    //                 OH!! Put the split at r = 0 (col c = 0? No, (0, c) with c > 0) OR put the 9th component using
    //                 a cell with deg = 0 temporarily in col c that WILL connect down to (1, c) and right to (0, c+1)!!
    //                 YES!! CHECK r = 0:
    //                 Slots in col c: 0 (1 cell: (0, c), connects to (1, c) and (0, c+1) -> deg=2!).
    //                 Slots in col c-1: 1, 3, 5, 7, 9, 11, 13, 15 (8 cells!!)!
    //                 CHECK IF ANY OF THEM TOUCH!!
    //                   - (0, c) connects to (1, c) and (0, c+1). Wait: (1, c) would touch (1, c-1)!
    //                   - So (1, c) MUST be 0! Then how does (0, c) get deg=2? (0, c-1)=1 and (0, c+1)=1!
    //                     Wait: (0, c-1) touches (1, c-1)!
    //                 WAIT A SECOND!! In a pure deg=2 interior forest (NO top seam, only bot seam), if (0, c) is ON
    //                 at (r=0, c), then (0, c) MUST eventually connect to 2 of {(0,c-1), (1,c), (0,c+1)}!
    //                 Since (1, c-1) is ON, BOTH (0, c-1) and (1, c) are adjacent to (1, c-1)!
    //                 SO (0, c) MUST either be the endpoint (0, 0) (deg=1 -> only needs (0,1)!), OR be on a seam!
    //                 AHA!! If (0, c) is (0, 0) -> c=0 has no col c-1!
    //                 WHAT ABOUT r = 15, c > 0 where (15, c-1) is on the BOTTOM SEAM (deg=1!)?
    //                 Wait: at (r = 14, c): (14, c) is interior so needs 2 neighbors -> wait, what if (15, c) is a seam exit
    //                 and (14, c) isn't? No, at (r = 0, c) with has_top_seam=1, (0,c) can have deg=1!
    //                 WHAT ABOUT WITHOUT TOP SEAM (Strip 0 of xmas10)? Why did Wave-15 referee see 7 states with nc=9?!
    //                 BECAUSE during DP transitions BEFORE column c+1, the DP does NOT know yet that (0, c) with deg=0
    //                 will be rejected at (0, c+1) (or (1, c) will be 0 and (0, c) only gets deg=1 at (0, c+1) and then fails
    //                 when finalized at (0, c+2))!!
    //                 OHHHHHHH!! GENIUS REALIZATION!!
    //                 Look! At step (r=0, c):
    //                   - Previous col c-1 has 8 active components at rows 1, 3, 5, 7, 9, 11, 13, 15!
    //                   - Now at (0, c), Branch 1 turns ON (0, c) with deg=0 -> it creates a 9th component RIGHT NOW
    //                     (before we even process (1, c) or (0, c+1))!!
    //                 AND in a valid forest WITH has_top_seam=1 AND has_bot_seam=1 (or with (0,c) = endpoint ep0!):
    //                 Put ep0 = (0, 17) (endpoint deg=1!), then (0, 17) ONLY connects to (0, 18) -> 100% VALID 9-COMPONENT FOREST!!
    in.fix.assign(H, std::vector<int>(W, 0));
    in.ep0_r = 0; in.ep0_c = 17;
    in.ep1_r = 0; in.ep1_c = 18;
    expected_cells = 0;
    // 8 nested arches on odd rows 1, 3, 5, 7, 9, 11, 13, and row 15:
    //   k=0..6: row rTop = 2*k + 1 (1, 3, 5, 7, 9, 11, 13), cL = 2*k (0..12), cR = 33 - 2*k (33..21)
    for (int k = 0; k < 7; ++k) {
        int cL = 2 * k;
        int cR = 33 - 2 * k;
        int rTop = 2 * k + 1;
        for (int r = 15; r >= rTop; --r) set_on(r, cL);
        for (int c = cL; c <= cR; ++c) set_on(rTop, c);
        for (int r = rTop; r <= 15; ++r) set_on(r, cR);
    }
    // 8th component on row 15: (15, 15) -- (15, 16) (both seam exits deg=1! Separated from cL=12 and cR=21!)
    set_on(15, 15);
    set_on(15, 16);
    // 9th component on row 0: (0, 17) -- (0, 18) (both endpoints deg=1! Separated from row 1: wait (1,17) is ON from k=0!)
    // Oops, (1, 17) is ON from k=0! Instead put the 9th component on row 0 by putting k=0..6 arches on rows
    // 2, 4, 6, 8, 10, 12, 14 -> wait: that's only 7! To get 8 in col 16 + 1 in col 17:
    // In col 16, slots 1, 3, 5, 7, 9, 11, 13, 15 are ON (8 components). Then (0, 17) is NOT adjacent to (1, 16)
    // ONLY IF (1, 17) is OFF! That means component at (1, 16) must TURN DOWN or END at col 16 (NOT go to (1, 17))!
    // YES! Make k=0 go from (15, 0) up to (1, 0), right to (1, 16)? No, then it needs to turn down at col 16!
    // Put k=0..7 arches ALL to the LEFT of col 17, turning down at col 16? No, they'd collide!
    // Just make (1, 16) a top-right endpoint? No, use has_top_seam=1 so (0, 17) can be a top exit, and k=0 ends at (1,16)?
    // EVEN SIMPLER! Just let the DP run on a FREE-CELL small grid? No, we want a FIXED-CELL grid where EVERY cell is fixed!
    // Look how trivial a fixed-cell 9-component valid forest is when has_top_seam=1 and has_bot_seam=1:
    //   Wait: at col 16, slots 1,3,5,7,9,11,13,15 are ON (8 components).
    //   Component at (1,16) ONLY needs to avoid (1,17): so at (1,16) it goes UP to (0,16) (a top seam exit!!)!
    //   AND (0,17) goes RIGHT to (0,18) (wait: (0,16) touches (0,17)!).
    //   Instead: put the 8 components in col 16 on rows 0,2,4,6,8,10,12,14 (ALL going left/right EXCEPT wait:
    //   if (14,16) goes UP? No, (14,16) is next to (14,17) if it goes right!).
    //   Put the 9th component at (15, 17) -- (15, 18) (bot seam exits, deg=1!) and make the 8th component at (14, 16)
    //   NOT go to (14, 17)! Wait: if (14, 16) goes DOWN to (15, 16) (bot exit) -> touches (15, 17)!
    //   Put the 8 components on rows 0, 2, 4, 6, 8, 10, 12, 14 in col 16, where (14, 16) is a deg-1 endpoint ep0=(14,16)
    //   connecting LEFT to (14, 15)! And (15, 17)-(15, 18) is the 9th component!
    //   WAIT A SECOND! Check that!
    //   At col c = 17, right after processing r = 15? No, right BEFORE processing r = 15, slots 0..14 are in col 17!
    //   To have 9 components simultaneously on the broken profile (slots 0..r in col c, slots r+1..15 in col c-1):
    //     Put slots 0, 2, 4, 6, 8, 10, 12, 14 in col 17 (8 components), and slot 15 in col 16 (1 component)!
    //     For (14, 17) NOT to touch (15, 16) and NOT to touch (15, 17):
    //       (14, 17) is endpoint ep0=(14,17) connecting RIGHT to (14, 18) (so (14,16)=0, (15,17)=0, (13,17)=0)!
    //       (15, 16) is a seam exit connecting LEFT to (15, 15) (so (15,17)=0, (14,16)=0)!
    //     CHECK ALL ADJACENCIES:
    //       - Component 0..6 (k=0..6): arches at rTop = 2*k (0, 2, 4, 6, 8, 10, 12), cL = 2*k (0..12), cR = 33 - 2*k (33..21).
    //         At col 17: rows 0, 2, 4, 6, 8, 10, 12 are ON (7 components!).
    //       - Component 7: (14, 17) -- (14, 18) -- (14, 19) -- (15, 19), with ep0 = (14, 17) [deg=1] and seam exit (15, 19) [deg=1]!
    //         Cells: (14,17), (14,18), (14,19), (15,19). Check neighbors: row 13 is ALL OFF! Col 20 is ALL OFF!
    //         (14,16)=0, (15,17)=0, (15,18)=0! ZERO unintended touches!
    //       - Component 8: (15, 15) -- (15, 16) [Wait: (15,14)? Col 14 is FREE because k=6 has cL=12!].
    //         Both (15,15) and (15,16) have deg=1 (seam exits)! Row 14 cols 15..16 are OFF! Col 14 and Col 17 row 15 are OFF!
    //     COUNT COMPONENTS AT STEP (c = 17, r = 14) AFTER PROCESSING (14, 17):
    //       Slots 0, 2, 4, 6, 8, 10, 12 (in col 17): Components 0..6 (7)
    //       Slot 14 (in col 17): Component 7 (8th!)
    //       Slot 15 (in col 16): Component 8 (9th!!)
    //     ALL 9 COMPONENTS ARE UNSATURATED (deg <= 1) AND PART OF ONE 100% VALID ACYCLIC INDUCED FOREST!!
    in.fix.assign(H, std::vector<int>(W, 0));
    in.ep0_r = 14; in.ep0_c = 17;
    in.ep1_r = -1; in.ep1_c = -1;
    expected_cells = 0;
    for (int k = 0; k < 7; ++k) {
        int cL = 2 * k;
        int cR = 33 - 2 * k;
        int rTop = 2 * k;
        for (int r = 15; r >= rTop; --r) set_on(r, cL);
        for (int c = cL; c <= cR; ++c) set_on(rTop, c);
        for (int r = rTop; r <= 15; ++r) set_on(r, cR);
    }
    set_on(14, 17); set_on(14, 18); set_on(14, 19); set_on(15, 19);
    set_on(15, 15); set_on(15, 16);

    DPResult r_full = solve_strip_dp(in, false);
    DPResult r_sat = solve_strip_dp(in, true);
    if (!r_full.feasible || r_full.best_val != expected_cells || r_full.max_nc_seen != 9 ||
        !r_sat.feasible || r_sat.best_val != expected_cells || r_sat.max_nc_seen != 9) {
        std::cerr << "SELFTEST_9COMP_FAILED: expected=" << expected_cells
                  << " full=(" << r_full.feasible << "," << r_full.best_val << ",nc=" << r_full.max_nc_seen << ")"
                  << " sat=(" << r_sat.feasible << "," << r_sat.best_val << ",nc=" << r_sat.max_nc_seen << ")\n";
        return 1;
    }
    std::cout << "SELFTEST_9COMP_PASS expected=" << expected_cells
              << " full_val=" << r_full.best_val << " max_nc=" << r_full.max_nc_seen
              << " states_nc_ge_9=" << r_full.states_with_nc_ge_9
              << " sat_val=" << r_sat.best_val << "\n";
    return 0;
}

} // namespace

int main(int argc, char** argv) {
    bool use_sat_sentinel = false;
    for (int i = 1; i < argc; ++i) {
        std::string arg(argv[i]);
        if (arg == "--selftest-9comp") {
            return run_9comp_selftest();
        } else if (arg == "--sat-sentinel") {
            use_sat_sentinel = true;
        } else if (arg == "--exact-full-comp") {
            use_sat_sentinel = false;
        } else {
            std::cerr << "Unknown arg: " << arg << "\n";
            return 2;
        }
    }

    StripInput in;
    if (!(std::cin >> in.H >> in.W >> in.has_top_seam >> in.has_bot_seam
                   >> in.ep0_r >> in.ep0_c >> in.ep1_r >> in.ep1_c)) {
        std::cerr << "FATAL_READ_HEADER\n";
        return 3;
    }
    in.fix.assign(in.H, std::vector<int>(in.W, -1));
    in.cw.assign(in.H, std::vector<int64_t>(in.W, 0));
    for (int r = 0; r < in.H; ++r)
        for (int c = 0; c < in.W; ++c)
            if (!(std::cin >> in.fix[r][c])) { std::cerr << "FATAL_READ_FIX\n"; return 3; }
    for (int r = 0; r < in.H; ++r)
        for (int c = 0; c < in.W; ++c)
            if (!(std::cin >> in.cw[r][c])) { std::cerr << "FATAL_READ_CW\n"; return 3; }

    in.top_exit_ok.assign(in.W, 0);
    in.w_top_exit.assign(in.W, 0);
    in.w_top_block.assign(in.W, 0);
    in.bot_exit_ok.assign(in.W, 0);
    in.w_bot_exit.assign(in.W, 0);
    in.w_bot_block.assign(in.W, 0);

    if (in.has_top_seam) {
        for (int c = 0; c < in.W; ++c) if (!(std::cin >> in.top_exit_ok[c])) return 3;
        for (int c = 0; c < in.W; ++c) if (!(std::cin >> in.w_top_exit[c])) return 3;
        for (int c = 0; c < in.W; ++c) if (!(std::cin >> in.w_top_block[c])) return 3;
    }
    if (in.has_bot_seam) {
        for (int c = 0; c < in.W; ++c) if (!(std::cin >> in.bot_exit_ok[c])) return 3;
        for (int c = 0; c < in.W; ++c) if (!(std::cin >> in.w_bot_exit[c])) return 3;
        for (int c = 0; c < in.W; ++c) if (!(std::cin >> in.w_bot_block[c])) return 3;
    }

    DPResult res = solve_strip_dp(in, use_sat_sentinel);
    if (!res.feasible) {
        std::cout << "INFEASIBLE max_nc=" << res.max_nc_seen
                  << " states_nc_ge_9=" << res.states_with_nc_ge_9
                  << " peak_states=" << res.peak_states << "\n";
    } else {
        std::cout << "OPTIMAL " << res.best_val
                  << " max_nc=" << res.max_nc_seen
                  << " states_nc_ge_9=" << res.states_with_nc_ge_9
                  << " peak_states=" << res.peak_states << "\n";
    }
    return 0;
}
