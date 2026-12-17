#!/usr/bin/env python3
"""
Clean-Room Engine-3 Independent Verifier for WR #68: C_4b LB (Furstenberg-Sarkozy).
Zero shared code with Hunter Theta E1/E2. 100% pure-stdlib, offline, zero AST asserts.
Uses 80-digit outward-directed Decimal (ROUND_FLOOR / ROUND_CEILING) instead of
E1/E2's 2^160 binary integer series, and independently verifies:
  - Strict zero-float / no-dup-key JSON loading + claimed alpha > LIVE_SOTA ([Tir2026-4b]) & PR #1053
  - All 6 Paley prime chains {3, 7, 11, 31, 59, 103}
  - Exact word lengths len(w0) == 3, len(w1) == 3 and pairwise distinctness of all 4,913 (5,43) pairs
  - Independent construction & sweep check of all 6,031,254 (5,43) forward square-difference edges
  - All 23,908 (19,23) concavity chords (tot_cnt == 3645^2)
  - Exhaustive 2-adic disjointness and all 66,435 precedence edges on depth-32 binary dictionary (452 leaves)
"""
import json
import math
import sys
import time
from bisect import insort
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
from pathlib import Path

PREC = 80
LIVE_SOTA = Fraction(303230586217, 400000000000)       # [Tir2026-4b]
PR1053_BOUND = Fraction(758076465542968, 10 ** 15)     # external PR #1053
ALLOWED_PALEY_PRIMES = {3, 7, 11, 31, 59, 103}


def require(cond: bool, msg: str = "verification failed") -> None:
    if not cond:
        raise ValueError(msg)


def strict_load_json(path: Path):
    def bad_float(s):
        raise ValueError(f"Float rejected: {s}")

    def bad_const(s):
        raise ValueError(f"Constant rejected: {s}")

    def no_dups(pairs):
        d = {}
        for k, v in pairs:
            if k in d:
                raise ValueError(f"Duplicate key: {k}")
            d[k] = v
        return d

    return json.loads(
        path.read_text(encoding="utf-8"),
        parse_float=bad_float,
        parse_constant=bad_const,
        object_pairs_hook=no_dups,
    )


def dec_ln_lo(r: Fraction) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        x = Decimal(r.numerator) / Decimal(r.denominator)
        v = x.ln()
        return v - Decimal("1e-70") * (abs(v) + Decimal(1))


def dec_ln_hi(r: Fraction) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_CEILING
        x = Decimal(r.numerator) / Decimal(r.denominator)
        v = x.ln()
        return v + Decimal("1e-70") * (abs(v) + Decimal(1))


def dec_pow_lo(base: Fraction, exp: Fraction) -> Decimal:
    if base == 1 or exp == 0:
        return Decimal(1)
    ln_lo = dec_ln_lo(base)
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_CEILING
        e_hi = Decimal(exp.numerator) / Decimal(exp.denominator)
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        arg_lo = e_hi * ln_lo
        v = arg_lo.exp()
        return v - Decimal("1e-70") * (abs(v) + Decimal(1))


def verify_c4b(cert) -> None:
    t0 = time.perf_counter()
    alpha = Fraction(cert["claimed_bound_exact"])
    require(alpha > LIVE_SOTA, f"alpha {alpha} does not beat SOTA {LIVE_SOTA}")
    require(alpha > PR1053_BOUND, f"alpha {alpha} does not beat PR #1053 {PR1053_BOUND}")

    den = int(cert["budget_den"])
    budgets = {k: Fraction(int(v), den) for k, v in cert["budgets_num"].items()}
    c = 2 * alpha - 1
    surplus = sum(budgets.values()) - alpha
    require(surplus > 0, f"Budget sum <= alpha: surplus={surplus}")

    # 1. Paley chains
    seen_p = set()
    for p, ch in cert["prime_chains"]:
        require(p in ALLOWED_PALEY_PRIMES and p not in seen_p, f"Invalid/dup Paley prime {p}")
        seen_p.add(p)
        require(p % 4 == 3 and all(p % d != 0 for d in range(2, math.isqrt(p) + 1)), f"Non-Paley {p}")
        require(len(set(ch)) == len(ch) and all(0 <= x < p for x in ch), f"Invalid Paley chain {p}")
        qrs = {(t * t) % p for t in range(1, p)}
        for i in range(len(ch)):
            for j in range(i + 1, len(ch)):
                require((ch[j] - ch[i]) % p in qrs, f"Non-QR diff in Paley chain {p}")
        f_p = budgets[str(p)]
        lhs = (Decimal(1) - Decimal(f_p.numerator) / Decimal(f_p.denominator)) * dec_ln_lo(Fraction(len(ch)))
        rhs = (Decimal(c.numerator) / Decimal(c.denominator)) * dec_ln_hi(Fraction(p))
        require(lhs > rhs, f"Paley {p} margin <= 0")
    require(seen_p == ALLOWED_PALEY_PRIMES, "Missing Paley primes")

    # 2. (5, 43) composite schedule
    q215 = cert["q215"]
    pts = q215["points"]
    require(q215["primes"] == [5, 43] and len(pts) == 4913, "Invalid q215 header")
    require({len(pt[0]) for pt in pts} == {3} and {len(pt[1]) for pt in pts} == {3}, "Words must have length (3, 3)")
    pt_tuples = [(tuple(pt[0]), tuple(pt[1])) for pt in pts]
    require(len(set(pt_tuples)) == 4913, "Duplicate (5,43) word pair")

    qrs5 = {(t * t) % 5 for t in range(1, 5)}
    qrs43 = {(t * t) % 43 for t in range(1, 43)}

    def axis_reach_masks(axis_words, p, qrs):
        pref = {}
        for idx, w in enumerate(axis_words):
            for L in (1, 2, 3):
                k = w[:L]
                pref[k] = pref.get(k, 0) | (1 << idx)
        uniq = {}
        for w in set(axis_words):
            m = pref[w]
            for j in range(3):
                for r in qrs:
                    m |= pref.get(w[:j] + ((w[j] - r) % p,), 0)
            uniq[w] = m
        return [uniq[w] for w in axis_words]

    m5 = axis_reach_masks([t[0] for t in pt_tuples], 5, qrs5)
    m43 = axis_reach_masks([t[1] for t in pt_tuples], 43, qrs43)
    inc = [(m5[i] & m43[i]) ^ (1 << i) for i in range(4913)]
    tot_edges = sum(x.bit_count() for x in inc)
    require(tot_edges == 6031254, f"Unexpected (5,43) edge count {tot_edges}")
    for i in range(4913):
        require((inc[i] >> i) == 0, f"Topological order violation at {i}")

    rev_m5 = axis_reach_masks([t[0] for t in reversed(pt_tuples)], 5, {(-r) % 5 for r in qrs5})
    rev_m43 = axis_reach_masks([t[1] for t in reversed(pt_tuples)], 43, {(-r) % 43 for r in qrs43})
    rev = [(rev_m5[i] & rev_m43[i]) ^ (1 << i) for i in range(4913)]

    def longest_paths(dag, ws):
        ends = []
        st = []
        for i, (m, w) in enumerate(zip(dag, ws)):
            s = 0
            for v, b in reversed(ends):
                if m & b:
                    s = v
                    break
            st.append(s)
            insort(ends, (s + w, 1 << i))
        return st

    ws = [int(x) for x in q215["width_numerators"]]
    for _ in range(4):
        L = longest_paths(inc, ws)
        R = longest_paths(rev, ws[::-1])[::-1]
        span_len = max(l + w for l, w in zip(L, ws))
        S_new = [(l + span_len - r - w) // 2 for l, r, w in zip(L, R, ws)]
        E_new = [span_len] * 4913
        rem_mask = (1 << 4913) - 1
        for j in sorted(range(4913), key=S_new.__getitem__):
            pr = inc[j] & rem_mask
            rem_mask ^= pr
            while pr:
                b = pr & -pr
                E_new[b.bit_length() - 1] = S_new[j]
                pr ^= b
        ws = [e - s for e, s in zip(E_new, S_new)]

    base_w = [Fraction(w, span_len) for w in ws]
    lcm_d = math.lcm(*(w.denominator for w in base_w))
    iw = [int(w * lcm_d) for w in base_w]
    ist = longest_paths(inc, iw)
    iend = [s + w for s, w in zip(ist, iw)]
    require(max(iend) <= lcm_d, "Span overflow")
    coords = sorted(set([0] + ist + iend))
    cmap = {v: i for i, v in enumerate(coords)}
    igrid = [int(x) for x in q215["retimed_grid"]]
    require(len(igrid) == len(coords) == 4858 and igrid[0] == 0 and igrid[-1] == 10 ** 16, "Invalid retimed grid")
    require(all(igrid[i] <= igrid[i + 1] for i in range(len(igrid) - 1)), "Non-monotone retimed grid")
    rs = [igrid[cmap[s]] for s in ist]
    re_ = [igrid[cmap[e]] for e in iend]
    rw = [e - s for s, e in zip(rs, re_)]
    require(min(rw) > 0, "Zero-width retimed interval")

    active = (1 << 4913) - 1
    e_ord = sorted(range(4913), key=re_.__getitem__)
    cur = 0
    for j in sorted(range(4913), key=rs.__getitem__):
        while cur < 4913 and re_[e_ord[cur]] <= rs[j]:
            active ^= 1 << e_ord[cur]
            cur += 1
        require((inc[j] & active) == 0, f"Sweep precedence violation at {j}")

    w215_fracs = [Fraction(w, igrid[-1]) for w in rw]
    f_215 = budgets["5,43"]
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        mom_215_lo = sum(dec_pow_lo(w, f_215) for w in w215_fracs)
        ln_215_lo = mom_215_lo.ln() - Decimal("1e-70") * (abs(mom_215_lo.ln()) + Decimal(1))
    rhs_215 = (Decimal(c.numerator) / Decimal(c.denominator)) * dec_ln_hi(Fraction(215 ** 3))
    margin_215 = ln_215_lo - rhs_215
    require(margin_215 > 0, f"(5,43) margin <= 0: {margin_215}")

    # 3. (19, 23) concavity chords
    ch = cert["chords_437"]
    span437 = int(ch["span"])
    f_437 = budgets["19,23"]
    tot_cnt = 0
    mom_437_lo = Decimal(0)
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        for low_s, high_s, cnt_s, hw_s in ch["rows"]:
            lo_i, hi_i, cnt_i, hw_i = int(low_s), int(high_s), int(cnt_s), int(hw_s)
            require(0 < lo_i <= hi_i <= span437 and cnt_i > 0 and 0 <= hw_i <= cnt_i * (hi_i - lo_i), "Invalid chord row")
            tot_cnt += cnt_i
            a_f = Fraction(lo_i, span437)
            b_f = Fraction(hi_i, span437)
            rw_f = Fraction(hw_i, hi_i - lo_i) if hi_i > lo_i else Fraction(0)
            lw_f = cnt_i - rw_f
            if lw_f:
                mom_437_lo += (Decimal(lw_f.numerator) / Decimal(lw_f.denominator)) * dec_pow_lo(a_f, f_437)
            if rw_f:
                mom_437_lo += (Decimal(rw_f.numerator) / Decimal(rw_f.denominator)) * dec_pow_lo(b_f, f_437)
        ln_437_lo = mom_437_lo.ln() - Decimal("1e-70") * (abs(mom_437_lo.ln()) + Decimal(1))
    require(tot_cnt == 3645 * 3645, f"chords_437 count mismatch {tot_cnt}")
    rhs_437 = (Decimal(c.numerator) / Decimal(c.denominator)) * dec_ln_hi(Fraction((19 ** 3 * 23 ** 2) ** 2))
    margin_437 = ln_437_lo - rhs_437
    require(margin_437 > 0, f"(19,23) margin <= 0: {margin_437}")

    # 4. Binary depth-32 leaves
    bobj = cert["binary"]
    depth = bobj["depth"]
    bspan = int(bobj["span"])
    leaves = [(int(lv[0]), int(lv[1]), int(lv[2]), int(lv[3])) for lv in bobj["leaves"]]
    require(depth == 32 and len(leaves) == 452, "Invalid binary dictionary header")
    for k, r, s, w in leaves:
        require(1 <= k <= depth and 0 <= r < 2 * (4 ** k) and 0 <= s and w > 0 and s + w <= bspan, "Invalid leaf")

    edge_cnt = 0
    for i, (k, r, s_i, w_i) in enumerate(leaves):
        end_i = s_i + w_i
        for j, (l, t, s_j, w_j) in enumerate(leaves):
            if i == j:
                continue
            m = min(k, l)
            d = (t - r) % (2 * (4 ** m))
            require(d % (4 ** m) != 0, f"Collision between leaves {i} and {j} mod 4^{m}")
            v2 = 0
            tmp = d
            while (tmp & 1) == 0:
                tmp >>= 1
                v2 += 1
            if (v2 % 2 == 0) and (tmp % 8 == 1):
                require(end_i <= s_j, f"2-adic precedence violated: {i} -> {j}")
                edge_cnt += 1
    require(edge_cnt == bobj["expected_edge_count"] == 66435, f"2-adic edge count mismatch {edge_cnt}")

    f_bin = budgets["binary"]
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        b4 = dec_pow_lo(Fraction(1, 4), alpha)
        val_bin_lo = Decimal(0)
        for k, _, _, w_i in leaves:
            val_bin_lo += Decimal(2) * (b4 ** (k + 1)) * dec_pow_lo(Fraction(w_i, bspan), f_bin)
    require(val_bin_lo > 1, f"Binary return moment <= 1: {val_bin_lo}")

    elapsed = time.perf_counter() - t0
    print(f"CLEANROOM_E3_C4B_LB: PASS (elapsed={elapsed:.2f}s)")
    print(f"  alpha             = {alpha} ({float(alpha):.14f}) > PR #1053 & SOTA {float(LIVE_SOTA):.13f}")
    print(f"  crt_surplus       = {surplus}")
    print(f"  (5,43) log_margin = +{float(margin_215):.3e} (4,913 distinct len-(3,3) words, 6,031,254 edges)")
    print(f"  (19,23) log_marg  = +{float(margin_437):.3e} (tot_cnt={tot_cnt})")
    print(f"  binary_moment_lo  = {val_bin_lo:.16f} > 1 (452 leaves, 66,435 edges)")


if __name__ == "__main__":
    _out_dir = Path(__file__).resolve().parent
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else next(
        (p for p in (
            _out_dir.parent / "c4b_lb" / "c4b_lb_cert.json",
            _out_dir.parent / "wave18_hunter_theta_4wr_sound_verified" / "c4b_lb" / "c4b_lb_cert.json",
        ) if p.is_file()),
        _out_dir.parent / "c4b_lb" / "c4b_lb_cert.json",
    )
    verify_c4b(strict_load_json(cert_path))
