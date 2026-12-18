#!/usr/bin/env python3
"""Referee #16 Clean-Room Zero-Shared-Code Engine-3 Verifier for C_100a UB (WR #58).

Independent mathematical replay from first principles using:
  - Exact algebraic (1/36) Z[sqrt(33), i*sqrt(3)] norm arithmetic for all 3 probes & 132 unit triangles.
  - Hardened congruence transfer checks: 0 <= v < n_probe bounds, distinct vertices, exact distance
    matrices, exact cancellation w_u*|u| == w_v*|v|, AND NO duplicate entry patterns `ep` (closing
    the E1/E2 duplicate-pattern Int64-overflow / neg_inf-bypass defect!).
  - Exhaustive 2^m hypermetric verification + exact K, G, W_map aggregation.
  - Independent exact arbitrary-precision Python integer DP (NO bucket-packing copied from E1/E2,
    using None sentinel — impossible to overflow or collide with magic constants!).
  - Independent mpmath.iv (dps=100) global Bessel J_0 spectral floor cover on [0, T_nich] +
    Nicholson/Watson analytic tail on [T_nich, inf) and [T0, inf), plus spot cross-check against
    mpmath.mp.besselj(0, x) at 100 dps!
"""
import argparse
import json
import math
import os
import sys
import time
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path
from mpmath import iv, mp

iv.dps = 100
mp.dps = 100


class Ref16Error(Exception):
    pass


def check(cond, msg):
    if not cond:
        raise Ref16Error(msg)


def load_strict_json(path: Path):
    def bad_float(s):
        raise Ref16Error(f"Forbidden JSON float: {s}")

    def bad_const(s):
        raise Ref16Error(f"Forbidden JSON constant: {s}")

    return json.loads(
        path.read_text(encoding="utf-8"),
        parse_float=bad_float,
        parse_constant=bad_const,
    )


def iv_rat(num: int, den: int):
    return iv.mpf(num) / iv.mpf(den)


# =============================================================================
# 1. Clean-Room Rigorous mpmath.iv Bessel J_0(x) at dps=100
# =============================================================================
def _build_hankel_coeffs(n_max: int):
    # c_n = prod_{k=0}^{n-1} (2k+1)^2 / (n! * 8^n)
    res = []
    num, den = 1, 1
    for n in range(n_max + 1):
        res.append(Fraction(num, den))
        odd = 2 * n + 1
        num *= odd * odd
        den *= (n + 1) * 8
    return res


HANKEL_Q = _build_hankel_coeffs(20)


def j0_iv_clean(x_iv):
    """Rigorous outward enclosure of J_0(x) for x_iv >= 0 in mpmath.iv (dps=100)."""
    iv.dps = 100
    check(x_iv.a >= 0, "j0_iv_clean requires x >= 0")
    if x_iv.a >= 30:
        # Watson §7.32 Hankel asymptotic expansion with m=8 terms (k=0..7; omitted k=8 even => R_P >= 0, R_Q <= 0)
        inv_x = iv.mpf(1) / x_iv
        inv_x2 = inv_x * inv_x
        p_sum = iv.mpf(0)
        q_sum = iv.mpf(0)
        xp = iv.mpf(1)
        for k in range(8):
            pt = iv_rat(HANKEL_Q[2 * k].numerator, HANKEL_Q[2 * k].denominator) * xp
            qt = iv_rat(HANKEL_Q[2 * k + 1].numerator, HANKEL_Q[2 * k + 1].denominator) * xp * inv_x
            if k % 2 == 0:
                p_sum = p_sum + pt
                q_sum = q_sum - qt
            else:
                p_sum = p_sum - pt
                q_sum = q_sum + qt
            xp = xp * inv_x2
        # k = 8 (even): omitted term in P is +c_16/x^16 > 0 => R_P in [0, c_16/x^16]
        # omitted term in Q is -c_17/x^17 < 0 => R_Q in [-c_17/x^17, 0]
        rem_p = (iv_rat(HANKEL_Q[16].numerator, HANKEL_Q[16].denominator) * xp).b
        rem_q = (iv_rat(HANKEL_Q[17].numerator, HANKEL_Q[17].denominator) * xp * inv_x).b
        P = iv.mpf([p_sum.a, (iv.mpf(p_sum.b) + iv.mpf(rem_p)).b])
        Q = iv.mpf([(iv.mpf(q_sum.a) - iv.mpf(rem_q)).a, q_sum.b])
        phase = x_iv - iv.pi / iv.mpf(4)
        amp = iv.sqrt(iv.mpf(2) / (iv.pi * x_iv))
        return amp * (P * iv.cos(phase) - Q * iv.sin(phase))
    else:
        # Alternating power series sum_{k=0}^{2M} (-1)^k (x/2)^(2k) / (k!)^2
        # Since x <= 30, (x/2)^2 <= 225; for k >= 16 terms strictly decrease.
        # Stop at even k = 64: next omitted term is negative => remainder in [-term_{65}, 0].
        z = (x_iv / iv.mpf(2)) ** 2
        acc = iv.mpf(1)
        term = iv.mpf(1)
        for k in range(1, 65):
            term = term * z / iv.mpf(k * k)
            acc = acc - term if (k % 2 == 1) else acc + term
        rem = (term * z / iv.mpf(65 * 65)).b
        return iv.mpf([(iv.mpf(acc.a) - iv.mpf(rem)).a, acc.b])


def self_check_j0_vs_mp():
    iv.dps = 100
    mp.dps = 100
    for q in [Fraction(1, 10), Fraction(1), Fraction(10), Fraction(299, 10), Fraction(301, 10), Fraction(100), Fraction(1238)]:
        x_iv = iv_rat(q.numerator, q.denominator)
        j_iv = j0_iv_clean(x_iv)
        j_ref = mp.besselj(0, mp.mpf(q.numerator) / mp.mpf(q.denominator))
        check(j_iv.a <= j_ref <= j_iv.b, f"j0_iv_clean failed self-check at x={q}")
        check(j_iv.b - j_iv.a < mp.mpf("1e-13"), f"j0_iv_clean too wide at x={q}")


# =============================================================================
# 2. Exact Number-Field Algebra & Clean-Room Arbitrary-Int DP
# =============================================================================
def q33_dist2(p, q):
    # Point (a, b, c, d) represents ((a + b*sqrt(33)) + i*sqrt(3)*(c + d*sqrt(33))) / 36
    # |p - q|^2 * 1296 = (da + db*sqrt(33))^2 + 3*(dc + dd*sqrt(33))^2
    da, db, dc, dd = p[0] - q[0], p[1] - q[1], p[2] - q[2], p[3] - q[3]
    rat_part = da * da + 33 * db * db + 3 * dc * dc + 99 * dd * dd
    s33_part = 2 * (da * db + 3 * dc * dd)
    return (rat_part, s33_part)


def canon_sqrt_rat(num: int, den: int):
    check(num > 0 and den > 0, "non-positive squared distance")
    g = math.gcd(num, den)
    num //= g
    den //= g
    sn, sd = math.isqrt(num), math.isqrt(den)
    if sn * sn == num and sd * sd == den:
        return ("rat", sn, sd)
    return ("sqrt_rat", num, den)


def radius_iv(dk):
    kind, a, b = dk
    if kind == "q33":
        v = iv.mpf(a) + iv.mpf(b) * iv.sqrt(iv.mpf(33))
        check(v.a > 0, "non-positive q33 radius")
        return iv.sqrt(v) / iv.mpf(36)
    if kind == "rat":
        check(a > 0 and b > 0, "bad rat radius")
        return iv_rat(a, b)
    if kind == "sqrt_rat":
        check(a > 0 and b > 0, "bad sqrt_rat radius")
        return iv.sqrt(iv_rat(a, b))
    raise Ref16Error(f"unknown radius kind {kind}")


_DP_SHARED = None


def _dp_init(shared):
    global _DP_SHARED
    _DP_SHARED = shared


def _dp_eval_chunk(core_indices):
    (
        nC, nL, nR, pair_mat, core_adm, c_scores,
        wL_adm, wL_base, wL_bm, n_bL, L_2c1w, L_1c2w, trL_grouped,
        wR_adm, wR_base, wR_bm, n_bR, R_2c1w, R_1c2w, trR_grouped,
        cross_tris,
    ) = _DP_SHARED

    best_global = None

    def solve_wing(cm, ci, nW, offset, w_adm, w_base, w_bm, n_b, tri_2c1w, tri_1c2w, tr_grouped):
        # Compute exact linear core->wing vector
        lin = [0] * nW
        for c in range(nC):
            if (cm >> c) & 1:
                row = pair_mat[c]
                for i in range(nW):
                    lin[i] += row[offset + i]
        # Exact Gray/DP linear table for all 2^nW masks
        half = nW // 2
        rem = nW - half
        l1 = [0] * (1 << half)
        for b in range(half):
            wb = lin[b]
            st = 1 << b
            for s in range(st):
                l1[s + st] = l1[s] + wb
        l2 = [0] * (1 << rem)
        for b in range(rem):
            wb = lin[half + b]
            st = 1 << b
            for s in range(st):
                l2[s + st] = l2[s] + wb
        mask_lo = (1 << half) - 1

        # Pre-resolve core slice for each wing transfer group (keyed by identical wing vertex tuple)
        resolved = []
        for w_pat_for_wi, sub_sz, items in tr_grouped:
            vec = [0] * sub_sz
            any_nz = False
            for c_pat_of_ci, slice_by_cpat in items:
                sl = slice_by_cpat[c_pat_of_ci[ci]]
                if sl is not None:
                    any_nz = True
                    for idx, val in enumerate(sl):
                        vec[idx] += val
            if any_nz:
                resolved.append((w_pat_for_wi, vec))

        # Forbidden wing vertices / pairs from core triangles
        forb_v = 0
        for c1, c2, wv in tri_2c1w:
            if ((cm >> c1) & 1) and ((cm >> c2) & 1):
                forb_v |= (1 << wv)
        forb_p = [(1 << w1) | (1 << w2) for c1, w1, w2 in tri_1c2w if (cm >> c1) & 1]

        best_b = [None] * n_b
        for wi, wm in enumerate(w_adm):
            if wm & forb_v:
                continue
            bad = False
            for pm in forb_p:
                if (wm & pm) == pm:
                    bad = True
                    break
            if bad:
                continue
            sc = w_base[wi] + l1[wm & mask_lo] + l2[wm >> half]
            for w_pat_for_wi, vec in resolved:
                sc += vec[w_pat_for_wi[wi]]
            bm = w_bm[wi]
            cur = best_b[bm]
            if cur is None or sc > cur:
                best_b[bm] = sc
        return best_b

    for ci in core_indices:
        cm = core_adm[ci]
        cs = c_scores[ci]
        bestL = solve_wing(cm, ci, nL, nC, wL_adm, wL_base, wL_bm, n_bL, L_2c1w, L_1c2w, trL_grouped)
        actL = [(b, v) for b, v in enumerate(bestL) if v is not None]
        if not actL:
            continue
        bestR = solve_wing(cm, ci, nR, nC + nL, wR_adm, wR_base, wR_bm, n_bR, R_2c1w, R_1c2w, trR_grouped)
        actR = [(b, v) for b, v in enumerate(bestR) if v is not None]
        if not actR:
            continue
        act_cross = [(mL, mR) for cbit, mL, mR in cross_tris if cbit < 0 or ((cm >> cbit) & 1)]
        if not act_cross:
            cand = cs + max(v for _, v in actL) + max(v for _, v in actR)
            if best_global is None or cand > best_global:
                best_global = cand
        else:
            mxL = max(v for _, v in actL)
            mxR = max(v for _, v in actR)
            if best_global is not None and cs + mxL + mxR <= best_global:
                continue
            for bL, vL in actL:
                if best_global is not None and cs + vL + mxR <= best_global:
                    continue
                for bR, vR in actR:
                    cand = cs + vL + vR
                    if best_global is not None and cand <= best_global:
                        continue
                    ok = True
                    for mL, mR in act_cross:
                        if (bL & mL) == mL and (bR & mR) == mR:
                            ok = False
                            break
                    if ok:
                        best_global = cand
    return best_global


def audit_probe_clean(probe, tr_specs, claimed_B: int, claimed_mask: int, use_pool: bool):
    n, nC, nL, nR = probe["n"], probe["nC"], probe["nL"], probe["nR"]
    check(all(type(x) is int and x >= 0 for x in (n, nC, nL, nR)) and n == nC + nL + nR and n <= 62, "bad probe dims")
    coords = [tuple(pt) for pt in probe["coords"]]
    check(len(coords) == n and len(set(coords)) == n and all(len(p) == 4 and all(type(c) is int for c in p) for p in coords), "bad coords")

    dmat = [[q33_dist2(coords[i], coords[j]) for j in range(n)] for i in range(n)]
    tris = []
    for i in range(n):
        for j in range(i + 1, n):
            if dmat[i][j] != (1296, 0):
                continue
            for k in range(j + 1, n):
                if dmat[i][k] == (1296, 0) and dmat[j][k] == (1296, 0):
                    tris.append((i, j, k))

    sing = probe["sing"]
    check(len(sing) == n and all(type(x) is int for x in sing), "bad sing")
    pair_mat = [[0] * n for _ in range(n)]
    for i, j, w in probe["pairs"]:
        check(type(i) is int and type(j) is int and type(w) is int and 0 <= i < j < n, "bad pair")
        check(not (nC <= i < nC + nL and j >= nC + nL), "cross-wing pair forbidden")
        check(pair_mat[i][j] == 0, "duplicate pair")
        pair_mat[i][j] = pair_mat[j][i] = w

    # Exact witness verification
    check(type(claimed_mask) is int and claimed_mask >= 0 and (claimed_mask >> n) == 0, "bad argmax_mask")
    for a, b, c in tris:
        check(not (((claimed_mask >> a) & 1) and ((claimed_mask >> b) & 1) and ((claimed_mask >> c) & 1)),
              "argmax_mask contains unit equilateral triangle")
    wit = sum(sing[i] for i in range(n) if (claimed_mask >> i) & 1)
    for i, j, w in probe["pairs"]:
        if ((claimed_mask >> i) & 1) and ((claimed_mask >> j) & 1):
            wit += w
    for sgn, verts, entries in tr_specs:
        pat = 0
        for bp, v in enumerate(verts):
            if (claimed_mask >> v) & 1:
                pat |= (1 << bp)
        for ep, iv_val in entries:
            if ep == pat:
                wit += sgn * iv_val
    check(wit == claimed_B, f"witness score {wit} != claimed B_p {claimed_B}")

    # Partition triangles
    c_tris, l_only, r_only = [], [], []
    L_2c1w, L_1c2w, R_2c1w, R_1c2w, cross_raw = [], [], [], [], []
    for a, b, c in tris:
        inC = (a < nC) + (b < nC) + (c < nC)
        inL = (nC <= a < nC + nL) + (nC <= b < nC + nL) + (nC <= c < nC + nL)
        inR = (a >= nC + nL) + (b >= nC + nL) + (c >= nC + nL)
        if inC == 3:
            c_tris.append((a, b, c))
        elif inR == 0:
            if inL == 3:
                l_only.append((a - nC, b - nC, c - nC))
            elif inC == 2:
                L_2c1w.append((a, b, c - nC))
            else:
                L_1c2w.append((a, b - nC, c - nC))
        elif inL == 0:
            if inR == 3:
                r_only.append((a - nC - nL, b - nC - nL, c - nC - nL))
            elif inC == 2:
                R_2c1w.append((a, b, c - nC - nL))
            else:
                R_1c2w.append((a, b - nC - nL, c - nC - nL))
        else:
            cross_raw.append((a, b, c))

    bL_loc = sorted({v - nC for t in cross_raw for v in t if nC <= v < nC + nL})
    bR_loc = sorted({v - nC - nL for t in cross_raw for v in t if v >= nC + nL})
    bL_map = {v: i for i, v in enumerate(bL_loc)}
    bR_map = {v: i for i, v in enumerate(bR_loc)}
    n_bL = 1 << len(bL_loc)
    n_bR = 1 << len(bR_loc)
    cross_tris = []
    for a, b, c in cross_raw:
        cbit, mL, mR = -1, 0, 0
        for v in (a, b, c):
            if v < nC:
                cbit = v
            elif v < nC + nL:
                mL |= (1 << bL_map[v - nC])
            else:
                mR |= (1 << bR_map[v - nC - nL])
        cross_tris.append((cbit, mL, mR))

    def adm_masks(sz, tri_list):
        tmasks = [(1 << a) | (1 << b) | (1 << c) for a, b, c in tri_list]
        return [m for m in range(1 << sz) if all((m & tm) != tm for tm in tmasks)]

    core_adm = adm_masks(nC, c_tris)
    wL_adm = adm_masks(nL, l_only)
    wR_adm = adm_masks(nR, r_only)

    wL_bm = [sum((1 << idx) for idx, loc in enumerate(bL_loc) if (lm >> loc) & 1) for lm in wL_adm]
    wR_bm = [sum((1 << idx) for idx, loc in enumerate(bR_loc) if (rm >> loc) & 1) for rm in wR_adm]

    def base_scores(masks, sz, offset):
        out = []
        for m in masks:
            s = 0
            for i in range(sz):
                if (m >> i) & 1:
                    s += sing[offset + i]
                    for j in range(i + 1, sz):
                        if (m >> j) & 1:
                            s += pair_mat[offset + i][offset + j]
            out.append(s)
        return out

    c_scores = base_scores(core_adm, nC, 0)
    wL_base = base_scores(wL_adm, nL, nC)
    wR_base = base_scores(wR_adm, nR, nC + nL)

    trL_by_w = defaultdict(list)
    trR_by_w = defaultdict(list)

    for sgn, verts, entries in tr_specs:
        c_pos, c_v, l_pos, l_v, r_pos, r_v = [], [], [], [], [], []
        for bp, v in enumerate(verts):
            if v < nC:
                c_pos.append(bp); c_v.append(v)
            elif v < nC + nL:
                l_pos.append(bp); l_v.append(v - nC)
            else:
                r_pos.append(bp); r_v.append(v - nC - nL)
        check(not (l_v and r_v), "transfer spans both wings")
        k = len(verts)
        if not l_v and not r_v:
            tbl = [0] * (1 << k)
            for ep, iv_val in entries:
                tbl[ep] += sgn * iv_val
            for ci, cm in enumerate(core_adm):
                pat = 0
                for bp, v in enumerate(verts):
                    if (cm >> v) & 1:
                        pat |= (1 << bp)
                c_scores[ci] += tbl[pat]
        elif not c_v and l_v:
            tbl = [0] * (1 << k)
            for ep, iv_val in entries:
                tbl[ep] += sgn * iv_val
            for wi, lm in enumerate(wL_adm):
                pat = 0
                for bp, v in enumerate(l_v):
                    if (lm >> v) & 1:
                        pat |= (1 << bp)
                wL_base[wi] += tbl[pat]
        elif not c_v and r_v:
            tbl = [0] * (1 << k)
            for ep, iv_val in entries:
                tbl[ep] += sgn * iv_val
            for wi, rm in enumerate(wR_adm):
                pat = 0
                for bp, v in enumerate(r_v):
                    if (rm >> v) & 1:
                        pat |= (1 << bp)
                wR_base[wi] += tbl[pat]
        else:
            is_left = bool(l_v)
            w_pos = l_pos if is_left else r_pos
            w_v = l_v if is_left else r_v
            sub_sz = 1 << len(w_v)
            c_sz = 1 << len(c_v)
            slices = [None] * c_sz
            for ep, iv_val in entries:
                val = sgn * iv_val
                if val == 0:
                    continue
                cp = sum((1 << i) for i, bp in enumerate(c_pos) if (ep >> bp) & 1)
                wp = sum((1 << i) for i, bp in enumerate(w_pos) if (ep >> bp) & 1)
                if slices[cp] is None:
                    slices[cp] = [0] * sub_sz
                slices[cp][wp] += val
            c_pat_of_ci = [sum((1 << i) for i, v in enumerate(c_v) if (cm >> v) & 1) for cm in core_adm]
            target = trL_by_w if is_left else trR_by_w
            target[tuple(w_v)].append((c_pat_of_ci, slices))

    def preindex_groups(tr_by_w, w_adm):
        out = []
        for w_verts, items in tr_by_w.items():
            sub_sz = 1 << len(w_verts)
            w_pat_for_wi = [
                sum((1 << bp) for bp, v in enumerate(w_verts) if (wm >> v) & 1)
                for wm in w_adm
            ]
            out.append((w_pat_for_wi, sub_sz, items))
        return out

    trL_grouped = preindex_groups(trL_by_w, wL_adm)
    trR_grouped = preindex_groups(trR_by_w, wR_adm)
    shared = (
        nC, nL, nR, pair_mat, core_adm, c_scores,
        wL_adm, wL_base, wL_bm, n_bL, L_2c1w, L_1c2w, trL_grouped,
        wR_adm, wR_base, wR_bm, n_bR, R_2c1w, R_1c2w, trR_grouped,
        cross_tris,
    )
    nCore = len(core_adm)
    workers = min(8, os.cpu_count() or 1) if (use_pool and nCore >= 64) else 1
    if workers > 1:
        step = (nCore + workers - 1) // workers
        chunks = [list(range(i, min(nCore, i + step))) for i in range(0, nCore, step)]
        with ProcessPoolExecutor(max_workers=workers, initializer=_dp_init, initargs=(shared,)) as pool:
            vals = [v for v in pool.map(_dp_eval_chunk, chunks) if v is not None]
        gmax = max(vals) if vals else None
    else:
        _dp_init(shared)
        gmax = _dp_eval_chunk(list(range(nCore)))
    check(gmax is not None and gmax == claimed_B, f"exact DP max {gmax} != claimed B_p {claimed_B}")
    return gmax, len(tris)


# =============================================================================
# 3. Parallel Clean-Room mpmath.iv Spectral Secant Cover Worker
# =============================================================================
_SPEC_CTX = None


def _spec_init(radii_keys, weights, A_decl):
    global _SPEC_CTX
    iv.dps = 100
    r_ivs = [radius_iv(dk) for dk in radii_keys]
    two_over_pi = iv.mpf(2) / iv.pi
    sq2pi = iv.sqrt(two_over_pi)
    M_glob_iv = iv.mpf(0)
    R32_iv = iv.mpf(0)
    R1_iv = iv.mpf(0)
    for r, w in zip(r_ivs, weights):
        aw = iv.mpf(abs(w))
        M_glob_iv = M_glob_iv + aw * r * r / iv.mpf(2)
        R32_iv = R32_iv + aw * r * iv.sqrt(r) * sq2pi
        R1_iv = R1_iv + aw * r * two_over_pi
    _SPEC_CTX = (r_ivs, weights, iv.mpf(A_decl), M_glob_iv.b, R32_iv.b, R1_iv.b)


def _spec_chunk(intervals):
    iv.dps = 100
    r_ivs, weights, A_iv, M_glob, R32, R1 = _SPEC_CTX
    cache = {}

    def eval_H(num: int, sh: int):
        while num != 0 and (num & 1) == 0 and sh > 0:
            num >>= 1
            sh -= 1
        key = (num, sh)
        if key in cache:
            return cache[key]
        t_iv = iv_rat(num, 1 << sh)
        acc = iv.mpf(0)
        for r, w in zip(r_ivs, weights):
            acc = acc + iv.mpf(w) * j0_iv_clean(t_iv * r)
        if acc.b <= A_iv.a:
            return None
        cache[key] = acc.a
        return acc.a

    n_iv = 0
    max_dep = 0
    covered = Fraction(0)
    for a0, b0 in intervals:
        stk = [(a0, b0, 0)]
        while stk:
            an, bn, sh = stk.pop()
            ha = eval_H(an, sh)
            if ha is None:
                return (False, f"H <= A at {an}/2^{sh}", 0, 0, "0/1")
            hb = eval_H(bn, sh)
            if hb is None:
                return (False, f"H <= A at {bn}/2^{sh}", 0, 0, "0/1")
            if an == 0:
                mloc = M_glob
            else:
                a_iv = iv_rat(an, 1 << sh)
                inv_a = iv.mpf(1) / a_iv
                mloc_iv = iv.mpf(R32) * iv.sqrt(inv_a) + iv.mpf(R1) * inv_a
                mloc = mloc_iv.b if mloc_iv.b < M_glob else M_glob
            pen = (iv.mpf(mloc) / iv.mpf(8 << (2 * sh))).b
            lb = (iv.mpf(ha if ha < hb else hb) - iv.mpf(pen)).a
            if lb > A_iv.b:
                n_iv += 1
                covered += Fraction(bn - an, 1 << sh)
                if sh > max_dep:
                    max_dep = sh
            else:
                if sh >= 24:
                    return (False, f"secant unresolved on [{an},{bn}]/2^{sh}", 0, 0, "0/1")
                an2 = an << 1
                bn2 = bn << 1
                mn2 = an2 + 1
                stk.append((mn2, bn2, sh + 1))
                stk.append((an2, mn2, sh + 1))
    return (True, "", n_iv, max_dep, f"{covered.numerator}/{covered.denominator}")


def verify_c100a(cert_path: Path, use_pool: bool = True, quiet: bool = False):
    t0 = time.monotonic()
    self_check_j0_vs_mp()
    cert = load_strict_json(cert_path)
    check(isinstance(cert, dict), "cert must be JSON object")
    check(cert.get("constant_id") == "C_100a" and cert.get("direction") == "UB", "bad header")

    cb = cert.get("claimed_bound")
    pr = cert.get("prior_live_wr", {}).get("bound")
    check(isinstance(cb, list) and len(cb) == 2 and isinstance(pr, list) and len(pr) == 2, "bad bounds")
    p_cl, q_cl = cb
    p_pr, q_pr = pr
    check(all(type(x) is int and x > 0 for x in (p_cl, q_cl, p_pr, q_pr)), "non-pos bound ints")
    check(p_cl * q_pr < p_pr * q_cl, "claimed_bound >= prior_live_wr")

    et = cert.get("exact_totals")
    check(isinstance(et, dict), "missing exact_totals")
    K_decl, G_decl, A_decl, B_decl, T0 = et["K"], et["G"], et["A"], et["B"], et["T0"]
    B_per = et["B_per_probe"]
    masks = et["argmax_masks"]
    check(all(type(x) is int for x in (K_decl, G_decl, A_decl, B_decl, T0)), "non-int exact_totals")
    check(isinstance(B_per, list) and isinstance(masks, list) and all(type(x) is int for x in B_per + masks), "bad probe totals")
    check(sum(B_per) == B_decl and B_decl >= 0 and G_decl > A_decl and T0 > 0, "bad totals/signs")

    # Quadratic clearing: (G-A)d^2 + (K+A)d - B <= 0; with G-A>0, B>=0 (guaranteed by empty set), Q(p/q)>0 => d < p/q
    clear = (G_decl - A_decl) * p_cl * p_cl + (K_decl + A_decl) * p_cl * q_cl - B_decl * q_cl * q_cl
    check(clear > 0, "quadratic clearing <= 0")
    check(2 * (G_decl - A_decl) * p_cl + (K_decl + A_decl) * q_cl > 0, "quadratic not increasing at p/q")

    probes = cert.get("probes")
    check(isinstance(probes, list) and len(probes) >= 1 and len(probes) == len(B_per) == len(masks), "probe count mismatch")

    probe_dmats = []
    probe_ns = []
    K_acc = 0
    W_map = defaultdict(int)
    for pid, P in enumerate(probes):
        n = P["n"]
        check(type(n) is int and 1 <= n <= 62, f"probe {pid}: bad n")
        coords = [tuple(pt) for pt in P["coords"]]
        check(len(coords) == n and len(set(coords)) == n and all(len(c) == 4 and all(type(z) is int for z in c) for c in coords),
              f"probe {pid}: bad coords")
        dmat = [[q33_dist2(coords[i], coords[j]) for j in range(n)] for i in range(n)]
        probe_dmats.append(dmat)
        probe_ns.append(n)
        check(len(P["sing"]) == n and all(type(x) is int for x in P["sing"]), f"probe {pid}: bad sing")
        K_acc += sum(P["sing"])
        seen_pairs = set()
        for i, j, w in P["pairs"]:
            check(type(i) is int and type(j) is int and type(w) is int and 0 <= i < j < n, "bad pair")
            check((i, j) not in seen_pairs, "duplicate pair")
            seen_pairs.add((i, j))
            d2 = dmat[i][j]
            W_map[("q33", d2[0], d2[1])] += w

    # 2. Hardened congruence transfer checks
    n_probes = len(probes)
    probe_tr = [[] for _ in range(n_probes)]
    for idx_t, tr in enumerate(cert.get("transfers", [])):
        pa, pb, wu, wv = tr["pa"], tr["pb"], tr["w_u"], tr["w_v"]
        check(type(pa) is int and type(pb) is int and 0 <= pa < n_probes and 0 <= pb < n_probes, f"tr {idx_t}: bad pid")
        check(type(wu) is int and type(wv) is int and wu > 0 and wv > 0, f"tr {idx_t}: bad weights")
        ul, vl = tr["u_list"], tr["v_list"]
        check(isinstance(ul, list) and isinstance(vl, list) and len(ul) > 0 and len(vl) > 0, f"tr {idx_t}: empty list")
        check(wu * len(ul) == wv * len(vl), f"tr {idx_t}: cancellation mismatch")
        k = len(ul[0])
        check(1 <= k <= 20, f"tr {idx_t}: bad arity")
        ref_u = ul[0]
        na, nb = probe_ns[pa], probe_ns[pb]
        dma, dmb = probe_dmats[pa], probe_dmats[pb]
        for u in ul:
            check(isinstance(u, list) and len(u) == k and len(set(u)) == k and all(type(v) is int and 0 <= v < na for v in u),
                  f"tr {idx_t}: bad u tuple")
            for a in range(k):
                for b in range(a + 1, k):
                    check(dma[u[a]][u[b]] == dma[ref_u[a]][ref_u[b]], f"tr {idx_t}: u congruence mismatch")
        for v in vl:
            check(isinstance(v, list) and len(v) == k and len(set(v)) == k and all(type(z) is int and 0 <= z < nb for z in v),
                  f"tr {idx_t}: bad v tuple")
            for a in range(k):
                for b in range(a + 1, k):
                    check(dmb[v[a]][v[b]] == dma[ref_u[a]][ref_u[b]], f"tr {idx_t}: u vs v congruence mismatch")
        entries = []
        seen_ep = set()
        for e in tr["entries"]:
            check(isinstance(e, list) and len(e) == 2 and type(e[0]) is int and type(e[1]) is int, f"tr {idx_t}: bad entry")
            ep, val = e
            check(0 <= ep < (1 << k), f"tr {idx_t}: ep out of range")
            check(ep not in seen_ep, f"tr {idx_t}: duplicate pattern ep={ep} forbidden")
            seen_ep.add(ep)
            entries.append((ep, val))
        for u in ul:
            probe_tr[pa].append((wu, u, entries))
        for v in vl:
            probe_tr[pb].append((-wv, v, entries))

    # 3. Auxiliary hypermetrics
    for aq in cert.get("aux_ineqs", []):
        kind = aq["kind"]
        lam = aq["lam"]
        check(type(lam) is int and lam >= 0, "negative aux lam")
        bv = aq["b_vec"]
        m = len(bv)
        check(1 <= m <= 16 and all(type(b) is int and b in (-1, 1) for b in bv) and sum(bv) == 1, "bad b_vec")
        m_neg = sum(1 for b in bv if b == -1)
        for mask in range(1 << m):
            s = sum(bv[i] for i in range(m) if (mask >> i) & 1)
            lhs = sum(1 for i in range(m) if ((mask >> i) & 1) and bv[i] == -1)
            for i in range(m):
                if (mask >> i) & 1:
                    for j in range(i + 1, m):
                        if (mask >> j) & 1:
                            lhs += bv[i] * bv[j]
            check(lhs == s * (s - 1) // 2 and lhs >= 0, "hypermetric failed")
        K_acc -= m_neg * lam
        if kind == "grid2d_hm":
            den = aq["den"]
            pts = aq["pts"]
            check(type(den) is int and den > 0 and len(pts) == m, "bad grid2d_hm")
            for i in range(m):
                for j in range(i + 1, m):
                    dx = pts[i][0] - pts[j][0]
                    dy = pts[i][1] - pts[j][1]
                    dk = canon_sqrt_rat(dx * dx + dy * dy, den * den)
                    W_map[dk] += (-bv[i] * bv[j]) * lam
        elif kind == "tri7_hm":
            check(m == 7, "tri7_hm m != 7")
            r1, r2, den = aq["r1"], aq["r2"], aq["den"]
            check(all(type(x) is int and x > 0 for x in (r1, r2, den)) and r1 != r2, "bad tri7_hm")
            for i in range(7):
                for j in range(i + 1, 7):
                    if i == 0:
                        num = r1 * r1 if j <= 3 else r2 * r2
                    elif j <= 3:
                        num = 3 * r1 * r1
                    elif i >= 4:
                        num = 3 * r2 * r2
                    else:
                        num = (r2 - r1) ** 2 if (j - 3 == i) else (r1 * r1 + r2 * r2 + r1 * r2)
                    dk = canon_sqrt_rat(num, den * den)
                    W_map[dk] += (-bv[i] * bv[j]) * lam
        else:
            raise Ref16Error(f"unknown aux kind {kind}")

    check(K_acc == K_decl, f"K mismatch {K_acc} != {K_decl}")
    br_raw, bw_raw = cert["bessel_radii"], cert["bessel_weights"]
    check(len(br_raw) == len(bw_raw), "bessel length mismatch")
    W_decl = {}
    G_acc = 0
    radii_keys = []
    weights_vec = []
    for rk, w in zip(br_raw, bw_raw):
        check(isinstance(rk, list) and len(rk) == 3 and type(w) is int, "bad bessel entry")
        dk = (rk[0], rk[1], rk[2])
        check(dk not in W_decl, "duplicate bessel radius")
        W_decl[dk] = w
        G_acc += w
        radii_keys.append(dk)
        weights_vec.append(w)
    check(G_acc == G_decl, f"G mismatch {G_acc} != {G_decl}")
    for dk, w in W_map.items():
        if w != 0:
            check(W_decl.get(dk, 0) == w, "W_map vs bessel_weights mismatch")
    for dk, w in W_decl.items():
        check(W_map.get(dk, 0) == w, "extra bessel_weights mismatch")

    # 4. Exact independent DP for all 3 probes
    tot_tris = 0
    for pid in range(n_probes - 1, -1, -1):
        _, nt = audit_probe_clean(probes[pid], probe_tr[pid], B_per[pid], masks[pid], use_pool=use_pool)
        tot_tris += nt

    # 5. Global Bessel J_0 spectral floor in mpmath.iv (dps=100)
    r_ivs = [radius_iv(dk) for dk in radii_keys]
    two_over_pi = iv.mpf(2) / iv.pi
    sq2pi = iv.sqrt(two_over_pi)
    s_tail_unit = iv.mpf(0)
    tail_T0 = iv.mpf(0)
    M_glob_iv = iv.mpf(0)
    R32_iv = iv.mpf(0)
    R1_iv = iv.mpf(0)
    for r, w in zip(r_ivs, weights_vec):
        aw = iv.mpf(abs(w))
        s_tail_unit = s_tail_unit + aw / iv.sqrt(r)
        tail_T0 = tail_T0 + aw / iv.sqrt(r * iv.mpf(T0))
        M_glob_iv = M_glob_iv + aw * r * r / iv.mpf(2)
        R32_iv = R32_iv + aw * r * iv.sqrt(r) * sq2pi
        R1_iv = R1_iv + aw * r * two_over_pi

    A_iv = iv.mpf(A_decl)
    check((-tail_T0).a > A_iv.b, "analytic Bessel tail on [T0, inf) failed")
    T_nich = T0
    for tc in range(100, T0 + 1):
        bnd = (iv.sqrt(two_over_pi / iv.mpf(tc)) * s_tail_unit).b
        if -bnd > A_iv.b:
            T_nich = tc
            break

    intervals = [(k, k + 1) for k in range(T_nich)]
    workers = min(8, os.cpu_count() or 1) if use_pool else 1
    if workers > 1:
        chunks = [intervals[i::workers] for i in range(workers)]
        with ProcessPoolExecutor(
            max_workers=workers,
            initializer=_spec_init,
            initargs=(radii_keys, weights_vec, A_decl),
        ) as pool:
            res_list = list(pool.map(_spec_chunk, chunks))
    else:
        _spec_init(radii_keys, weights_vec, A_decl)
        res_list = [_spec_chunk(intervals)]

    n_sec = 0
    max_dep = 0
    cov_tot = Fraction(0)
    for ok, msg, niv, md, cov_s in res_list:
        check(ok, msg)
        n_sec += niv
        if md > max_dep:
            max_dep = md
        num_s, den_s = cov_s.split("/")
        cov_tot += Fraction(int(num_s), int(den_s))
    check(cov_tot == Fraction(T_nich), f"incomplete spectral cover {cov_tot} != {T_nich}")

    elapsed = time.monotonic() - t0
    if not quiet:
        print(f"REF16 ENGINE3 PASS C_100a UB: <= {p_cl}/{q_cl} < {p_pr}/{q_pr}")
        print(f"  exact K={K_decl}, G={G_decl}, A={A_decl}, B={B_decl}, tris={tot_tris}, clearing={clear}")
        print(f"  mpmath.iv (dps=100) secant_intervals={n_sec} (max_depth={max_dep}), T_nich={T_nich}, T0={T0}, elapsed={elapsed:.2f}s")
    return {"tris": tot_tris, "secant_intervals": n_sec, "T_nich": T_nich, "clearing": clear, "elapsed_s": elapsed}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert", type=Path, default=Path(__file__).resolve().parent.parent / "c100a_ub" / "c100a_ub_cert.json")
    ap.add_argument("--no-pool", action="store_true")
    ap.add_argument("--quiet", action="store_true")
    args = ap.parse_args()
    try:
        verify_c100a(args.cert, use_pool=not args.no_pool, quiet=args.quiet)
    except Ref16Error as exc:
        print(f"REF16_REJECT: {exc}", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
