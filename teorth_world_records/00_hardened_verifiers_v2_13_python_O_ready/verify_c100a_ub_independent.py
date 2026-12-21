#!/usr/bin/env python3
"""Engine 1 Independent Zero-Float Pure-Stdlib Verifier for C_100a UB (WR #58).
Density of planar sets avoiding a unit equilateral triangle — 100% UNCONDITIONAL.

Zero-trust design invariants:
  - Pure Python stdlib ONLY (zero numpy, zero scipy, zero flint, zero mpmath).
  - ZERO `assert` statements (runs bit-identically under `python` and `python -O`).
  - ZERO float literals, ZERO `float()` calls, ZERO `eval`/`exec`/`pickle`/`shell=True`.
  - ZERO hardcoded OS paths (resolves certificate relative to Path(__file__).resolve().parent).
  - Rejects any JSON float literal via strict `parse_float`.
  - 100% exact arbitrary-precision integer arithmetic for:
      * (1/36) Z[sqrt(33), i*sqrt(3)] coordinates & 132 unit equilateral triangles
      * All 329 E(2) congruence transfers (distance-matrix congruence + exact cancellation)
      * All 5 auxiliary hypermetrics (exhaustive 2^m sign check + exact K, G, W_r aggregation)
      * Overflow-proved (< 2^60) exhaustive exact global probe maxima B_p via bucket-merged DP
      * Exact integer quadratic clearing (G - A)*p^2 + (K + A)*p*q > B*q^2 and p/q < [NW2026-100a]
  - Rigorous 96-bit dyadic integer outward-interval arithmetic for global Bessel J_0 spectral floor:
      * Adaptive alternating power series on [0, 24], Watson §7.32 Hankel asymptotic (m=5) on [24, inf)
      * Local curvature secant enclosure on [0, T_nich] (Poisson |J_0''|<=1/2 & Nicholson |J_0|<sqrt(2/(pi*x)))
      * Analytic Nicholson/Watson tail on [T_nich, inf) and [T0, inf)
  - Runs 8 built-in forged negative controls (including exhaustive-DP catch) and confirms 8/8 reject.
"""
import copy
import json
import math
import operator
import os
import time
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

_ADD = operator.add
BITS = 96
ONE = 1 << BITS
STOP_TOL = 1 << 32  # 2^-64 < 6e-20


class VerificationError(Exception):
    """Raised whenever any mathematical inequality or certificate invariant fails."""


def require(cond, msg):
    if not cond:
        raise VerificationError(msg)


# =============================================================================
# 1. Rigorous 96-bit Dyadic Integer Interval Arithmetic (ZERO FLOATS!)
# =============================================================================

def _div_lo(a, b):
    return (a << BITS) // b


def _div_hi(a, b):
    return ((a << BITS) + b - 1) // b


def _isqrt_lo(x):
    return math.isqrt(x << BITS)


def _isqrt_hi(x):
    xs = x << BITS
    r = math.isqrt(xs)
    return r if r * r == xs else r + 1


class Iv:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi

    @staticmethod
    def from_int(n):
        v = n << BITS
        return Iv(v, v)

    @staticmethod
    def from_rat(num, den):
        require(den != 0, "Iv.from_rat zero denominator")
        if den < 0:
            num, den = -num, -den
        return Iv(_div_lo(num, den), _div_hi(num, den))

    def __add__(self, o):
        return Iv(self.lo + o.lo, self.hi + o.hi)

    def __sub__(self, o):
        return Iv(self.lo - o.hi, self.hi - o.lo)

    def __neg__(self):
        return Iv(-self.hi, -self.lo)

    def __mul__(self, o):
        p1 = self.lo * o.lo
        p2 = self.lo * o.hi
        p3 = self.hi * o.lo
        p4 = self.hi * o.hi
        mn = p1 if p1 < p2 else p2
        if p3 < mn:
            mn = p3
        if p4 < mn:
            mn = p4
        mx = p1 if p1 > p2 else p2
        if p3 > mx:
            mx = p3
        if p4 > mx:
            mx = p4
        return Iv(mn >> BITS, (mx + ONE - 1) >> BITS)

    def sq(self):
        if self.lo >= 0:
            return Iv((self.lo * self.lo) >> BITS, (self.hi * self.hi + ONE - 1) >> BITS)
        if self.hi <= 0:
            return Iv((self.hi * self.hi) >> BITS, (self.lo * self.lo + ONE - 1) >> BITS)
        m = -self.lo if -self.lo > self.hi else self.hi
        return Iv(0, (m * m + ONE - 1) >> BITS)

    def scale_int(self, k):
        if k >= 0:
            return Iv(self.lo * k, self.hi * k)
        return Iv(self.hi * k, self.lo * k)

    def div_int(self, d):
        require(d != 0, "Iv.div_int zero")
        if d > 0:
            return Iv(self.lo // d, (self.hi + d - 1) // d)
        d = -d
        return Iv((-self.hi) // d, (-self.lo + d - 1) // d)

    def inv_pos(self):
        require(self.lo > 0, "Iv.inv_pos requires lo > 0")
        num = ONE << BITS
        return Iv(num // self.hi, (num + self.lo - 1) // self.lo)

    def sqrt(self):
        require(self.hi >= 0, "Iv.sqrt negative")
        lo = 0 if self.lo <= 0 else _isqrt_lo(self.lo)
        hi = _isqrt_hi(self.hi)
        return Iv(lo, hi)


def _compute_pi_iv():
    def atan_inv(q, terms):
        acc = Iv(0, 0)
        q2 = q * q
        qp = q
        for k in range(terms):
            t = Iv.from_rat(1, (2 * k + 1) * qp)
            acc = acc + t if (k % 2 == 0) else acc - t
            qp *= q2
        rem = Iv.from_rat(1, (2 * terms + 1) * qp)
        return Iv(acc.lo, acc.hi + rem.hi) if (terms % 2 == 0) else Iv(acc.lo - rem.hi, acc.hi)

    return atan_inv(5, 28).scale_int(16) - atan_inv(239, 12).scale_int(4)


PI_IV = _compute_pi_iv()
PI_HALF_IV = Iv(PI_IV.lo >> 1, (PI_IV.hi + 1) >> 1)
PI_HALF_MID = (PI_HALF_IV.lo + PI_HALF_IV.hi) >> 1
PI_QTR_IV = Iv(PI_IV.lo >> 2, (PI_IV.hi + 3) >> 2)
TWO_OVER_PI_IV = Iv.from_int(2) * PI_IV.inv_pos()

HANKEL_C = []
_hnum = 1
_hden = 1
for _hn in range(14):
    HANKEL_C.append(Iv.from_rat(_hnum, _hden))
    _odd = 2 * _hn + 1
    _hnum *= _odd * _odd
    _hden *= (_hn + 1) * 8

FACT_INV_2K = []
_f = 1
for _fk in range(10):
    if _fk > 0:
        _f *= (2 * _fk - 1) * (2 * _fk)
    FACT_INV_2K.append(Iv.from_rat(1, _f))

FACT_INV_2K1 = []
_f = 1
for _fk in range(10):
    if _fk > 0:
        _f *= (2 * _fk) * (2 * _fk + 1)
    FACT_INV_2K1.append(Iv.from_rat(1, _f))


def cos_sin_iv(theta):
    mid = (theta.lo + theta.hi) >> 1
    k = (mid + (PI_HALF_MID >> 1)) // PI_HALF_MID if mid >= 0 else -((-mid + (PI_HALF_MID >> 1)) // PI_HALF_MID)
    u = theta - PI_HALF_IV.scale_int(k)
    u2 = u.sq()
    u2_pow = Iv.from_int(1)
    c_acc = Iv(0, 0)
    s_acc = Iv(0, 0)
    for j in range(9):
        ct = u2_pow * FACT_INV_2K[j]
        st = u2_pow * FACT_INV_2K1[j]
        if j & 1:
            c_acc = c_acc - ct
            s_acc = s_acc - st
        else:
            c_acc = c_acc + ct
            s_acc = s_acc + st
        u2_pow = u2_pow * u2
    c_rem = (u2_pow * FACT_INV_2K[9]).hi
    u_abs_hi = -u.lo if -u.lo > u.hi else u.hi
    s_rem = ((u2_pow * Iv(0, u_abs_hi)) * FACT_INV_2K1[9]).hi
    c_u = Iv(c_acc.lo - c_rem, c_acc.hi + c_rem)
    s_u = u * s_acc
    s_u = Iv(s_u.lo - s_rem, s_u.hi + s_rem)
    r = k & 3
    if r == 0:
        return c_u, s_u
    if r == 1:
        return -s_u, c_u
    if r == 2:
        return -c_u, -s_u
    return s_u, -c_u


def j0_series_iv(x):
    z = Iv(x.lo >> 1, (x.hi + 1) >> 1).sq()
    min_k = (x.hi >> (BITS + 1)) + 2
    acc = Iv.from_int(1)
    term = Iv.from_int(1)
    k = 0
    while True:
        k += 1
        term = (term * z).div_int(k * k)
        if k & 1:
            acc = acc - term
        else:
            acc = acc + term
            if k >= min_k and term.hi < STOP_TOL:
                rem = (term * z).div_int((k + 1) * (k + 1))
                return Iv(acc.lo - rem.hi, acc.hi)


def j0_hankel_iv(x):
    inv_x = x.inv_pos()
    inv_x2 = inv_x.sq()
    p_acc = Iv(0, 0)
    q_acc = Iv(0, 0)
    xp = Iv.from_int(1)
    for k in range(5):
        pt = HANKEL_C[2 * k] * xp
        qt = HANKEL_C[2 * k + 1] * (xp * inv_x)
        if k & 1:
            p_acc = p_acc - pt
            q_acc = q_acc + qt
        else:
            p_acc = p_acc + pt
            q_acc = q_acc - qt
        xp = xp * inv_x2
    rem_p = (HANKEL_C[10] * xp).hi
    rem_q = (HANKEL_C[11] * (xp * inv_x)).hi
    P_iv = Iv(p_acc.lo - rem_p, p_acc.hi)
    Q_iv = Iv(q_acc.lo, q_acc.hi + rem_q)
    amp = (TWO_OVER_PI_IV * inv_x).sqrt()
    c_iv, s_iv = cos_sin_iv(x - PI_QTR_IV)
    return amp * (P_iv * c_iv - Q_iv * s_iv)


def j0_iv(x):
    if x.lo >= (24 << BITS):
        return j0_hankel_iv(x)
    return j0_series_iv(x)


# =============================================================================
# 2. Spectral Secant Worker Pool
# =============================================================================
_SP_RADII = None
_SP_WEIGHTS = None
_SP_A0_S = None
_SP_MG = None
_SP_R32 = None
_SP_R1 = None


def _init_spec_worker(radii, weights, a0_s, mg, r32, r1):
    global _SP_RADII, _SP_WEIGHTS, _SP_A0_S, _SP_MG, _SP_R32, _SP_R1
    _SP_RADII = radii
    _SP_WEIGHTS = weights
    _SP_A0_S = a0_s
    _SP_MG = mg
    _SP_R32 = r32
    _SP_R1 = r1


def _local_M_hi(a_num, sh):
    if a_num == 0:
        return _SP_MG
    a_iv = Iv.from_rat(a_num, 1 << sh)
    inv_a = a_iv.inv_pos()
    inv_sqa = inv_a.sqrt()
    m_loc = ((_SP_R32 * inv_sqa.hi + ONE - 1) >> BITS) + ((_SP_R1 * inv_a.hi + ONE - 1) >> BITS)
    return m_loc if m_loc < _SP_MG else _SP_MG


def _spec_chunk_worker(chunk):
    cache = {}

    def eval_H_lo(num, sh):
        while num and (num & 1) == 0 and sh > 0:
            num >>= 1
            sh -= 1
        key = (num, sh)
        if key in cache:
            return cache[key]
        t_iv = Iv.from_rat(num, 1 << sh)
        s_lo = 0
        s_hi = 0
        for r, w in zip(_SP_RADII, _SP_WEIGHTS):
            jv = j0_iv(t_iv * r)
            if w >= 0:
                s_lo += w * jv.lo
                s_hi += w * jv.hi
            else:
                s_lo += w * jv.hi
                s_hi += w * jv.lo
        if s_hi <= _SP_A0_S:
            return None
        cache[key] = s_lo
        return s_lo

    n_iv = 0
    max_dep = 0
    for a0, b0 in chunk:
        stk = [(a0, b0, 0)]
        while stk:
            an, bn, sh = stk.pop()
            ha = eval_H_lo(an, sh)
            if ha is None:
                return (False, f"spectral floor violated at endpoint {an}/2^{sh}", 0, 0, 0)
            hb = eval_H_lo(bn, sh)
            if hb is None:
                return (False, f"spectral floor violated at endpoint {bn}/2^{sh}", 0, 0, 0)
            mloc = _local_M_hi(an, sh)
            den_pen = 8 << (2 * sh)
            pen = (mloc + den_pen - 1) // den_pen
            if (ha if ha < hb else hb) - pen > _SP_A0_S:
                n_iv += 1
                if sh > max_dep:
                    max_dep = sh
            else:
                if sh >= 24:
                    return (False, f"secant cover unresolved on [{an}, {bn}]/2^{sh}", 0, 0, 0)
                an2 = an << 1
                bn2 = bn << 1
                mn2 = an2 + 1
                stk.append((mn2, bn2, sh + 1))
                stk.append((an2, mn2, sh + 1))
    return (True, "", n_iv, len(cache), max_dep)


# =============================================================================
# 3. Exact (1/36) Z[sqrt(33), i*sqrt(3)] Algebra & Bucket-Merged Pure-Int DP
# =============================================================================

def dist2_q33(p, q):
    da = p[0] - q[0]
    db = p[1] - q[1]
    dc = p[2] - q[2]
    dd = p[3] - q[3]
    return (da * da + 33 * db * db + 3 * dc * dc + 99 * dd * dd, 2 * (da * db + 3 * dc * dd))


def sqrt_rat_key_int(num, den):
    require(num > 0 and den > 0, "non-positive squared distance")
    g = math.gcd(num, den)
    num //= g
    den //= g
    sn = math.isqrt(num)
    sd = math.isqrt(den)
    if sn * sn == num and sd * sd == den:
        return ("rat", sn, sd)
    return ("sqrt_rat", num, den)


def radius_to_iv(dk, sqrt33):
    kind, a, b = dk
    if kind == "q33":
        val = Iv.from_int(a) + sqrt33.scale_int(b)
        require(val.lo > 0, "non-positive q33 radius")
        return val.sqrt().div_int(36)
    if kind == "rat":
        require(a > 0 and b > 0, "bad rat radius")
        return Iv.from_rat(a, b)
    if kind == "sqrt_rat":
        require(a > 0 and b > 0, "bad sqrt_rat radius")
        return Iv.from_rat(a, b).sqrt()
    raise VerificationError(f"unknown radius kind: {kind}")


def _pack_wing_buckets(w_masks, max_bits):
    uniq = sorted(set(w_masks), key=lambda m: -m.bit_count())
    buckets = []
    assign = {}
    for m in uniq:
        best_i = -1
        best_sz = 999
        for i, b in enumerate(buckets):
            sz = (b | m).bit_count()
            if sz <= max_bits and sz < best_sz:
                best_sz = sz
                best_i = i
        if best_i >= 0:
            buckets[best_i] |= m
            assign[m] = best_i
        else:
            assign[m] = len(buckets)
            buckets.append(m)
    return buckets, assign


def _build_wing_buckets(tr_side, w_adm, max_bits):
    if not tr_side:
        return [], [], []
    w_masks = [t[2] for t in tr_side]
    buckets, assign = _pack_wing_buckets(w_masks, max_bits)
    bkt_bits = []
    bkt_widx = []
    bkt_sizes = []
    for bm in buckets:
        bits = [b for b in range(30) if (bm >> b) & 1]
        bkt_bits.append(bits)
        bkt_sizes.append(1 << len(bits))
        widx = []
        for wm in w_adm:
            st = 0
            for pos, bit in enumerate(bits):
                if (wm >> bit) & 1:
                    st |= (1 << pos)
            widx.append(st)
        bkt_widx.append(widx)

    by_wkey = defaultdict(list)
    for ti, t in enumerate(tr_side):
        by_wkey[(t[2], t[3])].append(ti)

    groups = []
    for (wm, w_bits_ord), tidxs in by_wkey.items():
        bi = assign[wm]
        bb = bkt_bits[bi]
        pos_in_bkt = [bb.index(bit) for bit in w_bits_ord]
        bkt_sz = 1 << len(bb)
        sub_sz = 1 << len(w_bits_ord)
        exp_idx = []
        for bs in range(bkt_sz):
            ss = 0
            for k, p in enumerate(pos_in_bkt):
                if (bs >> p) & 1:
                    ss |= (1 << k)
            exp_idx.append(ss)
        terms = [(tr_side[ti][1], tr_side[ti][0]) for ti in tidxs]
        groups.append((bi, sub_sz, exp_idx, terms))
    return bkt_sizes, bkt_widx, groups


_DP_CTX = None


def _init_dp_worker(ctx):
    global _DP_CTX
    _DP_CTX = ctx


def _dp_chunk_worker(ci_range):
    (
        nC, nL, nR, pair_mat, core_adm, c_scores,
        wL_adm, wL_base, wL_bm, n_bL_st, L_2c1w, L_1c2w, halfL, wL_lo, wL_hi, bkt_szL, bkt_widxL, grpL,
        wR_adm, wR_base, wR_bm, n_bR_st, R_2c1w, R_1c2w, halfR, wR_lo, wR_hi, bkt_szR, bkt_widxR, grpR,
        cross_tris,
    ) = _DP_CTX

    add = _ADD
    global_max = None
    nWL = len(wL_adm)
    nWR = len(wR_adm)
    nBL_bkt = len(bkt_szL)
    nBR_bkt = len(bkt_szR)
    remL = nL - halfL
    remR = nR - halfR
    szL1 = 1 << halfL
    szL2 = 1 << remL
    szR1 = 1 << halfR
    szR2 = 1 << remR
    zeros_bktL = [[0] * sz for sz in bkt_szL]
    zeros_bktR = [[0] * sz for sz in bkt_szR]

    for ci in ci_range:
        cm = core_adm[ci]
        cs = c_scores[ci]

        # 1. WingL linear half-wing tables
        linL = [0] * nL
        for c in range(nC):
            if (cm >> c) & 1:
                row = pair_mat[c]
                for i in range(nL):
                    linL[i] += row[nC + i]
        linL1 = [0] * szL1
        for b in range(halfL):
            w = linL[b]
            step = 1 << b
            for s in range(step):
                linL1[s + step] = linL1[s] + w
        linL2 = [0] * szL2
        for b in range(remL):
            w = linL[halfL + b]
            step = 1 << b
            for s in range(step):
                linL2[s + step] = linL2[s] + w

        # Fill WingL transfer buckets using C-level map(add, ...)
        bufsL = [z[:] for z in zeros_bktL]
        for bi, sub_sz, exp_idx, terms in grpL:
            sub = None
            for c_pat_v, slices in terms:
                sl = slices[c_pat_v[ci]]
                sub = sl[:] if sub is None else list(map(add, sub, sl))
            bufsL[bi] = list(map(add, bufsL[bi], map(sub.__getitem__, exp_idx)))

        # Compute full WingL scores in C-level map(add, ...)
        sL = list(map(add, wL_base, map(linL1.__getitem__, wL_lo)))
        sL = list(map(add, sL, map(linL2.__getitem__, wL_hi)))
        for bi in range(nBL_bkt):
            sL = list(map(add, sL, map(bufsL[bi].__getitem__, bkt_widxL[bi])))

        # Filter admissible WingL & bucket max
        forbL = 0
        for c1, c2, w in L_2c1w:
            if ((cm >> c1) & 1) and ((cm >> c2) & 1):
                forbL |= (1 << w)
        eL_pairs = [(1 << w1) | (1 << w2) for c1, w1, w2 in L_1c2w if (cm >> c1) & 1]

        bestL = [None] * n_bL_st
        if not forbL and not eL_pairs:
            for wi in range(nWL):
                bm = wL_bm[wi]
                sv = sL[wi]
                cur_b = bestL[bm]
                if cur_b is None or sv > cur_b:
                    bestL[bm] = sv
        else:
            for wi in range(nWL):
                lm = wL_adm[wi]
                if lm & forbL:
                    continue
                ok = True
                for pm in eL_pairs:
                    if (lm & pm) == pm:
                        ok = False
                        break
                if ok:
                    bm = wL_bm[wi]
                    sv = sL[wi]
                    cur_b = bestL[bm]
                    if cur_b is None or sv > cur_b:
                        bestL[bm] = sv

        actL = [bm for bm in range(n_bL_st) if bestL[bm] is not None]
        if not actL:
            continue

        # 2. WingR linear half-wing tables
        linR = [0] * nR
        for c in range(nC):
            if (cm >> c) & 1:
                row = pair_mat[c]
                for i in range(nR):
                    linR[i] += row[nC + nL + i]
        linR1 = [0] * szR1
        for b in range(halfR):
            w = linR[b]
            step = 1 << b
            for s in range(step):
                linR1[s + step] = linR1[s] + w
        linR2 = [0] * szR2
        for b in range(remR):
            w = linR[halfR + b]
            step = 1 << b
            for s in range(step):
                linR2[s + step] = linR2[s] + w

        bufsR = [z[:] for z in zeros_bktR]
        for bi, sub_sz, exp_idx, terms in grpR:
            sub = None
            for c_pat_v, slices in terms:
                sl = slices[c_pat_v[ci]]
                sub = sl[:] if sub is None else list(map(add, sub, sl))
            bufsR[bi] = list(map(add, bufsR[bi], map(sub.__getitem__, exp_idx)))

        sR = list(map(add, wR_base, map(linR1.__getitem__, wR_lo)))
        sR = list(map(add, sR, map(linR2.__getitem__, wR_hi)))
        for bi in range(nBR_bkt):
            sR = list(map(add, sR, map(bufsR[bi].__getitem__, bkt_widxR[bi])))

        forbR = 0
        for c1, c2, w in R_2c1w:
            if ((cm >> c1) & 1) and ((cm >> c2) & 1):
                forbR |= (1 << w)
        eR_pairs = [(1 << w1) | (1 << w2) for c1, w1, w2 in R_1c2w if (cm >> c1) & 1]

        bestR = [None] * n_bR_st
        if not forbR and not eR_pairs:
            for wi in range(nWR):
                bm = wR_bm[wi]
                sv = sR[wi]
                cur_b = bestR[bm]
                if cur_b is None or sv > cur_b:
                    bestR[bm] = sv
        else:
            for wi in range(nWR):
                rm = wR_adm[wi]
                if rm & forbR:
                    continue
                ok = True
                for pm in eR_pairs:
                    if (rm & pm) == pm:
                        ok = False
                        break
                if ok:
                    bm = wR_bm[wi]
                    sv = sR[wi]
                    cur_b = bestR[bm]
                    if cur_b is None or sv > cur_b:
                        bestR[bm] = sv

        actR = [bm for bm in range(n_bR_st) if bestR[bm] is not None]
        if not actR:
            continue

        # 3. Combine (bL, bR) buckets subject to active cross-wing triangles
        act_cross = [(mL, mR) for cbit, mL, mR in cross_tris if cbit < 0 or ((cm >> cbit) & 1)]
        mxL = max(bestL[b] for b in actL)
        mxR = max(bestR[b] for b in actR)
        if not act_cross:
            cand = cs + mxL + mxR
            if global_max is None or cand > global_max:
                global_max = cand
        else:
            if global_max is not None and cs + mxL + mxR <= global_max:
                continue
            for bL in actL:
                svL = bestL[bL]
                if global_max is not None and cs + svL + mxR <= global_max:
                    continue
                for bR in actR:
                    cand = cs + svL + bestR[bR]
                    if global_max is not None and cand <= global_max:
                        continue
                    ok = True
                    for mL, mR in act_cross:
                        if (bL & mL) == mL and (bR & mR) == mR:
                            ok = False
                            break
                    if ok:
                        global_max = cand
    return global_max


def eval_probe_mask_exact(probe, probe_tr_specs, tris, mask):
    n = probe["n"]
    require(type(mask) is int and mask >= 0 and (mask >> n) == 0, "argmax_mask out of range")
    for a, b, c in tris:
        require(not (((mask >> a) & 1) and ((mask >> b) & 1) and ((mask >> c) & 1)),
                "argmax_mask contains unit equilateral triangle")
    sing = probe["sing"]
    val = 0
    for i in range(n):
        if (mask >> i) & 1:
            val += sing[i]
    for i, j, w in probe["pairs"]:
        if ((mask >> i) & 1) and ((mask >> j) & 1):
            val += w
    for sgn, verts, entries in probe_tr_specs:
        pat = 0
        for bp, v in enumerate(verts):
            if (mask >> v) & 1:
                pat |= (1 << bp)
        for ep, iv in entries:
            if ep == pat:
                val += sgn * iv
    return val


def verify_probe_exact(probe, probe_tr_specs, claimed_B, claimed_mask, use_pool=True):
    n = probe["n"]
    nC = probe["nC"]
    nL = probe["nL"]
    nR = probe["nR"]
    require(n == nC + nL + nR and n <= 62, "bad probe dimensions")
    coords = [tuple(pt) for pt in probe["coords"]]
    require(len(coords) == n and len(set(coords)) == n, "bad probe coords")

    dmat = [[dist2_q33(coords[i], coords[j]) for j in range(n)] for i in range(n)]
    unit_edges = {(i, j) for i in range(n) for j in range(i + 1, n) if dmat[i][j] == (1296, 0)}
    tris = []
    for i in range(n):
        for j in range(i + 1, n):
            if (i, j) not in unit_edges:
                continue
            for k in range(j + 1, n):
                if (i, k) in unit_edges and (j, k) in unit_edges:
                    tris.append((i, j, k))

    sing = probe["sing"]
    require(len(sing) == n and all(type(x) is int for x in sing), "bad sing")
    pair_mat = [[0] * n for _ in range(n)]
    abs_pair = 0
    for i, j, w in probe["pairs"]:
        require(type(i) is int and type(j) is int and type(w) is int and 0 <= i < j < n, "bad pair")
        require(not ((nC <= i < nC + nL) and (j >= nC + nL)), "cross-wing pair forbidden")
        require(pair_mat[i][j] == 0, "duplicate pair")
        pair_mat[i][j] = w
        pair_mat[j][i] = w
        abs_pair += abs(w)

    abs_sing = sum(abs(x) for x in sing)
    abs_tr = sum((max(abs(sgn * iv) for _, iv in entries) if entries else 0) for sgn, _, entries in probe_tr_specs)
    require(abs_sing + abs_pair + abs_tr < (1 << 60), "int64 overflow guard triggered")

    # Witness check
    wit_val = eval_probe_mask_exact(probe, probe_tr_specs, tris, claimed_mask)
    require(wit_val == claimed_B, "argmax_mask evaluation does not equal claimed B_p")

    # Partition triangles
    c_tris, l_only, r_only, L_2c1w, L_1c2w, R_2c1w, R_1c2w, cross_raw = [], [], [], [], [], [], [], []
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
    n_bL_st = 1 << len(bL_loc)
    n_bR_st = 1 << len(bR_loc)
    cross_tris = []
    for a, b, c in cross_raw:
        cbit = -1
        mL = 0
        mR = 0
        for v in (a, b, c):
            if v < nC:
                cbit = v
            elif v < nC + nL:
                mL |= (1 << bL_map[v - nC])
            else:
                mR |= (1 << bR_map[v - nC - nL])
        cross_tris.append((cbit, mL, mR))

    # Admissible masks
    c_tmasks = [(1 << a) | (1 << b) | (1 << c) for a, b, c in c_tris]
    core_adm = [m for m in range(1 << nC) if all((m & tm) != tm for tm in c_tmasks)]
    l_tmasks = [(1 << a) | (1 << b) | (1 << c) for a, b, c in l_only]
    wL_adm = [m for m in range(1 << nL) if all((m & tm) != tm for tm in l_tmasks)]
    r_tmasks = [(1 << a) | (1 << b) | (1 << c) for a, b, c in r_only]
    wR_adm = [m for m in range(1 << nR) if all((m & tm) != tm for tm in r_tmasks)]

    wL_bm = []
    for lm in wL_adm:
        bm = 0
        for idx, loc in enumerate(bL_loc):
            if (lm >> loc) & 1:
                bm |= (1 << idx)
        wL_bm.append(bm)
    wR_bm = []
    for rm in wR_adm:
        bm = 0
        for idx, loc in enumerate(bR_loc):
            if (rm >> loc) & 1:
                bm |= (1 << idx)
        wR_bm.append(bm)

    c_scores = []
    for cm in core_adm:
        s = 0
        for i in range(nC):
            if (cm >> i) & 1:
                s += sing[i]
                for j in range(i + 1, nC):
                    if (cm >> j) & 1:
                        s += pair_mat[i][j]
        c_scores.append(s)

    wL_base = []
    for lm in wL_adm:
        s = 0
        for i in range(nL):
            if (lm >> i) & 1:
                s += sing[nC + i]
                for j in range(i + 1, nL):
                    if (lm >> j) & 1:
                        s += pair_mat[nC + i][nC + j]
        wL_base.append(s)

    wR_base = []
    for rm in wR_adm:
        s = 0
        for i in range(nR):
            if (rm >> i) & 1:
                s += sing[nC + nL + i]
                for j in range(i + 1, nR):
                    if (rm >> j) & 1:
                        s += pair_mat[nC + nL + i][nC + nL + j]
        wR_base.append(s)

    # Split transfers into C-only, L-only, R-only, CL, CR
    trL_raw = []
    trR_raw = []
    for sgn, verts, entries in probe_tr_specs:
        k = len(verts)
        c_pos, c_verts = [], []
        l_pos, l_verts = [], []
        r_pos, r_verts = [], []
        for bp, v in enumerate(verts):
            if v < nC:
                c_pos.append(bp)
                c_verts.append(v)
            elif v < nC + nL:
                l_pos.append(bp)
                l_verts.append(v - nC)
            else:
                r_pos.append(bp)
                r_verts.append(v - nC - nL)
        require(not (l_verts and r_verts), "transfer crosses wings")
        if not l_verts and not r_verts:
            tbl = [0] * (1 << k)
            for ep, iv in entries:
                tbl[ep] += sgn * iv
            for ci, cm in enumerate(core_adm):
                pat = 0
                for bp, v in enumerate(verts):
                    if (cm >> v) & 1:
                        pat |= (1 << bp)
                c_scores[ci] += tbl[pat]
        elif not c_verts and l_verts:
            tbl = [0] * (1 << k)
            for ep, iv in entries:
                tbl[ep] += sgn * iv
            for wi, lm in enumerate(wL_adm):
                pat = 0
                for bp, v in enumerate(l_verts):
                    if (lm >> v) & 1:
                        pat |= (1 << bp)
                wL_base[wi] += tbl[pat]
        elif not c_verts and r_verts:
            tbl = [0] * (1 << k)
            for ep, iv in entries:
                tbl[ep] += sgn * iv
            for wi, rm in enumerate(wR_adm):
                pat = 0
                for bp, v in enumerate(r_verts):
                    if (rm >> v) & 1:
                        pat |= (1 << bp)
                wR_base[wi] += tbl[pat]
        elif l_verts:
            sub_sz = 1 << len(l_verts)
            c_sz = 1 << len(c_verts)
            slices = [[0] * sub_sz for _ in range(c_sz)]
            for ep, iv in entries:
                cs_p = 0
                for i, bp in enumerate(c_pos):
                    if (ep >> bp) & 1:
                        cs_p |= (1 << i)
                ws_p = 0
                for i, bp in enumerate(l_pos):
                    if (ep >> bp) & 1:
                        ws_p |= (1 << i)
                slices[cs_p][ws_p] += sgn * iv
            c_pat_v = []
            for cm in core_adm:
                cs_p = 0
                for i, v in enumerate(c_verts):
                    if (cm >> v) & 1:
                        cs_p |= (1 << i)
                c_pat_v.append(cs_p)
            wm = 0
            for v in l_verts:
                wm |= (1 << v)
            trL_raw.append((slices, c_pat_v, wm, tuple(l_verts)))
        else:
            sub_sz = 1 << len(r_verts)
            c_sz = 1 << len(c_verts)
            slices = [[0] * sub_sz for _ in range(c_sz)]
            for ep, iv in entries:
                cs_p = 0
                for i, bp in enumerate(c_pos):
                    if (ep >> bp) & 1:
                        cs_p |= (1 << i)
                ws_p = 0
                for i, bp in enumerate(r_pos):
                    if (ep >> bp) & 1:
                        ws_p |= (1 << i)
                slices[cs_p][ws_p] += sgn * iv
            c_pat_v = []
            for cm in core_adm:
                cs_p = 0
                for i, v in enumerate(c_verts):
                    if (cm >> v) & 1:
                        cs_p |= (1 << i)
                c_pat_v.append(cs_p)
            wm = 0
            for v in r_verts:
                wm |= (1 << v)
            trR_raw.append((slices, c_pat_v, wm, tuple(r_verts)))

    mb = 8 if nL <= 11 else (9 if nL <= 13 else 10)
    bkt_szL, bkt_widxL, grpL = _build_wing_buckets(trL_raw, wL_adm, mb)
    bkt_szR, bkt_widxR, grpR = _build_wing_buckets(trR_raw, wR_adm, mb)

    halfL = nL // 2
    maskL1 = (1 << halfL) - 1
    wL_lo = [lm & maskL1 for lm in wL_adm]
    wL_hi = [lm >> halfL for lm in wL_adm]

    halfR = nR // 2
    maskR1 = (1 << halfR) - 1
    wR_lo = [rm & maskR1 for rm in wR_adm]
    wR_hi = [rm >> halfR for rm in wR_adm]

    ctx = (
        nC, nL, nR, pair_mat, core_adm, c_scores,
        wL_adm, wL_base, wL_bm, n_bL_st, L_2c1w, L_1c2w, halfL, wL_lo, wL_hi, bkt_szL, bkt_widxL, grpL,
        wR_adm, wR_base, wR_bm, n_bR_st, R_2c1w, R_1c2w, halfR, wR_lo, wR_hi, bkt_szR, bkt_widxR, grpR,
        cross_tris,
    )

    nCore = len(core_adm)
    workers = min(8, os.cpu_count() or 1) if (use_pool and nCore >= 64) else 1
    if workers > 1:
        step = (nCore + workers - 1) // workers
        chunks = [range(i, min(nCore, i + step)) for i in range(0, nCore, step)]
        with ProcessPoolExecutor(max_workers=workers, initializer=_init_dp_worker, initargs=(ctx,)) as pool:
            part_maxes = [m for m in pool.map(_dp_chunk_worker, chunks) if m is not None]
        require(len(part_maxes) > 0, "no admissible probe configurations found")
        global_max = max(part_maxes)
    else:
        _init_dp_worker(ctx)
        global_max = _dp_chunk_worker(range(nCore))
        require(global_max is not None, "no admissible probe configurations found")

    require(global_max == claimed_B, f"exact probe max mismatch: got {global_max} vs claimed {claimed_B}")
    return global_max, len(tris)


# =============================================================================
# 4. Main Certificate Verification Pipeline
# =============================================================================

def verify_certificate(cert, use_pool=True, quiet=False):
    require(cert.get("constant_id") == "C_100a" and cert.get("direction") == "UB", "bad constant header")
    cb = cert["claimed_bound"]
    pr = cert["prior_live_wr"]["bound"]
    require(isinstance(cb, list) and len(cb) == 2 and isinstance(pr, list) and len(pr) == 2, "bad bound pairs")
    p_cl, q_cl = cb
    p_pr, q_pr = pr
    require(type(p_cl) is int and type(q_cl) is int and p_cl > 0 and q_cl > 0, "bad claimed_bound")
    require(type(p_pr) is int and type(q_pr) is int and p_pr > 0 and q_pr > 0, "bad prior_live_wr")
    require(p_cl * q_pr < p_pr * q_cl, "claimed_bound does not strictly beat prior_live_wr")

    et = cert["exact_totals"]
    K_decl = et["K"]
    G_decl = et["G"]
    A_decl = et["A"]
    B_decl = et["B"]
    T0 = et["T0"]
    B_per_probe = et["B_per_probe"]
    argmax_masks = et["argmax_masks"]
    require(all(type(x) is int for x in (K_decl, G_decl, A_decl, B_decl, T0)), "non-int exact_totals")
    require(all(type(x) is int for x in B_per_probe) and all(type(x) is int for x in argmax_masks), "non-int probe totals")
    require(sum(B_per_probe) == B_decl, "B != sum(B_per_probe)")
    require(B_decl >= 0 and G_decl > A_decl and T0 > 0, "B < 0, G <= A, or T0 <= 0")

    # Fast exact integer quadratic clearing check
    a_q = G_decl - A_decl
    b_q = K_decl + A_decl
    clear = a_q * p_cl * p_cl + b_q * p_cl * q_cl - B_decl * q_cl * q_cl
    require(clear > 0, "quadratic clearing failed: (G-A)p^2 + (K+A)pq <= B q^2")

    probes = cert["probes"]
    n_probes = len(probes)
    require(n_probes >= 1 and n_probes == len(B_per_probe) == len(argmax_masks), "probe count mismatch")

    # 1. Exact Q(sqrt(33)) probe distance matrices & probe weight aggregation
    probe_dmats = []
    K_acc = 0
    W_map = defaultdict(int)
    for pid, P in enumerate(probes):
        n = P["n"]
        coords = [tuple(pt) for pt in P["coords"]]
        require(len(coords) == n and len(set(coords)) == n, f"probe {pid}: bad coords")
        dmat = [[dist2_q33(coords[i], coords[j]) for j in range(n)] for i in range(n)]
        probe_dmats.append(dmat)
        require(len(P["sing"]) == n and all(type(x) is int for x in P["sing"]), f"probe {pid}: bad sing")
        K_acc += sum(P["sing"])
        for i, j, w in P["pairs"]:
            require(type(i) is int and type(j) is int and type(w) is int and 0 <= i < j < n, "bad pair")
            d2 = dmat[i][j]
            W_map[("q33", d2[0], d2[1])] += w

    # 2. Verify ALL E(2) congruence transfers & cancellation
    probe_tr_specs = [[] for _ in range(n_probes)]
    for tr in cert["transfers"]:
        pa, pb = tr["pa"], tr["pb"]
        wu, wv = tr["w_u"], tr["w_v"]
        require(type(pa) is int and type(pb) is int and 0 <= pa < n_probes and 0 <= pb < n_probes, "bad transfer pid")
        require(type(wu) is int and type(wv) is int and wu > 0 and wv > 0, "non-positive transfer weight")
        u_list = tr["u_list"]
        v_list = tr["v_list"]
        require(len(u_list) > 0 and len(v_list) > 0, "empty transfer list")
        require(wu * len(u_list) == wv * len(v_list), "transfer cancellation violated: w_u*|u_list| != w_v*|v_list|")
        k = len(u_list[0])
        require(1 <= k <= 20, "bad transfer arity")
        ref_u = u_list[0]
        dmat_a = probe_dmats[pa]
        dmat_b = probe_dmats[pb]
        n_a = probes[pa]["n"]
        n_b = probes[pb]["n"]
        for u in u_list:
            require(len(u) == k and len(set(u)) == k and all(type(v) is int and 0 <= v < n_a for v in u), "bad u tuple or out-of-range vertex")
            for a in range(k):
                for b in range(a + 1, k):
                    require(dmat_a[u[a]][u[b]] == dmat_a[ref_u[a]][ref_u[b]], "E(2) congruence failure in u_list")
        for v in v_list:
            require(len(v) == k and len(set(v)) == k and all(type(vx) is int and 0 <= vx < n_b for vx in v), "bad v tuple or out-of-range vertex")
            for a in range(k):
                for b in range(a + 1, k):
                    require(dmat_b[v[a]][v[b]] == dmat_a[ref_u[a]][ref_u[b]], "E(2) congruence failure u_list vs v_list")
        entries = []
        seen_ep = set()
        for e in tr["entries"]:
            require(isinstance(e, list) and len(e) == 2, "bad transfer entry shape")
            ep, iv = e[0], e[1]
            require(type(ep) is int and type(iv) is int and 0 <= ep < (1 << k), "bad transfer entry")
            require(ep not in seen_ep, f"duplicate transfer pattern ep={ep} forbidden")
            seen_ep.add(ep)
            entries.append((ep, iv))
        for u in u_list:
            probe_tr_specs[pa].append((wu, u, entries))
        for v in v_list:
            probe_tr_specs[pb].append((-wv, v, entries))

    # 3. Verify ALL auxiliary hypermetrics (exhaustive 2^m binary sign check + exact aggregation)
    for aq in cert["aux_ineqs"]:
        kind = aq["kind"]
        lam = aq["lam"]
        require(type(lam) is int and lam >= 0, "negative aux hypermetric multiplier")
        b_vec = aq["b_vec"]
        m = len(b_vec)
        require(m <= 16 and all(b in (-1, 1) for b in b_vec) and sum(b_vec) == 1, "invalid hypermetric b_vec")
        m_neg = sum(1 for b in b_vec if b == -1)
        for mask in range(1 << m):
            lhs = 0
            for i in range(m):
                if (mask >> i) & 1:
                    if b_vec[i] == -1:
                        lhs += 1
                    for j in range(i + 1, m):
                        if (mask >> j) & 1:
                            lhs += b_vec[i] * b_vec[j]
            require(lhs >= 0, "hypermetric inequality violated on binary vector")
        K_acc -= m_neg * lam
        if kind == "grid2d_hm":
            den = aq["den"]
            pts = aq["pts"]
            require(type(den) is int and den > 0 and len(pts) == m, "bad grid2d_hm")
            for i in range(m):
                for j in range(i + 1, m):
                    dx = pts[i][0] - pts[j][0]
                    dy = pts[i][1] - pts[j][1]
                    dk = sqrt_rat_key_int(dx * dx + dy * dy, den * den)
                    W_map[dk] += (-b_vec[i] * b_vec[j]) * lam
        elif kind == "tri7_hm":
            require(m == 7, "tri7_hm requires m == 7")
            r1, r2, den = aq["r1"], aq["r2"], aq["den"]
            require(type(r1) is int and type(r2) is int and type(den) is int and r1 > 0 and r2 > 0 and r1 != r2 and den > 0, "bad tri7_hm")
            for i in range(7):
                for j in range(i + 1, 7):
                    if i == 0:
                        num = r1 * r1 if j <= 3 else r2 * r2
                    elif j <= 3:
                        num = 3 * r1 * r1
                    elif i >= 4:
                        num = 3 * r2 * r2
                    else:
                        num = (r2 - r1) * (r2 - r1) if (j - 3 == i) else (r1 * r1 + r2 * r2 + r1 * r2)
                    dk = sqrt_rat_key_int(num, den * den)
                    W_map[dk] += (-b_vec[i] * b_vec[j]) * lam
        else:
            raise VerificationError(f"unknown aux kind: {kind}")

    require(K_acc == K_decl, "aggregated K mismatch")
    b_radii_raw = cert["bessel_radii"]
    b_weights_raw = cert["bessel_weights"]
    require(len(b_radii_raw) == len(b_weights_raw), "bessel arrays length mismatch")
    W_decl = {}
    G_acc = 0
    radii_keys = []
    weights_vec = []
    for rk, w in zip(b_radii_raw, b_weights_raw):
        dk = (rk[0], rk[1], rk[2])
        require(type(w) is int and dk not in W_decl, "bad or duplicate bessel weight")
        W_decl[dk] = w
        G_acc += w
        radii_keys.append(dk)
        weights_vec.append(w)
    require(G_acc == G_decl, "aggregated G mismatch")
    for dk, w in W_map.items():
        if w != 0:
            require(W_decl.get(dk, 0) == w, "W_map vs bessel_weights mismatch")
    for dk, w in W_decl.items():
        require(W_map.get(dk, 0) == w, "extra bessel_weight mismatch")

    # 4. Analytic Bessel tail check on [T0, inf) & Nicholson cutoff T_nich <= T0
    sqrt33 = Iv.from_int(33).sqrt()
    r_ivs = [radius_to_iv(dk, sqrt33) for dk in radii_keys]
    s_tail_unit = Iv(0, 0)
    tail_T0_sum = Iv(0, 0)
    mg_sum = 0
    s32 = Iv(0, 0)
    s1 = Iv(0, 0)
    sq2pi = TWO_OVER_PI_IV.sqrt()
    for r, w in zip(r_ivs, weights_vec):
        aw = abs(w)
        s_tail_unit = s_tail_unit + r.sqrt().inv_pos().scale_int(aw)
        tail_T0_sum = tail_T0_sum + r.scale_int(T0).sqrt().inv_pos().scale_int(aw)
        mg_sum += r.sq().scale_int(aw).hi
        s32 = s32 + (r * r.sqrt() * sq2pi).scale_int(aw)
        s1 = s1 + (r * TWO_OVER_PI_IV).scale_int(aw)

    A0_s = A_decl << BITS
    require(-tail_T0_sum.hi > A0_s, "analytic Bessel tail on [T0, inf) failed to clear A")
    T_nich = T0
    for tc in range(100, T0 + 1):
        bnd = (TWO_OVER_PI_IV.div_int(tc).sqrt() * s_tail_unit).hi
        if -bnd > A0_s:
            T_nich = tc
            break
    M_global = (mg_sum + 1) >> 1
    R32_hi = s32.hi
    R1_hi = s1.hi

    # Fast spectral point sanity check at t = 3756/1000 before spawning workers (catches bad A fast!)
    t_chk = Iv.from_rat(3756, 1000)
    s_hi_chk = 0
    for r, w in zip(r_ivs, weights_vec):
        jv = j0_iv(t_chk * r)
        s_hi_chk += w * jv.hi if w >= 0 else w * jv.lo
    require(s_hi_chk > A0_s, "spectral floor violated at t=3756/1000")

    # 5. Exact exhaustive pure-Python int DP on ALL 3 probes (fastest probe first!)
    tot_tris = 0
    for pid in range(n_probes - 1, -1, -1):
        _, nt = verify_probe_exact(probes[pid], probe_tr_specs[pid], B_per_probe[pid], argmax_masks[pid], use_pool=use_pool)
        tot_tris += nt

    # 6. Full rigorous global Bessel J_0 secant cover on [0, T_nich]
    intervals = [(k, k + 1) for k in range(T_nich)]
    workers = min(8, os.cpu_count() or 1) if use_pool else 1
    if workers > 1:
        chunks = [intervals[i::workers] for i in range(workers)]
        with ProcessPoolExecutor(
            max_workers=workers,
            initializer=_init_spec_worker,
            initargs=(r_ivs, weights_vec, A0_s, M_global, R32_hi, R1_hi),
        ) as pool:
            res_list = list(pool.map(_spec_chunk_worker, chunks))
    else:
        _init_spec_worker(r_ivs, weights_vec, A0_s, M_global, R32_hi, R1_hi)
        res_list = [_spec_chunk_worker(intervals)]

    n_secant = 0
    n_evals = 0
    max_dep = 0
    for ok, err_msg, niv, nev, md in res_list:
        require(ok, err_msg)
        n_secant += niv
        n_evals += nev
        if md > max_dep:
            max_dep = md

    if not quiet:
        print(f"PASS C_100a UB (WR #58): bound <= {p_cl}/{q_cl} < {p_pr}/{q_pr}")
        print(f"  exact totals: K={K_decl}, G={G_decl}, A={A_decl}, B={B_decl}, B_per_probe={B_per_probe}, unit_tris={tot_tris}")
        print(f"  clearing margin = {clear} > 0, secant_intervals={n_secant} (max_depth={max_dep}), T_nich={T_nich}, T0={T0}")
    return True


def run_negative_controls(base_cert):
    controls = []

    c1 = copy.deepcopy(base_cert)
    c1["claimed_bound"][0] -= 10000
    controls.append(("NC1_overclaimed_bound", c1))

    # NC2: tamper B_per_probe[2] (D19_refl33) AND swap argmax_masks[2] = 0 with matching score(0),
    # so it passes quadratic clearing AND passes witness check, and ONLY fails exhaustive exact DP!
    c2 = copy.deepcopy(base_cert)
    p2_tr0 = 0
    for tr in c2["transfers"]:
        for side, ulist, sgn in ((tr["pa"], tr["u_list"], tr["w_u"]), (tr["pb"], tr["v_list"], -tr["w_v"])):
            if side == 2:
                for ep, iv in tr["entries"]:
                    if ep == 0:
                        p2_tr0 += sgn * iv * len(ulist)
    old_b2 = c2["exact_totals"]["B_per_probe"][2]
    c2["exact_totals"]["B_per_probe"][2] = p2_tr0
    c2["exact_totals"]["B"] = c2["exact_totals"]["B"] - old_b2 + p2_tr0
    c2["exact_totals"]["argmax_masks"][2] = 0
    controls.append(("NC2_tampered_probe_B_dp", c2))

    c3 = copy.deepcopy(base_cert)
    c3["exact_totals"]["A"] = c3["exact_totals"]["G"] - 1
    controls.append(("NC3_tampered_A_floor", c3))

    c4 = copy.deepcopy(base_cert)
    u0 = c4["transfers"][0]["u_list"][0]
    u0[0], u0[1] = u0[1], u0[0]
    controls.append(("NC4_tampered_congruence", c4))

    c5 = copy.deepcopy(base_cert)
    c5["transfers"][0]["w_u"] = 2
    controls.append(("NC5_tampered_cancellation", c5))

    c6 = copy.deepcopy(base_cert)
    c6["aux_ineqs"][0]["lam"] = -c6["aux_ineqs"][0]["lam"]
    controls.append(("NC6_negative_aux_lam", c6))

    c7 = copy.deepcopy(base_cert)
    c7["exact_totals"]["T0"] = 100
    controls.append(("NC7_insufficient_T0_tail", c7))

    c8 = copy.deepcopy(base_cert)
    c8["prior_live_wr"]["bound"] = [546520000000, 1000000000000]
    controls.append(("NC8_forged_prior_wr", c8))

    c9 = copy.deepcopy(base_cert)
    c9["transfers"][0]["entries"].append(list(c9["transfers"][0]["entries"][0]))
    controls.append(("NC9_duplicate_transfer_ep", c9))

    c10 = copy.deepcopy(base_cert)
    c10["transfers"].append({"pa": 2, "pb": 0, "w_u": 1, "w_v": 1, "u_list": [[999]], "v_list": [[0]], "entries": [[1, 100]]})
    controls.append(("NC10_oob_k1_vertex_999", c10))

    ok = 0
    for nm, forged in controls:
        try:
            verify_certificate(forged, use_pool=False, quiet=True)
            raise SystemExit(f"CRITICAL FAILURE: negative control {nm} was accepted!")
        except VerificationError as exc:
            ok += 1
            print(f"  [NC PASS] {nm}: rejected ({exc})")
    return ok, len(controls)


def main():
    t0 = time.monotonic_ns()
    cert_path = Path(__file__).resolve().parent / "c100a_ub_cert.json"

    def reject_float(s):
        raise VerificationError(f"JSON float literal forbidden: {s}")

    def reject_dup_keys(pairs):
        out = {}
        for k, v in pairs:
            require(k not in out, f"duplicate JSON key forbidden: {k}")
            out[k] = v
        return out

    cert = json.loads(cert_path.read_text(encoding="utf-8"), parse_float=reject_float, object_pairs_hook=reject_dup_keys)
    verify_certificate(cert, use_pool=True, quiet=False)
    nc_ok, nc_tot = run_negative_controls(cert)
    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"ENGINE1_SUMMARY: PASS=True, negative_controls={nc_ok}/{nc_tot}, elapsed_ms={elapsed_ms}")


if __name__ == "__main__":
    main()
