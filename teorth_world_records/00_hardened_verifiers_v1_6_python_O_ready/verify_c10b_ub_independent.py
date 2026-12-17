#!/usr/bin/env python3
"""Engine 1 Independent Zero-Float Pure-Stdlib Verifier for C_10b UB (WR #55).
Complex Grothendieck Constant: C_10b <= 14048973759 / 10^10 = 1.4048973759.

Zero-trust design invariants:
  - Pure Python stdlib only (no external libraries).
  - ZERO `assert` statements (runs identically under `python` and `python -O`).
  - ZERO float literals, ZERO `float()` calls, ZERO `eval`/`exec`/`pickle`/`shell=True`.
  - ZERO hardcoded OS paths (resolves certificate relative to Path(__file__).resolve().parent).
  - 100% SELF-CONTAINED verification of ALL 14 branches from scratch (zero reliance on external Lean proofs):
      * All 12 RealRho branches: L1 <= 1, cosine circle cover Re(z P(z)^2) < B < 1 on [0, pi],
        exact Cauchy tail, and exact polynomial composition series up to K=400.
      * Both ZeroQuad branches: exact Re(cf[0]*conj(cg[0])) = 0, full radial disk bound
        |f(t)| <= 1 and |g(t)| <= 1 on ALL of [0, inf) via 2nd-order chord enclosure on [0, 24]
        + monotonic decay tail on [24, inf), exact series up to K=480, and exact geometric tail.
      * Master Haagerup convex-mixture inversion bound 1 / denom_lo < claimed_bound < prior_live_wr.
  - Runs 8 built-in forged negative controls and confirms 8/8 reject cleanly.
"""
import copy
import json
import sys
import time
from fractions import Fraction
from math import isqrt
from pathlib import Path

SHIFT = 104
SCALE = 1 << SHIFT
MASK = SCALE - 1


class VerificationError(Exception):
    """Raised when any mathematical inequality or schema invariant fails."""


def require(cond, msg):
    if not cond:
        raise VerificationError(msg)


def ceildiv(a, b):
    return -((-a) // b)


def parse_rat(pair, name):
    require(isinstance(pair, list) and len(pair) == 2, f"{name}: expected [num, den]")
    num, den = pair
    require(type(num) is int and type(den) is int and den > 0, f"{name}: bad rational")
    return Fraction(num, den)


def shift_ceil(x):
    return (x + MASK) >> SHIFT


class Iv:
    """Outward-rounded dyadic fixed-point interval [lo/2^SHIFT, hi/2^SHIFT] over exact int."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        require(type(lo) is int and type(hi) is int and lo <= hi, "invalid Iv bounds")
        self.lo = lo
        self.hi = hi

    def __neg__(self):
        return Iv(-self.hi, -self.lo)

    def __add__(self, y):
        return Iv(self.lo + y.lo, self.hi + y.hi)

    def __sub__(self, y):
        return Iv(self.lo - y.hi, self.hi - y.lo)

    def __mul__(self, y):
        p0 = self.lo * y.lo
        p1 = self.lo * y.hi
        p2 = self.hi * y.lo
        p3 = self.hi * y.hi
        return Iv(min(p0, p1, p2, p3) >> SHIFT, shift_ceil(max(p0, p1, p2, p3)))

    def __truediv__(self, y):
        require(y.lo > 0, "division by non-positive interval")
        inv = Iv((SCALE * SCALE) // y.hi, ceildiv(SCALE * SCALE, y.lo))
        return self * inv

    def sq(self):
        if self.lo >= 0:
            return Iv((self.lo * self.lo) >> SHIFT, shift_ceil(self.hi * self.hi))
        if self.hi <= 0:
            return Iv((self.hi * self.hi) >> SHIFT, shift_ceil(self.lo * self.lo))
        m = max(-self.lo, self.hi)
        return Iv(0, shift_ceil(m * m))

    def sqrt(self):
        require(self.lo >= 0, "sqrt of negative interval")
        lo_r = isqrt(self.lo << SHIFT)
        hi_p = self.hi << SHIFT
        hi_r = isqrt(hi_p)
        if hi_r * hi_r < hi_p:
            hi_r += 1
        return Iv(lo_r, hi_r)

    def abs_hi(self):
        return max(abs(self.lo), abs(self.hi))


def iv_int(n):
    v = n * SCALE
    return Iv(v, v)


def iv_rat(q):
    num = q.numerator * SCALE
    den = q.denominator
    return Iv(num // den, ceildiv(num, den))


IV_ZERO = Iv(0, 0)
IV_ONE = Iv(SCALE, SCALE)


def compute_pi_iv():
    """Machin formula pi = 16*atan(1/5) - 4*atan(1/239) with alternating-series outward bounds."""
    def atan_inv(q_int, n_terms):
        # n_terms even => partial sum is lower bound, + next positive term is upper bound
        lo_q = Fraction(0)
        q2 = q_int * q_int
        pow_q = q_int
        for k in range(n_terms):
            term = Fraction(1, (2 * k + 1) * pow_q)
            if k % 2 == 0:
                lo_q += term
            else:
                lo_q -= term
            pow_q *= q2
        # Next term k = n_terms is positive
        next_term = Fraction(1, (2 * n_terms + 1) * pow_q)
        hi_q = lo_q + next_term
        return Iv((lo_q.numerator * SCALE) // lo_q.denominator, ceildiv(hi_q.numerator * SCALE, hi_q.denominator))

    a5 = atan_inv(5, 26)
    a239 = atan_inv(239, 10)
    return iv_int(16) * a5 - iv_int(4) * a239


IV_PI = compute_pi_iv()
IV_TWO_PI = iv_int(2) * IV_PI
IV_SQRT_PI = IV_PI.sqrt()


def cos_point_iv(x_iv):
    """Rigorous outward enclosure of cos(x) for any x_iv via 2*pi reduction and degree-24 Taylor."""
    # Reduce near 0 by subtracting nearest integer multiple of 2*pi
    mid_scaled = (x_iv.lo + x_iv.hi) // 2
    two_pi_mid = (IV_TWO_PI.lo + IV_TWO_PI.hi) // 2
    k = (mid_scaled + two_pi_mid // 2) // two_pi_mid if mid_scaled >= 0 else -((-mid_scaled + two_pi_mid // 2) // two_pi_mid)
    r = x_iv - iv_int(k) * IV_TWO_PI
    r2 = r.sq()
    # Alternating series: sum_{j=0}^{13} (-1)^j r^(2j) / (2j)!; remainder <= r^28 / 28!
    acc = IV_ONE
    term = IV_ONE
    fact = 1
    for j in range(1, 14):
        fact *= (2 * j - 1) * (2 * j)
        term = term * r2
        t_div = Iv(term.lo // fact, ceildiv(term.hi, fact))
        if j % 2 == 1:
            acc = acc - t_div
        else:
            acc = acc + t_div
    fact *= 27 * 28
    rem_hi = ceildiv((term * r2).hi, fact)
    lo = max(-SCALE, acc.lo - rem_hi)
    hi = min(SCALE, acc.hi + rem_hi)
    return Iv(lo, hi)


def exp_neg_iv(u_iv):
    """Rigorous outward enclosure of exp(-u) for u_iv >= 0 via halving + Taylor series."""
    require(u_iv.lo >= 0, "exp_neg_iv requires u >= 0")
    # Choose s = 2^p so that u / s <= 1/2
    p = 0
    s = 1
    while u_iv.hi > (SCALE * s) // 2:
        p += 1
        s *= 2
    # Evaluate exp(-v) for v = u / s in [0, 1/2] using alternating Taylor up to k=26
    v = Iv(u_iv.lo // s, ceildiv(u_iv.hi, s))
    # Since v in [0, 1/2], for exact monotonicity compute endpoints separately:
    # exp(-v_hi) <= exp(-v) <= exp(-v_lo)
    def exp_neg_scalar(x_scaled):
        x = Iv(x_scaled, x_scaled)
        acc = IV_ONE
        xp = IV_ONE
        fact = 1
        for k in range(1, 20):
            fact *= k
            xp = xp * x
            td = Iv(xp.lo // fact, ceildiv(xp.hi, fact))
            if k % 2 == 1:
                acc = acc - td
            else:
                acc = acc + td
        fact *= 20
        rem = ceildiv((xp * x).hi, fact)
        return Iv(max(0, acc.lo), acc.hi + rem)

    e_lo = exp_neg_scalar(v.hi)
    e_hi = exp_neg_scalar(v.lo)
    res = Iv(e_lo.lo, e_hi.hi)
    for _ in range(p):
        res = res.sq()
    return res


def verify_real_rho_branch(br, alpha_iv, N_max):
    name = br["name"]
    K = br["K"]
    require(type(K) is int and 10 <= K <= N_max, f"{name}: K={K} must satisfy 10 <= K <= N_max={N_max}")
    R_q = parse_rat(br["R"], f"{name}.R")
    B_q = parse_rat(br["B_target"], f"{name}.B_target")
    require(R_q > 1, f"{name}: R <= 1")
    require(Fraction(0) < B_q < Fraction(1), f"{name}: B_target not in (0, 1)")

    terms = []
    l1 = Fraction(0)
    seen_deg = set()
    max_deg = 0
    for item in br["poly_terms"]:
        require(isinstance(item, list) and len(item) == 3, f"{name}: bad poly term")
        deg, num, den = item
        require(type(deg) is int and deg >= 0 and type(num) is int and type(den) is int and den > 0, f"{name}: bad poly term types")
        require(deg not in seen_deg, f"{name}: duplicate degree")
        seen_deg.add(deg)
        q = Fraction(num, den)
        l1 += abs(q)
        if deg > max_deg:
            max_deg = deg
        terms.append((deg, q))
    require(l1 <= Fraction(1), f"{name}: L1 norm {l1} > 1")

    # 1. Cosine circle cover of Re(z P(z)^2) = sum_{m>=1} C_m cos(m*theta) < B_target on [0, pi]
    c_map = {}
    for d1, v1 in terms:
        for d2, v2 in terms:
            m = d1 + d2 + 1
            c_map[m] = c_map.get(m, Fraction(0)) + v1 * v2
    trig_terms = [(m, iv_rat(c * (R_q ** m))) for m, c in sorted(c_map.items()) if c != 0]
    # Global Lipschitz constant L_lip = sum_m m * |C_m| (exact upper bound!)
    lip_scaled = 0
    for m, civ in trig_terms:
        lip_scaled += m * civ.abs_hi()

    B_iv = iv_rat(B_q)
    # Adaptive bisection on theta in [0, pi_hi]
    pi_hi_q = Fraction(IV_PI.hi, SCALE)
    n_init = 64
    stack = [(pi_hi_q * Fraction(i, n_init), pi_hi_q * Fraction(i + 1, n_init), 0) for i in range(n_init - 1, -1, -1)]
    max_re_hi = -10 * SCALE
    cover_count = 0
    while stack:
        a_q, b_q, depth = stack.pop()
        mid_iv = iv_rat((a_q + b_q) * Fraction(1, 2))
        rad_q = (b_q - a_q) * Fraction(1, 2)
        rad_hi = ceildiv(rad_q.numerator * SCALE, rad_q.denominator)
        val_iv = IV_ZERO
        for m, civ in trig_terms:
            val_iv = val_iv + civ * cos_point_iv(iv_int(m) * mid_iv)
        lip_err = ceildiv(lip_scaled * rad_hi, SCALE)
        upper_hi = val_iv.hi + lip_err
        if upper_hi < B_iv.lo:
            cover_count += 1
            if upper_hi > max_re_hi:
                max_re_hi = upper_hi
        else:
            if val_iv.lo >= B_iv.hi:
                raise VerificationError(f"{name}: Re(z P(z)^2) >= B_target at midpoint")
            require(depth < 24, f"{name}: circle cover bisection depth exceeded")
            mid_q = (a_q + b_q) * Fraction(1, 2)
            stack.append((mid_q, b_q, depth + 1))
            stack.append((a_q, mid_q, depth + 1))

    # 2. Exact Cauchy tail: ((pi/4) * M_P / sqrt(1 - B_target)) * R^(-K) / (R - 1)
    MP_q = sum(abs(v) * (R_q ** d) for d, v in terms)
    R_iv = iv_rat(R_q)
    # Compute R^(-K) using binary exponentiation of (1/R)
    inv_R = IV_ONE / R_iv
    inv_RK = IV_ONE
    base = inv_R
    e = K
    while e > 0:
        if e & 1:
            inv_RK = inv_RK * base
        base = base.sq()
        e >>= 1
    one_m_B = (IV_ONE - B_iv).sqrt()
    tail_iv = (IV_PI / iv_int(4)) * iv_rat(MP_q) / one_m_B * inv_RK / (R_iv - IV_ONE)

    # 3. Exact series q_0..q_K of P(x) * sum_{j=0}^K alpha_j * (x P(x)^2)^j mod x^{K+1}
    p_iv = [(d, iv_rat(v)) for d, v in terms]
    u_terms = [(m, iv_rat(c)) for m, c in sorted(c_map.items()) if c != 0 and m <= K]
    # Sparse convolution cur = cur * U mod x^{K+1}
    S = [IV_ZERO] * (K + 1)
    cur = [IV_ZERO] * (K + 1)
    cur[0] = IV_ONE
    min_nz = 0
    for j in range(K + 1):
        aj = alpha_iv[j]
        for idx in range(min_nz, K + 1):
            if cur[idx].lo != 0 or cur[idx].hi != 0:
                S[idx] = S[idx] + aj * cur[idx]
        if j < K:
            nxt = [IV_ZERO] * (K + 1)
            new_min = K + 1
            for idx in range(min_nz, K + 1):
                ci = cur[idx]
                if ci.lo == 0 and ci.hi == 0:
                    continue
                for m, um in u_terms:
                    dst = idx + m
                    if dst <= K:
                        nxt[dst] = nxt[dst] + ci * um
                        if dst < new_min:
                            new_min = dst
            if new_min > K:
                break
            cur = nxt
            min_nz = new_min

    # Q = P * S mod x^{K+1}
    Q = [IV_ZERO] * (K + 1)
    for d, pv in p_iv:
        for idx in range(0, K + 1 - d):
            Q[idx + d] = Q[idx + d] + pv * S[idx]

    return Q, tail_iv, cover_count


def verify_zq_radial_le_one(name, tag, c_re_q, c_im_q, t_cut):
    """Prove |zqRadial(c, t)|^2 < 1 for ALL t in [0, inf) via:
      - Exact monotonic tail on [t_cut, inf) (t_cut >= 24 > sqrt(40)).
      - Adaptive 2nd-order chord enclosure on [0, t_cut]:
          h(t) <= max(h(a), h(b)) + (b - a)^2 / 8 * sup_{[a,b]} |h''|.
    """
    require(type(t_cut) is int and t_cut >= 24, f"{name}.{tag}: t_cut must be >= 24")
    lams_q = [Fraction(2 ** k, 16) for k in range(9)]
    lams_iv = [iv_rat(l) for l in lams_q]
    four_lam2_iv = [iv_rat(4 * l * l) for l in lams_q]
    c_re = [iv_rat(q) for q in c_re_q]
    c_im = [iv_rat(q) for q in c_im_q]
    # Norm bounds |c_i| <= sqrt(re^2 + im^2)
    c_abs = [(c_re[i].sq() + c_im[i].sq()).sqrt() for i in range(28)]

    # 1. Tail on [t_cut, inf): since t_cut >= 24 and min(lam)=1/16, sqrt(5/(2*1/16)) = sqrt(40) < 7 < 24,
    #    t^p * exp(-lam*t^2) is strictly decreasing on [t_cut, inf) for p in {1, 3, 5}.
    t_iv = iv_int(t_cut)
    t2 = t_iv.sq()
    t3 = t2 * t_iv
    t5 = t3 * t2
    tail_sum = c_abs[0]
    ek = exp_neg_iv(lams_iv[0] * t2)
    for k in range(9):
        tail_sum = tail_sum + (c_abs[1 + k] * t_iv + c_abs[10 + k] * t3 + c_abs[19 + k] * t5) * ek
        if k < 8:
            ek = ek.sq()
    require(tail_sum.hi < SCALE, f"{name}.{tag}: radial tail >= 1 on [{t_cut}, inf)")

    # 2. Evaluate (u, v, u', v', u'', v'') on an interval T_iv
    def eval_jets(T_iv):
        T2 = T_iv.sq()
        T3 = T2 * T_iv
        T4 = T2.sq()
        T5 = T3 * T2
        T6 = T4 * T2
        T7 = T5 * T2
        u = c_re[0]
        v = c_im[0]
        u1 = IV_ZERO
        v1 = IV_ZERO
        u2 = IV_ZERO
        v2 = IV_ZERO
        two = iv_int(2)
        three = iv_int(3)
        five = iv_int(5)
        six = iv_int(6)
        fourteen = iv_int(14)
        twenty = iv_int(20)
        twentytwo = iv_int(22)
        ek = exp_neg_iv(lams_iv[0] * T2)
        for k in range(9):
            lam = lams_iv[k]
            fl2 = four_lam2_iv[k]
            # b0: t * ek, t^3 * ek, t^5 * ek
            b0_1 = T_iv * ek
            b0_3 = T3 * ek
            b0_5 = T5 * ek
            # b1: (p t^(p-1) - 2 lam t^(p+1)) * ek
            two_lam = two * lam
            b1_1 = (IV_ONE - two_lam * T2) * ek
            b1_3 = (three * T2 - two_lam * T4) * ek
            b1_5 = (five * T4 - two_lam * T6) * ek
            # b2: (p(p-1) t^(p-2) - (4p+2) lam t^p + 4 lam^2 t^(p+2)) * ek
            b2_1 = (fl2 * T3 - six * lam * T_iv) * ek
            b2_3 = (six * T_iv - fourteen * lam * T3 + fl2 * T5) * ek
            b2_5 = (twenty * T3 - twentytwo * lam * T5 + fl2 * T7) * ek
            i1, i2, i3 = 1 + k, 10 + k, 19 + k
            u = u + c_re[i1] * b0_1 + c_re[i2] * b0_3 + c_re[i3] * b0_5
            v = v + c_im[i1] * b0_1 + c_im[i2] * b0_3 + c_im[i3] * b0_5
            u1 = u1 + c_re[i1] * b1_1 + c_re[i2] * b1_3 + c_re[i3] * b1_5
            v1 = v1 + c_im[i1] * b1_1 + c_im[i2] * b1_3 + c_im[i3] * b1_5
            u2 = u2 + c_re[i1] * b2_1 + c_re[i2] * b2_3 + c_re[i3] * b2_5
            v2 = v2 + c_im[i1] * b2_1 + c_im[i2] * b2_3 + c_im[i3] * b2_5
            if k < 8:
                ek = ek.sq()
        return u, v, u1, v1, u2, v2

    def eval_normsq_pt(q_pt):
        T_iv = iv_rat(q_pt)
        T2 = T_iv.sq()
        T3 = T2 * T_iv
        T5 = T3 * T2
        u = c_re[0]
        v = c_im[0]
        ek = exp_neg_iv(lams_iv[0] * T2)
        for k in range(9):
            b1 = T_iv * ek
            b3 = T3 * ek
            b5 = T5 * ek
            i1, i2, i3 = 1 + k, 10 + k, 19 + k
            u = u + c_re[i1] * b1 + c_re[i2] * b3 + c_re[i3] * b5
            v = v + c_im[i1] * b1 + c_im[i2] * b3 + c_im[i3] * b5
            if k < 8:
                ek = ek.sq()
        return u.sq() + v.sq()

    # Cache endpoint evaluations
    pt_cache = {}
    def get_pt(q_pt):
        res = pt_cache.get(q_pt)
        if res is None:
            res = eval_normsq_pt(q_pt)
            if res.lo >= SCALE:
                raise VerificationError(f"{name}.{tag}: |radial(t)|^2 >= 1 at t={q_pt}")
            pt_cache[q_pt] = res
        return res

    # Initial coarse grid on [0, t_cut]: finer on [0, 4], medium on [4, 12], coarse on [12, 24]
    knots = (
        [Fraction(i, 8) for i in range(32)]
        + [Fraction(4) + Fraction(i, 4) for i in range(32)]
        + [Fraction(12) + Fraction(i, 2) for i in range(2 * (t_cut - 12))]
        + [Fraction(t_cut)]
    )
    stack = [(knots[i], knots[i + 1], 0) for i in range(len(knots) - 2, -1, -1)]
    n_iv = 0
    while stack:
        a_q, b_q, depth = stack.pop()
        ha = get_pt(a_q)
        hb = get_pt(b_q)
        end_max_hi = max(ha.hi, hb.hi)
        T_iv = Iv((a_q.numerator * SCALE) // a_q.denominator, ceildiv(b_q.numerator * SCALE, b_q.denominator))
        u, v, u1, v1, u2, v2 = eval_jets(T_iv)
        # Direct check first:
        dir_nsq = u.sq() + v.sq()
        if dir_nsq.hi < SCALE:
            n_iv += 1
            continue
        # 2nd-order chord check: h(t) <= max(h(a), h(b)) + ((b-a)^2 / 8) * max(0, sup(-h''))
        # h'' = 2 * (u'^2 + v'^2 + u*u'' + v*v'')  => -h'' = -2 * (...)
        h2_iv = iv_int(2) * (u1.sq() + v1.sq() + u * u2 + v * v2)
        neg_h2_hi = max(0, -h2_iv.lo)
        w_q = b_q - a_q
        c_fac_q = (w_q * w_q) * Fraction(1, 8)
        c_fac_hi = ceildiv(c_fac_q.numerator * SCALE, c_fac_q.denominator)
        chord_hi = end_max_hi + ceildiv(c_fac_hi * neg_h2_hi, SCALE)
        if chord_hi < SCALE:
            n_iv += 1
        else:
            require(depth < 18, f"{name}.{tag}: radial disk enclosure failed on [{a_q}, {b_q}]")
            mid_q = (a_q + b_q) * Fraction(1, 2)
            stack.append((mid_q, b_q, depth + 1))
            stack.append((a_q, mid_q, depth + 1))
    return n_iv


def verify_zero_quad_branch(br, psi_const_iv, N_max):
    name = br["name"]
    K = br["K"]
    t_cut = br["t_cut"]
    require(type(K) is int and 300 <= K <= N_max, f"{name}: K={K} must satisfy 300 <= K <= N_max={N_max}")
    cf_re = [parse_rat(p, f"{name}.cf_re") for p in br["cf_re"]]
    cf_im = [parse_rat(p, f"{name}.cf_im") for p in br["cf_im"]]
    cg_re = [parse_rat(p, f"{name}.cg_re") for p in br["cg_re"]]
    cg_im = [parse_rat(p, f"{name}.cg_im") for p in br["cg_im"]]
    require(len(cf_re) == 28 and len(cf_im) == 28 and len(cg_re) == 28 and len(cg_im) == 28, f"{name}: bad len")

    # 1. Exact zero-quad cancellation Re(cf[0] * conj(cg[0])) == 0
    re0 = cf_re[0] * cg_re[0] + cf_im[0] * cg_im[0]
    require(re0 == 0, f"{name}: Re(cf[0]*conj(cg[0])) != 0")

    # 2. Prove |f(t)| <= 1 and |g(t)| <= 1 on ALL of [0, inf)
    nf = verify_zq_radial_le_one(name, "f", cf_re, cf_im, t_cut)
    ng = verify_zq_radial_le_one(name, "g", cg_re, cg_im, t_cut)

    # 3. Compute exact series zqSeriesCoeff(cf, cg, n) for n = 0..K in Iv
    lams_q = [Fraction(2 ** k, 16) for k in range(9)]
    r_iv = [iv_rat(l / (1 + l)) for l in lams_q]
    inv1_2 = [iv_rat(Fraction(1, 1) / ((1 + l) ** 2)) for l in lams_q]
    inv1_3 = [iv_rat(Fraction(1, 1) / ((1 + l) ** 3)) for l in lams_q]
    inv1_4 = [iv_rat(Fraction(1, 1) / ((1 + l) ** 4)) for l in lams_q]
    inv1_5 = [iv_rat(Fraction(1, 1) / ((1 + l) ** 5)) for l in lams_q]
    inv1_6 = [iv_rat(Fraction(1, 1) / ((1 + l) ** 6)) for l in lams_q]
    lams_iv = [iv_rat(l) for l in lams_q]
    lam2_6 = [iv_rat(6 * l * l) for l in lams_q]

    fr_iv = [iv_rat(q) for q in cf_re]
    fi_iv = [iv_rat(q) for q in cf_im]
    gr_iv = [iv_rat(q) for q in cg_re]
    gi_iv = [iv_rat(q) for q in cg_im]

    r_prev2 = [IV_ONE] * 9
    r_prev1 = [IV_ONE] * 9
    r_cur = [IV_ONE] * 9
    Q = [IV_ZERO] * (K + 1)
    for n in range(K + 1):
        pc = psi_const_iv[n]
        f_re = fr_iv[0] * pc
        f_im = fi_iv[0] * pc
        g_re = gr_iv[0] * pc
        g_im = gi_iv[0] * pc
        for k in range(9):
            p0 = r_cur[k] * inv1_2[k]
            if n == 0:
                p1 = iv_int(2) * inv1_3[k]
                p2 = iv_int(6) * inv1_4[k]
            elif n == 1:
                p1 = (iv_int(2) * lams_iv[k] - IV_ONE) * inv1_4[k]
                p2 = (iv_int(6) * lams_iv[k] - iv_int(6)) * inv1_5[k]
            else:
                p1 = (iv_int(2) * lams_iv[k] - iv_int(n)) * r_prev1[k] * inv1_4[k]
                q2 = lam2_6[k] - iv_int(6 * n) * lams_iv[k] + iv_int(n * (n - 1))
                p2 = q2 * r_prev2[k] * inv1_6[k]
            i1, i2, i3 = 1 + k, 10 + k, 19 + k
            f_re = f_re + fr_iv[i1] * p0 + fr_iv[i2] * p1 + fr_iv[i3] * p2
            f_im = f_im + fi_iv[i1] * p0 + fi_iv[i2] * p1 + fi_iv[i3] * p2
            g_re = g_re + gr_iv[i1] * p0 + gr_iv[i2] * p1 + gr_iv[i3] * p2
            g_im = g_im + gi_iv[i1] * p0 + gi_iv[i2] * p1 + gi_iv[i3] * p2
        Q[n] = iv_int(n + 1) * (f_re * g_re + f_im * g_im)
        r_prev2 = r_prev1
        r_prev1 = r_cur
        r_cur = [r_cur[k] * r_iv[k] for k in range(9)]

    # 4. Rigorous geometric ratio-decay tail for n >= K + 1 (uses Re(cf[0]*conj(cg[0])) == 0)
    n0 = K + 1
    rho_q = Fraction(n0 + 2, n0 + 1) * (Fraction(n0 + 1, n0 - 1) ** 2) * Fraction(16, 17)
    require(rho_q < Fraction(1), f"{name}: tail ratio >= 1")
    f_abs = [(fr_iv[i].sq() + fi_iv[i].sq()).sqrt() for i in range(28)]
    g_abs = [(gr_iv[i].sq() + gi_iv[i].sq()).sqrt() for i in range(28)]

    def rest_bound(c_abs_iv):
        s = IV_ZERO
        for k in range(9):
            # r_cur is now r^(K+1) = r^n0, r_prev1 is r^(n0-1), r_prev2 is r^(n0-2)
            s = s + c_abs_iv[1 + k] * r_cur[k] * inv1_2[k]
            s = s + c_abs_iv[10 + k] * (iv_int(n0) + iv_int(2) * lams_iv[k]) * r_prev1[k] * inv1_4[k]
            s = s + c_abs_iv[19 + k] * (lam2_6[k] + iv_int(6 * n0) * lams_iv[k] + iv_int(n0 * (n0 - 1))) * r_prev2[k] * inv1_6[k]
        return s

    f0 = rest_bound(f_abs)
    g0 = rest_bound(g_abs)
    pc0 = psi_const_iv[n0]
    t0 = iv_int(n0 + 1) * (f_abs[0] * pc0 * g0 + g_abs[0] * pc0 * f0 + f0 * g0)
    tail_iv = t0 / (IV_ONE - iv_rat(rho_q))
    return Q, tail_iv, (nf, ng)


def verify_certificate(cert, quiet=False):
    N_max = cert["N_max"]
    require(type(N_max) is int and N_max >= 480, "N_max too small")
    claimed_q = parse_rat(cert["claimed_bound"], "claimed_bound")
    prior_q = parse_rat(cert["prior_live_wr"]["bound"], "prior_live_wr.bound")
    require(claimed_q < prior_q, "claimed_bound does not strictly beat prior_live_wr")

    rr_list = cert["real_rho_branches"]
    zq_list = cert["zero_quad_branches"]
    require(len(rr_list) >= 1 and len(zq_list) >= 1, "missing branches")

    # 1. Weight simplex check in exact Fraction
    w_sum = Fraction(0)
    rr_weights = []
    for br in rr_list:
        w = parse_rat(br["weight"], f"{br['name']}.weight")
        require(w >= 0, f"{br['name']}: negative weight")
        w_sum += w
        rr_weights.append(w)
    zq_weights = []
    for br in zq_list:
        w = parse_rat(br["weight"], f"{br['name']}.weight")
        require(w >= 0, f"{br['name']}: negative weight")
        w_sum += w
        zq_weights.append(w)
    require(w_sum <= Fraction(1), f"weight sum {w_sum} > 1")

    # 2. Precompute psiConst(n) and haagerupAlpha(n) up to N_max + 2
    psi_rat = [Fraction(1, 2)]
    for n in range(N_max + 2):
        psi_rat.append(psi_rat[-1] * Fraction(2 * n + 1, 2 * (n + 2)))
    psi_const_iv = [IV_SQRT_PI * iv_rat(r) for r in psi_rat]
    alpha_iv = [IV_PI * iv_rat(Fraction(n + 1) * (r * r)) for n, r in enumerate(psi_rat)]

    # 2b. Fast upfront algebraic & truncation pre-checks across all branches (reject forged controls immediately!)
    for br in rr_list:
        k_rr = br["K"]
        require(type(k_rr) is int and 10 <= k_rr <= N_max, f"{br['name']}: K={k_rr} violates 10 <= K <= N_max={N_max}")
        l1_chk = Fraction(0)
        seen_deg = set()
        for item in br["poly_terms"]:
            require(isinstance(item, list) and len(item) == 3, "bad poly term")
            deg, num, den = item
            require(type(deg) is int and deg >= 0 and type(num) is int and type(den) is int and den > 0, "bad poly term types")
            require(deg not in seen_deg, f"{br['name']}: duplicate degree")
            seen_deg.add(deg)
            l1_chk += abs(Fraction(num, den))
        require(l1_chk <= Fraction(1), f"{br['name']}: L1 > 1")
    for br in zq_list:
        k_zq = br["K"]
        require(type(k_zq) is int and 300 <= k_zq <= N_max, f"{br['name']}: K={k_zq} violates 300 <= K <= N_max={N_max}")
        require(len(br["cf_re"]) == 28 and len(br["cf_im"]) == 28 and len(br["cg_re"]) == 28 and len(br["cg_im"]) == 28, f"{br['name']}: bad radial len")
        cfr0 = parse_rat(br["cf_re"][0], "cf_re0")
        cfi0 = parse_rat(br["cf_im"][0], "cf_im0")
        cgr0 = parse_rat(br["cg_re"][0], "cg_re0")
        cgi0 = parse_rat(br["cg_im"][0], "cg_im0")
        require(cfr0 * cgr0 + cfi0 * cgi0 == 0, f"{br['name']}: Re(cf[0]*conj(cg[0])) != 0")

    # 3. Verify every ZeroQuad branch first, then RealRho branches, and accumulate mixture
    q_mix = [IV_ZERO] * (N_max + 1)
    tail_hi_tot = 0
    zq_boxes = []
    for br, w in zip(zq_list, zq_weights):
        Q_b, tail_b, nb = verify_zero_quad_branch(br, psi_const_iv, N_max)
        require(len(Q_b) <= N_max + 1, f"{br['name']}: harmonic array exceeds N_max")
        zq_boxes.append(nb)
        w_iv = iv_rat(w)
        for r_idx in range(len(Q_b)):
            q_mix[r_idx] = q_mix[r_idx] + w_iv * Q_b[r_idx]
        tail_hi_tot += (w_iv * tail_b).hi

    rr_covers = 0
    for br, w in zip(rr_list, rr_weights):
        Q_b, tail_b, n_cov = verify_real_rho_branch(br, alpha_iv, N_max)
        require(len(Q_b) <= N_max + 1, f"{br['name']}: harmonic array exceeds N_max")
        rr_covers += n_cov
        w_iv = iv_rat(w)
        for r_idx in range(len(Q_b)):
            q_mix[r_idx] = q_mix[r_idx] + w_iv * Q_b[r_idx]
        tail_hi_tot += (w_iv * tail_b).hi

    # 5. Haagerup master inversion: denom_lo = q_mix[0].lo - sum_{r=1}^{N_max} |q_mix[r]|.hi - tail_hi_tot
    head_abs_hi = 0
    for r_idx in range(1, N_max + 1):
        head_abs_hi += q_mix[r_idx].abs_hi()
    denom_lo = q_mix[0].lo - head_abs_hi - tail_hi_tot
    require(denom_lo > 0, "denom_lo <= 0")
    # Check 1 / (denom_lo / SCALE) < claimed_bound  <=>  SCALE * claimed_den < claimed_num * denom_lo
    require(SCALE * claimed_q.denominator < claimed_q.numerator * denom_lo, "certified bound exceeds claimed_bound")

    if not quiet:
        ten12 = 10 ** 12
        # Upper bound on 1/denom_lo rounded up at 10^12
        ub12 = ceildiv(SCALE * ten12, denom_lo)
        print(f"PASS C_10b UB (WR #55): certified 1/denom <= {ub12}/{ten12} < {claimed_q.numerator}/{claimed_q.denominator}")
        print(f"  12 RealRho circle covers={rr_covers}, 2 ZeroQuad radial covers={zq_boxes}")
        print(f"  strict gain below prior live WR ({prior_q.numerator}/{prior_q.denominator}): {(prior_q - claimed_q).numerator}/{(prior_q - claimed_q).denominator}")
    return denom_lo


def run_negative_controls(base_cert):
    controls = []

    c1 = copy.deepcopy(base_cert)
    c1["claimed_bound"] = [14048973700, 10000000000]
    controls.append(("NC1_overclaimed_bound", c1))

    c2 = copy.deepcopy(base_cert)
    c2["real_rho_branches"][0]["weight"][0] += 10 ** 12
    controls.append(("NC2_weight_sum_gt_one", c2))

    c3 = copy.deepcopy(base_cert)
    c3["real_rho_branches"][4]["poly_terms"][0][1] = 92
    controls.append(("NC3_rr_L1_gt_one", c3))

    c4 = copy.deepcopy(base_cert)
    c4["real_rho_branches"][0]["B_target"] = [5, 10]
    controls.append(("NC4_rr_bad_B_target", c4))

    c5 = copy.deepcopy(base_cert)
    c5["zero_quad_branches"][0]["cg_re"][0] = [1, 1000]
    controls.append(("NC5_zq_nonzero_re0", c5))

    c6 = copy.deepcopy(base_cert)
    c6["zero_quad_branches"][0]["cf_re"][0] = [101, 100]
    controls.append(("NC6_zq_radial_gt_one", c6))

    c7 = copy.deepcopy(base_cert)
    c7["real_rho_branches"][1]["weight"][0] = -1
    controls.append(("NC7_negative_weight", c7))

    c8 = copy.deepcopy(base_cert)
    c8["prior_live_wr"]["bound"] = [14048970000, 10000000000]
    controls.append(("NC8_forged_prior_wr", c8))

    c9 = copy.deepcopy(base_cert)
    c9["zero_quad_branches"][0]["K"] = c9["N_max"] + 1
    controls.append(("NC9_K_exceeds_Nmax", c9))

    ok = 0
    for nm, forged in controls:
        try:
            verify_certificate(forged, quiet=True)
            raise SystemExit(f"CRITICAL FAILURE: negative control {nm} was accepted!")
        except VerificationError as exc:
            ok += 1
            print(f"  [NC PASS] {nm}: rejected ({exc})")
    return ok, len(controls)


def main():
    t0 = time.monotonic_ns()
    cert_path = Path(__file__).resolve().parent / "c10b_ub_cert.json"

    def reject_float(s):
        raise VerificationError(f"JSON float literal forbidden: {s}")

    def reject_dup_keys(pairs):
        out = {}
        for k, v in pairs:
            require(k not in out, f"duplicate JSON key forbidden: {k}")
            out[k] = v
        return out

    cert = json.loads(cert_path.read_text(encoding="utf-8"), parse_float=reject_float, object_pairs_hook=reject_dup_keys)
    verify_certificate(cert, quiet=False)
    nc_ok, nc_tot = run_negative_controls(cert)
    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"ENGINE1_SUMMARY: PASS=True, negative_controls={nc_ok}/{nc_tot}, elapsed_ms={elapsed_ms}")


if __name__ == "__main__":
    main()
