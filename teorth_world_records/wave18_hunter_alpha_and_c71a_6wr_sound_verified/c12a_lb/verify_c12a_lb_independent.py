#!/usr/bin/env python3
"""
100% Pure-Stdlib Zero-Float Outward-Rounded Independent Verifier for
C_12a Lower Bound (Beardwood-Halton-Hammersley Euclidean TSP Constant beta_2).

ZERO floating-point arithmetic anywhere (enforced by built-in AST audit).
ZERO ast.Assert statements (safe under both `python` and `python -O`).
ZERO hardcoded drive paths.
Uses exact fixed-point integer arithmetic at scale S = 2^80 with strict outward
rounding throughout (every lower bound rounds strictly DOWN, every upper bound
rounds strictly UP).

Upstream inputs explicitly declared in certificate:
  - [KC2026] B_5 >= 66562728386664149 / 10^17 for IEEE-754 double kappa = 0.54,
    a = 0.08 (verified over the full conservative box kappa in [0.53999, 0.54001],
    a in [0.07999, 0.08001]).
  - [Gu2026] Sections 1-2 & 3.1 exact closed 4-point group surplus identity (1)-(8).

New analytic strengthenings certified here:
  1. Zero-wrapping radial stratification on (r3, r4) in [0,1]^2 for Class 2 and
     (t1, t2, r4) on the canonical simplex 0 <= t1 <= t2 <= pi - t1 - t2 for Class 3,
     via exact positive hypergeometric series M(r) = sum_{k>=0} c_k^2 r^{2k}.
  2. Exact per-stratum improved perimeter bounds: Class 2 E[P | r3, r4] >=
     1 + M(r3) + M(r4) + max(M(r3), M(r4)), and Class 3 circular-segment excess
     perimeter lower bound sum_{k=1}^3 E_seg_lb(t_k, r4).
  3. Exact per-stratum closed-region area upper bounds C_0^+ via 3-disk polar
     envelope B((1,0),2) U B((-1,0),2) U B(0, 1+2*rmax) (Class 2) and 4-disk
     polar sector envelope (Class 3).
  4. Exact per-stratum continuous threshold shift M_req(r) = max((kappa*m_max - a/r)/lam, n_max)
     across all r in (0, r_max] with exact C subset U_0 containment floor M_floor,
     shifting M_eff inside u_v and applying Jensen directly to deterministic d_ext.
  5. Convexity-certified midpoint v-integration (verifying alpha_0*(c_k - C0)*(2*alpha_0*b_k^2 - 1) >= 1)
     combined with outward-rounded lookup-table incomplete gamma I_{5/2}, I_{7/2}.
"""

import ast
import copy
import fractions
import hashlib
import json
import pathlib
import sys
import time

# Fixed-point binary scale S = 2^80 (~1.2089e24, > 24 decimal digits)
BITS = 80
ONE = 1 << BITS
MASK = ONE - 1


def fail(msg):
    raise ValueError(msg)


def div_dn(a, b):
    if b <= 0:
        fail("Non-positive denominator in div_dn")
    return a // b


def div_up(a, b):
    if b <= 0:
        fail("Non-positive denominator in div_up")
    return (a + b - 1) // b


def mul_dn(a, b):
    return (a * b) >> BITS


def mul_up(a, b):
    return (a * b + MASK) >> BITS


def fdiv_dn(a, b):
    if b <= 0:
        fail("Non-positive denominator in fdiv_dn")
    return (a << BITS) // b


def fdiv_up(a, b):
    if b <= 0:
        fail("Non-positive denominator in fdiv_up")
    return ((a << BITS) + b - 1) // b


def isqrt_dn(n):
    if n < 0:
        fail("Negative argument to isqrt_dn")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def isqrt_up(n):
    if n < 0:
        fail("Negative argument to isqrt_up")
    r = isqrt_dn(n)
    return r if r * r == n else r + 1


def sqrt_dn(x):
    if x < 0:
        fail("Negative argument to sqrt_dn")
    return isqrt_dn(x << BITS)


def sqrt_up(x):
    if x < 0:
        fail("Negative argument to sqrt_up")
    return isqrt_up(x << BITS)


def parse_frac(s):
    if isinstance(s, int) and not isinstance(s, bool):
        return fractions.Fraction(s, 1)
    if not isinstance(s, str):
        fail(f"Expected rational string or int, got {type(s).__name__}")
    return fractions.Fraction(s)


def frac_lo(fr):
    return (fr.numerator << BITS) // fr.denominator


def frac_up(fr):
    return ((fr.numerator << BITS) + fr.denominator - 1) // fr.denominator


def format_fixed(val, digits=12):
    neg = val < 0
    av = -val if neg else val
    ip = av >> BITS
    rem = av & MASK
    scale = 10 ** digits
    fp = (rem * scale) >> BITS
    sgn = "-" if neg else ""
    return f"{sgn}{ip}.{fp:0{digits}d}"


# ============================================================================
# Elementary transcendental outward-rounded bounds at scale 2^80 (ZERO floats!)
# ============================================================================
def compute_pi_bounds():
    """Machin's formula: pi = 16*atan(1/5) - 4*atan(1/239) in exact integer arithmetic."""
    ex = BITS + 20
    S = 1 << ex

    def atan_inv_bounds(m, n_pairs):
        # atan(1/m) = sum_{k=0}^{2*n_pairs-1} (-1)^k / ((2k+1) m^{2k+1}) + R
        # Alternating decreasing series: even-ended partial sum > true, odd-ended < true!
        # Let's compute 2*n_pairs terms (last term negative -> strict lower bound before adding next positive term)
        m2 = m * m
        # Exact Fraction or scaled int with outward rounding:
        lo = 0
        hi = 0
        p = m
        for k in range(2 * n_pairs):
            denom = (2 * k + 1) * p
            if k % 2 == 0:
                # Positive term: lo adds floor, hi adds ceil
                lo += S // denom
                hi += (S + denom - 1) // denom
            else:
                # Negative term: lo subtracts ceil, hi subtracts floor
                lo -= (S + denom - 1) // denom
                hi -= S // denom
            p *= m2
        # Remainder is positive and <= next term S / ((4*n_pairs + 1) * p)
        rem_denom = (4 * n_pairs + 1) * p
        hi += (S + rem_denom - 1) // rem_denom
        return lo, hi

    a5_lo, a5_hi = atan_inv_bounds(5, 28)
    a239_lo, a239_hi = atan_inv_bounds(239, 10)
    pi_lo_ex = 16 * a5_lo - 4 * a239_hi
    pi_hi_ex = 16 * a5_hi - 4 * a239_lo
    sh = ex - BITS
    pi_lo = pi_lo_ex >> sh
    pi_hi = (pi_hi_ex + ((1 << sh) - 1)) >> sh
    return pi_lo, pi_hi


PI_LO, PI_HI = compute_pi_bounds()
SQRT_PI_LO = sqrt_dn(PI_LO)
SQRT_PI_HI = sqrt_up(PI_HI)


def sin_cos_bounds(x_lo, x_hi):
    """
    Outward-rounded [sin_lo, sin_hi], [cos_lo, cos_hi] for 0 <= x_lo <= x_hi <= 2*pi + 1.
    Evaluates Taylor series at both endpoints and accounts for extrema on [x_lo, x_hi].
    """
    def eval_pt(x):
        # Exact alternating Taylor series at fixed point x >= 0 (x <= 7*ONE):
        # Stop at k = 28 (term (7^56)/56! < 10^-27 < 2^-88)
        ex = BITS + 24
        Se = 1 << ex
        xe = x << 24
        x2 = (xe * xe) >> ex  # slightly truncated, track error rigorously via exact Fraction-free interval!
        # Even cleaner: keep exact rational-like interval [t_lo, t_hi] at scale Se!
        x2_lo = (xe * xe) >> ex
        x2_hi = ((xe * xe) + Se - 1) >> ex
        # cos(x) = sum (-1)^k x^{2k} / (2k)!
        c_lo = Se
        c_hi = Se
        t_lo = Se
        t_hi = Se
        for k in range(1, 30):
            d = (2 * k - 1) * (2 * k)
            nt_lo = (t_lo * x2_lo) >> ex
            nt_hi = (t_hi * x2_hi + Se - 1) >> ex
            t_lo = nt_lo // d
            t_hi = (nt_hi + d - 1) // d
            if k % 2 == 1:
                c_lo -= t_hi
                c_hi -= t_lo
            else:
                c_lo += t_lo
                c_hi += t_hi
        # Remainder after k=29 (negative term, so true is >= c_lo and <= c_hi + next positive term):
        d_next = 59 * 60
        rem_c = (((t_hi * x2_hi + Se - 1) >> ex) + d_next - 1) // d_next
        c_hi += rem_c

        # sin(x) = sum (-1)^k x^{2k+1} / (2k+1)!
        s_lo = xe
        s_hi = xe
        t_lo = xe
        t_hi = xe
        for k in range(1, 30):
            d = (2 * k) * (2 * k + 1)
            nt_lo = (t_lo * x2_lo) >> ex
            nt_hi = (t_hi * x2_hi + Se - 1) >> ex
            t_lo = nt_lo // d
            t_hi = (nt_hi + d - 1) // d
            if k % 2 == 1:
                s_lo -= t_hi
                s_hi -= t_lo
            else:
                s_lo += t_lo
                s_hi += t_hi
        d_next_s = 60 * 61
        rem_s = (((t_hi * x2_hi + Se - 1) >> ex) + d_next_s - 1) // d_next_s
        s_hi += rem_s

        sh = 24
        m24 = (1 << sh) - 1
        return (
            max(-ONE, s_lo >> sh),
            min(ONE, (s_hi + m24) >> sh),
            max(-ONE, c_lo >> sh),
            min(ONE, (c_hi + m24) >> sh),
        )

    if x_lo == x_hi:
        return eval_pt(x_lo)
    s1_lo, s1_hi, c1_lo, c1_hi = eval_pt(x_lo)
    s2_lo, s2_hi, c2_lo, c2_hi = eval_pt(x_hi)
    s_lo = min(s1_lo, s2_lo)
    s_hi = max(s1_hi, s2_hi)
    c_lo = min(c1_lo, c2_lo)
    c_hi = max(c1_hi, c2_hi)
    # Check if critical points lie inside [x_lo, x_hi] (for sin: pi/2, 3pi/2; for cos: pi, 2pi)
    half_pi_lo = PI_LO >> 1
    half_pi_hi = (PI_HI + 1) >> 1
    if x_lo <= half_pi_hi and x_hi >= half_pi_lo:
        s_hi = ONE
    three_half_lo = (3 * PI_LO) >> 1
    three_half_hi = (3 * PI_HI + 1) >> 1
    if x_lo <= three_half_hi and x_hi >= three_half_lo:
        s_lo = -ONE
    if x_lo <= PI_HI and x_hi >= PI_LO:
        c_lo = -ONE
    if x_lo <= 2 * PI_HI and x_hi >= 2 * PI_LO:
        c_hi = ONE
    return s_lo, s_hi, c_lo, c_hi


def cos_pt_bounds(x):
    _, _, c_lo, c_hi = sin_cos_bounds(x, x)
    return c_lo, c_hi


def acos_lo(y_hi):
    """
    Certified LOWER bound on arccos(y) for 0 <= y <= y_hi <= ONE.
    Since cos is strictly decreasing on [0, pi/2], if cos_lo(phi) >= y_hi then phi <= arccos(y).
    """
    if y_hi >= ONE:
        return 0
    if y_hi <= 0:
        return PI_LO >> 1
    lo = 0
    hi = PI_LO >> 1
    for _ in range(72):
        mid = (lo + hi) >> 1
        c_lo, _ = cos_pt_bounds(mid)
        if c_lo >= y_hi:
            lo = mid
        else:
            hi = mid
    return lo


def exp_neg_bounds(x_lo, x_hi):
    """
    Outward-rounded [e_lo, e_hi] bounding exp(-x) for 0 <= x_lo <= x_hi.
    Uses scaling by 2^m so u = x / 2^m <= 1/4, alternating Taylor to degree 21,
    then m squarings with outward rounding.
    """
    def eval_neg(x):
        if x <= 0:
            return ONE, ONE
        m = 0
        while (x >> m) > (ONE >> 2):
            m += 1
        ex = BITS + 24
        Se = 1 << ex
        u_lo = (x << 24) >> m
        u_hi = ((x << 24) + (1 << m) - 1) >> m
        # exp(-u) = sum_{k=0}^{21} (-1)^k u^k / k! + R, 0 < R < u^{22}/22!
        s_lo = Se
        s_hi = Se
        t_lo = Se
        t_hi = Se
        for k in range(1, 22):
            nt_lo = (t_lo * u_lo) >> ex
            nt_hi = (t_hi * u_hi + Se - 1) >> ex
            t_lo = nt_lo // k
            t_hi = (nt_hi + k - 1) // k
            if k % 2 == 1:
                s_lo -= t_hi
                s_hi -= t_lo
            else:
                s_lo += t_lo
                s_hi += t_hi
        rem = (((t_hi * u_hi + Se - 1) >> ex) + 21) // 22
        s_hi += rem
        if s_lo < 0:
            s_lo = 0
        for _ in range(m):
            s_lo = (s_lo * s_lo) >> ex
            s_hi = (s_hi * s_hi + Se - 1) >> ex
        m24 = (1 << 24) - 1
        return s_lo >> 24, (s_hi + m24) >> 24

    # exp(-x) is decreasing in x: lo uses x_hi, hi uses x_lo!
    lo, _ = eval_neg(x_hi)
    _, hi = eval_neg(x_lo)
    return lo, hi


# ============================================================================
# Exact positive series M(r) = sum_{k>=0} c_k^2 r^{2k}
# ============================================================================
def build_M_coeffs(K):
    """Exact rational coefficients c_k^2 as Fraction list for k = 0..K+1."""
    c = fractions.Fraction(1, 1)
    c2 = [fractions.Fraction(1, 1)]
    for k in range(1, K + 2):
        c = c * fractions.Fraction(2 * k - 3, 2 * k) if k > 1 else fractions.Fraction(1, 2)
        c2.append(c * c)
    return c2


def M_series_bounds(r_lo, r_hi, c2_list, K):
    """
    Certified [M_lo, M_hi] for M(r) with r in [r_lo, r_hi] subset [0, 1].
    Since M(r) is strictly increasing in r:
      M(r) >= M(r_lo) >= sum_{k=0}^K c_k^2 r_lo^{2k}
      M(r) <= M(r_hi) <= min(sum_{k=0}^K c_k^2 r_hi^{2k} + c_{K+1}^2 r_hi^{2K+2}/(1-r_hi^2),
                             4/pi - sum_{k=1}^K c_k^2 (1 - r_hi^{2k}))
    """
    r2_lo = mul_dn(r_lo, r_lo)
    r2_hi = mul_up(r_hi, r_hi)
    if r2_hi > ONE:
        r2_hi = ONE

    # Lower bound at r_lo
    s_lo = ONE
    rp_lo = ONE
    for k in range(1, K + 1):
        rp_lo = mul_dn(rp_lo, r2_lo)
        ck = c2_list[k]
        s_lo += (ck.numerator * rp_lo) // ck.denominator

    # Upper bound 1 & 2 at r_hi
    s_hi = ONE
    s_diff_lo = 0
    rp_hi = ONE
    rp_hi_dn = ONE
    r2_hi_dn = mul_dn(r_hi, r_hi)
    for k in range(1, K + 1):
        rp_hi = mul_up(rp_hi, r2_hi)
        rp_hi_dn = mul_dn(rp_hi_dn, r2_hi_dn)
        ck = c2_list[k]
        s_hi += (ck.numerator * rp_hi + ck.denominator - 1) // ck.denominator
        if rp_hi < ONE:
            diff_lo = ONE - rp_hi
            s_diff_lo += (ck.numerator * diff_lo) // ck.denominator

    ub2 = fdiv_up(4 * ONE, PI_LO) - s_diff_lo
    if r2_hi < ONE:
        ck1 = c2_list[K + 1]
        rp_next = mul_up(rp_hi, r2_hi)
        num = ck1.numerator * rp_next
        den = ck1.denominator * (ONE - r2_hi)
        tail_hi = ((num << BITS) + den - 1) // den
        ub1 = s_hi + tail_hi
        m_hi = min(ub1, ub2)
    else:
        m_hi = ub2
    return s_lo, m_hi


# ============================================================================
# Incomplete gamma I_p(x) = int_0^x t^p e^{-t} dt for p = 5/2, 7/2
# Precomputed outward-rounded table on x in [0, X_MAX] with step 1/STEP_INV
# ============================================================================
def eval_I_half_exact(x_int, two_nu, K_series):
    """
    Exact outward-rounded [I_lo, I_hi] for I_{nu-1}(x) = int_0^x t^{nu-1} e^{-t} dt
    at fixed point x = x_int / ONE, where nu = two_nu / 2 (7/2 -> two_nu=7, 9/2 -> two_nu=9).
    Uses positive series:
      I_{nu-1}(x) = e^{-x} x^{nu} sum_{k=0}^inf 2^{k+1} x^k / prod_{j=0}^k (two_nu + 2*j)
    combined with Gamma(nu) - tail_ub for large x.
    """
    if x_int <= 0:
        return 0, 0
    e_lo, e_hi = exp_neg_bounds(x_int, x_int)
    sx_lo = sqrt_dn(x_int)
    sx_hi = sqrt_up(x_int)
    # x^{nu}: for two_nu=7 -> x^3 * sqrt(x); for two_nu=9 -> x^4 * sqrt(x)
    p_int = (two_nu - 1) >> 1  # 3 or 4
    xp_lo = ONE
    xp_hi = ONE
    for _ in range(p_int):
        xp_lo = mul_dn(xp_lo, x_int)
        xp_hi = mul_up(xp_hi, x_int)
    xnu_lo = mul_dn(xp_lo, sx_lo)
    xnu_hi = mul_up(xp_hi, sx_hi)

    # Positive series sum S(x) = sum_{k=0}^inf term_k, term_0 = 2 / two_nu
    # term_k = term_{k-1} * (2*x) / (two_nu + 2*k)
    # Use extra 24 guard bits so term accumulation has tiny error
    ex = BITS + 24
    Se = 1 << ex
    xe = x_int << 24
    t_lo = (2 * Se) // two_nu
    t_hi = (2 * Se + two_nu - 1) // two_nu
    sum_lo = t_lo
    sum_hi = t_hi
    for k in range(1, K_series + 1):
        d = two_nu + 2 * k
        t_lo = ((t_lo * 2 * xe) >> ex) // d
        t_hi = (((t_hi * 2 * xe + Se - 1) >> ex) + d - 1) // d
        sum_lo += t_lo
        sum_hi += t_hi
    # Tail ratio r = 2*x / (two_nu + 2*(K+1)); must be < 1!
    d_next = two_nu + 2 * (K_series + 1)
    # r_hi = 2*xe / (d_next * Se)
    if 2 * xe >= d_next * Se:
        fail(f"Gamma series K_series={K_series} too small for x={x_int/ONE}")
    # next term <= t_hi * (2*xe / (d_next * Se)), geometric sum <= next / (1 - r) = t_hi * 2*xe / (d_next*Se - 2*xe)
    rem_hi = (t_hi * 2 * xe + (d_next * Se - 2 * xe) - 1) // (d_next * Se - 2 * xe)
    sum_hi += rem_hi

    m24 = (1 << 24) - 1
    S_lo = sum_lo >> 24
    S_hi = (sum_hi + m24) >> 24

    I_lo = mul_dn(mul_dn(e_lo, xnu_lo), S_lo)
    I_hi = mul_up(mul_up(e_hi, xnu_hi), S_hi)

    # Also cap by exact Gamma(nu) and lower-bound by Gamma(nu) - tail_ub if x > nu - 1:
    # Gamma(7/2) = 15/8 * sqrt(pi), Gamma(9/2) = 105/16 * sqrt(pi)
    if two_nu == 7:
        g_lo = (15 * SQRT_PI_LO) >> 3
        g_hi = (15 * SQRT_PI_HI + 7) >> 3
    elif two_nu == 9:
        g_lo = (105 * SQRT_PI_LO) >> 4
        g_hi = (105 * SQRT_PI_HI + 15) >> 4
    else:
        fail("Unsupported two_nu")
    if I_hi > g_hi:
        I_hi = g_hi
    # Tail bound for x > nu - 1 (i.e. 2*x > (two_nu - 2)*ONE):
    nm1_fixed = ((two_nu - 2) * ONE) >> 1
    if x_int > nm1_fixed:
        # int_x^inf t^{nu-1} e^{-t} dt <= x^{nu-1} e^{-x} / (1 - (nu-1)/x) = x^nu e^{-x} / (x - (nu-1))
        tail_num = mul_up(xnu_hi, e_hi)
        tail_hi = fdiv_up(tail_num, x_int - nm1_fixed)
        if g_lo > tail_hi and g_lo - tail_hi > I_lo:
            I_lo = g_lo - tail_hi
    return I_lo, I_hi


class GammaTable:
    """
    Outward-rounded lookup table for I_{5/2}(x) and I_{7/2}(x) on x >= 0.
    Uses exact piecewise monotonicity of f_p(t) = t^p e^{-t} (increasing on [0, p],
    decreasing on [p, inf)): grid step h = 1/STEP_INV places p = 5/2 and 7/2
    EXACTLY on grid nodes (STEP_INV even)!
    """
    def __init__(self, x_max_int, step_inv, K_series):
        if step_inv % 2 != 0:
            fail("step_inv must be even so 5/2 and 7/2 are exact grid nodes")
        self.x_max_int = x_max_int
        self.step_inv = step_inv
        self.n_pts = x_max_int * step_inv
        self.K_series = K_series
        self.g7_lo = (15 * SQRT_PI_LO) >> 3
        self.g7_hi = (15 * SQRT_PI_HI + 7) >> 3
        self.g9_lo = (105 * SQRT_PI_LO) >> 4
        self.g9_hi = (105 * SQRT_PI_HI + 15) >> 4

        self.I7_lo = [0] * (self.n_pts + 1)
        self.I7_hi = [0] * (self.n_pts + 1)
        self.I9_lo = [0] * (self.n_pts + 1)
        self.I9_hi = [0] * (self.n_pts + 1)
        self.f7_lo = [0] * (self.n_pts + 1)
        self.f7_hi = [0] * (self.n_pts + 1)
        self.f9_lo = [0] * (self.n_pts + 1)
        self.f9_hi = [0] * (self.n_pts + 1)

        for m in range(self.n_pts + 1):
            x_lo = (m * ONE) // step_inv
            x_hi = (m * ONE + step_inv - 1) // step_inv
            # Evaluate at exact node x = m / step_inv (note x_lo <= x <= x_hi)
            # For I_p(m / step_inv), use monotone bounds: I_lo(x_lo) <= I(x) <= I_hi(x_hi)
            i7_l, _ = eval_I_half_exact(x_lo, 7, K_series)
            _, i7_h = eval_I_half_exact(x_hi, 7, K_series)
            i9_l, _ = eval_I_half_exact(x_lo, 9, K_series)
            _, i9_h = eval_I_half_exact(x_hi, 9, K_series)
            self.I7_lo[m] = i7_l
            self.I7_hi[m] = i7_h
            self.I9_lo[m] = i9_l
            self.I9_hi[m] = i9_h

            # Density f_p(x) = x^p e^{-x} for p = 5/2 and 7/2
            e_lo, e_hi = exp_neg_bounds(x_lo, x_hi)
            sx_lo = sqrt_dn(x_lo)
            sx_hi = sqrt_up(x_hi)
            x2_lo = mul_dn(x_lo, x_lo)
            x2_hi = mul_up(x_hi, x_hi)
            x52_lo = mul_dn(x2_lo, sx_lo)
            x52_hi = mul_up(x2_hi, sx_hi)
            x72_lo = mul_dn(x52_lo, x_lo)
            x72_hi = mul_up(x52_hi, x_hi)
            self.f7_lo[m] = mul_dn(x52_lo, e_lo)
            self.f7_hi[m] = mul_up(x52_hi, e_hi)
            self.f9_lo[m] = mul_dn(x72_lo, e_lo)
            self.f9_hi[m] = mul_up(x72_hi, e_hi)

    def lookup_lo_hi(self, x_lo, x_hi):
        """
        Return (I7_lo(x_lo), I7_hi(x_hi), I9_lo(x_lo), I9_hi(x_hi)).
        """
        si = self.step_inv
        n_pts = self.n_pts

        def get_lo(x, I_lo_arr, f_lo_arr, g_lo, two_nu):
            if x <= 0:
                return 0
            idx = (x * si) >> BITS
            if idx >= n_pts:
                # Use tail bound directly at x_max or x!
                # Since I_p is increasing, I_p(x) >= I_p(x_max) ALWAYS!
                return I_lo_arr[n_pts]
            x_node_hi = (idx * ONE + si - 1) // si
            dx_lo = x - x_node_hi if x > x_node_hi else 0
            # f_p is monotone on [idx, idx+1], so min on [idx, idx+1] >= min(f_lo[idx], f_lo[idx+1])
            fmin = f_lo_arr[idx] if f_lo_arr[idx] < f_lo_arr[idx + 1] else f_lo_arr[idx + 1]
            return I_lo_arr[idx] + mul_dn(dx_lo, fmin)

        def get_hi(x, I_hi_arr, f_hi_arr, g_hi):
            if x <= 0:
                return 0
            idx = (x * si) >> BITS
            if idx >= n_pts:
                return g_hi
            x_node_lo = (idx * ONE) // si
            dx_hi = x - x_node_lo if x > x_node_lo else 0
            fmax = f_hi_arr[idx] if f_hi_arr[idx] > f_hi_arr[idx + 1] else f_hi_arr[idx + 1]
            val = I_hi_arr[idx] + mul_up(dx_hi, fmax)
            return val if val < g_hi else g_hi

        return (
            get_lo(x_lo, self.I7_lo, self.f7_lo, self.g7_lo, 7),
            get_hi(x_hi, self.I7_hi, self.f7_hi, self.g7_hi),
            get_lo(x_lo, self.I9_lo, self.f9_lo, self.g9_lo, 9),
            get_hi(x_hi, self.I9_hi, self.f9_hi, self.g9_hi),
        )


# ============================================================================
# Exact Class 3 triangle integral weight and excess perimeter lower bound
# ============================================================================
def exact_int_sin_unit_tri_lo(a_num, b_num, c_num, den):
    """
    Certified LOWER bound on int_0^1 du int_0^{1-u} sin((a*u + b*w + c) * pi / den) dw
    where a_num, b_num, c_num are exact integers, den > 0.
    Uses exact closed-form antiderivative with outward rounding!
    """
    def scaled_pi(n):
        if n == 0:
            return 0, 0
        if n > 0:
            return (n * PI_LO) // den, (n * PI_HI + den - 1) // den
        m = -n
        return -((m * PI_HI + den - 1) // den), -((m * PI_LO) // den)

    def sc_signed(n):
        if n >= 0:
            lo, hi = scaled_pi(n)
            return sin_cos_bounds(lo, hi)
        else:
            lo, hi = scaled_pi(-n)
            sl, sh, cl, ch = sin_cos_bounds(lo, hi)
            return -sh, -sl, cl, ch

    def div_iv_lo(num_lo, num_hi, d_lo, d_hi):
        # d_lo and d_hi have the same non-zero sign
        if d_lo > 0:
            if num_lo >= 0:
                return fdiv_dn(num_lo, d_hi)
            else:
                return -fdiv_up(-num_lo, d_lo)
        elif d_hi < 0:
            # Flip signs: num / d = (-num) / (-d)
            if (-num_hi) >= 0:
                return fdiv_dn(-num_hi, -d_lo)
            else:
                return -fdiv_up(num_hi, -d_hi)
        fail("Zero-straddling denominator in div_iv_lo")

    def mul_iv_bounds(x_lo, x_hi, y_lo, y_hi):
        cands_dn = [
            mul_dn(x_lo, y_lo), mul_dn(x_lo, y_hi), mul_dn(x_hi, y_lo), mul_dn(x_hi, y_hi)
        ]
        cands_up = [
            mul_up(x_lo, y_lo), mul_up(x_lo, y_hi), mul_up(x_hi, y_lo), mul_up(x_hi, y_hi)
        ]
        return min(cands_dn), max(cands_up)

    if a_num == 0 and b_num == 0:
        sl, _, _, _ = sc_signed(c_num)
        return sl >> 1
    if b_num == 0:
        # cos(c)/a - (sin(a+c) - sin(c)) / a^2
        a_lo, a_hi = scaled_pi(a_num)
        s_c_lo, s_c_hi, c_c_lo, c_c_hi = sc_signed(c_num)
        s_ac_lo, s_ac_hi, _, _ = sc_signed(a_num + c_num)
        a2_lo, a2_hi = mul_iv_bounds(a_lo, a_hi, a_lo, a_hi)
        t1_lo = div_iv_lo(c_c_lo, c_c_hi, a_lo, a_hi)
        # -(sin(a+c)-sin(c))/a^2 = (sin(c) - sin(a+c))/a^2
        t2_lo = div_iv_lo(s_c_lo - s_ac_hi, s_c_hi - s_ac_lo, a2_lo, a2_hi)
        return t1_lo + t2_lo
    if a_num == 0:
        b_lo, b_hi = scaled_pi(b_num)
        s_c_lo, s_c_hi, c_c_lo, c_c_hi = sc_signed(c_num)
        s_bc_lo, s_bc_hi, _, _ = sc_signed(b_num + c_num)
        b2_lo, b2_hi = mul_iv_bounds(b_lo, b_hi, b_lo, b_hi)
        t1_lo = div_iv_lo(c_c_lo, c_c_hi, b_lo, b_hi)
        t2_lo = div_iv_lo(s_c_lo - s_bc_hi, s_c_hi - s_bc_lo, b2_lo, b2_hi)
        return t1_lo + t2_lo
    if a_num == b_num:
        # (sin(a+c) - sin(c))/a^2 - cos(a+c)/a
        a_lo, a_hi = scaled_pi(a_num)
        s_c_lo, s_c_hi, _, _ = sc_signed(c_num)
        s_ac_lo, s_ac_hi, c_ac_lo, c_ac_hi = sc_signed(a_num + c_num)
        a2_lo, a2_hi = mul_iv_bounds(a_lo, a_hi, a_lo, a_hi)
        t1_lo = div_iv_lo(s_ac_lo - s_c_hi, s_ac_hi - s_c_lo, a2_lo, a2_hi)
        t2_lo = div_iv_lo(-c_ac_hi, -c_ac_lo, a_lo, a_hi)
        return t1_lo + t2_lo
    # General: (sin(a+c) - sin(c))/(a*b) + (sin(b+c) - sin(a+c))/((a-b)*b)
    a_lo, a_hi = scaled_pi(a_num)
    b_lo, b_hi = scaled_pi(b_num)
    ab_lo, ab_hi = mul_iv_bounds(a_lo, a_hi, b_lo, b_hi)
    amb_lo, amb_hi = scaled_pi(a_num - b_num)
    d2_lo, d2_hi = mul_iv_bounds(amb_lo, amb_hi, b_lo, b_hi)
    s_c_lo, s_c_hi, _, _ = sc_signed(c_num)
    s_ac_lo, s_ac_hi, _, _ = sc_signed(a_num + c_num)
    s_bc_lo, s_bc_hi, _, _ = sc_signed(b_num + c_num)
    t1_lo = div_iv_lo(s_ac_lo - s_c_hi, s_ac_hi - s_c_lo, ab_lo, ab_hi)
    t2_lo = div_iv_lo(s_bc_lo - s_ac_hi, s_bc_hi - s_ac_lo, d2_lo, d2_hi)
    return t1_lo + t2_lo


def E_seg_lb_cell(t_lo_int, t_hi_int, den_t, r_lo, r_hi):
    """
    Certified LOWER bound on E_seg(t_k, r4) over t_k in [t_lo_int, t_hi_int]*pi/den_t
    and r4 in [r_lo, r_hi].
    Uses exact monotone numerator/denominator split:
      N(t_k, r4) >= N(t_hi, r_lo)
      D(t_k, r4) <= sqrt(r_hi^2 - 2*r_lo*sin(t_lo/2) + 1) + cos(t_lo/2)
    """
    # h_hi = sin(t_hi/2) upper bound
    th_hi_u = (t_hi_int * PI_HI + (2 * den_t) - 1) // (2 * den_t)
    th_hi_l = (t_hi_int * PI_LO) // (2 * den_t)
    _, h_hi, _, _ = sin_cos_bounds(th_hi_l, th_hi_u)
    if r_lo <= h_hi:
        return 0
    # N(t_hi, r_lo) = (0.5*r_lo^2 + h_hi^2)*acos(h_hi/r_lo) - 1.5*h_hi*sqrt(r_lo^2 - h_hi^2)
    # Check monotonicity of N in h_hi: dN/dh = -2*int_0^{phi_max} (r_lo*cos(phi) - h) dphi <= 0!
    # So replacing h by its upper bound h_hi is a valid LOWER bound on N!
    ratio_hi = fdiv_up(h_hi, r_lo)
    phi_lo = acos_lo(ratio_hi)
    r2_lo = mul_dn(r_lo, r_lo)
    h2_lo = mul_dn(h_hi, h_hi)
    h2_hi = mul_up(h_hi, h_hi)
    r2_lo_up = mul_up(r_lo, r_lo)
    diff_hi = r2_lo_up - h2_lo if r2_lo_up > h2_lo else 0
    sdiff_hi = sqrt_up(diff_hi)
    term1_lo = mul_dn((r2_lo >> 1) + h2_lo, phi_lo)
    term2_hi = (3 * mul_up(h_hi, sdiff_hi) + 1) >> 1
    num_lo = term1_lo - term2_hi
    if num_lo <= 0:
        return 0

    # Denominator upper bound D_hi:
    th_lo_l = (t_lo_int * PI_LO) // (2 * den_t)
    th_lo_u = (t_lo_int * PI_HI + (2 * den_t) - 1) // (2 * den_t)
    h_lo_l, _, _, c_lo_u = sin_cos_bounds(th_lo_l, th_lo_u)
    # r4^2 - 2*r4*h_k + 1 <= r_hi^2 - 2*r_lo*h_lo_l + 1 (valid for all r4 in [r_lo, r_hi], h_k >= h_lo_l)
    r2_hi_u = mul_up(r_hi, r_hi)
    sub_lo = 2 * mul_dn(r_lo, h_lo_l)
    rad_hi = r2_hi_u + ONE - sub_lo
    D_hi = sqrt_up(rad_hi) + c_lo_u
    # Return (2 / pi_hi) * (num_lo / D_hi)
    return fdiv_dn(2 * fdiv_dn(num_lo, D_hi), PI_HI)


# ============================================================================
# Closed-region C0 upper bounds (Class 2 and Class 3)
# ============================================================================
def area_cls2_C0_ub(rmax_hi, N_sec):
    """
    Certified UPPER bound on c_G = |C|/pi for Class 2 with |p3|, |p4| <= rmax_hi.
    Minimum of:
      (1) Polar sector upper bound on Area(B((1,0),2) U B((-1,0),2) U B(0, 1+2*rmax_hi)) / pi
      (2) Hull-perimeter bound (2*rmax_hi + 8*sqrt(1 + rmax_hi^2))/pi + 4
    """
    R_hi = ONE + 2 * rmax_hi
    # On [0, pi/2], f(th) = cos(th) + sqrt(4 - sin^2(th)) is decreasing in th.
    # Sector k: [k*pi/(2*N_sec), (k+1)*pi/(2*N_sec)], max attained at left endpoint th_k_lo = k*PI_LO/(2*N_sec)!
    sum_r2 = 0
    for k in range(N_sec):
        th_lo = (k * PI_LO) // (2 * N_sec)
        s_lo, _, _, c_hi = sin_cos_bounds(th_lo, th_lo)
        # f(th) <= c_hi + sqrt_up(4*ONE - s_lo^2)
        s2_lo = mul_dn(s_lo, s_lo)
        f_hi = c_hi + sqrt_up(4 * ONE - s2_lo)
        r_hi = f_hi if f_hi > R_hi else R_hi
        sum_r2 += mul_up(r_hi, r_hi)
    c1 = div_up(sum_r2, N_sec)
    c2 = fdiv_up(2 * rmax_hi + 8 * sqrt_up(ONE + mul_up(rmax_hi, rmax_hi)), PI_LO) + 4 * ONE
    return c1 if c1 < c2 else c2


def precompute_unit_circle_sectors(N_sec):
    """Return list of (ex_lo, ex_hi, ey_lo, ey_hi) at center angles (k + 0.5) * 2*pi / N_sec."""
    out = []
    for k in range(N_sec):
        # Angle = (2*k + 1) * pi / N_sec
        ang_lo = ((2 * k + 1) * PI_LO) // N_sec
        ang_hi = ((2 * k + 1) * PI_HI + N_sec - 1) // N_sec
        sy_lo, sy_hi, cx_lo, cx_hi = sin_cos_bounds(ang_lo, ang_hi)
        out.append((cx_lo, cx_hi, sy_lo, sy_hi))
    return out


def area_cls3_C0_ub(t1c_num, t2c_num, den_c, dt1_num, ds_num, den_d, m1_hi, m2_hi, m3_hi, r4_hi, sectors, N_sec, C0_global_hi):
    """
    Certified UPPER bound on c_G = |C|/pi for Class 3 triangle stratum x [r4_lo, r4_hi].
    Every vertex p_i lies within distance e_i of center c_i on unit circle, plus rotation half-width dth = pi/N_sec.
    """
    dth_hi = div_up(PI_HI, N_sec)
    # e2 = 2 * sin(dt1/2) <= dt1
    e2_hi = div_up(dt1_num * PI_HI, den_d)
    e3_hi = div_up(ds_num * PI_HI, den_d)
    R4_hi = ONE + 2 * r4_hi

    # Center 1: (1, 0), rad1 = m1_hi + dth_hi
    # Center 2: angle pi - t1c = (den_c - t1c_num)*pi/den_c
    a2_lo = ((den_c - t1c_num) * PI_LO) // den_c
    a2_hi = ((den_c - t1c_num) * PI_HI + den_c - 1) // den_c
    y2_lo, y2_hi, x2_lo, x2_hi = sin_cos_bounds(a2_lo, a2_hi)
    # Center 3: angle 2*pi - t1c - t2c = (2*den_c - t1c_num - t2c_num)*pi/den_c
    a3_lo = ((2 * den_c - t1c_num - t2c_num) * PI_LO) // den_c
    a3_hi = ((2 * den_c - t1c_num - t2c_num) * PI_HI + den_c - 1) // den_c
    y3_lo, y3_hi, x3_lo, x3_hi = sin_cos_bounds(a3_lo, a3_hi)

    rad1 = m1_hi + dth_hi
    rad2 = m2_hi + e2_hi + dth_hi
    rad3 = m3_hi + e3_hi + dth_hi
    r1_sq = mul_up(rad1, rad1)
    r2_sq = mul_up(rad2, rad2)
    r3_sq = mul_up(rad3, rad3)

    # Note: for center c with |c| = 1, ray e intersects B(c, R) out to
    #   c.e + sqrt((c.e)^2 - 1 + R^2) (which is strictly increasing in c.e!).
    # So using an upper bound ce_hi on c.e is a 100% rigorous upper bound on radius!
    def dot_hi(cx_l, cx_h, cy_l, cy_h, ex_l, ex_h, ey_l, ey_h):
        p1 = max(mul_up(cx_l, ex_l), mul_up(cx_l, ex_h), mul_up(cx_h, ex_l), mul_up(cx_h, ex_h))
        p2 = max(mul_up(cy_l, ey_l), mul_up(cy_l, ey_h), mul_up(cy_h, ey_l), mul_up(cy_h, ey_h))
        v = p1 + p2
        return v if v < ONE else ONE

    sum_r2 = 0
    for (ex_l, ex_h, ey_l, ey_h) in sectors:
        rmax = R4_hi
        # Disk 1: c=(1,0), c.e <= ex_h
        ce1 = ex_h
        sq1 = mul_up(ce1, ce1) + r1_sq - ONE
        rr1 = ce1 + (sqrt_up(sq1) if sq1 > 0 else 0)
        if rr1 > rmax:
            rmax = rr1
        # Disk 2:
        ce2 = dot_hi(x2_lo, x2_hi, y2_lo, y2_hi, ex_l, ex_h, ey_l, ey_h)
        sq2 = mul_up(ce2, ce2) + r2_sq - ONE
        rr2 = ce2 + (sqrt_up(sq2) if sq2 > 0 else 0)
        if rr2 > rmax:
            rmax = rr2
        # Disk 3:
        ce3 = dot_hi(x3_lo, x3_hi, y3_lo, y3_hi, ex_l, ex_h, ey_l, ey_h)
        sq3 = mul_up(ce3, ce3) + r3_sq - ONE
        rr3 = ce3 + (sqrt_up(sq3) if sq3 > 0 else 0)
        if rr3 > rmax:
            rmax = rr3
        sum_r2 += mul_up(rmax, rmax)
    c_sec = div_up(sum_r2, N_sec)
    return c_sec if c_sec < C0_global_hi else C0_global_hi


# ============================================================================
# Core stratum evaluator J_bin & merged convexity-certified v-integration
# ============================================================================
def J_bin_lo(r0, r1, u_hi, C0_hi, lam_lo, gtab):
    """
    Certified LOWER bound on:
      int_{r0}^{r1} 4*pi^3*lam*r^6 * exp(-pi*r^2*u)*(1 + 0.5*pi*r^2*(u - C0)) dr
    = (2*lam / (sqrt(pi) * u^{7/2})) * [ (I_{5/2}(x1) - I_{5/2}(x0))
                                        + 0.5*(1 - C0/u)*(I_{7/2}(x1) - I_{7/2}(x0)) ]
    Valid whenever u_hi >= C0_hi > 0 and 0 <= r0 < r1.
    """
    # Monotonicity: the entire integral is DECREASING in u and DECREASING in C0!
    # Therefore evaluating at u_hi >= u and C0_hi >= C0 is a valid LOWER bound!
    # For fixed u_hi: x0 = pi * r0^2 * u_hi (need UPPER bound on x0 since we subtract I(x0)),
    #                 x1 = pi * r1^2 * u_hi (need LOWER bound on x1 since we add I(x1))!
    # Wait: check monotonicity of (2/sqrt(pi) * u^{-7/2}) * [I(x1)-I(x0)]:
    # Here u_hi is FIXED as a single real number U = u_hi / ONE!
    # Because pi in [PI_LO, PI_HI], we bound x0 <= PI_HI * r0^2 * U and x1 >= PI_LO * r1^2 * U!
    # Check: is integral over [r0, r1] of r^6 * exp(-pi*r^2*U) * (1 + 0.5*pi*r^2*(U-C0)) dr
    # equal to (2 / (sqrt(pi)*U^{7/2})) * [...] for ANY fixed pi > 0?
    # Note the integrand has factor 4*pi^3*r^6 * exp(-pi*r^2*U) * (1 + 0.5*pi*r^2*(U-C0)).
    # Changing variable t = pi*r^2*U: dt = 2*pi*r*U dr, r^6 dr = (t/(pi*U))^{5/2} * dt / (2*pi*U),
    # 4*pi^3 * r^6 dr = 4*pi^3 / (2*pi^{7/2}*U^{7/2}) t^{5/2} dt = (2 / (sqrt(pi)*U^{7/2})) t^{5/2} dt!
    # With pi in [PI_LO, PI_HI], the prefactor 2/sqrt(pi) >= 2/SQRT_PI_HI,
    # the lower limit x0 = pi*r0^2*U <= PI_HI * r0^2 * U,
    # the upper limit x1 = pi*r1^2*U >= PI_LO * r1^2 * U!
    # (If x1_lo <= x0_hi, bin gives 0 conservatively.)
    r0_sq_hi = mul_up(r0, r0)
    r1_sq_lo = mul_dn(r1, r1)
    x0_hi = mul_up(mul_up(PI_HI, r0_sq_hi), u_hi)
    x1_lo = mul_dn(mul_dn(PI_LO, r1_sq_lo), u_hi)
    if x1_lo <= x0_hi:
        return 0
    i7_1_lo, _, i9_1_lo, _ = gtab.lookup_lo_hi(x1_lo, x1_lo)
    _, i7_0_hi, _, i9_0_hi = gtab.lookup_lo_hi(x0_hi, x0_hi)
    d7_lo = i7_1_lo - i7_0_hi
    d9_lo = i9_1_lo - i9_0_hi
    if d7_lo < 0:
        d7_lo = 0
    if d9_lo < 0:
        d9_lo = 0
    if u_hi > C0_hi:
        # 0.5 * (1 - C0_hi / u_hi) >= 0
        fac_lo = (ONE - fdiv_up(C0_hi, u_hi)) >> 1
        if fac_lo < 0:
            fac_lo = 0
        inner_lo = d7_lo + mul_dn(fac_lo, d9_lo)
    else:
        inner_lo = d7_lo
    if inner_lo <= 0:
        return 0
    # Divide by SQRT_PI_HI * u_hi^{7/2}
    u2_hi = mul_up(u_hi, u_hi)
    u3_hi = mul_up(u2_hi, u_hi)
    u72_hi = mul_up(u3_hi, sqrt_up(u_hi))
    denom_hi = mul_up(SQRT_PI_HI, u72_hi)
    num_lo = 2 * mul_dn(lam_lo, inner_lo)
    return fdiv_dn(num_lo, denom_hi)


def eval_stratum_exact(Eh_hi, Eh2_hi, C0_hi, m_max_hi, n_max_hi,
                       kappa_lo, kappa_hi, a_lo, lam_lo, kl_lo,
                       r_edges, v_edges, v_mids, v_his, dvs, gtab):
    """
    Certified LOWER bound on stratum contribution over all r in [0, r_edges[-1]].
    """
    # s_cap_lo = (m_max_hi + 1) - sqrt_up((m_max_hi + 1)^2 - kl_lo)
    # Wait: verify C subset U_0 using s_cap_lo:
    # We need s*(2*m_max + 2 - s) <= kl_lo.
    # For fixed s <= s_cap_lo, since m_max <= m_max_hi, s*(2*m_max + 2 - s) <= s*(2*m_max_hi + 2 - s) <= kl_lo!
    mp1 = m_max_hi + ONE
    rad = mul_dn(mp1, mp1) - kl_lo
    if rad < 0:
        fail("Invalid C-containment radical")
    s_cap_lo = mp1 - sqrt_up(rad)
    if s_cap_lo < 0:
        s_cap_lo = 0
    M_floor_hi = m_max_hi - s_cap_lo

    tot_lo = 0
    # Collect per-r-bin (r0, r1, M_eff_hi, is_conv, b_hi, c_hi) and merge consecutive identical ones!
    merged = []
    k_over_l_hi = fdiv_up(kappa_hi, lam_lo)
    Eh_over_l_hi = fdiv_up(Eh_hi, lam_lo)
    Eh2_over_l2_hi = fdiv_up(Eh2_hi, mul_dn(lam_lo, lam_lo))

    for ir in range(len(r_edges) - 1):
        r0 = r_edges[ir]
        r1 = r_edges[ir + 1]
        # M_req(r) <= max((kappa_hi * m_max_hi - a_lo / r1) / lam_lo, n_max_hi)
        km_hi = mul_up(kappa_hi, m_max_hi)
        ar_lo = fdiv_dn(a_lo, r1)
        t_r = fdiv_up(km_hi - ar_lo, lam_lo) if km_hi > ar_lo else 0
        M_req_hi = t_r if t_r > n_max_hi else n_max_hi
        if M_req_hi <= M_floor_hi:
            M_eff_hi = M_floor_hi
            d_ext_lo = M_floor_hi - M_req_hi
        else:
            M_eff_hi = M_req_hi
            d_ext_lo = 0

        b_hi = M_eff_hi + Eh_over_l_hi
        c_hi = (
            mul_up(M_eff_hi, M_eff_hi)
            + 2 * mul_up(M_eff_hi, Eh_over_l_hi)
            + Eh2_over_l2_hi
            + k_over_l_hi
        )
        # Note: for convexity of v -> f_alpha(v^2 + 2*b*v + c) at fixed b = b_hi, c = c_hi, C0 = C0_hi:
        # Sufficient condition for ALL r >= r0: alpha0 * (c_hi - C0_hi) * (2*alpha0*b_hi^2 - 1) >= 1
        # where alpha0 = PI_LO * r0^2!
        if d_ext_lo > 0:
            j0 = J_bin_lo(r0, r1, c_hi, C0_hi, lam_lo, gtab)
            tot_lo += mul_dn(d_ext_lo, j0)

        al0_lo = mul_dn(PI_LO, mul_dn(r0, r0))
        is_conv = False
        if al0_lo > 0 and c_hi > C0_hi:
            b2_lo = mul_dn(b_hi, b_hi)
            t_in = 2 * mul_dn(al0_lo, b2_lo) - ONE
            if t_in > 0:
                lhs = mul_dn(mul_dn(al0_lo, c_hi - C0_hi), t_in)
                if lhs >= ONE:
                    is_conv = True

        if merged and merged[-1][2] == M_eff_hi and merged[-1][3] == is_conv:
            prev = merged[-1]
            merged[-1] = (prev[0], r1, M_eff_hi, is_conv, b_hi, c_hi)
        else:
            merged.append((r0, r1, M_eff_hi, is_conv, b_hi, c_hi))

    n_v = len(dvs)
    for (r0, r1, M_eff_hi, is_conv, b_hi, c_hi) in merged:
        vs_use = v_mids if is_conv else v_his
        for iv in range(n_v):
            v = vs_use[iv]
            u_hi = mul_up(v, v) + 2 * mul_up(b_hi, v) + c_hi
            j_val = J_bin_lo(r0, r1, u_hi, C0_hi, lam_lo, gtab)
            tot_lo += mul_dn(j_val, dvs[iv])

    return tot_lo


# ============================================================================
# Calibration: Reproduce [Gu2026] unstratified Eq. (16) lower bound
# ============================================================================
def run_gu_calibration(kappa_lo, kappa_hi, a_lo, B5_lo, gtab):
    """
    Reproduce Alex Gu [Gu2026] Eq. (16) exact unstratified lower bound
    (b2=3.836, c2=17.05, b3=4.055, c3=18.67, C0=33/4, r0=0.49, r1=0.317, E[delta]>0.16, u0<=21).
    Must certify beta_2 > 0.66575 (specifically ~0.6657529 - 0.665754).
    """
    lam_lo = ONE - kappa_hi
    C0 = frac_up(fractions.Fraction(33, 4))
    r0 = frac_lo(fractions.Fraction(49, 100))
    r1 = frac_lo(fractions.Fraction(317, 1000))
    b2 = frac_up(fractions.Fraction(3836, 1000))
    c2 = frac_up(fractions.Fraction(1705, 100))
    b3 = frac_up(fractions.Fraction(4055, 1000))
    c3 = frac_up(fractions.Fraction(1867, 100))
    u0 = 21 * ONE
    ed = frac_lo(fractions.Fraction(16, 100))

    # Integrate v on [0, 8] using 40 right-endpoint bins (monotone lower bound!)
    # Better: split r into [0, 0.19] (right-end) and [0.19, 0.49] (convex midpoint)
    r_split = frac_lo(fractions.Fraction(19, 100))
    ve = [frac_lo(fractions.Fraction(i, 5)) for i in range(41)]
    vm = [(ve[i] + ve[i + 1]) >> 1 for i in range(40)]
    vh = ve[1:]
    dv = [ve[i + 1] - ve[i] for i in range(40)]

    tot = 0
    for (bk, ck) in ((b2, c2), (b3, c3)):
        # [0, r_split]: right endpoint
        s_k = 0
        for iv in range(40):
            v = vh[iv]
            u_hi = mul_up(v, v) + 2 * mul_up(bk, v) + ck
            s_k += mul_dn(J_bin_lo(0, r_split, u_hi, C0, lam_lo, gtab), dv[iv])
        # [r_split, r0]: check convexity at r_split
        al0 = mul_dn(PI_LO, mul_dn(r_split, r_split))
        t_in = 2 * mul_dn(al0, mul_dn(bk, bk)) - ONE
        if mul_dn(mul_dn(al0, ck - C0), t_in) < ONE:
            fail("Gu calibration convexity check failed")
        for iv in range(40):
            v = vm[iv]
            u_hi = mul_up(v, v) + 2 * mul_up(bk, v) + ck
            s_k += mul_dn(J_bin_lo(r_split, r0, u_hi, C0, lam_lo, gtab), dv[iv])
        tot += s_k >> 1
    # Delta term: 0.16 * J_{r1}(21)
    tot += mul_dn(ed, J_bin_lo(0, r1, u0, C0, lam_lo, gtab))
    return B5_lo + tot


# ============================================================================
# Full certificate verifier
# ============================================================================
def verify_certificate(cert, gtab=None, verbose=True):
    """
    Independently verify every claim in `cert` using pure outward-rounded integer arithmetic.
    Returns dict of certified fixed-point bounds (scale 2^80).
    """
    t0 = time.monotonic()
    if cert.get("schema_version") != "c12a_lb_cert_v1":
        fail(f"Unexpected schema_version: {cert.get('schema_version')!r}")

    params = cert["parameters"]
    kappa_lo_f = parse_frac(params["kappa_lo"])
    kappa_hi_f = parse_frac(params["kappa_hi"])
    a_lo_f = parse_frac(params["a_lo"])
    a_hi_f = parse_frac(params["a_hi"])
    B5_f = parse_frac(params["B5_kc2026"])

    # Mandatory domain checks covering IEEE-754 double(0.54) and double(0.08)
    if not (kappa_lo_f <= fractions.Fraction(54, 100) <= kappa_hi_f):
        fail("kappa interval does not cover 0.54")
    if not (kappa_hi_f - kappa_lo_f >= fractions.Fraction(1, 10**14)):
        fail("kappa interval too narrow to cover IEEE-754 double(0.54)")
    if not (a_lo_f <= fractions.Fraction(8, 100) <= a_hi_f):
        fail("a interval does not cover 0.08")
    if not (a_hi_f - a_lo_f >= fractions.Fraction(1, 10**14)):
        fail("a interval too narrow to cover IEEE-754 double(0.08)")
    if B5_f > fractions.Fraction(66562728386664149, 10**17):
        fail("B5 exceeds certified [KC2026] bound 66562728386664149/10^17")
    if not (fractions.Fraction(1, 2) < kappa_lo_f and kappa_hi_f < fractions.Fraction(2, 3)):
        fail("kappa outside (1/2, 2/3) required by 1 - 3*kappa < 0 and 4*kappa - 2 > 0")

    kappa_lo = frac_lo(kappa_lo_f)
    kappa_hi = frac_up(kappa_hi_f)
    a_lo = frac_lo(a_lo_f)
    lam_lo = ONE - kappa_hi
    kl_lo = fdiv_dn(kappa_lo, ONE - kappa_lo)
    B5_lo = frac_lo(B5_f)

    grid = cert["grid"]
    nr2 = int(grid["nr2"])
    nsub = int(grid["nsub"])
    nr3 = int(grid["nr3"])
    N_sec2 = int(grid["N_sec2"])
    N_sec3 = int(grid["N_sec3"])
    M_K = int(grid["M_series_K"])
    G_K = int(grid["gamma_series_K"])
    G_xmax = int(grid["gamma_table_xmax"])
    G_step = int(grid["gamma_table_step_inv"])

    if nr2 < 1 or nsub < 1 or nr3 < 1 or N_sec2 < 4 or N_sec3 < 4 or M_K < 10 or G_K < 30:
        fail("Invalid grid parameter")

    r_edges_f = [parse_frac(s) for s in grid["r_edges"]]
    v_edges_f = [parse_frac(s) for s in grid["v_edges"]]
    if len(r_edges_f) < 2 or r_edges_f[0] != 0:
        fail("r_edges must start at 0 with >= 2 points")
    for i in range(len(r_edges_f) - 1):
        if not (r_edges_f[i] < r_edges_f[i + 1]):
            fail("r_edges not strictly increasing")
    if len(v_edges_f) < 2 or v_edges_f[0] != 0:
        fail("v_edges must start at 0 with >= 2 points")
    for i in range(len(v_edges_f) - 1):
        if not (v_edges_f[i] < v_edges_f[i + 1]):
            fail("v_edges not strictly increasing")

    # Convert r_edges, v_edges to exact fixed-point (for exact rationals, check exactness or outward-round)
    r_edges = [frac_lo(r) for r in r_edges_f]
    # Note: for r-bins [r0, r1], r0 <= r_true and r1 >= r_true?
    # Better: use exact common grid points r_edges[i] = frac_lo(r_edges_f[i]), which defines a valid partition
    # of [0, r_edges[-1]] <= [0, infinity) into disjoint intervals [r_edges[i], r_edges[i+1]]!
    # Check strictly increasing in fixed-point:
    for i in range(len(r_edges) - 1):
        if not (r_edges[i] < r_edges[i + 1]):
            fail("Fixed-point r_edges not strictly increasing")
    v_edges = [frac_lo(v) for v in v_edges_f]
    for i in range(len(v_edges) - 1):
        if not (v_edges[i] < v_edges[i + 1]):
            fail("Fixed-point v_edges not strictly increasing")
    v_mids = []
    dvs = []
    for i in range(len(v_edges) - 1):
        va, vb = v_edges[i], v_edges[i + 1]
        # Require va + vb even so midpoint is exact in fixed-point (else round UP conservatively since f is decreasing!)
        mid_hi = (va + vb + 1) >> 1
        v_mids.append(mid_hi)
        dvs.append(vb - va)
    v_his = v_edges[1:]

    if gtab is None:
        gtab = GammaTable(G_xmax, G_step, G_K)

    c2_list = build_M_coeffs(M_K)

    # ------------------------------------------------------------------
    # Class 2: Antipodal pair p1=(1,0), p2=(-1,0), p3,p4 uniform in unit disk
    # Partition u = r^2 in [0, 1] into nr2 equal intervals [k/nr2, (k+1)/nr2]
    # ------------------------------------------------------------------
    r2_lo = [sqrt_dn(fdiv_dn(k * ONE, nr2 * ONE)) for k in range(nr2 + 1)]
    r2_hi = [sqrt_up(fdiv_up(k * ONE, nr2 * ONE)) for k in range(nr2 + 1)]
    r2_hi[nr2] = ONE
    M2_lo = [M_series_bounds(r2_lo[k], r2_lo[k], c2_list, M_K)[0] for k in range(nr2 + 1)]
    M2_hi = [M_series_bounds(r2_hi[k], r2_hi[k], c2_list, M_K)[1] for k in range(nr2 + 1)]
    C0_cls2 = [area_cls2_C0_ub(r2_hi[k], N_sec2) for k in range(nr2 + 1)]

    sum_cls2 = 0
    for i3 in range(nr2):
        for i4 in range(i3, nr2):
            mult = 1 if i3 == i4 else 2
            r3_h = r2_hi[i3 + 1]
            r4_h = r2_hi[i4 + 1]
            M3_l = M2_lo[i3]
            M3_h = M2_hi[i3 + 1]
            M4_l = M2_lo[i4]
            M4_h = M2_hi[i4 + 1]
            # N(r3, r4) <= N(r3_h, r4_h) = r4_h * M(r3_h / r4_h)
            rat_h = fdiv_up(r3_h, r4_h)
            if rat_h > ONE:
                rat_h = ONE
            _, Mrat_h = M_series_bounds(rat_h, rat_h, c2_list, M_K)
            N34_h = mul_up(r4_h, Mrat_h)
            Mmax_l = M3_l if M3_l > M4_l else M4_l
            P_lo = ONE + M3_l + M4_l + Mmax_l
            S_hi = 2 * ONE + 2 * M3_h + 2 * M4_h + N34_h
            # Eh <= ((1 - 3*kappa_lo)*P_lo/2 + kappa_hi*S_hi) / PI_LO
            # Note 3*kappa_lo - 1 > 0!
            neg_term_lo = mul_dn(3 * kappa_lo - ONE, P_lo) >> 1
            pos_term_hi = mul_up(kappa_hi, S_hi)
            Eh_num_hi = pos_term_hi - neg_term_lo
            if Eh_num_hi < 0:
                fail("Unexpected negative Eh_num_hi")
            Eh_hi = fdiv_up(Eh_num_hi, PI_LO)
            # Eg >= max(0, ((kappa_lo + 3)*P_lo/2 - S_hi) / PI_HI)
            g_pos_lo = mul_dn(kappa_lo + 3 * ONE, P_lo) >> 1
            Eg_lo = fdiv_dn(g_pos_lo - S_hi, PI_HI) if g_pos_lo > S_hi else 0
            # Eh2 <= (1 + kappa_hi^2)*(2 + r3_h^2 + r4_h^2)/4 - Eg_lo^2
            one_pk2_hi = ONE + mul_up(kappa_hi, kappa_hi)
            rsum_hi = 2 * ONE + mul_up(r3_h, r3_h) + mul_up(r4_h, r4_h)
            Eh2_hi = div_up(mul_up(one_pk2_hi, rsum_hi), 4) - mul_dn(Eg_lo, Eg_lo)
            if Eh2_hi < 0:
                Eh2_hi = 0
            val_lo = eval_stratum_exact(
                Eh_hi, Eh2_hi, C0_cls2[i4 + 1], 2 * ONE, ONE + r4_h,
                kappa_lo, kappa_hi, a_lo, lam_lo, kl_lo,
                r_edges, v_edges, v_mids, v_his, dvs, gtab,
            )
            sum_cls2 += mult * val_lo
    cls2_lo = sum_cls2 // (nr2 * nr2)

    # ------------------------------------------------------------------
    # Class 3: 3 boundary points on unit circle, canonical simplex
    # T0 = conv{(0,0), (0, pi/2), (pi/3, pi/3)} subdivided into nsub^2 congruent triangles.
    # Exact integer coordinates in units of pi / (6 * nsub):
    #   A = (0, 0), B = (0, 3*nsub), C = (2*nsub, 2*nsub)
    #   v(i, j) = (2*j, 3*i + 2*j) in units of pi / (6*nsub)!
    # Check: v(0,0)=(0,0), v(nsub,0)=(0, 3*nsub) = (0, pi/2), v(0,nsub)=(2*nsub, 2*nsub) = (pi/3, pi/3)!
    # ------------------------------------------------------------------
    den_t = 6 * nsub
    # Jacobian of map from unit triangle (u, w) to each sub-triangle:
    # |det([v1-v0, v2-v0])| = |det([(0, 3), (2, 2)])| * (pi / den_t)^2 = 6 * (pi / den_t)^2
    # Wait: weight = (2/pi) * jac * sum int sin = (2/pi) * 6 * (pi/den_t)^2 * S = (12 * pi / den_t^2) * S!
    jac_factor_lo = (12 * PI_LO) // (den_t * den_t)

    r3_lo = [sqrt_dn(fdiv_dn(k * ONE, nr3 * ONE)) for k in range(nr3 + 1)]
    r3_hi = [sqrt_up(fdiv_up(k * ONE, nr3 * ONE)) for k in range(nr3 + 1)]
    r3_hi[nr3] = ONE
    M3_hi = [M_series_bounds(r3_hi[k], r3_hi[k], c2_list, M_K)[1] for k in range(nr3 + 1)]
    sectors3 = precompute_unit_circle_sectors(N_sec3)
    C0_global_hi = fdiv_up(2 * ONE + 8 * sqrt_up(2 * ONE), PI_LO) + 4 * ONE
    three_sqrt3_hi = 3 * sqrt_up(3 * ONE)

    tris = []
    for i in range(nsub):
        for j in range(nsub - i):
            p00 = (2 * j, 3 * i + 2 * j)
            p10 = (2 * j, 3 * (i + 1) + 2 * j)
            p01 = (2 * (j + 1), 3 * i + 2 * (j + 1))
            tris.append((p00, p10, p01))
            if i + j + 1 < nsub:
                p11 = (2 * (j + 1), 3 * (i + 1) + 2 * (j + 1))
                tris.append((p10, p11, p01))

    cls3_lo = 0
    wt3_sum_lo = 0
    for (v0, v1, v2) in tris:
        # Exact triangle weight lower bound
        s_lo = 0
        for (c1, c2) in ((1, 0), (0, 1), (1, 1)):
            a_n = c1 * (v1[0] - v0[0]) + c2 * (v1[1] - v0[1])
            b_n = c1 * (v2[0] - v0[0]) + c2 * (v2[1] - v0[1])
            c_n = c1 * v0[0] + c2 * v0[1]
            s_lo += exact_int_sin_unit_tri_lo(a_n, b_n, c_n, den_t)
        if s_lo <= 0:
            fail("Non-positive triangle weight in Class 3")
        wt_lo = mul_dn(jac_factor_lo, s_lo)
        wt3_sum_lo += wt_lo

        # Exact integer angle bounds in units of pi / den_t
        t1_lo = min(v0[0], v1[0], v2[0])
        t1_hi = max(v0[0], v1[0], v2[0])
        t2_lo = min(v0[1], v1[1], v2[1])
        t2_hi = max(v0[1], v1[1], v2[1])
        t3_lo = min(den_t - v0[0] - v0[1], den_t - v1[0] - v1[1], den_t - v2[0] - v2[1])
        t3_hi = max(den_t - v0[0] - v0[1], den_t - v1[0] - v1[1], den_t - v2[0] - v2[1])

        # Centroid in units of pi / (3 * den_t)
        den_c = 3 * den_t
        t1c = v0[0] + v1[0] + v2[0]
        t2c = v0[1] + v1[1] + v2[1]
        dt1_n = max(abs(3 * v[0] - t1c) for v in (v0, v1, v2))
        ds_n = max(abs(3 * (v[0] + v[1]) - (t1c + t2c)) for v in (v0, v1, v2))

        def cos_half_ub(tn):
            ang_lo = (tn * PI_LO) // (2 * den_t)
            ang_hi = (tn * PI_HI + 2 * den_t - 1) // (2 * den_t)
            _, _, _, ch = sin_cos_bounds(ang_lo, ang_hi)
            return ch

        def p3_vert_lo(v):
            # 2*cos(t1/2) + 2*cos(t2/2) + 2*sin((t1+t2)/2)
            a1_l = (v[0] * PI_LO) // (2 * den_t)
            a1_h = (v[0] * PI_HI + 2 * den_t - 1) // (2 * den_t)
            a2_l = (v[1] * PI_LO) // (2 * den_t)
            a2_h = (v[1] * PI_HI + 2 * den_t - 1) // (2 * den_t)
            as_l = ((v[0] + v[1]) * PI_LO) // (2 * den_t)
            as_h = ((v[0] + v[1]) * PI_HI + 2 * den_t - 1) // (2 * den_t)
            _, _, c1l, _ = sin_cos_bounds(a1_l, a1_h)
            _, _, c2l, _ = sin_cos_bounds(a2_l, a2_h)
            ssl, _, _, _ = sin_cos_bounds(as_l, as_h)
            return 2 * (c1l + c2l + ssl)

        L1_hi = 2 * cos_half_ub(t1_lo)
        L2_hi = 2 * cos_half_ub(t2_lo)
        L3_hi = 2 * cos_half_ub(t3_lo)
        P3_lo = min(p3_vert_lo(v0), p3_vert_lo(v1), p3_vert_lo(v2))
        P3_hi = L1_hi + L2_hi + L3_hi
        if P3_hi > three_sqrt3_hi:
            P3_hi = three_sqrt3_hi

        tri_sum = 0
        for i4 in range(nr3):
            r4_l = r3_lo[i4]
            r4_h = r3_hi[i4 + 1]
            M4_h = M3_hi[i4 + 1]
            dP_lo = (
                E_seg_lb_cell(t1_lo, t1_hi, den_t, r4_l, r4_h)
                + E_seg_lb_cell(t2_lo, t2_hi, den_t, r4_l, r4_h)
                + E_seg_lb_cell(t3_lo, t3_hi, den_t, r4_l, r4_h)
            )
            # Eh <= ((1 - kappa_lo)*P3_hi/2 - (3*kappa_lo - 1)*dP_lo/2 + 3*kappa_hi*M4_h) / PI_LO
            t_p3_hi = (mul_up(ONE - kappa_lo, P3_hi) + 1) >> 1
            t_dp_lo = mul_dn(3 * kappa_lo - ONE, dP_lo) >> 1
            t_m4_hi = 3 * mul_up(kappa_hi, M4_h)
            Eh_hi = fdiv_up(t_p3_hi - t_dp_lo + t_m4_hi, PI_LO)
            # Eg >= max(0, ((kappa_lo + 1)*P3_lo/2 + (kappa_lo + 3)*dP_lo/2 - 3*M4_h) / PI_HI)
            g_pos = (mul_dn(kappa_lo + ONE, P3_lo) >> 1) + (mul_dn(kappa_lo + 3 * ONE, dP_lo) >> 1)
            Eg_lo = fdiv_dn(g_pos - 3 * M4_h, PI_HI) if g_pos > 3 * M4_h else 0
            one_pk2_hi = ONE + mul_up(kappa_hi, kappa_hi)
            Eh2_hi = div_up(mul_up(one_pk2_hi, 3 * ONE + mul_up(r4_h, r4_h)), 4) - mul_dn(Eg_lo, Eg_lo)
            if Eh2_hi < 0:
                Eh2_hi = 0

            op_r4 = ONE + r4_h
            m1_hi = max(L1_hi, L3_hi, op_r4)
            m2_hi = max(L1_hi, L2_hi, op_r4)
            m3_hi = max(L2_hi, L3_hi, op_r4)
            m_max_hi = max(m1_hi, m2_hi, m3_hi, op_r4)
            n_max_hi = L2_hi if L2_hi > op_r4 else op_r4
            C0_hi = area_cls3_C0_ub(
                t1c, t2c, den_c, dt1_n, ds_n, den_c,
                m1_hi, m2_hi, m3_hi, r4_h, sectors3, N_sec3, C0_global_hi,
            )
            val_lo = eval_stratum_exact(
                Eh_hi, Eh2_hi, C0_hi, m_max_hi, n_max_hi,
                kappa_lo, kappa_hi, a_lo, lam_lo, kl_lo,
                r_edges, v_edges, v_mids, v_his, dvs, gtab,
            )
            tri_sum += val_lo
        cls3_lo += mul_dn(wt_lo, tri_sum // nr3)

    if wt3_sum_lo > ONE:
        fail("Class 3 triangle weight lower bound sum exceeded 1")

    added_lo = (cls2_lo + cls3_lo) >> 1
    total_lo = B5_lo + added_lo

    # Check against claimed bounds in certificate
    claimed = cert["claimed_bounds"]
    cl_cls2 = frac_up(parse_frac(claimed["class2_lb"]))
    cl_cls3 = frac_up(parse_frac(claimed["class3_lb"]))
    cl_added = frac_up(parse_frac(claimed["added_lb"]))
    cl_total = frac_up(parse_frac(claimed["total_lb"]))
    cl_headline = frac_up(parse_frac(claimed["headline_lb"]))
    prior_wr = frac_up(parse_frac(claimed["prior_teorth_wr_gu2026"]))

    if cls2_lo < cl_cls2:
        fail(f"Class 2 LB failed: got {format_fixed(cls2_lo)} < claimed {format_fixed(cl_cls2)}")
    if cls3_lo < cl_cls3:
        fail(f"Class 3 LB failed: got {format_fixed(cls3_lo)} < claimed {format_fixed(cl_cls3)}")
    if added_lo < cl_added:
        fail(f"Added LB failed: got {format_fixed(added_lo)} < claimed {format_fixed(cl_added)}")
    if total_lo < cl_total:
        fail(f"Total LB failed: got {format_fixed(total_lo)} < claimed {format_fixed(cl_total)}")
    if total_lo <= cl_headline:
        fail(f"Headline strict inequality failed: {format_fixed(total_lo)} <= {format_fixed(cl_headline)}")
    if cl_headline <= prior_wr:
        fail(f"Headline does not strictly beat prior WR {format_fixed(prior_wr)}")

    elapsed_ms = int((time.monotonic() - t0) * 1000)
    if verbose:
        print(f"  Class 2 certified LB  = {format_fixed(cls2_lo, 12)}")
        print(f"  Class 3 certified LB  = {format_fixed(cls3_lo, 12)} (wt sum = {format_fixed(wt3_sum_lo, 12)})")
        print(f"  Added 4-pt surplus LB = {format_fixed(added_lo, 12)}")
        print(f"  TOTAL beta_2 LB       = {format_fixed(total_lo, 12)} > {claimed['headline_lb']} (prior WR {claimed['prior_teorth_wr_gu2026']})")
        print(f"  Elapsed               = {elapsed_ms} ms")

    return {
        "cls2_lo": cls2_lo,
        "cls3_lo": cls3_lo,
        "wt3_sum_lo": wt3_sum_lo,
        "added_lo": added_lo,
        "total_lo": total_lo,
        "gtab": gtab,
    }


# ============================================================================
# Self-Audit (AST zero-float & zero-assert) + 10 Adversarial Negative Controls
# ============================================================================
def ast_audit_self():
    src_path = pathlib.Path(__file__).resolve()
    tree = ast.parse(src_path.read_text(encoding="utf-8"))
    float_nodes = []
    assert_nodes = []
    bad_imports = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            assert_nodes.append(node.lineno)
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_nodes.append(node.lineno)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_nodes.append(node.lineno)
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            mods = [a.name for a in node.names] if isinstance(node, ast.Import) else [node.module]
            for m in mods:
                if m in ("math", "numpy", "scipy", "mpmath", "decimal"):
                    bad_imports.append((node.lineno, m))
    if assert_nodes:
        fail(f"AST audit failed: ast.Assert found at lines {assert_nodes}")
    if float_nodes:
        fail(f"AST audit failed: float literals/calls found at lines {float_nodes}")
    if bad_imports:
        fail(f"AST audit failed: forbidden math/float imports {bad_imports}")
    return True


def check_json_zero_floats(obj, path="root"):
    if isinstance(obj, float):
        fail(f"JSON float detected at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            check_json_zero_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            check_json_zero_floats(v, f"{path}[{i}]")


def run_negative_controls(cert, gtab):
    def expect_reject(name, fn):
        try:
            fn()
        except ValueError:
            return
        fail(f"Negative control {name!r} was NOT rejected!")

    # 1. JSON float detector
    expect_reject("m1_json_float", lambda: check_json_zero_floats({"bad": json.loads("0.5")}))

    # 2. Wrong schema version
    c2 = copy.deepcopy(cert)
    c2["schema_version"] = "wrong_v0"
    expect_reject("m2_wrong_schema", lambda: verify_certificate(c2, gtab=gtab, verbose=False))

    # 3. Inflated B5 above [KC2026]
    c3 = copy.deepcopy(cert)
    c3["parameters"]["B5_kc2026"] = "66562728386664150/100000000000000000"
    expect_reject("m3_inflated_B5", lambda: verify_certificate(c3, gtab=gtab, verbose=False))

    # 4. kappa interval not covering 0.54
    c4 = copy.deepcopy(cert)
    c4["parameters"]["kappa_lo"] = "54001/100000"
    c4["parameters"]["kappa_hi"] = "54002/100000"
    expect_reject("m4_kappa_miss_054", lambda: verify_certificate(c4, gtab=gtab, verbose=False))

    # 5. a interval not covering 0.08
    c5 = copy.deepcopy(cert)
    c5["parameters"]["a_lo"] = "8001/100000"
    c5["parameters"]["a_hi"] = "8002/100000"
    expect_reject("m5_a_miss_008", lambda: verify_certificate(c5, gtab=gtab, verbose=False))

    # 6. Non-monotone r_edges
    c6 = copy.deepcopy(cert)
    c6["grid"]["r_edges"][2], c6["grid"]["r_edges"][3] = c6["grid"]["r_edges"][3], c6["grid"]["r_edges"][2]
    expect_reject("m6_non_monotone_r_edges", lambda: verify_certificate(c6, gtab=gtab, verbose=False))

    # 7. Non-monotone v_edges
    c7 = copy.deepcopy(cert)
    c7["grid"]["v_edges"][1], c7["grid"]["v_edges"][2] = c7["grid"]["v_edges"][2], c7["grid"]["v_edges"][1]
    expect_reject("m7_non_monotone_v_edges", lambda: verify_certificate(c7, gtab=gtab, verbose=False))

    # 8. Odd gamma_table_step_inv (5/2, 7/2 not on grid!)
    c8 = copy.deepcopy(cert)
    c8["grid"]["gamma_table_step_inv"] = 101
    expect_reject("m8_odd_gamma_step", lambda: GammaTable(2, 101, 40))

    # 9. Overclaimed total_lb
    c9 = copy.deepcopy(cert)
    c9["claimed_bounds"]["total_lb"] = "66600000/100000000"
    expect_reject("m9_overclaimed_total_lb", lambda: verify_certificate(c9, gtab=gtab, verbose=False))

    # 10. Headline equal to prior WR (no strict beat)
    c10 = copy.deepcopy(cert)
    c10["claimed_bounds"]["headline_lb"] = c10["claimed_bounds"]["prior_teorth_wr_gu2026"]
    expect_reject("m10_non_strict_beat", lambda: verify_certificate(c10, gtab=gtab, verbose=False))

    return 10


def main():
    here = pathlib.Path(__file__).resolve().parent
    cert_path = pathlib.Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else (here / "c12a_lb_cert.json")

    print("=== Independent Zero-Float Verifier for C_12a Lower Bound (WR #48) ===")
    ast_audit_self()
    print("[1/5] Self AST audit PASS: 0 floats, 0 ast.Assert, 0 forbidden math imports.")

    raw = cert_path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"))
    check_json_zero_floats(cert)
    print(f"[2/5] Certificate JSON zero-float audit PASS (SHA-256: {sha[:16]}...).")

    # Build GammaTable once
    grid = cert["grid"]
    t_gt = time.monotonic()
    gtab = GammaTable(int(grid["gamma_table_xmax"]), int(grid["gamma_table_step_inv"]), int(grid["gamma_series_K"]))
    print(f"      GammaTable built (xmax={grid['gamma_table_xmax']}, step=1/{grid['gamma_table_step_inv']}, K={grid['gamma_series_K']}) in {int((time.monotonic()-t_gt)*1000)} ms.")

    # Calibration: reproduce [Gu2026]
    params = cert["parameters"]
    gu_lb = run_gu_calibration(
        frac_lo(parse_frac(params["kappa_lo"])),
        frac_up(parse_frac(params["kappa_hi"])),
        frac_lo(parse_frac(params["a_lo"])),
        frac_lo(parse_frac(params["B5_kc2026"])),
        gtab,
    )
    gu_ref = frac_up(fractions.Fraction(66575, 100000))
    if gu_lb <= gu_ref:
        fail(f"Calibration failed: Gu reproduction {format_fixed(gu_lb)} <= 0.66575")
    print(f"[3/5] Calibration PASS: [Gu2026] unstratified Eq.(16) reproduced at {format_fixed(gu_lb, 12)} > 0.66575.")

    print("[4/5] Verifying radial-stratified C_12a LB certificate:")
    res = verify_certificate(cert, gtab=gtab, verbose=True)
    if res["total_lo"] <= gu_lb:
        fail("New bound did not strictly exceed Gu calibration!")

    n_neg = run_negative_controls(cert, gtab)
    print(f"[5/5] Negative controls PASS: {n_neg}/{n_neg} adversarial mutations cleanly rejected.")
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
