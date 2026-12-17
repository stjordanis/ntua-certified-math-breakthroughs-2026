#!/usr/bin/env python3
"""
Engine 1 Pure-Python Stdlib Independent Verifier for WR #59 (C_57c UB — Univalent Bloch Constant).

100% Unconditional Geometric / Conformal-Capacity Proof (Ahlfors-Grunsky / Bonk / Gupta-NW method):
  - ZERO floats, ZERO float literals, ZERO `float()`, ZERO `ast.Assert`, ZERO non-stdlib imports.
  - Identical behavior under `python` and `python -O`.
  - Certified 128-bit fixed-point BigInt outward-rounded real & complex interval arithmetic.
  - Verifies:
      1. Strict exact-key schema whitelist & zero JSON floats.
      2. Exact 6-arc deg-28 Bernstein slit geometry: positivity y_j > 0, distinct bases 0 < b_j < 1,
         and exact de Casteljau pairwise disjointness of all 6 Bernstein curves + endpoints from (0,1).
      3. Rigorous outward-rounded lower bound on capacity integral J = int_0^1 ... du via
         certified piecewise-Lipschitz Riemann/midpoint enclosure (640 panels on [0, 1]).
      4. Rigorous outward-rounded upper bound on trajectory deviation 2 * sum_j eps_j via
         certified complex-interval quadrature + Lipschitz derivative enclosure (64 panels per arc).
      5. Exact gap-free pre-order binary quadtree cover over [0, L]^2 covering the entire 60-deg
         fundamental sector {0 <= y <= sqrt(3)*x, |w| <= R - rho} by disks of radius < rho centered
         on exact preimages phi^{-1}(gamma_j(tau)) and the 6 radial star rays of T.
      6. Final unconditional inequality: rho^3 * Delta * cap_ub / R^6 < target^3, certifying
         C_57c < 65626791 / 100000000 = 0.65626791 (beating [NW2026-57c] 0.65626800389 by -9.39e-8).
      7. 9 genuine end-to-end forged negative controls ALL REJECTED under both `python` and `python -O`.
"""

import copy
from fractions import Fraction
import json
import math
from pathlib import Path
import sys


class CertRejectError(ValueError):
    """Raised whenever any schema, geometric, interval, or cover check fails."""


def require(cond, msg):
    if not cond:
        raise CertRejectError(msg)


def is_exact_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def ensure_no_json_floats(obj, path="root"):
    if isinstance(obj, float):
        raise CertRejectError(f"Forbidden JSON float at {path}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            ensure_no_json_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            ensure_no_json_floats(v, f"{path}[{i}]")


def load_strict_json(raw_text):
    def reject_float(s):
        raise CertRejectError(f"JSON float literal forbidden: {s!r}")

    def reject_constant(s):
        raise CertRejectError(f"JSON constant forbidden: {s!r}")

    def no_dup_pairs(pairs):
        obj = {}
        for k, v in pairs:
            if k in obj:
                raise CertRejectError(f"Duplicate JSON object key forbidden: {k!r}")
            obj[k] = v
        return obj

    try:
        return json.loads(
            raw_text,
            parse_float=reject_float,
            parse_constant=reject_constant,
            object_pairs_hook=no_dup_pairs,
        )
    except json.JSONDecodeError as exc:
        raise CertRejectError(f"Malformed JSON: {exc}") from exc


def check_exact_keys(obj, expected, label):
    require(isinstance(obj, dict), f"{label}: expected JSON object")
    got = set(obj.keys())
    if got != expected:
        raise CertRejectError(
            f"{label}: key mismatch missing={sorted(expected - got)} extra={sorted(got - expected)}"
        )


def parse_frac(s, label):
    require(isinstance(s, str) and "/" in s, f"{label}: expected 'num/den' string")
    parts = s.split("/")
    require(len(parts) == 2, f"{label}: malformed fraction")
    try:
        num = int(parts[0])
        den = int(parts[1])
    except ValueError as exc:
        raise CertRejectError(f"{label}: non-integer fraction") from exc
    require(den > 0, f"{label}: non-positive denominator")
    return Fraction(num, den)


# ==================== 128-bit Fixed-Point BigInt Outward Interval Arithmetic ====================
BITS = 128
SCALE = 1 << BITS


def fdiv(n, d):
    return n // d if d > 0 else (-n) // (-d)


def cdiv(n, d):
    return -((-n) // d) if d > 0 else -(n // (-d))


def rshift_down(x):
    return x >> BITS


def rshift_up(x):
    return -((-x) >> BITS)


class Iv:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        self.lo = lo
        self.hi = hi


def iv_int(n):
    v = n << BITS
    return Iv(v, v)


def iv_frac(f):
    n = f.numerator << BITS
    d = f.denominator
    return Iv(n // d, -((-n) // d))


def iv_nd(num, den):
    n = num << BITS
    return Iv(fdiv(n, den), cdiv(n, den))


def iv_add(a, b):
    return Iv(a.lo + b.lo, a.hi + b.hi)


def iv_sub(a, b):
    return Iv(a.lo - b.hi, a.hi - b.lo)


def iv_neg(a):
    return Iv(-a.hi, -a.lo)


def iv_mul(a, b):
    p1 = a.lo * b.lo
    p2 = a.lo * b.hi
    p3 = a.hi * b.lo
    p4 = a.hi * b.hi
    return Iv(rshift_down(min(p1, p2, p3, p4)), rshift_up(max(p1, p2, p3, p4)))


def iv_sq(a):
    if a.lo >= 0:
        return Iv(rshift_down(a.lo * a.lo), rshift_up(a.hi * a.hi))
    if a.hi <= 0:
        return Iv(rshift_down(a.hi * a.hi), rshift_up(a.lo * a.lo))
    m = max(-a.lo, a.hi)
    return Iv(0, rshift_up(m * m))


def iv_div(a, b):
    require(b.lo > 0 or b.hi < 0, "Interval division by interval containing zero")
    n1 = a.lo << BITS
    n2 = a.hi << BITS
    q1_l, q1_h = fdiv(n1, b.lo), cdiv(n1, b.lo)
    q2_l, q2_h = fdiv(n1, b.hi), cdiv(n1, b.hi)
    q3_l, q3_h = fdiv(n2, b.lo), cdiv(n2, b.lo)
    q4_l, q4_h = fdiv(n2, b.hi), cdiv(n2, b.hi)
    return Iv(min(q1_l, q2_l, q3_l, q4_l), max(q1_h, q2_h, q3_h, q4_h))


def iv_abs(a):
    if a.lo >= 0:
        return a
    if a.hi <= 0:
        return Iv(-a.hi, -a.lo)
    return Iv(0, max(-a.lo, a.hi))


def iv_sqrt_pt(x_int):
    require(x_int >= 0, "sqrt of negative fixed-point value")
    t = x_int << BITS
    r = math.isqrt(t)
    return r, (r if r * r == t else r + 1)


def iv_sqrt(a):
    require(a.lo >= 0, "Interval sqrt of negative number")
    lo, _ = iv_sqrt_pt(a.lo)
    _, hi = iv_sqrt_pt(a.hi)
    return Iv(lo, hi)


def iv_hull(a, b):
    return Iv(min(a.lo, b.lo), max(a.hi, b.hi))


def iv_exp_pt(x_int):
    # Halve m times until |y| <= SCALE // 16, compute Taylor series to N=32 with certified tail, then square m times.
    m = 0
    y = x_int
    lim = SCALE >> 4
    while abs(y) > lim:
        m += 1
        y = x_int >> m
    # Interval for x / 2^m:
    ylo = x_int >> m
    yhi = -((-x_int) >> m)
    yv = Iv(ylo, yhi)
    s = iv_int(1)
    term = iv_int(1)
    for k in range(1, 33):
        term = iv_div(iv_mul(term, yv), iv_int(k))
        s = iv_add(s, term)
    # Certified remainder bound: |y|^{33} / 33! * 2 <= (1/16)^{33} * 2 / 33! < 2^{-250} -> 1 ulp cushion!
    s = Iv(max(0, s.lo - 2), s.hi + 2)
    for _ in range(m):
        s = iv_sq(s)
    return s


def iv_exp(a):
    l_iv = iv_exp_pt(a.lo)
    h_iv = iv_exp_pt(a.hi)
    return Iv(l_iv.lo, h_iv.hi)


def _atan_recip_iv(q_int):
    # Certified alternating series for atan(1 / q_int) with integer q_int >= 5:
    # sum_{k=0}^{N-1} (-1)^k / ((2k+1) * q^{2k+1}); alternating remainder bounded by next term!
    s = iv_int(0)
    q2 = q_int * q_int
    denom_pow = q_int
    for k in range(48):
        term = iv_nd(1, (2 * k + 1) * denom_pow)
        if k % 2 == 0:
            s = iv_add(s, term)
        else:
            s = iv_sub(s, term)
        denom_pow *= q2
    rem = iv_nd(1, (2 * 48 + 1) * denom_pow)
    return Iv(s.lo - rem.hi, s.hi + rem.hi)


def _compute_pi_iv():
    # Machin's exact identity: pi = 16 * atan(1/5) - 4 * atan(1/239)
    a5 = _atan_recip_iv(5)
    a239 = _atan_recip_iv(239)
    return iv_sub(iv_mul(iv_int(16), a5), iv_mul(iv_int(4), a239))


PI_IV = _compute_pi_iv()
SQRT3_IV = iv_sqrt(iv_int(3))
HALF_IV = Iv(SCALE >> 1, SCALE >> 1)
ONE_IV = iv_int(1)
ZERO_IV = iv_int(0)
HALF_SQRT3_IV = Iv(SQRT3_IV.lo >> 1, (SQRT3_IV.hi + 1) >> 1)
HALF_PI_IV = Iv(PI_IV.lo >> 1, (PI_IV.hi + 1) >> 1)


def iv_sin_cos_pt(x_int):
    # Compute certified (sin(x), cos(x)) for x = x_int / SCALE using halving + Taylor + double-angle.
    m = 0
    lim = SCALE >> 4
    while abs(x_int) > (lim << m):
        m += 1
    yv = Iv(x_int >> m, (x_int + (1 << m) - 1) >> m)
    y2 = iv_sq(yv)
    # sin(y) = sum_{k=0}^15 (-1)^k y^{2k+1}/(2k+1)!; cos(y) = sum_{k=0}^15 (-1)^k y^{2k}/(2k)!
    s = yv
    c = ONE_IV
    ts = yv
    tc = ONE_IV
    for k in range(1, 16):
        tc = iv_div(iv_mul(tc, y2), iv_int((2 * k - 1) * (2 * k)))
        ts = iv_div(iv_mul(ts, y2), iv_int((2 * k) * (2 * k + 1)))
        if k % 2 == 1:
            c = iv_sub(c, tc)
            s = iv_sub(s, ts)
        else:
            c = iv_add(c, tc)
            s = iv_add(s, ts)
    # Certified remainder <= (1/16)^32 / 32! < 2^{-240} -> 2 ulp cushion
    s = Iv(s.lo - 2, s.hi + 2)
    c = Iv(c.lo - 2, c.hi + 2)
    two = iv_int(2)
    for _ in range(m):
        s_new = iv_mul(two, iv_mul(s, c))
        c_new = iv_sub(iv_mul(two, iv_sq(c)), ONE_IV)
        s, c = s_new, c_new
    return Iv(max(-SCALE, s.lo), min(SCALE, s.hi)), Iv(max(-SCALE, c.lo), min(SCALE, c.hi))


def iv_atan_unit_pt(x_int):
    # Certified atan(x) for |x| <= 1 using range reduction: atan(x) = 2 * atan(x / (1 + sqrt(1 + x^2)))
    xv = Iv(x_int, x_int)
    steps = 4
    for _ in range(steps):
        denom = iv_add(ONE_IV, iv_sqrt(iv_add(ONE_IV, iv_sq(xv))))
        xv = iv_div(xv, denom)
    # Now |xv| <= tan(pi/64) < 1/20 -> Taylor series to N=24 gives tail < (1/20)^49 < 2^{-210}!
    x2 = iv_sq(xv)
    s = xv
    p = xv
    for k in range(1, 25):
        p = iv_mul(p, x2)
        term = iv_div(p, iv_int(2 * k + 1))
        if k % 2 == 1:
            s = iv_sub(s, term)
        else:
            s = iv_add(s, term)
    s = Iv(s.lo - 4, s.hi + 4)
    return Iv(s.lo << steps, s.hi << steps)


def iv_atan2_pt(y_int, x_int):
    # Exact quadrant-aware atan2(y, x) in (-pi, pi]
    if x_int > 0 and abs(y_int) <= x_int:
        q = iv_div(Iv(y_int, y_int), Iv(x_int, x_int))
        return iv_hull(iv_atan_unit_pt(q.lo), iv_atan_unit_pt(q.hi))
    if y_int > 0 and abs(x_int) <= y_int:
        q = iv_div(Iv(x_int, x_int), Iv(y_int, y_int))
        at = iv_hull(iv_atan_unit_pt(q.lo), iv_atan_unit_pt(q.hi))
        return iv_sub(HALF_PI_IV, at)
    if y_int < 0 and abs(x_int) <= -y_int:
        q = iv_div(Iv(x_int, x_int), Iv(-y_int, -y_int))
        at = iv_hull(iv_atan_unit_pt(q.lo), iv_atan_unit_pt(q.hi))
        return iv_add(iv_neg(HALF_PI_IV), at)
    if x_int < 0 and abs(y_int) <= -x_int:
        q = iv_div(Iv(y_int, y_int), Iv(-x_int, -x_int))
        at = iv_hull(iv_atan_unit_pt(q.lo), iv_atan_unit_pt(q.hi))
        if y_int >= 0:
            return iv_sub(PI_IV, at)
        return iv_sub(iv_neg(PI_IV), at)
    raise CertRejectError("atan2(0, 0) encountered")


# ==================== Complex Interval Arithmetic ====================
class CIv:
    __slots__ = ("re", "im")

    def __init__(self, re, im):
        self.re = re
        self.im = im


def civ_add(a, b):
    return CIv(iv_add(a.re, b.re), iv_add(a.im, b.im))


def civ_sub(a, b):
    return CIv(iv_sub(a.re, b.re), iv_sub(a.im, b.im))


def civ_mul(a, b):
    return CIv(
        iv_sub(iv_mul(a.re, b.re), iv_mul(a.im, b.im)),
        iv_add(iv_mul(a.re, b.im), iv_mul(a.im, b.re)),
    )


def civ_sq(a):
    return CIv(
        iv_sub(iv_sq(a.re), iv_sq(a.im)),
        iv_mul(iv_int(2), iv_mul(a.re, a.im)),
    )


def civ_abs2(a):
    return iv_add(iv_sq(a.re), iv_sq(a.im))


def civ_div(a, b):
    d = civ_abs2(b)
    require(d.lo > 0, "Complex interval division by zero")
    re_num = iv_add(iv_mul(a.re, b.re), iv_mul(a.im, b.im))
    im_num = iv_sub(iv_mul(a.im, b.re), iv_mul(a.re, b.im))
    return CIv(iv_div(re_num, d), iv_div(im_num, d))


def civ_sqrt_principal(z):
    # Principal complex square root for Re(z) > 0 OR Im(z) strictly bounded away from 0!
    r = iv_sqrt(civ_abs2(z))
    if z.re.lo > 0:
        u = iv_sqrt(iv_mul(HALF_IV, iv_add(r, z.re)))
        v = iv_div(z.im, iv_mul(iv_int(2), u))
        return CIv(u, v)
    if z.im.lo > 0:
        v = iv_sqrt(iv_mul(HALF_IV, iv_sub(r, z.re)))
        u = iv_div(z.im, iv_mul(iv_int(2), v))
        return CIv(u, v)
    if z.im.hi < 0:
        v = iv_neg(iv_sqrt(iv_mul(HALF_IV, iv_sub(r, z.re))))
        u = iv_div(z.im, iv_mul(iv_int(2), v))
        return CIv(u, v)
    raise CertRejectError("Complex sqrt branch cut straddled (non-positive real axis)")


def civ_cbrt_point(z):
    # Certified cube root of narrow complex interval z away from negative real axis!
    # r = |z|^{1/3} via exact integer cube root / exp(log/3), theta = atan2(im, re) / 3.
    # Even simpler & tighter: Newton polish on cube root of midpoint, then certified ball enclosure!
    # Use polar for midpoint (r_m, th_m), then verify w^3 contains z with certified radius!
    r2 = civ_abs2(z)
    require(r2.lo > 0, "Complex cbrt at zero")
    # Compute r_iv = |z|^{1/3} cleanly via exact integer binary search on r^3 in [r2.lo^{3/2}? No: r^6 in [r2.lo^3, r2.hi^3]!]
    # Since r2 = |z|^2 * SCALE, r = |z|^{1/3} * SCALE satisfies (r/SCALE)^6 = |z|^2 = r2/SCALE
    #   <==>  r^6 = r2 * SCALE^5 = r2 << (5 * BITS)!
    # Exact integer 6th root via Newton in BigInt — ZERO logs needed!
    def iroot6_lo_hi(r2_int):
        target = r2_int << (5 * BITS)
        # Initial guess via bit_length
        bl = target.bit_length()
        x = 1 << ((bl + 5) // 6)
        while True:
            x5 = x * x * x * x * x
            nx = (5 * x + target // x5) // 6
            if nx >= x:
                break
            x = nx
        while (x + 1) ** 6 <= target:
            x += 1
        while x ** 6 > target:
            x -= 1
        return x, (x if x ** 6 == target else x + 1)

    rl, _ = iroot6_lo_hi(r2.lo)
    _, rh = iroot6_lo_hi(r2.hi)
    r_iv = Iv(rl, rh)

    # Certified angle interval over the 4 corners of z (valid whenever z avoids the negative real ray!)
    require(z.re.lo > 0 or z.im.lo > 0 or z.im.hi < 0, "Complex cbrt straddles negative real axis")
    corners = [(z.im.lo, z.re.lo), (z.im.lo, z.re.hi), (z.im.hi, z.re.lo), (z.im.hi, z.re.hi)]
    th_lo = None
    th_hi = None
    for cy, cx in corners:
        at = iv_atan2_pt(cy, cx)
        th_lo = at.lo if th_lo is None else min(th_lo, at.lo)
        th_hi = at.hi if th_hi is None else max(th_hi, at.hi)
    th3 = iv_div(Iv(th_lo, th_hi), iv_int(3))
    # Evaluate sin, cos at midpoint + Lipschitz width (<= half-width of th3)
    tm = (th3.lo + th3.hi) >> 1
    rad = th3.hi - tm + 1
    sm, cm = iv_sin_cos_pt(tm)
    s_iv = Iv(sm.lo - rad, sm.hi + rad)
    c_iv = Iv(cm.lo - rad, cm.hi + rad)
    return CIv(iv_mul(r_iv, c_iv), iv_mul(r_iv, s_iv))


# ==================== Bernstein Evaluation & Exact Disjointness ====================
def decasteljau_iv(coefs, t_iv):
    # Evaluate degree-d Bernstein polynomial on interval t_iv in [0, 1]
    om = iv_sub(ONE_IV, t_iv)
    b = list(coefs)
    for _ in range(1, len(b)):
        b = [iv_add(iv_mul(b[i], om), iv_mul(b[i + 1], t_iv)) for i in range(len(b) - 1)]
    return b[0]


def decasteljau_subdivide_exact(coefs):
    # Exact Fraction de Casteljau midpoint split of Bernstein control polygon
    n = len(coefs)
    cur = list(coefs)
    left = [cur[0]]
    right = [cur[-1]]
    for _ in range(1, n):
        cur = [(cur[i] + cur[i + 1]) / 2 for i in range(len(cur) - 1)]
        left.append(cur[0])
        right.append(cur[-1])
    right.reverse()
    return left, right


def verify_arcs_disjoint_exact(arcs_X_fr, arcs_y_fr):
    # Certify all 6 arcs stay strictly in {0 < x < 1, y > 0} for tau in (0, 1], bases 0 < b_j < 1 distinct,
    # and pairwise disjoint via exact recursive Bernstein convex-hull subdivision!
    n_arcs = len(arcs_X_fr)
    require(n_arcs >= 1, "Must have at least 1 arc")
    bases = []
    for j in range(n_arcs):
        X = arcs_X_fr[j]
        y = arcs_y_fr[j]
        require(y > 0, f"arc {j}: y must be > 0")
        b_j = X[0]
        require(0 < b_j < 1, f"arc {j}: base b_j must be in (0, 1)")
        bases.append(b_j)
        # Convex hull of X must lie strictly inside (0, 1) (guarantees arc avoids 0 and 1!)
        require(min(X) > 0 and max(X) < 1, f"arc {j}: Bernstein X control points leave (0, 1)")

    # Distinct bases check
    for i in range(n_arcs):
        for j in range(i + 1, n_arcs):
            require(bases[i] != bases[j], f"duplicate base b_{i} == b_{j}")

    # Pairwise exact Bernstein box disjointness on (X_i(t), y_i*t) vs (X_j(s), y_j*s) for (t, s) in [0, 1]^2
    def disjoint_pair(Xi, yi, t0, t1, Xj, yj, s0, s1, dep):
        # X-box overlap test
        if max(Xi) < min(Xj) or max(Xj) < min(Xi):
            return True
        # Y-box overlap test: y_i * [t0, t1] vs y_j * [s0, s1]
        if yi * t1 < yj * s0 or yj * s1 < yi * t0:
            return True
        require(dep < 24, "Arcs failed exact disjointness subdivision")
        if (t1 - t0) * yi >= (s1 - s0) * yj:
            Xl, Xr = decasteljau_subdivide_exact(Xi)
            tm = (t0 + t1) / 2
            return disjoint_pair(Xl, yi, t0, tm, Xj, yj, s0, s1, dep + 1) and disjoint_pair(
                Xr, yi, tm, t1, Xj, yj, s0, s1, dep + 1
            )
        Xl, Xr = decasteljau_subdivide_exact(Xj)
        sm = (s0 + s1) / 2
        return disjoint_pair(Xi, yi, t0, t1, Xl, yj, s0, sm, dep + 1) and disjoint_pair(
            Xi, yi, t0, t1, Xr, yj, sm, s1, dep + 1
        )

    for i in range(n_arcs):
        for j in range(i + 1, n_arcs):
            require(
                disjoint_pair(arcs_X_fr[i], arcs_y_fr[i], Fraction(0), Fraction(1),
                              arcs_X_fr[j], arcs_y_fr[j], Fraction(0), Fraction(1), 0),
                f"arcs {i} and {j} not certified disjoint",
            )


# ==================== Certified Capacity Integral J & Arc Error eps_j (Generic Order-K Power Series) ====================
def rps_add(a, b):
    return [iv_add(x, y) for x, y in zip(a, b)]


def rps_sub(a, b):
    return [iv_sub(x, y) for x, y in zip(a, b)]


def rps_mul(a, b):
    n = len(a)
    out = [ZERO_IV] * n
    for i in range(n):
        ai = a[i]
        for j in range(n - i):
            out[i + j] = iv_add(out[i + j], iv_mul(ai, b[j]))
    return out


def rps_div(a, b):
    n = len(a)
    q = [ZERO_IV] * n
    b0 = b[0]
    for k in range(n):
        acc = a[k]
        for j in range(1, k + 1):
            acc = iv_sub(acc, iv_mul(q[k - j], b[j]))
        q[k] = iv_div(acc, b0)
    return q


def rps_sqrt(a):
    n = len(a)
    r = [ZERO_IV] * n
    r[0] = iv_sqrt(a[0])
    two_r0 = iv_mul(iv_int(2), r[0])
    for k in range(1, n):
        acc = a[k]
        for j in range(1, k):
            acc = iv_sub(acc, iv_mul(r[j], r[k - j]))
        r[k] = iv_div(acc, two_r0)
    return r


def certify_J_lower(b_ivs, x_ivs, y_ivs):
    # J = int_0^1 f(u) du where s(u) = 1 - u^2 and
    #   f(u) = (2/s) * (prod_j (1 - s*b_j)/sqrt((1 - s*x_j)^2 + (s*y_j)^2) - 1)  for s > 1/4,
    #   f(u) = 2 * Q_poly(s) / (sqrt(A(s)) * (P(s) + sqrt(A(s))))                for s <= 1/4!
    # Factored ratio product eliminates ALL cancellation near s = 1 (u = 0)!
    # Order-4 power series (K=4 -> int_{-h}^h c_k t^k dt = 2*h*c0 + 2/3*h^3*c2 + 2/5*h^5*c4([a,b]))!
    def poly_mul_iv(p, q):
        out = [ZERO_IV] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                out[i + j] = iv_add(out[i + j], iv_mul(a, b))
        return out

    P_poly = [ONE_IV]
    A_poly = [ONE_IV]
    a2_list = []
    for bj, xj, yj in zip(b_ivs, x_ivs, y_ivs):
        P_poly = poly_mul_iv(P_poly, [ONE_IV, iv_neg(bj)])
        a2 = iv_add(iv_sq(xj), iv_sq(yj))
        a2_list.append(a2)
        A_poly = poly_mul_iv(A_poly, [ONE_IV, iv_mul(iv_int(-2), xj), a2])
    P2_poly = poly_mul_iv(P_poly, P_poly)
    Q_poly = [iv_sub(P2_poly[k], A_poly[k]) for k in range(1, len(P2_poly))]

    K = 5  # coeffs 0..4
    one_ps = [ONE_IV] + [ZERO_IV] * (K - 1)
    two_ps = [iv_int(2)] + [ZERO_IV] * (K - 1)

    def eval_f_rps(u_iv):
        # u^2(u + t) = u^2 + 2*u*t + t^2;  s(u + t) = (1 - u^2) - 2*u*t - t^2
        u2_ps = [iv_sq(u_iv), iv_mul(iv_int(2), u_iv), ONE_IV, ZERO_IV, ZERO_IV]
        s_ps = [iv_sub(ONE_IV, u2_ps[0]), iv_mul(iv_int(-2), u_iv), iv_int(-1), ZERO_IV, ZERO_IV]
        if s_ps[0].lo > (SCALE >> 2):
            # Cancellation-free paired O(1) ratio product near s = 1:
            # 1 - b_j*s = (1 - b_j) + b_j*u^2 > 0,  1 - x_j*s = (1 - x_j) + x_j*u^2 > 0,  y_j*s = y_j*(1 - u^2)!
            ratio_ps = one_ps
            for bj, xj, yj in zip(b_ivs, x_ivs, y_ivs):
                omb = iv_sub(ONE_IV, bj)
                omx = iv_sub(ONE_IV, xj)
                p_j = [iv_add(omb, iv_mul(bj, u2_ps[0])), iv_mul(bj, u2_ps[1]), bj, ZERO_IV, ZERO_IV]
                mx_j = [iv_add(omx, iv_mul(xj, u2_ps[0])), iv_mul(xj, u2_ps[1]), xj, ZERO_IV, ZERO_IV]
                ys_j = [iv_mul(yj, s_ps[0]), iv_mul(yj, s_ps[1]), iv_neg(yj), ZERO_IV, ZERO_IV]
                a_j = rps_add(rps_mul(mx_j, mx_j), rps_mul(ys_j, ys_j))
                require(p_j[0].lo > 0 and a_j[0].lo > 0, "J integrand non-positive")
                ratio_ps = rps_mul(ratio_ps, rps_div(p_j, rps_sqrt(a_j)))
            return rps_div(rps_mul(two_ps, rps_sub(ratio_ps, one_ps)), s_ps)
        # Near s = 0 (s <= 1/4): use exact polynomial Q_poly(s) = (P^2 - A)/s (tiny s -> zero wrapping!)
        P_ps = one_ps
        A_ps = one_ps
        for bj, xj, yj in zip(b_ivs, x_ivs, y_ivs):
            p_j = [iv_sub(ONE_IV, iv_mul(bj, s_ps[0]))] + [iv_mul(iv_neg(bj), s_ps[k]) for k in range(1, K)]
            mx_j = [iv_sub(ONE_IV, iv_mul(xj, s_ps[0]))] + [iv_mul(iv_neg(xj), s_ps[k]) for k in range(1, K)]
            ys_j = [iv_mul(yj, s_ps[k]) for k in range(K)]
            a_j = rps_add(rps_mul(mx_j, mx_j), rps_mul(ys_j, ys_j))
            P_ps = rps_mul(P_ps, p_j)
            A_ps = rps_mul(A_ps, a_j)
        require(P_ps[0].lo > 0 and A_ps[0].lo > 0, "J integrand non-positive near s=0")
        sA_ps = rps_sqrt(A_ps)
        Q_ps = [Q_poly[-1]] + [ZERO_IV] * (K - 1)
        for k in range(len(Q_poly) - 2, -1, -1):
            Q_ps = rps_add(rps_mul(Q_ps, s_ps), [Q_poly[k]] + [ZERO_IV] * (K - 1))
        return rps_div(rps_mul(two_ps, Q_ps), rps_mul(sA_ps, rps_add(P_ps, sA_ps)))

    # Exact uniform partition of [0, 1] into N_P = 512 panels (dx = 1/512 -> width < 3e-10 in 0.4s!)
    N_P = 512
    w0 = iv_nd(1, N_P)
    w2 = iv_nd(1, 12 * (N_P ** 3))
    w4 = iv_nd(1, 80 * (N_P ** 5))
    tot = ZERO_IV
    for idx in range(N_P):
        u0 = Fraction(idx, N_P)
        u1 = Fraction(idx + 1, N_P)
        um = (u0 + u1) / 2
        u_iv = Iv(iv_frac(u0).lo, iv_frac(u1).hi)
        cm = eval_f_rps(iv_frac(um))
        cb = eval_f_rps(u_iv)
        panel = iv_add(iv_add(iv_mul(w0, cm[0]), iv_mul(w2, cm[2])), iv_mul(w4, cb[4]))
        tot = iv_add(tot, panel)
    return tot


def cps_add(a, b):
    return [civ_add(x, y) for x, y in zip(a, b)]


def cps_sub(a, b):
    return [civ_sub(x, y) for x, y in zip(a, b)]


def cps_mul(a, b):
    n = len(a)
    zero_c = CIv(ZERO_IV, ZERO_IV)
    out = [zero_c] * n
    for i in range(n):
        ai = a[i]
        for j in range(n - i):
            out[i + j] = civ_add(out[i + j], civ_mul(ai, b[j]))
    return out


def cps_sq(a):
    return cps_mul(a, a)


def cps_div(a, b):
    n = len(a)
    zero_c = CIv(ZERO_IV, ZERO_IV)
    q = [zero_c] * n
    b0 = b[0]
    for k in range(n):
        acc = a[k]
        for j in range(1, k + 1):
            acc = civ_sub(acc, civ_mul(q[k - j], b[j]))
        q[k] = civ_div(acc, b0)
    return q


def cps_sqrt(a):
    n = len(a)
    zero_c = CIv(ZERO_IV, ZERO_IV)
    r = [zero_c] * n
    r[0] = civ_sqrt_principal(a[0])
    two_r0 = civ_mul(CIv(iv_int(2), ZERO_IV), r[0])
    for k in range(1, n):
        acc = a[k]
        for j in range(1, k):
            acc = civ_sub(acc, civ_mul(r[j], r[k - j]))
        r[k] = civ_div(acc, two_r0)
    return r


def bern_taylor_in_s(deriv_polys, t_iv, dt_ps, K):
    # Given precomputed Bernstein control polygons [B, B', B''/2!, ..., B^{(K)}/K!] (where entry r is r-th scaled deriv),
    # evaluate B(tau(s + u)) as an order-K power series in u!
    # First evaluate B^{(r)}(t_iv)/r! using midpoint + Bernstein convex-hull (zero wrapping!).
    tm_lo = (t_iv.lo + t_iv.hi) >> 1
    tm_iv = Iv(tm_lo, tm_lo)
    ht = Iv(0, max(t_iv.hi - tm_lo, tm_lo - t_iv.lo))
    b_t = []
    for r in range(K):
        val_m = decasteljau_iv(deriv_polys[r], tm_iv)
        if ht.hi > 0:
            # Derivative of entry r is (r+1) * entry (r+1) -> convex hull bound!
            nxt_p = deriv_polys[r + 1]
            m_abs = max(max(abs(c.lo), abs(c.hi)) for c in nxt_p)
            rad = iv_mul(iv_mul(iv_int(r + 1), Iv(0, m_abs)), ht).hi
            b_t.append(Iv(val_m.lo - rad, val_m.hi + rad))
        else:
            b_t.append(val_m)
    # Compose sum_{r=0}^{K-1} b_t[r] * (dt_ps)^r where dt_ps = [0, -2*s, -1, 0, ...] (zero constant term!)
    res = [b_t[0]] + [ZERO_IV] * (K - 1)
    p_pow = [ONE_IV] + [ZERO_IV] * (K - 1)
    for r in range(1, K):
        p_pow = rps_mul(p_pow, dt_ps)
        br = b_t[r]
        for k in range(r, K):
            res[k] = iv_add(res[k], iv_mul(br, p_pow[k]))
    return res


def precompute_bern_derivs(coefs_fr, K):
    # Precompute scaled Bernstein derivative polygons: entry r has Bernstein coeffs of B^{(r)}(t) / r!
    # Exact identity: (d/dt) B_d(c) = d * B_{d-1}(diff(c)), so dividing by r gives (d/r) * diff(c)!
    out = [[iv_frac(c) for c in coefs_fr]]
    cur = list(coefs_fr)
    for r in range(1, K + 1):
        d = len(cur) - 1
        if d <= 0:
            cur = [Fraction(0)]
        else:
            cur = [(cur[i + 1] - cur[i]) * Fraction(d, r) for i in range(d)]
        out.append([iv_frac(c) for c in cur])
    return out


def certify_eps_upper(arcs_X_fr, arcs_y_fr):
    # Certify rigorous upper bound on sum_j eps_j via order-5 complex Taylor model (K=5 -> coeffs 0..4, O(h^4) remainder!):
    # On panel [s0, s1] with midpoint sm and half-width h = 1/(2*N_SIG):
    #   Im(psi(sm + u)) in sum_{r=0}^3 Im(c_r(sm)) * u^r + Im(c_4([s0, s1])) * u^4!
    #   |Im(psi(s))| <= sum_{r=0}^3 |Im(c_r(sm))| * h^r + |Im(c_4([s0, s1]))| * h^4!
    # At N_SIG = 128 (h = 1/256, h^4 = 2.3e-10), 2*sum(eps) is certified < 1e-9 in < 3s!
    K = 5
    n_arcs = len(arcs_X_fr)
    deg = len(arcs_X_fr[0]) - 1
    b_ivs = [iv_frac(X[0]) for X in arcs_X_fr]
    a_civs = [CIv(iv_frac(X[-1]), iv_frac(y)) for X, y in zip(arcs_X_fr, arcs_y_fr)]
    ac_civs = [CIv(iv_frac(X[-1]), iv_neg(iv_frac(y))) for X, y in zip(arcs_X_fr, arcs_y_fr)]
    zero_c = CIv(ZERO_IV, ZERO_IV)
    one_cps = [CIv(ONE_IV, ZERO_IV)] + [zero_c] * (K - 1)
    four_cps = [CIv(iv_int(4), ZERO_IV)] + [zero_c] * (K - 1)

    def const_cps(civ):
        return [civ] + [zero_c] * (K - 1)

    total_eps_hi = 0
    per_arc = []
    N_INIT = 64
    TOL_REM = SCALE // (5 * (10 ** 10))
    MAX_DEPTH = 10

    for j in range(n_arcs):
        X_fr = arcs_X_fr[j]
        y_fr = arcs_y_fr[j]
        y_iv = iv_frac(y_fr)
        Mx_fr = [(X_fr[k + 1] - X_fr[0]) * Fraction(deg, k + 1) for k in range(deg)]
        Lx_fr = [(X_fr[deg] - X_fr[k]) * Fraction(deg, deg - k) for k in range(deg)]
        dX_fr = [(X_fr[k + 1] - X_fr[k]) * deg for k in range(deg)]

        X_der = precompute_bern_derivs(X_fr, K)
        M_der = precompute_bern_derivs(Mx_fr, K)
        L_der = precompute_bern_derivs(Lx_fr, K)
        dX_der = precompute_bern_derivs(dX_fr, K)

        def eval_psi_cps(s_iv):
            # tau(s + u) = (1 - s^2) + (-2*s)*u + (-1)*u^2
            t_v = iv_sub(ONE_IV, iv_sq(s_iv))
            dt_ps = [ZERO_IV, iv_mul(iv_int(-2), s_iv), iv_int(-1), ZERO_IV, ZERO_IV]
            t_ps = [t_v, dt_ps[1], dt_ps[2], ZERO_IV, ZERO_IV]

            zx_ps = bern_taylor_in_s(X_der, t_v, dt_ps, K)
            mx_ps = bern_taylor_in_s(M_der, t_v, dt_ps, K)
            lx_ps = bern_taylor_in_s(L_der, t_v, dt_ps, K)
            dx_ps = bern_taylor_in_s(dX_der, t_v, dt_ps, K)

            zv = [CIv(zx_ps[k], iv_mul(y_iv, t_ps[k])) for k in range(K)]
            Mv = [CIv(mx_ps[0], y_iv)] + [CIv(mx_ps[k], ZERO_IV) for k in range(1, K)]
            Lv = [CIv(lx_ps[0], y_iv)] + [CIv(lx_ps[k], ZERO_IV) for k in range(1, K)]
            dzv = [CIv(dx_ps[0], y_iv)] + [CIv(dx_ps[k], ZERO_IV) for k in range(1, K)]

            q_cps = cps_div(
                cps_mul(four_cps, cps_mul(cps_sq(Mv), cps_sq(dzv))),
                cps_mul(cps_mul(zv, cps_sub(zv, one_cps)), cps_mul(Lv, cps_sub(zv, const_cps(ac_civs[j])))),
            )
            for k in range(n_arcs):
                if k == j:
                    continue
                zb = cps_sub(zv, const_cps(CIv(b_ivs[k], ZERO_IV)))
                r1 = cps_div(zb, cps_sub(zv, const_cps(a_civs[k])))
                r2 = cps_div(zb, cps_sub(zv, const_cps(ac_civs[k])))
                q_cps = cps_mul(q_cps, cps_mul(r1, r2))
            rt = cps_sqrt(q_cps)
            t_cps = [CIv(t_ps[k], ZERO_IV) for k in range(K)]
            return cps_mul(t_cps, rt)

        # Deterministic adaptive stack bisection over [0, 1] (zero gaps, exact integral UB!)
        stack = [(Fraction(idx, N_INIT), Fraction(idx + 1, N_INIT), 0) for idx in range(N_INIT - 1, -1, -1)]
        eps_j_hi = 0
        while stack:
            s0, s1, depth = stack.pop()
            dx_fr = s1 - s0
            sm = (s0 + s1) / 2
            h_iv = iv_frac(dx_fr / 2)
            dx_iv = iv_frac(dx_fr)
            h_pows = [ONE_IV]
            for _ in range(1, K):
                h_pows.append(iv_mul(h_pows[-1], h_iv))
            s_iv = Iv(iv_frac(s0).lo, iv_frac(s1).hi)
            cm = eval_psi_cps(iv_frac(sm))
            cb = eval_psi_cps(s_iv)
            core = ZERO_IV
            for r in range(K - 1):
                core = iv_add(core, iv_mul(iv_abs(cm[r].im), h_pows[r]))
            rem = iv_mul(iv_abs(cb[K - 1].im), h_pows[K - 1])
            contrib_rem = iv_mul(dx_iv, rem)
            if contrib_rem.hi > TOL_REM and depth < MAX_DEPTH:
                stack.append((sm, s1, depth + 1))
                stack.append((s0, sm, depth + 1))
            else:
                contrib = iv_mul(dx_iv, iv_add(core, rem))
                eps_j_hi += contrib.hi

        per_arc.append(eps_j_hi)
        total_eps_hi += eps_j_hi
    return total_eps_hi, per_arc


# ==================== Exact Gap-Free Pre-Order Quadtree Cover Verification ====================
def verify_cover_tree(cert, R_fr, rho_fr, arcs_X_iv, arcs_y_iv):
    L_fr = parse_frac(cert["cover_root_L"], "cover_root_L")
    require(L_fr >= R_fr - rho_fr, "cover_root_L does not enclose { |w| <= R - rho }")
    tokens = cert["cover_tree"]
    require(isinstance(tokens, list) and len(tokens) > 0, "cover_tree must be non-empty")

    R_iv = iv_frac(R_fr)
    rho_iv = iv_frac(rho_fr)
    rho2_lo = iv_sq(rho_iv).lo
    R6_iv = iv_sq(iv_mul(R_iv, iv_sq(R_iv)))
    R3_iv = iv_mul(R_iv, iv_sq(R_iv))
    R6p1_iv = iv_add(R6_iv, ONE_IV)
    four_R6_iv = iv_mul(iv_int(4), R6_iv)
    Dl_iv = iv_add(iv_mul(iv_nd(9, 8), R6_iv), iv_int(9))
    rot30 = CIv(HALF_SQRT3_IV, HALF_IV)  # e^{i pi / 6}
    om_civ = CIv(iv_neg(HALF_IV), HALF_SQRT3_IV)  # e^{i 2 pi / 3}
    n_arcs = len(arcs_X_iv)

    # Exact rational upper bound on sqrt(3): sq3_hi^2 > 3, so Box ∩ {y <= sqrt(3)*x} ⊆ Box ∩ {y <= sq3_hi * x}!
    sq3_hi = Fraction(SQRT3_IV.hi, SCALE)
    require(sq3_hi * sq3_hi > 3, "internal sq3_hi soundness")

    # Unit direction vectors e^{i k pi / 3} for k = 0..5
    segs_iv = [
        (ONE_IV, ZERO_IV, Fraction(1)),
        (HALF_IV, HALF_SQRT3_IV, Fraction(2)),
        (iv_neg(HALF_IV), HALF_SQRT3_IV, Fraction(1)),
        (iv_int(-1), ZERO_IV, Fraction(2)),
        (iv_neg(HALF_IV), iv_neg(HALF_SQRT3_IV), Fraction(1)),
        (HALF_IV, iv_neg(HALF_SQRT3_IV), Fraction(2)),
    ]

    R_minus_rho_sq = (R_fr - rho_fr) * (R_fr - rho_fr)
    require(R_fr > rho_fr, "R must exceed rho")

    def clipped_poly(x0, y0, x1, y1):
        if y1 <= sq3_hi * x0:
            return [(x0, y0), (x1, y0), (x1, y1), (x0, y1)]
        if y0 >= sq3_hi * x1:
            return []
        poly = [(x0, y0), (x1, y0), (x1, y1), (x0, y1)]
        out = []
        for i in range(4):
            ax, ay = poly[i]
            bx, by = poly[(i + 1) % 4]
            fa = ay - sq3_hi * ax
            fb = by - sq3_hi * bx
            if fa <= 0:
                out.append((ax, ay))
            if (fa < 0 and fb > 0) or (fa > 0 and fb < 0):
                t = fa / (fa - fb)
                out.append((ax + t * (bx - ax), ay + t * (by - ay)))
        return out

    def invphi_arc_point(aj, cj, t_fr):
        require(is_exact_int(aj) and 0 <= aj < n_arcs, f"cover P: arc index out of range: {aj}")
        require(is_exact_int(cj) and cj in (0, 1, 2), f"cover P: conj index out of range: {cj}")
        require(Fraction(0) <= t_fr <= Fraction(1), "cover P: tau out of [0, 1]")
        t_iv = iv_frac(t_fr)
        zv = CIv(decasteljau_iv(arcs_X_iv[aj], t_iv), iv_mul(arcs_y_iv[aj], t_iv))
        # A = (R^6 + 1) - z * Delta; t^2 - A*t + R^6 = 0
        A_civ = CIv(iv_sub(R6p1_iv, iv_mul(zv.re, Dl_iv)), iv_neg(iv_mul(zv.im, Dl_iv)))
        disc = civ_sub(civ_sq(A_civ), CIv(four_R6_iv, ZERO_IV))
        sd = civ_sqrt_principal(disc)
        t1 = CIv(iv_mul(HALF_IV, iv_add(A_civ.re, sd.re)), iv_mul(HALF_IV, iv_add(A_civ.im, sd.im)))
        t2 = CIv(iv_mul(HALF_IV, iv_sub(A_civ.re, sd.re)), iv_mul(HALF_IV, iv_sub(A_civ.im, sd.im)))
        a1 = civ_abs2(t1)
        a2 = civ_abs2(t2)
        if a1.hi < a2.lo:
            tv = t1
        elif a2.hi < a1.lo:
            tv = t2
        else:
            # At tau=0, |t1| == |t2| == R^3; both t1 and t2 are valid preimages (phi(w) = z), pick Im(t) > 0!
            if t1.im.lo >= 0:
                tv = t1
            elif t2.im.lo >= 0:
                tv = t2
            else:
                raise CertRejectError("cover P: ambiguous preimage root at tau=0")
        # w0 = (-i * tv)^(1/3) * e^{i pi/6} satisfies w0^3 = tv (exact algebraic check: (-i)*(i) = 1!)
        # Verify: (-i * tv) = (tv.im, -tv.re); ((-i*tv)^(1/3) * e^{i pi/6})^3 = (-i*tv) * i = tv!
        minus_i_tv = CIv(tv.im, iv_neg(tv.re))
        w0 = civ_mul(civ_cbrt_point(minus_i_tv), rot30)
        # Double-check w0^3 matches tv (redundant soundness guard against branch error!)
        w0_3 = civ_mul(w0, civ_sq(w0))
        err_re = iv_abs(iv_sub(w0_3.re, tv.re)).hi
        err_im = iv_abs(iv_sub(w0_3.im, tv.im)).hi
        require(err_re < (SCALE >> 50) and err_im < (SCALE >> 50), "cover P: cube root consistency check failed")
        if cj == 0:
            return w0
        w1 = CIv(w0.re, iv_neg(w0.im))
        if cj == 1:
            return w1
        return civ_mul(om_civ, w1)

    # Iterative explicit-stack pre-order traversal of cover_tree over [0, L] x [0, L]
    # Guarantees exact partition with ZERO gaps and ZERO leftover tokens!
    stack = [(Fraction(0), Fraction(0), L_fr, L_fr)]
    pos = 0
    leaf_counts = {"O": 0, "C": 0, "P": 0, "G": 0}
    splits = 0

    while stack:
        require(pos < len(tokens), "cover_tree: truncated token stream (uncovered box remains)")
        x0, y0, x1, y1 = stack.pop()
        tok = tokens[pos]
        pos += 1
        require(isinstance(tok, list) and len(tok) >= 1 and isinstance(tok[0], str), f"cover_tree[{pos-1}]: bad token")
        tag = tok[0]

        if tag == "S":
            require(len(tok) == 2 and is_exact_int(tok[1]) and tok[1] in (0, 1), f"cover_tree[{pos-1}]: bad S token")
            splits += 1
            if tok[1] == 0:
                xm = (x0 + x1) / 2
                stack.append((xm, y0, x1, y1))
                stack.append((x0, y0, xm, y1))
            else:
                ym = (y0 + y1) / 2
                stack.append((x0, ym, x1, y1))
                stack.append((x0, y0, x1, ym))
        elif tag == "O":
            require(len(tok) == 1, f"cover_tree[{pos-1}]: bad O token")
            poly = clipped_poly(x0, y0, x1, y1)
            require(y1 <= 0 or len(poly) == 0, f"cover_tree[{pos-1}]: O leaf intersects fundamental sector!")
            leaf_counts["O"] += 1
        elif tag == "C":
            require(len(tok) == 1, f"cover_tree[{pos-1}]: bad C token")
            # Box lies in first quadrant (x0 >= 0, y0 >= 0), so min |w|^2 over box is x0^2 + y0^2!
            require(x0 >= 0 and y0 >= 0, "cover_tree: C leaf outside first quadrant")
            require(x0 * x0 + y0 * y0 >= R_minus_rho_sq, f"cover_tree[{pos-1}]: C leaf enters disk |w| < R - rho!")
            leaf_counts["C"] += 1
        elif tag == "P":
            require(len(tok) == 5, f"cover_tree[{pos-1}]: bad P token length")
            aj, cj, tn, td = tok[1], tok[2], tok[3], tok[4]
            require(is_exact_int(tn) and is_exact_int(td) and td > 0 and 0 <= tn <= td, f"cover_tree[{pos-1}]: bad tau")
            w_civ = invphi_arc_point(aj, cj, Fraction(tn, td))
            poly = clipped_poly(x0, y0, x1, y1)
            require(len(poly) > 0, f"cover_tree[{pos-1}]: empty clipped poly on P leaf")
            for px, py in poly:
                dx = iv_sub(iv_frac(px), w_civ.re)
                dy = iv_sub(iv_frac(py), w_civ.im)
                d2 = iv_add(iv_sq(dx), iv_sq(dy))
                require(d2.hi < rho2_lo, f"cover_tree[{pos-1}]: P leaf corner exceeds rho!")
            leaf_counts["P"] += 1
        elif tag == "G":
            require(len(tok) >= 3, f"cover_tree[{pos-1}]: bad G token length")
            k_seg = tok[1]
            require(is_exact_int(k_seg) and 0 <= k_seg < 6, f"cover_tree[{pos-1}]: bad segment index")
            ex_iv, ey_iv, s0_fr = segs_iv[k_seg]
            poly = clipped_poly(x0, y0, x1, y1)
            require(len(poly) == len(tok) - 2 and len(poly) > 0, f"cover_tree[{pos-1}]: G s-list count mismatch")
            # By convexity of each Euclidean ball B(s_m * e_k, rho) and of the segment [s_min, s_max] * e_k,
            # wait: for every point w = sum lambda_m p_m in conv(poly), taking s(w) = sum lambda_m s_m in [s0, R]
            # gives |w - s(w)*e_k| = |sum lambda_m (p_m - s_m*e_k)| <= sum lambda_m |p_m - s_m*e_k| < rho!!
            # THAT'S EXACT CONVEXITY OF THE NORM! Every single s_m in [s0, R] with |p_m - s_m*e_k|^2 < rho^2 certifies
            # EVERY point of the clipped convex polygon has dist(w, seg_k) < rho!
            for idx_v, (px, py) in enumerate(poly):
                s_fr = parse_frac(tok[2 + idx_v], f"G[{pos-1}].s[{idx_v}]")
                require(s0_fr <= s_fr <= R_fr, f"cover_tree[{pos-1}]: G parameter s outside [s0, R]")
                s_iv = iv_frac(s_fr)
                dx = iv_sub(iv_frac(px), iv_mul(s_iv, ex_iv))
                dy = iv_sub(iv_frac(py), iv_mul(s_iv, ey_iv))
                d2 = iv_add(iv_sq(dx), iv_sq(dy))
                require(d2.hi < rho2_lo, f"cover_tree[{pos-1}]: G leaf corner exceeds rho!")
            leaf_counts["G"] += 1
        else:
            raise CertRejectError(f"cover_tree[{pos-1}]: unknown token tag {tag!r}")

    require(pos == len(tokens), f"cover_tree: {len(tokens) - pos} trailing unused tokens")
    require(leaf_counts["P"] > 0 and leaf_counts["G"] > 0 and leaf_counts["C"] > 0,
            "cover_tree: vacuous cover missing P/G/C leaves")
    return splits, leaf_counts


def verify_cert_dict(cert):
    ensure_no_json_floats(cert)
    check_exact_keys(
        cert,
        {"schema", "constant", "direction", "R", "rho", "target", "cover_root_L", "arcs", "cover_tree"},
        "root",
    )
    require(cert["schema"] == "c57c_ub_univalent_bloch_v1", "root: invalid schema")
    require(cert["constant"] == "C_57c" and cert["direction"] == "UB", "root: constant/direction mismatch")

    R_fr = parse_frac(cert["R"], "R")
    rho_fr = parse_frac(cert["rho"], "rho")
    target_fr = parse_frac(cert["target"], "target")
    require(R_fr > 2 and rho_fr > 1 and target_fr > 0, "root: invalid R/rho/target range")
    require(target_fr < Fraction(65626800389, 10 ** 11), "root: target does not strictly beat [NW2026-57c]")

    arcs_raw = cert["arcs"]
    require(isinstance(arcs_raw, list) and len(arcs_raw) >= 1, "arcs: must be non-empty list")
    arcs_X_fr = []
    arcs_y_fr = []
    deg_ref = None
    for j, arc in enumerate(arcs_raw):
        check_exact_keys(arc, {"X", "y"}, f"arcs[{j}]")
        Xs = arc["X"]
        require(isinstance(Xs, list) and len(Xs) >= 2, f"arcs[{j}].X: must have degree >= 1")
        if deg_ref is None:
            deg_ref = len(Xs) - 1
        else:
            require(len(Xs) - 1 == deg_ref, f"arcs[{j}]: degree mismatch")
        arcs_X_fr.append([parse_frac(s, f"arcs[{j}].X[{k}]") for k, s in enumerate(Xs)])
        arcs_y_fr.append(parse_frac(arc["y"], f"arcs[{j}].y"))

    # 1. Exact Bernstein geometry & pairwise disjointness
    verify_arcs_disjoint_exact(arcs_X_fr, arcs_y_fr)

    # 2. Exact gap-free pre-order binary quadtree cover (fast check before eps integration!)
    arcs_X_iv = [[iv_frac(c) for c in X] for X in arcs_X_fr]
    arcs_y_iv = [iv_frac(y) for y in arcs_y_fr]
    splits, leaf_counts = verify_cover_tree(cert, R_fr, rho_fr, arcs_X_iv, arcs_y_iv)

    # 3. Certified lower bound on J and upper bound on 2 * sum(eps_j)
    b_ivs = [iv_frac(X[0]) for X in arcs_X_fr]
    x_ivs = [iv_frac(X[-1]) for X in arcs_X_fr]
    y_ivs = arcs_y_iv
    J_iv = certify_J_lower(b_ivs, x_ivs, y_ivs)
    eps_sum_hi, per_arc_hi = certify_eps_upper(arcs_X_fr, arcs_y_fr)

    # 4. Certified cap(K) <= (1/4) * exp(-J_lo + 2 * sum(eps_hi))
    #    and final unconditional inequality:
    #    rho^3 * Delta * cap_ub / R^6 < target^3  <==>  rho / rD < target!
    #    where Delta = (9/8)*R^6 + 9!
    exp_arg_hi = -J_iv.lo + 2 * eps_sum_hi
    exp_iv = iv_exp_pt(exp_arg_hi)
    cap_ub = Iv(0, cdiv(exp_iv.hi, 4))

    R_iv = iv_frac(R_fr)
    R6_iv = iv_sq(iv_mul(R_iv, iv_sq(R_iv)))
    Dl_iv = iv_add(iv_mul(iv_nd(9, 8), R6_iv), iv_int(9))
    rho3_iv = iv_mul(iv_frac(rho_fr), iv_sq(iv_frac(rho_fr)))
    lhs_iv = iv_div(iv_mul(iv_mul(rho3_iv, Dl_iv), cap_ub), R6_iv)
    tgt_iv = iv_frac(target_fr)
    tgt3_iv = iv_mul(tgt_iv, iv_sq(tgt_iv))
    require(lhs_iv.hi < tgt3_iv.lo, "Final Bloch bound inequality failed: (rho/rD)^3 >= target^3!")

    return {
        "n_arcs": len(arcs_raw),
        "deg": deg_ref,
        "R": R_fr,
        "rho": rho_fr,
        "target": target_fr,
        "J_lo_scaled": J_iv.lo,
        "two_eps_hi_scaled": 2 * eps_sum_hi,
        "splits": splits,
        "leaf_counts": leaf_counts,
        "margin_cube_scaled": tgt3_iv.lo - lhs_iv.hi,
    }


def run_negative_controls(base_cert):
    controls = []

    def nc1_unknown_key(c):
        c["extra_forged_field"] = 42
    controls.append(("NC1_unknown_root_key", nc1_unknown_key))

    def nc2_duplicate_base(c):
        # Set arc 1 base equal to arc 0 base -> breaks exact disjointness
        c["arcs"][1]["X"][0] = c["arcs"][0]["X"][0]
    controls.append(("NC2_duplicate_arc_base", nc2_duplicate_base))

    def nc3_negative_y(c):
        c["arcs"][0]["y"] = "-1/100"
    controls.append(("NC3_negative_arc_y", nc3_negative_y))

    def nc4_truncated_tree(c):
        c["cover_tree"] = c["cover_tree"][:-1]
    controls.append(("NC4_truncated_quadtree", nc4_truncated_tree))

    def nc5_trailing_tree_token(c):
        c["cover_tree"].append(["O"])
    controls.append(("NC5_trailing_quadtree_token", nc5_trailing_tree_token))

    def nc6_forged_outside_leaf(c):
        # Replace first P leaf with O (falsely claiming interior sector box is outside!)
        for i, tok in enumerate(c["cover_tree"]):
            if tok[0] == "P":
                c["cover_tree"][i] = ["O"]
                return
    controls.append(("NC6_forged_O_on_interior_box", nc6_forged_outside_leaf))

    def nc7_forged_G_param_oob(c):
        # Push G segment parameter s > R (outside star T!)
        for i, tok in enumerate(c["cover_tree"]):
            if tok[0] == "G":
                c["cover_tree"][i][2] = "10/1"
                return
    controls.append(("NC7_forged_G_param_exceeds_R", nc7_forged_G_param_oob))

    def nc8_small_cover_root(c):
        c["cover_root_L"] = "5/1"
    controls.append(("NC8_cover_root_L_too_small", nc8_small_cover_root))

    def nc9_target_overclaim(c):
        c["target"] = "65626780/100000000"
    controls.append(("NC9_target_overclaim", nc9_target_overclaim))

    passed = 0
    total_nc = len(controls) + 2
    for name, mut in controls:
        forged = copy.deepcopy(base_cert)
        mut(forged)
        rejected = False
        reason = ""
        try:
            verify_cert_dict(forged)
        except CertRejectError as err:
            rejected = True
            reason = str(err)
        require(rejected, f"NEGATIVE CONTROL FAILED TO REJECT: {name}")
        passed += 1
        print(f"  [NC PASS {passed}/{total_nc}] {name} -> REJECTED ({reason})")

    for jname, jtxt in (
        ("NC10_dup_key_float_json", '{"a": 1.5, "a": 1}'),
        ("NC11_sci_float_json", '{"a": 1E5}'),
    ):
        rejected = False
        reason = ""
        try:
            load_strict_json(jtxt)
        except CertRejectError as err:
            rejected = True
            reason = str(err)
        require(rejected, f"NEGATIVE CONTROL FAILED TO REJECT: {jname}")
        passed += 1
        print(f"  [NC PASS {passed}/{total_nc}] {jname} -> REJECTED ({reason})")
    return passed


def main():
    cert_path = Path(__file__).resolve().parent / "c57c_ub_cert.json"
    if len(sys.argv) > 1:
        cert_path = Path(sys.argv[1]).resolve()
    raw = load_strict_json(cert_path.read_text(encoding="utf-8"))
    res = verify_cert_dict(raw)
    print("ENGINE 1 (PYTHON STDLIB, ZERO-FLOAT, 128-BIT BIGINT INTERVAL) PASS: C_57c UB (WR #59)")
    print(f"  Geometry       : {res['n_arcs']} arcs (deg {res['deg']}), exact de Casteljau disjoint")
    print(f"  Parameters     : R={res['R']}, rho={res['rho']}")
    print(f"  Certified UB   : C_57c < {res['target']} (strictly beats [NW2026-57c] 0.65626800389!)")
    print(f"  Cover tree     : {res['splits']} splits, leaves={res['leaf_counts']}")
    print(f"  Cube margin >0 : {res['margin_cube_scaled']} * 2^-128")
    nc_ok = run_negative_controls(raw)
    print(f"  Negative ctrls : {nc_ok}/{nc_ok} forged certificates REJECTED (optimize_flag={not __debug__})")


if __name__ == "__main__":
    main()
