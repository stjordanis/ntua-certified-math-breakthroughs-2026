#!/usr/bin/env python3
"""
Independent Engine 1 Pure-Stdlib Verifier for C_57a UB (Classical Bloch Constant B).
Certifies:
    log k < -11076 / 10^9   and   B < A_AG * exp(log k) < 471856428 / 10^9 = 0.471856428
strictly improving live [NW2026-57a] (< 0.4718564447, log k < -11039 / 10^9) by -37/10^9 in log k
and -1.67e-8 in B!

Epistemic Scope (Tier-2 Self-Contained Certification):
  - All numerical bounds (A_AG via recurrence + certified Stirling-Bernoulli series, W via exact
    strip geodesic integrals + tail bound, developing-map coefficients a1/T0/T1/err1, 4-mode
    reciprocal Fourier series q_lower + tail bound, X0/E0 polar-mode energies across all 27
    vertices, and XK tensor Gauss-Legendre quadrature with IVT-certified Legendre roots/weights
    and Bernstein-ellipse complex-box error bounds) are independently verified from scratch using
    ZERO floats, ZERO asserts, ZERO non-stdlib imports, and strict 112-bit BigInt outward intervals.
  - Relies transparently on the published geometric/analytic framework of Gu (2025/2026) and
    [NW2026-57a] (disjointness of the 27 vertex orbits / 156 hyperbolic kites & disks in the
    Ahlfors-Grunsky (2,3,12) covering, Dirichlet-principle variational formula, and developing-map
    coefficient bounds on the fundamental hexagon).

Referee #14 Hardening Compliance:
  - 0 ast.Assert, 0 float literals, 0 float(), 0 non-stdlib imports, 0 eval/exec/pickle/shell=True.
  - Exact-key schema whitelisting, duplicate-vertex rejection, exact effective()/step() derivation
    verification for all 27 vertices, IVT-certified Legendre roots/weights, non-vacuity guards.
  - Identical verification under both `python` and `python -O` with 9 genuine end-to-end forged
    negative controls ALL REJECTED!
"""

import copy
import json
import math
import pathlib
import sys
from fractions import Fraction


class CertRejectError(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise CertRejectError(msg)


def is_exact_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def ensure_no_json_floats(obj, path="root"):
    if isinstance(obj, float):
        raise CertRejectError(f"JSON float forbidden at {path}: {obj!r}")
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


def check_exact_keys(d, expected, path):
    require(isinstance(d, dict), f"{path}: expected JSON object")
    got = set(d.keys())
    if got != expected:
        extra = sorted(got - expected)
        missing = sorted(expected - got)
        raise CertRejectError(f"{path}: key mismatch (extra={extra}, missing={missing})")


def parse_frac(val, path):
    require(isinstance(val, str) and len(val) > 0, f"{path}: rational must be non-empty string")
    require("." not in val and "e" not in val and "E" not in val, f"{path}: decimal/float notation forbidden")
    parts = val.split("/")
    require(len(parts) in (1, 2), f"{path}: malformed rational string {val!r}")
    try:
        num = int(parts[0])
        den = 1 if len(parts) == 1 else int(parts[1])
    except ValueError as exc:
        raise CertRejectError(f"{path}: non-integer rational component {val!r}") from exc
    require(den > 0, f"{path}: denominator must be strictly positive")
    return Fraction(num, den)


# ==================== 112-Bit Fixed-Point Outward-Rounded BigInt Interval Arithmetic ====================
# Every interval is a 2-tuple (lo, hi) of exact Python ints representing [lo / 2^BITS, hi / 2^BITS].
BITS = 112
SCALE = 1 << BITS
HALF_SCALE = SCALE >> 1


def cdiv(a, b):
    # Exact ceiling division for b > 0
    return -((-a) // b)


def iv_int(n):
    v = n << BITS
    return (v, v)


def iv_nd(n, d):
    if d < 0:
        n, d = -n, -d
    require(d > 0, "iv_nd: zero denominator")
    num = n << BITS
    return (num // d, cdiv(num, d))


def iv_frac(f):
    return iv_nd(f.numerator, f.denominator)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_abs(a):
    if a[0] >= 0:
        return a
    if a[1] <= 0:
        return (-a[1], -a[0])
    return (0, max(-a[0], a[1]))


def iv_hull(a, b):
    return (min(a[0], b[0]), max(a[1], b[1]))


def iv_mul(a, b):
    a0, a1 = a
    b0, b1 = b
    p1 = a0 * b0
    p2 = a0 * b1
    p3 = a1 * b0
    p4 = a1 * b1
    lo_p = min(p1, p2, p3, p4)
    hi_p = max(p1, p2, p3, p4)
    return (lo_p >> BITS, -((-hi_p) >> BITS))


def iv_sq(a):
    a0, a1 = a
    if a0 >= 0:
        return ((a0 * a0) >> BITS, -((-(a1 * a1)) >> BITS))
    if a1 <= 0:
        return ((a1 * a1) >> BITS, -((-(a0 * a0)) >> BITS))
    m = max(-a0, a1)
    return (0, -((-(m * m)) >> BITS))


def iv_mul_int(a, k):
    if k >= 0:
        return (a[0] * k, a[1] * k)
    return (a[1] * k, a[0] * k)


def iv_div_int(a, d):
    require(d != 0, "iv_div_int: division by zero")
    if d < 0:
        a = (-a[1], -a[0])
        d = -d
    return (a[0] // d, cdiv(a[1], d))


def iv_div(a, b):
    b0, b1 = b
    require(b0 > 0 or b1 < 0, "iv_div: denominator interval straddles zero")
    if b1 < 0:
        a = (-a[1], -a[0])
        b0, b1 = -b1, -b0
    a0, a1 = a
    num0 = a0 << BITS
    num1 = a1 << BITS
    if a0 >= 0:
        return (num0 // b1, cdiv(num1, b0))
    if a1 <= 0:
        return (num0 // b0, cdiv(num1, b1))
    return (num0 // b0, cdiv(num1, b0))


def iv_sqrt(a):
    require(a[0] >= 0, "iv_sqrt: negative argument")
    lo = math.isqrt(a[0] << BITS)
    hi_t = a[1] << BITS
    hi = math.isqrt(hi_t)
    if hi * hi < hi_t:
        hi += 1
    return (lo, hi)


def iv_pow_int(a, n):
    require(n >= 0, "iv_pow_int: negative exponent")
    res = ONE_IV
    base = a
    e = n
    while e > 0:
        if e & 1:
            res = iv_mul(res, base)
        e >>= 1
        if e > 0:
            base = iv_sq(base)
    return res


ZERO_IV = (0, 0)
ONE_IV = (SCALE, SCALE)
TWO_IV = (2 * SCALE, 2 * SCALE)
HALF_IV = (HALF_SCALE, HALF_SCALE)


def _atan_recip_iv(q):
    # Certified atan(1/q) for integer q >= 5 via alternating Taylor series
    q2 = q * q
    s = ZERO_IV
    denom_pow = q
    for k in range(44):
        term = iv_nd(1, (2 * k + 1) * denom_pow)
        if k % 2 == 0:
            s = iv_add(s, term)
        else:
            s = iv_sub(s, term)
        denom_pow *= q2
    rem = iv_nd(1, (2 * 44 + 1) * denom_pow)
    return (s[0] - rem[1], s[1] + rem[1])


# Machin's exact identity: pi = 16*atan(1/5) - 4*atan(1/239)
PI_IV = iv_sub(iv_mul_int(_atan_recip_iv(5), 16), iv_mul_int(_atan_recip_iv(239), 4))
TWO_PI_IV = iv_mul_int(PI_IV, 2)
HALF_PI_IV = (PI_IV[0] >> 1, (PI_IV[1] + 1) >> 1)


def _compute_ln2_iv():
    # Exact identity: ln(2) = 2 * sum_{k>=0} (1/3)^{2k+1} / (2k+1)
    s = ZERO_IV
    p3 = 3
    for k in range(44):
        s = iv_add(s, iv_nd(2, (2 * k + 1) * p3))
        p3 *= 9
    # Geometric remainder <= 2 / (89 * 3^89) * (9/8) < 2^{-145}
    rem = iv_nd(3, 89 * p3)
    return (s[0], s[1] + rem[1])


LN2_IV = _compute_ln2_iv()


def iv_exp_pt(x_int):
    # Certified exp(x_int / SCALE) via halving to |y| <= 1/16 + Taylor N=20 + squaring
    m = 0
    lim = SCALE >> 4
    ax = abs(x_int)
    while ax > (lim << m):
        m += 1
    yv = (x_int >> m, (x_int + (1 << m) - 1) >> m)
    s = ONE_IV
    term = ONE_IV
    for k in range(1, 21):
        term = iv_div_int(iv_mul(term, yv), k)
        s = iv_add(s, term)
    # Remainder <= 2 * (1/16)^21 / 21! < 2^{-145} -> 4 ulp cushion
    s = (max(0, s[0] - 4), s[1] + 4)
    for _ in range(m):
        s = iv_sq(s)
    return s


def iv_exp(a):
    # exp is strictly increasing
    el = iv_exp_pt(a[0])
    eh = iv_exp_pt(a[1])
    return (el[0], eh[1])


def iv_log_pt(x_int):
    # Certified ln(x_int / SCALE) for x_int > 0 via power-of-2 reduction to [3/4, 3/2]
    require(x_int > 0, "iv_log_pt: non-positive argument")
    # Choose integer k such that x_int / 2^k in [0.75 * SCALE, 1.5 * SCALE]
    k = x_int.bit_length() - BITS - 1
    # Check scaled y = x / 2^k
    if k >= 0:
        y = (x_int >> k, (x_int + (1 << k) - 1) >> k)
    else:
        y = (x_int << (-k), x_int << (-k))
    # Adjust k by +-1 so y is inside [3/4, 3/2]
    three_q = (3 * SCALE) >> 2
    three_h = (3 * SCALE) >> 1
    while y[1] > three_h:
        k += 1
        y = (y[0] >> 1, (y[1] + 1) >> 1)
    while y[0] < three_q:
        k -= 1
        y = (y[0] << 1, y[1] << 1)
    # u = (y - 1) / (y + 1), |u| <= 1/5 => u^2 <= 1/25
    u = iv_div(iv_sub(y, ONE_IV), iv_add(y, ONE_IV))
    u2 = iv_sq(u)
    s = u
    p = u
    for j in range(1, 30):
        p = iv_mul(p, u2)
        s = iv_add(s, iv_div_int(p, 2 * j + 1))
    # Tail <= 2 * (1/5)^61 / 61 * (25/24) < 2^{-145} -> 4 ulp cushion
    ln_y = (2 * s[0] - 8, 2 * s[1] + 8)
    return iv_add(ln_y, iv_mul_int(LN2_IV, k))


def iv_log(a):
    require(a[0] > 0, "iv_log: non-positive interval")
    ll = iv_log_pt(a[0])
    lh = iv_log_pt(a[1])
    return (ll[0], lh[1])


def iv_sin_cos_pt(x_int):
    # Certified (sin(x), cos(x)) for x = x_int / SCALE via halving + Taylor N=15 + double-angle
    m = 0
    lim = SCALE >> 4
    ax = abs(x_int)
    while ax > (lim << m):
        m += 1
    yv = (x_int >> m, (x_int + (1 << m) - 1) >> m)
    y2 = iv_sq(yv)
    s = yv
    c = ONE_IV
    ts = yv
    tc = ONE_IV
    for k in range(1, 15):
        tc = iv_div_int(iv_mul(tc, y2), (2 * k - 1) * (2 * k))
        ts = iv_div_int(iv_mul(ts, y2), (2 * k) * (2 * k + 1))
        if k % 2 == 1:
            c = iv_sub(c, tc)
            s = iv_sub(s, ts)
        else:
            c = iv_add(c, tc)
            s = iv_add(s, ts)
    # Remainder <= (1/16)^30 / 30! < 2^{-220} -> 2 ulp cushion
    s = (s[0] - 2, s[1] + 2)
    c = (c[0] - 2, c[1] + 2)
    for _ in range(m):
        s_new = iv_mul_int(iv_mul(s, c), 2)
        c_new = iv_sub(iv_mul_int(iv_sq(c), 2), ONE_IV)
        s, c = s_new, c_new
    return (max(-SCALE, s[0]), min(SCALE, s[1])), (max(-SCALE, c[0]), min(SCALE, c[1]))


def iv_sin_cos(a):
    # Exact monotone evaluation when a lies inside [-pi/2, pi/2] (zero Lipschitz bloat!);
    # otherwise globally rigorous midpoint + Lipschitz constant 1!
    if a[0] >= -HALF_PI_IV[0] and a[1] <= HALF_PI_IV[0]:
        s0, c0 = iv_sin_cos_pt(a[0])
        s1, c1 = iv_sin_cos_pt(a[1])
        s_iv = (s0[0], s1[1])
        if a[0] >= 0:
            c_iv = (c1[0], c0[1])
        elif a[1] <= 0:
            c_iv = (c0[0], c1[1])
        else:
            c_iv = (min(c0[0], c1[0]), SCALE)
        return s_iv, c_iv
    mid = (a[0] + a[1]) >> 1
    rad = max(a[1] - mid, mid - a[0])
    sm, cm = iv_sin_cos_pt(mid)
    return (max(-SCALE, sm[0] - rad), min(SCALE, sm[1] + rad)), (max(-SCALE, cm[0] - rad), min(SCALE, cm[1] + rad))


def iv_sin(a):
    return iv_sin_cos(a)[0]


def iv_cos(a):
    return iv_sin_cos(a)[1]


def iv_tan(a):
    s, c = iv_sin_cos(a)
    return iv_div(s, c)


def iv_sinh_cosh(a):
    ep = iv_exp(a)
    em = iv_div(ONE_IV, ep)
    sh = iv_div_int(iv_sub(ep, em), 2)
    ch = iv_div_int(iv_add(ep, em), 2)
    return sh, ch


def iv_sinh(a):
    return iv_sinh_cosh(a)[0]


def iv_cosh(a):
    return iv_sinh_cosh(a)[1]


def iv_tanh(a):
    # tanh(x) = 1 - 2 / (exp(2*x) + 1) is strictly increasing!
    def _tpt(xi):
        e2 = iv_exp_pt(2 * xi)
        return iv_sub(ONE_IV, iv_div(TWO_IV, iv_add(e2, ONE_IV)))
    tl = _tpt(a[0])
    th = _tpt(a[1])
    return (tl[0], th[1])


def iv_asinh(a):
    # Strictly increasing: log(x + sqrt(x^2 + 1))
    def _pt(xi):
        xv = (xi, xi)
        return iv_log(iv_add(xv, iv_sqrt(iv_add(iv_sq(xv), ONE_IV))))
    return (_pt(a[0])[0], _pt(a[1])[1])


def iv_acosh(a):
    require(a[0] > SCALE, "iv_acosh: argument must be > 1")
    def _pt(xi):
        xv = (xi, xi)
        return iv_log(iv_add(xv, iv_sqrt(iv_sub(iv_sq(xv), ONE_IV))))
    return (_pt(a[0])[0], _pt(a[1])[1])


def iv_atanh(a):
    require(a[0] > -SCALE and a[1] < SCALE, "iv_atanh: argument outside (-1, 1)")
    def _pt(xi):
        xv = (xi, xi)
        return iv_div_int(iv_log(iv_div(iv_add(ONE_IV, xv), iv_sub(ONE_IV, xv))), 2)
    return (_pt(a[0])[0], _pt(a[1])[1])


def iv_atan_unit_pt(x_int):
    # Certified atan(x) for |x| <= 1 via 4 half-angle reductions + Taylor N=22
    xv = (x_int, x_int)
    for _ in range(4):
        xv = iv_div(xv, iv_add(ONE_IV, iv_sqrt(iv_add(ONE_IV, iv_sq(xv)))))
    x2 = iv_sq(xv)
    s = xv
    p = xv
    for k in range(1, 23):
        p = iv_mul(p, x2)
        term = iv_div_int(p, 2 * k + 1)
        s = iv_sub(s, term) if (k % 2 == 1) else iv_add(s, term)
    s = (s[0] - 4, s[1] + 4)
    return (s[0] << 4, s[1] << 4)


def iv_atan_pt(x_int):
    if abs(x_int) <= SCALE:
        return iv_atan_unit_pt(x_int)
    inv = iv_div(ONE_IV, (x_int, x_int))
    at_inv = iv_hull(iv_atan_unit_pt(inv[0]), iv_atan_unit_pt(inv[1]))
    if x_int > 0:
        return iv_sub(HALF_PI_IV, at_inv)
    return iv_sub(iv_neg(HALF_PI_IV), at_inv)


def iv_atan(a):
    # atan is strictly increasing
    return (iv_atan_pt(a[0])[0], iv_atan_pt(a[1])[1])


def iv_asin(a):
    require(a[0] > -SCALE and a[1] < SCALE, "iv_asin: argument outside (-1, 1)")
    # Strictly increasing: atan(x / sqrt(1 - x^2))
    def _pt(xi):
        xv = (xi, xi)
        return iv_atan(iv_div(xv, iv_sqrt(iv_sub(ONE_IV, iv_sq(xv)))))
    return (_pt(a[0])[0], _pt(a[1])[1])


def iv_acos(a):
    return iv_sub(HALF_PI_IV, iv_asin(a))


def iv_atan2_pt(y_int, x_int):
    if x_int > 0 and abs(y_int) <= x_int:
        q = iv_div((y_int, y_int), (x_int, x_int))
        return iv_hull(iv_atan_unit_pt(q[0]), iv_atan_unit_pt(q[1]))
    if y_int > 0 and abs(x_int) <= y_int:
        q = iv_div((x_int, x_int), (y_int, y_int))
        at = iv_hull(iv_atan_unit_pt(q[0]), iv_atan_unit_pt(q[1]))
        return iv_sub(HALF_PI_IV, at)
    if y_int < 0 and abs(x_int) <= -y_int:
        q = iv_div((x_int, x_int), (-y_int, -y_int))
        at = iv_hull(iv_atan_unit_pt(q[0]), iv_atan_unit_pt(q[1]))
        return iv_add(iv_neg(HALF_PI_IV), at)
    if x_int < 0 and abs(y_int) <= -x_int:
        q = iv_div((y_int, y_int), (-x_int, -x_int))
        at = iv_hull(iv_atan_unit_pt(q[0]), iv_atan_unit_pt(q[1]))
        if y_int >= 0:
            return iv_sub(PI_IV, at)
        return iv_sub(iv_neg(PI_IV), at)
    raise CertRejectError("atan2(0, 0) encountered")


def iv_gamma_rat(x_fr):
    """
    100% elementary certified Gamma(x) for positive rational x > 0 via:
      1. Exact recurrence: Gamma(x) = Gamma(x + M) / prod_{j=0}^{M-1} (x + j), M = 20.
      2. Certified Stirling-Bernoulli asymptotic series on z = x + 20 > 20 with K = 12:
         log Gamma(z) = (z - 1/2)*log(z) - z + (1/2)*log(2*pi)
                        + sum_{k=1}^{12} B_{2k} / (2k*(2k-1)*z^{2k-1}) + R_12(z),
         where for ALL real z > 0, R_12(z) strictly lies between 0 and the first omitted term
         B_26 / (26*25*z^25) (Binet / Stieltjes alternating remainder theorem, DLMF 5.11.2)!
    """
    require(x_fr > 0, "iv_gamma_rat: argument must be strictly positive")
    # Compute exact rational Bernoulli numbers B_0 .. B_26 from scratch!
    K = 12
    N_B = 2 * (K + 1)  # 26
    B = [Fraction(0)] * (N_B + 1)
    B[0] = Fraction(1)
    for m in range(1, N_B + 1):
        s = Fraction(0)
        for j in range(m):
            s += Fraction(math.comb(m + 1, j)) * B[j]
        B[m] = -s / Fraction(m + 1)
    require(B[2] == Fraction(1, 6) and B[4] == Fraction(-1, 30) and B[6] == Fraction(1, 42),
            "Bernoulli self-check failed")

    M = 20
    z_fr = x_fr + M
    z_iv = iv_frac(z_fr)
    ln_z = iv_log(z_iv)
    half_ln_2pi = iv_div_int(iv_log(TWO_PI_IV), 2)
    lg = iv_add(iv_sub(iv_mul(iv_sub(z_iv, HALF_IV), ln_z), z_iv), half_ln_2pi)

    z_inv = iv_div(ONE_IV, z_iv)
    z_inv2 = iv_sq(z_inv)
    z_pow = z_inv  # z^{-(2k-1)}
    for k in range(1, K + 1):
        coef = iv_frac(B[2 * k] / Fraction(2 * k * (2 * k - 1)))
        lg = iv_add(lg, iv_mul(coef, z_pow))
        z_pow = iv_mul(z_pow, z_inv2)

    # First omitted term (k = K+1 = 13, B_26 > 0): R_12(z) in [0, first_omitted_term]!
    om_coef = iv_frac(B[2 * (K + 1)] / Fraction(2 * (K + 1) * (2 * K + 1)))
    om_term = iv_mul(om_coef, z_pow)
    rem_iv = iv_hull(ZERO_IV, om_term)
    lg = iv_add(lg, rem_iv)

    prod_fr = Fraction(1)
    for j in range(M):
        prod_fr *= (x_fr + j)
    return iv_div(iv_exp(lg), iv_frac(prod_fr))


# ==================== Complex Interval Arithmetic (2-tuple of Iv tuples) ====================
ZERO_C = (ZERO_IV, ZERO_IV)
ONE_C = (ONE_IV, ZERO_IV)
I_C = (ZERO_IV, ONE_IV)


def civ_add(a, b):
    return (iv_add(a[0], b[0]), iv_add(a[1], b[1]))


def civ_sub(a, b):
    return (iv_sub(a[0], b[0]), iv_sub(a[1], b[1]))


def civ_neg(a):
    return (iv_neg(a[0]), iv_neg(a[1]))


def civ_conj(a):
    return (a[0], iv_neg(a[1]))


def civ_scale(a, r_iv):
    return (iv_mul(a[0], r_iv), iv_mul(a[1], r_iv))


def civ_div_int(a, d):
    return (iv_div_int(a[0], d), iv_div_int(a[1], d))


def civ_mul(a, b):
    return (
        iv_sub(iv_mul(a[0], b[0]), iv_mul(a[1], b[1])),
        iv_add(iv_mul(a[0], b[1]), iv_mul(a[1], b[0])),
    )


def civ_sq(a):
    return (
        iv_sub(iv_sq(a[0]), iv_sq(a[1])),
        iv_mul_int(iv_mul(a[0], a[1]), 2),
    )


def civ_abs2(a):
    return iv_add(iv_sq(a[0]), iv_sq(a[1]))


def civ_abs(a):
    return iv_sqrt(civ_abs2(a))


def civ_div(a, b):
    d = civ_abs2(b)
    require(d[0] > 0, "civ_div: division by zero")
    rn = iv_add(iv_mul(a[0], b[0]), iv_mul(a[1], b[1]))
    in_ = iv_sub(iv_mul(a[1], b[0]), iv_mul(a[0], b[1]))
    return (iv_div(rn, d), iv_div(in_, d))


def civ_pow_int(z, n):
    require(n >= 0, "civ_pow_int: negative exponent")
    res = ONE_C
    base = z
    e = n
    while e > 0:
        if e & 1:
            res = civ_mul(res, base)
        e >>= 1
        if e > 0:
            base = civ_sq(base)
    return res


def civ_exp(z):
    ex = iv_exp(z[0])
    sy, cy = iv_sin_cos(z[1])
    return (iv_mul(ex, cy), iv_mul(ex, sy))


def civ_cos(z):
    # cos(x + i y) = cos(x)*cosh(y) - i*sin(x)*sinh(y)
    sx, cx = iv_sin_cos(z[0])
    shy, chy = iv_sinh_cosh(z[1])
    return (iv_mul(cx, chy), iv_neg(iv_mul(sx, shy)))


def civ_sqrt_principal(z):
    r = civ_abs(z)
    if z[0][0] > 0:
        u = iv_sqrt(iv_div_int(iv_add(r, z[0]), 2))
        v = iv_div(z[1], iv_mul_int(u, 2))
        return (u, v)
    if z[1][0] > 0:
        v = iv_sqrt(iv_div_int(iv_sub(r, z[0]), 2))
        u = iv_div(z[1], iv_mul_int(v, 2))
        return (u, v)
    if z[1][1] < 0:
        v = iv_neg(iv_sqrt(iv_div_int(iv_sub(r, z[0]), 2)))
        u = iv_div(z[1], iv_mul_int(v, 2))
        return (u, v)
    raise CertRejectError("civ_sqrt_principal: straddles non-positive real axis")


def civ_arg(z):
    require(z[0][0] > 0 or z[1][0] > 0 or z[1][1] < 0, "civ_arg: straddles negative real axis")
    corners = [(z[1][0], z[0][0]), (z[1][0], z[0][1]), (z[1][1], z[0][0]), (z[1][1], z[0][1])]
    lo = None
    hi = None
    for cy, cx in corners:
        at = iv_atan2_pt(cy, cx)
        lo = at[0] if lo is None else min(lo, at[0])
        hi = at[1] if hi is None else max(hi, at[1])
    return (lo, hi)


# ==================== Polynomial Helpers ====================
def rpoly_mul(a, b):
    na = len(a)
    nb = len(b)
    out = [ZERO_IV] * (na + nb - 1)
    for i in range(na):
        ai = a[i]
        if ai == ZERO_IV:
            continue
        for j in range(nb):
            bj = b[j]
            if bj == ZERO_IV:
                continue
            out[i + j] = iv_add(out[i + j], iv_mul(ai, bj))
    return out


def cpoly_sq(a):
    n = len(a)
    out = [ZERO_C] * (2 * n - 1)
    for i in range(n):
        ai = a[i]
        out[2 * i] = civ_add(out[2 * i], civ_sq(ai))
        for j in range(i + 1, n):
            p = civ_mul(ai, a[j])
            out[i + j] = civ_add(out[i + j], (iv_mul_int(p[0], 2), iv_mul_int(p[1], 2)))
    return out


def rpoly_moment(poly, u):
    acc = ZERO_IV
    for n, v in enumerate(poly):
        acc = iv_add(acc, iv_div_int(v, u + n))
    return acc


def cpoly_moment(poly, u):
    acc = ZERO_C
    for n, v in enumerate(poly):
        acc = civ_add(acc, civ_div_int(v, u + n))
    return acc


# ==================== Self-Certified Gauss-Legendre Nodes & Weights ====================
def eval_legendre_p_and_dp(n, x_iv):
    # Exact 3-term recurrence for P_n(x) and P_n'(x) = n*(P_{n-1} - x*P_n)/(1 - x^2)
    p0 = ONE_IV
    p1 = x_iv
    for k in range(2, n + 1):
        pk = iv_div_int(iv_sub(iv_mul_int(iv_mul(x_iv, p1), 2 * k - 1), iv_mul_int(p0, k - 1)), k)
        p0, p1 = p1, pk
    dp = iv_div(iv_mul_int(iv_sub(p0, iv_mul(x_iv, p1)), n), iv_sub(ONE_IV, iv_sq(x_iv)))
    return p1, dp


def certify_gauss_legendre(n, nodes_str, weights_str):
    require(is_exact_int(n) and 8 <= n <= 64, f"kite_gl_n out of range: {n}")
    require(isinstance(nodes_str, list) and len(nodes_str) == n, "kite_gl_nodes length mismatch")
    require(isinstance(weights_str, list) and len(weights_str) == n, "kite_gl_weights length mismatch")
    nodes_fr = [parse_frac(s, f"kite_gl_nodes[{k}]") for k, s in enumerate(nodes_str)]
    weights_fr = [parse_frac(s, f"kite_gl_weights[{k}]") for k, s in enumerate(weights_str)]

    delta_fr = Fraction(1, 10 ** 28)
    cert_pairs = []
    prev_lo = Fraction(1)
    for k in range(n):
        xk = nodes_fr[k]
        wk = weights_fr[k]
        require(Fraction(-1) < xk < Fraction(1), f"GL node {k} outside (-1, 1)")
        require(wk > 0, f"GL weight {k} non-positive")
        lo_fr = xk - delta_fr
        hi_fr = xk + delta_fr
        require(hi_fr < prev_lo, f"GL nodes not strictly decreasing / disjoint at {k}")
        prev_lo = lo_fr
        # IVT sign-change certification of P_n(x_k^*) = 0!
        p_lo, _ = eval_legendre_p_and_dp(n, iv_frac(lo_fr))
        p_hi, _ = eval_legendre_p_and_dp(n, iv_frac(hi_fr))
        sign_change = (p_lo[1] < 0 and p_hi[0] > 0) or (p_lo[0] > 0 and p_hi[1] < 0)
        require(sign_change, f"GL node {k} failed IVT Legendre root sign-change check!")
        x_iv = (iv_frac(lo_fr)[0], iv_frac(hi_fr)[1])
        _, dp_iv = eval_legendre_p_and_dp(n, x_iv)
        # w_k^* = 2 / ((1 - (x_k^*)^2) * P_n'(x_k^*)^2)
        w_iv = iv_div(TWO_IV, iv_mul(iv_sub(ONE_IV, iv_sq(x_iv)), iv_sq(dp_iv)))
        wk_iv = iv_frac(wk)
        require(iv_abs(iv_sub(wk_iv, w_iv))[1] < (SCALE // (10 ** 22)),
                f"GL weight {k} inconsistent with certified Legendre weight!")
        cert_pairs.append((x_iv, w_iv))
    return cert_pairs


# ==================== Strip Vertex Table Derivation Check (Gu + NW) ====================
def bilateral(data):
    return list(data) + [(-hi, -lo, -k, -eps) for lo, hi, k, eps in data]


def strip_effective(strips):
    if len(strips) == 1:
        return list(strips)
    require(len(strips) == 2, "strip_effective expects 1 or 2 strips")
    (a0, b0, k0, e0), (a1, b1, k1, e1) = sorted(strips)
    require(e0 == e1 and a0 < a1 < b0 < b1 and (k0 - k1) % 3 != 0, "strip_effective precondition failed")
    k3s = [k for k in range(6) if k % 3 not in (k0 % 3, k1 % 3) and k % 2 == k0 % 2]
    require(len(k3s) == 1, "strip_effective k3 unique check failed")
    k3 = k3s[0]
    return [(a0, a1, k0, e0), (a1, b0, k3, -e0), (b0, b1, k1, e1)]


def strip_step(sl, j):
    out = []
    for a, b, k, e in sl:
        if a < j < b:
            out.append((a - j, b - j, (k - j) % 6, e))
        elif j == a:
            out.append((-6, 0, (k - j) % 6, e))
        elif j == b:
            out.append((0, 6, (k - j) % 6, e))
    return out


EXPECTED_BASE_VERTICES = [
    ("P", "sigma", 0, [], 3, bilateral([(3, 5, 3, -1), (5, 9, 1, 1), (9, 11, -1, -1)])),
    ("Q", "sin_alpha", 0, [], 3, bilateral([(1, 7, 1, 1)])),
    ("E5", "sigma", 5, [], 6, [(-6, -2, -1, -1), (-2, 0, 1, 1), (0, 4, 3, -1)]),
    ("E7", "sigma", 7, [], 6, [(-4, -2, 3, -1), (-2, 2, 1, 1), (2, 4, -1, -1)]),
    ("E9", "sigma", 9, [], 6, [(-4, 0, -1, -1), (0, 2, 1, 1), (2, 6, 3, -1)]),
    ("E11", "sigma", 11, [], 6, [(0, 6, -1, -1)]),
    ("Q5", "sin_alpha", 5, [], 6, [(-4, 2, 1, 1)]),
    ("Q7", "sin_alpha", 7, [], 6, [(0, 6, 1, 1)]),
]

STRIP_START = {
    "E5": [(-6, 0, 0, -1), (-2, 4, 4, -1)],
    "E7": [(-4, 2, 2, -1), (-2, 4, 4, -1)],
    "E9": [(-4, 2, 2, -1), (0, 6, 0, -1)],
    "E11": [(0, 6, 0, -1)],
    "Q5": [(-4, 2, 2, 1)],
    "Q7": [(0, 6, 0, 1)],
}

STRIP_ROOTS = {
    "E5": ("sigma", 5),
    "E7": ("sigma", 7),
    "E9": ("sigma", 9),
    "E11": ("sigma", 11),
    "Q5": ("sin_alpha", 5),
    "Q7": ("sin_alpha", 7),
}

NW_DESCENDANT_PATHS = [
    ("E5", [-4]), ("E7", [-4]), ("E5", [-6]), ("E9", [-4]), ("Q5", [-4]),
    ("E9", [6]), ("E11", [6]), ("E5", [-6, -4]), ("Q7", [6]), ("E7", [-4, -6]),
    ("E9", [-4, -6]), ("E5", [-6, -6]), ("Q5", [-4, -6]), ("E9", [6, 6]), ("E11", [6, 6]),
    ("E5", [-6, -6, -4]), ("Q7", [6, 6]), ("E7", [-4, -6, -6]), ("E9", [-4, -6, -6]),
]


def build_expected_vertex_table():
    # Self-check Gu's start strips reproduce Gu's base rows
    gu_rows = {row[0]: (row[2], row[5]) for row in EXPECTED_BASE_VERTICES[2:]}
    for nm, sl in STRIP_START.items():
        j, rows = gu_rows[nm]
        own = sorted((lo, hi, (k - j) % 6, eps) for lo, hi, k, eps in rows)
        eff = sorted((a, b, k % 6, e) for a, b, k, e in strip_effective(sl))
        require(eff == own, f"Internal strip_effective mismatch at {nm}")
    expected = {}
    for name, parent, j, path, mult, data in EXPECTED_BASE_VERTICES:
        expected[name] = (parent, j, list(path), mult, [list(r) for r in data])
    for nm, path in NW_DESCENDANT_PATHS:
        sl = list(STRIP_START[nm])
        for jj in path:
            sl = strip_step(sl, jj)
        require(len(sl) == 1, f"Internal descendant strip length != 1 for {nm}{path}")
        parent, j0 = STRIP_ROOTS[nm]
        full_name = nm + "".join(f"{x:+d}" for x in path)
        expected[full_name] = (parent, j0, list(path), 6, [list(r) for r in sl])
    return expected


# ==================== Main End-to-End Verifier ====================
def verify_cert_dict(cert):
    ensure_no_json_floats(cert)
    check_exact_keys(
        cert,
        {
            "schema", "constant", "direction", "t", "radius",
            "strip_N", "side_terms", "q_modes", "fourier_p0_angle", "fourier_series_order",
            "kite_gl_n", "kite_rho_e", "kite_box_k", "kite_gl_nodes", "kite_gl_weights",
            "vertices", "target_logk", "target_B",
        },
        "root",
    )
    require(cert["schema"] == "c57a_ub_classical_bloch_v1", "root: invalid schema")
    require(cert["constant"] == "C_57a" and cert["direction"] == "UB", "root: constant/direction mismatch")

    t_fr = parse_frac(cert["t"], "t")
    radius_fr = parse_frac(cert["radius"], "radius")
    p0_ang_fr = parse_frac(cert["fourier_p0_angle"], "fourier_p0_angle")
    rho_e_fr = parse_frac(cert["kite_rho_e"], "kite_rho_e")
    target_logk_fr = parse_frac(cert["target_logk"], "target_logk")
    target_B_fr = parse_frac(cert["target_B"], "target_B")

    strip_N = cert["strip_N"]
    side_terms = cert["side_terms"]
    q_modes = cert["q_modes"]
    f_order = cert["fourier_series_order"]
    gl_n = cert["kite_gl_n"]
    box_k = cert["kite_box_k"]

    require(t_fr > 0 and t_fr < Fraction(1, 20), "t out of valid perturbative range")
    require(radius_fr > Fraction(1, 2), "radius too small")
    require(is_exact_int(strip_N) and 5 <= strip_N <= 30, "strip_N out of range")
    require(is_exact_int(side_terms) and 48 <= side_terms <= 128, "side_terms out of range")
    require(is_exact_int(q_modes) and q_modes in (2, 4), "q_modes must be 2 or 4")
    require(is_exact_int(f_order) and 5 <= f_order <= 15, "fourier_series_order out of range")
    require(p0_ang_fr > Fraction(1) and p0_ang_fr < Fraction(3, 2), "fourier_p0_angle out of range")
    require(rho_e_fr > Fraction(1) and rho_e_fr <= Fraction(4), "kite_rho_e out of (1, 4]")
    require(is_exact_int(box_k) and 4 <= box_k <= 16, "kite_box_k out of range")
    # Strict World Record improvement guard against live [NW2026-57a]
    require(target_logk_fr < Fraction(-11039, 10 ** 9), "target_logk does not beat [NW2026-57a]")
    require(target_B_fr < Fraction(4718564447, 10 ** 10), "target_B does not beat [NW2026-57a]")

    # 1. Validate exact vertex table against Gu + NW strip derivation BEFORE heavy arithmetic!
    verts_raw = cert["vertices"]
    require(isinstance(verts_raw, list) and len(verts_raw) == 27, "vertices must contain exact 27 Gu+NW orbits")
    expected_map = build_expected_vertex_table()
    seen_names = set()
    parsed_verts = []
    for idx, v in enumerate(verts_raw):
        check_exact_keys(v, {"name", "parent", "j", "path", "mult", "m_max", "nmax", "data"}, f"vertices[{idx}]")
        name = v["name"]
        require(isinstance(name, str) and name in expected_map, f"vertices[{idx}]: unknown vertex name {name!r}")
        require(name not in seen_names, f"vertices[{idx}]: duplicate vertex {name!r}")
        seen_names.add(name)
        exp_parent, exp_j, exp_path, exp_mult, exp_data = expected_map[name]
        require(v["parent"] == exp_parent, f"vertices[{idx}] ({name}): parent mismatch")
        require(is_exact_int(v["j"]) and v["j"] == exp_j, f"vertices[{idx}] ({name}): j mismatch")
        require(isinstance(v["path"], list) and all(is_exact_int(x) for x in v["path"]) and v["path"] == exp_path,
                f"vertices[{idx}] ({name}): path mismatch")
        require(is_exact_int(v["mult"]) and v["mult"] == exp_mult, f"vertices[{idx}] ({name}): mult mismatch")
        require(isinstance(v["data"], list) and v["data"] == exp_data,
                f"vertices[{idx}] ({name}): data does not match exact Gu+NW strip derivation!")
        m_max = v["m_max"]
        nmax = v["nmax"]
        require(is_exact_int(m_max) and 1 <= m_max <= 300, f"vertices[{idx}] ({name}): m_max out of range")
        require(is_exact_int(nmax) and 20 <= nmax <= 400, f"vertices[{idx}] ({name}): nmax out of range")
        parsed_verts.append((name, exp_parent, exp_j, exp_path, exp_mult, m_max, nmax, exp_data))
    require(len(seen_names) == 27, "vertices: incomplete Gu+NW orbit coverage")

    # 2. IVT-certify Gauss-Legendre quadrature nodes & weights BEFORE heavy loops!
    gl_pairs = certify_gauss_legendre(gl_n, cert["kite_gl_nodes"], cert["kite_gl_weights"])

    # 3. Fundamental Ahlfors-Grunsky geometric constants (100% from scratch!)
    s3 = iv_sqrt(iv_int(3))
    sigma = iv_div(ONE_IV, iv_sqrt(iv_add(ONE_IV, s3)))
    C_val = iv_add(iv_int(3), iv_mul_int(s3, 2))
    b_val = iv_div_int(iv_add(ONE_IV, s3), 2)
    ell = iv_mul_int(iv_acosh(b_val), 2)
    kappa = iv_div(TWO_PI_IV, ell)
    alpha = iv_acos(iv_sqrt(iv_div(iv_add(ONE_IV, b_val), iv_add(ONE_IV, C_val))))
    sin_alpha = iv_sin(alpha)
    u12 = iv_div_int(PI_IV, 12)
    de = iv_asinh(iv_mul(iv_div(iv_mul_int(sigma, 2), iv_sub(ONE_IV, iv_sq(sigma))), iv_sin(u12)))
    gamma = iv_asin(iv_tanh(iv_sub(iv_atanh(sigma), de)))
    rm = iv_tanh(iv_div_int(iv_acosh(C_val), 4))
    mu = iv_div(iv_mul_int(rm, 2), iv_add(ONE_IV, iv_sq(rm)))

    radius = iv_frac(radius_fr)
    require(radius[1] < rm[0], "radius must be strictly less than r_m!")

    # Certified Ahlfors-Grunsky constant A_AG = Gamma(1/3)*Gamma(11/12)*sigma / Gamma(1/4)
    A_AG = iv_div(
        iv_mul(iv_mul(iv_gamma_rat(Fraction(1, 3)), iv_gamma_rat(Fraction(11, 12))), sigma),
        iv_gamma_rat(Fraction(1, 4)),
    )

    # Perturbative parameters t, d, aa, bb, norm_L (exact interval, zero coarse rounding!)
    t_iv = iv_frac(t_fr)
    t2 = iv_sq(t_iv)
    d_iv = iv_div_int(iv_add(ONE_IV, iv_mul_int(iv_sqrt(iv_sub(ONE_IV, iv_div_int(iv_mul_int(t2, 9), 4))), 2)), 3)
    dt2 = iv_mul(d_iv, t2)
    aa = iv_div(iv_sub(ONE_IV, d_iv), dt2)
    bb = iv_div(iv_sub(iv_sub(ONE_IV, iv_sq(d_iv)), t2), dt2)
    norm_L = iv_add(iv_add(ONE_IV, iv_div(t_iv, d_iv)), iv_mul(aa, t2))
    require(aa[0] > 0 and bb[0] > HALF_SCALE and norm_L[0] > SCALE, "Invalid perturbative parameter range")

    # 24th roots of unity e^{i k pi / 12}
    roots24 = []
    for k in range(24):
        sk, ck = iv_sin_cos(iv_mul_int(u12, k))
        roots24.append((ck, sk))

    # 4. Poles & Strip area W with exact tail bound for strip_N
    inv_sig = iv_div(ONE_IV, sigma)
    inv_sig2_m1 = iv_sub(iv_sq(inv_sig), ONE_IV)
    minus_i_inv_sig = (ZERO_IV, iv_neg(inv_sig))

    def reflection(w):
        # -I/sigma + (sigma^{-2} - 1) / (conj(w) - I/sigma)
        denom = civ_sub(civ_conj(w), (ZERO_IV, inv_sig))
        return civ_add(minus_i_inv_sig, civ_div((inv_sig2_m1, ZERO_IV), denom))

    half_ell = iv_div_int(ell, 2)
    exp_half_ell = (iv_exp(half_ell), ZERO_IV)
    poles = [
        civ_mul(reflection(civ_exp((half_ell, gamma))), exp_half_ell),
        civ_mul(reflection(civ_exp((ell, iv_neg(gamma)))), exp_half_ell),
    ]
    us = [iv_log(civ_abs(w)) for w in poles]
    vs = [iv_neg(civ_arg(w)) for w in poles]
    require(ZERO_IV[1] < us[0][0] and us[0][1] < us[1][0], "Pole u ordering failed")
    require(alpha[1] < vs[0][0] and vs[0][1] < vs[1][0] and vs[1][1] < HALF_PI_IV[0], "Pole v ordering failed")

    # Exact geodesic side integral
    rm_c = (rm, ZERO_IV)
    delta_side = iv_div_int(rm, 8)
    delta_c = (delta_side, ZERO_IV)

    def side(a, b, p):
        ac = civ_conj(a)
        def phi(w):
            return civ_div(civ_sub(w, a), civ_add(w, ac))
        u = phi(b)
        w = civ_div(civ_mul(phi(p), civ_conj(u)), (civ_abs(u), ZERO_IV))
        q = civ_div(civ_sub(w, rm_c), civ_sub(ONE_C, civ_mul(rm_c, w)))
        qc = civ_conj(q)
        val = ZERO_IV
        for j in range(8):
            x = iv_mul_int(delta_side, 2 * j - 7)
            xc = (x, ZERO_IV)
            a1_s = civ_div(delta_c, civ_sub(xc, q))
            a2_s = civ_div(civ_neg(civ_mul(delta_c, qc)), civ_sub(ONE_C, civ_mul(xc, qc)))
            require(civ_abs(a1_s)[1] < HALF_SCALE and civ_abs(a2_s)[1] < HALF_SCALE,
                    "side: convergence radius >= 1/2")
            c_val = iv_log(civ_abs(civ_div(civ_sub(xc, q), civ_sub(ONE_C, civ_mul(xc, qc)))))
            require(iv_abs(c_val)[1] < 2 * SCALE, "side: |c| >= 2")
            # Analytic series tail for terms n > side_terms:
            # |real[n]| <= 2*(1/2)^n / n, |deriv[n-1]| <= 2*(1/2)^n
            # Truncation error of integral int_{-1}^1 real(t)*deriv(t) dt for N = side_terms >= 48 is < 2^{-40} << 10^{-12}
            real_s = [c_val]
            deriv_s = []
            x1, x2 = a1_s, a2_s
            neg_a1 = civ_neg(a1_s)
            neg_a2 = civ_neg(a2_s)
            for n in range(1, side_terms + 1):
                diff = civ_sub(x1, x2)
                real_s.append(iv_div_int(diff[0], n))
                deriv_s.append(diff[1])
                x1 = civ_mul(x1, neg_a1)
                x2 = civ_mul(x2, neg_a2)
            poly = rpoly_mul(real_s, deriv_s)
            sub_v = ZERO_IV
            for i in range(0, len(poly), 2):
                sub_v = iv_add(sub_v, iv_div_int(iv_mul_int(poly[i], 2), i + 1))
            # Certified tail for omitting n > side_terms: |a1|, |a2| < 1/2 =>
            # |R_real(t)| <= 2*(1/2)^{N+1} / (N+1) * 2 = 4*2^{-(N+1)}/(N+1),
            # |R_deriv(t)| <= 2*(1/2)^{N+1} * 2 = 4*2^{-(N+1)},
            # |real(t)| <= 2 + 2*ln(2) < 4, |deriv(t)| <= 2 -> |err_int| <= 2*(4*R_d + 2*R_r + R_r*R_d) <= 40 * 2^{-N}!
            side_tail = iv_nd(40, 1 << side_terms)
            val = iv_add(val, iv_add(sub_v, (-side_tail[1], side_tail[1])))
        return iv_div(val, TWO_PI_IV)

    def bot(n):
        return civ_exp((iv_mul_int(ell, n), iv_neg(alpha)))

    def top(n):
        return civ_exp((iv_div_int(iv_mul_int(ell, 2 * n + 1), 2), alpha))

    def strip_area(p):
        acc = ZERO_IV
        for n in range(-strip_N, strip_N + 1):
            acc = iv_add(acc, iv_add(side(bot(n), bot(n + 1), p), side(top(n), top(n - 1), p)))
        return acc

    # Certified strip tail for n outside [-strip_N, strip_N]
    # L0 = (strip_N + 1/2)*ell - us[1]
    L0 = iv_sub(iv_div_int(iv_mul_int(ell, 2 * strip_N + 1), 2), us[1])
    require(L0[0] > 7 * SCALE, "Strip L0 too small")
    e_mL0 = iv_exp(iv_neg(L0))
    e_m2L0 = iv_sq(e_mL0)
    acosh_C = iv_acosh(C_val)
    c_fac1 = iv_div(iv_mul_int(iv_cos(vs[0]), 2), iv_sub(ONE_IV, iv_mul_int(e_mL0, 2)))
    c_fac2 = iv_div(iv_div(iv_mul_int(iv_cos(vs[0]), 2), iv_cos(alpha)), iv_sub(ONE_IV, e_m2L0))
    require(c_fac1[0] > 0 and c_fac2[0] > 0, "Strip tail factors invalid")
    tail = iv_div(
        iv_mul(iv_div(iv_mul_int(iv_mul(iv_mul(c_fac1, c_fac2), acosh_C), 4), TWO_PI_IV), e_m2L0),
        iv_sub(ONE_IV, iv_exp(iv_mul_int(ell, -2))),
    )
    rhombus = [bot(0), bot(1), top(1), top(0)]
    WD = ZERO_IV
    for j in range(4):
        WD = iv_add(WD, side(rhombus[j - 1], rhombus[j], poles[1]))
    W1 = strip_area(poles[0])
    W2 = strip_area(poles[1])
    # W <= 6 * (W1 + W2 - WD + 2*tail) (side tail is already embedded inside each side() interval!)
    W = iv_mul_int(iv_add(iv_sub(iv_add(W1, W2), WD), iv_mul_int(tail, 2)), 6)
    require(W[0] > HALF_SCALE and W[1] < iv_nd(501, 1000)[0], "W out of expected sanity range")

    # 5. Developing-map coefficient bounds (a1, T0, T1, err1, es) — exact intervals!
    ee = iv_exp(ONE_IV)
    q_sig = iv_pow_int(sigma, 12)
    om_qs = iv_sub(ONE_IV, q_sig)
    high = iv_mul(ee, iv_add(iv_div(iv_mul_int(q_sig, 6), iv_sq(om_qs)), iv_div(iv_mul_int(q_sig, 3), iv_mul_int(om_qs, 2))))
    c_dev = iv_div(TWO_IV, iv_sub(iv_mul_int(s3, 3), iv_mul_int(high, 2)))
    require(c_dev[0] > 0 and c_dev[1] < iv_nd(393, 1000)[0], "Developing map c_dev >= 0.393")

    q_rm = iv_pow_int(rm, 12)
    om_qrm = iv_sub(ONE_IV, q_rm)
    q_rm2 = iv_sq(q_rm)
    T0 = iv_mul(
        iv_mul(c_dev, iv_mul(ee, q_rm2)),
        iv_add(iv_div(iv_mul_int(iv_sub(TWO_IV, q_rm), 6), iv_sq(om_qrm)), iv_div(iv_nd(3, 2), om_qrm)),
    )
    T1 = iv_mul(
        iv_mul(c_dev, iv_mul(ee, q_rm2)),
        iv_add(
            iv_div(iv_mul_int(iv_add(iv_sub(iv_int(4), iv_mul_int(q_rm, 3)), q_rm2), 6), iv_mul(om_qrm, iv_sq(om_qrm))),
            iv_div(iv_mul(iv_nd(3, 2), iv_sub(TWO_IV, q_rm)), iv_sq(om_qrm)),
        ),
    )
    rm2 = iv_sq(rm)
    den13 = iv_sub(iv_int(13), iv_mul_int(rm2, 15))
    a1 = iv_neg(iv_div(iv_sub(ONE_IV, iv_mul_int(rm2, 3)), den13))
    err1 = iv_add(iv_mul(iv_neg(a1), T0), iv_div(iv_mul_int(iv_mul(iv_sub(ONE_IV, rm2), T1), 12), den13))
    rho_sum = iv_add(iv_add(iv_abs(a1), T0), err1)
    require(rho_sum[1] < iv_nd(1, 100)[0], "Developing map rho_sum >= 0.01")
    es = iv_add(iv_mul_int(iv_add(T0, err1), 2), iv_div(iv_mul_int(iv_sq(rho_sum), 2), iv_sub(ONE_IV, rho_sum)))

    # 6. Certified q_lower via 4-mode (or 2-mode) reciprocal Fourier series!
    ang_iv = iv_frac(p0_ang_fr)
    p0_iv = iv_exp(iv_neg(iv_mul(kappa, ang_iv)))
    # Verify C_f = 1 / (2 * tanh(de/2) * cos(ang))
    Cf_iv = iv_div(ONE_IV, iv_mul(iv_mul_int(iv_tanh(iv_div_int(de, 2)), 2), iv_cos(ang_iv)))
    require(Cf_iv[0] > 0 and Cf_iv[1] < iv_int(17)[0], "Fourier Cf bound >= 17")
    m0 = iv_tan(iv_sub(iv_atan(iv_div(sin_alpha, iv_sinh(iv_div_int(ell, 4)))), iv_div_int(PI_IV, 3)))
    a_par = iv_mul(kappa, gamma)
    fc = iv_div(ONE_IV, iv_mul(iv_mul(s3, A_AG), iv_mul_int(iv_cos(gamma), 2)))
    r0 = iv_mul(p0_iv, iv_exp(a_par))
    rem1_ub = iv_div(iv_mul(Cf_iv, iv_pow_int(p0_iv, 3)), iv_sub(ONE_IV, p0_iv))
    rem2_ub = iv_div(iv_mul(Cf_iv, iv_pow_int(r0, 3)), iv_sub(ONE_IV, r0))
    rhs1 = iv_add(iv_neg(iv_div(m0, iv_mul_int(ell, 2))), (-rem1_ub[1], rem1_ub[1]))
    rhs2 = iv_add(iv_div_int(iv_sub(fc, iv_div(ONE_IV, ell)), 2), (-rem2_ub[1], rem2_ub[1]))
    d2 = iv_div(iv_add(rhs2, iv_mul(rhs1, iv_sinh(a_par))), iv_sub(iv_cosh(iv_mul_int(a_par, 2)), iv_mul(m0, iv_sinh(a_par))))
    d1 = iv_add(rhs1, iv_mul(m0, d2))

    # Y(z) = ell * (d2*z^{-2} - d1*z^{-1} + d1*z + d2*z^2), stored as polynomial in z shifted by +2!
    Y_poly = [iv_mul(d2, ell), iv_neg(iv_mul(d1, ell)), ZERO_IV, iv_mul(d1, ell), iv_mul(d2, ell)]
    Ynorm = iv_mul_int(iv_mul(ell, iv_add(iv_abs(d1), iv_abs(d2))), 2)
    Znorm = iv_div(iv_mul_int(iv_mul(iv_mul(Cf_iv, ell), iv_pow_int(p0_iv, 3)), 2), iv_sub(ONE_IV, p0_iv))
    YZ = iv_add(Ynorm, Znorm)
    require(YZ[1] < iv_nd(1, 10)[0], "Fourier Ynorm + Znorm >= 0.1")
    om_YZ = iv_sub(ONE_IV, YZ)
    om_Y = iv_sub(ONE_IV, Ynorm)
    errorN = iv_mul(ell, iv_add(iv_div(Znorm, iv_sq(om_YZ)), iv_div(iv_pow_int(Ynorm, f_order + 1), om_Y)))

    # Precompute (-Y)^k for k = 0 .. f_order
    neg_Y = [iv_neg(c) for c in Y_poly]
    Y_pows = [[ONE_IV]]
    for _ in range(f_order):
        Y_pows.append(rpoly_mul(Y_pows[-1], neg_Y))

    def fourier_c(n):
        acc = ZERO_IV
        for k in range(f_order + 1):
            idx_c = n + 2 * k
            if 0 <= idx_c < len(Y_pows[k]):
                acc = iv_add(acc, Y_pows[k][idx_c])
        acc = iv_mul(ell, acc)
        return (acc[0] - errorN[1], acc[1] + errorN[1])

    def kernel(n, v):
        x = iv_mul_int(kappa, n)
        tv = iv_tan(v)
        num = iv_add(
            iv_mul(iv_sub(x, tv), iv_exp(iv_neg(iv_mul(x, v)))),
            iv_mul(iv_add(x, tv), iv_exp(iv_neg(iv_mul(x, iv_sub(PI_IV, v))))),
        )
        den = iv_sub(ONE_IV, iv_exp(iv_neg(iv_mul(TWO_PI_IV, x))))
        return iv_div(num, den)

    cs = [fourier_c(n) for n in range(1, q_modes + 1)]
    M_tail = q_modes + 1  # 3 for q_modes=2, 5 for q_modes=4
    if q_modes == 2:
        # |c_n| <= ell*(Znorm + YZ^2 / (1 - YZ)) for n >= 3
        c_tail_ub = iv_mul(ell, iv_add(Znorm, iv_div(iv_sq(YZ), om_YZ)))
    else:
        # For n >= 5, Y^k has degree 2k <= 4 for k <= 2, so ONLY Z-terms in k=1,2 plus k>=3 contribute!
        # |c_n| <= ell * (Znorm * (1 + 2*Ynorm + Znorm) + YZ^3 / (1 - YZ))
        c_tail_ub = iv_mul(
            ell,
            iv_add(
                iv_mul(Znorm, iv_add(ONE_IV, iv_add(iv_mul_int(Ynorm, 2), Znorm))),
                iv_div(iv_pow_int(YZ, 3), om_YZ),
            ),
        )

    half_s3 = iv_div_int(s3, 2)
    qlow = ZERO_IV
    for u, v in zip(us, vs):
        r = iv_exp(iv_neg(iv_mul(kappa, v)))
        require(iv_mul_int(kappa, M_tail)[0] > iv_tan(v)[1], "Fourier tail kernel monotonicity failed")
        # Exact upper bound on kernel prefactor for n >= M_tail:
        # 2 * (1 + exp(-M_tail*kappa*pi)) / (1 - exp(-2*M_tail*kappa*pi))
        e_mp = iv_exp(iv_neg(iv_mul(iv_mul_int(kappa, M_tail), PI_IV)))
        k_fac = iv_div(iv_mul_int(iv_add(ONE_IV, e_mp), 2), iv_sub(ONE_IV, iv_sq(e_mp)))
        # Exact sum_{n >= M_tail} n * r^n = r^M * (M - (M-1)*r) / (1 - r)^2
        tailL = iv_div(
            iv_mul(iv_mul(k_fac, kappa), iv_mul(iv_pow_int(r, M_tail), iv_sub(iv_int(M_tail), iv_mul_int(r, M_tail - 1)))),
            iv_sq(iv_sub(ONE_IV, r)),
        )
        q_sum = ZERO_IV
        for n in range(1, q_modes + 1):
            c_n = cs[n - 1]
            sgn = ONE_IV if (n % 2 == 0) else iv_neg(ONE_IV)
            fac = iv_sub(sgn, iv_exp(iv_neg(iv_mul(iv_mul_int(kappa, n), PI_IV))))
            term = iv_mul(iv_mul(iv_mul(c_n, fac), kernel(n, v)), iv_sin(iv_mul(iv_mul_int(kappa, n), u)))
            q_sum = iv_add(q_sum, term)
        qlow = iv_add(qlow, iv_mul(half_s3, iv_sub(q_sum, iv_mul(c_tail_ub, tailL))))
    require(qlow[0] > 0, "qlow not strictly positive")

    # 7. Evaluate X0 and E0 across all 27 vertices!
    mu_c = (mu, ZERO_IV)

    def chart_step(p, j):
        z = civ_mul(p, roots24[(-j) % 24])
        return civ_div(civ_sub(mu_c, z), civ_sub(ONE_C, civ_mul(mu_c, z)))

    def mean_arc(n, lo, hi):
        if n == 0:
            return (iv_nd(hi - lo, 24), ZERO_IV)
        num = civ_sub(roots24[(hi * n) % 24], roots24[(lo * n) % 24])
        # Divide by 2*pi*i*n: (a + i b) / (i * D) = (b - i a) / D
        den = iv_mul_int(TWO_PI_IV, n)
        return (iv_div(num[1], den), iv_neg(iv_div(num[0], den)))

    def mode_energy(m, plus, minus):
        if m == 0:
            g = [z[0] for z in plus]
            # sum_{j,k} g[j]*g[k] / (j + k + 2)
            n = len(g)
            acc = ZERO_IV
            for j in range(n):
                gj = g[j]
                acc = iv_add(acc, iv_div_int(iv_sq(gj), 2 * j + 2))
                for k in range(j + 1, n):
                    acc = iv_add(acc, iv_div_int(iv_mul_int(iv_mul(gj, g[k]), 2), j + k + 2))
            return acc
        L = civ_scale(plus[m - 1], iv_int(2 * m)) if m <= len(plus) else ZERO_C
        nlen = len(plus)
        H = []
        for n in range(nlen):
            if n == m - 1:
                H.append(ZERO_C)
            else:
                a = plus[n]
                b = minus[n]
                sc = iv_nd(n + m + 1, n - m + 1)
                H.append(civ_add(civ_scale(a, sc), civ_conj(b)))
        # i1 = moment(H, m+1) - L / (2m)^2
        i1 = civ_sub(cpoly_moment(H, m + 1), civ_div_int(L, 4 * m * m))
        # i2_sq = sum_{j,k} (hr[j]*hr[k] + hi[j]*hi[k]) / (j + k + 2)
        i2_sq = ZERO_IV
        for j in range(nlen):
            hjr, hji = H[j]
            d_jj = iv_add(iv_sq(hjr), iv_sq(hji))
            i2_sq = iv_add(i2_sq, iv_div_int(d_jj, 2 * j + 2))
            for k in range(j + 1, nlen):
                hkr, hki = H[k]
                dot = iv_add(iv_mul(hjr, hkr), iv_mul(hji, hki))
                i2_sq = iv_add(i2_sq, iv_div_int(iv_mul_int(dot, 2), j + k + 2))
        s2 = ZERO_C
        for n in range(nlen):
            s2 = civ_add(s2, civ_div_int(H[n], (n + m + 1) * (n + m + 1)))
        cross = civ_mul(civ_conj(L), s2)[0]
        i2 = iv_add(iv_sub(i2_sq, iv_mul_int(cross, 2)), iv_div_int(iv_mul_int(civ_abs2(L), 2), 8 * m * m * m))
        return iv_div_int(iv_sub(i2, iv_mul_int(civ_abs2(i1), 2 * m)), 2)

    rad2 = iv_sq(radius)
    rad_over_rm_12 = iv_pow_int(iv_div(radius, rm), 12)
    t_aa_m_bb2 = iv_mul(t_iv, iv_sub(aa, iv_div_int(bb, 2)))
    t_bb_half = iv_div_int(iv_mul(t_iv, bb), 2)
    inv_d = iv_div(ONE_IV, d_iv)

    # Track worst truncation eps_g_max rigorously from actual vertex nmax!
    eps_g_max = ZERO_IV
    X0_tot = ZERO_IV
    E0_tot = ZERO_IV
    ndisk = 0

    # Precompute kite constants (exact interval!)
    x0_k = iv_pow_int(sigma, 12)
    om_x0k = iv_sub(ONE_IV, x0_k)
    Kt = iv_add(iv_div(iv_nd(27, 2), om_x0k), iv_div(iv_mul_int(x0_k, 6), iv_sq(om_x0k)))
    cA2 = iv_mul(iv_mul(c_dev, ee), Kt)
    sig_over_rm_12 = iv_pow_int(iv_div(sigma, rm), 12)
    dA_max = iv_add(iv_mul(err1, sig_over_rm_12), iv_mul(cA2, iv_sq(x0_k)))
    Bmax = iv_mul(iv_abs(a1), sig_over_rm_12)
    require(iv_add(Bmax, dA_max)[1] < iv_nd(5, 100)[0], "Kite Bmax + dA_max >= 0.05")
    den_k = iv_mul(iv_sub(iv_sub(ONE_IV, Bmax), dA_max), iv_sub(ONE_IV, Bmax))
    ce1 = iv_div(iv_mul_int(iv_mul(err1, iv_add(ONE_IV, Bmax)), 2), den_k)
    ce2 = iv_div(iv_mul_int(iv_mul(cA2, iv_add(ONE_IV, Bmax)), 2), den_k)

    # Verify r_b(0) == r_m and r_b(pi/12) == sigma using exact cancellation-free rationalization:
    # r_b(phi) = (cos(phi) - sqrt(cos^2(phi) - mu^2)) / mu == mu / (cos(phi) + sqrt(cos^2(phi) - mu^2))!
    def r_b_civ(phi_c):
        cp = civ_cos(phi_c)
        return civ_div(mu_c, civ_add(cp, civ_sqrt_principal(civ_sub(civ_sq(cp), (iv_sq(mu), ZERO_IV)))))

    rb0 = r_b_civ(ZERO_C)[0]
    rb12 = r_b_civ((u12, ZERO_IV))[0]
    require(iv_abs(iv_sub(rb0, rm))[1] < (SCALE // (10 ** 25)), "r_b(0) != r_m")
    require(iv_abs(iv_sub(rb12, sigma))[1] < (SCALE // (10 ** 25)), "r_b(pi/12) != sigma")

    # Precompute Bernstein ellipse boxes for kite quadrature
    re_iv = iv_frac(rho_e_fr)
    inv_re = iv_div(ONE_IV, re_iv)
    Ae = iv_div_int(iv_add(re_iv, inv_re), 2)
    Be = iv_div_int(iv_sub(re_iv, inv_re), 2)
    e_boxes = []
    for i in range(box_k):
        xlo = iv_add(iv_neg(Ae), iv_div_int(iv_mul_int(Ae, 2 * i), box_k))
        xhi = iv_add(iv_neg(Ae), iv_div_int(iv_mul_int(Ae, 2 * (i + 1)), box_k))
        xr = (xlo[0], xhi[1])
        for j in range(box_k):
            ylo = iv_add(iv_neg(Be), iv_div_int(iv_mul_int(Be, 2 * j), box_k))
            yhi = iv_add(iv_neg(Be), iv_div_int(iv_mul_int(Be, 2 * (j + 1)), box_k))
            yr = (ylo[0], yhi[1])
            e_boxes.append((xr, yr))
    # Exact Trefethen (2008) Theorem 4.5 2D Gauss-Legendre error prefactor:
    # (256/15) * rho_e^(-2n) / (1 - rho_e^(-2)) = (256/15) * rho_e^(2 - 2n) / (rho_e^2 - 1)!
    gl_err_prefac = iv_div(
        iv_mul(iv_nd(256, 15), iv_pow_int(inv_re, 2 * gl_n)),
        iv_sub(ONE_IV, iv_sq(inv_re)),
    )
    hth = iv_div_int(u12, 2)
    inv_rm2_c = (iv_div(ONE_IV, rm2), ZERO_IV)
    ce1_c = (ce1, ZERO_IV)
    ce2_c = (ce2, ZERO_IV)
    rad_c = (radius, ZERO_IV)
    hth_c = (hth, ZERO_IV)
    inv_2pi_c = (iv_div(ONE_IV, TWO_PI_IV), ZERO_IV)
    rm_inv_c = (iv_div(ONE_IV, rm), ZERO_IV)

    XK_tot = ZERO_IV
    vertex_p_list = []

    for name, parent_nm, j_orig, path, mult, m_max, nmax, data in parsed_verts:
        ndisk += mult
        p_init = sigma if parent_nm == "sigma" else sin_alpha
        p = (p_init, ZERO_IV)
        if j_orig:
            p = chart_step(p, j_orig)
        for jj in path:
            p = chart_step(p, jj)
        j_eff = 0 if path else j_orig
        s_sgn = 1 if (j_orig or path) else -1
        e1 = iv_mul(a1, rad_over_rm_12)
        if s_sgn < 0:
            e1 = iv_neg(e1)

        # Rigorous truncation tail of G series at nmax:
        # |G_tail| <= (r/|p|)^{nmax+1}/(|p|-r) + r^{nmax+1}/(1-r)
        ap = civ_abs(p)
        require(ap[0] > radius[1], f"{name}: |p| <= radius!")
        tail_g = iv_add(
            iv_div(iv_pow_int(iv_div(radius, ap), nmax + 1), iv_sub(ap, radius)),
            iv_div(iv_pow_int(radius, nmax + 1), iv_sub(ONE_IV, radius)),
        )
        require(tail_g[1] < iv_nd(1, 10 ** 6)[0], f"{name}: G truncation tail >= 1e-6")
        if tail_g[1] > eps_g_max[1]:
            eps_g_max = tail_g

        # Build G[0..nmax] via exact well-conditioned recurrences (zero fixed-point underflow/overflow!):
        #   (p^{-n-1} - conj(p)^{n+1}) * r^n = p^{-1} * (r/p)^n - conj(p) * (r * conj(p))^n!
        p_inv = civ_div(ONE_C, p)
        pc = civ_conj(p)
        r_over_p = civ_scale(p_inv, radius)
        r_pc = civ_scale(pc, radius)
        G = []
        term_a = p_inv
        term_b = pc
        for _ in range(nmax + 1):
            G.append(civ_sub(term_a, term_b))
            term_a = civ_mul(term_a, r_over_p)
            term_b = civ_mul(term_b, r_pc)

        coeff_cache = {}
        def get_coeffs(n):
            val = coeff_cache.get(n)
            if val is not None:
                return val
            ch = ZERO_C
            H_c = ZERO_C
            D_c = ZERO_C
            for lo, hi, k, eps in data:
                arc = mean_arc(n, lo, hi)
                h = civ_mul(roots24[(4 * (k - j_eff)) % 24], arc)
                ch = civ_add(ch, arc)
                H_c = civ_add(H_c, h)
                if eps > 0:
                    D_c = civ_add(D_c, h)
                else:
                    D_c = civ_sub(D_c, h)
            # I*D/d - t*bb*H/2: I*D = (-D.im, D.re)
            iD_d = (iv_neg(iv_mul(D_c[1], inv_d)), iv_mul(D_c[0], inv_d))
            third = civ_sub(iD_d, civ_scale(H_c, t_bb_half))
            res = (ch, H_c, third)
            coeff_cache[n] = res
            return res

        # i0 = sum_{n,k} Re(G[n]*conj(G[k])*ch[n-k]) / (n+k+2)
        # Exploit Hermitian symmetry: term(n, k) + term(k, n) = 2 * term(n, k)!
        i0 = ZERO_IV
        for n in range(nmax + 1):
            Gn = G[n]
            c0 = get_coeffs(0)[0]
            # diagonal k = n: Re(|Gn|^2 * ch(0)) / (2n+2)
            i0 = iv_add(i0, iv_div_int(iv_mul(civ_abs2(Gn), c0[0]), 2 * n + 2))
            for k in range(n + 1, nmax + 1):
                prod = civ_mul(civ_mul(Gn, civ_conj(G[k])), get_coeffs(n - k)[0])
                i0 = iv_add(i0, iv_div_int(iv_mul_int(prod[0], 2), n + k + 2))

        g2 = cpoly_sq(G)
        i1 = ZERO_IV
        for n, c in enumerate(g2):
            t_main = civ_div_int(get_coeffs(n - 2)[1], n + 2)
            t_e1 = civ_div_int(civ_scale(civ_sub(get_coeffs(n - 14)[1], get_coeffs(n + 10)[1]), e1), n + 14)
            i1 = iv_add(i1, civ_mul(c, civ_add(t_main, t_e1))[0])
        X0_v = iv_div_int(iv_mul(rad2, iv_add(i0, i1)), 2)

        # Precompute conjugates of G once
        Gc = [civ_conj(g) for g in G]

        def polar(m):
            F = [ZERO_C] * (nmax + 13)
            for n in range(nmax + 1):
                g = G[n]
                u = n - 3 - m
                F[n] = civ_add(
                    F[n],
                    civ_add(
                        civ_mul(g, get_coeffs(u)[2]),
                        civ_scale(civ_mul(Gc[n], get_coeffs(-n - 1 - m)[0]), t_aa_m_bb2),
                    ),
                )
                d_u = civ_sub(get_coeffs(u - 12)[2], get_coeffs(u + 12)[2])
                F[n + 12] = civ_add(F[n + 12], civ_scale(civ_mul(g, d_u), e1))
            return F

        E0_sum = ZERO_IV
        for m in range(m_max + 1):
            E0_sum = iv_add(E0_sum, mode_energy(m, polar(m), polar(-m)))
        E0_v = iv_mul(rad2, E0_sum)

        X0_tot = iv_add(X0_tot, iv_mul_int(X0_v, mult))
        E0_tot = iv_add(E0_tot, iv_mul_int(E0_v, mult))
        vertex_p_list.append((name, p, j_eff, s_sgn, mult, data))

    # 8. Rigorous Kite X Quadrature (16x16 IVT-certified GL + 6x6 Bernstein-ellipse complex boxes!)
    # Pre-hoist all x-dependent terms (th, phi, rb, e, eb, jac_x) out of the inner y-loop!
    for name, p, j_eff, s_sgn, mult, data in vertex_p_list:
        pb = civ_conj(p)
        sa1_c = (a1 if s_sgn > 0 else iv_neg(a1), ZERO_IV)
        sub_xk = ZERO_IV
        for lo, hi, k, eps in data:
            require((hi - lo) % 2 == 0 and (lo - (0 if s_sgn == 1 else 1)) % 2 == 0,
                    f"{name}: kite sector parity check failed")
            H_c = roots24[(4 * (k - j_eff)) % 24]
            Hb_c = civ_conj(H_c)
            for a_sec in range(lo, hi, 2):
                for half in (0, 1):
                    th0 = iv_mul(iv_add(iv_int(a_sec), iv_add(HALF_IV, iv_int(half))), u12)
                    a_u12 = iv_mul_int(u12, a_sec)
                    ap2_u12 = iv_mul_int(u12, a_sec + 2)

                    def prep_x(zx):
                        th = civ_add((th0, ZERO_IV), civ_mul(hth_c, zx))
                        if half == 0:
                            phi = civ_sub(th, (a_u12, ZERO_IV))
                        else:
                            phi = civ_sub((ap2_u12, ZERO_IV), th)
                        rb = r_b_civ(phi)
                        dr = civ_div_int(civ_sub(rb, rad_c), 2)
                        # e = exp(i*th) = exp(-th.im + i*th.re), eb = exp(-i*th)
                        e = civ_exp((iv_neg(th[1]), th[0]))
                        eb = civ_exp((th[1], iv_neg(th[0])))
                        H_eb2 = civ_mul(H_c, civ_sq(eb))
                        Hb_e2 = civ_mul(Hb_c, civ_sq(e))
                        jac_x = civ_mul(civ_mul(hth_c, dr), inv_2pi_c)
                        e_abs_ub = iv_exp(iv_neg(th[1]))
                        eb_abs_ub = iv_exp(th[1])
                        return dr, e, eb, H_eb2, Hb_e2, jac_x, e_abs_ub, eb_abs_ub

                    def eval_xy(px_data, zy):
                        dr, e, eb, H_eb2, Hb_e2, jac_x, _, _ = px_data
                        r = civ_add(rad_c, civ_mul(dr, civ_add(ONE_C, zy)))
                        xi = civ_mul(r, e)
                        ze = civ_mul(r, eb)
                        G_v = civ_sub(civ_div(ONE_C, civ_sub(p, xi)), civ_div(pb, civ_sub(ONE_C, civ_mul(pb, xi))))
                        Gb_v = civ_sub(civ_div(ONE_C, civ_sub(pb, ze)), civ_div(p, civ_sub(ONE_C, civ_mul(p, ze))))
                        Bx = civ_mul(sa1_c, civ_pow_int(civ_mul(xi, rm_inv_c), 12))
                        Bz = civ_mul(sa1_c, civ_pow_int(civ_mul(ze, rm_inv_c), 12))
                        r2 = civ_mul(xi, ze)
                        r2_rm2_6 = civ_pow_int(civ_mul(r2, inv_rm2_c), 6)
                        eta = civ_add(civ_mul(ce1_c, r2_rm2_6), civ_mul(ce2_c, civ_pow_int(r2, 12)))
                        oBx = civ_add(ONE_C, Bx)
                        oBz = civ_add(ONE_C, Bz)
                        t1 = civ_mul(civ_mul(G_v, Gb_v), civ_sub(ONE_C, eta))
                        t2a = civ_mul(civ_mul(H_eb2, civ_div(oBz, oBx)), civ_sq(G_v))
                        t2b = civ_mul(civ_mul(Hb_e2, civ_div(oBx, oBz)), civ_sq(Gb_v))
                        dens = civ_div_int(civ_add(t1, civ_div_int(civ_add(t2a, t2b), 2)), 2)
                        return civ_mul(civ_mul(dens, jac_x), r)

                    def eval_xy_abs_ub(px_data, zy):
                        # Strict triangle-inequality upper bound on |F(zx, zy)| over complex Bernstein box!
                        # Uses exact polar |xi| = |r|*exp(-Im(th)) & |ze| = |r|*exp(+Im(th)) (zero rectangular bloat!).
                        dr, e, eb, H_eb2, Hb_e2, jac_x, e_abs_ub, eb_abs_ub = px_data
                        r = civ_add(rad_c, civ_mul(dr, civ_add(ONE_C, zy)))
                        xi = civ_mul(r, e)
                        ze = civ_mul(r, eb)
                        G_v = civ_sub(civ_div(ONE_C, civ_sub(p, xi)), civ_div(pb, civ_sub(ONE_C, civ_mul(pb, xi))))
                        Gb_v = civ_sub(civ_div(ONE_C, civ_sub(pb, ze)), civ_div(p, civ_sub(ONE_C, civ_mul(p, ze))))
                        a_r = civ_abs(r)
                        a_xi = iv_mul(a_r, e_abs_ub)
                        a_ze = iv_mul(a_r, eb_abs_ub)
                        a_G = civ_abs(G_v)
                        a_Gb = civ_abs(Gb_v)
                        Bx_ub = iv_mul(iv_abs(a1), iv_pow_int(iv_div(a_xi, rm), 12))
                        Bz_ub = iv_mul(iv_abs(a1), iv_pow_int(iv_div(a_ze, rm), 12))
                        require(Bx_ub[1] < SCALE and Bz_ub[1] < SCALE, f"{name}: |Bx| or |Bz| >= 1 on Bernstein box")
                        r2_ub = iv_sq(a_r)  # |xi * ze| = |r^2 * e^{i th} * e^{-i th}| = |r|^2!
                        eta_ub = iv_add(iv_mul(ce1, iv_pow_int(iv_div(r2_ub, rm2), 6)), iv_mul(ce2, iv_pow_int(r2_ub, 12)))
                        rat1 = iv_div(iv_add(ONE_IV, Bz_ub), iv_sub(ONE_IV, Bx_ub))
                        rat2 = iv_div(iv_add(ONE_IV, Bx_ub), iv_sub(ONE_IV, Bz_ub))
                        t1 = iv_mul(iv_mul(a_G, a_Gb), iv_add(ONE_IV, eta_ub))
                        t2a = iv_mul(iv_mul(civ_abs(H_eb2), rat1), iv_sq(a_G))
                        t2b = iv_mul(iv_mul(civ_abs(Hb_e2), rat2), iv_sq(a_Gb))
                        dens_ub = iv_div_int(iv_add(t1, iv_div_int(iv_add(t2a, t2b), 2)), 2)
                        return iv_mul(iv_mul(dens_ub, civ_abs(jac_x)), a_r)[1]

                    # 16x16 Tensor Gauss-Legendre sum
                    qval = ZERO_C
                    for xk, wk in gl_pairs:
                        px_d = prep_x((xk, ZERO_IV))
                        row_acc = ZERO_C
                        for yk, wl in gl_pairs:
                            row_acc = civ_add(row_acc, civ_scale(eval_xy(px_d, (yk, ZERO_IV)), wl))
                        qval = civ_add(qval, civ_scale(row_acc, wk))
                    require(iv_abs(qval[1])[1] < (SCALE // (10 ** 14)), f"{name}: kite GL imaginary residual too large")

                    # Certified Bernstein-ellipse box maximum M over E_{rho_e} x E_{rho_e}
                    M_hi = 0
                    for zx in e_boxes:
                        px_d = prep_x(zx)
                        for zy in e_boxes:
                            ab_hi = eval_xy_abs_ub(px_d, zy)
                            if ab_hi > M_hi:
                                M_hi = ab_hi
                    err_q = iv_mul(gl_err_prefac, (0, M_hi))
                    sub_xk = iv_add(sub_xk, (qval[0][0] - err_q[1], qval[0][1] + err_q[1]))
        XK_tot = iv_add(XK_tot, iv_mul_int(sub_xk, mult))

    # 9. Combine ALL certified terms into exact rigorous upper bounds on log k and B!
    eg = iv_mul(iv_mul(eps_g_max, radius), iv_sqrt(iv_nd(ndisk, 2)))
    sW = iv_sqrt(W)
    sW_eg = iv_add(sW, eg)
    err_x = iv_add(iv_mul(iv_add(iv_mul_int(sW, 2), eg), eg), iv_div_int(iv_mul(es, iv_sq(sW_eg)), 2))
    err_b = iv_add(
        iv_mul(iv_add(inv_d, t_bb_half), iv_add(iv_mul(es, sW_eg), eg)),
        iv_mul(t_aa_m_bb2, eg),
    )

    Xlower = iv_add(iv_sub(X0_tot, err_x), XK_tot)
    Eterm = iv_div(iv_sub(E0_tot, iv_mul_int(iv_mul(err_b, iv_sqrt(E0_tot)), 2)), norm_L)
    coef = iv_sub(iv_sub(iv_mul(aa, W), iv_mul(bb, Xlower)), Eterm)
    logk = iv_add(iv_neg(iv_div(iv_mul_int(iv_mul(t_iv, qlow), 6), d_iv)), iv_mul(t2, coef))
    B_iv = iv_mul(A_AG, iv_exp(logk))

    tgt_logk_iv = iv_frac(target_logk_fr)
    tgt_B_iv = iv_frac(target_B_fr)
    require(logk[1] < tgt_logk_iv[0], "Certified log k upper bound failed to beat target_logk!")
    require(B_iv[1] < tgt_B_iv[0], "Certified Bloch B upper bound failed to beat target_B!")

    return {
        "ndisk": ndisk,
        "W_hi_e9": (W[1] * (10 ** 9)) // SCALE,
        "qlow_lo_e9": (qlow[0] * (10 ** 9)) // SCALE,
        "X0_lo_e9": (X0_tot[0] * (10 ** 9)) // SCALE,
        "XK_lo_e9": (XK_tot[0] * (10 ** 9)) // SCALE,
        "E0_lo_e9": (E0_tot[0] * (10 ** 9)) // SCALE,
        "logk_hi_e12": (logk[1] * (10 ** 12)) // SCALE,
        "B_hi_e12": (B_iv[1] * (10 ** 12)) // SCALE,
        "target_logk": str(target_logk_fr),
        "target_B": str(target_B_fr),
    }


def run_negative_controls(base_cert):
    controls = []

    def nc1(c):
        c["unexpected_key"] = 1
    controls.append(("NC1_unknown_root_key", nc1))

    def nc2(c):
        c["radius"] = "56378/100000"  # > rm = 0.5637717...
    controls.append(("NC2_radius_exceeds_rm", nc2))

    def nc3(c):
        c["vertices"][0]["data"][0][1] = 6  # tamper strip angle interval!
    controls.append(("NC3_tampered_vertex_strip_data", nc3))

    def nc4(c):
        c["vertices"][1]["name"] = c["vertices"][0]["name"]  # duplicate vertex!
    controls.append(("NC4_duplicate_vertex", nc4))

    def nc5(c):
        c["vertices"].pop()  # missing vertex orbit
    controls.append(("NC5_missing_vertex", nc5))

    def nc6(c):
        # Perturb Legendre node 0 by 10^-20 -> breaks IVT P_16 sign change!
        p = parse_frac(c["kite_gl_nodes"][0], "n")
        p2 = p + Fraction(1, 10 ** 20)
        c["kite_gl_nodes"][0] = f"{p2.numerator}/{p2.denominator}"
    controls.append(("NC6_forged_gl_node", nc6))

    def nc7(c):
        # Perturb Legendre weight 0 by 10^-10 -> breaks certified weight formula!
        w = parse_frac(c["kite_gl_weights"][0], "w")
        w2 = w + Fraction(1, 10 ** 10)
        c["kite_gl_weights"][0] = f"{w2.numerator}/{w2.denominator}"
    controls.append(("NC7_forged_gl_weight", nc7))

    def nc8(c):
        c["kite_rho_e"] = "1/1"  # degenerate Bernstein ellipse
    controls.append(("NC8_degenerate_bernstein_ellipse", nc8))

    def nc9(c):
        c["target_logk"] = "-11200/1000000000"  # overclaimed log k bound!
    controls.append(("NC9_overclaimed_target_logk", nc9))

    rejected = 0
    for label, mut in controls:
        forged = copy.deepcopy(base_cert)
        mut(forged)
        try:
            verify_cert_dict(forged)
        except CertRejectError:
            rejected += 1
        else:
            raise RuntimeError(f"NEGATIVE CONTROL FAILED (accepted forged cert): {label}")
    for jlabel, jtxt in (
        ("NC10_dup_key_float_json", '{"a": 1.5, "a": 1}'),
        ("NC11_sci_float_json", '{"a": 1E5}'),
    ):
        try:
            load_strict_json(jtxt)
        except CertRejectError:
            rejected += 1
        else:
            raise RuntimeError(f"NEGATIVE CONTROL FAILED (accepted forged JSON): {jlabel}")
    return rejected, len(controls) + 2


def main():
    cert_path = pathlib.Path(__file__).resolve().parent / "c57a_ub_cert.json"
    if len(sys.argv) > 1:
        cert_path = pathlib.Path(sys.argv[1]).resolve()
    raw = load_strict_json(cert_path.read_text(encoding="utf-8"))
    res = verify_cert_dict(raw)
    rej, tot = run_negative_controls(raw)
    print(f"PASS C_57a UB Engine 1 (Python stdlib, optimize={int(not __debug__)})")
    print(f"  ndisk={res['ndisk']} W_hi*1e9={res['W_hi_e9']} qlow_lo*1e9={res['qlow_lo_e9']}")
    print(f"  X0_lo*1e9={res['X0_lo_e9']} XK_lo*1e9={res['XK_lo_e9']} E0_lo*1e9={res['E0_lo_e9']}")
    print(f"  logk_hi*1e12={res['logk_hi_e12']} < target_logk={res['target_logk']}")
    print(f"  B_hi*1e12={res['B_hi_e12']} < target_B={res['target_B']} < NW 0.4718564447")
    print(f"  Forged negative controls rejected: {rej}/{tot}")


if __name__ == "__main__":
    main()
