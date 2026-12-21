#!/usr/bin/env python3
"""
Engine 1 Independent Zero-Float Pure-Stdlib Verifier for C_86a Upper Bound
(Schur-Siegel-Smyth Trace Constant).

Unconditionally certifies Smith [Smi24] Proposition 5.15 / Theorem 1.5:
  1. Layer A (Exact Fraction): strict knot positivity & ordering, zero boundary
     densities, nonnegative interior densities, exact mass m > 0, exact trace T,
     exact bound T/m strictly below live teorth/optimizationproblems SOTA
     [NW2026-86aC] = 18054617859/10000000000 (1.8054617859), exact slope-jump
     moment identities, sum(b_j deg(Q_j)) < m, and primitivity + distinctness +
     irreducibility in Z[x] of all 27 auxiliary polynomials via exact Rabin F_p[x]
     certificates.
  2. Layer B (Exact 128-bit pure-BigInt Interval Arithmetic + Gershgorin Root
     Certification): certifies all complex roots of every Q_j via the exact
     Weierstrass-Durand-Kerner / Gershgorin disjoint disk theorem and proves
     int log|Q_j(x)| dmu(x) > 0 for every j using certified multipole macro-blocks.
  3. Layer C (Exact 128-bit pure-BigInt Interval Arithmetic): proves
     f(x) = U_mu(x) - sum_j b_j log|Q_j(x)| > 0 across EVERY active support cell
     using 3-level far-field Taylor models (for both mu and Layer-B-certified
     polynomial roots) with rigorous geometric remainders, Abel-summed near-field
     knots, exact near-root log/derivative bounds, quadratic 2nd-derivative vertex
     bounds, and adaptive bisection.

Engineering guarantees:
  - Pure Python stdlib ONLY (0 third-party imports, 0 math import).
  - ZERO floats, ZERO float literals, ZERO ast.Assert, ZERO eval/exec.
  - Strict JSON loader rejecting floats, duplicate keys, non-finite constants,
    and invalid unicode escapes.
  - 14 built-in adversarial negative controls.
"""

import copy
import hashlib
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

PREC = 128
UNIT = 1 << PREC
LIVE_SOTA_NUM = 18054617859
LIVE_SOTA_DEN = 10000000000
LIVE_SOTA = Fraction(LIVE_SOTA_NUM, LIVE_SOTA_DEN)
MAX_INT_BITS = 512


class CertRejectError(Exception):
    pass


def req(cond, msg):
    if not cond:
        raise CertRejectError(msg)


# ---------------------------------------------------------------------------
# Strict Zero-Float, Zero-Duplicate-Key JSON Loader
# ---------------------------------------------------------------------------
def _reject_float(s):
    raise CertRejectError(f"JSON float literal forbidden: {s}")


def _reject_const(s):
    raise CertRejectError(f"JSON non-finite constant forbidden: {s}")


def _no_dup_pairs(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise CertRejectError(f"Duplicate JSON key forbidden: {k}")
        out[k] = v
    return out


def _reject_surrogates(root):
    stack = [root]
    while stack:
        cur = stack.pop()
        if isinstance(cur, str):
            try:
                cur.encode("utf-8")
            except UnicodeEncodeError:
                raise CertRejectError("Lone UTF-16 surrogate forbidden in JSON string")
        elif isinstance(cur, dict):
            for k, v in cur.items():
                stack.append(k)
                stack.append(v)
        elif isinstance(cur, list):
            stack.extend(cur)


def parse_strict_json(raw_text):
    req(isinstance(raw_text, str), "JSON input must be text")
    try:
        obj = json.loads(
            raw_text,
            parse_float=_reject_float,
            parse_constant=_reject_const,
            object_pairs_hook=_no_dup_pairs,
        )
    except CertRejectError:
        raise
    except Exception as exc:
        raise CertRejectError(f"Malformed JSON: {exc}")
    req(isinstance(obj, dict), "Top-level JSON must be an object")
    _reject_surrogates(obj)
    return obj


def parse_int_str(val, label):
    req(isinstance(val, str), f"{label}: must be integer string")
    s = val.strip()
    req(len(s) > 0, f"{label}: empty integer string")
    req(s.isascii() and (s.isdigit() or (s[0] == "-" and len(s) > 1 and s[1:].isdigit())), f"{label}: invalid integer '{s}'")
    v = int(s)
    req(v.bit_length() <= MAX_INT_BITS, f"{label}: bit length exceeded")
    return v


def parse_exact_int(val, label):
    req(isinstance(val, int) and not isinstance(val, bool), f"{label}: must be JSON integer")
    req(val.bit_length() <= MAX_INT_BITS, f"{label}: bit length exceeded")
    return val


def parse_exact_rat(val, label):
    req(isinstance(val, str), f"{label}: must be rational string")
    s = val.strip()
    req(len(s) > 0, f"{label}: empty string")
    for bad in (".", "e", "E", " ", "\t", "\n", "\r", "+"):
        req(bad not in s, f"{label}: forbidden char in '{s}'")
    if "/" in s:
        parts = s.split("/")
        req(len(parts) == 2, f"{label}: malformed fraction")
        num = parse_int_str(parts[0], label + ".num")
        den = parse_int_str(parts[1], label + ".den")
        req(den > 0, f"{label}: denominator <= 0")
        return Fraction(num, den)
    return Fraction(parse_int_str(s, label), 1)


# ---------------------------------------------------------------------------
# Pure-Integer Utilities & 160-Bit Outward-Rounded Interval Arithmetic
# ---------------------------------------------------------------------------
def int_gcd(a, b):
    a = abs(a)
    b = abs(b)
    while b:
        a, b = b, a % b
    return a


def int_isqrt(n):
    req(n >= 0, "int_isqrt: negative argument")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def ceil_div(a, b):
    req(b > 0, "ceil_div: nonpositive denominator")
    return -((-a) // b)


def iv_from_int(n):
    v = n * UNIT
    return (v, v)


def iv_from_frac(num, den):
    req(den > 0, "iv_from_frac: nonpositive denom")
    n = num * UNIT
    return (n // den, ceil_div(n, den))


def iv_from_Fraction(fr):
    return iv_from_frac(fr.numerator, fr.denominator)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_mul(a, b):
    p1 = a[0] * b[0]
    p2 = a[0] * b[1]
    p3 = a[1] * b[0]
    p4 = a[1] * b[1]
    lo = p1
    if p2 < lo:
        lo = p2
    if p3 < lo:
        lo = p3
    if p4 < lo:
        lo = p4
    hi = p1
    if p2 > hi:
        hi = p2
    if p3 > hi:
        hi = p3
    if p4 > hi:
        hi = p4
    return (lo >> PREC, -((-hi) >> PREC))


def iv_scale_int(a, k):
    if k >= 0:
        return (a[0] * k, a[1] * k)
    return (a[1] * k, a[0] * k)


def iv_sqr(a):
    alo, ahi = a
    if alo >= 0:
        return ((alo * alo) >> PREC, -((-(ahi * ahi)) >> PREC))
    if ahi <= 0:
        return ((ahi * ahi) >> PREC, -((-(alo * alo)) >> PREC))
    m = -alo if -alo > ahi else ahi
    return (0, -((-(m * m)) >> PREC))


def iv_abs(a):
    alo, ahi = a
    if alo >= 0:
        return (alo, ahi)
    if ahi <= 0:
        return (-ahi, -alo)
    return (0, -alo if -alo > ahi else ahi)


def iv_div(a, b):
    blo, bhi = b
    req(blo > 0 or bhi < 0, "iv_div: denominator interval contains zero")
    if blo > 0:
        inv_lo = (UNIT * UNIT) // bhi
        inv_hi = ceil_div(UNIT * UNIT, blo)
    else:
        p_lo = -bhi
        p_hi = -blo
        inv_lo = -ceil_div(UNIT * UNIT, p_lo)
        inv_hi = -((UNIT * UNIT) // p_hi)
    return iv_mul(a, (inv_lo, inv_hi))


def iv_sqrt_nonneg(a):
    alo, ahi = a
    req(alo >= 0, "iv_sqrt_nonneg: negative lower bound")
    s_lo = int_isqrt(alo << PREC)
    t_hi = ahi << PREC
    s_hi = int_isqrt(t_hi)
    if s_hi * s_hi < t_hi:
        s_hi += 1
    return (s_lo, s_hi)


def iv_contains_zero(a):
    return a[0] <= 0 <= a[1]


def iv_hull(a, b):
    return (a[0] if a[0] < b[0] else b[0], a[1] if a[1] > b[1] else b[1])


IV_ZERO = (0, 0)
IV_ONE = (UNIT, UNIT)
IV_TWO = (2 * UNIT, 2 * UNIT)
IV_HALF = (UNIT >> 1, UNIT >> 1)
IV_QUARTER = (UNIT >> 2, UNIT >> 2)
IV_3HALF = ((3 * UNIT) >> 1, (3 * UNIT) >> 1)
IV_THREE = (3 * UNIT, 3 * UNIT)


# ---------------------------------------------------------------------------
# Pure-Integer 128-Bit Outward-Rounded log (64-entry table) and atan2
# ---------------------------------------------------------------------------
def unit_log_ratio_exact(a, b):
    """Startup exact outward bounds on UNIT * log(a / b) for 1 <= a / b <= 2."""
    req(b > 0 and b <= a <= 2 * b, "unit_log_ratio_exact: out of [1, 2]")
    if a == b:
        return (0, 0)
    lo = ((a - b) * UNIT) // (a + b)
    hi = ceil_div((a - b) * UNIT, a + b)
    step_lo = (lo * lo) >> PREC
    step_hi = -((-(hi * hi)) >> PREC)
    acc_lo = 0
    acc_hi = 0
    for j in range(44):
        d = 2 * j + 1
        acc_lo += lo // d
        acc_hi += ceil_div(hi, d)
        lo = (lo * step_lo) >> PREC
        hi = -((-(hi * step_hi)) >> PREC)
    tail = ceil_div(2 * hi * UNIT, 89 * (UNIT - step_hi))
    return (2 * acc_lo, 2 * acc_hi + tail)


LOG_TAB = [unit_log_ratio_exact(64 + m, 64) for m in range(65)]
LOG2_IV = LOG_TAB[64]


def unit_log_ratio(a, b):
    """Fast table-assisted outward bounds on UNIT * log(a / b) for 1 <= a / b <= 2."""
    req(b > 0 and b <= a <= 2 * b, "unit_log_ratio: out of [1, 2]")
    if a == b:
        return (0, 0)
    m = ((128 * a + b) // (2 * b)) - 64
    if m < 0:
        m = 0
    elif m > 64:
        m = 64
    u = 64 * a
    v = (64 + m) * b
    base_lo, base_hi = LOG_TAB[m]
    if u == v:
        return (base_lo, base_hi)
    if u > v:
        sgn = 1
        diff = u - v
    else:
        sgn = -1
        diff = v - u
    tot = u + v
    req(256 * diff <= tot, "unit_log_ratio: table reduction bound failed")
    lo = (diff * UNIT) // tot
    hi = ceil_div(diff * UNIT, tot)
    step_lo = (lo * lo) >> PREC
    step_hi = -((-(hi * hi)) >> PREC)
    acc_lo = 0
    acc_hi = 0
    for j in range(9):
        d = 2 * j + 1
        acc_lo += lo // d
        acc_hi += ceil_div(hi, d)
        lo = (lo * step_lo) >> PREC
        hi = -((-(hi * step_hi)) >> PREC)
    tail = ceil_div(2 * hi * UNIT, 19 * (UNIT - step_hi))
    d_lo = 2 * acc_lo
    d_hi = 2 * acc_hi + tail
    if sgn > 0:
        return (base_lo + d_lo, base_hi + d_hi)
    return (base_lo - d_hi, base_hi - d_lo)


def log_point_pos(val):
    """Outward bounds on UNIT * log(val / UNIT) for integer val > 0."""
    req(val > 0, "log_point_pos: nonpositive argument")
    a = val
    b = UNIT
    k = a.bit_length() - (PREC + 1)
    if k < 0:
        a <<= -k
    elif k > 0:
        b <<= k
    if a < b:
        a <<= 1
        k -= 1
    lo, hi = unit_log_ratio(a, b)
    if k >= 0:
        return (lo + k * LOG2_IV[0], hi + k * LOG2_IV[1])
    return (lo + k * LOG2_IV[1], hi + k * LOG2_IV[0])


def iv_log_pos(a):
    req(a[0] > 0, "iv_log_pos: nonpositive lower bound")
    r_lo = log_point_pos(a[0])
    if a[1] == a[0]:
        return r_lo
    da = a[1] - a[0]
    if (da << 40) <= a[0]:
        return (r_lo[0], r_lo[1] + ceil_div(da * UNIT, a[0]))
    return (r_lo[0], log_point_pos(a[1])[1])


def atan_small_iv(s_iv):
    """Outward bounds on atan(s) for 0 <= s_lo <= s_hi <= UNIT // 4."""
    req(0 <= s_iv[0] <= s_iv[1] <= (UNIT >> 2), "atan_small_iv: out of [0, 1/4]")
    if s_iv[1] == 0:
        return (0, 0)
    s2 = iv_sqr(s_iv)
    p = s_iv
    acc_lo = 0
    acc_hi = 0
    for k in range(40):
        d = 2 * k + 1
        if (k & 1) == 0:
            acc_lo += p[0] // d
            acc_hi += ceil_div(p[1], d)
        else:
            acc_lo -= ceil_div(p[1], d)
            acc_hi -= p[0] // d
        p = iv_mul(p, s2)
    # After k=39 (odd), remainder is in [0, s^81 / 81] <= [0, p[1] / 81]
    acc_hi += ceil_div(p[1], 81)
    return (acc_lo, acc_hi)


def atan_unit_iv(t_iv):
    """Outward bounds on atan(t) for 0 <= t_lo <= t_hi <= UNIT using 2 halvings."""
    req(0 <= t_iv[0] <= t_iv[1] <= UNIT, "atan_unit_iv: out of [0, 1]")
    if t_iv[1] == 0:
        return (0, 0)
    # Halving g(t) = t / (1 + sqrt(1 + t^2)) is strictly increasing on [0, 1]
    def halve_point(v):
        v_iv = (v, v)
        den = iv_add(IV_ONE, iv_sqrt_nonneg(iv_add(IV_ONE, iv_sqr(v_iv))))
        return iv_div(v_iv, den)
    # Halve twice for lo and hi independently using monotonicity
    s_lo1 = halve_point(t_iv[0])
    s_lo2 = iv_div((s_lo1[0], s_lo1[0]), iv_add(IV_ONE, iv_sqrt_nonneg(iv_add(IV_ONE, iv_sqr((s_lo1[0], s_lo1[0]))))))
    s_hi1 = halve_point(t_iv[1])
    s_hi2 = iv_div((s_hi1[1], s_hi1[1]), iv_add(IV_ONE, iv_sqrt_nonneg(iv_add(IV_ONE, iv_sqr((s_hi1[1], s_hi1[1]))))))
    res_lo = atan_small_iv(s_lo2)[0] * 4
    res_hi = atan_small_iv(s_hi2)[1] * 4
    return (res_lo, res_hi)


# Machin's formula: pi = 16*atan(1/5) - 4*atan(1/239)
PI_IV = iv_sub(
    iv_scale_int(atan_small_iv(iv_from_frac(1, 5)), 16),
    iv_scale_int(atan_small_iv(iv_from_frac(1, 239)), 4),
)
HALF_PI_IV = (PI_IV[0] >> 1, -((-PI_IV[1]) >> 1))


def atan2_point_pos_y(y_val, x_val):
    """Outward bounds on atan2(y_val, x_val) for integer y_val > 0."""
    req(y_val > 0, "atan2_point_pos_y: y <= 0")
    if x_val == 0:
        return HALF_PI_IV
    if x_val > 0:
        if y_val <= x_val:
            return atan_unit_iv(iv_from_frac(y_val, x_val))
        return iv_sub(HALF_PI_IV, atan_unit_iv(iv_from_frac(x_val, y_val)))
    ax = -x_val
    if y_val <= ax:
        return iv_sub(PI_IV, atan_unit_iv(iv_from_frac(y_val, ax)))
    return iv_add(HALF_PI_IV, atan_unit_iv(iv_from_frac(ax, y_val)))


def iv_atan2_pos_y(y_iv, x_iv):
    """Exact monotone enclosure of atan2(y, x) on [y_lo, y_hi] x [x_lo, x_hi] with y_lo > 0."""
    ylo, yhi = y_iv
    xlo, xhi = x_iv
    req(ylo > 0, "iv_atan2_pos_y: y interval not strictly positive")
    if xlo >= 0:
        lo = atan2_point_pos_y(ylo, xhi)[0]
        hi = atan2_point_pos_y(yhi, xlo)[1]
    elif xhi <= 0:
        lo = atan2_point_pos_y(yhi, xhi)[0]
        hi = atan2_point_pos_y(ylo, xlo)[1]
    else:
        lo = atan2_point_pos_y(ylo, xhi)[0]
        hi = atan2_point_pos_y(ylo, xlo)[1]
    return (lo, hi)


# ---------------------------------------------------------------------------
# Kernel Functions G(u), G'(u), and G_complex(dx, y)
# ---------------------------------------------------------------------------
def iv_G_real(u):
    if u[0] == 0 and u[1] == 0:
        return IV_ZERO
    if iv_contains_zero(u):
        umax = -u[0] if -u[0] > u[1] else u[1]
        req(umax <= 2 * UNIT, "iv_G_real: zero-containing interval too wide")
        g_umax = iv_G_real((umax, umax))
        return (g_umax[0], 0)
    au = iv_abs(u)
    return iv_mul(iv_mul(IV_HALF, iv_sqr(u)), iv_sub(iv_log_pos(au), IV_3HALF))


def iv_G_prime_real(u):
    if u[0] == 0 and u[1] == 0:
        return IV_ZERO
    if iv_contains_zero(u):
        umax = -u[0] if -u[0] > u[1] else u[1]
        req(umax <= UNIT // 3, "iv_G_prime_real: zero-containing interval too wide")
        um_iv = (umax, umax)
        bnd = iv_mul(um_iv, iv_sub(IV_ONE, iv_log_pos(um_iv)))
        return (-bnd[1], bnd[1])
    au = iv_abs(u)
    return iv_mul(u, iv_sub(iv_log_pos(au), IV_ONE))


def iv_G_complex(dx, y):
    req(y[0] > 0, "iv_G_complex: y must be strictly positive")
    dx2 = iv_sqr(dx)
    y2 = iv_sqr(y)
    r2 = iv_add(dx2, y2)
    t1 = iv_mul(iv_mul(IV_QUARTER, iv_sub(dx2, y2)), iv_sub(iv_log_pos(r2), IV_THREE))
    t2 = iv_mul(iv_mul(dx, y), iv_atan2_pos_y(y, dx))
    return iv_sub(t1, t2)


# ---------------------------------------------------------------------------
# Pure-Integer Rabin Irreducibility Test over F_p[x]
# ---------------------------------------------------------------------------
def is_prime_int(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def prime_factors_int(n):
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def fp_mod(a, p):
    out = [c % p for c in a]
    while out and out[-1] == 0:
        out.pop()
    return out


def fp_mul(a, b, p):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % p
    return fp_mod(out, p)


def fp_rem(a, b, p):
    a = fp_mod(a, p)
    b = fp_mod(b, p)
    req(len(b) > 0, "fp_rem: division by zero poly")
    inv_lc = pow(b[-1], p - 2, p)
    db = len(b) - 1
    while len(a) - 1 >= db:
        coef = (a[-1] * inv_lc) % p
        sh = len(a) - 1 - db
        for i in range(db + 1):
            a[sh + i] = (a[sh + i] - coef * b[i]) % p
        while a and a[-1] == 0:
            a.pop()
    return a


def fp_gcd(a, b, p):
    a = fp_mod(a, p)
    b = fp_mod(b, p)
    while b:
        a, b = b, fp_rem(a, b, p)
    if a:
        inv_lc = pow(a[-1], p - 2, p)
        a = [(c * inv_lc) % p for c in a]
    return a


def fp_pow(base, exp, mod_poly, p):
    res = [1]
    b = fp_rem(base, mod_poly, p)
    e = exp
    while e > 0:
        if e & 1:
            res = fp_rem(fp_mul(res, b, p), mod_poly, p)
        b = fp_rem(fp_mul(b, b, p), mod_poly, p)
        e >>= 1
    return res


def verify_irred_rabin(coeffs, p):
    req(is_prime_int(p) and p <= 100000, f"Invalid inert prime {p}")
    d = len(coeffs) - 1
    req(d >= 1, "Polynomial degree < 1")
    req(coeffs[-1] % p != 0, f"Inert prime {p} divides leading coefficient")
    f = fp_mod(coeffs, p)
    req(len(f) - 1 == d, "Degree dropped mod p")
    if d == 1:
        return
    pfs = prime_factors_int(d)
    steps = sorted(set([d // q for q in pfs] + [d]))
    xp = [0, 1]
    cur = 0
    for st in steps:
        while cur < st:
            xp = fp_pow(xp, p, f, p)
            cur += 1
        diff = list(xp)
        while len(diff) < 2:
            diff.append(0)
        diff[1] = (diff[1] - 1) % p
        diff = fp_mod(diff, p)
        if st < d:
            g = fp_gcd(diff, f, p)
            req(len(g) == 1, f"Rabin irreducibility failed at step {st} mod {p}")
        else:
            req(len(diff) == 0, f"Rabin irreducibility failed x^(p^d) != x mod {p}")


# ---------------------------------------------------------------------------
# Layer A: Exact Rational Measure, Live SOTA Gate, & Rabin Irreducibility
# ---------------------------------------------------------------------------
def verify_layer_a(cert):
    req(isinstance(cert, dict), "Certificate must be JSON object")
    for k in ("schema", "claimed_bound_exact", "knot_scale_bits", "dens_scale_bits",
              "root_scale_bits", "knot_ints", "dens_ints", "b_ints", "polynomials"):
        req(k in cert, f"Missing required top-level key '{k}'")
    req(cert["schema"] == "teorth_c86a_ub_smith_pwlinear_v1", "Unexpected schema")

    bits_k = parse_exact_int(cert["knot_scale_bits"], "knot_scale_bits")
    bits_d = parse_exact_int(cert["dens_scale_bits"], "dens_scale_bits")
    bits_r = parse_exact_int(cert["root_scale_bits"], "root_scale_bits")
    req(1 <= bits_k <= 64 and 1 <= bits_d <= 128 and 32 <= bits_r <= 160, "Scale bits out of range")
    sc_k = 1 << bits_k
    sc_d = 1 << bits_d

    raw_knots = cert["knot_ints"]
    raw_dens = cert["dens_ints"]
    raw_b = cert["b_ints"]
    raw_polys = cert["polynomials"]
    req(isinstance(raw_knots, list) and isinstance(raw_dens, list), "knot_ints/dens_ints must be lists")
    req(len(raw_knots) == len(raw_dens) and len(raw_knots) >= 3, "Invalid knot/density lengths")
    req(isinstance(raw_polys, list) and isinstance(raw_b, list), "polynomials/b_ints must be lists")
    req(len(raw_polys) == len(raw_b) and len(raw_polys) >= 1, "Invalid polynomial/weight lengths")

    knots = [parse_int_str(x, f"knot_ints[{i}]") for i, x in enumerate(raw_knots)]
    dens_i = [parse_int_str(x, f"dens_ints[{i}]") for i, x in enumerate(raw_dens)]
    b_i = [parse_int_str(x, f"b_ints[{j}]") for j, x in enumerate(raw_b)]
    declared_bound = parse_exact_rat(cert["claimed_bound_exact"], "claimed_bound_exact")

    req(knots[0] > 0, "Leftmost knot must be strictly positive")
    for i in range(len(knots) - 1):
        req(knots[i + 1] > knots[i], f"Knots not strictly increasing at {i}")

    req(dens_i[0] == 0 and dens_i[-1] == 0, "Boundary densities must be zero")
    has_pos = False
    for i, dv in enumerate(dens_i):
        req(dv >= 0, f"Negative nodal density at {i}")
        if dv > 0:
            has_pos = True
    req(has_pos, "All nodal densities are zero")

    edges = [Fraction(k, sc_k) for k in knots]
    dens = [Fraction(d, sc_d) for d in dens_i]
    b_weights = [Fraction(b, sc_d) for b in b_i]

    # Exact mass m and exact first moment T
    m = Fraction(0)
    T = Fraction(0)
    for i in range(len(edges) - 1):
        a = edges[i]
        c = edges[i + 1]
        hi = c - a
        rL = dens[i]
        rR = dens[i + 1]
        m += hi * (rL + rR) / 2
        T += hi * ((2 * a + c) * rL + (a + 2 * c) * rR) / 6
    req(m > 0, "Total mass m <= 0")

    actual_bound = T / m
    req(actual_bound == declared_bound, f"Declared bound {declared_bound} != exact T/m = {actual_bound}")
    # EXPLICIT LIVE SOTA GATE: strictly beat [NW2026-86aC] = 18054617859/10000000000
    req(actual_bound < LIVE_SOTA, f"Live SOTA gate failed: {actual_bound} >= {LIVE_SOTA}")

    polys = []
    poly_roots_raw = []
    seen_polys = set()
    deg_sum = Fraction(0)
    for j, entry in enumerate(raw_polys):
        req(isinstance(entry, dict), f"polynomials[{j}] must be object")
        for pk in ("coeffs", "inert_prime", "roots_dyadic"):
            req(pk in entry, f"polynomials[{j}] missing '{pk}'")
        raw_c = entry["coeffs"]
        req(isinstance(raw_c, list) and len(raw_c) >= 2, f"polynomials[{j}].coeffs degree < 1")
        coeffs = [parse_exact_int(cv, f"poly[{j}].c") for cv in raw_c]
        req(coeffs[-1] > 0, f"polynomials[{j}] leading coeff <= 0")
        g = 0
        for cv in coeffs:
            g = int_gcd(g, cv)
        req(g == 1, f"polynomials[{j}] not primitive (content={g})")
        key = tuple(coeffs)
        req(key not in seen_polys, f"polynomials[{j}] duplicate polynomial")
        seen_polys.add(key)

        p_in = parse_exact_int(entry["inert_prime"], f"poly[{j}].inert_prime")
        verify_irred_rabin(coeffs, p_in)

        bj = b_weights[j]
        req(bj > 0, f"b[{j}] <= 0")
        deg_sum += bj * (len(coeffs) - 1)

        r_raw = entry["roots_dyadic"]
        req(isinstance(r_raw, list) and len(r_raw) == len(coeffs) - 1, f"poly[{j}] root count mismatch")
        roots_j = []
        for k_r, pair in enumerate(r_raw):
            req(isinstance(pair, list) and len(pair) == 2, f"poly[{j}].roots[{k_r}] malformed")
            ur = parse_int_str(pair[0], f"poly[{j}].r[{k_r}].re")
            ui = parse_int_str(pair[1], f"poly[{j}].r[{k_r}].im")
            roots_j.append((ur, ui))
        polys.append(coeffs)
        poly_roots_raw.append(roots_j)

    req(deg_sum < m, "Degree sum sum(b_j deg(Q_j)) >= m")

    slopes = [(dens[i + 1] - dens[i]) / (edges[i + 1] - edges[i]) for i in range(len(edges) - 1)]
    slope_jumps = [slopes[0]] + [slopes[i] - slopes[i - 1] for i in range(1, len(slopes))] + [-slopes[-1]]

    s0 = sum(slope_jumps)
    s1 = sum(si * ei for si, ei in zip(slope_jumps, edges))
    s2 = sum(si * ei * ei for si, ei in zip(slope_jumps, edges))
    req(s0 == 0 and s1 == 0 and s2 == 2 * m, "Slope-jump moment identity failed")

    return {
        "edges": edges,
        "dens": dens,
        "polys": polys,
        "poly_roots_raw": poly_roots_raw,
        "root_scale_bits": bits_r,
        "b": b_weights,
        "m": m,
        "T": T,
        "bound": actual_bound,
        "deg_sum": deg_sum,
        "slopes": slopes,
        "slope_jumps": slope_jumps,
    }


# ---------------------------------------------------------------------------
# Layer B: Exact Gershgorin Root Certification & int log|Q_j| dmu > 0
# ---------------------------------------------------------------------------
def certify_poly_roots_gershgorin(coeffs, roots_raw, root_bits):
    """Certify all d simple roots via Weierstrass-Durand-Kerner / Gershgorin disjoint disks.

    Returns (real_root_ivs, upper_root_ivs) where each upper root has a verified
    conjugate partner and strictly positive imaginary interval.
    """
    d = len(coeffs) - 1
    sc = 1 << root_bits
    lc = coeffs[-1]
    z_fracs = [(Fraction(ur, sc), Fraction(ui, sc)) for ur, ui in roots_raw]

    rad2_list = []
    rad_unit_list = []
    for k in range(d):
        zkr, zki = z_fracs[k]
        qr = Fraction(0)
        qi = Fraction(0)
        for c in reversed(coeffs):
            qr, qi = qr * zkr - qi * zki + c, qr * zki + qi * zkr
        num2 = qr * qr + qi * qi
        den2 = Fraction(lc * lc, 1)
        for l in range(d):
            if l == k:
                continue
            dr = zkr - z_fracs[l][0]
            di = zki - z_fracs[l][1]
            dist2 = dr * dr + di * di
            req(dist2 > 0, "Duplicate root center in Gershgorin certificate")
            den2 *= dist2
        # Gershgorin radius r_k satisfies r_k^2 = d^2 * |Q(z_k)|^2 / (lc^2 * prod |z_k - z_l|^2)
        rk2 = Fraction(d * d, 1) * num2 / den2
        rad2_list.append(rk2)
        # Exact ceiling of r_k * UNIT
        scaled_r2_ceil = ceil_div(rk2.numerator * (UNIT * UNIT), rk2.denominator)
        ru = int_isqrt(scaled_r2_ceil)
        if ru * ru < scaled_r2_ceil:
            ru += 1
        rad_unit_list.append(ru)

    # Verify strict pairwise disjointness of all d closed Gershgorin disks:
    # Need sqrt(r_k^2) + sqrt(r_l^2) < sqrt(dist2), sufficient & exact:
    # (r_k + r_l)^2 <= 2*(r_k^2 + r_l^2) < dist2 (actually check exact: r_k^2 + r_l^2 < dist2 AND 4*r_k^2*r_l^2 < (dist2 - r_k^2 - r_l^2)^2)
    for k in range(d):
        for l in range(k + 1, d):
            dr = z_fracs[k][0] - z_fracs[l][0]
            di = z_fracs[k][1] - z_fracs[l][1]
            dist2 = dr * dr + di * di
            diff = dist2 - rad2_list[k] - rad2_list[l]
            req(diff > 0 and Fraction(4) * rad2_list[k] * rad2_list[l] < diff * diff,
                f"Gershgorin root disks {k} and {l} are NOT disjoint")

    # Classify certified real roots (im_center == 0 -> unique root in symmetric disk => strictly real!)
    # and strictly non-real conjugate pairs (im_center > 0 with matching exact conjugate center (u, -v)!)
    real_ivs = []
    upper_ivs = []
    used = [False] * d
    for k in range(d):
        if used[k]:
            continue
        ur, ui = roots_raw[k]
        ru = rad_unit_list[k]
        re_c = iv_from_frac(ur, sc)
        re_iv = (re_c[0] - ru, re_c[1] + ru)
        if ui == 0:
            real_ivs.append(re_iv)
            used[k] = True
        else:
            # Find exact conjugate partner
            partner = -1
            for l in range(k + 1, d):
                if not used[l] and roots_raw[l][0] == ur and roots_raw[l][1] == -ui:
                    partner = l
                    break
            req(partner >= 0, f"Non-real root {k} missing exact conjugate partner")
            ru_max = ru if ru >= rad_unit_list[partner] else rad_unit_list[partner]
            re_iv_h = (re_c[0] - ru_max, re_c[1] + ru_max)
            im_c = iv_from_frac(abs(ui), sc)
            im_iv_h = (im_c[0] - ru_max, im_c[1] + ru_max)
            req(im_iv_h[0] > 0, f"Non-real root {k} Gershgorin disk crosses real axis")
            upper_ivs.append((re_iv_h, im_iv_h))
            used[k] = True
            used[partner] = True
    req(len(real_ivs) + 2 * len(upper_ivs) == d, "Root classification count mismatch")
    return real_ivs, upper_ivs


def build_multipole_blocks(edges, slope_jumps, blk_size=48, order=14):
    """Partition nonzero slope jumps into multipole blocks for exact Layer B evaluation."""
    nz = [(edges[i], slope_jumps[i]) for i in range(len(edges)) if slope_jumps[i] != 0]
    blocks = []
    for start in range(0, len(nz), blk_size):
        chunk = nz[start:start + blk_size]
        e_lo = chunk[0][0]
        e_hi = chunk[-1][0]
        c_fr = (e_lo + e_hi) / 2
        R_fr = (e_hi - e_lo) / 2
        c_iv = iv_from_Fraction(c_fr)
        R_iv = iv_from_Fraction(R_fr)
        # Precompute exact rational moments S_m = sum s_i (e_i - c_B)^m for m=0..order, plus A_B = sum |s_i|
        S_iv = [IV_ZERO] * (order + 1)
        S_fr = [Fraction(0)] * (order + 1)
        A_fr = Fraction(0)
        pts_iv = []
        for ei, si in chunk:
            pts_iv.append((iv_from_Fraction(ei), iv_from_Fraction(si)))
            A_fr += abs(si)
            t = ei - c_fr
            pw = Fraction(1)
            for m_k in range(order + 1):
                S_fr[m_k] += si * pw
                pw *= t
        for m_k in range(order + 1):
            S_iv[m_k] = iv_from_Fraction(S_fr[m_k])
        A_iv = iv_from_Fraction(A_fr)
        R_pow_p1 = iv_from_Fraction(R_fr ** (order + 1))
        blocks.append((c_iv, R_iv, S_iv, A_iv, R_pow_p1, pts_iv))
    return blocks


def eval_block_for_real_root(re_iv, blk, order=14):
    c_iv, R_iv, S_iv, A_iv, R_pow_p1, pts_iv = blk
    w0 = iv_sub(re_iv, c_iv)
    aw0 = iv_abs(w0)
    # Use multipole if |w0| > 4 * R_blk (and aw0_lo > 0)
    if R_iv[1] > 0 and aw0[0] > 4 * R_iv[1]:
        log_aw0 = iv_log_pos(aw0)
        F0 = iv_mul(iv_mul(IV_HALF, iv_sqr(w0)), iv_sub(log_aw0, IV_3HALF))
        F1 = iv_mul(w0, iv_sub(log_aw0, IV_ONE))
        F2_half = iv_mul(IV_HALF, log_aw0)
        acc = iv_sub(iv_mul(S_iv[0], F0), iv_mul(S_iv[1], F1))
        acc = iv_add(acc, iv_mul(S_iv[2], F2_half))
        inv_w = iv_div(IV_ONE, w0)
        pw = inv_w  # w0^{-(k-2)} starting at k=3
        for k in range(3, order + 1):
            denom = k * (k - 1) * (k - 2)
            term = iv_mul(iv_mul(S_iv[k], iv_from_frac(1, denom)), pw)
            acc = iv_sub(acc, term)
            pw = iv_mul(pw, inv_w)
        # Rigorous remainder: |Err| <= A_B * R^{P+1} / ((P+1)*P*(P-1) * |w0|^{P-1} * (1 - R/|w0|))
        # After k=order, pw = w0^{-(order-1)}!
        q = iv_div(R_iv, aw0)
        one_minus_q = iv_sub(IV_ONE, q)
        req(one_minus_q[0] > 0, "Layer B real multipole convergence ratio >= 1")
        q_pm1 = IV_ONE
        for _ in range(order - 1):
            q_pm1 = iv_mul(q_pm1, q)
        rem = iv_div(
            iv_mul(iv_mul(A_iv, q_pm1), iv_sqr(R_iv)),
            iv_scale_int(one_minus_q, (order + 1) * order * (order - 1)),
        )
        return (acc[0] - rem[1], acc[1] + rem[1])
    acc = IV_ZERO
    for ei_iv, si_iv in pts_iv:
        acc = iv_add(acc, iv_mul(si_iv, iv_G_real(iv_sub(re_iv, ei_iv))))
    return acc


def eval_block_for_complex_root(re_iv, im_iv, blk, order=14):
    c_iv, R_iv, S_iv, A_iv, R_pow_p1, pts_iv = blk
    dx = iv_sub(re_iv, c_iv)
    r2 = iv_add(iv_sqr(dx), iv_sqr(im_iv))
    dist = iv_sqrt_nonneg(r2)
    if R_iv[1] > 0 and dist[0] > 4 * R_iv[1]:
        log_r2 = iv_log_pos(r2)
        at = iv_atan2_pos_y(im_iv, dx)
        # Re F(w0) = G_complex(dx, y)
        dx2 = iv_sqr(dx)
        y2 = iv_sqr(im_iv)
        re_F0 = iv_sub(
            iv_mul(iv_mul(IV_QUARTER, iv_sub(dx2, y2)), iv_sub(log_r2, IV_THREE)),
            iv_mul(iv_mul(dx, im_iv), at),
        )
        # Re F'(w0) = dx*(0.5*log(r2) - 1) - y*atan2(y, dx)
        re_F1 = iv_sub(
            iv_mul(dx, iv_sub(iv_mul(IV_HALF, log_r2), IV_ONE)),
            iv_mul(im_iv, at),
        )
        # 0.5 * Re log(w0) = 0.25 * log(r2)
        re_F2_half = iv_mul(IV_QUARTER, log_r2)
        acc = iv_sub(iv_mul(S_iv[0], re_F0), iv_mul(S_iv[1], re_F1))
        acc = iv_add(acc, iv_mul(S_iv[2], re_F2_half))
        # w0^{-1} = (dx - i*y) / r2
        inv_re = iv_div(dx, r2)
        inv_im = iv_neg(iv_div(im_iv, r2))
        pr, pi = inv_re, inv_im
        for k in range(3, order + 1):
            denom = k * (k - 1) * (k - 2)
            term = iv_mul(iv_mul(S_iv[k], iv_from_frac(1, denom)), pr)
            acc = iv_sub(acc, term)
            pr, pi = iv_sub(iv_mul(pr, inv_re), iv_mul(pi, inv_im)), iv_add(iv_mul(pr, inv_im), iv_mul(pi, inv_re))
        q = iv_div(R_iv, dist)
        one_minus_q = iv_sub(IV_ONE, q)
        req(one_minus_q[0] > 0, "Layer B complex multipole convergence ratio >= 1")
        q_pm1 = IV_ONE
        for _ in range(order - 1):
            q_pm1 = iv_mul(q_pm1, q)
        rem = iv_div(
            iv_mul(iv_mul(A_iv, q_pm1), iv_sqr(R_iv)),
            iv_scale_int(one_minus_q, (order + 1) * order * (order - 1)),
        )
        return (acc[0] - rem[1], acc[1] + rem[1])
    acc = IV_ZERO
    for ei_iv, si_iv in pts_iv:
        acc = iv_add(acc, iv_mul(si_iv, iv_G_complex(iv_sub(re_iv, ei_iv), im_iv)))
    return acc


def verify_layer_b(data):
    m_iv = iv_from_Fraction(data["m"])
    b_iv = [iv_from_Fraction(bj) for bj in data["b"]]
    blocks = build_multipole_blocks(data["edges"], data["slope_jumps"], blk_size=48, order=14)
    min_int_lo = None
    total_roots = 0
    all_real_roots = []
    all_upper_roots = []
    lc_log_sum = IV_ZERO
    for j, coeffs in enumerate(data["polys"]):
        real_ivs, upper_ivs = certify_poly_roots_gershgorin(
            coeffs, data["poly_roots_raw"][j], data["root_scale_bits"]
        )
        total_roots += len(real_ivs) + 2 * len(upper_ivs)
        bj = b_iv[j]
        lc = coeffs[-1]
        if lc > 1:
            log_lc = iv_log_pos(iv_from_int(lc))
            total = iv_mul(m_iv, log_lc)
            lc_log_sum = iv_add(lc_log_sum, iv_mul(bj, log_lc))
        else:
            total = IV_ZERO
        for re_iv in real_ivs:
            all_real_roots.append((bj, re_iv))
            for blk in blocks:
                total = iv_add(total, eval_block_for_real_root(re_iv, blk, order=14))
        for re_iv, im_iv in upper_ivs:
            all_upper_roots.append((bj, re_iv, im_iv))
            acc = IV_ZERO
            for blk in blocks:
                acc = iv_add(acc, eval_block_for_complex_root(re_iv, im_iv, blk, order=14))
            total = iv_add(total, iv_scale_int(acc, 2))
        req(total[0] > 0, f"Layer B failed: int log|Q[{j}]| dmu not strictly positive")
        if min_int_lo is None or total[0] < min_int_lo:
            min_int_lo = total[0]
    return min_int_lo, total_roots, (all_real_roots, all_upper_roots, lc_log_sum)


# ---------------------------------------------------------------------------
# Layer C: Exact 128-Bit Interval Positivity f(x) > 0 on All Active Cells
# ---------------------------------------------------------------------------
def iv_pow_pos(q, exp):
    res = IV_ONE
    base = q
    e = exp
    while e > 0:
        if e & 1:
            res = iv_mul(res, base)
        e >>= 1
        if e > 0:
            base = iv_sqr(base)
    return res


def build_far_taylor(c_iv, R_iv, e_far, s_far, far_reals, far_uppers, order=14):
    a = [IV_ZERO] * (order + 1)
    err0 = 0
    err1 = 0
    err2 = 0
    inv_d0 = iv_from_frac(1, (order + 1) * order * (order - 1))
    inv_d1 = iv_from_frac(1, order * (order - 1))
    inv_d2 = iv_from_frac(1, order - 1)
    for ei_iv, si_iv in zip(e_far, s_far):
        u0 = iv_sub(c_iv, ei_iv)
        au0 = iv_abs(u0)
        req(au0[0] > 4 * R_iv[1], "Layer C far-field separation condition violated")
        log_au0 = iv_log_pos(au0)
        a[0] = iv_add(a[0], iv_mul(si_iv, iv_mul(iv_mul(IV_HALF, iv_sqr(u0)), iv_sub(log_au0, IV_3HALF))))
        a[1] = iv_add(a[1], iv_mul(si_iv, iv_mul(u0, iv_sub(log_au0, IV_ONE))))
        a[2] = iv_add(a[2], iv_mul(si_iv, iv_mul(IV_HALF, log_au0)))
        inv_u = iv_div(IV_ONE, u0)
        p = inv_u
        for k in range(3, order + 1):
            a[k] = iv_add(a[k], iv_mul(si_iv, p))
            if k < order:
                p = iv_mul(p, inv_u)
        q = iv_mul(R_iv, iv_abs(inv_u))
        omq = iv_sub(IV_ONE, q)
        req(omq[0] > 0, "Layer C far-field geometric ratio >= 1")
        q_pm1 = iv_pow_pos(q, order - 1)
        base2 = iv_div(iv_mul(iv_abs(si_iv), q_pm1), omq)
        base1 = iv_mul(base2, R_iv)
        base0 = iv_mul(base1, R_iv)
        err2 += iv_mul(base2, inv_d2)[1]
        err1 += iv_mul(base1, inv_d1)[1]
        err0 += iv_mul(base0, inv_d0)[1]
    for k in range(3, order + 1):
        sgn = 1 if ((k - 3) & 1) == 0 else -1
        a[k] = iv_mul(a[k], iv_from_frac(sgn, k * (k - 1) * (k - 2)))

    inv_op1 = iv_from_frac(1, order + 1)
    sgn_real = [iv_from_frac(-1 if ((k - 1) & 1) == 0 else 1, k) for k in range(1, order + 1)]
    sgn_cplx = [iv_from_frac(-2 if ((k - 1) & 1) == 0 else 2, k) for k in range(1, order + 1)]

    for bj, re_iv in far_reals:
        u0 = iv_sub(c_iv, re_iv)
        au0 = iv_abs(u0)
        req(au0[0] > 4 * R_iv[1], "Layer C far-root real separation violated")
        a[0] = iv_sub(a[0], iv_mul(bj, iv_log_pos(au0)))
        inv_u = iv_div(IV_ONE, u0)
        p = inv_u
        for k in range(1, order + 1):
            a[k] = iv_add(a[k], iv_mul(bj, iv_mul(sgn_real[k - 1], p)))
            if k < order:
                p = iv_mul(p, inv_u)
        inv_au0 = iv_abs(inv_u)
        q = iv_mul(R_iv, inv_au0)
        omq = iv_sub(IV_ONE, q)
        req(omq[0] > 0, "Layer C far-root real ratio >= 1")
        inv_omq = iv_div(IV_ONE, omq)
        q_pm1 = iv_pow_pos(q, order - 1)
        q_p = iv_mul(q_pm1, q)
        q_pp1 = iv_mul(q_p, q)
        err0 += iv_mul(bj, iv_mul(iv_mul(q_pp1, inv_omq), inv_op1))[1]
        err1 += iv_mul(bj, iv_mul(iv_mul(q_p, inv_au0), inv_omq))[1]
        err2 += iv_mul(bj, iv_mul(iv_scale_int(iv_mul(q_pm1, iv_sqr(inv_au0)), order), iv_sqr(inv_omq)))[1]

    for bj, re_iv, im_iv in far_uppers:
        dx = iv_sub(c_iv, re_iv)
        r2 = iv_add(iv_sqr(dx), iv_sqr(im_iv))
        dist = iv_sqrt_nonneg(r2)
        req(dist[0] > 4 * R_iv[1], "Layer C far-root complex separation violated")
        a[0] = iv_sub(a[0], iv_mul(bj, iv_log_pos(r2)))
        inv_r2 = iv_div(IV_ONE, r2)
        inv_re = iv_mul(dx, inv_r2)
        inv_im = iv_neg(iv_mul(im_iv, inv_r2))
        pr, pi = inv_re, inv_im
        for k in range(1, order + 1):
            a[k] = iv_add(a[k], iv_mul(bj, iv_mul(sgn_cplx[k - 1], pr)))
            if k < order:
                pr, pi = iv_sub(iv_mul(pr, inv_re), iv_mul(pi, inv_im)), iv_add(iv_mul(pr, inv_im), iv_mul(pi, inv_re))
        inv_dist = iv_div(IV_ONE, dist)
        q = iv_mul(R_iv, inv_dist)
        omq = iv_sub(IV_ONE, q)
        req(omq[0] > 0, "Layer C far-root complex ratio >= 1")
        inv_omq = iv_div(IV_ONE, omq)
        q_pm1 = iv_pow_pos(q, order - 1)
        q_p = iv_mul(q_pm1, q)
        q_pp1 = iv_mul(q_p, q)
        bj2 = iv_scale_int(bj, 2)
        err0 += iv_mul(bj2, iv_mul(iv_mul(q_pp1, inv_omq), inv_op1))[1]
        err1 += iv_mul(bj2, iv_mul(iv_mul(q_p, inv_dist), inv_omq))[1]
        err2 += iv_mul(bj2, iv_mul(iv_scale_int(iv_mul(q_pm1, inv_r2), order), iv_sqr(inv_omq)))[1]

    return a, (-err0, err0), (-err1, err1), (-err2, err2)


def split_far_roots(c_iv, R_iv, reals, uppers):
    thr = 6 * R_iv[1]
    far_r, near_r = [], []
    for item in reals:
        au0 = iv_abs(iv_sub(c_iv, item[1]))
        if au0[0] > thr and au0[0] > 0:
            far_r.append(item)
        else:
            near_r.append(item)
    far_u, near_u = [], []
    for item in uppers:
        dx = iv_sub(c_iv, item[1])
        dist = iv_sqrt_nonneg(iv_add(iv_sqr(dx), iv_sqr(item[2])))
        if dist[0] > thr and dist[0] > 0:
            far_u.append(item)
        else:
            near_u.append(item)
    return far_r, near_r, far_u, near_u


def eval_taylor_012(t_iv, coeffs):
    v = IV_ZERO
    d1 = IV_ZERO
    d2 = IV_ZERO
    for ak in reversed(coeffs):
        d2 = iv_add(iv_mul(d2, t_iv), d1)
        d1 = iv_add(iv_mul(d1, t_iv), v)
        v = iv_add(iv_mul(v, t_iv), ak)
    return v, d1, iv_scale_int(d2, 2)


def verify_layer_c(data, cert_roots, max_block_cells=140, max_midi_cells=14, max_depth=24):
    edges = data["edges"]
    dens = data["dens"]
    slopes_ex = data["slopes"]
    sj_ex = data["slope_jumps"]
    all_real_roots, all_upper_roots, lc_log_sum = cert_roots

    edges_iv = [iv_from_Fraction(e) for e in edges]
    slopes_iv = [iv_from_Fraction(mj) for mj in slopes_ex]
    sj_iv = [iv_from_Fraction(s) for s in sj_ex]
    n_knots = len(edges)
    n_cells = n_knots - 1

    active_cells = [k for k in range(n_cells) if dens[k] > 0 or dens[k + 1] > 0]
    req(len(active_cells) > 0, "No active support cells found")

    def append_range_abel(e_out, s_out, L, R):
        if R <= L:
            return
        if slopes_ex[L] != 0:
            e_out.append(edges_iv[L])
            s_out.append(slopes_iv[L])
        for i in range(L + 1, R):
            if sj_ex[i] != 0:
                e_out.append(edges_iv[i])
                s_out.append(sj_iv[i])
        if slopes_ex[R - 1] != 0:
            e_out.append(edges_iv[R])
            s_out.append(iv_neg(slopes_iv[R - 1]))

    def group_cells(cell_list, max_cnt, max_w):
        out = []
        cur = [cell_list[0]]
        bs = edges[cell_list[0]]
        for k in cell_list[1:]:
            if k == cur[-1] + 1 and len(cur) < max_cnt and (edges[k + 1] - bs) <= max_w:
                cur.append(k)
            else:
                out.append(cur)
                cur = [k]
                bs = edges[k]
        out.append(cur)
        return out

    macro_blocks = group_cells(active_cells, max_block_cells, Fraction(1, 16))
    iv_neg_two = iv_from_int(-2)

    total_leaves = 0
    max_depth_seen = 0
    min_cert_lb = None

    for blk in macro_blocks:
        k0 = blk[0]
        k1 = blk[-1]
        c_blk_fr = (edges[k0] + edges[k1 + 1]) / 2
        R_blk_fr = (edges[k1 + 1] - edges[k0]) / 2
        c_blk = iv_from_Fraction(c_blk_fr)
        R_blk = iv_from_Fraction(R_blk_fr)
        far_thresh = 6 * R_blk_fr if 6 * R_blk_fr > Fraction(1, 1000000) else Fraction(1, 1000000)

        j_L = k0 - 1 if k0 > 0 else 0
        while j_L > 0 and abs(edges[j_L] - c_blk_fr) <= far_thresh:
            j_L -= 1
        j_R = k1 + 2 if k1 + 2 < n_cells else n_cells
        while j_R < n_cells and abs(edges[j_R] - c_blk_fr) <= far_thresh:
            j_R += 1

        e_far, s_far = [], []
        append_range_abel(e_far, s_far, 0, j_L)
        append_range_abel(e_far, s_far, j_R, n_cells)
        blk_far_r, blk_near_r, blk_far_u, blk_near_u = split_far_roots(c_blk, R_blk, all_real_roots, all_upper_roots)
        t_coeffs, err0_iv, err1_iv, err2_iv = build_far_taylor(
            c_blk, R_blk, e_far, s_far, blk_far_r, blk_far_u, order=14
        )
        t_coeffs[0] = iv_sub(t_coeffs[0], lc_log_sum)

        midi_blocks = group_cells(blk, max_midi_cells, Fraction(1, 128))
        for mblk in midi_blocks:
            m0 = mblk[0]
            m1 = mblk[-1]
            c_mid_fr = (edges[m0] + edges[m1 + 1]) / 2
            R_mid_fr = (edges[m1 + 1] - edges[m0]) / 2
            c_mid = iv_from_Fraction(c_mid_fr)
            R_mid = iv_from_Fraction(R_mid_fr)
            mfar_thresh = 6 * R_mid_fr if 6 * R_mid_fr > Fraction(1, 10000000) else Fraction(1, 10000000)

            m_L = m0 - 1 if m0 - 1 > j_L else j_L
            while m_L > j_L and abs(edges[m_L] - c_mid_fr) <= mfar_thresh:
                m_L -= 1
            m_R = m1 + 2 if m1 + 2 < j_R else j_R
            while m_R < j_R and abs(edges[m_R] - c_mid_fr) <= mfar_thresh:
                m_R += 1

            me_far, ms_far = [], []
            append_range_abel(me_far, ms_far, j_L, m_L)
            append_range_abel(me_far, ms_far, m_R, j_R)
            mid_far_r, mid_near_r, mid_far_u, mid_near_u = split_far_roots(c_mid, R_mid, blk_near_r, blk_near_u)
            if me_far or mid_far_r or mid_far_u:
                mt_coeffs, me0_iv, me1_iv, me2_iv = build_far_taylor(
                    c_mid, R_mid, me_far, ms_far, mid_far_r, mid_far_u, order=12
                )
            else:
                mt_coeffs = None
                me0_iv = me1_iv = me2_iv = IV_ZERO

            for cell_k in mblk:
                c_cell_fr = (edges[cell_k] + edges[cell_k + 1]) / 2
                r_cell_fr = (edges[cell_k + 1] - edges[cell_k]) / 2
                c_cell = iv_from_Fraction(c_cell_fr)
                r_cell = iv_from_Fraction(r_cell_fr)
                cfar_thresh = 6 * r_cell_fr if 6 * r_cell_fr > Fraction(1, 100000000) else Fraction(1, 100000000)

                c_L = cell_k - 1 if cell_k - 1 > m_L else m_L
                while c_L > m_L and abs(edges[c_L] - c_cell_fr) <= cfar_thresh:
                    c_L -= 1
                c_R = cell_k + 2 if cell_k + 2 < m_R else m_R
                while c_R < m_R and abs(edges[c_R] - c_cell_fr) <= cfar_thresh:
                    c_R += 1

                ce_far, cs_far = [], []
                append_range_abel(ce_far, cs_far, m_L, c_L)
                append_range_abel(ce_far, cs_far, c_R, m_R)
                cell_far_r, cell_near_r, cell_far_u, cell_near_u = split_far_roots(
                    c_cell, r_cell, mid_near_r, mid_near_u
                )
                if ce_far or cell_far_r or cell_far_u:
                    ct_coeffs, ce0_iv, ce1_iv, ce2_iv = build_far_taylor(
                        c_cell, r_cell, ce_far, cs_far, cell_far_r, cell_far_u, order=12
                    )
                else:
                    ct_coeffs = None
                    ce0_iv = ce1_iv = ce2_iv = IV_ZERO

                # Precompute telescoped Abel near-field knots for exact g_c and gp_c
                near_knots = []
                if cell_k - 1 >= c_L:
                    if slopes_ex[c_L] != 0:
                        near_knots.append((edges_iv[c_L], slopes_iv[c_L]))
                    for idx_n in range(c_L + 1, cell_k):
                        if sj_ex[idx_n] != 0:
                            near_knots.append((edges_iv[idx_n], sj_iv[idx_n]))
                if cell_k + 1 < c_R:
                    for idx_n in range(cell_k + 2, c_R):
                        if sj_ex[idx_n] != 0:
                            near_knots.append((edges_iv[idx_n], sj_iv[idx_n]))
                    if slopes_ex[c_R - 1] != 0:
                        near_knots.append((edges_iv[c_R], iv_neg(slopes_iv[c_R - 1])))

                def certify_sub(u_iv, v_iv, depth):
                    nonlocal total_leaves, max_depth_seen, min_cert_lb
                    if depth > max_depth_seen:
                        max_depth_seen = depth
                    r = iv_mul(IV_HALF, iv_sub(v_iv, u_iv))
                    c = iv_mul(IV_HALF, iv_add(u_iv, v_iv))
                    I_iv = (u_iv[0], v_iv[1])

                    uf_c, ufp_c, _ = eval_taylor_012(iv_sub(c, c_blk), t_coeffs)
                    _, _, ufpp_I = eval_taylor_012(iv_sub(I_iv, c_blk), t_coeffs)
                    g_c = iv_add(uf_c, err0_iv)
                    gp_c = iv_add(ufp_c, err1_iv)
                    L_lb = iv_add(ufpp_I, err2_iv)[0]

                    if mt_coeffs is not None:
                        mf_c, mfp_c, _ = eval_taylor_012(iv_sub(c, c_mid), mt_coeffs)
                        _, _, mfpp_I = eval_taylor_012(iv_sub(I_iv, c_mid), mt_coeffs)
                        g_c = iv_add(g_c, iv_add(mf_c, me0_iv))
                        gp_c = iv_add(gp_c, iv_add(mfp_c, me1_iv))
                        L_lb += iv_add(mfpp_I, me2_iv)[0]

                    if ct_coeffs is not None:
                        cf_c, cfp_c, _ = eval_taylor_012(iv_sub(c, c_cell), ct_coeffs)
                        _, _, cfpp_I = eval_taylor_012(iv_sub(I_iv, c_cell), ct_coeffs)
                        g_c = iv_add(g_c, iv_add(cf_c, ce0_iv))
                        gp_c = iv_add(gp_c, iv_add(cfp_c, ce1_iv))
                        L_lb += iv_add(cfpp_I, ce2_iv)[0]

                    sec_alpha = IV_ZERO
                    sec_beta = IV_ZERO
                    can_use_2nd = True

                    # Telescoped near-field center value and slope (1 log per knot)
                    for ei_iv, si_iv in near_knots:
                        u_nk = iv_sub(c, ei_iv)
                        lg_nk = iv_log_pos(iv_abs(u_nk))
                        g_c = iv_add(g_c, iv_mul(si_iv, iv_mul(iv_mul(IV_HALF, iv_sqr(u_nk)), iv_sub(lg_nk, IV_3HALF))))
                        gp_c = iv_add(gp_c, iv_mul(si_iv, iv_mul(u_nk, iv_sub(lg_nk, IV_ONE))))

                    # Exact monotone near-field 2nd-derivative lower bounds on I
                    for j in range(c_L, cell_k - 1):
                        if slopes_ex[j] == 0:
                            continue
                        mj = slopes_iv[j]
                        ej = edges_iv[j]
                        ej1 = edges_iv[j + 1]
                        ratio = iv_div(iv_sub(v_iv, ej), iv_sub(v_iv, ej1)) if slopes_ex[j] > 0 else iv_div(iv_sub(u_iv, ej), iv_sub(u_iv, ej1))
                        L_lb += iv_mul(mj, iv_log_pos(ratio))[0]

                    for j in range(cell_k + 2, c_R):
                        if slopes_ex[j] == 0:
                            continue
                        mj = slopes_iv[j]
                        ej = edges_iv[j]
                        ej1 = edges_iv[j + 1]
                        ratio = iv_div(iv_sub(ej, v_iv), iv_sub(ej1, v_iv)) if slopes_ex[j] > 0 else iv_div(iv_sub(ej, u_iv), iv_sub(ej1, u_iv))
                        L_lb += iv_mul(mj, iv_log_pos(ratio))[0]

                    if cell_k - 1 >= c_L and slopes_ex[cell_k - 1] != 0:
                        mk1 = slopes_iv[cell_k - 1]
                        ek1 = edges_iv[cell_k - 1]
                        d_bnd = iv_sub(u_iv, ek1) if slopes_ex[cell_k - 1] > 0 else iv_sub(v_iv, ek1)
                        L_lb += iv_mul(mk1, iv_log_pos(d_bnd))[0]

                    if cell_k + 1 < c_R and slopes_ex[cell_k + 1] != 0:
                        mk2 = iv_neg(slopes_iv[cell_k + 1])
                        ek2 = edges_iv[cell_k + 2]
                        d_bnd = iv_sub(ek2, v_iv) if (-slopes_ex[cell_k + 1]) > 0 else iv_sub(ek2, u_iv)
                        L_lb += iv_mul(mk2, iv_log_pos(d_bnd))[0]

                    for idx_i in (cell_k, cell_k + 1):
                        if sj_ex[idx_i] == 0:
                            continue
                        ea_i = edges_iv[idx_i]
                        sa_i = sj_iv[idx_i]
                        is_pos = (sj_ex[idx_i] > 0)
                        d_lo = iv_sub(u_iv, ea_i) if idx_i == cell_k else iv_sub(ea_i, v_iv)
                        d_hi = iv_sub(v_iv, ea_i) if idx_i == cell_k else iv_sub(ea_i, u_iv)
                        if is_pos and d_hi[1] <= UNIT:
                            gu = iv_G_real(iv_sub(u_iv, ea_i))
                            gv = iv_G_real(iv_sub(v_iv, ea_i))
                            sec_alpha = iv_add(sec_alpha, iv_mul(sa_i, iv_mul(IV_HALF, iv_add(gu, gv))))
                            sec_beta = iv_add(sec_beta, iv_mul(sa_i, iv_div(iv_sub(gv, gu), iv_sub(v_iv, u_iv))))
                        else:
                            g_c = iv_add(g_c, iv_mul(sa_i, iv_G_real(iv_sub(c, ea_i))))
                            gp_c = iv_add(gp_c, iv_mul(sa_i, iv_G_prime_real(iv_sub(c, ea_i))))
                            if not is_pos:
                                if d_hi[0] <= 0:
                                    can_use_2nd = False
                                    break
                                L_lb += iv_mul(sa_i, iv_log_pos(d_hi))[0]
                            else:
                                if d_lo[0] <= 0:
                                    can_use_2nd = False
                                    break
                                L_lb += iv_mul(sa_i, iv_log_pos(d_lo))[0]

                    has_root_I = False
                    if can_use_2nd:
                        for bj, re_iv in cell_near_r:
                            diff_I = iv_sub(I_iv, re_iv)
                            if iv_contains_zero(diff_I):
                                has_root_I = True
                                max_d = iv_abs(diff_I)[1]
                                if max_d <= 0:
                                    can_use_2nd = False
                                    break
                                sec_alpha = iv_sub(sec_alpha, iv_mul(bj, iv_log_pos((max_d, max_d))))
                            else:
                                u_c = iv_sub(c, re_iv)
                                g_c = iv_sub(g_c, iv_mul(bj, iv_log_pos(iv_abs(u_c))))
                                gp_c = iv_sub(gp_c, iv_div(bj, u_c))
                                max_d = iv_abs(diff_I)[1]
                                L_lb += iv_div(bj, iv_sqr((max_d, max_d)))[0]

                    if can_use_2nd:
                        for bj, re_iv, im_iv in cell_near_u:
                            dx_c = iv_sub(c, re_iv)
                            y2 = iv_sqr(im_iv)
                            r2_c = iv_add(iv_sqr(dx_c), y2)
                            g_c = iv_sub(g_c, iv_mul(bj, iv_log_pos(r2_c)))
                            gp_c = iv_sub(gp_c, iv_div(iv_mul(iv_scale_int(bj, 2), dx_c), r2_c))
                            u2_I = iv_sqr(iv_sub(I_iv, re_iv))
                            d2_dir = iv_div(iv_scale_int(iv_sub(u2_I, y2), 2), iv_sqr(iv_add(u2_I, y2)))[0]
                            d2_glb = iv_div(iv_neg_two, y2)[0]
                            d2_best = d2_dir if d2_dir > d2_glb else d2_glb
                            L_lb += iv_mul(bj, (d2_best, d2_best))[0]

                    if can_use_2nd:
                        A0 = iv_add(g_c, sec_alpha)
                        A1 = iv_add(gp_c, sec_beta)
                        L_iv = (L_lb, L_lb)
                        quad_term = iv_mul(IV_HALF, iv_mul(L_iv, iv_sqr(r)))
                        a1r = iv_mul(A1, r)
                        end_L = iv_add(iv_sub(A0, a1r), quad_term)
                        end_R = iv_add(iv_add(A0, a1r), quad_term)
                        min_end = end_L[0] if end_L[0] < end_R[0] else end_R[0]
                        if L_lb > 0:
                            abs_A1 = iv_abs(A1)
                            Lr = iv_mul(L_iv, r)
                            if abs_A1[0] > Lr[1]:
                                cert_lb = min_end
                            else:
                                vtx = iv_sub(A0, iv_div(iv_sqr(A1), iv_scale_int(L_iv, 2)))
                                cert_lb = vtx[0] if vtx[0] < min_end else min_end
                        else:
                            cert_lb = min_end
                        if cert_lb > 0:
                            total_leaves += 1
                            if min_cert_lb is None or cert_lb < min_cert_lb:
                                min_cert_lb = cert_lb
                            return
                        elif depth >= 2 and (not has_root_I) and A0[1] <= 0:
                            fc_ex = g_c
                            for idx_i in (cell_k, cell_k + 1):
                                if sj_ex[idx_i] > 0:
                                    d_hi_chk = iv_sub(v_iv, edges_iv[idx_i]) if idx_i == cell_k else iv_sub(edges_iv[idx_i], u_iv)
                                    if d_hi_chk[1] <= UNIT:
                                        fc_ex = iv_add(fc_ex, iv_mul(sj_iv[idx_i], iv_G_real(iv_sub(c, edges_iv[idx_i]))))
                            req(fc_ex[1] > 0, f"Layer C counterexample: f(c) <= 0 on cell {cell_k}")

                    req(depth < max_depth, f"Layer C max bisection depth {max_depth} exceeded on cell {cell_k}")
                    mid = iv_mul(IV_HALF, iv_add(u_iv, v_iv))
                    certify_sub(u_iv, mid, depth + 1)
                    certify_sub(mid, v_iv, depth + 1)

                certify_sub(edges_iv[cell_k], edges_iv[cell_k + 1], 0)

    return total_leaves, max_depth_seen, min_cert_lb, len(active_cells)


def verify_cert_dict(cert, skip_layer_c=False):
    data = verify_layer_a(cert)
    min_int_lo, total_roots, cert_roots = verify_layer_b(data)
    if skip_layer_c:
        return data, min_int_lo, total_roots, 0, 0, 0, 0
    leaves, max_d, min_f_lo, act_cells = verify_layer_c(data, cert_roots)
    return data, min_int_lo, total_roots, leaves, max_d, min_f_lo, act_cells


def frac_to_dec(fr, digits=12):
    sc = 10 ** digits
    v = (fr.numerator * sc) // fr.denominator
    s = str(v)
    if len(s) <= digits:
        s = "0" * (digits - len(s) + 1) + s
    return s[:-digits] + "." + s[-digits:]


def unit_int_to_dec(val, digits=12):
    return frac_to_dec(Fraction(val, UNIT), digits)


# ---------------------------------------------------------------------------
# 14 Built-In Adversarial Negative Controls
# ---------------------------------------------------------------------------
def run_negative_controls(base_cert):
    passed = 0

    def expect_reject(name, fn):
        nonlocal passed
        try:
            fn()
        except CertRejectError:
            passed += 1
            return
        raise CertRejectError(f"Negative control {name} unexpectedly PASSED!")

    # Parser controls (NC01..NC03)
    expect_reject("NC01_float_literal", lambda: parse_strict_json('{"bound": 1.805}'))
    expect_reject("NC02_dup_key", lambda: parse_strict_json('{"a": {"x": 1, "x": 2}}'))
    expect_reject("NC03_invalid_unicode", lambda: parse_strict_json('{"a": "\\uZZZZ"}'))

    def mut_a(fn):
        c = copy.deepcopy(base_cert)
        fn(c)
        verify_layer_a(c)

    # NC04: Live SOTA equal rejected (scale all knots up so T/m == LIVE_SOTA? Even cleaner: test exact bound == LIVE_SOTA)
    def nc04():
        # Build a minimal valid 3-knot measure whose exact T/m == LIVE_SOTA
        c = {
            "schema": "teorth_c86a_ub_smith_pwlinear_v1",
            "claimed_bound_exact": f"{LIVE_SOTA_NUM}/{LIVE_SOTA_DEN}",
            "knot_scale_bits": 1,
            "dens_scale_bits": 1,
            "root_scale_bits": 64,
            "knot_ints": ["1", str(2 * LIVE_SOTA_NUM // LIVE_SOTA_DEN), "10"],
            "dens_ints": ["0", "2", "0"],
            "b_ints": ["1"],
            "polynomials": [{"coeffs": [0, 1], "inert_prime": 2, "roots_dyadic": [["0", "0"]]}],
        }
        # Exact T/m of symmetric tent on [a, (a+c)/2, c] is (a+c)/2! Set a = LIVE_SOTA - 1, mid = LIVE_SOTA, c = LIVE_SOTA + 1
        # Using knot_scale_bits=1 and exact dyadic LIVE_SOTA? Or just knot_ints=[1, 2, 5] -> T/m = 8/3 > LIVE_SOTA!
        c["knot_ints"] = ["2", "4", "10"]
        # m = (1*1 + 3*1)/2 = 2, T = (1*(2*1+2)*0 + (1+4)*1)/6 + (3*((4+5)*1))/6 = (5 + 27)/6 = 32/6 = 16/3 -> T/m = 8/3 > LIVE_SOTA!
        c["claimed_bound_exact"] = "8/3"
        verify_layer_a(c)
    expect_reject("NC04_worse_than_sota", nc04)

    # NC05: Declared bound mismatch
    expect_reject("NC05_bound_mismatch", lambda: mut_a(
        lambda c: c.__setitem__("claimed_bound_exact", "18054000000/10000000000")
    ))

    # NC06: Non-increasing knots
    def nc06(c):
        c["knot_ints"][10], c["knot_ints"][11] = c["knot_ints"][11], c["knot_ints"][10]
    expect_reject("NC06_knot_order_fail", lambda: mut_a(nc06))

    # NC07: Nonzero boundary density
    expect_reject("NC07_boundary_dens_nonzero", lambda: mut_a(
        lambda c: c["dens_ints"].__setitem__(0, "1")
    ))

    # NC08: Negative interior density
    expect_reject("NC08_neg_density", lambda: mut_a(
        lambda c: c["dens_ints"].__setitem__(10, "-1")
    ))

    # NC09: Reducible polynomial (x^2 - 3x + 2 = (x-1)(x-2)) rejected by Rabin test
    def nc09(c):
        c["polynomials"][0] = {
            "coeffs": [2, -3, 1],
            "inert_prime": 2,
            "roots_dyadic": [[str(1 << c["root_scale_bits"]), "0"], [str(2 << c["root_scale_bits"]), "0"]],
        }
    expect_reject("NC09_poly_reducible", lambda: mut_a(nc09))

    # NC10: Degree sum violation sum(b_j deg(Q_j)) >= m
    expect_reject("NC10_deg_sum_violation", lambda: mut_a(
        lambda c: c["b_ints"].__setitem__(0, str(1 << (c["dens_scale_bits"] + 2)))
    ))

    # NC11: Nonpositive auxiliary weight b_j <= 0
    expect_reject("NC11_nonpos_weight", lambda: mut_a(
        lambda c: c["b_ints"].__setitem__(0, "0")
    ))

    # NC12: Corrupted Gershgorin root center (disks overlap / fail disjointness)
    def nc12():
        c = copy.deepcopy(base_cert)
        # Polynomial 3 has deg >= 2; set root 1 equal to root 0
        c["polynomials"][3]["roots_dyadic"][1] = list(c["polynomials"][3]["roots_dyadic"][0])
        data = verify_layer_a(c)
        verify_layer_b(data)
    expect_reject("NC12_gershgorin_overlap", nc12)

    # NC13: Layer B violation (polynomial Q(x) = x - 2 has int log|x - 2| dmu < 0 on [0.02, 5.6])
    def nc13():
        c = copy.deepcopy(base_cert)
        # Replace Q[0]=x with irreducible deg-1 polynomial (x - 2) -> roots=[2] -> int log|x-2| dmu < 0!
        # Wait: let's use 2x - 3 (or 5x - 9? Wait: int log|x - 1.8| dmu < 0, so Q(x) = 5x - 9? Wait: log|5x-9| = log(5) + log|x-1.8| > 0!
        # Use monic x - 2! Is x - 2 already in polynomials? Check: replace Q[2] (x - 2) or use x - 1 with scaled shift,
        # OR even cleaner: keep coeffs=[-2, 1] ONLY if not duplicate -> use Q(x) = x - 10? No, log|x-10|>0.
        # What monic irreducible poly has int log|Q(x)| dmu < 0? Q(x) = x^2 - 3x + 1? Roots (3+-sqrt(5))/2 = 0.382, 2.618.
        # Even guaranteed: Q(x) = x^2 - 4x + 2 (roots 2 +- sqrt(2) = 0.586, 3.414) or Q(x) = x^2 - 3x + 3?
        # Wait: for our measure concentrated on [0.02, 5.6] with mean 1.805, log|x - 1.8| is ~ -0.3 on average,
        # and x^3 - 5x^2 + 7x - 2? Let's just use a tiny synthetic 3-knot measure on [1/2, 3/2] (m = 1/2) with Q(x) = x - 1:
        # On [1/2, 3/2], |x - 1| <= 1/2 so log|x - 1| <= -log(2) < 0 everywhere -> int log|x - 1| dmu < 0 ALWAYS!
        sc_r = 1 << 64
        syn = {
            "schema": "teorth_c86a_ub_smith_pwlinear_v1",
            "claimed_bound_exact": "1/1",
            "knot_scale_bits": 1,
            "dens_scale_bits": 2,
            "root_scale_bits": 64,
            "knot_ints": ["1", "2", "3"],
            "dens_ints": ["0", "4", "0"],
            "b_ints": ["1"],
            "polynomials": [{"coeffs": [-1, 1], "inert_prime": 2, "roots_dyadic": [[str(sc_r), "0"]]}],
        }
        data = verify_layer_a(syn)
        verify_layer_b(data)
    expect_reject("NC13_layer_b_int_log_neg", nc13)

    # NC14: Layer C violation (synthetic measure on [3/2, 5/2] with Q(x) = x, b = 1/2:
    # U_mu(2) = int log|2 - t| dmu(t) < 0 since |2 - t| <= 1/2, while b*log(2) > 0 -> f(2) < 0!)
    def nc14():
        # Tent on [1, 3/2, 2]: mean = 3/2 < LIVE_SOTA, m = 1/2, Q(x) = x + 1 -> int log|x+1| dmu >= log(2) > 0 (passes Layer B!)
        # Wait: on [1, 2], U_mu(3/2) < 0 (since |t - 3/2| <= 1/2 => log|t - 3/2| < 0!), and -b*log(3/2 + 1) < 0 => f(3/2) < 0!
        sc_r = 1 << 64
        syn = {
            "schema": "teorth_c86a_ub_smith_pwlinear_v1",
            "claimed_bound_exact": "3/2",
            "knot_scale_bits": 1,
            "dens_scale_bits": 2,
            "root_scale_bits": 64,
            "knot_ints": ["2", "3", "4"],
            "dens_ints": ["0", "4", "0"],
            "b_ints": ["1"],
            "polynomials": [{"coeffs": [1, 1], "inert_prime": 2, "roots_dyadic": [[str(-sc_r), "0"]]}],
        }
        data = verify_layer_a(syn)
        _, _, cert_roots = verify_layer_b(data)
        verify_layer_c(data, cert_roots)
    expect_reject("NC14_layer_c_f_neg", nc14)
    expect_reject("NC15_non_ascii_digits", lambda: parse_int_str("\u0661\u0662\u00b2", "nc15"))

    return passed


def main():
    t0 = time.perf_counter()
    default_cert = Path(__file__).resolve().parent / "c86a_ub_cert.json"
    skip_nc = False
    cert_path = default_cert
    for a in sys.argv[1:]:
        if a == "--no-nc":
            skip_nc = True
        else:
            cert_path = Path(a)

    try:
        req(cert_path.is_file(), f"Certificate file not found: {cert_path}")
        raw_bytes = cert_path.read_bytes()
        sha = hashlib.sha256(raw_bytes).hexdigest()
        try:
            raw_text = raw_bytes.decode("utf-8")
        except UnicodeDecodeError as exc:
            raise CertRejectError(f"Invalid UTF-8: {exc}")
        cert = parse_strict_json(raw_text)
        data, min_int_lo, total_roots, leaves, max_d, min_f_lo, act_cells = verify_cert_dict(cert)
        nc_count = 0 if skip_nc else run_negative_controls(cert)
        dt_ms = int((time.perf_counter() - t0) * 1000)
        print(f"CERT_SHA256={sha}")
        print(f"KNOTS={len(data['edges'])}")
        print(f"ACTIVE_CELLS={act_cells}")
        print(f"POLYNOMIALS_IRRED_CERTIFIED={len(data['polys'])}")
        print(f"COMPLEX_ROOTS_GERSHGORIN_CERTIFIED={total_roots}")
        print(f"CLAIMED_BOUND_EXACT={data['bound']}")
        print(f"CLAIMED_BOUND_DECIMAL={frac_to_dec(data['bound'], 12)}")
        print(f"LAYER_B_MIN_INT_LO={unit_int_to_dec(min_int_lo, 12)}")
        print(f"LAYER_C_LEAVES={leaves}")
        print(f"LAYER_C_MAX_DEPTH={max_d}")
        print(f"LAYER_C_MIN_F_LO={unit_int_to_dec(min_f_lo, 12)}")
        print(f"LIVE_SOTA_BEATEN={LIVE_SOTA}")
        print(f"BUILTIN_NCS_REJECTED={nc_count}/15")
        print(f"ELAPSED_MS={dt_ms}")
        print("VERIFIED: C_86a_UB PASS")
        return 0
    except CertRejectError as exc:
        print(f"REJECTED: {exc}")
        return 1
    except Exception as exc:
        print(f"REJECTED: unexpected error: {type(exc).__name__}: {exc}")
        return 1


if __name__ == "__main__":
    sys.exit(main())
