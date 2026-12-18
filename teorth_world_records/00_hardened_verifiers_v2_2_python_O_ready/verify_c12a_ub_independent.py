#!/usr/bin/env python3
"""
100% Pure-Stdlib Zero-Float Outward-Rounded Independent Verifier for
C_12a Upper Bound (Beardwood-Halton-Hammersley Euclidean TSP Constant beta_2).

ZERO floating-point arithmetic anywhere (enforced by built-in AST audit).
ZERO ast.Assert statements (safe under both `python` and `python -O`).
ZERO hardcoded drive paths.
Uses exact fixed-point integer arithmetic at scale S = 2^80 with strict outward
rounding throughout (every lower bound rounds strictly DOWN, every upper bound
rounds strictly UP).

Upstream inputs explicitly declared in certificate (identical to [Gu2026]):
  - [Du2026-12a] Window-6 strip-TSP bound g_* = 2085559/2500000 = 0.8342236
    (W = 49/20 = 2.45; main-path edge endpoints differ by at most 5 in the strip
    order; all side edges traversed twice and kept).
  - [Gu2026] Sections 6.2-6.3 alternating 3-strip re-joining theorem (17).

New analytic strengthenings certified here:
  1. Clipped convex parameter domain D = [a_min, a_max] x [-B, B] cap {F_{a,b}(+/-W) <= R_cap}
     (intersection of two disks with a rectangle, preserving exact convexity and finite horizon R_cap).
  2. Exact generalized interior extreme-point densities C_+(a,b), C_-(a,b) integrated via
     exact monotone corner bounds on D (zero wrapping error).
  3. Exact geometric disk-intersection lower bound m_D(z) >= max((|z|+W)^2/(4*R_cap), h_min((|z|-B_eff)_+))
     for K_0, plus exact a_lo(b) and exp(-V_t(b)) kept INSIDE the b-integral for p_t.
  4. Exact short-overlap independence decomposition: overlaps with x - y <= L_gap depend
     exclusively on points >= j - L_gap - R_max, disjoint from history <= j - L_gap - R_max
     that selects the active strip pair, cutting the short-overlap factor from 2 to 1;
     long overlaps (L_gap < x - y < L) incorporate the exact gap factor exp(-2W*(L_gap - t)_+).
"""

import ast
import copy
import fractions
import hashlib
import json
import pathlib
import sys
import time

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


def exp_neg_pt(x):
    """Outward-rounded [e_lo, e_hi] for exp(-x) at fixed point x >= 0."""
    if x <= 0:
        return ONE, ONE
    m = 0
    while (x >> m) > (ONE >> 2):
        m += 1
    ex = BITS + 24
    Se = 1 << ex
    u_lo = (x << 24) >> m
    u_hi = ((x << 24) + (1 << m) - 1) >> m
    s_lo = Se
    s_hi = Se
    t_lo = Se
    t_hi = Se
    for k in range(1, 22):
        t_lo = ((t_lo * u_lo) >> ex) // k
        t_hi = (((t_hi * u_hi + Se - 1) >> ex) + k - 1) // k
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


def exp_neg_lo(x_hi):
    return exp_neg_pt(x_hi)[0]


def exp_neg_hi(x_lo):
    return exp_neg_pt(x_lo)[1]


# ============================================================================
# Core algebraic & geometric primitives for Clipped 2D Parabola Family
# ============================================================================
def V_ab_hi(a_pt, b_pt, W_hi, W3_over_3_hi):
    """Upper bound on V(a, b) = W*a + W^3/(3*a) + W*b^2/a at exact point (a_pt, b_pt)."""
    t1 = mul_up(W_hi, a_pt)
    t2 = fdiv_up(W3_over_3_hi, a_pt)
    t3 = fdiv_up(mul_up(W_hi, mul_up(b_pt, b_pt)), a_pt)
    return t1 + t2 + t3


def V_rect_hi(a_lo, a_hi, b_hi, W_hi, W3_over_3_hi):
    """
    Exact upper bound on max_{a in [a_lo, a_hi], |b| <= b_hi} V(a, b).
    Since V(a, b) is strictly increasing in |b| and strictly CONVEX in a > 0,
    its maximum over the rectangle is attained at b = b_hi and a in {a_lo, a_hi}!
    """
    v1 = V_ab_hi(a_lo, b_hi, W_hi, W3_over_3_hi)
    v2 = V_ab_hi(a_hi, b_hi, W_hi, W3_over_3_hi)
    return v1 if v1 > v2 else v2


def b_max_lo(a_pt, B_lo, R_cap_lo, W_hi):
    """Lower bound on b_max(a) = min(B, sqrt(2*a*R_cap - a^2) - W) for a <= R_cap."""
    rad = 2 * mul_dn(a_pt, R_cap_lo) - mul_up(a_pt, a_pt)
    w2 = mul_up(W_hi, W_hi)
    if rad <= w2:
        return 0
    s = sqrt_dn(rad)
    if s <= W_hi:
        return 0
    bm = s - W_hi
    return bm if bm < B_lo else B_lo


def a_lo_of_b_lo(b_lo, a_lo_glob, R_cap_hi, W_lo):
    """
    Certified LOWER bound on a_lo(b) = max(a_lo_glob, R_cap - sqrt(R_cap^2 - (W + b)^2))
    for b >= b_lo >= 0.
    Note R_cap - sqrt(R_cap^2 - (W+b)^2) = (W+b)^2 / (R_cap + sqrt(R_cap^2 - (W+b)^2)),
    which is strictly increasing in (W+b) and strictly decreasing in R_cap!
    """
    wb = W_lo + b_lo
    wb2_lo = mul_dn(wb, wb)
    rc2_hi = mul_up(R_cap_hi, R_cap_hi)
    if wb2_lo >= rc2_hi:
        return a_lo_glob
    denom_hi = R_cap_hi + sqrt_up(rc2_hi - wb2_lo)
    val = fdiv_dn(wb2_lo, denom_hi)
    return val if val > a_lo_glob else a_lo_glob


def a_lo_of_b_hi(b_hi, a_lo_glob, R_cap_lo, W_hi):
    """Certified UPPER bound on a_lo(b) for 0 <= b <= b_hi."""
    wb = W_hi + b_hi
    wb2_hi = mul_up(wb, wb)
    rc2_lo = mul_dn(R_cap_lo, R_cap_lo)
    if wb2_hi >= rc2_lo:
        fail("b_hi exceeds clipped disk radius")
    denom_lo = R_cap_lo + sqrt_dn(rc2_lo - wb2_hi)
    val = fdiv_up(wb2_hi, denom_lo)
    return val if val > a_lo_glob else a_lo_glob


def h_min_lo(u_lo, a_lo, a_hi):
    """Lower bound on h_min(u; a_lo, a_hi), increasing in u, a_lo, a_hi."""
    if u_lo <= a_lo:
        num = mul_dn(a_lo, a_lo) + mul_dn(u_lo, u_lo)
        return fdiv_dn(num, 2 * a_lo)
    elif u_lo <= a_hi:
        return u_lo
    else:
        num = mul_dn(a_hi, a_hi) + mul_dn(u_lo, u_lo)
        return fdiv_dn(num, 2 * a_hi)


def h_min_hi(u_hi, a_lo_u, a_hi):
    """Upper bound on h_min(u; a_lo, a_hi) for u <= u_hi, a_lo <= a_lo_u."""
    if u_hi <= a_lo_u:
        num = mul_up(a_lo_u, a_lo_u) + mul_up(u_hi, u_hi)
        return fdiv_up(num, 2 * a_lo_u)
    elif u_hi <= a_hi:
        return u_hi
    else:
        num = mul_up(a_hi, a_hi) + mul_up(u_hi, u_hi)
        return fdiv_up(num, 2 * a_hi)


def h_min_inv_lo(t_lo, a_lo, a_hi):
    """
    Lower bound on u_hit = h_min^{-1}(t; a_lo, a_hi) for t >= a_lo/2.
    Wait: for integral int_0^U min(t, h_min(u)) du:
    Let g(u_s) = int_0^{u_s} h_min(u) du + t*(U - u_s).
    Notice g'(u_s) = h_min(u_s) - t, which is <= 0 for u_s <= u_hit and >= 0 for u_s >= u_hit!
    Wait: so g(u_s) attains its GLOBAL MINIMUM at u_s = u_hit!
    Wait: that means ANY approximate u_s gives g(u_s) >= g(u_hit) (an UPPER bound, not lower)!
    To get a certified LOWER bound on int_0^U min(t, h_min(u)) du:
    Use the exact u_hit interval [u_l, u_h]:
      int_0^U min(t, h_min(u)) du = int_0^{u_hit} h_min(u) du + t*(U - u_hit)
      Since on [u_l, u_h], min(t, h_min(u)) >= h_min(u_l) (and >= min(t, h_min(u_l))):
      int_0^U min(t, h_min(u)) du >= int_0^{u_l} h_min(u) du + h_min(u_l)*(u_h - u_l) + t*(U - u_h)
      (when u_l <= u_h <= U)!
    Check! On [0, u_l], h_min(u) <= t so integrand = h_min(u).
    On [u_l, u_h], integrand = min(t, h_min(u)) >= min(t, h_min(u_l)) = h_min(u_l)!
    On [u_h, U], h_min(u) >= t so integrand = t!
    100% RIGOROUS LOWER BOUND!
    """
    if t_lo <= a_lo:
        rad = 2 * mul_dn(a_lo, t_lo) - mul_up(a_lo, a_lo)
        return sqrt_dn(rad) if rad > 0 else 0
    elif t_lo <= a_hi:
        return t_lo
    else:
        rad = 2 * mul_dn(a_hi, t_lo) - mul_up(a_hi, a_hi)
        return sqrt_dn(rad) if rad > 0 else 0


def h_min_inv_hi(t_hi, a_lo, a_hi):
    if t_hi <= a_lo:
        rad = 2 * mul_up(a_lo, t_hi) - mul_dn(a_lo, a_lo)
        return sqrt_up(rad) if rad > 0 else 0
    elif t_hi <= a_hi:
        return t_hi
    else:
        rad = 2 * mul_up(a_hi, t_hi) - mul_dn(a_hi, a_hi)
        return sqrt_up(rad) if rad > 0 else 0


def int_h_min_lo(u, a_lo, a_hi):
    """Certified LOWER bound on int_0^u h_min(s; a_lo, a_hi) ds."""
    if u <= 0:
        return 0
    if u <= a_lo:
        # (a_lo^2 * u + u^3/3) / (2 * a_lo) = a_lo*u/2 + u^3/(6*a_lo)
        t1 = mul_dn(a_lo, u) >> 1
        u3 = mul_dn(mul_dn(u, u), u)
        t2 = fdiv_dn(u3, 6 * a_lo)
        return t1 + t2
    # [0, a_lo]: (2/3) * a_lo^2
    res = (2 * mul_dn(a_lo, a_lo)) // 3
    if u <= a_hi:
        return res + ((mul_dn(u, u) - mul_up(a_lo, a_lo)) >> 1)
    res += (mul_dn(a_hi, a_hi) - mul_up(a_lo, a_lo)) >> 1
    # [a_hi, u]: a_hi*(u - a_hi)/2 + (u^3 - a_hi^3)/(6*a_hi)
    t1 = mul_dn(a_hi, u - a_hi) >> 1
    u3_lo = mul_dn(mul_dn(u, u), u)
    ah3_hi = mul_up(mul_up(a_hi, a_hi), a_hi)
    t2 = fdiv_dn(u3_lo - ah3_hi, 6 * a_hi) if u3_lo > ah3_hi else 0
    return res + t1 + t2


def int_min_t_h_lo(U_lo, t_lo, a_lo, a_hi):
    """Certified LOWER bound on int_0^U min(t, h_min(u; a_lo, a_hi)) du."""
    if U_lo <= 0 or t_lo <= 0:
        return 0
    if t_lo <= (a_lo >> 1):
        return mul_dn(U_lo, t_lo)
    ul = h_min_inv_lo(t_lo, a_lo, a_hi)
    uh = h_min_inv_hi(t_lo, a_lo, a_hi)
    if ul > U_lo:
        ul = U_lo
    if uh > U_lo:
        uh = U_lo
    if uh < ul:
        uh = ul
    part1 = int_h_min_lo(ul, a_lo, a_hi)
    # On [ul, uh], min(t, h_min(u)) >= min(t_lo, h_min_lo(ul))
    hl = h_min_lo(ul, a_lo, a_hi)
    mid_h = hl if hl < t_lo else t_lo
    part2 = mul_dn(mid_h, uh - ul)
    part3 = mul_dn(t_lo, U_lo - uh)
    return part1 + part2 + part3


def eval_p_t_ub(t_pt, B_eff_hi, a_lo_glob, a_hi, R_cap_lo, R_cap_hi, W_lo, W_hi, N_b_pt):
    """
    Certified UPPER bound on p_t at exact fixed point t_pt:
      p_t <= exp(-V_t(0)) + 2 * int_0^{B_eff} (min(t, h_min(W-b; a_lo(b), a_hi)) - a_lo(b)/2)_+ * exp(-V_t(b)) db
    """
    if t_pt <= (a_lo_glob >> 1):
        return ONE
    V0_lo = 2 * int_min_t_h_lo(W_lo, t_pt, a_lo_glob, a_hi)
    res = exp_neg_hi(V0_lo)
    # Integrate over b in [0, B_eff_hi] with N_b_pt uniform subintervals
    db_hi = div_up(B_eff_hi, N_b_pt)
    sum_b = 0
    for k in range(N_b_pt):
        b0 = (k * B_eff_hi) // N_b_pt
        b1 = ((k + 1) * B_eff_hi + N_b_pt - 1) // N_b_pt
        if b1 > B_eff_hi:
            b1 = B_eff_hi
        alb_lo = a_lo_of_b_lo(b0, a_lo_glob, R_cap_hi, W_lo)
        alb_hi = a_lo_of_b_hi(b1, a_lo_glob, R_cap_lo, W_hi)
        # Upper bound on factor (min(t, h_min(W - b; a_lo(b), a_hi)) - a_lo(b)/2)_+
        h_ub = h_min_hi(W_hi - b0, alb_hi, a_hi)
        m_ub = t_pt if t_pt < h_ub else h_ub
        half_alb_lo = alb_lo >> 1
        if m_ub <= half_alb_lo:
            continue
        fac_hi = m_ub - half_alb_lo
        # Lower bound on V_t(b; a_lo(b)) at b = b0 (since V_t(b; a_lo(b)) is increasing in b!)
        # Wait: V_t(b0; alb_lo) = int_0^{W - b0} min(t, h_min) + int_0^{W + b0} min(t, h_min)
        vb_lo = (
            int_min_t_h_lo(W_lo - b0, t_pt, alb_lo, a_hi)
            + int_min_t_h_lo(W_lo + b0, t_pt, alb_lo, a_hi)
        )
        eb_hi = exp_neg_hi(vb_lo)
        sum_b += mul_up(fac_hi, eb_hi)
    return res + 2 * mul_up(sum_b, db_hi)


# ============================================================================
# Calibration: Reproduce [Gu2026] UB < 0.83422 on [1, 2] x [-1, 1], L = 22
# ============================================================================
def run_gu_calibration():
    """
    Reproduce [Gu2026] on exact box [1, 2] x [-1, 1], r = 7/5, L = 22 (no clipping),
    certifying beta_2 < 0.83422 (matching [Gu2026] & [Kaw2026-12a]).
    """
    W_q = fractions.Fraction(49, 20)
    W = frac_lo(W_q)  # exact in binary? 49/20 = 2.45 is not dyadic, use W_lo, W_hi!
    W_lo = frac_lo(W_q)
    W_hi = frac_up(W_q)
    W3_3_hi = frac_up(W_q * W_q * W_q / 3)
    g_star_hi = frac_up(fractions.Fraction(2085559, 2500000))

    a_lo = ONE
    a_hi = 2 * ONE
    B = ONE
    r = frac_lo(fractions.Fraction(7, 5))
    r_hi = frac_up(fractions.Fraction(7, 5))
    R_max_hi = frac_up(fractions.Fraction(1, 2) * (1 + (W_q + 1) ** 2))  # 6.45125 exact!
    L_cool = 22

    # Compute p_lo on [1,2] x [-1,1] (coarse 40x40 grid for fast calibration)
    t0 = exp_neg_lo(V_ab_hi(r, 0, W_hi, W3_3_hi))
    # t1: int_0^1 ((W-b)^2/r) exp(-V(r,b)) db (decreasing in b)
    nb1 = 64
    db1 = div_dn(B, nb1)
    t1 = 0
    for k in range(nb1):
        b_hi = ((k + 1) * B + nb1 - 1) // nb1
        wb = W_lo - b_hi
        fac = fdiv_dn(mul_dn(wb, wb), r_hi)
        t1 += mul_dn(fac, exp_neg_lo(V_ab_hi(r, b_hi, W_hi, W3_3_hi)))
    t1 = mul_dn(t1, db1)

    # t2: a in [1, r], b in [0, 1] (x2)
    na2, nb2 = 32, 32
    da2 = div_dn(r - a_lo, na2)
    db2 = div_dn(B, nb2)
    t2 = 0
    for i in range(na2):
        ai_lo = a_lo + i * da2
        ai_hi = a_lo + (i + 1) * da2
        for j in range(nb2):
            bj_hi = ((j + 1) * B + nb2 - 1) // nb2
            # C_+(a, b) >= a*W/2 - a^3*W/(6*(W^2 - b^2)) evaluated at a = ai_lo, b = bj_hi
            w2_mb2_lo = mul_dn(W_lo, W_lo) - mul_up(bj_hi, bj_hi)
            a3_hi = mul_up(mul_up(ai_lo, ai_lo), ai_lo)
            cp_lo = (mul_dn(ai_lo, W_lo) >> 1) - fdiv_up(mul_up(a3_hi, W_hi), 6 * w2_mb2_lo)
            val_lo = (ONE >> 1) + cp_lo
            ev_lo = exp_neg_lo(V_rect_hi(ai_lo, ai_hi, bj_hi, W_hi, W3_3_hi))
            t2 += mul_dn(val_lo, ev_lo)
    t2 = 2 * mul_dn(mul_dn(t2, da2), db2)

    # t3: a in [r, 2], b in [0, 1] (x2)
    na3, nb3 = 32, 32
    da3 = div_dn(a_hi - r_hi, na3)
    db3 = div_dn(B, nb3)
    t3 = 0
    for i in range(na3):
        ai_lo = r_hi + i * da3
        ai_hi = r_hi + (i + 1) * da3
        for j in range(nb3):
            bj_hi = ((j + 1) * B + nb3 - 1) // nb3
            w2_lo = mul_dn(W_lo, W_lo)
            b2_hi = mul_up(bj_hi, bj_hi)
            a2_hi = mul_up(ai_hi, ai_hi)
            diff = w2_lo - b2_hi - a2_hi
            if diff <= 0:
                continue
            d3_lo = mul_dn(mul_dn(diff, diff), diff)
            a3_hi = mul_up(mul_up(ai_hi, ai_hi), ai_hi)
            w2_mb2_hi = mul_up(W_hi, W_hi) - mul_dn(bj_hi, bj_hi)
            cm_lo = fdiv_dn(mul_dn(W_lo, d3_lo), 6 * mul_up(a3_hi, w2_mb2_hi))
            ev_lo = exp_neg_lo(V_rect_hi(ai_lo, ai_hi, bj_hi, W_hi, W3_3_hi))
            t3 += mul_dn(cm_lo, ev_lo)
    t3 = 2 * mul_dn(mul_dn(t3, da3), db3)

    p_lo = t0 + t1 + t2 + t3
    # Conservative Gu overlap constants: K0 < 0.275, int p_t < 0.122 + 16*p, P(G_j) > 0.999
    c0 = frac_lo(fractions.Fraction(999, 1000)) - frac_up(fractions.Fraction(55 * 122, 100000))
    c1 = frac_up(fractions.Fraction(55 * 16, 100))
    R_lo = mul_dn(mul_dn(p_lo, p_lo), c0 - mul_up(c1, p_lo))
    sav_lo = fdiv_dn(2 * R_lo, 3 * W_hi)
    return g_star_hi - sav_lo, p_lo, sav_lo


# ============================================================================
# Full Certificate Verifier
# ============================================================================
def verify_certificate(cert, verbose=True):
    t_start = time.monotonic()
    if cert.get("schema_version") != "c12a_ub_cert_v1":
        fail(f"Unexpected schema_version: {cert.get('schema_version')!r}")

    params = cert["parameters"]
    W_q = parse_frac(params["W_du2026"])
    g_star_q = parse_frac(params["g_star_du2026"])
    if W_q != fractions.Fraction(49, 20):
        fail(f"W must equal 49/20 from [Du2026-12a], got {W_q}")
    if g_star_q < fractions.Fraction(2085559, 2500000):
        fail(f"g_star below [Du2026-12a] declared rational bound 2085559/2500000: {g_star_q}")

    a_min_q = parse_frac(params["a_min"])
    a_max_q = parse_frac(params["a_max"])
    B_q = parse_frac(params["B"])
    R_cap_q = parse_frac(params["R_cap"])
    r_q = parse_frac(params["r_slice"])
    L_cool = int(params["L_cool"])

    # Domain validity checks:
    # 1. 0 < a_min < r < a_max <= R_cap
    if not (0 < a_min_q < r_q < a_max_q <= R_cap_q):
        fail("Invalid ordering of a_min, r_slice, a_max, R_cap")
    # 2. 0 < B < W and r^2 + B^2 < W^2 (so LR >= 1 everywhere on t2!)
    if not (0 < B_q < W_q):
        fail("B must lie in (0, W)")
    if not (r_q * r_q + B_q * B_q <= W_q * W_q):
        fail("r_slice^2 + B^2 must be <= W^2 so LR >= 1 on t2")
    # 3. R_cap > W + B (so disk contains b = +/- B!) and L_gap = L_cool - 1 - 2*R_cap > 0
    if not (R_cap_q > W_q + B_q):
        fail("R_cap must exceed W + B")
    L_gap_q = fractions.Fraction(L_cool, 1) - 1 - 2 * R_cap_q
    if not (L_gap_q > 1):
        fail("L_gap must be > 1")
    # 4. Also check a_min >= R_cap - sqrt(R_cap^2 - W^2) <=> (R_cap - a_min)^2 <= R_cap^2 - W^2 <=> a_min^2 + W^2 <= 2*a_min*R_cap
    if not (a_min_q * a_min_q + W_q * W_q <= 2 * a_min_q * R_cap_q):
        fail("a_min lies outside clipped disk (must satisfy a_min^2 + W^2 <= 2*a_min*R_cap)")
    # 5. Check b_max(a_max) == B (i.e. a_max^2 + (W + B)^2 <= 2*a_max*R_cap)
    if not (a_max_q * a_max_q + (W_q + B_q) ** 2 <= 2 * a_max_q * R_cap_q):
        fail("a_max does not reach flat top B")

    W_lo = frac_lo(W_q)
    W_hi = frac_up(W_q)
    W3_3_hi = frac_up(W_q * W_q * W_q / 3)
    g_star_hi = frac_up(g_star_q)

    a_lo = frac_lo(a_min_q)
    a_lo_up = frac_up(a_min_q)
    a_hi = frac_up(a_max_q)
    a_hi_dn = frac_lo(a_max_q)
    B_lo = frac_lo(B_q)
    B_hi = frac_up(B_q)
    R_cap_lo = frac_lo(R_cap_q)
    R_cap_hi = frac_up(R_cap_q)
    r_lo = frac_lo(r_q)
    r_hi = frac_up(r_q)
    L_gap_lo = frac_lo(L_gap_q)
    L_gap_hi = frac_up(L_gap_q)

    grid = cert["grid"]
    nb1 = int(grid["N_b_t1"])
    na2 = int(grid["N_a_t2"])
    nb2 = int(grid["N_b_t2"])
    na3 = int(grid["N_a_t3"])
    nb3 = int(grid["N_b_t3"])
    nz_K0 = int(grid["N_z_K0"])
    nb_pt = int(grid["N_b_pt"])
    nt_short = int(grid["N_t_short"])
    nt_long1 = int(grid["N_t_long_short"])
    nt_long2 = int(grid["N_t_long_tail"])
    if min(nb1, na2, nb2, na3, nb3, nz_K0, nb_pt, nt_short, nt_long1, nt_long2) < 8:
        fail("Grid resolution too small")

    # ------------------------------------------------------------------
    # Step 1: Certified LOWER bound p_lo = t0 + t1 + t2 + t3 on D
    # ------------------------------------------------------------------
    # t0 = exp(-V(r, 0))
    # Note r_q is a single point r in [r_lo, r_hi]; V(r, 0) <= V_rect_hi(r_lo, r_hi, 0)
    t0 = exp_neg_lo(V_rect_hi(r_lo, r_hi, 0, W_hi, W3_3_hi))

    # t1 = int_0^{b_max(r)} ((W - b)^2 / r) * exp(-V(r, b)) db
    bm_r_lo = b_max_lo(r_lo, B_lo, R_cap_lo, W_hi)
    db1 = bm_r_lo // nb1
    t1_sum = 0
    for k in range(nb1):
        b_right = (k + 1) * db1
        wb_lo = W_lo - b_right
        fac_lo = fdiv_dn(mul_dn(wb_lo, wb_lo), r_hi)
        ev_lo = exp_neg_lo(V_rect_hi(r_lo, r_hi, b_right, W_hi, W3_3_hi))
        t1_sum += mul_dn(fac_lo, ev_lo)
    t1 = mul_dn(t1_sum, db1)

    # t2 = 2 * int_{a_lo}^r da int_0^{b_max(a)} (1/2 + C_+(a, b)) * exp(-V(a, b)) db
    # On each slice [a_i, a_{i+1}], b_max(a) >= b_max_lo(a_i) for all a in [a_i, a_{i+1}]!
    da2 = (r_lo - a_lo_up) // na2
    if da2 <= 0:
        fail("Empty a range for t2")
    t2_sum = 0
    for i in range(na2):
        ai_lo = a_lo_up + i * da2
        ai_hi = ai_lo + da2
        bm_lo = b_max_lo(ai_lo, B_lo, R_cap_lo, W_hi)
        if bm_lo <= 0:
            continue
        db2 = bm_lo // nb2
        if db2 <= 0:
            continue
        row_sum = 0
        # C_+(a, b) is increasing in a and decreasing in b >= 0 (since LR >= 1 everywhere on t2!)
        a3_hi = mul_up(mul_up(ai_lo, ai_lo), ai_lo)
        term_a_lo = mul_dn(ai_lo, W_lo) >> 1
        a3_W_hi = mul_up(a3_hi, W_hi)
        w2_lo = mul_dn(W_lo, W_lo)
        for j in range(nb2):
            bj_hi = (j + 1) * db2
            w2_mb2_lo = w2_lo - mul_up(bj_hi, bj_hi)
            cp_lo = term_a_lo - fdiv_up(a3_W_hi, 6 * w2_mb2_lo)
            val_lo = (ONE >> 1) + cp_lo
            ev_lo = exp_neg_lo(V_rect_hi(ai_lo, ai_hi, bj_hi, W_hi, W3_3_hi))
            row_sum += mul_dn(val_lo, ev_lo)
        t2_sum += mul_dn(row_sum, db2)
    t2 = 2 * mul_dn(t2_sum, da2)

    # t3 = 2 * int_r^{a_hi} da int_0^{b_max(a)} C_-(a, b) * exp(-V(a, b)) db
    # C_-(a, b) is decreasing in a and decreasing in b >= 0!
    da3 = (a_hi_dn - r_hi) // na3
    if da3 <= 0:
        fail("Empty a range for t3")
    t3_sum = 0
    w2_lo = mul_dn(W_lo, W_lo)
    w2_hi = mul_up(W_hi, W_hi)
    for i in range(na3):
        ai_lo = r_hi + i * da3
        ai_hi = ai_lo + da3
        bm_lo = b_max_lo(ai_lo, B_lo, R_cap_lo, W_hi)
        if bm_lo <= 0:
            continue
        db3 = bm_lo // nb3
        if db3 <= 0:
            continue
        a2_hi = mul_up(ai_hi, ai_hi)
        a3_hi = mul_up(a2_hi, ai_hi)
        row_sum = 0
        for j in range(nb3):
            bj_hi = (j + 1) * db3
            b2_hi = mul_up(bj_hi, bj_hi)
            diff = w2_lo - b2_hi - a2_hi
            if diff <= 0:
                continue
            d3_lo = mul_dn(mul_dn(diff, diff), diff)
            w2_mb2_hi = w2_hi - mul_dn(bj_hi, bj_hi)
            cm_lo = fdiv_dn(mul_dn(W_lo, d3_lo), 6 * mul_up(a3_hi, w2_mb2_hi))
            ev_lo = exp_neg_lo(V_rect_hi(ai_lo, ai_hi, bj_hi, W_hi, W3_3_hi))
            row_sum += mul_dn(cm_lo, ev_lo)
        t3_sum += mul_dn(row_sum, db3)
    t3 = 2 * mul_dn(t3_sum, da3)

    p_lo = t0 + t1 + t2 + t3

    # ------------------------------------------------------------------
    # Step 2: Certified UPPER bound on K_0 = 2 * int_0^W exp(-2*W*m_D(z)) dz
    # m_D(z) >= max((z + W)^2 / (4*R_cap), h_min((z - B)_+; a_lo, a_hi)), increasing in z >= 0!
    # ------------------------------------------------------------------
    dz_hi = div_up(W_hi, nz_K0)
    k0_sum = 0
    for k in range(nz_K0):
        z_lo = (k * W_lo) // nz_K0
        # Term 1: (z_lo + W_lo)^2 / (4 * R_cap_hi)
        zw_lo = z_lo + W_lo
        m1_lo = fdiv_dn(mul_dn(zw_lo, zw_lo), 4 * R_cap_hi)
        # Term 2: h_min((z_lo - B_hi)_+; a_lo, a_hi)
        u_lo = z_lo - B_hi if z_lo > B_hi else 0
        m2_lo = h_min_lo(u_lo, a_lo, a_hi_dn)
        m_lo = m1_lo if m1_lo > m2_lo else m2_lo
        k0_sum += exp_neg_hi(2 * mul_dn(W_lo, m_lo))
    K0_hi = 2 * mul_up(k0_sum, dz_hi)

    # ------------------------------------------------------------------
    # Step 3: Certified LOWER bound on P(G_j) = 1 - 3 * exp(-mu) * sum_{i=0}^4 mu^i / i!
    # where mu = L_gap * W >= L_gap_lo * W_lo!
    # Note f(mu) = exp(-mu) * sum_{i=0}^4 mu^i / i! has f'(mu) = -exp(-mu) * mu^4 / 4! < 0
    # (strictly DECREASING in mu!), so evaluating at mu_lo = L_gap_lo * W_lo gives an exact UPPER bound!
    # ------------------------------------------------------------------
    mu_lo = mul_dn(L_gap_lo, W_lo)
    # Upper bound on sum_{i=0}^4 mu_lo^i / i! (at fixed mu = mu_lo, round sum UP and exp(-mu_lo) UP!)
    poly_hi = ONE
    term_hi = ONE
    for i in range(1, 5):
        term_hi = div_up(mul_up(term_hi, mu_lo), i)
        poly_hi += term_hi
    fail_prob_hi = 3 * mul_up(exp_neg_hi(mu_lo), poly_hi)
    p_Gj_lo = ONE - fail_prob_hi if fail_prob_hi < ONE else 0

    # ------------------------------------------------------------------
    # Step 4: Certified UPPER bounds on p_ub, short overlap, and long overlap!
    # ------------------------------------------------------------------
    # p_ub = p_t_ub at t = R_cap_lo (since p_t is decreasing in t and R_max <= R_cap!)
    p_ub = eval_p_t_ub(R_cap_lo, B_hi, a_lo, a_hi, R_cap_lo, R_cap_hi, W_lo, W_hi, nb_pt)

    # Short overlap (factor 1, 100% independent of current strip pair!):
    #   int_{a_lo/2}^{t_short_end} p_t dt + max(0, L_gap - a_lo/2 - R_cap) * p
    # where t_short_end = min(R_cap_hi, L_gap_hi - a_lo/2).
    t_start_lo = a_lo >> 1
    t_short_hi = L_gap_hi - t_start_lo
    if t_short_hi > R_cap_hi:
        t_short_hi = R_cap_hi
    if t_short_hi <= t_start_lo:
        fail("Invalid short overlap range")
    dt_s_hi = div_up(t_short_hi - t_start_lo, nt_short)
    sum_ps = 0
    for k in range(nt_short):
        t_left = t_start_lo + (k * (t_short_hi - t_start_lo)) // nt_short
        sum_ps += eval_p_t_ub(t_left, B_hi, a_lo, a_hi, R_cap_lo, R_cap_hi, W_lo, W_hi, nb_pt)
    int_pt_short_hi = mul_up(sum_ps, dt_s_hi)
    short_p_coeff_hi = (L_gap_hi - t_start_lo - R_cap_lo) if (L_gap_hi - t_start_lo) > R_cap_lo else 0

    # Long overlap (factor 2, union bound over both pairs of strips):
    #   (A) int_{a_lo/2}^{R_cap} min(K0, 2*W*exp(-2*W*(L_gap - t)_+)) * p_t dt
    #   (B) int_{R_cap}^{L_cool - a_lo/2} min(K0, 2*W*exp(-2*W*(L_gap - t)_+)) dt * p
    def K_long_hi(t_right):
        if t_right >= L_gap_lo:
            return K0_hi
        gap_lo = L_gap_lo - t_right
        val = 2 * mul_up(W_hi, exp_neg_hi(2 * mul_dn(W_lo, gap_lo)))
        return val if val < K0_hi else K0_hi

    dt_l1_hi = div_up(R_cap_hi - t_start_lo, nt_long1)
    sum_l1 = 0
    for k in range(nt_long1):
        t_left = t_start_lo + (k * (R_cap_hi - t_start_lo)) // nt_long1
        t_right = t_start_lo + ((k + 1) * (R_cap_hi - t_start_lo) + nt_long1 - 1) // nt_long1
        kl_h = K_long_hi(t_right)
        pt_h = eval_p_t_ub(t_left, B_hi, a_lo, a_hi, R_cap_lo, R_cap_hi, W_lo, W_hi, nb_pt)
        sum_l1 += mul_up(kl_h, pt_h)
    int_long_short_hi = mul_up(sum_l1, dt_l1_hi)

    t_tail_end = L_cool * ONE - t_start_lo
    dt_l2_hi = div_up(t_tail_end - R_cap_lo, nt_long2)
    sum_l2 = 0
    for k in range(nt_long2):
        t_right = R_cap_lo + ((k + 1) * (t_tail_end - R_cap_lo) + nt_long2 - 1) // nt_long2
        sum_l2 += K_long_hi(t_right)
    long_p_coeff_hi = mul_up(sum_l2, dt_l2_hi)

    # ------------------------------------------------------------------
    # Step 5: Assemble R(p) = p^2 * (c0 - c1 * p) and verify monotonicity!
    # ------------------------------------------------------------------
    c0_lo = p_Gj_lo - mul_up(K0_hi, int_pt_short_hi) - 2 * int_long_short_hi
    c1_hi = mul_up(K0_hi, short_p_coeff_hi) + 2 * long_p_coeff_hi
    if c0_lo <= 0:
        fail(f"c0_lo <= 0: {format_fixed(c0_lo)}")
    if p_lo >= p_ub:
        fail(f"Impossible bracket p_lo >= p_ub: {format_fixed(p_lo)} >= {format_fixed(p_ub)}")
    # Check derivative R'(p) = p*(2*c0 - 3*c1*p) > 0 on [p_lo, p_ub]:
    if 3 * mul_up(c1_hi, p_ub) >= 2 * c0_lo:
        fail("Monotonicity check 3*c1*p_ub < 2*c0 FAILED")

    bracket_lo = c0_lo - mul_up(c1_hi, p_lo)
    if bracket_lo <= 0:
        fail("R(p_lo) bracket non-positive")
    R_lo = mul_dn(mul_dn(p_lo, p_lo), bracket_lo)
    saving_lo = fdiv_dn(2 * R_lo, 3 * W_hi)
    beta_ub = g_star_hi - saving_lo

    # Verify against claimed bounds
    cl = cert["claimed_bounds"]
    cl_plo = frac_up(parse_frac(cl["p_lo"]))
    cl_pub = frac_lo(parse_frac(cl["p_ub"]))
    cl_K0 = frac_lo(parse_frac(cl["K0_hi"]))
    cl_sav = frac_up(parse_frac(cl["saving_lo"]))
    cl_bub = frac_lo(parse_frac(cl["beta_ub"]))
    cl_head = frac_lo(parse_frac(cl["headline_ub"]))
    prior_wr = frac_lo(parse_frac(cl["prior_teorth_wr_gu2026"]))

    if p_lo < cl_plo:
        fail(f"p_lo check failed: {format_fixed(p_lo)} < {format_fixed(cl_plo)}")
    if p_ub > cl_pub:
        fail(f"p_ub check failed: {format_fixed(p_ub)} > {format_fixed(cl_pub)}")
    if K0_hi > cl_K0:
        fail(f"K0_hi check failed: {format_fixed(K0_hi)} > {format_fixed(cl_K0)}")
    if saving_lo < cl_sav:
        fail(f"saving_lo check failed: {format_fixed(saving_lo)} < {format_fixed(cl_sav)}")
    if beta_ub > cl_bub:
        fail(f"beta_ub check failed: {format_fixed(beta_ub)} > {format_fixed(cl_bub)}")
    if beta_ub >= cl_head:
        fail(f"Headline strict inequality failed: {format_fixed(beta_ub)} >= {format_fixed(cl_head)}")
    if cl_head >= prior_wr:
        fail(f"Headline does not strictly beat prior WR {format_fixed(prior_wr)}")

    elapsed_ms = int((time.monotonic() - t_start) * 1000)
    if verbose:
        print(f"  p_lo certified       = {format_fixed(p_lo, 12)} (t0={format_fixed(t0,8)}, t1={format_fixed(t1,8)}, t2={format_fixed(t2,8)}, t3={format_fixed(t3,8)})")
        print(f"  p_ub certified       = {format_fixed(p_ub, 12)}")
        print(f"  K0_hi certified      = {format_fixed(K0_hi, 12)}, P(G_j)_lo = {format_fixed(p_Gj_lo, 12)}")
        print(f"  c0_lo / c1_hi        = {format_fixed(c0_lo, 9)} / {format_fixed(c1_hi, 9)}")
        print(f"  Saving per unit area = {format_fixed(saving_lo, 12)} (vs [Gu2026] 0.0000036775)")
        print(f"  TOTAL beta_2 UB      = {format_fixed(beta_ub, 12)} < {cl['headline_ub']} (prior WR {cl['prior_teorth_wr_gu2026']})")
        print(f"  Elapsed              = {elapsed_ms} ms")

    return {
        "p_lo": p_lo,
        "p_ub": p_ub,
        "K0_hi": K0_hi,
        "p_Gj_lo": p_Gj_lo,
        "c0_lo": c0_lo,
        "c1_hi": c1_hi,
        "saving_lo": saving_lo,
        "beta_ub": beta_ub,
    }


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
        fail(f"AST audit failed: ast.Assert at lines {assert_nodes}")
    if float_nodes:
        fail(f"AST audit failed: float literals/calls at lines {float_nodes}")
    if bad_imports:
        fail(f"AST audit failed: forbidden imports {bad_imports}")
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


def run_negative_controls(cert):
    def expect_reject(name, fn):
        try:
            fn()
        except ValueError:
            return
        fail(f"Negative control {name!r} was NOT rejected!")

    expect_reject("m1_json_float", lambda: check_json_zero_floats({"bad": json.loads("0.5")}))

    c2 = copy.deepcopy(cert)
    c2["schema_version"] = "bad_v0"
    expect_reject("m2_bad_schema", lambda: verify_certificate(c2, verbose=False))

    c3 = copy.deepcopy(cert)
    c3["parameters"]["g_star_du2026"] = "8342235/10000000"
    expect_reject("m3_deflated_g_star", lambda: verify_certificate(c3, verbose=False))

    c4 = copy.deepcopy(cert)
    c4["parameters"]["W_du2026"] = "5/2"
    expect_reject("m4_wrong_W", lambda: verify_certificate(c4, verbose=False))

    c5 = copy.deepcopy(cert)
    c5["parameters"]["L_cool"] = 12
    expect_reject("m5_negative_L_gap", lambda: verify_certificate(c5, verbose=False))

    c6 = copy.deepcopy(cert)
    c6["parameters"]["B"] = "21/10"
    expect_reject("m6_r2_plus_B2_exceeds_W2", lambda: verify_certificate(c6, verbose=False))

    c7 = copy.deepcopy(cert)
    c7["parameters"]["a_min"] = "1/10"
    expect_reject("m7_a_min_outside_disk", lambda: verify_certificate(c7, verbose=False))

    c8 = copy.deepcopy(cert)
    c8["claimed_bounds"]["p_lo"] = "5/1000"
    expect_reject("m8_overclaimed_p_lo", lambda: verify_certificate(c8, verbose=False))

    c9 = copy.deepcopy(cert)
    c9["claimed_bounds"]["beta_ub"] = "834210/1000000"
    expect_reject("m9_overclaimed_beta_ub", lambda: verify_certificate(c9, verbose=False))

    c10 = copy.deepcopy(cert)
    c10["claimed_bounds"]["headline_ub"] = c10["claimed_bounds"]["prior_teorth_wr_gu2026"]
    expect_reject("m10_non_strict_beat", lambda: verify_certificate(c10, verbose=False))

    return 10


def main():
    here = pathlib.Path(__file__).resolve().parent
    cert_path = pathlib.Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else (here / "c12a_ub_cert.json")

    print("=== Independent Zero-Float Verifier for C_12a Upper Bound (WR #49) ===")
    ast_audit_self()
    print("[1/5] Self AST audit PASS: 0 floats, 0 ast.Assert, 0 forbidden math imports.")

    raw = cert_path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"))
    check_json_zero_floats(cert)
    print(f"[2/5] Certificate JSON zero-float audit PASS (SHA-256: {sha[:16]}...).")

    gu_ub, gu_plo, gu_sav = run_gu_calibration()
    gu_ref = frac_lo(fractions.Fraction(83422, 100000))
    if gu_ub >= gu_ref:
        fail(f"Calibration failed: Gu reproduction {format_fixed(gu_ub)} >= 0.83422")
    print(f"[3/5] Calibration PASS: [Gu2026] [1,2]x[-1,1] reproduced at {format_fixed(gu_ub, 12)} < 0.83422 (p_lo={format_fixed(gu_plo, 8)}, sav={format_fixed(gu_sav, 10)}).")

    print("[4/5] Verifying clipped-domain short-overlap-independent C_12a UB certificate:")
    res = verify_certificate(cert, verbose=True)
    if res["beta_ub"] >= gu_ub:
        fail("New bound did not strictly beat Gu calibration!")

    n_neg = run_negative_controls(cert)
    print(f"[5/5] Negative controls PASS: {n_neg}/{n_neg} adversarial mutations cleanly rejected.")
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
