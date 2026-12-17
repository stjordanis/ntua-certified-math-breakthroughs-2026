#!/usr/bin/env python3
"""
Engine 1 Independent Zero-Float Pure-Stdlib Verifier for C_7b Upper Bound
(Irrationality measure mu(Gamma(1/4))).

Verifies unconditionally:
    mu(Gamma(1/4)) <= 391008035231152448001
strictly beating live teorth/optimizationproblems SOTA [Du2026-7b]
    676192086804691384797
by -285184051573538936796 (-42.18%).

100% MIT provenance (prajaybasu/gamma-measure @ 8ffad043,
GammaUniformArea / GammaUniformBudget / GammaUniformLaw /
GammaConversionEndpoint) with 3 contiguous pure-integer uniform clipped-disk
regimes covering all 1 <= d <= D = 39,550,000,000, exact R_cut = 8 Z^2
lattice prefix sums + Voronoi cover=9/10 integral remainders, and verbatim
Basu concrete_conversion (H0=10^6, beta=999/1000, f=208/625, c=4).

Engineering guarantees:
  - Pure Python stdlib ONLY (0 third-party imports, 0 `math` import).
  - ZERO floats, ZERO float literals, ZERO ast.Assert, ZERO eval/exec.
  - 128-bit pure-integer fixed-point outward interval arithmetic (FIv).
  - Strict JSON loader rejecting duplicate keys at every depth, floats,
    scientific notation, NaN/Inf, lone UTF-16 surrogates, invalid \\u escapes,
    non-ASCII digits, raw int where string expected, and >512-bit integers.
  - Hardcoded canonical SHA-256 pin AND fresh regeneration of Z^2 R_cut=8 table.
  - 17 built-in adversarial negative controls.
"""

import copy
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path

MAX_INT_BITS = 512
PREC = 128
SCALE = 1 << PREC
LIVE_SOTA = 676192086804691384797
PIN_Z2_RCUT8_SHA256 = "8c36347abd269b90d5de710e108cf8ce18d0736b8b7f40155297b353ecd2f3d4"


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
    req(
        s.isascii() and (s.isdigit() or (s[0] == "-" and len(s) > 1 and s[1:].isdigit())),
        f"{label}: invalid ASCII integer '{s}'",
    )
    v = int(s)
    req(v.bit_length() <= MAX_INT_BITS, f"{label}: integer exceeds {MAX_INT_BITS}-bit cap")
    return v


def parse_exact_int(val, label):
    req(isinstance(val, int) and not isinstance(val, bool), f"{label}: must be JSON integer")
    req(val.bit_length() <= MAX_INT_BITS, f"{label}: integer exceeds {MAX_INT_BITS}-bit cap")
    return val


def parse_exact_bool(val, label):
    req(isinstance(val, bool), f"{label}: must be JSON boolean")
    return val


def parse_exact_rat(val, label):
    req(isinstance(val, str), f"{label}: must be rational string")
    s = val.strip()
    req(len(s) > 0, f"{label}: empty rational string")
    for bad in (".", "e", "E", " ", "\t", "\n", "\r", "+"):
        req(bad not in s, f"{label}: forbidden char '{bad}' in rational")
    if "/" in s:
        parts = s.split("/")
        req(len(parts) == 2, f"{label}: malformed fraction")
        num = parse_int_str(parts[0], label + ".num")
        den = parse_int_str(parts[1], label + ".den")
        req(den > 0, f"{label}: denominator must be > 0")
        return Fraction(num, den)
    return Fraction(parse_int_str(s, label), 1)


# ---------------------------------------------------------------------------
# Pure-Integer 128-Bit Fixed-Point Outward Interval Arithmetic (ZERO floats)
# ---------------------------------------------------------------------------
def isqrt_exact(n):
    req(n >= 0, "isqrt requires non-negative integer")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def isqrt_ceil(n):
    req(n >= 0, "isqrt_ceil requires non-negative integer")
    r = isqrt_exact(n)
    return r if r * r == n else r + 1


def floor_div_pos(num, den):
    req(den > 0, "floor_div_pos requires den > 0")
    return num // den


def ceil_div_pos(num, den):
    req(den > 0, "ceil_div_pos requires den > 0")
    return -((-num) // den)


def floor_shr(x, k):
    return x >> k


def ceil_shr(x, k):
    return -((-x) >> k)


def fiv_int(n):
    v = n << PREC
    return (v, v)


def fiv_frac(q):
    lo = floor_div_pos(q.numerator << PREC, q.denominator)
    hi = ceil_div_pos(q.numerator << PREC, q.denominator)
    return (lo, hi)


def fiv_range(q_lo, q_hi):
    req(q_lo <= q_hi, "Empty rational range")
    lo = floor_div_pos(q_lo.numerator << PREC, q_lo.denominator)
    hi = ceil_div_pos(q_hi.numerator << PREC, q_hi.denominator)
    return (lo, hi)


def fiv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def fiv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def fiv_neg(a):
    return (-a[1], -a[0])


def fiv_mul(a, b):
    p0 = a[0] * b[0]
    p1 = a[0] * b[1]
    p2 = a[1] * b[0]
    p3 = a[1] * b[1]
    pmin = p0
    if p1 < pmin:
        pmin = p1
    if p2 < pmin:
        pmin = p2
    if p3 < pmin:
        pmin = p3
    pmax = p0
    if p1 > pmax:
        pmax = p1
    if p2 > pmax:
        pmax = p2
    if p3 > pmax:
        pmax = p3
    return (floor_shr(pmin, PREC), ceil_shr(pmax, PREC))


def fiv_mul_int(a, k):
    if k >= 0:
        return (a[0] * k, a[1] * k)
    return (a[1] * k, a[0] * k)


def fiv_div_int_pos(a, d):
    req(d > 0, "Division by non-positive integer")
    return (floor_div_pos(a[0], d), ceil_div_pos(a[1], d))


def fiv_div(a, b):
    if b[0] > 0:
        q0 = floor_div_pos(a[0] << PREC, b[0])
        q1 = floor_div_pos(a[0] << PREC, b[1])
        q2 = floor_div_pos(a[1] << PREC, b[0])
        q3 = floor_div_pos(a[1] << PREC, b[1])
        lo = q0
        if q1 < lo:
            lo = q1
        if q2 < lo:
            lo = q2
        if q3 < lo:
            lo = q3
        r0 = ceil_div_pos(a[0] << PREC, b[0])
        r1 = ceil_div_pos(a[0] << PREC, b[1])
        r2 = ceil_div_pos(a[1] << PREC, b[0])
        r3 = ceil_div_pos(a[1] << PREC, b[1])
        hi = r0
        if r1 > hi:
            hi = r1
        if r2 > hi:
            hi = r2
        if r3 > hi:
            hi = r3
        return (lo, hi)
    req(b[1] < 0, "Division by interval containing 0")
    return fiv_div(fiv_neg(a), fiv_neg(b))


def fiv_sq(a):
    if a[0] >= 0:
        return (floor_shr(a[0] * a[0], PREC), ceil_shr(a[1] * a[1], PREC))
    if a[1] <= 0:
        return (floor_shr(a[1] * a[1], PREC), ceil_shr(a[0] * a[0], PREC))
    m = -a[0] if -a[0] > a[1] else a[1]
    return (0, ceil_shr(m * m, PREC))


def fiv_pow4(a):
    return fiv_sq(fiv_sq(a))


def fiv_max(a, b):
    return (a[0] if a[0] >= b[0] else b[0], a[1] if a[1] >= b[1] else b[1])


def fiv_sqrt(a):
    req(a[0] >= 0, "sqrt of negative interval")
    lo = isqrt_exact(a[0] << PREC)
    hi = isqrt_ceil(a[1] << PREC)
    return (lo, hi)


def fiv_atan_inv(m, terms):
    acc = (0, 0)
    m2 = m * m
    pow_m = m
    for k in range(terms):
        t = fiv_frac(Fraction(1, (2 * k + 1) * pow_m))
        acc = fiv_add(acc, t) if (k % 2 == 0) else fiv_sub(acc, t)
        pow_m *= m2
    nxt_hi = ceil_div_pos(SCALE, (2 * terms + 1) * pow_m)
    if terms % 2 == 0:
        return (acc[0], acc[1] + nxt_hi)
    return (acc[0] - nxt_hi, acc[1])


PI_IV = fiv_sub(fiv_mul_int(fiv_atan_inv(5, 45), 16), fiv_mul_int(fiv_atan_inv(239, 25), 4))


def _log_near1_iv(m_iv):
    one = fiv_int(1)
    u = fiv_div(fiv_sub(m_iv, one), fiv_add(m_iv, one))
    u2 = fiv_mul(u, u)
    acc = (0, 0)
    upow = u
    N = 36
    for j in range(N):
        acc = fiv_add(acc, fiv_div_int_pos(upow, 2 * j + 1))
        upow = fiv_mul(upow, u2)
    a0 = -upow[0] if upow[0] < 0 else upow[0]
    a1 = -upow[1] if upow[1] < 0 else upow[1]
    abs_hi = a0 if a0 >= a1 else a1
    denom_lo = (2 * N + 1) * (SCALE - u2[1])
    req(denom_lo > 0, "log near-1 denominator non-positive")
    rem_hi = ceil_div_pos(abs_hi << PREC, denom_lo)
    acc = (acc[0] - rem_hi, acc[1] + rem_hi)
    return (acc[0] * 2, acc[1] * 2)


LOG2_IV = _log_near1_iv(fiv_int(2))


def fiv_log_pt_scaled(x_sc):
    req(x_sc > 0, "log of non-positive value")
    k = x_sc.bit_length() - 1 - PREC
    if k >= 0:
        m_num, m_den = x_sc, 1 << (PREC + k)
    else:
        m_num, m_den = x_sc << (-k), 1 << PREC
    while 2 * m_num >= 3 * m_den:
        m_den <<= 1
        k += 1
    while 4 * m_num < 3 * m_den:
        m_num <<= 1
        k -= 1
    m_iv = (floor_div_pos(m_num << PREC, m_den), ceil_div_pos(m_num << PREC, m_den))
    lm = _log_near1_iv(m_iv)
    if k == 0:
        return lm
    return fiv_add(lm, fiv_mul_int(LOG2_IV, k))


def fiv_log(x_iv):
    req(x_iv[0] > 0, "log of interval not strictly positive")
    return (fiv_log_pt_scaled(x_iv[0])[0], fiv_log_pt_scaled(x_iv[1])[1])


def fiv_sin_pt(x_sc):
    req(x_sc >= -8 * SCALE and x_sc <= 8 * SCALE, "sin argument out of [-8, 8]")
    x_iv = (x_sc, x_sc)
    x2_iv = fiv_mul(x_iv, x_iv)
    acc = (0, 0)
    term = x_iv
    N = 26
    for k in range(N):
        if k % 2 == 0:
            acc = fiv_add(acc, term)
        else:
            acc = fiv_sub(acc, term)
        term = fiv_div_int_pos(fiv_mul(term, x2_iv), (2 * k + 2) * (2 * k + 3))
    a0 = -term[0] if term[0] < 0 else term[0]
    a1 = -term[1] if term[1] < 0 else term[1]
    rem_hi = a0 if a0 >= a1 else a1
    lo = acc[0] - rem_hi
    hi = acc[1] + rem_hi
    if lo < -SCALE:
        lo = -SCALE
    if hi > SCALE:
        hi = SCALE
    return (lo, hi)


def fiv_sin(x_iv):
    req(x_iv[0] >= -8 * SCALE and x_iv[1] <= 8 * SCALE, "sin interval out of [-8, 8]")
    mid = (x_iv[0] + x_iv[1]) >> 1
    rad = (x_iv[1] - x_iv[0] + 1) >> 1
    sm = fiv_sin_pt(mid)
    lo = sm[0] - rad
    hi = sm[1] + rad
    if lo < -SCALE:
        lo = -SCALE
    if hi > SCALE:
        hi = SCALE
    return (lo, hi)


def fiv_arcsin(y_iv):
    req(y_iv[0] > 0 and y_iv[1] < SCALE, "arcsin argument must lie strictly in (0, 1)")
    pi_half_lo = PI_IV[0] >> 1
    pi_half_hi = ceil_shr(PI_IV[1], 1)

    def bisect_asin(target, is_upper):
        lo = 0
        hi = pi_half_hi
        for _ in range(132):
            if hi - lo <= 1:
                break
            mid = (lo + hi) >> 1
            sm = fiv_sin_pt(mid)
            if is_upper:
                if sm[0] >= target:
                    hi = mid
                else:
                    lo = mid
            else:
                if sm[1] <= target:
                    lo = mid
                else:
                    hi = mid
        if is_upper:
            req(fiv_sin_pt(hi)[0] >= target and hi < pi_half_lo, "arcsin upper cert failed")
            return hi
        req(fiv_sin_pt(lo)[1] <= target and lo >= 0, "arcsin lower cert failed")
        return lo

    return (bisect_asin(y_iv[0], False), bisect_asin(y_iv[1], True))


def fiv_to_dec_floor(x_sc, digits):
    scale10 = 10 ** digits
    v = (x_sc * scale10) >> PREC
    neg = v < 0
    if neg:
        v = -v
    whole, frac = divmod(v, scale10)
    sign = "-" if neg else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


# ---------------------------------------------------------------------------
# Lattice Base Sums & Voronoi Integral Remainders (R_cut = 8, cover = 9/10)
# ---------------------------------------------------------------------------
def compute_lattice_base(r2_list):
    counts = {}
    for r2 in r2_list:
        counts[r2] = counts.get(r2, 0) + 1
    L0 = (0, 0)
    S1_0 = (0, 0)
    S2_0 = (0, 0)
    half = fiv_frac(Fraction(1, 2))
    for r2 in sorted(counts.keys()):
        cnt = counts[r2]
        c_iv = fiv_int(cnt)
        r2_iv = fiv_int(r2)
        r_iv = fiv_sqrt(r2_iv)
        L0 = fiv_add(L0, fiv_mul(c_iv, fiv_mul(fiv_log(r2_iv), half)))
        S1_0 = fiv_add(S1_0, fiv_div(c_iv, r_iv))
        S2_0 = fiv_add(S2_0, fiv_div(c_iv, r2_iv))
    return len(r2_list), L0, S1_0, S2_0


def lattice_norm_remainders(n_min, cut_cnt, L0_iv, S1_0_iv, S2_0_iv, cover_q):
    req(n_min >= 10000, "n_min too small for lattice integral remainder")
    c_iv = fiv_frac(cover_q)
    c2_iv = fiv_sq(c_iv)
    r8 = fiv_int(8)
    log8 = fiv_log(r8)
    cross = fiv_sub(fiv_mul(PI_IV, fiv_sq(fiv_add(r8, c_iv))), fiv_int(1))
    bridge = fiv_sub(cross, fiv_int(cut_cnt))
    req(bridge[0] > 0, "Lattice bridge count non-positive")
    half = fiv_frac(Fraction(1, 2))
    quarter = fiv_frac(Fraction(1, 4))
    FL8 = fiv_add(
        fiv_mul_int(fiv_sub(fiv_mul(log8, half), quarter), 64),
        fiv_mul(fiv_mul(c_iv, r8), fiv_sub(log8, fiv_int(1))),
    )
    C_const = fiv_add(
        fiv_sub(fiv_sub(fiv_mul(fiv_mul_int(PI_IV, 2), FL8), L0_iv), fiv_mul(bridge, log8)),
        fiv_mul(fiv_sub(fiv_int(1), fiv_mul(fiv_mul_int(PI_IV, 3), c2_iv)), half),
    )
    n_iv = fiv_int(n_min)
    np1 = fiv_int(n_min + 1)
    u_iv = fiv_sqrt(fiv_div(np1, PI_IV))
    v_iv = fiv_sub(u_iv, c_iv)
    req(v_iv[0] > (8 << PREC), "Lattice outer radius v(n) <= 8")

    t1 = fiv_div(
        fiv_mul(fiv_mul(fiv_sub(fiv_mul(PI_IV, c2_iv), fiv_int(1)), half), fiv_log(fiv_div(n_iv, PI_IV))),
        n_iv,
    )
    t2 = fiv_div(fiv_mul(c_iv, fiv_add(fiv_int(1), fiv_div(fiv_int(1), n_iv))), v_iv)
    t3 = fiv_div(fiv_mul(fiv_mul(c_iv, fiv_sqrt(PI_IV)), fiv_sqrt(np1)), n_iv)
    t4 = fiv_div(fiv_max((0, 0), C_const), n_iv)
    DL_norm = fiv_add(fiv_add(fiv_add(t1, t2), t3), t4)

    C1 = fiv_sub(fiv_add(S1_0_iv, fiv_div_int_pos(bridge, 8)), fiv_mul_int(PI_IV, 16))
    S1_norm = fiv_add(
        fiv_add(
            fiv_div(fiv_max((0, 0), C1), n_iv),
            fiv_div(fiv_mul(fiv_mul_int(fiv_sqrt(PI_IV), 2), fiv_sqrt(np1)), n_iv),
        ),
        fiv_div(fiv_mul(fiv_mul(fiv_mul_int(PI_IV, 2), c_iv), fiv_log(fiv_div(u_iv, r8))), n_iv),
    )

    C2 = fiv_add(
        fiv_add(S2_0_iv, fiv_div_int_pos(bridge, 64)),
        fiv_div_int_pos(fiv_mul(fiv_mul_int(PI_IV, 2), c_iv), 8),
    )
    S2_norm = fiv_add(
        fiv_div(fiv_max((0, 0), C2), n_iv),
        fiv_div(fiv_mul(fiv_mul_int(PI_IV, 2), fiv_log(fiv_div(u_iv, r8))), n_iv),
    )
    return DL_norm[1], S1_norm[1], S2_norm[1]


def verify_regime(reg, idx, H0_int, rs_const, cover_q, cut_cnt, L0_iv, S1_0_iv, S2_0_iv):
    req(isinstance(reg, dict), f"regimes[{idx}] must be object")
    M_c = parse_exact_int(reg.get("M_c"), f"regimes[{idx}].M_c")
    W_c = parse_exact_int(reg.get("W_c"), f"regimes[{idx}].W_c")
    B_c = parse_exact_int(reg.get("B_c"), f"regimes[{idx}].B_c")
    r10 = parse_exact_int(reg.get("r10"), f"regimes[{idx}].r10")
    l10 = parse_exact_int(reg.get("l10"), f"regimes[{idx}].l10")
    T_c = parse_exact_int(reg.get("T_c"), f"regimes[{idx}].T_c")
    t_lo = parse_exact_int(reg.get("t_lo"), f"regimes[{idx}].t_lo")
    t_hi = parse_exact_int(reg.get("t_hi"), f"regimes[{idx}].t_hi")
    sf = parse_exact_int(reg.get("slope_factor"), f"regimes[{idx}].slope_factor")
    use_exact = parse_exact_bool(reg.get("use_exact_sums"), f"regimes[{idx}].use_exact_sums")

    req(M_c > 0 and M_c % 2 == 0, f"regimes[{idx}].M_c must be positive even")
    req(W_c > M_c and W_c % 2 == 0, f"regimes[{idx}].W_c must be even and > M_c")
    req(B_c >= 1 and r10 > 10 and l10 > 10 and T_c >= 1 and sf >= 1, f"regimes[{idx}] invalid positive params")
    req(t_lo >= 48 and t_lo <= t_hi, f"regimes[{idx}] invalid t range")
    req(W_c * t_hi + 1 <= 200000000, f"regimes[{idx}] exceeds Basu lattice limit 2e8")

    half = fiv_frac(Fraction(1, 2))
    H0 = fiv_int(H0_int)
    t_iv = fiv_range(Fraction(t_lo), Fraction(t_hi))
    e_hi = fiv_frac(Fraction(1, t_lo))
    e_iv = fiv_range(Fraction(1, t_hi), Fraction(1, t_lo))
    e2_iv = fiv_sq(e_iv)

    pad = fiv_mul(fiv_sqrt(fiv_int(2)), half)
    R_half = fiv_frac(Fraction(W_c, 2))
    H_half = fiv_frac(Fraction(M_c, 2))
    ri = fiv_add(R_half, fiv_mul(fiv_sub(half, pad), e_hi))
    ro = fiv_add(R_half, fiv_mul(fiv_add(fiv_frac(Fraction(51, 100)), pad), e_hi))
    hi_h = H_half
    ho_h = fiv_add(H_half, fiv_mul(half, e_hi))
    req(ri[0] > hi_h[1] and ro[0] > ho_h[1], f"regimes[{idx}] clipped disk ratio >= 1")

    def area_moment(rad_iv, hh_iv):
        u = fiv_arcsin(fiv_div(hh_iv, rad_iv))
        s2 = fiv_sin(fiv_mul_int(u, 2))
        s4 = fiv_sin(fiv_mul_int(u, 4))
        area = fiv_mul(fiv_sq(rad_iv), fiv_add(fiv_mul_int(u, 2), s2))
        mom = fiv_mul(
            fiv_pow4(rad_iv),
            fiv_sub(fiv_add(u, fiv_div_int_pos(s2, 3)), fiv_div_int_pos(s4, 12)),
        )
        return area, mom

    a_in, _ = area_moment(ri, hi_h)
    a_out, mom_out = area_moment(ro, ho_h)
    req(a_in[0] > 0 and a_out[1] >= a_in[0], f"regimes[{idx}] invalid clipped disk area")
    N_iv = (a_in[0], a_out[1])
    m2_hi = fiv_div(mom_out, a_in)[1]
    req(m2_hi > 0, f"regimes[{idx}] non-positive second moment")
    m2_iv = (0, m2_hi)
    d_iv = (0, SCALE)
    w_iv = (2 << PREC, 6 << PREC)

    x_iv = fiv_mul(fiv_mul_int(H0, T_c), t_iv)
    bs_iv = fiv_mul_int(fiv_add(fiv_int(M_c), e_iv), B_c)
    b_iv = fiv_mul(bs_iv, t_iv)
    K_iv = fiv_add(fiv_mul(fiv_add(fiv_int(M_c), e_iv), t_iv), fiv_int(4))
    A_iv = fiv_add(
        fiv_div(
            fiv_frac(Fraction(r10, 10)),
            fiv_add(fiv_int(B_c), fiv_div(fiv_int(1), fiv_mul(fiv_add(fiv_int(M_c), e_iv), t_iv))),
        ),
        fiv_div(fiv_int(1), x_iv),
    )
    Z_iv = fiv_add(
        fiv_add(fiv_mul_int(A_iv, 4 * B_c), fiv_div(fiv_int(3 * B_c), x_iv)),
        fiv_div(fiv_int(1), x_iv),
    )
    lx = fiv_log(fiv_frac(Fraction(5, 4)))
    TcH0 = fiv_int(T_c * H0_int)
    rho = fiv_add(
        fiv_add(fiv_log(fiv_int(4)), fiv_mul(A_iv, lx)),
        fiv_div(fiv_mul(bs_iv, fiv_log(fiv_mul_int(K_iv, 4))), TcH0),
    )
    col = fiv_add(
        fiv_add(fiv_mul(A_iv, lx), fiv_div_int_pos(bs_iv, T_c)),
        fiv_div(fiv_mul(bs_iv, fiv_log(fiv_mul_int(K_iv, 3))), TcH0),
    )
    ell = fiv_add(
        fiv_log(fiv_int(4)),
        fiv_mul(fiv_frac(rs_const), fiv_add(fiv_int(1), fiv_log(b_iv))),
    )
    q_iv = fiv_frac(Fraction(10, r10 - 10))
    cost = fiv_add(
        fiv_add(
            fiv_add(
                fiv_mul(
                    d_iv,
                    fiv_add(
                        fiv_mul(fiv_add(fiv_int(1), q_iv), col),
                        fiv_mul(fiv_add(Z_iv, q_iv), ell),
                    ),
                ),
                fiv_mul(fiv_mul(q_iv, rho), e2_iv),
            ),
            fiv_div(
                fiv_mul(
                    fiv_mul(fiv_add(fiv_int(1), q_iv), fiv_add(d_iv, e2_iv)),
                    fiv_log(fiv_mul(fiv_add(fiv_mul(A_iv, x_iv), fiv_int(1)), fiv_add(b_iv, fiv_int(1)))),
                ),
                fiv_mul_int(x_iv, 2),
            ),
        ),
        fiv_div(fiv_mul(fiv_log(fiv_int(3)), e2_iv), x_iv),
    )

    rad = fiv_add(R_half, fiv_mul(e_iv, half))
    r_in = fiv_add(R_half, fiv_mul(e_iv, fiv_frac(Fraction(3, 2))))
    lam_iv = fiv_frac(Fraction(l10, 10))
    out = fiv_mul(lam_iv, r_in)

    def sigma(w_arg):
        return fiv_add(
            fiv_mul(fiv_log(fiv_int(8)), e2_iv),
            fiv_mul(fiv_mul(PI_IV, fiv_sq(fiv_add(w_arg, fiv_div(e_iv, w_iv)))), half),
        )

    cf = fiv_add(fiv_mul_int(A_iv, 2), fiv_div(bs_iv, TcH0))
    growth = fiv_add(
        fiv_add(fiv_mul(cf, sigma(out)), fiv_mul(fiv_mul(A_iv, fiv_log(fiv_int(3))), e2_iv)),
        fiv_mul(
            fiv_mul(
                fiv_div(bs_iv, TcH0),
                fiv_log(fiv_add(fiv_int(1), fiv_mul_int(fiv_mul(fiv_mul(w_iv, t_iv), out), 2))),
            ),
            e2_iv,
        ),
    )
    common = fiv_add(
        fiv_add(
            fiv_add(fiv_mul(cf, sigma(r_in)), fiv_mul(fiv_mul(A_iv, lx), e2_iv)),
            fiv_div(fiv_mul(fiv_add(fiv_log(fiv_frac(Fraction(8, 7))), fiv_log(b_iv)), e2_iv), x_iv),
        ),
        fiv_mul(fiv_div(fiv_mul(bs_iv, fiv_log(fiv_mul_int(K_iv, 4))), TcH0), e2_iv),
    )

    def V_fn(w_arg):
        return fiv_add(fiv_sq(w_arg), m2_iv)

    vs = fiv_div(fiv_int(1), fiv_mul(fiv_sq(lam_iv), r_in))
    one_m_vs_rad = fiv_sub(fiv_int(1), fiv_mul(vs, rad))
    req(one_m_vs_rad[0] > 0, f"regimes[{idx}] 1 - vs*rad <= 0")
    gain = fiv_mul(
        N_iv,
        fiv_sub(
            fiv_log(fiv_div(out, fiv_sqrt(V_fn(r_in)))),
            fiv_div(fiv_mul(fiv_sq(vs), m2_iv), fiv_mul_int(one_m_vs_rad, 2)),
        ),
    )

    n_iv = fiv_sub(N_iv, e2_iv)
    req(n_iv[0] > 0, f"regimes[{idx}] n_iv <= 0")

    if use_exact:
        n_min_int = ((a_in[0] * t_lo * t_lo) >> PREC) - 1
        DL_hi, S1_hi, S2_hi = lattice_norm_remainders(n_min_int, cut_cnt, L0_iv, S1_0_iv, S2_0_iv, cover_q)
        N_hi_iv = (0, a_out[1])
        DL_term = fiv_mul(N_hi_iv, (0, DL_hi))

        def X_fn(w_arg):
            per = fiv_add(
                fiv_mul(
                    fiv_log(
                        fiv_div(
                            fiv_mul(fiv_mul(fiv_add(fiv_int(1), fiv_div(e2_iv, n_iv)), PI_IV), V_fn(w_arg)),
                            n_iv,
                        )
                    ),
                    half,
                ),
                half,
            )
            return fiv_add(
                fiv_add(fiv_mul(n_iv, fiv_max(per, (0, 0))), DL_term),
                fiv_mul(e2_iv, fiv_log(fiv_mul(fiv_mul(w_iv, fiv_add(w_arg, rad)), t_iv))),
            )

        invs_fac = fiv_add(fiv_div_int_pos((0, S1_hi), 2), fiv_div_int_pos((0, S2_hi), 4))
        invs = fiv_mul(N_hi_iv, invs_fac)
    else:
        log_cov = fiv_log(fiv_frac(cover_q))

        def X_fn(w_arg):
            per = fiv_sub(
                fiv_add(
                    fiv_mul(
                        fiv_log(
                            fiv_div(
                                fiv_mul(fiv_mul(fiv_add(fiv_int(1), fiv_div(e2_iv, n_iv)), PI_IV), V_fn(w_arg)),
                                n_iv,
                            )
                        ),
                        half,
                    ),
                    half,
                ),
                log_cov,
            )
            return fiv_add(
                fiv_mul(n_iv, per),
                fiv_mul(
                    e2_iv,
                    fiv_add(fiv_int(900), fiv_log(fiv_mul(fiv_mul(w_iv, fiv_add(w_arg, rad)), t_iv))),
                ),
            )

        invs = fiv_add(
            fiv_div_int_pos(fiv_add(fiv_div_int_pos(n_iv, 8), fiv_mul_int(e2_iv, 400)), 2),
            fiv_div_int_pos(fiv_add(fiv_div_int_pos(n_iv, 64), fiv_mul_int(e2_iv, 400)), 4),
        )

    hermite = fiv_add(
        fiv_add(fiv_max(X_fn(r_in), fiv_sub(X_fn(out), gain)), invs),
        fiv_div(
            fiv_mul(
                fiv_log(fiv_mul(fiv_mul(fiv_mul_int(N_iv, 2), fiv_sq(t_iv)), fiv_sq(x_iv))),
                e2_iv,
            ),
            x_iv,
        ),
    )
    log64_e2 = fiv_mul(fiv_log(fiv_int(64)), e2_iv)
    err = fiv_add(fiv_max(fiv_add(hermite, log64_e2), fiv_mul(Z_iv, log64_e2)), common)

    contraction = fiv_sub(fiv_sub(gain, cost), growth)
    separation = fiv_sub(fiv_int(sf), fiv_mul(fiv_add(fiv_int(T_c), fiv_div(e_iv, H0)), fiv_add(cost, err)))
    req(contraction[0] > 0, f"regimes[{idx}] contraction failed (lo={fiv_to_dec_floor(contraction[0], 6)})")
    req(separation[0] > 0, f"regimes[{idx}] separation failed (lo={fiv_to_dec_floor(separation[0], 6)})")
    return contraction[0], separation[0], t_lo, t_hi, sf


def verify_cert_dict(cert):
    req(isinstance(cert, dict), "Certificate root must be object")
    req(cert.get("schema_version") == "c7b_gamma_quarter_ub_v1", "Unexpected schema_version")
    req(cert.get("constant_id") == "7b", "Unexpected constant_id")
    req(cert.get("side") == "upper_bound", "Unexpected side")

    # 1. Verify lattice R_cut = 8 table against BOTH hardcoded SHA-256 pin AND fresh Z^2 enumeration!
    lat_raw = cert.get("lattice_r2_rcut8")
    req(isinstance(lat_raw, list) and len(lat_raw) == 196, "lattice_r2_rcut8 must have length 196")
    lat_r2 = [parse_exact_int(v, f"lattice_r2_rcut8[{i}]") for i, v in enumerate(lat_raw)]
    expected_r2 = sorted(
        i * i + j * j
        for i in range(-8, 9)
        for j in range(-8, 9)
        if 1 <= i * i + j * j <= 64
    )
    req(lat_r2 == expected_r2, "lattice_r2_rcut8 does not match Z^2 ball of radius 8")
    lat_canon = "Z2_RCUT8_V1:" + ",".join(str(x) for x in lat_r2) + "\n"
    lat_sha = hashlib.sha256(lat_canon.encode("ascii")).hexdigest()
    req(lat_sha == PIN_Z2_RCUT8_SHA256, f"lattice SHA-256 pin mismatch: {lat_sha}")

    prov = cert.get("provenance")
    req(isinstance(prov, dict), "provenance must be object")
    req(prov.get("lattice_rcut8_pin_sha256") == PIN_Z2_RCUT8_SHA256, "provenance lattice pin mismatch")
    req(parse_exact_bool(prov.get("unconditional"), "provenance.unconditional") is True, "unconditional must be true")

    # 2. Verify Basu constants
    consts = cert.get("constants")
    req(isinstance(consts, dict), "constants must be object")
    H0_int = parse_exact_int(consts.get("H0"), "constants.H0")
    rs_const = parse_exact_rat(consts.get("rosser_schoenfeld_const"), "constants.rosser_schoenfeld_const")
    beta_q = parse_exact_rat(consts.get("dirichlet_beta"), "constants.dirichlet_beta")
    diaz_f = parse_exact_rat(consts.get("diaz_f"), "constants.diaz_f")
    chart_c = parse_exact_int(consts.get("chart_c"), "constants.chart_c")
    r_cut = parse_exact_int(consts.get("lattice_R_cut"), "constants.lattice_R_cut")
    cover_q = parse_exact_rat(consts.get("lattice_cover"), "constants.lattice_cover")

    req(H0_int == 1000000, "constants.H0 must equal 1000000")
    req(rs_const == Fraction(103883, 100000), "rosser_schoenfeld_const must equal 103883/100000")
    req(beta_q == Fraction(999, 1000), "dirichlet_beta must equal 999/1000")
    req(diaz_f == Fraction(208, 625), "diaz_f must equal 208/625")
    req(chart_c == 4, "chart_c must equal 4")
    req(r_cut == 8, "lattice_R_cut must equal 8")
    req(cover_q == Fraction(9, 10), "lattice_cover must equal 9/10")
    req(cover_q * cover_q > Fraction(1, 2), "lattice_cover must exceed sqrt(2)/2")

    # 3. Parse conversion block
    conv = cert.get("conversion")
    req(isinstance(conv, dict), "conversion must be object")
    D = parse_int_str(conv.get("D"), "conversion.D")
    K = parse_int_str(conv.get("K"), "conversion.K")
    U = parse_int_str(conv.get("U"), "conversion.U")
    m = parse_int_str(conv.get("m"), "conversion.m")
    claimed_J = parse_int_str(conv.get("claimed_mu_ub"), "conversion.claimed_mu_ub")
    req(D > 0 and K > 0 and U > 0 and m > 0 and claimed_J > 0, "conversion params must be positive")

    # 4. Precompute exact lattice prefix sums
    cut_cnt, L0_iv, S1_0_iv, S2_0_iv = compute_lattice_base(lat_r2)

    # 5. Verify contiguous regimes covering ALL 1 <= d <= D
    regimes = cert.get("regimes")
    req(isinstance(regimes, list) and 1 <= len(regimes) <= 32, "regimes must be list of length 1..32")
    expected_d_lo = 1
    regime_summaries = []
    for idx, reg in enumerate(regimes):
        req(isinstance(reg, dict), f"regimes[{idx}] must be object")
        d_lo = parse_int_str(reg.get("d_lo"), f"regimes[{idx}].d_lo")
        d_hi = parse_int_str(reg.get("d_hi"), f"regimes[{idx}].d_hi")
        req(d_lo == expected_d_lo, f"regimes[{idx}] degree gap/overlap: expected d_lo={expected_d_lo}, got {d_lo}")
        req(d_lo <= d_hi, f"regimes[{idx}] d_lo > d_hi")
        con_lo, sep_lo, t_lo, t_hi, sf = verify_regime(
            reg, idx, H0_int, rs_const, cover_q, cut_cnt, L0_iv, S1_0_iv, S2_0_iv
        )
        t_req_lo = isqrt_ceil(d_lo)
        if t_req_lo < 48:
            t_req_lo = 48
        t_req_hi = isqrt_ceil(d_hi)
        if t_req_hi < 48:
            t_req_hi = 48
        req(t_lo <= t_req_lo, f"regimes[{idx}] t_lo={t_lo} does not cover scale(d_lo)={t_req_lo}")
        req(t_hi >= t_req_hi, f"regimes[{idx}] t_hi={t_hi} does not cover scale(d_hi)={t_req_hi}")

        # Verify exact K bound over ALL d in [d_lo, d_hi]:
        #   - for d <= 48^2: t = 48 => t^3 / d <= 48^3
        #   - for d > 48^2: t = ceil(sqrt(d)) >= 49 => (t-1)^2 < d and t^3 < (t+3)(t-1)^2 => t^3/d < t_hi + 3
        if d_lo <= 48 * 48:
            req(sf * (48 ** 3) <= K, f"regimes[{idx}] small-d budget sf*48^3 exceeds K")
        if d_hi > 48 * 48:
            req(sf * (t_hi + 3) <= K, f"regimes[{idx}] large-d budget sf*(t_hi+3) exceeds K")

        regime_summaries.append((idx + 1, d_lo, d_hi, con_lo, sep_lo))
        expected_d_lo = d_hi + 1

    req(expected_d_lo == D + 1, f"regimes do not terminate at D={D} (ended at {expected_d_lo - 1})")

    # 6. Verify Basu concrete_conversion (beta = 999/1000, f = 208/625, c = 4, hm: m >= 10^9, hd: D + 1 <= 2^40)
    req(m >= 1000000000, f"conversion m={m} violates Basu concrete_conversion bound m >= 10^9")
    req(D + 1 <= (1 << 40), f"conversion D={D} violates Basu concrete_conversion bound D + 1 <= 2^40")
    req(H0_int * (U - K) >= 10 * K + 100, "conversion U violates Basu beta=999/1000 lower bound")
    J_exact = U * D + chart_c * K * m + 1
    req(diaz_f.numerator * D * m > diaz_f.denominator * J_exact, "conversion m violates Diaz threshold 208*D*m > 625*J")
    req(claimed_J >= J_exact, f"claimed_mu_ub={claimed_J} < certified J={J_exact}")
    req(claimed_J < LIVE_SOTA, f"claimed_mu_ub={claimed_J} does not strictly beat live SOTA {LIVE_SOTA}")

    return {
        "D": D,
        "K": K,
        "U": U,
        "m": m,
        "J_exact": J_exact,
        "claimed_J": claimed_J,
        "margin_vs_sota": LIVE_SOTA - claimed_J,
        "regimes": regime_summaries,
    }


# ---------------------------------------------------------------------------
# 17 Built-In Adversarial Negative Controls
# ---------------------------------------------------------------------------
def run_builtin_negative_controls(valid_cert, raw_valid_text):
    def expect_reject_json(name, bad_text):
        try:
            obj = parse_strict_json(bad_text)
            verify_cert_dict(obj)
        except CertRejectError:
            return
        raise RuntimeError(f"NC {name} FAILED: hostile input was accepted!")

    def expect_reject_dict(name, mutator):
        bad = copy.deepcopy(valid_cert)
        mutator(bad)
        try:
            verify_cert_dict(bad)
        except CertRejectError:
            return
        raise RuntimeError(f"NC {name} FAILED: mutated certificate was accepted!")

    expect_reject_json("NC01_dup_key_top", '{"constant_id":"7b","constant_id":"7b"}')
    expect_reject_json("NC02_dup_key_nested", '{"a":{"K":"1","K":"2"}}')
    expect_reject_json("NC03_json_float", '{"x": 1.5}')
    expect_reject_json("NC04_json_sci", '{"x": 1e5}')
    expect_reject_json("NC05_json_nan", '{"x": NaN}')
    expect_reject_json("NC06_lone_surrogate", '{"x": "\\uD800"}')

    expect_reject_dict("NC07_non_ascii_digit", lambda c: c["conversion"].__setitem__("claimed_mu_ub", "\u066123"))
    expect_reject_dict("NC08_raw_int_str_field", lambda c: c["conversion"].__setitem__("D", 39550000000))
    expect_reject_dict("NC09_bigint_overflow", lambda c: c["conversion"].__setitem__("D", str(1 << 520)))
    expect_reject_dict("NC10_lattice_pin_tamper", lambda c: c["lattice_r2_rcut8"].__setitem__(0, 2))
    expect_reject_dict("NC11_regime_gap", lambda c: c["regimes"][1].__setitem__("d_lo", "4000002"))
    expect_reject_dict("NC12_regime_t_hi_short", lambda c: c["regimes"][2].__setitem__("t_hi", 198871))
    expect_reject_dict("NC13_slope_too_tight", lambda c: c["regimes"][2].__setitem__("slope_factor", 12400))
    expect_reject_dict("NC14_contraction_fail", lambda c: c["regimes"][2].__setitem__("l10", 15))
    expect_reject_dict("NC15_bad_K_budget", lambda c: c["conversion"].__setitem__("K", str(int(c["conversion"]["K"]) - 1)))
    expect_reject_dict("NC16_bad_diaz_m", lambda c: c["conversion"].__setitem__("m", str(int(c["conversion"]["m"]) - 1)))
    expect_reject_dict("NC17_live_sota_equal", lambda c: c["conversion"].__setitem__("claimed_mu_ub", str(LIVE_SOTA)))
    return 17


def main(argv):
    skip_nc = False
    paths = []
    for arg in argv[1:]:
        if arg == "--skip-nc":
            skip_nc = True
        else:
            paths.append(arg)
    if len(paths) == 0:
        cert_path = Path(__file__).resolve().parent / "c7b_ub_cert.json"
    elif len(paths) == 1:
        cert_path = Path(paths[0])
    else:
        print("REJECTED: Usage: verify_c7b_ub_independent.py [--skip-nc] [cert.json]")
        return 1

    try:
        raw_bytes = cert_path.read_bytes()
        cert_sha = hashlib.sha256(raw_bytes).hexdigest()
        raw_text = raw_bytes.decode("utf-8")
        cert = parse_strict_json(raw_text)
        res = verify_cert_dict(cert)
        nc_count = 0 if skip_nc else run_builtin_negative_controls(cert, raw_text)
    except CertRejectError as exc:
        print(f"REJECTED: {exc}")
        return 1
    except Exception as exc:
        print(f"REJECTED: {type(exc).__name__}: {exc}")
        return 1

    print("CONSTANT=C_7b_UB")
    print(f"CERT_SHA256={cert_sha}")
    print(f"LATTICE_PIN_SHA256={PIN_Z2_RCUT8_SHA256}")
    print(f"D={res['D']}")
    print(f"K={res['K']}")
    print(f"U={res['U']}")
    print(f"M={res['m']}")
    for r_id, d_lo, d_hi, con_lo, sep_lo in res["regimes"]:
        print(
            f"REGIME_{r_id}=[{d_lo},{d_hi}] CON_LO={fiv_to_dec_floor(con_lo, 6)} "
            f"SEP_LO={fiv_to_dec_floor(sep_lo, 6)}"
        )
    print(f"CLAIMED_UB={res['claimed_J']}")
    print(f"LIVE_SOTA={LIVE_SOTA}")
    print(f"REDUCTION={res['margin_vs_sota']}")
    print(f"BUILTIN_NCS_REJECTED={nc_count}/17")
    print("VERIFIED: C_7b_UB PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
