"""
Wave-18 Hostile Referee #10B — Zero-Shared-Code Independent Verifier for WR-2:
C_97a (Reciprocal Fourier extremal constant 1 / C^+(4)) Upper Bound
  < 851051119654438985519329 / 10^24.

Checks ONLY c97a_ub_D294_cert.json from scratch (zero floats, zero asserts):
  - Strict JSON schema (no floats, no duplicate keys)
  - Exact rational Fourier transform Q(sigma) via differentiation recursion
      q_0 = 1, q_{k+1}(s) = (k + 1/2 - s) q_k(s) + s q_k'(s)
    plus independent moment cross-checks on Q(0) and Q'(0)
  - Exact rational antiderivative ODE checks:
      R_p(u) + 2 u R_p'(u) - 2 c u R_p(u) + alpha_p == p(u)  (with alpha_p == Q(0))
      R_Q(s) + 2 s R_Q'(s) - 2 s R_Q(s)   + alpha_Q == Q(s)  (with alpha_Q == 1)
  - 100% Exact Root Isolation & Count Proof (zero missing roots on (0, inf) and (sigma_1, inf)):
      * Exact integer shifted-Taylor tail check at Y_tail_p and Y_tail_q (all coeffs same sign -> 0 roots)
      * Exact binary Vincent-Collins-Akritas (Descartes / Mobius) counting ALL real roots with
        multiplicity in (0, Y_tail_p) for p and (S0, Y_tail_q) for Q -> exact count 147 and 147!
      * Exact sign-change certification at all 147 disjoint brackets for p and all 147 for Q,
        plus S0 < pi^2/c < gamma_1^lo and Q(S0) > 0 -> pigeonhole proves exact 1 simple root
        per bracket and ZERO other roots!
  - Rigorous bracket tightening (verified opposite signs in 2400-bit outward IV inside each bracket)
    + 2400-bit outward dyadic interval evaluation of ||G||_1 and int_{|t|>1} (Ghat)_+,
    certifying J > claimed_J_lb and 1/J < 851051119654438985519329/10^24 < live [Abd2026c]!
"""

import sys
from fractions import Fraction
from math import gcd
from pathlib import Path

from ref10b_iv import (
    IV,
    VerificationError,
    iv_erfc,
    iv_exp,
    iv_pi,
    load_strict_json,
    parse_exact_frac,
    require,
)


def _lcm(a: int, b: int) -> int:
    return a // gcd(a, b) * b


def _frac_poly_to_int_poly(coeffs: list[Fraction]) -> list[int]:
    den = 1
    for c in coeffs:
        den = _lcm(den, c.denominator)
    ints = [c.numerator * (den // c.denominator) for c in coeffs]
    g = 0
    for v in ints:
        if v != 0:
            g = gcd(g, abs(v))
    if g > 1:
        ints = [v // g for v in ints]
    return ints


def _strip_pow2_gcd(poly: list[int]) -> list[int]:
    """Divide out the largest common power of 2 from nonzero coefficients (preserves roots exactly)."""
    min_tz = None
    for c in poly:
        if c != 0:
            tz = (c & -c).bit_length() - 1
            if min_tz is None or tz < min_tz:
                min_tz = tz
                if min_tz == 0:
                    return poly
    if min_tz and min_tz > 0:
        return [c >> min_tz for c in poly]
    return poly


def _taylor_shift_1(poly: list[int]) -> list[int]:
    """Compute coefficients of poly(x + 1) in exact integer arithmetic (Horner synthetic shift)."""
    d = len(poly) - 1
    a = list(poly)
    for k in range(d):
        for i in range(d - 1, k - 1, -1):
            a[i] += a[i + 1]
    return a


def _taylor_shift_int(poly: list[int], shift: int) -> list[int]:
    """Compute coefficients of poly(x + shift) in exact integer arithmetic."""
    d = len(poly) - 1
    a = list(poly)
    for k in range(d):
        for i in range(d - 1, k - 1, -1):
            a[i] += shift * a[i + 1]
    return a


def _sign_variations(poly: list[int]) -> int:
    var = 0
    prev = 0
    for c in poly:
        if c == 0:
            continue
        sgn = 1 if c > 0 else -1
        if prev != 0 and sgn != prev:
            var += 1
        prev = sgn
    return var


def _vca_count_open_01(poly: list[int]) -> int:
    """
    Exact count of real roots (with multiplicity) of integer polynomial poly(t) on open interval (0, 1)
    via Vincent-Collins-Akritas (Descartes rule of signs on (1+x)^D poly(1/(1+x))).
    """
    # Trim leading/trailing zeros
    while len(poly) > 1 and poly[-1] == 0:
        poly = poly[:-1]
    if len(poly) <= 1:
        return 0
    # Factor out any roots at t = 0 (outside open (0, 1))
    tz = 0
    while tz < len(poly) and poly[tz] == 0:
        tz += 1
    if tz > 0:
        poly = poly[tz:]
    if len(poly) <= 1:
        return 0

    stack = [_strip_pow2_gcd(poly)]
    total_roots = 0
    nodes = 0
    while stack:
        nodes += 1
        require(nodes <= 100000, "VCA node budget exceeded (possible repeated root?)")
        cur = stack.pop()
        d = len(cur) - 1
        if d <= 0:
            continue
        # H(x) = cur_rev(1 + x)
        rev = cur[::-1]
        h_poly = _taylor_shift_1(rev)
        v = _sign_variations(h_poly)
        if v == 0:
            continue
        if v == 1:
            total_roots += 1
            continue
        # Bisect (0, 1) into (0, 1/2), midpoint 1/2, and (1/2, 1):
        # F_L(t) = 2^d cur(t / 2) => coeff k is cur[k] << (d - k)
        f_left = [cur[k] << (d - k) for k in range(d + 1)]
        f_right = _taylor_shift_1(f_left)
        # Check midpoint t = 1/2: root iff f_right[0] == 0
        while len(f_right) > 1 and f_right[0] == 0:
            total_roots += 1
            f_right = f_right[1:]
        stack.append(_strip_pow2_gcd(f_right))
        stack.append(_strip_pow2_gcd(f_left))
    return total_roots


def _vca_count_open_small(int_poly: list[int], a_num: int, a_den: int, b_num: int, b_den: int) -> int:
    """Exact VCA root count on a narrow interval (a, b) with reduced rational endpoints."""
    g1 = gcd(abs(a_num), a_den)
    a_num //= g1
    a_den //= g1
    g2 = gcd(abs(b_num), b_den)
    b_num //= g2
    b_den //= g2
    require(a_num * b_den < b_num * a_den, "VCA requires a < b")
    deg = len(int_poly) - 1
    D_ab = a_den * b_den
    A = a_num * b_den
    W = b_num * a_den - a_num * b_den
    if D_ab == 1:
        p_sc = list(int_poly)
    else:
        p_sc = [0] * (deg + 1)
        dpow = 1
        for k in range(deg, -1, -1):
            p_sc[k] = int_poly[k] * dpow
            dpow *= D_ab
    p_sh = _taylor_shift_int(p_sc, A) if A != 0 else p_sc
    if W != 1:
        wpow = 1
        for k in range(deg + 1):
            p_sh[k] *= wpow
            wpow *= W
    return _vca_count_open_01(p_sh)


def _vca_count_open_ab(int_poly: list[int], a_num: int, a_den: int, b_int: int) -> tuple[int, list[int]]:
    """
    Exact count of ALL real roots (with multiplicity) of int_poly(x) on (a_num/a_den, b_int)
    using exact integer unit-slab stepping: avoids W^D coefficient blowup!
    Also returns exact shifted polynomial int_poly(b_int + w) at the right endpoint.
    """
    g = gcd(abs(a_num), a_den)
    a_num //= g
    a_den //= g
    require(a_num < b_int * a_den, "VCA requires a < b_int")
    total = 0
    if a_num % a_den == 0:
        m_start = a_num // a_den
        cur = _taylor_shift_int(int_poly, m_start) if m_start != 0 else list(int_poly)
    else:
        m_start = (a_num // a_den) + 1
        if m_start >= b_int:
            total = _vca_count_open_small(int_poly, a_num, a_den, b_int, 1)
            return total, _taylor_shift_int(int_poly, b_int)
        total += _vca_count_open_small(int_poly, a_num, a_den, m_start, 1)
        cur = _taylor_shift_int(int_poly, m_start)
        # Count any roots at the interior integer m_start
        tz = 0
        while tz < len(cur) and cur[tz] == 0:
            tz += 1
        total += tz

    for m in range(m_start, b_int):
        total += _vca_count_open_01(cur)
        cur = _taylor_shift_1(cur)
        if m + 1 < b_int:
            tz = 0
            while tz < len(cur) and cur[tz] == 0:
                tz += 1
            total += tz
    return total, cur


def _horner_iv(coeffs_iv: list[IV], x_iv: IV) -> IV:
    if x_iv.lo == x_iv.hi and x_iv.lo >= 0:
        return _horner_pt_pos(coeffs_iv, x_iv.lo, x_iv.prec)
    acc = coeffs_iv[-1]
    for k in range(len(coeffs_iv) - 2, -1, -1):
        acc = acc * x_iv + coeffs_iv[k]
    return acc


def _horner_pt_pos(coeffs_iv: list[IV], x_int: int, prec: int) -> IV:
    """Fast exact outward-rounded Horner at a nonnegative dyadic point x_int / 2^prec."""
    require(x_int >= 0, "_horner_pt_pos requires x_int >= 0")
    lo = coeffs_iv[-1].lo
    hi = coeffs_iv[-1].hi
    for k in range(len(coeffs_iv) - 2, -1, -1):
        ck = coeffs_iv[k]
        lo = ((lo * x_int) >> prec) + ck.lo
        hi = -((-(hi * x_int)) >> prec) + ck.hi
    return IV(lo, hi, prec)


def _horner_approx_int(coeffs_mid: list[int], x_int: int, prec: int) -> int:
    """Untrusted fast fixed-point Horner used ONLY to locate a candidate sub-bracket (verified below by outward IV)."""
    acc = coeffs_mid[-1]
    for k in range(len(coeffs_mid) - 2, -1, -1):
        acc = ((acc * x_int) >> prec) + coeffs_mid[k]
    return acc


def _refine_bracket_iv(
    coeffs_iv: list[IV],
    coeffs_mid: list[int],
    lo_f: Fraction,
    hi_f: Fraction,
    expected_lo_sign: int,
    prec: int,
    target_bits: int = 2500,
) -> IV:
    """
    1. Certify exact opposite signs at [lo_f, hi_f] using outward IV.
    2. Use untrusted fixed-point secant to propose a narrow sub-bracket [c1, c2] inside [lo_f, hi_f]
       of width <= 2^(-target_bits).
    3. Rigorously CERTIFY lo_f <= c1/2^prec < c2/2^prec <= hi_f and strict opposite signs of
       _horner_pt_pos(coeffs_iv, c1) and _horner_pt_pos(coeffs_iv, c2) in outward IV!
    """
    a_iv = IV.from_frac(lo_f, prec)
    b_iv = IV.from_frac(hi_f, prec)
    fa = _horner_iv(coeffs_iv, a_iv)
    fb = _horner_iv(coeffs_iv, b_iv)
    if expected_lo_sign > 0:
        require(fa.gt_zero() and fb.lt_zero(), "Bracket sign check (+ -> -) FAILED")
    else:
        require(fa.lt_zero() and fb.gt_zero(), "Bracket sign check (- -> +) FAILED")

    a_lo_lim = a_iv.hi  # >= lo_f
    b_hi_lim = b_iv.lo  # <= hi_f
    require(a_lo_lim < b_hi_lim, "Bracket too narrow for working precision")

    # Untrusted fast secant in fixed-point int to find root estimate to ~2600 bits
    x0 = a_lo_lim
    x1 = b_hi_lim
    f0 = _horner_approx_int(coeffs_mid, x0, prec)
    f1 = _horner_approx_int(coeffs_mid, x1, prec)
    for _ in range(18):
        if abs(x1 - x0) <= (1 << (prec - target_bits - 64)):
            break
        den = f1 - f0
        if den == 0:
            break
        x2 = x1 - (f1 * (x1 - x0)) // den
        if x2 < a_lo_lim or x2 > b_hi_lim:
            x2 = (x0 + x1) >> 1
        f2 = _horner_approx_int(coeffs_mid, x2, prec)
        x0, f0 = x1, f1
        x1, f1 = x2, f2

    # Propose certified sub-bracket [c1, c2] strictly inside [a_lo_lim, b_hi_lim]
    half_w = 1 << (prec - target_bits - 1)
    c1 = max(a_lo_lim, x1 - half_w)
    c2 = min(b_hi_lim, x1 + half_w)
    if c1 < c2:
        fc1 = _horner_pt_pos(coeffs_iv, c1, prec)
        fc2 = _horner_pt_pos(coeffs_iv, c2, prec)
        ok1 = fc1.gt_zero() if expected_lo_sign > 0 else fc1.lt_zero()
        ok2 = fc2.lt_zero() if expected_lo_sign > 0 else fc2.gt_zero()
        if ok1 and ok2:
            return IV(c1, c2, prec)

    # Certified fallback: outward-IV bisection from [a_lo_lim, b_hi_lim]
    a_int, b_int = a_lo_lim, b_hi_lim
    max_width = 1 << (prec - target_bits)
    for _ in range(3000):
        if b_int - a_int <= max_width:
            break
        mid = (a_int + b_int) >> 1
        if mid == a_int or mid == b_int:
            break
        fm = _horner_pt_pos(coeffs_iv, mid, prec)
        if expected_lo_sign > 0:
            if fm.gt_zero():
                a_int = mid
            elif fm.lt_zero():
                b_int = mid
            else:
                break
        else:
            if fm.lt_zero():
                a_int = mid
            elif fm.gt_zero():
                b_int = mid
            else:
                break
    fa_chk = _horner_pt_pos(coeffs_iv, a_int, prec)
    fb_chk = _horner_pt_pos(coeffs_iv, b_int, prec)
    if expected_lo_sign > 0:
        require(fa_chk.gt_zero() and fb_chk.lt_zero(), "Final tightened bracket sign check FAILED")
    else:
        require(fa_chk.lt_zero() and fb_chk.gt_zero(), "Final tightened bracket sign check FAILED")
    return IV(a_int, b_int, prec)


def verify_c97a_ub(cert_path: Path, prec: int = 4000) -> dict:
    data = load_strict_json(cert_path)
    require(isinstance(data, dict), "Top-level JSON must be object")
    require(data.get("constant_id") == "97a", "constant_id must be 97a")
    require(data.get("bound_type") == "upper", "bound_type must be upper")

    D = data["degree_D"]
    Mx = data["Mx"]
    Mt = data["Mt"]
    c = Fraction(int(data["c_num"]), int(data["c_den"]))
    Y_tail_p = data["Y_tail_p"]
    Y_tail_q = data["Y_tail_q"]
    S0 = Fraction(int(data["S0_sigma_lower_num"]), int(data["S0_sigma_lower_den"]))
    claimed_ub = parse_exact_frac(data["claimed_upper_bound_rational"], "claimed_upper_bound_rational")
    claimed_J_lb = parse_exact_frac(data["claimed_J_lower_bound_rational"], "claimed_J_lower_bound_rational")

    require(isinstance(D, int) and D >= 2 and D % 2 == 0, "degree_D must be positive even int")
    require(Mx == 147 and Mt == 147, f"Expected Mx=Mt=147, got {Mx}, {Mt}")
    require(c > 0, "c must be > 0")
    require(isinstance(Y_tail_p, int) and Y_tail_p > 0, "Y_tail_p must be positive int")
    require(isinstance(Y_tail_q, int) and Y_tail_q > 0, "Y_tail_q must be positive int")
    require(claimed_ub < Fraction(85105111965443898551934756, 10 ** 26),
            "claimed_ub does not strictly beat live [Abd2026c]")

    p_raw = data["p_coeffs_rational"]
    require(isinstance(p_raw, list) and len(p_raw) == D + 1, "p_coeffs_rational length != D + 1")
    p_coeffs = [parse_exact_frac(x, f"p[{k}]") for k, x in enumerate(p_raw)]
    require(p_coeffs[0] == Fraction(1, 1), "p(0) must equal 1")
    require(p_coeffs[D] != 0, "Leading coefficient p[D] must be nonzero")

    u_br_raw = data["u_root_brackets"]
    s_br_raw = data["sigma_root_brackets"]
    require(isinstance(u_br_raw, list) and len(u_br_raw) == Mx, "u_root_brackets len != Mx")
    require(isinstance(s_br_raw, list) and len(s_br_raw) == Mt, "sigma_root_brackets len != Mt")
    u_brackets = [
        (parse_exact_frac(pair[0], f"u_lo[{k}]"), parse_exact_frac(pair[1], f"u_hi[{k}]"))
        for k, pair in enumerate(u_br_raw)
    ]
    s_brackets = [
        (parse_exact_frac(pair[0], f"s_lo[{k}]"), parse_exact_frac(pair[1], f"s_hi[{k}]"))
        for k, pair in enumerate(s_br_raw)
    ]

    # Verify strict bracket ordering & containment
    prev = Fraction(0, 1)
    for k, (lo, hi) in enumerate(u_brackets):
        require(prev < lo < hi, f"u_brackets ordering failed at k={k}")
        prev = hi
    require(prev < Y_tail_p, "Last u_bracket >= Y_tail_p")

    # Verify S0 < sigma_1 = pi^2 / c < s_brackets[0][0] in outward IV!
    pi_iv = iv_pi(prec)
    c_iv = IV.from_frac(c, prec)
    sigma1_iv = pi_iv.sqr() / c_iv
    require(sigma1_iv.gt_frac(S0), "sigma_1 = pi^2/c not strictly > S0")
    require(sigma1_iv.lt_frac(s_brackets[0][0]), "sigma_1 = pi^2/c not strictly < first sigma root bracket")
    prev = S0
    for k, (lo, hi) in enumerate(s_brackets):
        require(prev < lo < hi, f"sigma_brackets ordering failed at k={k}")
        prev = hi
    require(prev < Y_tail_q, "Last sigma_bracket >= Y_tail_q")

    # =========================================================================
    # 1. Exact rational Fourier transform Q(sigma) via differentiation recursion
    # =========================================================================
    # q_0(s) = 1; q_{k+1}(s) = (k + 1/2 - s) q_k(s) + s q_k'(s)
    # Q(s) = sum_{k=0}^D (p_k / c^k) q_k(s)
    q_basis = [Fraction(1, 1)]
    Q_coeffs = [Fraction(0, 1)] * (D + 1)
    inv_c = Fraction(1, 1) / c
    inv_c_pow = Fraction(1, 1)
    for k in range(D + 1):
        scale = p_coeffs[k] * inv_c_pow
        for j, qkj in enumerate(q_basis):
            Q_coeffs[j] += scale * qkj
        if k < D:
            # q_{k+1}[j] = (k + 1/2 + j) * q_k[j] - q_k[j-1]
            nxt = [Fraction(0, 1)] * (k + 2)
            for j in range(k + 1):
                nxt[j] += (Fraction(2 * k + 1, 2) + j) * q_basis[j]
                nxt[j + 1] -= q_basis[j]
            q_basis = nxt
            inv_c_pow *= inv_c

    # Independent cross-check on Q(0) and Q'(0) using exact double-factorial moments!
    q0_chk = Fraction(0, 1)
    qp0_chk = Fraction(0, 1)
    dfact = Fraction(1, 1)  # (2k-1)!! / (2c)^k
    for k in range(D + 1):
        q0_chk += p_coeffs[k] * dfact
        qp0_chk += p_coeffs[k] * (-2 * k) * dfact
        dfact = dfact * Fraction(2 * k + 1, 2) * inv_c
    require(Q_coeffs[0] == q0_chk, "Q(0) moment cross-check FAILED")
    require(Q_coeffs[1] == qp0_chk, "Q'(0) moment cross-check FAILED")

    # =========================================================================
    # 2. Exact rational antiderivative ODE checks
    # =========================================================================
    # R_p(u) + 2 u R_p'(u) - 2 c u R_p(u) + alpha_p == p(u)
    Rp = [Fraction(0, 1)] * D
    for k in range(D, 0, -1):
        rk = Rp[k] if k < D else Fraction(0, 1)
        Rp[k - 1] = ((2 * k + 1) * rk - p_coeffs[k]) / (2 * c)
    alpha_p = p_coeffs[0] - Rp[0]
    # Verify ODE identically at every degree 0..D AND alpha_p == Q(0)!
    for k in range(D + 1):
        lhs = (alpha_p if k == 0 else Fraction(0, 1))
        if k < D:
            lhs += (2 * k + 1) * Rp[k]
        if k >= 1:
            lhs -= 2 * c * Rp[k - 1]
        require(lhs == p_coeffs[k], f"Antiderivative ODE for p failed at degree {k}")
    require(alpha_p == Q_coeffs[0], "alpha_p != Q(0) (int G != Ghat(0))")

    # R_Q(s) + 2 s R_Q'(s) - 2 s R_Q(s) + alpha_Q == Q(s)
    RQ = [Fraction(0, 1)] * D
    for k in range(D, 0, -1):
        rk = RQ[k] if k < D else Fraction(0, 1)
        RQ[k - 1] = ((2 * k + 1) * rk - Q_coeffs[k]) / 2
    alpha_Q = Q_coeffs[0] - RQ[0]
    for k in range(D + 1):
        lhs = (alpha_Q if k == 0 else Fraction(0, 1))
        if k < D:
            lhs += (2 * k + 1) * RQ[k]
        if k >= 1:
            lhs -= 2 * RQ[k - 1]
        require(lhs == Q_coeffs[k], f"Antiderivative ODE for Q failed at degree {k}")
    require(alpha_Q == Fraction(1, 1), "alpha_Q != 1 (Fourier inversion int Ghat != G(0)=1)")

    # =========================================================================
    # 3. Fast Sign-Change & Zero-Free Tail Pre-Checks, then Exact Integer VCA
    # =========================================================================
    p_iv_coeffs = [IV.from_frac(cf, prec) for cf in p_coeffs]
    Q_iv_coeffs = [IV.from_frac(cf, prec) for cf in Q_coeffs]
    p_mid_coeffs = [(cf.lo + cf.hi) >> 1 for cf in p_iv_coeffs]
    Q_mid_coeffs = [(cf.lo + cf.hi) >> 1 for cf in Q_iv_coeffs]
    Rp_iv_coeffs = [IV.from_frac(cf, prec) for cf in Rp]
    RQ_iv_coeffs = [IV.from_frac(cf, prec) for cf in RQ]

    # Verify Q(S0) > 0 (since no roots in [S0, gamma_1^lo] and sigma_1 in (S0, gamma_1^lo), Q(sigma_1) > 0!)
    q_s0_iv = _horner_iv(Q_iv_coeffs, IV.from_frac(S0, prec))
    require(q_s0_iv.gt_zero(), "Q(S0) is not strictly positive")

    # Tighten & verify all 147 root brackets of p and Q BEFORE running VCA (catches bad brackets fast!)
    u_tight = []
    for k, (lo, hi) in enumerate(u_brackets):
        exp_sgn = 1 if (k % 2 == 0) else -1
        u_tight.append(_refine_bracket_iv(p_iv_coeffs, p_mid_coeffs, lo, hi, exp_sgn, prec, target_bits=1850))

    s_tight = []
    for k, (lo, hi) in enumerate(s_brackets):
        exp_sgn = 1 if (k % 2 == 0) else -1
        s_tight.append(_refine_bracket_iv(Q_iv_coeffs, Q_mid_coeffs, lo, hi, exp_sgn, prec, target_bits=1850))

    P_int = _frac_poly_to_int_poly(p_coeffs)
    Q_int = _frac_poly_to_int_poly(Q_coeffs)

    # Exact shifted-Taylor zero-free tails first (fast check), then full unit-slab VCA!
    P_tail_direct = _taylor_shift_int(P_int, Y_tail_p)
    require(all(cf < 0 for cf in P_tail_direct), "P(Y_tail_p + w) coefficients not all strictly negative!")
    Q_tail_direct = _taylor_shift_int(Q_int, Y_tail_q)
    require(all(cf < 0 for cf in Q_tail_direct), "Q(Y_tail_q + w) coefficients not all strictly negative!")

    vca_p_count, P_tail = _vca_count_open_ab(P_int, 0, 1, Y_tail_p)
    require(P_tail == P_tail_direct, "Unit-slab P_tail consistency mismatch")
    require(vca_p_count == Mx, f"VCA root count for p on (0, {Y_tail_p}) = {vca_p_count} != {Mx}")

    vca_q_count, Q_tail = _vca_count_open_ab(Q_int, S0.numerator, S0.denominator, Y_tail_q)
    require(Q_tail == Q_tail_direct, "Unit-slab Q_tail consistency mismatch")
    require(vca_q_count == Mt, f"VCA root count for Q on ({S0}, {Y_tail_q}) = {vca_q_count} != {Mt}")

    # =========================================================================
    # 4. 3200-bit Outward Integral Enclosure
    # =========================================================================

    # Compute ||G||_1 = 2 * [ T_G(0) + 2 * sum_{k=1}^{147} (-1)^k T_G(sqrt(u_k)) ]
    # where T_G(x) = (sqrt(pi)/(2 sqrt(c))) * alpha_p * erfc(sqrt(c)*x) - x * R_p(x^2) * exp(-c * x^2)
    sqrt_pi = pi_iv.sqrt()
    sqrt_c = c_iv.sqrt()
    pref_G = (sqrt_pi / sqrt_c.mul_int(2)) * IV.from_frac(alpha_p, prec)
    erfc_prec = 224  # ~67 decimal digits on erfc (44 digits tighter than 1e-23 margin!)

    def erfc_lip_iv(arg_iv: IV) -> IV:
        """
        Rigorous outward erfc on a narrow interval [a, b] using a SINGLE point evaluation at a_low
        plus the global Lipschitz bound |d/ds erfc(s)| = (2/sqrt(pi)) e^{-s^2} < 2:
          erfc(b) >= erfc(a_low) - 2*(b_high - a_low),  erfc(a) <= erfc(a_low).
        """
        r_iv = arg_iv.rescale(erfc_prec)
        e_lo_pt = iv_erfc(IV(r_iv.lo, r_iv.lo, erfc_prec))
        delta = r_iv.hi - r_iv.lo
        lo_bound = max(0, e_lo_pt.lo - 2 * delta)
        return IV(lo_bound, e_lo_pt.hi, erfc_prec).rescale(prec)

    def eval_TG(u_iv: IV) -> IV:
        x_iv = u_iv.sqrt()
        sc_x = sqrt_c * x_iv
        erfc_val = erfc_lip_iv(sc_x)
        poly_val = _horner_iv(Rp_iv_coeffs, u_iv)
        exp_val = iv_exp(-(c_iv * u_iv))
        return pref_G * erfc_val - x_iv * poly_val * exp_val

    TG_0 = pref_G  # since erfc(0) = 1 and x = 0
    alt_sum_G = IV.from_int(0, prec)
    for k, u_iv in enumerate(u_tight):
        tg = eval_TG(u_iv)
        if k % 2 == 0:
            alt_sum_G = alt_sum_G - tg
        else:
            alt_sum_G = alt_sum_G + tg
    norm_G_iv = (TG_0 + alt_sum_G.mul_int(2)).mul_int(2)
    require(norm_G_iv.gt_zero(), "||G||_1 enclosure not strictly positive")

    # Compute int_{|t|>1} (Ghat)_+ dt = 2 * [ T_Ghat(sqrt(sigma_1)) + sum_{k=1}^{147} (-1)^k T_Ghat(sqrt(gamma_k)) ]
    # where T_Ghat(s) = (1/2) * erfc(s) - (1/sqrt(pi)) * s * R_Q(s^2) * exp(-s^2)
    half_iv = IV.from_frac(Fraction(1, 2), prec)
    inv_sqrt_pi = IV.from_int(1, prec) / sqrt_pi

    def eval_TGhat(sig_iv: IV) -> IV:
        s_iv = sig_iv.sqrt()
        erfc_val = erfc_lip_iv(s_iv)
        poly_val = _horner_iv(RQ_iv_coeffs, sig_iv)
        exp_val = iv_exp(-sig_iv)
        return half_iv * erfc_val - inv_sqrt_pi * s_iv * poly_val * exp_val

    TGh_1 = eval_TGhat(sigma1_iv)
    alt_sum_Gh = IV.from_int(0, prec)
    for k, sig_iv in enumerate(s_tight):
        tgh = eval_TGhat(sig_iv)
        if k % 2 == 0:
            alt_sum_Gh = alt_sum_Gh - tgh
        else:
            alt_sum_Gh = alt_sum_Gh + tgh
    I_plus_iv = (TGh_1 + alt_sum_Gh).mul_int(2)
    require(I_plus_iv.gt_zero(), "int_{|t|>1} (Ghat)_+ not strictly positive")

    # Compute J = (1 - 4 * I_plus) / ||G||_1 and C_97a UB = 1 / J
    num_J_iv = IV.from_int(1, prec) - I_plus_iv.mul_int(4)
    require(num_J_iv.gt_zero(), "G(0) - 4 * I_plus <= 0")
    J_iv = num_J_iv / norm_G_iv
    C97_ub_iv = norm_G_iv / num_J_iv

    require(J_iv.gt_frac(claimed_J_lb), "Certified J lower bound <= claimed_J_lower_bound_rational")
    require(C97_ub_iv.lt_frac(claimed_ub), "Certified C_97a upper bound >= claimed_upper_bound_rational")

    return {
        "wr": "C_97a_UB",
        "status": "PASS",
        "degree_D": D,
        "c": str(c),
        "vca_roots_p": vca_p_count,
        "vca_roots_Q": vca_q_count,
        "claimed_ub": str(claimed_ub),
        "norm_G_30d": list(norm_G_iv.decimal_bounds(30)),
        "I_plus_30d": list(I_plus_iv.decimal_bounds(30)),
        "J_40d": list(J_iv.decimal_bounds(40)),
        "C97_ub_40d": list(C97_ub_iv.decimal_bounds(40)),
    }


if __name__ == "__main__":
    default_cert = (
        Path(__file__).resolve().parent.parent / "teorth_breaker_j" / "c97a_ub" / "c97a_ub_D294_cert.json"
    )
    target = Path(sys.argv[1]) if len(sys.argv) > 1 else default_cert
    print(verify_c97a_ub(target))
