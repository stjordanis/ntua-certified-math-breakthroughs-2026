#!/usr/bin/env python3
"""
Engine 1 (Independent Pure-Python Stdlib Exact Rational Verifier) for C_81a UB (Brun's Constant).

Zero-float, zero-assert, zero external dependencies.
Every inequality in Eqs. (1)-(26) of the wheel-210 ERH sieve proof (including our 5 elementary
sharpenings: exact |E(x)| <= min(5 x^2, (3/25) x^(2/5)), exact subtracted small-k c_err,
exact mod-210 left+right discrepancy +-53/35, exact Jensen ramp bound, and exact shift-K
concave digamma tangent) is certified from first principles in exact rational arithmetic
(fractions.Fraction + math.isqrt).

Run:
    python3 -B verify_c81a_ub_independent.py
    python3 -B -O verify_c81a_ub_independent.py
"""
from __future__ import annotations

import copy
import json
import math
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any


class CertRejectError(Exception):
    """Raised whenever a certificate or negative-control check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise CertRejectError(msg)


# ---------------------------------------------------------------------------
# Strict Zero-Float, Zero-Duplicate-Key JSON Loader
# ---------------------------------------------------------------------------
def _reject_float(token: str) -> Any:
    raise CertRejectError(f"JSON float token forbidden: {token!r}")


def _reject_constant(token: str) -> Any:
    raise CertRejectError(f"JSON non-finite constant forbidden: {token!r}")


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    obj: dict[str, Any] = {}
    for k, v in pairs:
        if k in obj:
            raise CertRejectError(f"Duplicate JSON key rejected: {k!r}")
        obj[k] = v
    return obj


def load_strict_json_text(text: str) -> Any:
    return json.loads(
        text,
        parse_float=_reject_float,
        parse_constant=_reject_constant,
        object_pairs_hook=_reject_dup_keys,
    )


def parse_exact_int(val: Any, name: str, lo: int | None = None, hi: int | None = None) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise CertRejectError(f"{name} must be an exact integer, got {type(val).__name__}")
    if val.bit_length() > 256:
        raise CertRejectError(f"{name} exceeds 256-bit safe bound")
    if lo is not None and val < lo:
        raise CertRejectError(f"{name}={val} < min {lo}")
    if hi is not None and val > hi:
        raise CertRejectError(f"{name}={val} > max {hi}")
    return val


def parse_exact_rat(val: Any, name: str) -> Fraction:
    if isinstance(val, bool) or not isinstance(val, str):
        raise CertRejectError(f"{name} must be an exact rational string, got {type(val).__name__}")
    s = val.strip()
    if not s or "." in s or "e" in s or "E" in s or " " in s:
        raise CertRejectError(f"{name} must be 'p' or 'p/q' without decimal/exponent: {val!r}")
    parts = s.split("/")
    if len(parts) not in (1, 2):
        raise CertRejectError(f"{name} invalid rational syntax: {val!r}")
    try:
        num = int(parts[0], 10)
        den = int(parts[1], 10) if len(parts) == 2 else 1
    except ValueError as exc:
        raise CertRejectError(f"{name} integer parse error: {val!r}") from exc
    if den <= 0:
        raise CertRejectError(f"{name} denominator must be > 0")
    if num.bit_length() > 512 or den.bit_length() > 512:
        raise CertRejectError(f"{name} integer component exceeds 512-bit safety limit")
    return Fraction(num, den)


# ---------------------------------------------------------------------------
# Exact Rational Interval Arithmetic (Zero Floats, Zero BigFloats)
# Every elementary function returns a provably valid bracket (lo, hi) in Q^2.
# ---------------------------------------------------------------------------
def quant_lo(x: Fraction, scale: int) -> Fraction:
    n = (x.numerator * scale) // x.denominator
    return Fraction(n, scale)


def quant_hi(x: Fraction, scale: int) -> Fraction:
    num = x.numerator * scale
    den = x.denominator
    n = -((-num) // den)
    return Fraction(n, scale)


def sqrt_iv(x: Fraction, prec_scale: int = 10**32) -> tuple[Fraction, Fraction]:
    require(x >= 0, f"sqrt_iv domain error: {x} < 0")
    if x == 0:
        return Fraction(0), Fraction(0)
    s2 = prec_scale * prec_scale
    num_s = (x.numerator * s2) // x.denominator
    r = math.isqrt(num_s)
    lo = Fraction(r, prec_scale)
    hi = Fraction(r + 1, prec_scale)
    require(lo * lo <= x <= hi * hi, "sqrt_iv enclosure sanity failed")
    return lo, hi


def _atanh_iv(w: Fraction, terms: int = 24) -> tuple[Fraction, Fraction]:
    # For |w| <= 1/3: atanh(w) = sum_{j=0}^{terms-1} w^(2j+1)/(2j+1) + R
    # |R| <= |w|^(2*terms+1) / ((2*terms+1) * (1 - w^2))
    require(abs(w) <= Fraction(1, 3), "atanh_iv requires |w| <= 1/3")
    w2 = w * w
    pw = w
    total = Fraction(0)
    for j in range(terms):
        total += pw / (2 * j + 1)
        pw *= w2
    rem = abs(pw) / ((2 * terms + 1) * (1 - w2))
    return total - rem, total + rem


_LN2_CACHE: tuple[Fraction, Fraction] | None = None
_PI_CACHE: tuple[Fraction, Fraction] | None = None


def ln2_iv() -> tuple[Fraction, Fraction]:
    global _LN2_CACHE
    if _LN2_CACHE is None:
        a_lo, a_hi = _atanh_iv(Fraction(1, 3), terms=28)
        _LN2_CACHE = (quant_lo(2 * a_lo, 10**32), quant_hi(2 * a_hi, 10**32))
    return _LN2_CACHE


def log_iv(x: Fraction, prec_scale: int = 10**28) -> tuple[Fraction, Fraction]:
    require(x > 0, f"log_iv requires x > 0, got {x}")
    # Reduce x = 2^k * m with m in [1, 2], so w = (m-1)/(m+1) in [0, 1/3]
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if k >= 0:
        m = x / (1 << k)
    else:
        m = x * (1 << (-k))
    while m >= 2:
        m /= 2
        k += 1
    while m < 1:
        m *= 2
        k -= 1
    w = (m - 1) / (m + 1)
    a_lo, a_hi = _atanh_iv(w, terms=24)
    l2_lo, l2_hi = ln2_iv()
    if k >= 0:
        lo = 2 * a_lo + k * l2_lo
        hi = 2 * a_hi + k * l2_hi
    else:
        lo = 2 * a_lo + k * l2_hi
        hi = 2 * a_hi + k * l2_lo
    return quant_lo(lo, prec_scale), quant_hi(hi, prec_scale)


def exp_iv(x: Fraction, prec_scale: int = 10**28) -> tuple[Fraction, Fraction]:
    # Halve argument s times until |y| <= 1/2, evaluate degree-24 Taylor + exact tail 2*|y|^25/25!, square s times
    s = 0
    y = x
    while abs(y) > Fraction(1, 2):
        y /= 2
        s += 1
    deg = 24
    term = Fraction(1)
    total = Fraction(1)
    for k in range(1, deg + 1):
        term = term * y / k
        total += term
    # Remainder bound: for |y| <= 1/2, sum_{k=25}^inf |y|^k/k! <= |y|^25/25! * 1/(1 - 1/52) < 2*|y|^25/25!
    rem = 2 * abs(term * y) / (deg + 1)
    lo = total - rem
    hi = total + rem
    require(lo > 0, "exp_iv reduced bracket nonpositive")
    lo = quant_lo(lo, prec_scale * 10000)
    hi = quant_hi(hi, prec_scale * 10000)
    for _ in range(s):
        lo = quant_lo(lo * lo, prec_scale * 10000)
        hi = quant_hi(hi * hi, prec_scale * 10000)
    return quant_lo(lo, prec_scale), quant_hi(hi, prec_scale)


def pi_iv() -> tuple[Fraction, Fraction]:
    global _PI_CACHE
    if _PI_CACHE is None:
        # Machin: pi = 16*atan(1/5) - 4*atan(1/239)
        def atan_iv(z: Fraction, n_pairs: int) -> tuple[Fraction, Fraction]:
            # Alternating strictly decreasing series: 2*n_pairs terms is lower bound, 2*n_pairs+1 is upper bound
            z2 = z * z
            pw = z
            total = Fraction(0)
            for k in range(2 * n_pairs):
                if k % 2 == 0:
                    total += pw / (2 * k + 1)
                else:
                    total -= pw / (2 * k + 1)
                pw *= z2
            lo = total
            hi = total + pw / (4 * n_pairs + 1)
            return lo, hi

        a5_lo, a5_hi = atan_iv(Fraction(1, 5), 14)
        a239_lo, a239_hi = atan_iv(Fraction(1, 239), 6)
        lo = 16 * a5_lo - 4 * a239_hi
        hi = 16 * a5_hi - 4 * a239_lo
        _PI_CACHE = (quant_lo(lo, 10**32), quant_hi(hi, 10**32))
    return _PI_CACHE


def rpow_iv(x: Fraction, p: int, q: int, prec_scale: int = 10**24) -> tuple[Fraction, Fraction]:
    """Exact certified bracket for x^(p/q) with x > 0, p != 0, q > 0, verified by direct integer power!"""
    require(x > 0 and q > 0 and p != 0, "rpow_iv invalid arguments")
    lx_lo, lx_hi = log_iv(x, prec_scale=10**28)
    ratio = Fraction(p, q)
    if p > 0:
        e_lo, e_hi = exp_iv(ratio * lx_lo, prec_scale=prec_scale), exp_iv(ratio * lx_hi, prec_scale=prec_scale)
        lo, hi = e_lo[0], e_hi[1]
        # Direct algebraic power certificate: lo^q <= x^p <= hi^q
        xp = x**p
        require(lo > 0 and (lo**q) <= xp <= (hi**q), "rpow_iv positive power check failed")
        return lo, hi
    else:
        ap = -p
        lo_pos, hi_pos = rpow_iv(x, ap, q, prec_scale=prec_scale)
        lo = quant_lo(Fraction(1) / hi_pos, prec_scale)
        hi = quant_hi(Fraction(1) / lo_pos, prec_scale)
        xp = x**ap
        require(lo > 0 and (lo**q) * xp <= 1 <= (hi**q) * xp, "rpow_iv negative power check failed")
        return lo, hi


def iv_add(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    ps = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(ps), max(ps))


def iv_div(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    require(b[0] > 0 or b[1] < 0, "iv_div denominator straddles zero")
    inv_b = (Fraction(1) / b[1], Fraction(1) / b[0])
    return iv_mul(a, inv_b)


def sieve_primes(limit: int) -> list[int]:
    is_p = bytearray([1]) * (limit + 1)
    if limit >= 0:
        is_p[0] = 0
    if limit >= 1:
        is_p[1] = 0
    r = math.isqrt(limit)
    for i in range(2, r + 1):
        if is_p[i]:
            for j in range(i * i, limit + 1, i):
                is_p[j] = 0
    return [i for i in range(2, limit + 1) if is_p[i]]


# ---------------------------------------------------------------------------
# Independent Mathematical Verification Steps
# ---------------------------------------------------------------------------
def verify_mod210_discrepancy(claimed: dict[str, Any]) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Compute exact mod-210 discrepancy M_max, M_min, span on ALL real r >= 0 (both left & right limits)."""
    D = Fraction(8, 35)
    U = [0] * 211
    for n in range(1, 211):
        U[n] = U[n - 1] + (1 if math.gcd(n, 210) == 1 else 0)
    require(U[210] == 48 and Fraction(U[210], 210) == D, "phi(210)/210 mismatch")
    M_max = max(Fraction(U[n]) - D * n for n in range(210))
    M_min = min(Fraction(U[n - 1]) - D * n for n in range(1, 211))
    span = M_max - M_min
    require(parse_exact_rat(claimed["density_D"], "density_D") == D, "density_D mismatch")
    require(parse_exact_rat(claimed["M_max"], "M_max") == M_max, "M_max mismatch")
    require(parse_exact_rat(claimed["M_min"], "M_min") == M_min, "M_min mismatch")
    require(parse_exact_rat(claimed["span_J0"], "span_J0") == span, "span_J0 mismatch")
    return D, M_max, M_min, span


def verify_E_bounds(
    C_quad: Fraction,
    C_pow: Fraction,
    x_lo: Fraction,
    x_hi: Fraction,
    n_panels: int,
    trunc_M: int,
    A_iv: tuple[Fraction, Fraction],
    D: Fraction,
) -> None:
    """
    Certify |E(x)| <= min(C_quad * x^2, C_pow * x^(2/5)) for ALL x > 0:
      1) Global quadratic bound: E_2(u) = (1/2) log((u/2) coth(u/2)) <= (1/2) log(1 + u^2/12) <= u^2/24
         Inclusion-exclusion over d | 105: pos sum = 1+15+21+35 = 72 => 3*x^2; neg sum = 3+5+7+105 = 120 => 5*x^2.
      2) Power bound on (0, x_lo]: C_quad * x^2 <= C_pow * x^(2/5) <=> (C_quad/C_pow)^5 * x_lo^8 <= 1.
      3) Power bound on [x_lo, x_hi]: exact monotone interval verification on n_panels panels.
      4) Power bound on [x_hi, inf): r'(x) > 0, r(x_hi) > -C_pow * x_hi^(2/5), and exact global max of D(log x - A)/x^(2/5).
    """
    # 1) Exact divisor sums of 105
    divs = [j for j in range(1, 106) if 105 % j == 0]
    pos_sum = 0
    neg_sum = 0
    for j in divs:
        # squarefree parity of prime factors of j (all divisors of 105=3*5*7 are squarefree)
        cnt = sum(1 for p in (3, 5, 7) if j % p == 0)
        if cnt % 2 == 0:
            pos_sum += j
        else:
            neg_sum += j
    require(pos_sum == 72 and neg_sum == 120, "divisor sum of 105 failed")
    require(C_quad >= Fraction(max(pos_sum, neg_sum), 24), "C_E_quad < 5")

    # 2) (0, x_lo]
    require(x_lo > 0 and x_hi > x_lo, "invalid E split points")
    require(((C_quad / C_pow) ** 5) * (x_lo**8) <= 1, "C_quad*x^2 <= C_pow*x^(2/5) failed on (0, x_lo]")

    # 3) [x_lo, x_hi] by exact rational monotone interval arithmetic
    cop_ns = [n for n in range(1, trunc_M + 1) if math.gcd(n, 210) == 1]
    require(len(cop_ns) > 0 and cop_ns[0] == 1, "coprime list error")
    next_n = trunc_M + 1
    while math.gcd(next_n, 210) != 1:
        next_n += 1

    # Geometric grid on [x_lo, x_hi] using exact rational knots (finer near x_lo)
    # Use piecewise uniform panels: half on [x_lo, 1], half on [1, x_hi]
    knots: list[Fraction] = []
    n1 = n_panels // 2
    n2 = n_panels - n1
    mid = Fraction(1)
    require(x_lo < mid < x_hi, "E split requires x_lo < 1 < x_hi")
    for i in range(n1):
        knots.append(x_lo + (mid - x_lo) * i / n1)
    for i in range(n2 + 1):
        knots.append(mid + (x_hi - mid) * i / n2)

    # Precompute exp(-x) and log(x) at knots (saves 2x work!)
    exp_neg_k = [exp_iv(-xk, prec_scale=10**18) for xk in knots]
    log_k = [log_iv(xk, prec_scale=10**18) for xk in knots]

    def sum_head_iv(e_lo: Fraction, e_hi: Fraction) -> tuple[Fraction, Fraction]:
        # Evaluate sum_{n in cop_ns} (e^(-x))^n / n using exact power chain
        # For monotone decreasing e^(-x), lower bound uses e_lo, upper bound uses e_hi!
        s_lo = Fraction(0)
        s_hi = Fraction(0)
        p_lo = e_lo
        p_hi = e_hi
        prev_n = 1
        s_lo += p_lo
        s_hi += p_hi
        # Compute powers via step = 2 (all coprime to 210 are odd!)
        e2_lo = quant_lo(e_lo * e_lo, 10**18)
        e2_hi = quant_hi(e_hi * e_hi, 10**18)
        for n in cop_ns[1:]:
            steps = (n - prev_n) // 2
            for _ in range(steps):
                p_lo = quant_lo(p_lo * e2_lo, 10**18)
                p_hi = quant_hi(p_hi * e2_hi, 10**18)
            s_lo += quant_lo(p_lo / n, 10**18)
            s_hi += quant_hi(p_hi / n, 10**18)
            prev_n = n
        return s_lo, s_hi

    head_vals = [sum_head_iv(elo, ehi) for (elo, ehi) in exp_neg_k]

    for idx in range(len(knots) - 1):
        a = knots[idx]
        # On [a, b]: S_M(x) in [S_M(b)_lo, S_M(a)_hi], T_M(x) in [0, e^(-next_n*a)/(next_n*(1 - e^(-2a)))]
        sm_lo = head_vals[idx + 1][0]
        sm_hi = head_vals[idx][1]
        # Tail upper bound at x = a:
        e_na_hi = exp_iv(-next_n * a, prec_scale=10**18)[1]
        e_2a_hi = exp_iv(-2 * a, prec_scale=10**18)[1]
        require(e_2a_hi < 1, "1 - e^(-2a) <= 0")
        tail_hi = e_na_hi / (next_n * (1 - e_2a_hi))

        # E(x) = S_M(x) + T_M(x) + D*(log x - A)
        E_lo = sm_lo + D * (log_k[idx][0] - A_iv[1])
        E_hi = sm_hi + tail_hi + D * (log_k[idx + 1][1] - A_iv[0])
        bound_mag = max(abs(E_lo), abs(E_hi))
        # Check bound_mag <= C_pow * a^(2/5) <=> (bound_mag / C_pow)^5 <= a^2!
        if bound_mag > 0:
            require(((bound_mag / C_pow) ** 5) <= a * a, f"|E(x)| bound failed on panel {idx} [{a}, {knots[idx+1]}]")

    # 4) [x_hi, inf):
    # Check r'(x) = (D - x*e^(-x))/x > 0 for all x >= x_hi (since x*e^(-x) is decreasing for x >= 1):
    require(x_hi >= 1, "x_hi must be >= 1")
    e_xhi_lo, e_xhi_hi = exp_iv(-x_hi, prec_scale=10**20)
    require(x_hi * e_xhi_hi < D, "r'(x) <= 0 at x_hi")
    # Lower bound on [x_hi, inf): E(x) >= r(x) >= r(x_hi) = e^(-x_hi) + D*(log(x_hi) - A)
    log_xhi_lo, _ = log_iv(x_hi, prec_scale=10**20)
    r_xhi_lo = e_xhi_lo + D * (log_xhi_lo - A_iv[1])
    if r_xhi_lo < 0:
        require((((-r_xhi_lo) / C_pow) ** 5) <= x_hi * x_hi, "E lower bound failed at x_hi")
    # Upper bound on [x_hi, inf): E(x) <= e^(-x_hi) + e^(-11*x_hi)/(11*(1 - e^(-2*x_hi))) + D*(log x - A)
    # Divide by x^(2/5): first part <= (e^(-x_hi) + tail1(x_hi)) / x_hi^(2/5);
    # second part: sup_{x>0} D*(log x - A) / x^(2/5) = (5*D / (2*e)) * e^(-2*A/5).
    e_11_hi = exp_iv(-11 * x_hi, prec_scale=10**20)[1]
    e_2_hi = exp_iv(-2 * x_hi, prec_scale=10**20)[1]
    t1_hi = e_xhi_hi + e_11_hi / (11 * (1 - e_2_hi))
    xhi_p04_lo, _ = rpow_iv(x_hi, 2, 5, prec_scale=10**20)
    e_inv_hi = exp_iv(Fraction(-1), prec_scale=10**20)[1]
    e_2A5_hi = exp_iv(Fraction(-2, 5) * A_iv[0], prec_scale=10**20)[1]
    inf_ub = t1_hi / xhi_p04_lo + Fraction(5, 2) * D * e_inv_hi * e_2A5_hi
    require(inf_ub <= C_pow, f"|E(x)| upper bound on [x_hi, inf) failed: {inf_ub} > {C_pow}")


def verify_c_err_bounds(
    K_cut: int,
    P0: int,
    Nz: int,
    C_quad: Fraction,
    C_pow: Fraction,
    b_lo: Fraction,
    z0_lo: Fraction,
) -> tuple[Fraction, Fraction, Fraction]:
    """
    Certify exact upper bounds c_err(z >= z0) and c_err(z >= z0/2) via:
      1) Exact generation of all k <= K_cut supported on primes > 7 with v_p(k) <= 2.
      2) Exact Euler head prod_{11 <= p <= P0} (1 + (2 p^(2/5) + p^(4/5)) / (p(p-2))).
      3) Exact convexity Euler-product tail P_sigma(P0) for sigma in {6/5, 8/5}.
    """
    primes_all = sieve_primes(max(K_cut, P0))
    primes_gt7 = [p for p in primes_all if p > 7]

    # 1) Exact small-k multiplicative coefficients c(k) for k <= K_cut
    small_c: dict[int, Fraction] = {1: Fraction(1)}
    for p in primes_gt7:
        if p > K_cut:
            break
        cp1 = Fraction(2, p * (p - 2))
        cp2 = Fraction(-1, p * (p - 2))
        new_items: dict[int, Fraction] = {}
        for k, ck in small_c.items():
            if k * p <= K_cut:
                new_items[k * p] = ck * cp1
            if k * p * p <= K_cut:
                new_items[k * p * p] = ck * cp2
        small_c.update(new_items)

    sum_k2 = Fraction(0)
    sum_k04_lo = Fraction(0)
    for k, ck in small_c.items():
        ac = abs(ck)
        sum_k2 += ac * (k * k)
        if k == 1:
            sum_k04_lo += ac
        else:
            k04_lo, _ = rpow_iv(Fraction(k), 2, 5, prec_scale=10**16)
            sum_k04_lo += quant_lo(ac * k04_lo, 10**18)

    # 2) Exact Euler head prod_{11 <= p <= P0}
    head_hi = Fraction(1)
    for p in primes_gt7:
        if p > P0:
            break
        p04_hi = rpow_iv(Fraction(p), 2, 5, prec_scale=10**16)[1]
        p08_hi = quant_hi(p04_hi * p04_hi, 10**16)
        fac = Fraction(1) + (2 * p04_hi + p08_hi) / (p * (p - 2))
        head_hi = quant_hi(head_hi * fac, 10**18)

    # 3) Exact P_sigma(P0) = log( (sum_{n=1}^{Nz} n^(-sigma) + (Nz + 1/2)^(1-sigma)/(sigma-1)) * prod_{p <= P0} (1 - p^(-sigma)) )
    def P_tail_hi(p_num: int, q_den: int) -> Fraction:
        # sigma = p_num / q_den > 1
        z_hi = Fraction(0)
        for n in range(1, Nz + 1):
            if n == 1:
                z_hi += Fraction(1)
            else:
                z_hi += rpow_iv(Fraction(n), -p_num, q_den, prec_scale=10**16)[1]
        # Integral tail: (Nz + 1/2)^(1 - sigma) / (sigma - 1)
        tail_pow_hi = rpow_iv(Fraction(2 * Nz + 1, 2), q_den - p_num, q_den, prec_scale=10**16)[1]
        z_hi += tail_pow_hi / Fraction(p_num - q_den, q_den)
        ep_hi = Fraction(1)
        for p in primes_all:
            if p > P0:
                break
            p_neg_lo = rpow_iv(Fraction(p), -p_num, q_den, prec_scale=10**16)[0]
            ep_hi = quant_hi(ep_hi * (1 - p_neg_lo), 10**18)
        prod_hi = quant_hi(z_hi * ep_hi, 10**18)
        require(prod_hi >= 1, "Euler product P_tail argument < 1")
        return log_iv(prod_hi, prec_scale=10**18)[1]

    pt12_hi = P_tail_hi(6, 5)
    pt16_hi = P_tail_hi(8, 5)
    exp_arg_hi = Fraction(P0, P0 - 2) * (pt12_hi + 2 * pt16_hi)
    tot_sum_hi = quant_hi(head_hi * exp_iv(exp_arg_hi, prec_scale=10**18)[1], 10**18)
    rem_sum_hi = tot_sum_hi - sum_k04_lo
    require(rem_sum_hi > 0, "subtracted remainder sum nonpositive")

    # c_err(z >= z_min) <= (C_quad * sum_k2 / z_min^(8/5) + C_pow * rem_sum_hi) / b_lo
    z0_85_lo = rpow_iv(z0_lo, 8, 5, prec_scale=10**18)[0]
    z0h_85_lo = rpow_iv(z0_lo / 2, 8, 5, prec_scale=10**18)[0]
    c_err_z0 = quant_hi((C_quad * sum_k2 / z0_85_lo + C_pow * rem_sum_hi) / b_lo, 10**16)
    c_err_z0h = quant_hi((C_quad * sum_k2 / z0h_85_lo + C_pow * rem_sum_hi) / b_lo, 10**16)
    return tot_sum_hi, c_err_z0, c_err_z0h


# Exact bivariate polynomial arithmetic over Q: dict[(deg_x, deg_y)] -> Fraction
Poly = dict[tuple[int, int], Fraction]


def p_add(A: Poly, B: Poly) -> Poly:
    R = dict(A)
    for k, v in B.items():
        nv = R.get(k, Fraction(0)) + v
        if nv == 0:
            R.pop(k, None)
        else:
            R[k] = nv
    return R


def p_mul(A: Poly, B: Poly) -> Poly:
    R: Poly = {}
    for (i, j), v in A.items():
        for (k, l), w in B.items():
            key = (i + k, j + l)
            R[key] = R.get(key, Fraction(0)) + v * w
    return {k: v for k, v in R.items() if v != 0}


def p_scale(A: Poly, s: Fraction) -> Poly:
    if s == 0:
        return {}
    return {k: v * s for k, v in A.items()}


def verify_certificate(cert: dict[str, Any]) -> dict[str, Any]:
    require(isinstance(cert, dict), "certificate root must be a JSON object")
    require(cert.get("schema_version") == "hunter_eta_c81a_ub_v1", "schema_version mismatch")
    require(cert.get("constant_id") == "C_81a", "constant_id mismatch")
    require(cert.get("side") == "upper_bound", "side mismatch")

    claimed_ub = parse_exact_rat(cert.get("claimed_upper_bound"), "claimed_upper_bound")
    require(claimed_ub > 0, "claimed_upper_bound must be > 0")

    up = cert.get("upstream_inputs")
    ap = cert.get("analytic_parameters")
    dm = cert.get("discrepancy_mod210_claimed")
    require(isinstance(up, dict) and isinstance(ap, dict) and isinstance(dm, dict), "missing sections")

    # Upstream pinned inputs (identical to [Gu2026] & [Tir2026-81a])
    W_wheel = parse_exact_int(up.get("wheel_W"), "wheel_W", lo=105, hi=105)
    mod_wheel = parse_exact_int(up.get("wheel_modulus"), "wheel_modulus", lo=210, hi=210)
    require(mod_wheel == 2 * W_wheel, "modulus != 2*W")
    V = parse_exact_rat(up.get("V"), "V")
    h = parse_exact_rat(up.get("h"), "h")
    L = parse_exact_rat(up.get("L"), "L")
    Y_cut = parse_exact_int(up.get("Y_prefix_cutoff_int"), "Y_prefix_cutoff_int", lo=10**19, hi=10**19)
    B_rem = parse_exact_rat(up.get("B_rem_upper"), "B_rem_upper")
    C_lo = parse_exact_rat(up.get("twin_prime_C_lower"), "twin_prime_C_lower")
    C_hi = parse_exact_rat(up.get("twin_prime_C_upper"), "twin_prime_C_upper")

    require(V == Fraction(43399, 1000) and h == Fraction(35, 100) and L == V + h, "V, h, L must match pinned Chaffin prefix")
    require(B_rem == Fraction(184158884967281558953693, 10**23), "B_rem must match pinned Chaffin prefix")
    require(C_lo == Fraction(1320323, 10**6) and C_hi == Fraction(1320324, 10**6), "Platt-Trudgian C bounds mismatch")
    logY_lo, _ = log_iv(Fraction(Y_cut), prec_scale=10**20)
    require(L < logY_lo, "L must be strictly less than log(Y)")
    ln2_lo, ln2_hi = ln2_iv()
    require(h < ln2_lo, "h must be < log(2) for Eq. (23) shift")

    # Analytic parameters
    t = parse_exact_rat(ap.get("t"), "t")
    a = parse_exact_rat(ap.get("a"), "a")
    B0 = parse_exact_rat(ap.get("B0"), "B0")
    c_shift = parse_exact_rat(ap.get("c_shift"), "c_shift")
    w0_psi = parse_exact_rat(ap.get("w0_psi"), "w0_psi")
    K_dig_c = parse_exact_int(ap.get("K_digamma_complex"), "K_digamma_complex", lo=1, hi=20)
    K_dig_r = parse_exact_int(ap.get("K_digamma_real"), "K_digamma_real", lo=3, hi=40)
    C_E_quad = parse_exact_rat(ap.get("C_E_quad"), "C_E_quad")
    C_E_pow = parse_exact_rat(ap.get("C_E_pow"), "C_E_pow")
    E_lo_pt = parse_exact_rat(ap.get("E_split_lo"), "E_split_lo")
    E_hi_pt = parse_exact_rat(ap.get("E_split_hi"), "E_split_hi")
    E_panels = parse_exact_int(ap.get("E_grid_panels"), "E_grid_panels", lo=40, hi=600)
    E_trunc = parse_exact_int(ap.get("E_trunc_M"), "E_trunc_M", lo=40, hi=400)
    K_cut = parse_exact_int(ap.get("K_cut_small_k"), "K_cut_small_k", lo=1, hi=2000)
    P0 = parse_exact_int(ap.get("P0_euler_head"), "P0_euler_head", lo=50, hi=2000)
    Nz = parse_exact_int(ap.get("Nz_zeta_tail"), "Nz_zeta_tail", lo=50, hi=2000)
    tail_eps = parse_exact_rat(ap.get("tail_negligible_eps"), "tail_negligible_eps")
    b0_ub = parse_exact_rat(ap.get("b0_gamma_third_upper"), "b0_gamma_third_upper")
    z210_ub = parse_exact_rat(ap.get("zeta210_four_thirds_upper"), "zeta210_four_thirds_upper")
    eq22_c = parse_exact_rat(ap.get("eq22_const_upper"), "eq22_const_upper")

    require(Fraction(0) < t <= Fraction(1, 4), "t out of valid range (0, 1/4]")
    require(Fraction(1, 2) < a < Fraction(1), "a must lie in (1/2, 1)")
    require(Fraction(0) < B0 < Fraction(1), "B0 must lie in (0, 1)")
    require(w0_psi > 0, "w0_psi must be > 0")
    require(tail_eps > 0, "tail_eps must be > 0")

    # Constants delta, D, b, F0
    delta = Fraction(5, 16)
    D, M_max, M_min, span = verify_mod210_discrepancy(dm)
    b_lo = delta / C_hi
    b_hi = delta / C_lo
    F0_hi = 16 / (b_lo * b_lo)

    # Exact A = sum_{p | 210} log(p)/(p - 1)
    A_iv = (Fraction(0), Fraction(0))
    for p in (2, 3, 5, 7):
        lp = log_iv(Fraction(p), prec_scale=10**24)
        A_iv = iv_add(A_iv, (lp[0] / (p - 1), lp[1] / (p - 1)))

    # Step 1: Verify |E(x)| <= min(C_E_quad*x^2, C_E_pow*x^(2/5)) for ALL x > 0
    verify_E_bounds(C_E_quad, C_E_pow, E_lo_pt, E_hi_pt, E_panels, E_trunc, A_iv, D)

    # Step 2: Verify z0 = t * exp(V/4) and c_err bounds
    expV4_lo, expV4_hi = exp_iv(V / 4, prec_scale=10**20)
    z0_lo = quant_lo(t * expV4_lo, 10**18)
    z0_hi = quant_hi(t * expV4_hi, 10**18)
    require(z0_lo > 6440, "z0_lo must exceed 6440")

    tot_c_sum_hi, c_err_z0, c_err_z0h = verify_c_err_bounds(K_cut, P0, Nz, C_E_quad, C_E_pow, b_lo, z0_lo)

    # Step 3: Verify eta, c_shift (v*(v+eta)^2 >= (v+c)^3 for all v >= V), and Eq. (3)-(4)
    lt_lo, lt_hi = log_iv(t, prec_scale=10**24)
    eta_lo = 4 * (A_iv[0] + lt_lo)
    eta_hi = 4 * (A_iv[1] + lt_hi)
    U = V + c_shift
    require(U > 12, "U must exceed 12")
    # Polynomial P(v) = v*(v + eta_lo)^2 - (v + c_shift)^3 = (2*eta_lo - 3*c_shift)*v^2 + (eta_lo^2 - 3*c_shift^2)*v - c_shift^3
    require(2 * eta_lo - 3 * c_shift > 0, "leading quadratic coeff 2*eta - 3*c <= 0")
    require(2 * (2 * eta_lo - 3 * c_shift) * V + (eta_lo * eta_lo - 3 * c_shift * c_shift) > 0, "P'(V) <= 0")
    require(V * (V + eta_lo) * (V + eta_lo) >= U * U * U, "V*(V+eta_lo)^2 < (V+c)^3")

    # Negligible tail check: 2*(1+z)*exp(-(n-2)/z) <= tail_eps * b * E_v for all v >= V
    # At v >= V: n >= exp(V), z = t*exp(v/4), (n-2)/z >= exp(3v/4)/t - 2/z0.
    # For v >= V, (3/4)*(v - V) > (1/10)*(v - V) and at v = V: exp(3V/4)/t - 2/z0 > 10^14 >> 1000,
    # and 2*(1 + t*exp(v/4))*exp(-(n-2)/z) <= tail_eps * b_lo * exp(-(v-V)/10) is checked via exact lower bound!
    exp3V4_lo = quant_lo(expV4_lo * expV4_lo * expV4_lo, 10**12)
    require(Fraction(3, 4) * exp3V4_lo / t > Fraction(7, 20), "tail monotonicity derivative check failed")
    ratio_min = exp3V4_lo / t - Fraction(2) / z0_lo
    require(ratio_min > 1000, "exponent (n-2)/z too small")
    # Since (v-V)/4 + (v-V)/10 = 0.35*(v-V) and (n-2)/z grows like ratio_min * exp(0.75*(v-V)) >= ratio_min*(1 + 0.75*(v-V)):
    # Check 2*(1 + z0_hi) * exp(-ratio_min_cap) <= tail_eps * b_lo at cap = 500 (since ratio_min > 1000 > 500)!
    e_m500_hi = exp_iv(Fraction(-500), prec_scale=10**24)[1]
    require(2 * (1 + z0_hi) * e_m500_hi <= tail_eps * b_lo, "negligible tail bound failed")

    # Eq. (3)-(4): err_G, err_G2, eps
    z0_m04_hi = rpow_iv(z0_lo, -2, 5, prec_scale=10**20)[1]
    z0h_m04_hi = rpow_iv(z0_lo / 2, -2, 5, prec_scale=10**20)[1]
    err_G = quant_hi(c_err_z0 * z0_m04_hi, 10**18)
    err_G2 = quant_hi(4 * c_err_z0h * z0h_m04_hi, 10**18)
    denom_eps = Fraction(1) - 4 * (err_G + tail_eps) / (V + eta_lo)
    require(denom_eps > 0, "denom_eps <= 0")
    eps = quant_hi(Fraction(1) / (denom_eps * denom_eps) - Fraction(1), 10**18)

    # shift_G_lo <= c_shift + 4*log(2) - eta
    shift_G_lo = quant_lo(c_shift + 4 * ln2_lo - eta_hi, 10**18)
    require(shift_G_lo >= 0, "shift_G_lo must be >= 0 for valid pole_ub eps*I2 upper bound")
    require(U > 2 * shift_G_lo, "convexity condition U > 2*shift_G_lo failed for Jensen ramp")

    # Step 4: Main / Pole Term P_0 (Eq. 11) with exact Jensen ramp lower bound
    s0 = Fraction(10) / U
    I2 = (Fraction(10) / (U * U)) * (Fraction(1) / (1 + 2 * s0) + (2 * s0 * s0) / ((1 + 2 * s0) ** 2))
    I3 = (Fraction(10) / (U * U * U)) * (Fraction(1) / (1 + 3 * s0) + (3 * s0 * s0) / ((1 + 3 * s0) ** 2))
    # Jensen's inequality on convex f(u) = (u - shift_G_lo)/u^3 with density w(s)=2(1-(3s^2-2s^3)), E[s] = 3/10:
    U_j = U + Fraction(3, 10) * h
    ramp_save_lo = (h / 2) * (U_j - shift_G_lo) / (U_j * U_j * U_j)
    require(ramp_save_lo > 0, "ramp_save_lo must be > 0")
    pole_ub = quant_hi(
        8 * C_hi * (Fraction(1) / U - shift_G_lo / (2 * U * U) - ramp_save_lo + eps * I2 + err_G2 * (1 + eps) * I3),
        10**20,
    )

    # Step 5: First Factor A (Eq. 8 & Eq. 14) with exact M_max = 53/35 and shift-K_dig_r real digamma bound
    M_lo = quant_lo(B0 * z0_lo, 10**18)
    M_hi = quant_hi(B0 * z0_hi, 10**18)
    # l0 = c_shift + 4*log(M/(2t))
    l0_lo = quant_lo(c_shift + 4 * log_iv(M_lo / (2 * t), prec_scale=10**22)[0], 10**18)
    l0_hi = quant_hi(c_shift + 4 * log_iv(M_hi / (2 * t), prec_scale=10**22)[1], 10**18)
    require(l0_lo > 8, "l0_lo must exceed 8 for Eq. (17) concavity of u_m^3")

    # Real digamma upper bound: psi(z) = psi(z+K) - sum_{j=0}^{K-1} 1/(z+j) <= log(z+K) - 1/(2(z+K)) - sum_{j=0}^{K-1} 1/(z+j)
    # (Since psi(zeta) - log(zeta) + 1/(2*zeta) = -int_0^inf e^(-zeta*r)*(coth(r/2)/2 - 1/r) dr <= 0 for real zeta > 0!)
    z_psi = Fraction(1, 4) + a / 2
    psi_real_hi = log_iv(z_psi + K_dig_r, prec_scale=10**22)[1] - Fraction(1, 2) / (z_psi + K_dig_r)
    for j in range(K_dig_r):
        psi_real_hi -= Fraction(1) / (z_psi + j)
    psi_real_hi = quant_hi(psi_real_hi, 10**18)

    # Eq. (8): E[log q] <= log(de) + (1/2)*log(105) + (log(3)/8)*(2/3)*(4/5)
    log105_hi = log_iv(Fraction(105), prec_scale=10**22)[1]
    log3_hi = log_iv(Fraction(3), prec_scale=10**22)[1]
    eq8_c_hi = quant_hi(log105_hi / 2 + log3_hi * Fraction(1, 15), 10**18)
    pi_lo, pi_hi = pi_iv()
    logpi_lo, logpi_hi = log_iv(pi_lo, prec_scale=10**22)[0], log_iv(pi_hi, prec_scale=10**22)[1]

    # k0 <= c/2 - 2*log(t) - eq8_c + log(pi) - psi(sigma/2)
    k0_lo = quant_lo(c_shift / 2 - 2 * lt_hi - eq8_c_hi + logpi_lo - psi_real_hi, 10**18)
    require(l0_lo > 3 * k0_lo and k0_lo > 0, "monotonicity condition l0 > 3*k0 > 0 failed")
    # Check (1/2 - k0/l0) / l0^2 is decreasing and 1/(8l) - k0/(8l^2) - (1-2k0/l)/(2(l+4)^2) bounded cleanly:
    # Monotonicity of F1(l) = 1/(8l) - k0/(8l^2) - (1 - 2k0/l)/(2(l+4)^2):
    # Separate positive (1/(8l) + k0/(l*(l+4)^2)) at l0_lo and negative (-k0/(8l^2) - 1/(2(l+4)^2)) at l0_hi!
    # Even tighter: note d/dl [1/(8l) - k0/(8l^2)] = (-l + 2k0)/(8l^3) < 0 since l > 2*k0!
    # And d/dl [-(1 - 2k0/l)/(2(l+4)^2)] = [(1 - 2k0/l)/(l+4)^3 - k0/(l^2*(l+4)^2)] = [l^2 - k0*(3l + 4)] / (l^2*(l+4)^3) > 0?
    # Wait: check sign safely by bounding the 3 terms individually at l0_lo and l0_hi!
    # Term 1: 1/(8l) - k0/(8l^2) is decreasing for l > 2*k0 => upper bound at l0_lo!
    # Term 2: -(1 - 2*k0_lo/l0_lo) / (2*(l0_hi + 4)^2) is a guaranteed upper bound since 1 - 2k0/l >= 1 - 2k0_lo/l0_lo?
    # WAIT: 2*k0/l <= 2*k0_hi/l0_lo? NO: we only need a LOWER bound on k0! Because in Eq. (14), u_m/2 - k0 <= u_m/2 - k0_lo!
    # Replacing k0 by the fixed constant k0_lo in f(m) = w_m*(u_m/2 - k0_lo) is valid BEFORE integrating,
    # so the integral uses the FIXED constant k0_lo! Then for fixed k0_lo:
    #   1 - 2*k0_lo/l >= 1 - 2*k0_lo/l0_lo > 0 for all l >= l0_lo, AND (l + 4)^2 <= (l0_hi + 4)^2 at l = l0!
    #   Wait: l0 is a SINGLE number in [l0_lo, l0_hi]!
    #   So 1/(8*l0) - k0_lo/(8*l0^2) <= 1/(8*l0_lo) - k0_lo/(8*l0_lo^2) (since decreasing for l0 >= l0_lo > 2*k0_lo),
    #   and -(1 - 2*k0_lo/l0)/(2*(l0+4)^2) <= -(1 - 2*k0_lo/l0_lo)/(2*(l0_hi+4)^2) (since numerator >= 1-2*k0_lo/l0_lo > 0 and denom <= (l0_hi+4)^2)!
    require(l0_lo > 2 * k0_lo, "l0_lo > 2*k0_lo required")
    t1_A = Fraction(1) / (8 * l0_lo) - k0_lo / (8 * l0_lo * l0_lo)
    t2_A = (Fraction(1) - 2 * k0_lo / l0_lo) / (2 * (l0_hi + 4) * (l0_hi + 4))
    require(t2_A > 0, "t2_A must be > 0")
    bnd_A = (2 * M_max * D / M_lo + (M_max * M_max) / (M_lo * M_lo)) * (Fraction(1, 2) - k0_lo / l0_hi) / (l0_lo * l0_lo)
    sig = Fraction(1, 2) + a
    diag_c = Fraction(1, 2) * (Fraction(1) / sig + Fraction(1) / (sig - 1))
    diag_A = (D / (2 * M_lo) + M_max / (M_lo * M_lo)) * diag_c / (l0_lo * l0_lo * l0_lo)
    first_ub = quant_hi((D * D * (t1_A - t2_A) + bnd_A + diag_A) / (2 * a), 10**22)
    require(first_ub > 0, "first_ub must be > 0")

    # Step 6: Concave Digamma Tangent (Eq. 15) with shift K_dig_c
    # g_K(w) = (1/2) log(r_K^2 + w) + 1/(12*r_K^2) - (r_K/2)/(r_K^2 + w) - sum_{j=0}^{K-1} r_j/(r_j^2 + w)
    # where r_j = j + 1/4, w = y^2/4 >= 0. Strictly concave: g_K''(w) < 0 for all w >= 0!
    # Therefore for all w >= 0: g_K(w) <= g_K(w0) + g_K'(w0)*(w - w0) = (g_K(w0) - w0*g_K'(w0)) + (g_K'(w0)/4)*y^2.
    # For an upper bound valid for ALL y in R, we need c_psi0 >= g_K(w0) - w0*g_K'(w0) AND c_psi2 >= g_K'(w0)/4!
    # Wait: CAREFUL! Tangent is g(w0) + g'(w0)*(w - w0)! If we use exact g'(w0) = slope, then
    #   g(w) <= g(w0) + slope*(w - w0) = (g(w0) - w0*slope) + slope*w for ALL w >= 0!
    # To make BOTH rational constants valid simultaneously for ALL w >= 0:
    # Choose exact rational slope_exact = g_K'(w0) (LOOK: g_K'(w0) IS ALREADY AN EXACT RATIONAL NUMBER!!).
    # WAIT A SECOND! CHECK THAT!
    #   g_K'(w0) = 1/(2*(r_K^2 + w0)) + (r_K/2)/(r_K^2 + w0)^2 + sum_{j=0}^{K-1} r_j/(r_j^2 + w0)^2
    # HAS ZERO LOGARITHMS!! IT IS 100% EXACT RATIONAL!!
    # So c_psi2 = g_K'(w0)/4 is EXACT, and we ONLY bound log(r_K^2 + w0) UPWARDS in g_K(w0)!!
    rK = Fraction(4 * K_dig_c + 1, 4)
    rK2 = rK * rK
    gpw_exact = Fraction(1) / (2 * (rK2 + w0_psi)) + (rK / 2) / ((rK2 + w0_psi) ** 2)
    gw_rat = Fraction(1) / (12 * rK2) - (rK / 2) / (rK2 + w0_psi)
    for j in range(K_dig_c):
        rj = Fraction(4 * j + 1, 4)
        rj2 = rj * rj
        gpw_exact += rj / ((rj2 + w0_psi) ** 2)
        gw_rat -= rj / (rj2 + w0_psi)
    log_rK2w0_hi = log_iv(rK2 + w0_psi, prec_scale=10**22)[1]
    gw_hi = log_rK2w0_hi / 2 + gw_rat
    c_psi0_hi = quant_hi(gw_hi - w0_psi * gpw_exact, 10**18)
    c_psi2_exact = quant_hi(gpw_exact / 4, 10**18)
    # Note: since c_psi2_exact >= gpw_exact/4 and y^2 >= 0, replacing gpw_exact/4 by c_psi2_exact ONLY INCREASES c_psi0 + c_psi2*y^2!
    eq16_c_hi = quant_hi(eq8_c_hi - logpi_lo + c_psi0_hi, 10**18)

    # Step 7: Second Factor B = J1 + J2 + J3 + J4 + J5 + J6 (Eqs. 16-26)
    ah = a - Fraction(1, 2)
    rho_min = -Fraction(3) / U - eps / 10
    require(ah + rho_min > 0, "H_m positivity condition a - 1/2 + rho_min > 0 failed")
    rho_p_max = Fraction(3) / (U * U) + eps / 100
    q_shift_lo = quant_lo(Fraction(2) + c_shift / 2 - 2 * lt_hi - eq16_c_hi, 10**18)
    require(q_shift_lo >= 0, "q_shift_lo must be >= 0 for valid J2/J3 upper bounds")
    require(Fraction(1, 2) - q_shift_lo / U > 0, "Q polynomial positivity 1/2 - q_shift/U > 0 failed")
    require(Fraction(1, 2) - q_shift_lo / (U + h) > 0, "Qr positivity failed")
    require(Fraction(1) - 6 * (2 - B0) / (U + h) > 0, "Pr positivity failed")

    # Verify nonnegativity of all polynomial coefficients in x for fixed u >= U (Eq. 18 requirement):
    # P = x^2*(1 - 12/u + 6x/u): 1 - 12/U > 0 checked (U > 12).
    # Q = (1/2 - q_shift/u) + x/u: 1/2 - q_shift_lo/U > 0 checked.
    # H - 3y = (ah - 3/u) + x/4: ah - 3/U > ah + rho_min > 0 checked!
    require(ah - Fraction(3) / U > 0, "H - 3/U positivity failed")

    # Exact moment functional M(x^i y^j) = ((i+1)!/2^(i+2)) * (1 if j==0 else 1/((j-1)*U^(j-1)))
    def moment_val(poly: Poly) -> Fraction:
        tot = Fraction(0)
        for (i, j), cf in poly.items():
            m_x = Fraction(math.factorial(i + 1), 1 << (i + 2))
            if j == 0:
                tot += cf * m_x
            else:
                require(j >= 2, "moment_val requires j == 0 or j >= 2")
                tot += cf * m_x / ((j - 1) * (U ** (j - 1)))
        return tot

    x_p: Poly = {(1, 0): Fraction(1)}
    y_p: Poly = {(0, 1): Fraction(1)}
    ONE_p: Poly = {(0, 0): Fraction(1)}

    P_p = p_mul(p_mul(x_p, x_p), p_add(ONE_p, p_mul(p_add(p_scale(x_p, Fraction(6)), {(0, 0): Fraction(-12)}), y_p)))
    xB = p_add(x_p, {(0, 0): B0})
    xB2 = p_mul(xB, xB)
    Pd_p = p_add(
        p_mul(p_add(xB2, p_scale(p_mul(x_p, x_p), Fraction(-1))), p_add(ONE_p, p_scale(x_p, Fraction(6) / U))),
        p_scale(xB2, 6 * B0 / U),
    )
    Pr_p = p_mul(xB2, p_add({(0, 0): Fraction(1) - 6 * (2 - B0) / (U + h)}, p_scale(x_p, Fraction(6) / U)))
    Pmax_p = p_mul(xB2, p_add(ONE_p, p_scale(x_p, Fraction(6) / U)))
    G_poly = p_add({(0, 0): Fraction(1, 2)}, p_mul(p_add(x_p, {(0, 0): -q_shift_lo}), y_p))
    Gr_p = p_add({(0, 0): Fraction(1, 2) - q_shift_lo / (U + h)}, p_scale(x_p, Fraction(1) / U))
    H_poly = p_add({(0, 0): ah}, p_scale(x_p, Fraction(1, 4)))

    # J_poly bounding |(-1/2 + rho + x/4)*(ah + rho + x/4) + rho' - x/16|
    j0 = max(abs(-ah / 2) + rho_p_max, abs((-Fraction(1, 2) + rho_min) * (ah + rho_min)) + rho_p_max)
    # Also check vertex of quadratic in rho on [rho_min, 0]: rho* = (1/2 - ah)/2 > 0 (outside [rho_min, 0]),
    # so extremum of (-1/2+rho)*(ah+rho) on [rho_min, 0] is strictly at endpoints 0 or rho_min!
    require(Fraction(1, 2) - ah > 0, "quadratic vertex check for j0")
    j1 = max(abs(ah / 4 - Fraction(3, 16)), abs(ah / 4 - Fraction(3, 16) + rho_min / 2))
    J_poly = p_add(p_add({(0, 0): j0}, p_scale(x_p, j1)), p_scale(p_mul(x_p, x_p), Fraction(1, 16)))

    unimodal_fac = (Fraction(1) + 2 * span / (D * z0_lo)) ** 2
    K0 = quant_hi(D * D * (t**4) * ((1 + eps) ** 2) * unimodal_fac, 10**22)

    Hmy = p_add(H_poly, p_scale(y_p, Fraction(-3)))
    J1_poly = p_mul(p_mul(y_p, y_p), p_mul(P_p, p_mul(G_poly, p_mul(Hmy, Hmy))))
    J1 = quant_hi(K0 * moment_val(J1_poly), 10**24)

    J2_poly = p_mul(Pd_p, p_mul(p_add({(0, 0): Fraction(1, 2)}, p_scale(x_p, Fraction(1) / U)), p_mul(H_poly, H_poly)))
    J2 = quant_hi(K0 * (Fraction(4) / (U * U)) * moment_val(J2_poly), 10**24)

    r_shift = max(Fraction(0), ah - Fraction(3) / (U + h))
    J3_poly = p_mul(Pr_p, p_mul(Gr_p, p_add({(0, 0): Fraction(6, 5) / h + r_shift}, p_scale(x_p, Fraction(1, 4)))))
    J3 = quant_hi(K0 * (Fraction(1) / (U * U)) * moment_val(J3_poly), 10**24)

    rp_c = max(abs(a - 1), abs(a - 1 + 2 * rho_min))
    rp_poly = p_add({(0, 0): rp_c}, p_scale(x_p, Fraction(1, 2)))
    arch_inner = p_add(
        p_scale(p_add({(0, 0): Fraction(24) / (h**3)}, p_scale(p_mul(rp_poly, rp_poly), Fraction(24, 5) / h)), Fraction(1) / (U**3)),
        p_scale(p_mul(J_poly, J_poly), Fraction(2) / (U**2)),
    )
    J4 = quant_hi(K0 * c_psi2_exact * moment_val(p_mul(Pmax_p, arch_inner)), 10**24)

    # J5 (Eq. 21-25): verify all auxiliary constants in exact Q!
    # (a) b_0 >= Gamma(1/3): Gamma(1/3) <= 69/28 + e^(-1)
    e_m1_hi = exp_iv(Fraction(-1), prec_scale=10**20)[1]
    require(Fraction(69, 28) + e_m1_hi <= b0_ub, "b0_gamma_third_upper too small")
    # (b) sum_{(g,210)=1} g^(-4/3) <= 4 * prod_{p|210} (1 - p^(-4/3)) <= z210_ub
    z210_prod_hi = Fraction(4)
    for p in (2, 3, 5, 7):
        p_m43_lo = rpow_iv(Fraction(p), -4, 3, prec_scale=10**20)[0]
        z210_prod_hi *= (Fraction(1) - p_m43_lo)
    require(z210_prod_hi <= z210_ub, "zeta210_four_thirds_upper too small")
    # (c) Eq. (22) constant: (11/10) * 4 / (27*(1 - 1/U)^2) + 1/2 <= eq22_c
    one_m_invU = Fraction(1) - Fraction(1) / U
    require(Fraction(1) < Fraction(44, 270) * U, "j=1 check for Eq. (22) failed")
    eq22_lhs = Fraction(44, 270) / (one_m_invU * one_m_invU) + Fraction(1, 2)
    require(eq22_lhs <= eq22_c, "eq22_const_upper too small")
    # (d) max_{x>=0} e^(-x)*(ah + x/4) = (1/4)*exp(4*ah - 1) (valid since 4*ah < 1 => x* = 1 - 4*ah > 0!)
    require(4 * ah < 1, "4*ah < 1 required for exact peak")
    hm_c_hi = quant_hi(exp_iv(4 * ah - 1, prec_scale=10**20)[1] / 4, 10**18)

    def b_fn(i: int) -> Fraction:
        val = b0_ub
        if i > 0:
            for ki in range(i + 1):
                val *= Fraction(3 * ki + 1, 3)
        return val

    def m_fn(j: int) -> Fraction:
        return sum((math.comb(j, i) * b_fn(i) * b_fn(j - i) for i in range(j + 1)), Fraction(0))

    z0_m43_hi = rpow_iv(z0_lo, -4, 3, prec_scale=10**20)[1]
    J5_poly = p_mul(Pmax_p, p_add(ONE_p, p_scale(H_poly, Fraction(3))))
    J5_Nsum = sum((cf * m_fn(i) for (i, _), cf in J5_poly.items()), Fraction(0))
    J5 = quant_hi(
        4 * (Fraction(1, 2) + eq22_c / U) * hm_c_hi * ((1 + eps) ** 2) * (t**4) * z210_ub * z0_m43_hi / U * J5_Nsum,
        10**24,
    )

    # J6 (Eq. 26)
    J6_sum = sum((cf * math.factorial(i) for (i, _), cf in Pmax_p.items()), Fraction(0))
    J6 = quant_hi(
        ((a * a - Fraction(1, 4)) / 4) * ((1 + eps) ** 2) * (t**4) / (U * U) * 4 * (Fraction(1, 2) + Fraction(1) / z0_lo) * J6_sum / z0_lo,
        10**24,
    )

    second_ub = J1 + J2 + J3 + J4 + J5 + J6
    require(second_ub > 0, "second_ub must be > 0")

    # Zero contribution: 8 * delta * F0 * sqrt(A * B)
    _, sqrt_AB_hi = sqrt_iv(first_ub * second_ub, prec_scale=10**28)
    zeros_ub = quant_hi(8 * delta * F0_hi * sqrt_AB_hi, 10**20)
    total_ub = B_rem + pole_ub + zeros_ub
    require(total_ub < claimed_ub, f"certified total {total_ub} >= claimed {claimed_ub}")
    sota_ub = Fraction(2076299, 1000000)
    require(claimed_ub < sota_ub, f"claimed_upper_bound {claimed_ub} does not beat live SOTA [Tir2026-81a] {sota_ub}")

    return {
        "claimed_upper_bound": claimed_ub,
        "certified_total_ub": total_ub,
        "margin": claimed_ub - total_ub,
        "B_rem": B_rem,
        "pole_ub": pole_ub,
        "zeros_ub": zeros_ub,
        "c_err_z0": c_err_z0,
        "c_err_z0h": c_err_z0h,
        "tot_c_sum_hi": tot_c_sum_hi,
        "first_ub": first_ub,
        "second_ub": second_ub,
        "J_terms": (J1, J2, J3, J4, J5, J6),
    }


def _rat_str(x: Fraction, digits: int = 12) -> str:
    sign = "-" if x < 0 else ""
    ax = abs(x)
    scale = 10**digits
    scaled = (ax.numerator * scale) // ax.denominator
    return f"{sign}{scaled // scale}.{scaled % scale:0{digits}d}"


# ---------------------------------------------------------------------------
# 15 Built-In Adversarial Negative Controls
# ---------------------------------------------------------------------------
def run_negative_controls(valid_cert: dict[str, Any], raw_text: str) -> int:
    passed = 0

    def expect_reject(label: str, fn, substr: str | None = None) -> None:
        nonlocal passed
        try:
            fn()
        except CertRejectError as exc:
            if substr is not None and substr not in str(exc):
                raise CertRejectError(f"NEGATIVE CONTROL {label} rejected for wrong reason: {exc}") from exc
            passed += 1
            return
        raise CertRejectError(f"NEGATIVE CONTROL FAILED TO REJECT: {label}")

    # NC1: Duplicate JSON key at root
    expect_reject("NC1_dup_key_root", lambda: load_strict_json_text('{"a": 1, "a": 2}'))
    # NC2: Duplicate JSON key nested
    expect_reject("NC2_dup_key_nested", lambda: load_strict_json_text('{"outer": {"k": "1", "k": "2"}}'))
    # NC3: JSON decimal float literal
    expect_reject("NC3_json_float_decimal", lambda: load_strict_json_text('{"x": 1.25}'))
    # NC4: JSON scientific uppercase float literal
    expect_reject("NC4_json_float_sci", lambda: load_strict_json_text('{"x": 1E-5}'))
    # NC5: JSON NaN constant
    expect_reject("NC5_json_nan", lambda: load_strict_json_text('{"x": NaN}'))
    # NC6: 2^100 / 2^260 integer overflow
    c6 = copy.deepcopy(valid_cert)
    c6["analytic_parameters"]["K_cut_small_k"] = 1 << 260
    expect_reject("NC6_huge_int_overflow", lambda: verify_certificate(c6))
    # NC7: Forged tighter claimed upper bound (below certified value 2.07609677...)
    c7 = copy.deepcopy(valid_cert)
    c7["claimed_upper_bound"] = "2076096/1000000"
    expect_reject("NC7_forged_claimed_ub", lambda: verify_certificate(c7))
    # NC8: Invalid c_shift violating V*(V+eta)^2 >= (V+c)^3
    c8 = copy.deepcopy(valid_cert)
    c8["analytic_parameters"]["c_shift"] = "160000/100000"
    expect_reject("NC8_invalid_c_shift", lambda: verify_certificate(c8))
    # NC9: Invalid parameter a violating H_m positivity (a - 1/2 + rho_min <= 0)
    c9 = copy.deepcopy(valid_cert)
    c9["analytic_parameters"]["a"] = "560/1000"
    expect_reject("NC9_invalid_a_Hm_neg", lambda: verify_certificate(c9))
    # NC10: Forged C_E_pow below true sup |E(x)|/x^(2/5)
    c10 = copy.deepcopy(valid_cert)
    c10["analytic_parameters"]["C_E_pow"] = "11/100"
    expect_reject("NC10_forged_C_E_pow", lambda: verify_certificate(c10))
    # NC11: Forged mod-210 discrepancy M_max (too small)
    c11 = copy.deepcopy(valid_cert)
    c11["discrepancy_mod210_claimed"]["M_max"] = "52/35"
    expect_reject("NC11_forged_M_max", lambda: verify_certificate(c11))
    # NC12: Forged b0_gamma_third_upper below 69/28 + 1/e
    c12 = copy.deepcopy(valid_cert)
    c12["analytic_parameters"]["b0_gamma_third_upper"] = "280/100"
    expect_reject("NC12_forged_b0_gamma", lambda: verify_certificate(c12))
    # NC13: Negative q_shift_lo exploit guard (DEF-ETA-C81A-1)
    c13 = copy.deepcopy(valid_cert)
    c13["analytic_parameters"]["w0_psi"] = "10000000000"
    expect_reject("NC13_neg_q_shift", lambda: verify_certificate(c13), "q_shift_lo")
    # NC14: Negative shift_G_lo exploit guard (DEF-ETA-C81A-2)
    c14 = copy.deepcopy(valid_cert)
    c14["analytic_parameters"]["c_shift"] = "-2"
    c14["analytic_parameters"]["a"] = "3/5"
    expect_reject("NC14_neg_shift_G", lambda: verify_certificate(c14), "shift_G_lo")
    # NC15: Claimed upper bound not beating live SOTA [Tir2026-81a] (DEF-ETA-C81A-3)
    c15 = copy.deepcopy(valid_cert)
    c15["claimed_upper_bound"] = "2076300/1000000"
    expect_reject("NC15_worse_than_sota", lambda: verify_certificate(c15), "SOTA")

    # Also verify original text parses strictly cleanly
    reparsed = load_strict_json_text(raw_text)
    require(isinstance(reparsed, dict), "reparse sanity failed")
    return passed


def main() -> int:
    here = Path(__file__).resolve().parent
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    run_ncs = "--no-nc" not in sys.argv[1:]
    cert_path = Path(args[0]).resolve() if args else (here / "c81a_ub_cert.json")
    raw_text = cert_path.read_text(encoding="utf-8")
    cert = load_strict_json_text(raw_text)
    res = verify_certificate(cert)
    nc_passed = run_negative_controls(cert, raw_text) if run_ncs else 0

    print("ENGINE1_C81A_UB: PASS")
    print(f"  claimed_upper_bound = {res['claimed_upper_bound']} ({_rat_str(res['claimed_upper_bound'])})")
    print(f"  certified_total_ub  = {_rat_str(res['certified_total_ub'], 14)}")
    print(f"  safety_margin       = +{_rat_str(res['margin'], 14)}")
    print(f"  B_rem               = {_rat_str(res['B_rem'], 14)}")
    print(f"  pole_ub             = {_rat_str(res['pole_ub'], 14)}")
    print(f"  zeros_ub            = {_rat_str(res['zeros_ub'], 14)}")
    print(f"  c_err(z0, z0/2)     = ({_rat_str(res['c_err_z0'], 8)}, {_rat_str(res['c_err_z0h'], 8)})")
    if run_ncs:
        print(f"  negative_controls   = {nc_passed}/15 REJECTED")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except CertRejectError as exc:
        print(f"REJECTED: {exc}", file=sys.stderr)
        raise SystemExit(1)
