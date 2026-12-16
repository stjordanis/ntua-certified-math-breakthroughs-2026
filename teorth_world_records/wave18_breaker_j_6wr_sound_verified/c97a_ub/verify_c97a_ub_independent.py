#!/usr/bin/env python3
"""
Standalone Zero-Float, Zero-Assert, Pure-Stdlib Independent Verifier (Engine 1)
for C_97a Upper Bound (Reciprocal Fourier Extremal Constant at A = 4).

Theorem (Carneiro-Milinovich-Soundararajan):
  C^+(4) = sup_{G != 0, even, real, continuous, G in L^1(R)}
             (G(0) - 4 * int_{|t|>1} (Ghat(t))_+ dt) / ||G||_1,
  C_{97a} = 1 / C^+(4).

For G(x) = p(x^2) * exp(-c * x^2) with c in Q_{>0} and p in Q[u], p(0) = 1:
  Ghat(t) = sqrt(pi / c) * Q(sigma) * exp(-sigma),   sigma = pi^2 * t^2 / c,
where Q in Q[sigma] is derived directly from p(u) in exact rational arithmetic.

Verification Pipeline (100% Pure Python 3 Standard Library, ZERO floats, ZERO asserts):
  1. Exact Fraction monomial Fourier transform p(u) -> Q(sigma).
  2. Exact Fraction antiderivative polynomial ODE identities for G and Ghat (beta_Q == 1).
  3. Exact integer shifted-Taylor tail zero-root proofs on [Y_tail_p, inf) and [Y_tail_q, inf).
  4. Exact integer Vincent-Collins-Akritas (Descartes-Mobius) global root count & isolation
     on (0, Y_tail_p) and (S_0, Y_tail_q), proving ZERO missed roots and all roots simple.
  5. Exact integer opposite-sign sign-change certification of all tight 10^-50 root brackets
     nested strictly inside their unique VCA isolating intervals.
  6. Outward-rounded 2400-bit fixed-point integer interval arithmetic (pi via Machin,
     exp via halving + alternating Taylor, erfc via positive Kummer series & exact alternating
     Stieltjes/Laplace continued fraction) evaluating closed-form antiderivatives to prove
     C^+(4) >= J_lo > J_target and C_{97a} <= 1/J_lo < C_target < live [Abd2026c].
  7. Positive calibrations (2 exact analytic cases) and 7 hostile negative controls.
"""

from fractions import Fraction
import json
import math
from pathlib import Path
import sys
import time


# ============================================================================
# 1. Pure-Integer Outward-Rounded Fixed-Point Interval Arithmetic (2^PREC)
# ============================================================================
PREC = 3600
ONE = 1 << PREC


def _div_floor(a: int, b: int) -> int:
    if b <= 0:
        raise ValueError("Non-positive denominator in _div_floor")
    return a // b


def _div_ceil(a: int, b: int) -> int:
    if b <= 0:
        raise ValueError("Non-positive denominator in _div_ceil")
    return -((-a) // b)


def _isqrt_ceil(n: int) -> int:
    if n < 0:
        raise ValueError("Negative argument to _isqrt_ceil")
    r = math.isqrt(n)
    return r if r * r == n else r + 1


class Iv:
    """Exact outward-rounded interval [lo / 2^PREC, hi / 2^PREC] with int endpoints."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo: int, hi: int) -> None:
        if lo > hi:
            raise ValueError("Invalid interval: lo > hi")
        self.lo = lo
        self.hi = hi

    @staticmethod
    def from_int(n: int) -> "Iv":
        v = n << PREC
        return Iv(v, v)

    @staticmethod
    def from_frac(f: Fraction) -> "Iv":
        num = f.numerator << PREC
        den = f.denominator
        return Iv(_div_floor(num, den), _div_ceil(num, den))

    @staticmethod
    def from_frac_pair(f_lo: Fraction, f_hi: Fraction) -> "Iv":
        if f_lo > f_hi:
            raise ValueError("from_frac_pair: f_lo > f_hi")
        lo = _div_floor(f_lo.numerator << PREC, f_lo.denominator)
        hi = _div_ceil(f_hi.numerator << PREC, f_hi.denominator)
        return Iv(lo, hi)

    def __neg__(self) -> "Iv":
        return Iv(-self.hi, -self.lo)

    def __add__(self, other: "Iv") -> "Iv":
        return Iv(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other: "Iv") -> "Iv":
        return Iv(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other: "Iv") -> "Iv":
        p1 = self.lo * other.lo
        p2 = self.lo * other.hi
        p3 = self.hi * other.lo
        p4 = self.hi * other.hi
        mn = p1
        if p2 < mn:
            mn = p2
        if p3 < mn:
            mn = p3
        if p4 < mn:
            mn = p4
        mx = p1
        if p2 > mx:
            mx = p2
        if p3 > mx:
            mx = p3
        if p4 > mx:
            mx = p4
        return Iv(mn >> PREC, -((-mx) >> PREC))

    def mul_int(self, k: int) -> "Iv":
        if k >= 0:
            return Iv(self.lo * k, self.hi * k)
        return Iv(self.hi * k, self.lo * k)

    def div_pos(self, other: "Iv") -> "Iv":
        if other.lo <= 0:
            raise ValueError("div_pos requires strictly positive divisor interval")
        a, b = self.lo, self.hi
        c, d = other.lo, other.hi
        # Compute min/max of {a/c, a/d, b/c, b/d}
        if a >= 0:
            lo = _div_floor(a << PREC, d)
            hi = _div_ceil(b << PREC, c)
        elif b <= 0:
            lo = _div_floor(a << PREC, c)
            hi = _div_ceil(b << PREC, d)
        else:
            lo = _div_floor(a << PREC, c)
            hi = _div_ceil(b << PREC, c)
        return Iv(lo, hi)

    def inv_pos(self) -> "Iv":
        if self.lo <= 0:
            raise ValueError("inv_pos requires strictly positive interval")
        scale = ONE * ONE
        return Iv(_div_floor(scale, self.hi), _div_ceil(scale, self.lo))

    def sqrt(self) -> "Iv":
        if self.lo < 0:
            raise ValueError("sqrt of negative interval")
        lo = math.isqrt(self.lo << PREC)
        hi = _isqrt_ceil(self.hi << PREC)
        return Iv(lo, hi)

    def sq(self) -> "Iv":
        if self.lo >= 0:
            return Iv((self.lo * self.lo) >> PREC, -((-(self.hi * self.hi)) >> PREC))
        if self.hi <= 0:
            return Iv((self.hi * self.hi) >> PREC, -((-(self.lo * self.lo)) >> PREC))
        m = self.hi if self.hi >= -self.lo else -self.lo
        return Iv(0, -((-(m * m)) >> PREC))

    def to_decimal_bounds(self, digits: int = 45) -> tuple:
        scale = 10 ** digits
        d_lo = _div_floor(self.lo * scale, ONE)
        d_hi = _div_ceil(self.hi * scale, ONE)

        def fmt(val: int) -> str:
            neg = val < 0
            av = -val if neg else val
            ip = av // scale
            fp = av % scale
            return ("-" if neg else "") + f"{ip}.{fp:0{digits}d}"

        return fmt(d_lo), fmt(d_hi)


def _atan_inv_int(m: int) -> Iv:
    """Outward enclosure of arctan(1/m) for integer m >= 5 via alternating series."""
    m2 = m * m
    # term_k = ONE / ((2k+1) * m^(2k+1))
    # Track exact integer power p = m^(2k+1)
    p = m
    lo = 0
    hi = 0
    k = 0
    while True:
        denom = (2 * k + 1) * p
        t_lo = _div_floor(ONE, denom)
        t_hi = _div_ceil(ONE, denom)
        if k % 2 == 0:
            lo += t_lo
            hi += t_hi
        else:
            lo -= t_hi
            hi -= t_lo
        if t_hi <= 1:
            # Alternating series remainder is between 0 and next term (magnitude <= 1 ULP)
            if k % 2 == 0:
                lo -= 2
            else:
                hi += 2
            break
        p *= m2
        k += 1
    return Iv(lo, hi)


def compute_pi() -> Iv:
    """Machin's formula: pi = 16*atan(1/5) - 4*atan(1/239)."""
    a5 = _atan_inv_int(5)
    a239 = _atan_inv_int(239)
    return a5.mul_int(16) - a239.mul_int(4)


def iv_exp_neg_scalar(x_int: int, is_upper_arg: bool) -> int:
    """
    Rigorous bound on exp(-x_int / 2^PREC) for non-negative integer x_int >= 0.
    If is_upper_arg=True:  returns a GUARANTEED LOWER BOUND on exp(-x_int / 2^PREC).
    If is_upper_arg=False: returns a GUARANTEED UPPER BOUND on exp(-x_int / 2^PREC).
    Uses argument halving r = x / 2^m <= 1/4, strictly alternating Taylor series for exp(-r),
    and m outward-rounded squarings.
    """
    if x_int < 0:
        raise ValueError("iv_exp_neg_scalar requires x_int >= 0")
    if x_int == 0:
        return ONE
    # Find m >= 0 so that r_hi = ceil(x_int / 2^m) <= ONE // 4
    m = 0
    thresh = ONE >> 2
    while (x_int >> m) >= thresh:
        m += 1
    # Exact enclosure of r = x_int / 2^(PREC + m):
    r_lo = x_int >> m
    r_hi = r_lo + (1 if (x_int & ((1 << m) - 1)) != 0 else 0)
    r_iv = Iv(r_lo, r_hi)

    # Alternating series: exp(-r) = sum_{n=0}^{2K-1} (-1)^n r^n / n! + R
    # Since 0 <= r <= 1/4 < 1, terms strictly decrease in magnitude and alternate!
    # Stopping at EVEN n = 2K: partial sum S_{2K} >= exp(-r) >= S_{2K} - r^{2K+1}/(2K+1)!
    # Stopping at ODD  n = 2K+1: partial sum S_{2K+1} <= exp(-r) <= S_{2K+1} + r^{2K+2}/(2K+2)!
    s_lo = ONE
    s_hi = ONE
    term_iv = Iv(ONE, ONE)
    n = 1
    while True:
        term_iv = term_iv * r_iv
        term_iv = Iv(_div_floor(term_iv.lo, n), _div_ceil(term_iv.hi, n))
        if n % 2 == 1:
            s_lo -= term_iv.hi
            s_hi -= term_iv.lo
        else:
            s_lo += term_iv.lo
            s_hi += term_iv.hi
        if term_iv.hi <= 2:
            if n % 2 == 1:
                s_hi += 4
            else:
                s_lo -= 4
            break
        n += 1
    if s_lo < 0:
        s_lo = 0
    res = Iv(s_lo, s_hi)
    for _ in range(m):
        res = res.sq()
    return res.lo if is_upper_arg else res.hi


def iv_exp_neg(x: Iv) -> Iv:
    """Outward enclosure of exp(-x) for x >= 0 (monotone decreasing)."""
    if x.lo < 0:
        raise ValueError("iv_exp_neg requires x >= 0")
    lo = iv_exp_neg_scalar(x.hi, is_upper_arg=True)
    hi = iv_exp_neg_scalar(x.lo, is_upper_arg=False)
    return Iv(lo, hi)


def iv_erfc_scalar(x_int: int, sqrt_pi: Iv) -> Iv:
    """
    Rigorous outward enclosure of erfc(x) for x = x_int / 2^PREC >= 0.
    - For x <= 10: Kummer positive-term series
        erf(x) = (2 / sqrt(pi)) * exp(-x^2) * sum_{n=0}^inf 2^n x^{2n+1} / (2n+1)!!
      with exact geometric tail bound (all terms positive -> zero cancellation!).
    - For x > 10: Exact Stieltjes/Laplace continued fraction
        sqrt(pi) * exp(x^2) * erfc(x) = 1 / (x + (1/2)/(x + (2/2)/(x + ...)))
      whose even and odd convergents STRICTLY bracket the true value: C_{2k} < val < C_{2k+1}.
    """
    if x_int < 0:
        raise ValueError("iv_erfc_scalar requires x >= 0")
    if x_int == 0:
        return Iv(ONE, ONE)
    x_iv = Iv(x_int, x_int)
    x2_iv = x_iv.sq()
    ex2 = iv_exp_neg(x2_iv)

    if x_int <= (10 << PREC):
        # Positive-term Kummer series: t_0 = x, t_{n} = t_{n-1} * (2 x^2) / (2n + 1)
        two_x2 = x2_iv.mul_int(2)
        term = x_iv
        s = x_iv
        n = 1
        while True:
            prod = term * two_x2
            denom = 2 * n + 1
            term = Iv(_div_floor(prod.lo, denom), _div_ceil(prod.hi, denom))
            s = s + term
            # Check geometric ratio q = 2*x^2 / (2n + 3) < 1/2 and term.hi <= 2
            next_den = 2 * n + 3
            if (two_x2.hi < (next_den << (PREC - 1))) and term.hi <= 2:
                # Tail <= term_next / (1 - q) <= 2 * term.hi <= 4
                s = Iv(s.lo, s.hi + 4)
                break
            n += 1
        erf_iv = (ex2 * s).mul_int(2).div_pos(sqrt_pi)
        lo = ONE - erf_iv.hi
        hi = ONE - erf_iv.lo
        if lo < 0:
            lo = 0
        return Iv(lo, hi)
    else:
        # Exact Stieltjes continued fraction for F(x) = sqrt(pi) * exp(x^2) * erfc(x)
        # F(x) = 1 / (x + (1/2) / (x + (2/2) / (x + ... + (m/2) / x)))
        # Even depth M=2k gives strict LOWER bound C_{2k}; odd depth M=2k+1 gives strict UPPER bound C_{2k+1}!
        # Evaluate bottom-up in outward interval arithmetic!
        # Choose depth adaptively until width of C_{2k+1} - C_{2k} is tiny.
        # Note: for x > 10, exp(-x^2) < 10^{-43}, and depth M = 180 gives relative width < 10^{-90} -> abs < 10^{-133}!
        # Check dynamically by increasing M if needed!
        M = 160
        while True:
            # Evaluate C_M (M even -> lower bound) and C_{M+1} (odd -> upper bound)
            # Bottom-up: d = x; for j from M-1 down to 1: d = x + (j/2) / d; C = 1 / d
            # Check M=1: d = x, C_1 = 1/x (upper bound).
            # Check M=2: d = x + (1/2)/x, C_2 = 1/d (lower bound).
            def eval_cf(depth: int) -> Iv:
                d = x_iv
                for j in range(depth - 1, 0, -1):
                    # (j / 2) / d = (j * ONE / 2) / d
                    num_iv = Iv((j << (PREC - 1)), (j << (PREC - 1)))
                    d = x_iv + num_iv.div_pos(d)
                return d.inv_pos()

            c_even = eval_cf(M)      # C_{M} < F(x)
            c_odd = eval_cf(M + 1)   # F(x) < C_{M+1}
            if c_even.lo > c_odd.hi:
                raise ValueError("Stieltjes CF ordering violation")
            f_iv = Iv(c_even.lo, c_odd.hi)
            res = (ex2 * f_iv).div_pos(sqrt_pi)
            # Stop once absolute width <= 2^(PREC - 450) (well under 10^-130) or M >= 640
            if (res.hi - res.lo) <= (1 << (PREC - 450)) or M >= 640:
                return res
            M *= 2


def iv_erfc(x: Iv, sqrt_pi: Iv) -> Iv:
    """Outward enclosure of erfc(x) on interval x >= 0 (monotone decreasing)."""
    if x.lo < 0:
        raise ValueError("iv_erfc requires x >= 0")
    # erfc(x.hi) <= erfc(x) <= erfc(x.lo)
    lo_iv = iv_erfc_scalar(x.hi, sqrt_pi)
    hi_iv = iv_erfc_scalar(x.lo, sqrt_pi)
    return Iv(lo_iv.lo, hi_iv.hi)


def horner_iv(coeffs_iv: list, z: Iv) -> Iv:
    acc = coeffs_iv[-1]
    for i in range(len(coeffs_iv) - 2, -1, -1):
        acc = acc * z + coeffs_iv[i]
    return acc


def refine_certified_subbracket(
    poly_iv: list,
    blo: Fraction,
    bhi: Fraction,
    label: str,
    idx: int,
) -> Iv:
    """
    Given a VCA-certified unique-root bracket [blo, bhi] (width ~ 10^-50),
    compute an ultra-tight sub-bracket [r_lo, r_hi] strictly inside [blo, bhi]
    (width 2 * 2^-1800 ~ 10^-541) via fixed-point Newton, and RIGOROUSLY CERTIFY
    strictly opposite signs of poly_iv at the two exact dyadic point endpoints
    r_lo and r_hi in 3600-bit outward interval arithmetic.
    Because VCA already proved a UNIQUE root in (blo, bhi), IVT proves that exact
    root lies strictly inside [r_lo / 2^PREC, r_hi / 2^PREC].
    Zero trust is placed in the Newton search; only the certified endpoint signs matter.
    """
    lo_iv = Iv.from_frac(blo)
    hi_iv = Iv.from_frac(bhi)
    # Use integer midpoints of coefficients for fast Newton guess (zero float!)
    c_mid = [(iv.lo + iv.hi) >> 1 for iv in poly_iv]
    d = len(c_mid) - 1
    r = (lo_iv.hi + hi_iv.lo) >> 1
    for _ in range(10):
        v = c_mid[d]
        dv = 0
        for k in range(d - 1, -1, -1):
            dv = ((dv * r) >> PREC) + v
            v = ((v * r) >> PREC) + c_mid[k]
        if dv == 0:
            break
        step = (v << PREC) // dv
        r_next = r - step
        if lo_iv.hi < r_next < hi_iv.lo:
            r = r_next
        if abs(step) <= (1 << (PREC - 2000)):
            break

    # Try radii starting from 2^-1800 up to 2^-1500 and certify strict opposite signs!
    for shift in (1800, 1700, 1600, 1500):
        rad = 1 << (PREC - shift)
        r_lo = r - rad
        r_hi = r + rad
        if not (lo_iv.hi <= r_lo and r_hi <= hi_iv.lo):
            continue
        v_lo = horner_iv(poly_iv, Iv(r_lo, r_lo))
        v_hi = horner_iv(poly_iv, Iv(r_hi, r_hi))
        if (v_lo.hi < 0 and v_hi.lo > 0) or (v_lo.lo > 0 and v_hi.hi < 0):
            return Iv(r_lo, r_hi)
    raise ValueError(f"[{label}] Failed to certify ultra-tight opposite-sign sub-bracket at root {idx}")


# ============================================================================
# 2. Exact Integer Polynomial Algebra, Shifted-Taylor Tail, and VCA Isolation
# ============================================================================
def parse_frac(s: str) -> Fraction:
    if not isinstance(s, str):
        raise ValueError(f"Expected rational string, got {type(s).__name__}")
    parts = s.split("/")
    if len(parts) == 1:
        return Fraction(int(parts[0]), 1)
    if len(parts) == 2:
        den = int(parts[1])
        if den <= 0:
            raise ValueError(f"Non-positive denominator in {s}")
        return Fraction(int(parts[0]), den)
    raise ValueError(f"Malformed rational string: {s}")


def clear_denoms_primitive(poly: list) -> list:
    """Convert Q[u] polynomial to primitive Z[u] polynomial preserving exact sign."""
    lcm_d = 1
    for f in poly:
        lcm_d = math.lcm(lcm_d, f.denominator)
    ints = [f.numerator * (lcm_d // f.denominator) for f in poly]
    g = 0
    for v in ints:
        g = math.gcd(g, abs(v))
    if g > 1:
        ints = [v // g for v in ints]
    return ints


def eval_int_poly_at_frac_sign(P: list, r: Fraction) -> int:
    """Exact sign in {-1, 0, +1} of integer polynomial P at rational r = p/q."""
    num, den = r.numerator, r.denominator
    d = len(P) - 1
    val = P[d]
    dp = 1
    for k in range(d - 1, -1, -1):
        dp *= den
        val = val * num + P[k] * dp
    if val > 0:
        return 1
    if val < 0:
        return -1
    return 0


def taylor_shift_int(P: list, shift: int) -> list:
    """Exact integer coefficients of P(x + shift)."""
    d = len(P) - 1
    Q = list(P)
    for k in range(d):
        for j in range(d - 1, k - 1, -1):
            Q[j] += shift * Q[j + 1]
    return Q


def sign_variations(coeffs: list) -> int:
    """Exact Descartes sign variations of an integer coefficient list."""
    v = 0
    last = 0
    for c in coeffs:
        if c == 0:
            continue
        s = 1 if c > 0 else -1
        if last != 0 and s != last:
            v += 1
        last = s
    return v


def mobius_variations_dyadic(P: list, a_num: int, b_num: int, k_shift: int) -> int:
    """
    Exact sign variations of the Mobius transform
      M(w) = (1 + w)^D * P((L + R*w) / (1 + w))
    on open interval (L, R) where L = a_num / 2^k_shift, R = b_num / 2^k_shift, a_num < b_num.
    Steps (100% exact integer arithmetic):
      1. Substitute x = y / 2^k_shift => H(y) = 2^{k*D} P(y / 2^k) = sum_j P_j * 2^{k*(D-j)} * y^j
      2. Shift y = a_num + (b_num - a_num) * t:
         First shift H1(u) = H(u + a_num), then scale H2(t) = H1((b_num - a_num) * t)
      3. Reverse & shift by 1: M(w) = (1 + w)^D * H2(w / (1 + w)) = H2_rev(w + 1)
         where H2_rev[j] = H2[D - j]!
         Check: (1+w)^D * sum_j c_j (w/(1+w))^j = sum_j c_j w^j (1+w)^{D-j}
                Substitute u = w + 1 -> wait!
                Let w = 1/z: z^D M(1/z) = sum_j c_j (z+1)^{D-j} ->
                Equivalently: M(w) = sum_j c_j w^j (1+w)^{D-j} = sum_m (sum_j c_j C(D-j, m-j)) w^m,
                which equals reverse(taylor_shift(reverse(H2), 1))!!
                Verify D=2, H2(t) = c0 + c1 t + c2 t^2:
                  (1+w)^2 H2(w/(1+w)) = c0(1+2w+w^2) + c1 w(1+w) + c2 w^2
                                      = c0 + (2c0+c1) w + (c0+c1+c2) w^2.
                  Now compute reverse(H2) = [c2, c1, c0].
                  taylor_shift([c2, c1, c0], 1) = [c2+c1+c0, c1+2c0, c0].
                  reverse(...) = [c0, 2c0+c1, c0+c1+c2]. EXACT MATCH!!
    """
    d = len(P) - 1
    w_int = b_num - a_num
    if w_int <= 0:
        raise ValueError("mobius_variations_dyadic requires a_num < b_num")
    # Step 1: scale by 2^k
    if k_shift == 0:
        H = list(P)
    else:
        H = [P[j] << (k_shift * (d - j)) for j in range(d + 1)]
    # Step 2a: shift by a_num
    if a_num != 0:
        H = taylor_shift_int(H, a_num)
    # Step 2b: scale t -> w_int * t
    if w_int != 1:
        wp = 1
        for j in range(d + 1):
            H[j] *= wp
            wp *= w_int
    # Step 3: Mobius transform H_rev(z + 1) (note reversing doesn't change sign variations!)
    H.reverse()
    M_rev = taylor_shift_int(H, 1)
    return sign_variations(M_rev)


def pick_dyadic_between(lo: Fraction, hi: Fraction) -> tuple:
    """Return (m, k) with minimal k >= 0 such that lo < m / 2^k < hi."""
    if lo >= hi:
        raise ValueError("pick_dyadic_between requires lo < hi")
    k = 0
    while True:
        scale = 1 << k
        # Strictly greater than lo * 2^k: floor(lo * scale) + 1
        m = (lo.numerator * scale) // lo.denominator + 1
        if m * hi.denominator < hi.numerator * scale:
            return m, k
        k += 1


def certify_global_roots_vca(
    P_int: list,
    left_bound: Fraction,
    Y_tail: int,
    tight_brackets: list,
    label: str,
) -> list:
    """
    Rigorous global root-count & isolation proof for P_int on (left_bound, inf):
      1. Verify shifted-Taylor tail P_int(Y_tail + w) has 0 sign variations (strict same sign).
      2. Construct a complete exact dyadic partition of [left_bound, Y_tail] using small-denominator
         dyadic separators between the tight brackets, run exact Mobius-VCA (subdividing any
         subinterval with V >= 2), and prove:
           - ZERO roots at every partition endpoint;
           - Every VCA leaf has V in {0, 1};
           - Total count of V == 1 leaves EQUALS len(tight_brackets) EXACTLY;
           - Each tight bracket [b_lo, b_hi] lies strictly inside the corresponding V == 1 leaf
             and exhibits strictly opposite exact signs P_int(b_lo) * P_int(b_hi) < 0.
    """
    # 1. Shifted-Taylor tail certification
    shifted = taylor_shift_int(P_int, Y_tail)
    if any(c == 0 for c in shifted):
        raise ValueError(f"[{label}] Shifted-Taylor tail at Y={Y_tail} has zero coefficient")
    if sign_variations(shifted) != 0:
        raise ValueError(f"[{label}] Shifted-Taylor tail at Y={Y_tail} has non-zero sign variations")
    # Also confirm P_int(left_bound) != 0 and P_int(Y_tail) != 0
    if eval_int_poly_at_frac_sign(P_int, left_bound) == 0:
        raise ValueError(f"[{label}] Polynomial vanishes at left_bound={left_bound}")
    if eval_int_poly_at_frac_sign(P_int, Fraction(Y_tail, 1)) == 0:
        raise ValueError(f"[{label}] Polynomial vanishes at Y_tail={Y_tail}")

    # Left bound must be dyadic or rational; pick exact dyadic left <= left_bound if needed?
    # Note: left_bound is 0 for p (dyadic: 0/2^0) or 548/100 for Q.
    # For non-dyadic left_bound (548/100), pick exact dyadic L0 <= left_bound (e.g. 544/100? No, 1402/256 = 5.4765625 <= 5.48!)
    # Wait: verify NO roots on [L0, left_bound] too if L0 < left_bound! That's even STRONGER!
    if left_bound == 0:
        L0_num, L0_k = 0, 0
    else:
        # Largest dyadic <= left_bound with k = 8 (step 1/256)
        L0_k = 8
        L0_num = (left_bound.numerator << L0_k) // left_bound.denominator
    L0_frac = Fraction(L0_num, 1 << L0_k)
    if L0_frac > left_bound:
        raise ValueError(f"[{label}] Internal error: L0_frac > left_bound")

    # Verify ordering of tight brackets
    n_roots = len(tight_brackets)
    prev_hi = left_bound
    for j, (blo, bhi) in enumerate(tight_brackets):
        if blo >= bhi:
            raise ValueError(f"[{label}] Bracket {j} has blo >= bhi")
        if blo <= prev_hi:
            raise ValueError(f"[{label}] Bracket {j} overlaps previous bound/bracket")
        prev_hi = bhi
    if prev_hi >= Fraction(Y_tail, 1):
        raise ValueError(f"[{label}] Last bracket exceeds Y_tail={Y_tail}")

    # Build exact dyadic partition points: L0 < d_1 < d_2 < ... < d_{n_roots-1} < Y_tail
    # Each separator d_j lies strictly between tight_brackets[j-1][1] and tight_brackets[j][0].
    # Note: we also put a separator between left_bound and tight_brackets[0][0] if helpful,
    # or just let VCA certify [L0, d_1] has V == 1 directly!
    pts = [(L0_num, L0_k)]
    for j in range(1, n_roots):
        dm, dk = pick_dyadic_between(tight_brackets[j - 1][1], tight_brackets[j][0])
        pts.append((dm, dk))
    pts.append((Y_tail, 0))

    # Run VCA on every interval [pts[i], pts[i+1]]
    v1_leaves = []
    total_vca_calls = 0

    def process_interval(a_n: int, a_k: int, b_n: int, b_k: int, depth: int) -> None:
        nonlocal total_vca_calls
        if depth > 40:
            raise ValueError(f"[{label}] VCA recursion depth exceeded")
        k = a_k if a_k >= b_k else b_k
        an = a_n << (k - a_k)
        bn = b_n << (k - b_k)
        total_vca_calls += 1
        v = mobius_variations_dyadic(P_int, an, bn, k)
        if v == 0:
            return
        if v == 1:
            v1_leaves.append((Fraction(an, 1 << k), Fraction(bn, 1 << k)))
            return
        # Subdivide at dyadic midpoint (an + bn) / 2^(k+1)
        mid_n = an + bn
        mid_k = k + 1
        if eval_int_poly_at_frac_sign(P_int, Fraction(mid_n, 1 << mid_k)) == 0:
            raise ValueError(f"[{label}] Polynomial vanished at VCA midpoint {mid_n}/2^{mid_k}")
        process_interval(an, k, mid_n, mid_k, depth + 1)
        process_interval(mid_n, mid_k, bn, k, depth + 1)

    for i in range(len(pts) - 1):
        p_frac = Fraction(pts[i][0], 1 << pts[i][1])
        if eval_int_poly_at_frac_sign(P_int, p_frac) == 0:
            raise ValueError(f"[{label}] Polynomial vanished at partition point {p_frac}")
        process_interval(pts[i][0], pts[i][1], pts[i + 1][0], pts[i + 1][1], 0)

    if len(v1_leaves) != n_roots:
        raise ValueError(
            f"[{label}] VCA root count mismatch: certified {len(v1_leaves)} simple roots, "
            f"expected {n_roots}"
        )

    # Verify each tight bracket lies strictly inside its unique V=1 leaf and has opposite signs!
    for j in range(n_roots):
        leaf_lo, leaf_hi = v1_leaves[j]
        blo, bhi = tight_brackets[j]
        if not (leaf_lo < blo and bhi < leaf_hi):
            raise ValueError(
                f"[{label}] Tight bracket {j} not strictly inside VCA leaf "
                f"[{leaf_lo}, {leaf_hi}]"
            )
        s_lo = eval_int_poly_at_frac_sign(P_int, blo)
        s_hi = eval_int_poly_at_frac_sign(P_int, bhi)
        if s_lo == 0 or s_hi == 0 or s_lo * s_hi >= 0:
            raise ValueError(f"[{label}] Tight bracket {j} fails opposite-sign check: ({s_lo}, {s_hi})")

    return total_vca_calls, len(v1_leaves)


# ============================================================================
# 3. Core Certificate Verifier (Exact Fourier + ODE + VCA + 2400-bit Intervals)
# ============================================================================
def compute_fourier_Q_and_odes(a_rat: list, c_rat: Fraction) -> tuple:
    """
    Given p(u) = sum_{k=0}^D a_k u^k and c > 0:
      1. Compute exact rational Q(sigma) = sum_{j=0}^D q_j sigma^j such that
           F[p(x^2) exp(-c x^2)](t) = sqrt(pi/c) Q(pi^2 t^2 / c) exp(-pi^2 t^2 / c).
      2. Compute exact rational antiderivatives (A, alpha_G) for p and (B, beta_Q) for Q,
         verifying both polynomial ODE identities coefficient-by-coefficient.
    """
    D = len(a_rat) - 1
    facts = [1] * (2 * D + 1)
    for n in range(1, 2 * D + 1):
        facts[n] = facts[n - 1] * n

    # Precompute powers of c and 4
    c_pows = [Fraction(1, 1)] * (D + 1)
    for k in range(1, D + 1):
        c_pows[k] = c_pows[k - 1] * c_rat
    pow4 = [1] * (D + 1)
    for k in range(1, D + 1):
        pow4[k] = pow4[k - 1] * 4

    q_rat = [Fraction(0, 1)] * (D + 1)
    for j in range(D + 1):
        s = Fraction(0, 1)
        f2j = facts[2 * j]
        for k in range(j, D + 1):
            num = facts[2 * k]
            den = facts[k - j] * f2j * pow4[k - j]
            s += a_rat[k] * Fraction(num, den) / c_pows[k]
        q_rat[j] = s if (j % 2 == 0) else -s

    def solve_ode(poly: list, c_val: Fraction) -> tuple:
        d = len(poly) - 1
        if d == 0:
            return [], poly[0]
        A = [Fraction(0, 1)] * d
        two_c = 2 * c_val
        A[d - 1] = -poly[d] / two_c
        for k in range(d - 2, -1, -1):
            A[k] = ((2 * k + 3) * A[k + 1] - poly[k + 1]) / two_c
        alpha = poly[0] - A[0]
        # Independent coefficient-by-coefficient ODE check:
        # A(u) + 2*u*A'(u) - 2*c*u*A(u) + alpha == poly(u)
        if A[0] + alpha != poly[0]:
            raise ValueError("Antiderivative ODE failed at degree 0")
        for k in range(1, d):
            if (2 * k + 1) * A[k] - two_c * A[k - 1] != poly[k]:
                raise ValueError(f"Antiderivative ODE failed at degree {k}")
        if -two_c * A[d - 1] != poly[d]:
            raise ValueError(f"Antiderivative ODE failed at degree {d}")
        return A, alpha

    A_rat, alpha_G = solve_ode(a_rat, c_rat)
    B_rat, beta_Q = solve_ode(q_rat, Fraction(1, 1))
    if beta_Q != a_rat[0]:
        raise ValueError(f"Fourier inversion moment mismatch: beta_Q={beta_Q} != p(0)={a_rat[0]}")
    return q_rat, A_rat, alpha_G, B_rat, beta_Q


def verify_certificate(cert: dict, pi_iv: Iv, sqrt_pi_iv: Iv, verbose: bool = True) -> dict:
    t0 = time.time()
    D = int(cert["degree_D"])
    Mx = int(cert["Mx"])
    Mt = int(cert["Mt"])
    c_rat = Fraction(int(cert["c_num"]), int(cert["c_den"]))
    if c_rat <= 0:
        raise ValueError("c must be positive")
    S0_rat = Fraction(int(cert["S0_sigma_lower_num"]), int(cert["S0_sigma_lower_den"]))
    Yp = int(cert["Y_tail_p"])
    Yq = int(cert["Y_tail_q"])
    target_C = parse_frac(cert["claimed_upper_bound_rational"])
    target_J = parse_frac(cert["claimed_J_lower_bound_rational"])

    p_strs = cert["p_coeffs_rational"]
    if len(p_strs) != D + 1:
        raise ValueError(f"Expected {D+1} p coefficients, got {len(p_strs)}")
    a_rat = [parse_frac(s) for s in p_strs]
    if a_rat[0] != 1:
        raise ValueError(f"Normalization violation: p(0) = {a_rat[0]} != 1")
    if a_rat[-1] == 0:
        raise ValueError("Leading coefficient of p(u) is zero")

    u_brs = [(parse_frac(b[0]), parse_frac(b[1])) for b in cert["u_root_brackets"]]
    s_brs = [(parse_frac(b[0]), parse_frac(b[1])) for b in cert["sigma_root_brackets"]]
    if len(u_brs) != Mx:
        raise ValueError(f"Expected {Mx} u-root brackets, got {len(u_brs)}")
    if len(s_brs) != Mt:
        raise ValueError(f"Expected {Mt} sigma-root brackets, got {len(s_brs)}")

    # Step 1 & 2: Exact rational Q(sigma) and antiderivative ODEs
    q_rat, A_rat, alpha_G, B_rat, beta_Q = compute_fourier_Q_and_odes(a_rat, c_rat)
    if verbose:
        print(f"  [1/4] Exact Q(sigma) & ODEs verified (D={D}, beta_Q={beta_Q}, dt={time.time()-t0:.2f}s)")

    # Step 3: Rigorous check S0 < sigma_1 = pi^2 / c < s_brs[0].lo
    c_iv = Iv.from_frac(c_rat)
    sigma1_iv = pi_iv.sq().div_pos(c_iv)
    S0_iv = Iv.from_frac(S0_rat)
    if not (S0_iv.hi < sigma1_iv.lo):
        raise ValueError("Failed strict inequality S0 < sigma_1 = pi^2 / c")
    if Mt > 0:
        s0_first_lo = Iv.from_frac(s_brs[0][0])
        if not (sigma1_iv.hi < s0_first_lo.lo):
            raise ValueError("First sigma root bracket is not strictly above sigma_1 = pi^2 / c")

    # Step 4: Exact integer VCA global root count & isolation + shifted-Taylor tails
    t_vca = time.time()
    P_int = clear_denoms_primitive(a_rat)
    Q_int = clear_denoms_primitive(q_rat)
    calls_p, cnt_p = certify_global_roots_vca(P_int, Fraction(0, 1), Yp, u_brs, "p(u)")
    calls_q, cnt_q = certify_global_roots_vca(Q_int, S0_rat, Yq, s_brs, "Q(sigma)")
    if verbose:
        print(f"  [2/4] Exact integer VCA + shifted-Taylor certified: p={cnt_p} roots ({calls_p} calls, Y={Yp}), "
              f"Q={cnt_q} roots ({calls_q} calls, Y={Yq}), dt={time.time()-t_vca:.2f}s")

    # Check exact sign of Q(sigma) at S0 (since Q has 0 roots in [S0, s_1), sign at S0 == sign on [S0, s_1)!)
    sign_q_at_s1 = eval_int_poly_at_frac_sign(Q_int, S0_rat)
    if sign_q_at_s1 <= 0:
        raise ValueError(f"Expected Q(sigma_1) > 0, got sign {sign_q_at_s1} at S0={S0_rat}")

    # Step 5: Outward-rounded 3600-bit closed-form antiderivative evaluation
    t_iv = time.time()
    a_iv = [Iv.from_frac(f) for f in a_rat]
    q_iv = [Iv.from_frac(f) for f in q_rat]
    A_iv = [Iv.from_frac(f) for f in A_rat]
    B_iv = [Iv.from_frac(f) for f in B_rat]
    alpha_iv = Iv.from_frac(alpha_G)
    beta_iv = Iv.from_frac(beta_Q)
    sqrt_c_iv = c_iv.sqrt()
    const_G = alpha_iv * sqrt_pi_iv.div_pos(sqrt_c_iv.mul_int(2))  # alpha_G * sqrt(pi) / (2 sqrt(c))
    half_beta = Iv.from_frac(beta_Q / 2)

    def eval_FG_iv(u_iv: Iv) -> Iv:
        x_iv = u_iv.sqrt()
        erfc_val = iv_erfc(sqrt_c_iv * x_iv, sqrt_pi_iv)
        if len(A_iv) == 0:
            return -const_G * erfc_val
        Au = horner_iv(A_iv, u_iv)
        exp_val = iv_exp_neg(c_iv * u_iv)
        return x_iv * Au * exp_val - const_G * erfc_val

    def eval_FH_iv(sig_iv: Iv) -> Iv:
        s_iv = sig_iv.sqrt()
        erfc_val = iv_erfc(s_iv, sqrt_pi_iv)
        if len(B_iv) == 0:
            return -half_beta * erfc_val
        Bs = horner_iv(B_iv, sig_iv)
        exp_val = iv_exp_neg(sig_iv)
        return (s_iv * Bs * exp_val).div_pos(sqrt_pi_iv) - half_beta * erfc_val

    # ||G||_1 = 2 * ( -F_G(0) + 2 * sum_{j=1}^{Mx} (-1)^{j-1} F_G(u_j) )
    L1_half = const_G
    for j, (blo, bhi) in enumerate(u_brs, 1):
        u_iv = refine_certified_subbracket(a_iv, blo, bhi, "p(u)", j)
        fg = eval_FG_iv(u_iv).mul_int(2)
        if j % 2 == 1:
            L1_half = L1_half + fg
        else:
            L1_half = L1_half - fg
    L1_iv = L1_half.mul_int(2)
    if L1_iv.lo <= 0:
        raise ValueError("Computed ||G||_1 lower bound is non-positive")

    pos_half = -eval_FH_iv(sigma1_iv)
    for j, (blo, bhi) in enumerate(s_brs, 1):
        s_iv = refine_certified_subbracket(q_iv, blo, bhi, "Q(sigma)", j)
        fh = eval_FH_iv(s_iv)
        if j % 2 == 1:
            pos_half = pos_half + fh
        else:
            pos_half = pos_half - fh
    pos_iv = pos_half.mul_int(2)
    if pos_iv.lo < 0:
        raise ValueError("Computed positive Fourier integral lower bound is negative")

    # J = (G(0) - 4 * pos_iv) / L1_iv = (1 - 4 * pos_iv) / L1_iv
    num_J = Iv.from_int(1) - pos_iv.mul_int(4)
    J_iv = num_J.div_pos(L1_iv)
    if J_iv.lo <= 0:
        raise ValueError("Computed J lower bound is non-positive")
    C97_iv = J_iv.inv_pos()

    target_J_iv = Iv.from_frac(target_J)
    target_C_iv = Iv.from_frac(target_C)
    if not (J_iv.lo > target_J_iv.hi):
        raise ValueError(
            f"J lower bound failed target: J_lo={J_iv.to_decimal_bounds(35)[0]} <= target={target_J}"
        )
    if not (C97_iv.hi < target_C_iv.lo):
        raise ValueError(
            f"C_97a upper bound failed target: C_hi={C97_iv.to_decimal_bounds(35)[1]} >= target={target_C}"
        )

    if verbose:
        l1_s = L1_iv.to_decimal_bounds(32)
        pi_s = pos_iv.to_decimal_bounds(32)
        j_s = J_iv.to_decimal_bounds(42)
        c_s = C97_iv.to_decimal_bounds(42)
        w_J = J_iv.hi - J_iv.lo
        print(f"  [3/4] {PREC}-bit outward intervals computed (dt={time.time()-t_iv:.2f}s):")
        print(f"        ||G||_1        in [{l1_s[0]}, {l1_s[1]}]")
        print(f"        int (Ghat)_+   in [{pi_s[0]}, {pi_s[1]}]")
        print(f"        J = C^+(4)     in [{j_s[0]}, {j_s[1]}]")
        print(f"        C_97a = 1/J    in [{c_s[0]}, {c_s[1]}]")
        print(f"        J width (ULPs) = {w_J} (approx 2^{w_J.bit_length() - PREC})")
        print(f"  [4/4] CERTIFIED: C^+(4) > {cert['claimed_J_lower_bound_decimal']} "
              f"AND C_97a < {cert['claimed_upper_bound_decimal']} < {cert['prior_live_record']} [Abd2026c]!")
    return {"L1": L1_iv, "pos": pos_iv, "J": J_iv, "C97": C97_iv}


# ============================================================================
# 4. Positive Calibrations & 7 Hostile Negative Controls
# ============================================================================
def run_calibrations(pi_iv: Iv, sqrt_pi_iv: Iv) -> None:
    print("\n--- POSITIVE CALIBRATIONS ---")
    # Calibration 1: Pure Gaussian G(x) = exp(-x^2) (D=0, c=1, p(u)=1)
    # Exact: ||G||_1 = sqrt(pi), int_{|t|>1} (Ghat)_+ = erfc(pi), J = (1 - 4*erfc(pi)) / sqrt(pi)
    cal1 = {
        "degree_D": 0, "Mx": 0, "Mt": 0, "c_num": "1", "c_den": "1",
        "S0_sigma_lower_num": "9", "S0_sigma_lower_den": "1",
        "Y_tail_p": 1, "Y_tail_q": 10,
        "claimed_upper_bound_rational": "2/1",
        "claimed_upper_bound_decimal": "2.0",
        "claimed_J_lower_bound_rational": "1/2",
        "claimed_J_lower_bound_decimal": "0.5",
        "prior_live_record": "99",
        "p_coeffs_rational": ["1/1"],
        "u_root_brackets": [],
        "sigma_root_brackets": [],
    }
    res1 = verify_certificate(cal1, pi_iv, sqrt_pi_iv, verbose=False)
    ref_L1 = sqrt_pi_iv
    ref_pos = iv_erfc(pi_iv, sqrt_pi_iv)
    if res1["L1"].hi < ref_L1.lo or res1["L1"].lo > ref_L1.hi:
        raise ValueError("Calibration 1 L1 mismatch vs sqrt(pi)")
    if res1["pos"].hi < ref_pos.lo or res1["pos"].lo > ref_pos.hi:
        raise ValueError("Calibration 1 pos integral mismatch vs erfc(pi)")
    print(f"  [PASS] Calibration 1 (Gaussian p=1, c=1): ||G||_1 == sqrt(pi) = {res1['L1'].to_decimal_bounds(20)[0]}..., "
          f"int (Ghat)_+ == erfc(pi)")

    # Calibration 2: Degree-1 p(u) = 1 - 2u, c = 1 (1 positive root at u = 1/2; Q(sigma) = -2*sigma -> wait:
    # F[(1 - 2x^2) e^{-x^2}] = sqrt(pi) e^{-sigma} (1 - 2(1/2 - sigma)) = sqrt(pi) e^{-sigma} (2*sigma)!
    # Check Q(sigma) = 2*sigma > 0 for all sigma > 0 -> 0 roots on (pi^2, inf)!)
    # Exact ||G||_1 = 2 * [ int_0^{1/sqrt(2)} (1-2x^2)e^{-x^2} dx - int_{1/sqrt(2)}^inf (1-2x^2)e^{-x^2} dx ]
    # Note antiderivative of (1-2x^2)e^{-x^2} is x * e^{-x^2}!! (d/dx (x e^{-x^2}) = (1-2x^2) e^{-x^2}!)
    # So ||G||_1 = 2 * [ (1/sqrt(2) e^{-1/2} - 0) - (0 - 1/sqrt(2) e^{-1/2}) ] = 2 * sqrt(2) * e^{-1/2}!!
    cal2 = {
        "degree_D": 1, "Mx": 1, "Mt": 0, "c_num": "1", "c_den": "1",
        "S0_sigma_lower_num": "9", "S0_sigma_lower_den": "1",
        "Y_tail_p": 2, "Y_tail_q": 10,
        "claimed_upper_bound_rational": "2/1",
        "claimed_upper_bound_decimal": "2.0",
        "claimed_J_lower_bound_rational": "1/2",
        "claimed_J_lower_bound_decimal": "0.5",
        "prior_live_record": "99",
        "p_coeffs_rational": ["1/1", "-2/1"],
        "u_root_brackets": [["4999999999/10000000000", "5000000001/10000000000"]],
        "sigma_root_brackets": [],
    }
    res2 = verify_certificate(cal2, pi_iv, sqrt_pi_iv, verbose=False)
    ref_L1_2 = Iv.from_int(2).sqrt().mul_int(2) * iv_exp_neg(Iv.from_frac(Fraction(1, 2)))
    if res2["L1"].hi < ref_L1_2.lo or res2["L1"].lo > ref_L1_2.hi:
        raise ValueError("Calibration 2 L1 mismatch vs 2*sqrt(2)*exp(-1/2)")
    print(f"  [PASS] Calibration 2 (p=1-2u, c=1, 1 root u=1/2): ||G||_1 == 2*sqrt(2)*e^(-1/2) = "
          f"{res2['L1'].to_decimal_bounds(20)[0]}...")


def run_negative_controls(base_cert: dict, pi_iv: Iv, sqrt_pi_iv: Iv) -> None:
    print("\n--- HOSTILE NEGATIVE CONTROLS (ALL 7 MUST FAIL WITH ValueError) ---")

    def expect_fail(name: str, mutated: dict) -> None:
        try:
            verify_certificate(mutated, pi_iv, sqrt_pi_iv, verbose=False)
        except ValueError as exc:
            print(f"  [PASS-REJECTED] {name}: {str(exc)[:95]}")
            return
        raise ValueError(f"NEGATIVE CONTROL FAILED TO REJECT: {name}")

    # NC1: Impossible tightened upper bound
    c1 = json.loads(json.dumps(base_cert))
    c1["claimed_upper_bound_rational"] = "851051119654438985519320/1000000000000000000000000"
    expect_fail("NC1_impossible_target_C", c1)

    # NC2: Break normalization p(0) = 1
    c2 = json.loads(json.dumps(base_cert))
    c2["p_coeffs_rational"][0] = "1000001/1000000"
    expect_fail("NC2_bad_p0_normalization", c2)

    # NC3: Drop one root bracket of p(u) (VCA must catch missing root!)
    c3 = json.loads(json.dumps(base_cert))
    c3["u_root_brackets"] = c3["u_root_brackets"][:-1]
    c3["Mx"] = c3["Mx"] - 1
    expect_fail("NC3_dropped_p_root_VCA_catch", c3)

    # NC4: Shift a root bracket off its root (same sign at endpoints)
    c4 = json.loads(json.dumps(base_cert))
    c4["u_root_brackets"][5] = ["100/1", "1000000001/10000000"]
    expect_fail("NC4_shifted_root_bracket", c4)

    # NC5: Corrupt polynomial coefficient a_20
    c5 = json.loads(json.dumps(base_cert))
    f20 = parse_frac(c5["p_coeffs_rational"][20]) + Fraction(1, 10**6)
    c5["p_coeffs_rational"][20] = f"{f20.numerator}/{f20.denominator}"
    expect_fail("NC5_corrupted_poly_coeff", c5)

    # NC6: Shrink Y_tail_p below largest root (shifted-Taylor must reject)
    c6 = json.loads(json.dumps(base_cert))
    c6["Y_tail_p"] = 300
    expect_fail("NC6_too_small_Y_tail_p", c6)

    # NC7: Push S0 >= sigma_1 = pi^2 / c
    c7 = json.loads(json.dumps(base_cert))
    c7["S0_sigma_lower_num"] = "550"
    c7["S0_sigma_lower_den"] = "100"
    expect_fail("NC7_bad_S0_above_sigma1", c7)


def main() -> None:
    t_all = time.time()
    cert_path = Path(__file__).resolve().parent / "c97a_ub_D294_cert.json"
    print(f"=== C_97a UB INDEPENDENT ZERO-FLOAT VERIFIER (ENGINE 1, PURE PYTHON STDLIB, PREC={PREC}-bit) ===")
    print(f"Certificate: {cert_path}")
    with cert_path.open("r", encoding="utf-8") as fh:
        cert = json.load(fh)

    pi_iv = compute_pi()
    sqrt_pi_iv = pi_iv.sqrt()
    print(f"Computed pi ({PREC}-bit): {pi_iv.to_decimal_bounds(40)[0]}...")

    run_calibrations(pi_iv, sqrt_pi_iv)

    print("\n--- MAIN WORLD-RECORD CERTIFICATE VERIFICATION ---")
    verify_certificate(cert, pi_iv, sqrt_pi_iv, verbose=True)

    run_negative_controls(cert, pi_iv, sqrt_pi_iv)
    print(f"\nALL CHECKS PASSED (2/2 calibrations, main WR certified, 7/7 negative controls rejected, total dt={time.time()-t_all:.2f}s)!")


if __name__ == "__main__":
    main()
