"""
Wave-18 Hostile Referee #10B: Minimal Zero-Float, Zero-Assert
Arbitrary-Precision Outward-Rounded Dyadic Interval Arithmetic Library.

Strictly pure Python 3 standard library (no floats, no assert statements).
Represents an interval [lo / 2^prec, hi / 2^prec] with exact Python ints lo <= hi.
"""

import json
from fractions import Fraction
from math import isqrt
from pathlib import Path


class VerificationError(RuntimeError):
    """Explicit runtime failure that cannot be stripped by python3 -O."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def _reject_float(s: str):
    raise VerificationError(f"JSON float literal forbidden: {s!r}")


def _reject_constant(s: str):
    raise VerificationError(f"JSON non-finite constant forbidden: {s!r}")


def _no_dup_pairs(pairs: list[tuple[str, object]]) -> dict[str, object]:
    out: dict[str, object] = {}
    for k, v in pairs:
        if k in out:
            raise VerificationError(f"Duplicate JSON key forbidden: {k!r}")
        out[k] = v
    return out


def load_strict_json(path: Path) -> object:
    """Parse JSON rejecting all float literals, NaN/Inf, and duplicate keys."""
    raw = path.read_text(encoding="utf-8")
    return json.loads(
        raw,
        parse_float=_reject_float,
        parse_constant=_reject_constant,
        object_pairs_hook=_no_dup_pairs,
    )


def parse_exact_frac(val: object, label: str = "value") -> Fraction:
    """Parse a strict rational string 'p/q' or integer string/int, forbidding floats/decimals."""
    if isinstance(val, bool):
        raise VerificationError(f"{label}: bool not allowed as rational")
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, str):
        s = val.strip()
        require("." not in s and "e" not in s.lower(), f"{label}: decimal/float notation forbidden: {s!r}")
        if "/" in s:
            parts = s.split("/")
            require(len(parts) == 2, f"{label}: malformed fraction {s!r}")
            num = int(parts[0])
            den = int(parts[1])
            require(den > 0, f"{label}: non-positive denominator in {s!r}")
            return Fraction(num, den)
        return Fraction(int(s), 1)
    raise VerificationError(f"{label}: unsupported rational type {type(val).__name__}")


def div_floor(a: int, b: int) -> int:
    require(b > 0, "div_floor requires positive denominator")
    return a // b


def div_ceil(a: int, b: int) -> int:
    require(b > 0, "div_ceil requires positive denominator")
    return -((-a) // b)


class IV:
    __slots__ = ("lo", "hi", "prec")

    def __init__(self, lo: int, hi: int, prec: int) -> None:
        require(isinstance(lo, int) and isinstance(hi, int) and isinstance(prec, int),
                "IV endpoints and prec must be int")
        require(prec >= 16, "IV prec must be >= 16")
        require(lo <= hi, f"Inverted interval: lo={lo} > hi={hi}")
        self.lo = lo
        self.hi = hi
        self.prec = prec

    @classmethod
    def from_int(cls, n: int, prec: int) -> "IV":
        require(isinstance(n, int), "from_int requires int")
        v = n << prec
        return cls(v, v, prec)

    @classmethod
    def from_frac(cls, f: Fraction, prec: int) -> "IV":
        require(isinstance(f, Fraction), "from_frac requires Fraction")
        num = f.numerator << prec
        den = f.denominator
        return cls(div_floor(num, den), div_ceil(num, den), prec)

    def rescale(self, new_prec: int) -> "IV":
        if new_prec == self.prec:
            return self
        if new_prec > self.prec:
            sh = new_prec - self.prec
            return IV(self.lo << sh, self.hi << sh, new_prec)
        sh = self.prec - new_prec
        lo = self.lo >> sh
        hi = -((-self.hi) >> sh)
        return IV(lo, hi, new_prec)

    def __neg__(self) -> "IV":
        return IV(-self.hi, -self.lo, self.prec)

    def __add__(self, other: "IV") -> "IV":
        require(self.prec == other.prec, "IV precision mismatch in add")
        return IV(self.lo + other.lo, self.hi + other.hi, self.prec)

    def __sub__(self, other: "IV") -> "IV":
        require(self.prec == other.prec, "IV precision mismatch in sub")
        return IV(self.lo - other.hi, self.hi - other.lo, self.prec)

    def __mul__(self, other: "IV") -> "IV":
        require(self.prec == other.prec, "IV precision mismatch in mul")
        p = self.prec
        prods = (
            self.lo * other.lo,
            self.lo * other.hi,
            self.hi * other.lo,
            self.hi * other.hi,
        )
        lo = min(prods) >> p
        hi = -((-max(prods)) >> p)
        return IV(lo, hi, p)

    def mul_int(self, k: int) -> "IV":
        require(isinstance(k, int), "mul_int requires int")
        if k >= 0:
            return IV(self.lo * k, self.hi * k, self.prec)
        return IV(self.hi * k, self.lo * k, self.prec)

    def div_int(self, k: int) -> "IV":
        require(isinstance(k, int) and k != 0, "div_int requires nonzero int")
        if k > 0:
            return IV(div_floor(self.lo, k), div_ceil(self.hi, k), self.prec)
        ak = -k
        return IV(div_floor(-self.hi, ak), div_ceil(-self.lo, ak), self.prec)

    def __truediv__(self, other: "IV") -> "IV":
        require(self.prec == other.prec, "IV precision mismatch in div")
        require(other.lo > 0 or other.hi < 0, "Division by interval containing 0")
        p = self.prec
        lo_vals = []
        hi_vals = []
        for a in (self.lo, self.hi):
            num = a << p
            for b in (other.lo, other.hi):
                if b > 0:
                    lo_vals.append(div_floor(num, b))
                    hi_vals.append(div_ceil(num, b))
                else:
                    lo_vals.append(div_floor(-num, -b))
                    hi_vals.append(div_ceil(-num, -b))
        return IV(min(lo_vals), max(hi_vals), p)

    def abs_iv(self) -> "IV":
        if self.lo >= 0:
            return self
        if self.hi <= 0:
            return IV(-self.hi, -self.lo, self.prec)
        return IV(0, max(-self.lo, self.hi), self.prec)

    def max_zero(self) -> "IV":
        return IV(max(0, self.lo), max(0, self.hi), self.prec)

    def sqr(self) -> "IV":
        p = self.prec
        if self.lo >= 0:
            return IV((self.lo * self.lo) >> p, -((-(self.hi * self.hi)) >> p), p)
        if self.hi <= 0:
            return IV((self.hi * self.hi) >> p, -((-(self.lo * self.lo)) >> p), p)
        m = max(-self.lo, self.hi)
        return IV(0, -((-(m * m)) >> p), p)

    def pow_int(self, n: int) -> "IV":
        require(isinstance(n, int) and n >= 0, "pow_int requires n >= 0")
        if n == 0:
            return IV.from_int(1, self.prec)
        if n == 1:
            return self
        if n == 2:
            return self.sqr()
        if n % 2 == 0 and self.lo < 0 < self.hi:
            # Even power of interval straddling 0
            m = max(-self.lo, self.hi)
            pos = IV(0, m, self.prec)
            return pos.pow_int(n)
        res = IV.from_int(1, self.prec)
        base = self
        e = n
        while e > 0:
            if e & 1:
                res = res * base
            e >>= 1
            if e > 0:
                base = base.sqr()
        return res

    def sqrt(self) -> "IV":
        require(self.lo >= 0, "sqrt of negative interval")
        p = self.prec
        lo = isqrt(self.lo << p)
        hi_arg = self.hi << p
        s = isqrt(hi_arg)
        hi = s if s * s == hi_arg else s + 1
        return IV(lo, hi, p)

    def gt_frac(self, f: Fraction) -> bool:
        return self.lo * f.denominator > (f.numerator << self.prec)

    def ge_frac(self, f: Fraction) -> bool:
        return self.lo * f.denominator >= (f.numerator << self.prec)

    def lt_frac(self, f: Fraction) -> bool:
        return self.hi * f.denominator < (f.numerator << self.prec)

    def le_frac(self, f: Fraction) -> bool:
        return self.hi * f.denominator <= (f.numerator << self.prec)

    def gt_zero(self) -> bool:
        return self.lo > 0

    def lt_zero(self) -> bool:
        return self.hi < 0

    def overlaps(self, other: "IV") -> bool:
        require(self.prec == other.prec, "overlaps precision mismatch")
        return self.lo <= other.hi and other.lo <= self.hi

    def decimal_bounds(self, digits: int = 30) -> tuple[str, str]:
        scale = 10 ** digits
        lo_d = div_floor(self.lo * scale, 1 << self.prec)
        hi_d = div_ceil(self.hi * scale, 1 << self.prec)

        def fmt(val: int) -> str:
            neg = val < 0
            av = -val if neg else val
            ip = av // scale
            fp = av % scale
            s = f"{ip}.{fp:0{digits}d}"
            return "-" + s if neg else s

        return fmt(lo_d), fmt(hi_d)


_LOG2_CACHE: dict[int, IV] = {}
_PI_CACHE: dict[int, IV] = {}


def _atanh_inv_int(m: int, prec: int) -> IV:
    """Outward enclosure of atanh(1/m) = sum_{j>=0} 1 / ((2j+1) m^{2j+1}), m >= 3."""
    require(m >= 3, "atanh_inv_int requires m >= 3")
    wp = prec + 48
    m2 = m * m
    # term_j = 2^wp / m^{2j+1}
    lo_sum = 0
    hi_sum = 0
    # exact power tracking via scaled integers
    pow_lo = div_floor(1 << wp, m)
    pow_hi = div_ceil(1 << wp, m)
    j = 0
    while True:
        denom = 2 * j + 1
        t_lo = div_floor(pow_lo, denom)
        t_hi = div_ceil(pow_hi, denom)
        lo_sum += t_lo
        hi_sum += t_hi
        # Remainder <= (pow_hi / m^2) / (denom + 2) / (1 - 1/m^2)
        #           = pow_hi / ((denom + 2) * (m^2 - 1))
        rem_hi = div_ceil(pow_hi, (denom + 2) * (m2 - 1))
        if rem_hi <= 1:
            hi_sum += rem_hi
            break
        pow_lo = div_floor(pow_lo, m2)
        pow_hi = div_ceil(pow_hi, m2)
        j += 1
    return IV(lo_sum, hi_sum, wp).rescale(prec)


def iv_log2(prec: int) -> IV:
    if prec in _LOG2_CACHE:
        return _LOG2_CACHE[prec]
    # 2 = (4/3)^2 * (9/8): log(2) = 4*atanh(1/7) + 2*atanh(1/17)
    wp = prec + 32
    a7 = _atanh_inv_int(7, wp)
    a17 = _atanh_inv_int(17, wp)
    res = (a7.mul_int(4) + a17.mul_int(2)).rescale(prec)
    _LOG2_CACHE[prec] = res
    return res


def _atan_inv_int(m: int, prec: int) -> IV:
    """Outward enclosure of arctan(1/m) = sum_{j>=0} (-1)^j / ((2j+1) m^{2j+1}), m >= 5."""
    require(m >= 5, "atan_inv_int requires m >= 5")
    wp = prec + 48
    m2 = m * m
    lo_sum = 0
    hi_sum = 0
    pow_lo = div_floor(1 << wp, m)
    pow_hi = div_ceil(1 << wp, m)
    j = 0
    while True:
        denom = 2 * j + 1
        t_lo = div_floor(pow_lo, denom)
        t_hi = div_ceil(pow_hi, denom)
        if j % 2 == 0:
            lo_sum += t_lo
            hi_sum += t_hi
        else:
            lo_sum -= t_hi
            hi_sum -= t_lo
        if t_hi <= 1:
            # By alternating series theorem, remainder lies between 0 and next term.
            # Padding by +/- 2 covers both signs cleanly.
            lo_sum -= 2
            hi_sum += 2
            break
        pow_lo = div_floor(pow_lo, m2)
        pow_hi = div_ceil(pow_hi, m2)
        j += 1
    return IV(lo_sum, hi_sum, wp).rescale(prec)


def iv_pi(prec: int) -> IV:
    if prec in _PI_CACHE:
        return _PI_CACHE[prec]
    # Machin's formula: pi = 16*atan(1/5) - 4*atan(1/239)
    wp = prec + 32
    a5 = _atan_inv_int(5, wp)
    a239 = _atan_inv_int(239, wp)
    res = (a5.mul_int(16) - a239.mul_int(4)).rescale(prec)
    _PI_CACHE[prec] = res
    return res


def _log_scalar(val: int, prec: int) -> IV:
    """Outward enclosure of log(val / 2^prec) for integer val > 0."""
    require(val > 0, "_log_scalar requires val > 0")
    wp = prec + 64
    # Shift val into [3/4 * 2^wp, 3/2 * 2^wp] so y in [3/4, 3/2] and |(y-1)/(y+1)| <= 1/5
    b = val.bit_length()
    e = b - prec - 1  # val / 2^(prec + e) in [1, 2)
    # Shift val to wp bits
    sh = wp - (prec + e)
    y_int = (val << sh) if sh >= 0 else (val >> (-sh))
    # Wait: if sh < 0 we would truncate! Make wp large enough so sh >= 0.
    if sh < 0:
        wp = prec + e + 64
        sh = wp - (prec + e)
        y_int = val << sh
    one = 1 << wp
    if y_int >= (3 * one) // 2:
        e += 1
        y_int >>= 1
        # Wait: ensure exactness by shifting one left instead of truncating y_int
        # Recompute cleanly:
        wp += 1
        one = 1 << wp
        sh = wp - (prec + e)
        y_int = val << sh
    # Now y = y_int / 2^wp is EXACT and lies in [3/4, 3/2]!
    require((3 * one) // 4 <= y_int <= (3 * one) // 2, "log range reduction invariant")
    # t = (y - 1) / (y + 1), |t| <= 1/5
    t_num = y_int - one
    t_den = y_int + one
    t_iv = IV(div_floor(t_num << wp, t_den), div_ceil(t_num << wp, t_den), wp)
    t2_iv = t_iv.sqr()
    # 2 * sum_{j=0}^{N} t^{2j+1} / (2j+1)
    # Remainder <= 2 * |t|^{2N+3} / ((2N+3)*(1 - t^2)) <= 2 * (1/5)^{2N+3} / ((2N+3)*(24/25))
    # Choose N so 5^{2N+3} > 2^{wp + 8} -> (2N+3) >= ceil((wp + 8) / log2(5)) ~ ceil((wp+8)*100/232)
    term = t_iv
    acc = IV.from_int(0, wp)
    j = 0
    while True:
        acc = acc + term.div_int(2 * j + 1)
        # Bound next term magnitude: max(|term.lo|, |term.hi|) / 25 / (2j+3) * (25/24)
        mag = max(abs(term.lo), abs(term.hi))
        rem_hi = div_ceil(mag, 24 * (2 * j + 3))
        if rem_hi <= 1:
            acc = IV(acc.lo - rem_hi, acc.hi + rem_hi, wp)
            break
        term = term * t2_iv
        j += 1
    log_y = acc.mul_int(2)
    if e != 0:
        l2 = iv_log2(wp)
        log_y = log_y + l2.mul_int(e)
    return log_y.rescale(prec)


def iv_log(x: IV) -> IV:
    require(x.lo > 0, "iv_log requires strictly positive interval")
    lo_iv = _log_scalar(x.lo, x.prec)
    if x.lo == x.hi:
        return lo_iv
    hi_iv = _log_scalar(x.hi, x.prec)
    return IV(lo_iv.lo, hi_iv.hi, x.prec)


def _exp_scalar(val: int, prec: int) -> IV:
    """Outward enclosure of exp(val / 2^prec) for any integer val."""
    # Range reduce by 2^k so |u| = |val / 2^(prec + k)| <= 1/4
    aval = abs(val)
    k = max(0, aval.bit_length() - prec + 2)
    wp = prec + 2 * k + 64
    # u = val / 2^(prec + k) = (val << (wp - prec - k)) / 2^wp (EXACT!)
    sh = wp - prec - k
    require(sh >= 0, "exp working precision underflow")
    u_int = val << sh
    u_iv = IV(u_int, u_int, wp)
    require(abs(u_int) <= (1 << (wp - 2)), "exp range reduction invariant")
    # Taylor sum_{n=0}^{N} u^n / n!, |u| <= 1/4
    acc = IV.from_int(1, wp)
    term = IV.from_int(1, wp)
    n = 0
    while True:
        n += 1
        term = (term * u_iv).div_int(n)
        acc = acc + term
        # Remainder <= |term| * (1/4)/(n+1) / (1 - 1/(4*(n+2))) <= |term| / (3*(n+1))
        mag = max(abs(term.lo), abs(term.hi))
        rem = div_ceil(mag, 3 * (n + 1))
        if rem <= 1 and mag <= 2:
            acc = IV(acc.lo - 2, acc.hi + 2, wp)
            break
    # Square k times
    res = acc
    for _ in range(k):
        res = res.sqr()
    return res.rescale(prec)


def iv_exp(x: IV) -> IV:
    lo_iv = _exp_scalar(x.lo, x.prec)
    if x.lo == x.hi:
        return lo_iv
    hi_iv = _exp_scalar(x.hi, x.prec)
    return IV(lo_iv.lo, hi_iv.hi, x.prec)


def _erfc_asymp_scalar(val: int, prec: int) -> IV | None:
    """
    Rigorous alternating asymptotic enclosure of erfc(s) for large s = val / 2^prec:
      erfc(s) = (exp(-s^2) / (sqrt(pi) * s)) * [sum_{k=0}^{M-1} (-1)^k (2k-1)!! / (2 s^2)^k + R_M]
    where R_M has the sign of (-1)^M and |R_M| <= (2M-1)!! / (2 s^2)^M.
    Returns None if s is not large enough to beat 2^(-prec) absolute error.
    """
    # Only attempt if s >= 12
    if val < (12 << prec):
        return None
    # Optimal truncation M = floor(s^2) gives relative error ~ exp(-s^2),
    # absolute error ~ exp(-2 s^2). Check 2 s^2 / ln(2) > prec + 32 -> 2.88 * s^2 > prec + 32.
    s_floor = val >> prec
    if 28 * s_floor * s_floor < 10 * (prec + 64):
        return None
    wp = prec + 96
    s_iv = IV(val << (wp - prec), val << (wp - prec), wp)
    s2_iv = s_iv.sqr()
    two_s2 = s2_iv.mul_int(2)
    inv_2s2 = IV.from_int(1, wp) / two_s2
    pref = iv_exp(-s2_iv) / (iv_pi(wp).sqrt() * s_iv)
    # Term k: T_0 = 1, T_k = T_{k-1} * (2k - 1) / (2 s^2)
    acc = IV.from_int(1, wp)
    term = IV.from_int(1, wp)
    max_k = s_floor * s_floor
    for k in range(1, max_k + 1):
        term = term.mul_int(2 * k - 1) * inv_2s2
        # Check if pref.hi * term.hi <= 2^(wp - prec - 8)
        err_hi = ((pref.hi * term.hi) >> wp)
        if err_hi <= (1 << (wp - prec - 8)) or k == max_k:
            # Stop BEFORE adding term k; R_k lies between 0 and (-1)^k * term
            if k % 2 == 0:
                # R_k in [0, term.hi]
                acc = IV(acc.lo, acc.hi + term.hi, wp)
            else:
                # R_k in [-term.hi, 0]
                acc = IV(acc.lo - term.hi, acc.hi, wp)
            break
        if k % 2 == 0:
            acc = acc + term
        else:
            acc = acc - term
    res = pref * acc
    if res.lo < 0:
        res = IV(0, res.hi, wp)
    return res.rescale(prec)


def _erfc_scalar(val: int, prec: int) -> IV:
    """
    Outward enclosure of erfc(s) for s = val / 2^prec >= 0.
    Uses rigorous alternating asymptotic series when s^2 is large enough for full prec,
    and otherwise exact non-cancelling positive Kummer series for erf(s):
      erf(s) = (2 / sqrt(pi)) * s * exp(-s^2) * sum_{n>=0} (2 s^2)^n / (2n+1)!!
    with exact geometric tail bound once 2n+3 > 2 s^2.
    """
    require(val >= 0, "_erfc_scalar requires s >= 0")
    if val == 0:
        return IV.from_int(1, prec)
    asymp = _erfc_asymp_scalar(val, prec)
    if asymp is not None:
        return asymp
    # Estimate s^2 / ln(2) <= ceil(2 * s^2) for extra bits needed in 1 - erf(s)
    s_ceil = div_ceil(val, 1 << prec)
    extra_bits = 2 * s_ceil * s_ceil + 128
    wp = prec + extra_bits
    s_iv = IV(val << (wp - prec), val << (wp - prec), wp)
    s2_iv = s_iv.sqr()
    two_s2 = s2_iv.mul_int(2)
    # Sum_{n=0}^{N} (2 s^2)^n / (2n+1)!!
    acc = IV.from_int(1, wp)
    term = IV.from_int(1, wp)
    n = 0
    while True:
        n += 1
        denom = 2 * n + 1
        term = (term * two_s2).div_int(denom)
        acc = acc + term
        # Check if 2 s^2 < (2n + 3) and tail is negligible
        next_den = 2 * n + 3
        if two_s2.hi < (next_den << wp):
            gap = (next_den << wp) - two_s2.hi
            tail_hi = div_ceil(term.hi * two_s2.hi, gap)
            if tail_hi <= 2:
                acc = IV(acc.lo, acc.hi + tail_hi, wp)
                break
    exp_neg_s2 = iv_exp(-s2_iv)
    sqrt_pi = iv_pi(wp).sqrt()
    erf_iv = (s_iv.mul_int(2) * exp_neg_s2 * acc) / sqrt_pi
    erfc_iv = IV.from_int(1, wp) - erf_iv
    if erfc_iv.lo < 0:
        erfc_iv = IV(0, erfc_iv.hi, wp)
    return erfc_iv.rescale(prec)


def iv_erfc(x: IV) -> IV:
    """erfc is strictly decreasing on x >= 0."""
    require(x.lo >= 0, "iv_erfc requires x >= 0")
    hi_end = _erfc_scalar(x.lo, x.prec)
    if x.lo == x.hi:
        return hi_end
    lo_end = _erfc_scalar(x.hi, x.prec)
    return IV(lo_end.lo, hi_end.hi, x.prec)
