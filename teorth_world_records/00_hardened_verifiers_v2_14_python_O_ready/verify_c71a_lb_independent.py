"""Independent Engine 1 Zero-Float Exact 128-Bit Integer Taylor-Model Verifier for C_71a Lower Bound.

Theorem verified (unconditional, pure Python stdlib, 0 floats, 0 assert statements):
    C_71 >= C_mon > 65218511676814 / 10^13 = 6.5218511676814
strictly improving [Kaw2026-71a] (6.521851167681) by +4.0e-13.

Method:
  - 128-bit outward-rounded integer interval arithmetic (scale 2^128, guard 2^160)
    lifted to rigorous 1st-order Taylor Models (c, d, rng) on each sub-interval
    I = [b_c - h, b_c + h], where by the Mean Value Theorem every C^1 function f
    satisfies f(b_c) in c, f'(I) subset d, and f(I) subset rng = c + d * [-h, h].
  - 9-variable monotone AG(2,3) 2-vs-2 line partition core L (exhaustively verified).
  - Basic balanced monotone spine R_0, W_0, ..., R_17, W_17 (Eq. 3).
  - Asymmetric 6-signal inner gate B(4U, 2V) on bits {1,2,3,4,5,6} of outer W_16 of R_17.
  - 7-level monotone merging tower X^(1) -> ... -> X^(7) with J-depths (7,7,7,7,8,8,7),
    followed by E^(9)^3(E^(n)(X^(7))) with n = 8 on [b_min, b_*] and n = 7 on [b_*, b_max].
  - Degree-3 polynomial Lyapunov potential Phi(b) <= 0 on B = [b_min, b_max]:
        rho(G) = Psi(G)/b + Phi(b),
        rho(G') = lambda * rho(G) + Delta(b),
    certified on every sub-interval of B to satisfy:
      (1) Phi(b) < 0,
      (2) M_n(b) in B (strict invariance),
      (3) 0 < lambda_n(b) <= 1 (strict contraction),
      (4) Delta_n(b) > 0 (strict positive drift -> explicit finite round count N_max),
      (5) |x_i| <= x_abs_max and Eq. (4) private-loss constant < 4/125 self-proved,
      (6) Balanced closing gate Z has M(Z) = 0 and Psi(Z) > 0 everywhere on B.
  - Explicit 15-variable monotone seed G_0 exhaustively verified over all 2^15 = 32768 inputs.

Runs identically under `python3` and `python3 -O` (zero `assert` statements).
Includes independent calibration ([Num2026], [Vat2026]) and 13 forged negative controls.
"""
from __future__ import annotations

import ast
import copy
import json
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path


class VerificationError(RuntimeError):
    pass


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def parse_frac(s: str) -> Fraction:
    parts = s.split("/")
    require(len(parts) == 2, f"Expected exact rational 'num/den', got {s!r}")
    return Fraction(int(parts[0]), int(parts[1]))


# ---------------------------------------------------------------------------
# Exact 128-bit Outward-Rounded Integer Interval Arithmetic (ZERO floats!)
# Guard precision PG = 160 bits (38+ decimal digits; 24+ orders above margin).
# ---------------------------------------------------------------------------
P = 128
ONE = 1 << P
HALF = 1 << (P - 1)
ZERO_IV = (0, 0)
ONE_IV = (ONE, ONE)


def cdiv(a: int, b: int) -> int:
    return -((-a) // b)


def iv_from_int(n: int) -> tuple[int, int]:
    v = n << P
    return (v, v)


def iv_from_frac(f: Fraction) -> tuple[int, int]:
    num = f.numerator << P
    den = f.denominator
    return (num // den, cdiv(num, den))


def iv_add(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] + y[0], x[1] + y[1])


def iv_sub(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] - y[1], x[1] - y[0])


def iv_neg(x: tuple[int, int]) -> tuple[int, int]:
    return (-x[1], -x[0])


def iv_scale_int(x: tuple[int, int], k: int) -> tuple[int, int]:
    if k >= 0:
        return (x[0] * k, x[1] * k)
    return (x[1] * k, x[0] * k)


def iv_scale_pow2(x: tuple[int, int], shift: int) -> tuple[int, int]:
    if shift >= 0:
        return (x[0] << shift, x[1] << shift)
    s = -shift
    d = 1 << s
    return (x[0] >> s, cdiv(x[1], d))


def iv_mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    a, b = x
    c, d = y
    p1 = a * c
    p2 = a * d
    p3 = b * c
    p4 = b * d
    return (min(p1, p2, p3, p4) >> P, cdiv(max(p1, p2, p3, p4), ONE))


def iv_sq(x: tuple[int, int]) -> tuple[int, int]:
    a, b = x
    if a >= 0:
        return ((a * a) >> P, cdiv(b * b, ONE))
    if b <= 0:
        return ((b * b) >> P, cdiv(a * a, ONE))
    m = max(-a, b)
    return (0, cdiv(m * m, ONE))


def iv_div(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    c, d = y
    require(c > 0 or d < 0, "Interval division across zero.")
    a, b = x
    if c > 0:
        q1_lo, q1_hi = (a << P) // c, cdiv(a << P, c)
        q2_lo, q2_hi = (a << P) // d, cdiv(a << P, d)
        q3_lo, q3_hi = (b << P) // c, cdiv(b << P, c)
        q4_lo, q4_hi = (b << P) // d, cdiv(b << P, d)
        return (min(q1_lo, q2_lo, q3_lo, q4_lo), max(q1_hi, q2_hi, q3_hi, q4_hi))
    return iv_div((-b, -a), (-d, -c))


def iv_sqrt(x: tuple[int, int]) -> tuple[int, int]:
    a, b = x
    require(a >= 0, "Interval sqrt of negative number.")
    lo = math.isqrt(a << P)
    hi_in = b << P
    r = math.isqrt(hi_in)
    hi = r if r * r == hi_in else r + 1
    return (lo, hi)


def iv_abs(x: tuple[int, int]) -> tuple[int, int]:
    a, b = x
    if a >= 0:
        return (a, b)
    if b <= 0:
        return (-b, -a)
    return (0, max(-a, b))


# ---------------------------------------------------------------------------
# Exact Directed-Rounding Integer ln(x), log2(x), h(t), h'(t), H2(p)
# ---------------------------------------------------------------------------
PG = 160
ONE_G = 1 << PG
GUARD_SHIFT = PG - P


def _atanh_rat_g(num: int, den: int) -> tuple[int, int]:
    require(0 <= num < den, "Invalid atanh ratio.")
    if num == 0:
        return (0, 0)
    n2 = num * num
    d2 = den * den
    t_lo = (2 * ONE_G * num) // den
    t_hi = cdiv(2 * ONE_G * num, den)
    s_lo = t_lo
    s_hi = t_hi
    k = 1
    while t_hi > 0:
        k += 2
        t_lo = (t_lo * n2) // d2
        t_hi = cdiv(t_hi * n2, d2)
        if t_hi == 0:
            break
        s_lo += t_lo // k
        s_hi += cdiv(t_hi, k)
        if t_hi <= 16:
            s_hi += cdiv(t_hi * n2, (k + 2) * (d2 - n2))
            break
    return (s_lo, s_hi)


LN2_G_LO, LN2_G_HI = _atanh_rat_g(1, 3)
LN2_IV = (LN2_G_LO >> GUARD_SHIFT, cdiv(LN2_G_HI, 1 << GUARD_SHIFT))
INV_LN2_IV = iv_div(ONE_IV, LN2_IV)


def _exp_neg1_iv() -> tuple[int, int]:
    s_lo = 0
    s_hi = 0
    fact = 1
    for k in range(0, 80):
        if k > 0:
            fact *= k
        q_lo = ONE_G // fact
        q_hi = cdiv(ONE_G, fact)
        if k % 2 == 0:
            s_lo += q_lo
            s_hi += q_hi
        else:
            s_lo -= q_hi
            s_hi -= q_lo
        if q_hi == 0 and k % 2 == 1:
            break
    return ((s_lo - 1) >> GUARD_SHIFT, cdiv(s_hi + 1, 1 << GUARD_SHIFT))


INV_E_IV = _exp_neg1_iv()
H_MAX_HI = iv_div(INV_E_IV, LN2_IV)[1]


# Precompute exact 160-bit outward-rounded log2((32 + j) / 32) for j = 0..32
# so every log2 argument reduces to |t| <= 1/65 -> converges in <= 12 integer iterations!
_LOG2_TAB32: list[tuple[int, int]] = [(0, 0)]
for _j in range(1, 33):
    # ln((32 + j) / 32) = 2 * atanh(j / (64 + j))
    _l_lo, _l_hi = _atanh_rat_g(_j, 64 + _j)
    _LOG2_TAB32.append(((_l_lo << P) // LN2_G_HI, cdiv(_l_hi << P, LN2_G_LO)))


def log2_pt_int(a: int) -> tuple[int, int]:
    require(a > 0, "log2 of non-positive integer.")
    bl = a.bit_length()
    k = bl - 1 - P
    u = a
    v = 1 << (bl - 1)
    if u == v:
        val = k << P
        return (val, val)
    # Find nearest grid point r = (32 + j) / 32 in [1, 2]: j = round(32 * (u - v) / v)
    j = (64 * (u - v) + v) // (2 * v)
    # u / v = ((32 + j) / 32) * (32 * u) / ((32 + j) * v)
    num_a = u << 5
    den_b = (32 + j) * v
    base = k << P
    tab_lo, tab_hi = _LOG2_TAB32[j]
    if num_a == den_b:
        return (base + tab_lo, base + tab_hi)
    if num_a > den_b:
        l_lo, l_hi = _atanh_rat_g(num_a - den_b, num_a + den_b)
        f_lo = (l_lo << P) // LN2_G_HI
        f_hi = cdiv(l_hi << P, LN2_G_LO)
        return (base + tab_lo + f_lo, base + tab_hi + f_hi)
    l_lo, l_hi = _atanh_rat_g(den_b - num_a, den_b + num_a)
    f_lo = (l_lo << P) // LN2_G_HI
    f_hi = cdiv(l_hi << P, LN2_G_LO)
    return (base + tab_lo - f_hi, base + tab_hi - f_lo)


def iv_log2(x: tuple[int, int]) -> tuple[int, int]:
    a, b = x
    require(a > 0, "Interval log2 of non-positive interval.")
    if a == b:
        return log2_pt_int(a)
    return (log2_pt_int(a)[0], log2_pt_int(b)[1])


# Self-prove 1/5 < e^(-3/2), i.e., 3 / ln(2) < 2 * log2(5), so h''(u) > 0 on [-1/5, 1/5]!
_THREE_OVER_LN2 = iv_div(iv_from_int(3), LN2_IV)
_TWO_LOG2_5 = iv_scale_int(iv_log2(iv_from_int(5)), 2)
require(_THREE_OVER_LN2[1] < _TWO_LOG2_5[0], "Self-proof 1/5 < e^(-3/2) failed.")
FIFTH_LO = ONE // 5  # <= 1/5 < e^(-3/2)


def _neg_p_log2_p_pt(p: int) -> tuple[int, int]:
    if p <= 0 or p >= ONE:
        return (0, 0)
    lg_lo, lg_hi = log2_pt_int(p)
    return ((p * (-lg_hi)) >> P, cdiv(p * (-lg_lo), ONE))


def iv_neg_p_log2_p(p_iv: tuple[int, int]) -> tuple[int, int]:
    a, b = p_iv
    require(0 <= a and b <= ONE, "p out of [0,1] in iv_neg_p_log2_p.")
    if b <= INV_E_IV[0]:
        return (_neg_p_log2_p_pt(a)[0], _neg_p_log2_p_pt(b)[1])
    if a >= INV_E_IV[1]:
        return (_neg_p_log2_p_pt(b)[0], _neg_p_log2_p_pt(a)[1])
    fa = _neg_p_log2_p_pt(a)
    fb = _neg_p_log2_p_pt(b)
    return (min(fa[0], fb[0]), H_MAX_HI)


def iv_h(t_iv: tuple[int, int]) -> tuple[int, int]:
    return iv_neg_p_log2_p(iv_sq(t_iv))


def _h_deriv_pt(u: int) -> tuple[int, int]:
    """Exact 128-bit outward interval for h'(u) = -2 * u * (log2(u^2) + 1/ln(2)) at dyadic u."""
    if u == 0:
        return ZERO_IV
    au = abs(u)
    u2_iv = iv_sq((au, au))
    mag = iv_mul(iv_scale_int((au, au), 2), iv_neg(iv_add(iv_log2(u2_iv), INV_LN2_IV)))
    # Note: for u > 0, h'(u) = -2u(log2(u^2) + 1/ln2) = mag; for u < 0, h'(u) = -h'(-u) = -mag
    return mag if u > 0 else iv_neg(mag)


def iv_h_deriv(r: tuple[int, int]) -> tuple[int, int]:
    """Rigorous outward enclosure of h'(r) = -2*u*(log2(u^2) + 1/ln2) even when 0 in r."""
    a, b = r
    if a == 0 and b == 0:
        return ZERO_IV
    if a > 0 or b < 0:
        r2 = iv_sq(r)
        return iv_mul(iv_scale_int(r, -2), iv_add(iv_log2(r2), INV_LN2_IV))
    # 0 in [a, b]: use exact monotonicity of h' on [-1/5, 1/5] (proved above via h'' > 0!)
    require(-a <= FIFTH_LO and b <= FIFTH_LO, f"Zero-crossing interval exceeds 1/5 in iv_h_deriv.")
    return (_h_deriv_pt(a)[0], _h_deriv_pt(b)[1])


def _H2_pt(p: int) -> tuple[int, int]:
    if p <= 0 or p >= ONE:
        return (0, 0)
    return iv_add(_neg_p_log2_p_pt(p), _neg_p_log2_p_pt(ONE - p))


def iv_H2(p_iv: tuple[int, int]) -> tuple[int, int]:
    a, b = p_iv
    require(0 <= a and b <= ONE, "p out of [0,1] in iv_H2.")
    if b <= HALF:
        return (_H2_pt(a)[0], _H2_pt(b)[1])
    if a >= HALF:
        return (_H2_pt(b)[0], _H2_pt(a)[1])
    ha = _H2_pt(a)
    hb = _H2_pt(b)
    return (min(ha[0], hb[0]), ONE)


def iv_to_dec(x: tuple[int, int], digits: int = 16) -> str:
    scale = 10 ** digits
    def fmt(v: int, round_up: bool) -> str:
        sgn = "-" if v < 0 else ""
        av = abs(v)
        # Outward rounding: toward -inf when round_up=False, toward +inf when round_up=True
        if (v >= 0 and round_up) or (v < 0 and not round_up):
            scaled = cdiv(av * scale, ONE)
        else:
            scaled = (av * scale) // ONE
        return f"{sgn}{scaled // scale}.{scaled % scale:0{digits}d}"
    return f"[{fmt(x[0], False)}, {fmt(x[1], True)}]"


# ---------------------------------------------------------------------------
# Rigorous 1st-Order 128-Bit Integer Taylor Model Algebra on I = [c - h, c + h]
# A Taylor Model TM = (vc, dv, rng) encloses a C^1 function f : I -> R:
#   f(c) in vc,   f'(I) subset dv,   f(I) subset rng = vc + dv * [-h, +h].
# ---------------------------------------------------------------------------
class TMContext:
    def __init__(self, h_hi: int) -> None:
        # h_hi >= (b_hi - b_lo) / 2 in scale 2^P
        self.h_iv = (-h_hi, h_hi)

    def make(self, vc: tuple[int, int], dv: tuple[int, int]) -> tuple[tuple[int, int], tuple[int, int], tuple[int, int]]:
        if dv == ZERO_IV:
            return (vc, ZERO_IV, vc)
        rng = iv_add(vc, iv_mul(dv, self.h_iv))
        return (vc, dv, rng)

    def const(self, c_iv: tuple[int, int]):
        return (c_iv, ZERO_IV, c_iv)

    def var(self, c_iv: tuple[int, int]):
        return self.make(c_iv, ONE_IV)

    def add(self, x, y):
        return self.make(iv_add(x[0], y[0]), iv_add(x[1], y[1]))

    def sub(self, x, y):
        return self.make(iv_sub(x[0], y[0]), iv_sub(x[1], y[1]))

    def neg(self, x):
        return (iv_neg(x[0]), iv_neg(x[1]), iv_neg(x[2]))

    def scale_pow2(self, x, shift: int):
        return (iv_scale_pow2(x[0], shift), iv_scale_pow2(x[1], shift), iv_scale_pow2(x[2], shift))

    def mul(self, x, y):
        if x[1] == ZERO_IV and y[1] == ZERO_IV:
            v = iv_mul(x[0], y[0])
            return (v, ZERO_IV, v)
        vc = iv_mul(x[0], y[0])
        dv = iv_add(iv_mul(x[1], y[2]), iv_mul(x[2], y[1]))
        return self.make(vc, dv)

    def sq(self, x):
        if x[1] == ZERO_IV:
            v = iv_sq(x[0])
            return (v, ZERO_IV, v)
        vc = iv_sq(x[0])
        dv = iv_scale_int(iv_mul(x[2], x[1]), 2)
        return self.make(vc, dv)

    def div(self, x, y):
        """Exact quotient rule with MVT cancellation:
        f'(b)g(b) - f(b)g'(b) = (f'(b)g(c) - f(c)g'(b)) + (b - c)*(f'(b)g'(xi2) - f'(xi1)g'(b))
        where |a1*b2 - a2*b1| <= (A_hi - A_lo)*max|B| + max|A|*(B_hi - B_lo)."""
        vc = iv_div(x[0], y[0])
        if x[1] == ZERO_IV and y[1] == ZERO_IV:
            return (vc, ZERO_IV, vc)
        # Main term using exact center values y[0], x[0]:
        main = iv_sub(iv_mul(x[1], y[0]), iv_mul(x[0], y[1]))
        # Exact MVT cross-remainder bound: |a1*b2 - a2*b1| <= wA*|B| + |A|*wB
        wA = x[1][1] - x[1][0]
        wB = y[1][1] - y[1][0]
        absA = max(abs(x[1][0]), abs(x[1][1]))
        absB = max(abs(y[1][0]), abs(y[1][1]))
        cross_hi = cdiv(wA * absB + absA * wB, ONE)
        rem = iv_mul(self.h_iv, (-cross_hi, cross_hi))
        num_d = iv_add(main, rem)
        dv = iv_div(num_d, iv_sq(y[2]))
        return self.make(vc, dv)

    def log2(self, x):
        vc = iv_log2(x[0])
        if x[1] == ZERO_IV:
            return (vc, ZERO_IV, vc)
        dv = iv_div(x[1], iv_mul(x[2], LN2_IV))
        return self.make(vc, dv)

    def h(self, x):
        """h(t) = -t^2 log2(t^2), C^1 everywhere including t = 0."""
        vc = iv_h(x[0])
        if x[1] == ZERO_IV:
            return (vc, ZERO_IV, vc)
        dv = iv_mul(iv_h_deriv(x[2]), x[1])
        return self.make(vc, dv)

    def H2_half_one_plus(self, x):
        """H2((1 + x) / 2), derivative wrt x is (1/2) * log2((1 - x)/(1 + x))."""
        p_c = iv_scale_pow2(iv_add(ONE_IV, x[0]), -1)
        vc = iv_H2(p_c)
        if x[1] == ZERO_IV:
            return (vc, ZERO_IV, vc)
        ratio = iv_div(iv_sub(ONE_IV, x[2]), iv_add(ONE_IV, x[2]))
        dH2_dx = iv_scale_pow2(iv_log2(ratio), -1)
        dv = iv_mul(dH2_dx, x[1])
        return self.make(vc, dv)


# ---------------------------------------------------------------------------
# AG(2,3) Core Verification & Uniform Fourier Precomputation
# ---------------------------------------------------------------------------
def build_and_verify_ag23_core(forged_flip_idx: int | None = None):
    def pt(r: int, c: int) -> int:
        return 3 * (r % 3) + (c % 3)

    m_pos = [sum(1 << pt(r, c) for c in range(3)) for r in range(3)] + [
        sum(1 << pt(r, c) for r in range(3)) for c in range(3)
    ]
    m_neg = [sum(1 << pt(t, (t + s) % 3) for t in range(3)) for s in range(3)] + [
        sum(1 << pt(t, (-t + s) % 3) for t in range(3)) for s in range(3)
    ]
    L_tab = [0] * 512
    gap = set()
    for x in range(512):
        nx = 511 ^ x
        is_p = any((x & m) == m for m in m_pos)
        is_n = any((nx & m) == m for m in m_neg)
        require(not (is_p and is_n), f"Overlap between positive and negative lines at {x}.")
        if is_p:
            L_tab[x] = 1
        elif is_n:
            L_tab[x] = -1
        else:
            gap.add(x)

    if forged_flip_idx is not None:
        L_tab[forged_flip_idx] = -L_tab[forged_flip_idx]

    for x in range(512):
        for i in range(9):
            if ((x >> i) & 1) == 0:
                y = x | (1 << i)
                require(L_tab[x] <= L_tab[y], f"Core L violates monotonicity on edge ({x}, {y}).")

    require(L_tab.count(1) == 247, "Expected 247 +1 points in AG(2,3) core.")
    require(L_tab.count(-1) == 247, "Expected 247 -1 points in AG(2,3) core.")
    require(len(gap) == 18, "Expected 18 zero points in AG(2,3) core.")

    edge_by_bit: list[tuple[int, int, list[int]] | None] = [None] * 9
    for x in sorted(gap):
        nbrs = [i for i in range(9) if (x ^ (1 << i)) in gap]
        require(len(nbrs) == 1, f"Gap vertex {x} is not on an isolated edge.")
        i = nbrs[0]
        y = x ^ (1 << i)
        if x < y:
            require(edge_by_bit[i] is None, f"Duplicate gap edge along bit {i}.")
            sig = [1 if ((x >> j) & 1) else -1 for j in range(9)]
            sig[i] = 0
            edge_by_bit[i] = (x, y, sig)
    require(all(e is not None for e in edge_by_bit), "Missing gap edge.")

    perm = [pt(r + c, r - c) for r in range(3) for c in range(3)]
    require(perm[0] == 0, "Duality permutation must fix bit 0.")
    U_set = {1, 2, 3, 6}
    V_set = {4, 5, 7, 8}
    require({perm[i] for i in U_set} == V_set and {perm[i] for i in V_set} == U_set, "Duality mismatch.")
    for x in range(512):
        y = 0
        for i in range(9):
            if 1 - ((x >> i) & 1):
                y |= (1 << perm[i])
        require(L_tab[y] == -L_tab[x], f"Core L fails sign-change duality at x={x}.")

    for i in range(9):
        s_i = sum(L_tab[x] * (1 if ((x >> i) & 1) else -1) for x in range(512))
        require(s_i == 114, f"Expected singleton sum 114 (57/256), got {s_i} at bit {i}.")

    return L_tab, [e for e in edge_by_bit if e is not None]


def precompute_L_hat_iv(L_tab: list[int]) -> list[tuple[int, int]]:
    a = list(L_tab)
    for bit in range(9):
        step = 1 << bit
        for base in range(0, 512, 2 * step):
            for j in range(base, base + step):
                u0, u1 = a[j], a[j + step]
                a[j], a[j + step] = u0 + u1, u1 - u0
    return [iv_scale_pow2(iv_from_int(v), -9) for v in a]


def basic_WR_iv(C_iv: tuple[int, int], L_tab: list[int], edges, max_j: int = 17):
    m = ZERO_IV
    psi_R = ZERO_IV
    res = []
    L_hat = list(L_tab)
    D_hat = [0] * 512
    for i in range(9):
        x0, x1, _ = edges[i]
        D_hat[x0] = -1
        D_hat[x1] = 1
    for bit in range(9):
        step = 1 << bit
        for base in range(0, 512, 2 * step):
            for j in range(base, base + step):
                u0, u1 = L_hat[j], L_hat[j + step]
                L_hat[j], L_hat[j + step] = u0 + u1, u1 - u0
                w0, w1 = D_hat[j], D_hat[j + step]
                D_hat[j], D_hat[j + step] = w0 + w1, w1 - w0
    L_hat_iv = [iv_scale_pow2(iv_from_int(v), -9) for v in L_hat]
    D_hat_iv = [iv_scale_pow2(iv_from_int(v), -9) for v in D_hat]

    for _ in range(max_j + 1):
        H_lo = 0
        H_hi = 0
        for S in range(1, 512):
            if L_hat[S] == 0 and D_hat[S] == 0:
                continue
            cS = iv_add(L_hat_iv[S], iv_mul(m, D_hat_iv[S]))
            hS = iv_h(cS)
            H_lo += hS[0]
            H_hi += hS[1]
        H_K = (H_lo, H_hi)
        p_j = iv_scale_pow2(iv_add(iv_from_int(57), m), -8)
        m2 = iv_sq(m)
        inner = iv_sub(iv_sub(psi_R, iv_h(m)), iv_scale_int(m2, 16))
        psi_W = iv_add(
            iv_sub(iv_add(H_K, iv_scale_pow2(iv_from_int(144), -8)), iv_scale_pow2(iv_scale_int(C_iv, 266), -8)),
            iv_scale_pow2(iv_scale_int(inner, 9), -8),
        )
        res.append((m, psi_R, p_j, psi_W))
        p2 = iv_sq(p_j)
        p3 = iv_mul(p2, p_j)
        p4 = iv_sq(p2)
        mult = iv_add(iv_add(ONE_IV, p_j), iv_add(p2, p3))
        m = p4
        psi_R = iv_mul(mult, psi_W)
    return res


def verify_eq4_self_proof(m_iv: tuple[int, int], x_max_iv: tuple[int, int], coeff_ub_iv: tuple[int, int]) -> tuple[int, int]:
    # True Cauchy-Schwarz bound: sqrt((1 - m) / (m - m^2)) = 1 / sqrt(m)
    one_m = iv_sub(ONE_IV, m_iv)
    weight = iv_mul(m_iv, one_m)
    arg = iv_add(iv_sqrt(iv_div(ONE_IV, m_iv)), x_max_iv)
    term = iv_add(iv_div(iv_from_int(3), LN2_IV), iv_scale_int(iv_log2(arg), 2))
    lhs = iv_mul(weight, term)
    require(lhs[1] < coeff_ub_iv[0], f"Eq. (4) self-proof FAILED: lhs={iv_to_dec(lhs)} >= ub={iv_to_dec(coeff_ub_iv)}.")
    return lhs


# ---------------------------------------------------------------------------
# Taylor-Model Core & Round Evaluation (ZERO Wrapping, ZERO Cancellation!)
# ---------------------------------------------------------------------------
def eval_N_tm(
    ctx: TMContext,
    xs_tm: list,
    edge_specs_tm: list,
    C_tm,
    L_hat_tm: list,
    edges,
    x_max_iv: tuple[int, int],
    eq4_coeff_tm,
):
    ZERO_TM = ctx.const(ZERO_IV)
    ONE_TM = ctx.const(ONE_IV)
    is_zero = [x[0] == ZERO_IV and x[1] == ZERO_IV for x in xs_tm]
    vs = [ONE_TM if is_zero[i] else ctx.sub(ONE_TM, ctx.sq(xs_tm[i])) for i in range(9)]

    # Step 1: exact uniform WHT of edge deltas
    d = [ZERO_TM] * 512
    for i in range(9):
        t_i, a_i, _, _ = edge_specs_tm[i]
        x0, x1, _ = edges[i]
        d[x0] = ctx.sub(t_i, a_i)
        d[x1] = ctx.add(t_i, a_i)
    for bit in range(9):
        step = 1 << bit
        for base in range(0, 512, 2 * step):
            for j in range(base, base + step):
                u0 = d[j]
                u1 = d[j + step]
                if u0 is ZERO_TM and u1 is ZERO_TM:
                    continue
                d[j] = ctx.add(u0, u1)
                d[j + step] = ctx.sub(u1, u0)
    f = [ctx.add(L_hat_tm[T], ctx.scale_pow2(d[T], -9)) for T in range(512)]

    # Step 2: upward Mobius transform (bits 1..8 first so f[0] = M - P_0 * x_0 exact!)
    for bit in range(1, 9):
        if is_zero[bit]:
            continue
        x = xs_tm[bit]
        step = 1 << bit
        for base in range(0, 512, 2 * step):
            for j in range(base, base + step):
                f[j] = ctx.add(f[j], ctx.mul(x, f[j + step]))
    t0_exact = f[0]
    if not is_zero[0]:
        x0_val = xs_tm[0]
        for base in range(0, 512, 2):
            f[base] = ctx.add(f[base], ctx.mul(x0_val, f[base + 1]))

    M = f[0]
    Ps = [f[1 << i] for i in range(9)]

    # Step 3: H_ne = sum_{S != 0} w_S * (h(f_S) - f_S^2 * log2(w_S))
    w = [ONE_TM] * 512
    logw = [ZERO_TM] * 512
    log_vs = [ZERO_TM if v is ONE_TM else ctx.log2(v) for v in vs]
    for bit in range(9):
        v = vs[bit]
        step = 1 << bit
        if v is ONE_TM:
            for S in range(step):
                w[S | step] = w[S]
                logw[S | step] = logw[S]
            continue
        lv = log_vs[bit]
        for S in range(step):
            w[S | step] = ctx.mul(w[S], v)
            logw[S | step] = ctx.add(logw[S], lv)

    H_vc_lo, H_vc_hi = 0, 0
    H_dv_lo, H_dv_hi = 0, 0
    # Per-call pure exact deduplication cache on (fS_vc, fS_rng, is_const) -> (iv_h(vc), iv_h_deriv(rng))
    h_memo: dict[tuple[tuple[int, int], tuple[int, int], bool], tuple[tuple[int, int], tuple[int, int]]] = {}
    for S in range(1, 512):
        fS = f[S]
        if fS[0] == ZERO_IV and fS[1] == ZERO_IV:
            continue
        is_const_fS = (fS[1] == ZERO_IV)
        key_h = (fS[0], fS[2], is_const_fS)
        pair_h = h_memo.get(key_h)
        if pair_h is None:
            pair_h = (iv_h(fS[0]), ZERO_IV if is_const_fS else iv_h_deriv(fS[2]))
            h_memo[key_h] = pair_h
        hS_vc, dh_rng = pair_h
        hS = (hS_vc, ZERO_IV, hS_vc) if is_const_fS else ctx.make(hS_vc, iv_mul(dh_rng, fS[1]))
        if w[S] is ONE_TM:
            term = hS
        else:
            term = ctx.mul(w[S], ctx.sub(hS, ctx.mul(ctx.sq(fS), logw[S])))
        H_vc_lo += term[0][0]
        H_vc_hi += term[0][1]
        H_dv_lo += term[1][0]
        H_dv_hi += term[1][1]
    H_ne = ctx.make((H_vc_lo, H_vc_hi), (H_dv_lo, H_dv_hi))

    oM2 = ctx.sub(ONE_TM, ctx.sq(M))
    sum_vP = ZERO_TM
    for i in range(9):
        sum_vP = ctx.add(sum_vP, Ps[i] if vs[i] is ONE_TM else ctx.mul(vs[i], Ps[i]))
    psi_core = ctx.sub(
        ctx.add(H_ne, ctx.mul(oM2, ctx.add(ctx.log2(oM2), C_tm))),
        ctx.mul(C_tm, sum_vP),
    )

    H2s = [ONE_TM if is_zero[i] else ctx.H2_half_one_plus(xs_tm[i]) for i in range(9)]
    sum_H2 = ZERO_TM
    for h2 in H2s:
        sum_H2 = ctx.add(sum_H2, h2)

    Qs = []
    psi_edges = ZERO_TM
    Q_base = ctx.const(iv_scale_pow2(ONE_IV, -8))
    for i in range(9):
        _, _, sig = edges[i]
        Qi = Q_base
        for j in range(9):
            if j != i and not is_zero[j]:
                fac = ctx.add(ONE_TM, xs_tm[j]) if sig[j] == 1 else ctx.sub(ONE_TM, xs_tm[j])
                Qi = ctx.mul(Qi, fac)
        Qs.append(Qi)
        ei = ctx.add(ctx.neg(ctx.log2(Qi)), ctx.sub(sum_H2, H2s[i]))
        t_i, a_i, psi_Bi, use_eq4 = edge_specs_tm[i]
        if use_eq4:
            x_abs = iv_abs(xs_tm[i][2])
            require(x_abs[1] <= x_max_iv[0], f"Eq. (4) marker bias |x_i| exceeded x_max at bit {i}: {iv_to_dec(x_abs)}")
            m = a_i
            loss = ZERO_TM if is_zero[i] else ctx.mul(ctx.sq(xs_tm[i]), eq4_coeff_tm)
            Pcal = ctx.add(
                ctx.sub(
                    ctx.sub(ctx.sub(psi_Bi, ctx.mul(C_tm, ctx.sub(ONE_TM, m))), ctx.h(m)),
                    loss,
                ),
                ctx.mul(ctx.sub(ONE_TM, ctx.sq(m)), ei),
            )
        else:
            z_i = ctx.add(t_i, ctx.mul(a_i, xs_tm[i]))
            g_i = ctx.sub(ONE_TM, ctx.sq(z_i))
            va = ctx.mul(vs[i], a_i)
            va2 = ctx.mul(va, a_i)
            # h(sqrt(v_i)*a_i) = v_i * (h(a_i) - a_i^2 * log2(v_i))
            h_sa = ctx.h(a_i) if vs[i] is ONE_TM else ctx.mul(vs[i], ctx.sub(ctx.h(a_i), ctx.mul(ctx.sq(a_i), log_vs[i])))
            Pcal = ctx.add(
                ctx.sub(
                    ctx.sub(ctx.sub(psi_Bi, ctx.mul(g_i, ctx.log2(g_i))), h_sa),
                    ctx.mul(C_tm, ctx.sub(g_i, va)),
                ),
                ctx.mul(ctx.sub(g_i, va2), ei),
            )
        psi_edges = ctx.add(psi_edges, ctx.mul(Qi, Pcal))

    return M, ctx.add(psi_core, psi_edges), Ps, Qs, t0_exact


def eval_round_tm(
    ctx: TMContext,
    b_tm,
    C_tm,
    wr_iv,
    depths: list[int],
    end_ks: list[int],
    b_sig_set: set[int],
    L_hat_tm: list,
    edges,
    x_max_iv: tuple[int, int],
    eq4_coeff_tm,
):
    ZERO_TM = ctx.const(ZERO_IV)
    ONE_TM = ctx.const(ONE_IV)
    U_set = {1, 2, 3, 6}
    V_set = {4, 5, 7, 8}
    m16_tm = ctx.const(wr_iv[16][0])
    psi16_tm = ctx.const(wr_iv[16][1])
    m17_tm = ctx.const(wr_iv[17][0])
    psi17_tm = ctx.const(wr_iv[17][1])
    specs_W16 = [(ZERO_TM, m16_tm, psi16_tm, True)] * 9
    specs_W17 = [(ZERO_TM, m17_tm, psi17_tm, True)] * 9

    # Inner gate B (4 layers of W_16)
    cm, cp, cg, ct, ca = ZERO_TM, ZERO_TM, ZERO_TM, ZERO_TM, ONE_TM
    for lay in range(4):
        xs_L = [cm] + ([b_tm if i in b_sig_set else ZERO_TM for i in range(1, 9)] if lay == 3 else [ZERO_TM] * 8)
        ML, pL, PL, _, t0L = eval_N_tm(ctx, xs_L, specs_W16, C_tm, L_hat_tm, edges, x_max_iv, eq4_coeff_tm)
        sg = ZERO_TM
        if lay == 3:
            for i in b_sig_set:
                sg = ctx.add(sg, PL[i])
        ct = ctx.add(t0L, ctx.mul(PL[0], ct))
        ca = ctx.mul(PL[0], ca)
        cp = ctx.add(pL, ctx.mul(PL[0], cp))
        cg = ctx.add(sg, ctx.mul(PL[0], cg))
        cm = ML
    B0 = (ct, ca, cp, cg)

    def eval_A(xm, ym, yp, yg):
        xs_D = [xm] + [b_tm if i in U_set else ZERO_TM for i in range(1, 9)]
        specs_D = []
        for i in range(9):
            if i in V_set:
                specs_D.append((B0[0], B0[1], B0[2], False))
            else:
                specs_D.append((ZERO_TM, m17_tm, psi17_tm, True))
        MD, pD, PD, QD, t0D = eval_N_tm(ctx, xs_D, specs_D, C_tm, L_hat_tm, edges, x_max_iv, eq4_coeff_tm)
        pg = ZERO_TM
        for i in V_set:
            pg = ctx.add(pg, ctx.mul(QD[i], B0[3]))
        for i in U_set:
            pg = ctx.add(pg, PD[i])
        ctA, caA, cmA, cpA, cgA = t0D, PD[0], MD, pD, pg
        for lay in range(1, 4):
            has_Y = (lay == 1 and ym is not ZERO_TM)
            xs_L = [cmA] + [(ym if (has_Y and i in U_set) else ZERO_TM) for i in range(1, 9)]
            ML, pL, PL, _, t0L = eval_N_tm(ctx, xs_L, specs_W17, C_tm, L_hat_tm, edges, x_max_iv, eq4_coeff_tm)
            yp_h = ZERO_TM
            if has_Y:
                for i in U_set:
                    yp_h = ctx.add(yp_h, PL[i])
            ctA = ctx.add(t0L, ctx.mul(PL[0], ctA))
            caA = ctx.mul(PL[0], caA)
            cpA = ctx.add(ctx.add(pL, ctx.mul(PL[0], cpA)), ctx.mul(yp_h, yp))
            cgA = ctx.add(ctx.mul(PL[0], cgA), ctx.mul(yp_h, yg))
            cmA = ML
        return ctA, caA, cpA, cgA

    pm, pp, pg = ZERO_TM, ZERO_TM, ZERO_TM
    for n_steps in depths:
        xm, xp, xg = ZERO_TM, ZERO_TM, ZERO_TM
        for _ in range(n_steps):
            tA, aA, pA, gA = eval_A(xm, pm, pp, pg)
            MJ, pJ, PJ, QJ, _ = eval_N_tm(
                ctx, [xm] * 9, [(tA, aA, pA, False)] * 9, C_tm, L_hat_tm, edges, x_max_iv, eq4_coeff_tm
            )
            sumP = ZERO_TM
            sumQ = ZERO_TM
            for i in range(9):
                sumP = ctx.add(sumP, PJ[i])
                sumQ = ctx.add(sumQ, QJ[i])
            xp = ctx.add(pJ, ctx.mul(sumP, xp))
            xg = ctx.add(ctx.mul(sumQ, gA), ctx.mul(sumP, xg))
            xm = MJ
        pm, pp, pg = xm, xp, xg

    cm, cp, cg = pm, pp, pg
    for k in end_ks:
        xs_E = [cm if i < k else ZERO_TM for i in range(9)]
        ME, pE, PE, _, _ = eval_N_tm(ctx, xs_E, specs_W16, C_tm, L_hat_tm, edges, x_max_iv, eq4_coeff_tm)
        mult = ZERO_TM
        for i in range(k):
            mult = ctx.add(mult, PE[i])
        cp = ctx.add(pE, ctx.mul(mult, cp))
        cg = ctx.mul(mult, cg)
        cm = ME

    lam_tm = ctx.div(ctx.mul(b_tm, cg), cm)
    return cm, cp, cg, lam_tm


def eval_closing_Z_tm(ctx: TMContext, b_tm, C_tm, wr_iv, L_hat_tm, edges, x_max_iv, eq4_coeff_tm):
    ZERO_TM = ctx.const(ZERO_IV)
    U_set = {1, 2, 3, 6}
    m16_tm = ctx.const(wr_iv[16][0])
    psi16_tm = ctx.const(wr_iv[16][1])
    specs_W16 = [(ZERO_TM, m16_tm, psi16_tm, True)] * 9
    neg_b = ctx.neg(b_tm)
    xs_Z = [ZERO_TM] + [b_tm if i in U_set else neg_b for i in range(1, 9)]
    MZ, pZ, _, _, _ = eval_N_tm(ctx, xs_Z, specs_W16, C_tm, L_hat_tm, edges, x_max_iv, eq4_coeff_tm)
    return MZ, pZ


def eval_phi_tm(ctx: TMContext, x_tm, b_mid_tm, A1_tm, A2_tm, A3_tm, delta_tm):
    u = ctx.sub(x_tm, b_mid_tm)
    u2 = ctx.sq(u)
    u3 = ctx.mul(u2, u)
    return ctx.sub(ctx.add(ctx.sub(ctx.mul(A1_tm, u), ctx.mul(A2_tm, u2)), ctx.mul(A3_tm, u3)), delta_tm)


def verify_seed_G0(b_min_f: Fraction, b_max_f: Fraction, expected_mean: Fraction, expected_inf: Fraction):
    n_vars = 15
    N = 1 << n_vars
    and_mask = ((1 << 11) - 1) << 1
    or_mask = ((1 << 3) - 1) << 12
    tbl = [0] * N
    sum_vals = 0
    for x in range(N):
        val = 1 if ((x & 1) != 0 or (((x & and_mask) == and_mask) and ((x & or_mask) != 0))) else -1
        tbl[x] = val
        sum_vals += val
    mean_f = Fraction(sum_vals, N)
    require(mean_f == expected_mean, f"G_0 mean mismatch: got {mean_f}, expected {expected_mean}.")
    require(b_min_f < mean_f < b_max_f, f"G_0 mean {mean_f} outside B=[{b_min_f}, {b_max_f}].")
    pivotal_edges = 0
    for x in range(N):
        for i in range(n_vars):
            if ((x >> i) & 1) == 0:
                y = x | (1 << i)
                require(tbl[x] <= tbl[y], f"G_0 violates monotonicity on ({x}, {y}).")
                if tbl[x] < tbl[y]:
                    pivotal_edges += 1
    inf_f = Fraction(pivotal_edges, N >> 1)
    require(inf_f == expected_inf, f"G_0 influence mismatch: got {inf_f}, expected {expected_inf}.")
    return mean_f, inf_f


def _eval_one_subinterval_worker(args):
    """Top-level pure worker evaluating one exact rational sub-interval."""
    (
        branch, idx, lo_num, lo_den, hi_num, hi_den, eks,
        C_iv, wr_iv, depths, b_sig_list, L_hat_iv, edges,
        x_max_iv, eq4_coeff_iv, b_min_iv, b_max_iv, b_mid_iv,
        A1_iv, A2_iv, A3_iv, delta_iv,
    ) = args
    lo_f = Fraction(lo_num, lo_den)
    hi_f = Fraction(hi_num, hi_den)
    b_sig_set = set(b_sig_list)
    mid_f = (lo_f + hi_f) / 2
    rad_f = (hi_f - lo_f) / 2
    mid_iv = iv_from_frac(mid_f)
    h_hi = iv_from_frac(rad_f)[1] + 2
    ctx = TMContext(h_hi)
    b_tm = ctx.var(mid_iv)
    C_tm = ctx.const(C_iv)
    L_hat_tm = [ctx.const(v) for v in L_hat_iv]
    eq4_tm = ctx.const(eq4_coeff_iv)
    b_mid_tm = ctx.const(b_mid_iv)
    A1_tm = ctx.const(A1_iv)
    A2_tm = ctx.const(A2_iv)
    A3_tm = ctx.const(A3_iv)
    delta_tm = ctx.const(delta_iv)

    phi_b_tm = eval_phi_tm(ctx, b_tm, b_mid_tm, A1_tm, A2_tm, A3_tm, delta_tm)
    require(phi_b_tm[2][1] < 0, f"[{branch} #{idx}] Phi(b) >= 0: {iv_to_dec(phi_b_tm[2])}")

    M_tm, psi_tm, _, lam_tm = eval_round_tm(
        ctx, b_tm, C_tm, wr_iv, depths, eks, b_sig_set, L_hat_tm, edges, x_max_iv, eq4_tm
    )
    require(
        b_min_iv[1] <= M_tm[2][0] and M_tm[2][1] <= b_max_iv[0],
        f"[{branch} #{idx}] Invariance FAILED: M={iv_to_dec(M_tm[2])}",
    )
    require(
        lam_tm[2][0] > 0 and lam_tm[2][1] <= ONE,
        f"[{branch} #{idx}] Contraction FAILED: lam={iv_to_dec(lam_tm[2])}",
    )

    phi_M_tm = eval_phi_tm(ctx, M_tm, b_mid_tm, A1_tm, A2_tm, A3_tm, delta_tm)
    delta_tm_res = ctx.add(ctx.div(psi_tm, M_tm), ctx.sub(phi_M_tm, ctx.mul(lam_tm, phi_b_tm)))
    require(
        delta_tm_res[2][0] > 0,
        f"[{branch} #{idx}] Drift FAILED: Delta={iv_to_dec(delta_tm_res[2])}",
    )

    MZ_tm, psiZ_tm = eval_closing_Z_tm(ctx, b_tm, C_tm, wr_iv, L_hat_tm, edges, x_max_iv, eq4_tm)
    require(MZ_tm[2][0] <= 0 <= MZ_tm[2][1], f"[{branch} #{idx}] Closing gate Z does not enclose 0.")
    require(psiZ_tm[2][0] > 0, f"[{branch} #{idx}] Closing gate Psi(Z) <= 0: {iv_to_dec(psiZ_tm[2])}")
    return (phi_b_tm[2][1], lam_tm[2][1], delta_tm_res[2][0], psiZ_tm[2][0])


def validate_cert_schema(cert: dict, *, check_improvement_equality: bool = False) -> None:
    """Strictly validate every certificate schema key against the verified circuit."""
    require(cert.get("constant") == "C_71a", f"Invalid constant: {cert.get('constant')}")
    require(isinstance(cert.get("name"), str) and len(cert["name"].strip()) > 0, "Missing/invalid cert name.")
    require(isinstance(cert.get("epistemic_tier"), str) and len(cert["epistemic_tier"].strip()) > 0, "Missing epistemic_tier.")
    require(isinstance(cert.get("baseline_record_ref"), str) and len(cert["baseline_record_ref"].strip()) > 0, "Missing baseline_record_ref.")
    require(isinstance(cert.get("core_construction"), str) and "AG(2,3)" in cert["core_construction"], "Invalid core_construction.")

    C_f = parse_frac(cert["target_C_rational"])
    base_f = parse_frac(cert["baseline_record_rational"])
    imp_f = parse_frac(cert["strict_improvement_rational"])
    require(C_f > base_f and imp_f > 0, f"Target C={C_f} does not strictly beat baseline {base_f}.")
    if check_improvement_equality:
        require(C_f - base_f == imp_f, f"strict_improvement_rational mismatch: {C_f - base_f} != {imp_f}.")

    spine = cert.get("basic_spine_indices")
    require(isinstance(spine, dict), "Missing basic_spine_indices.")
    expected_spine = {"j_B": 16, "j_A": 17, "j_E": 16, "j_Z": 16}
    require(spine == expected_spine, f"basic_spine_indices mismatch: got {spine}, expected {expected_spine}.")

    require(cert.get("D_signal_bits_U") == [1, 2, 3, 6], f"D_signal_bits_U mismatch: {cert.get('D_signal_bits_U')}.")
    require(cert.get("D_inner_B_edges_V") == [4, 5, 7, 8], f"D_inner_B_edges_V mismatch: {cert.get('D_inner_B_edges_V')}.")
    require(cert.get("A_Y_layer") == 1, f"A_Y_layer mismatch: {cert.get('A_Y_layer')}.")
    require(cert.get("A_Y_bits_U") == [1, 2, 3, 6], f"A_Y_bits_U mismatch: {cert.get('A_Y_bits_U')}.")

    b_sig = cert.get("inner_gate_B_signal_bits")
    require(
        isinstance(b_sig, list)
        and len(b_sig) >= 1
        and all(isinstance(x, int) and not isinstance(x, bool) and 1 <= x <= 8 for x in b_sig)
        and b_sig == sorted(set(b_sig)),
        f"Invalid inner_gate_B_signal_bits (must be non-empty sorted unique subset of {{1..8}}): {b_sig}.",
    )

    depths = cert.get("tower_depths")
    require(
        isinstance(depths, list)
        and len(depths) >= 1
        and all(isinstance(d, int) and not isinstance(d, bool) and d >= 1 for d in depths),
        f"Invalid tower_depths: {depths}.",
    )
    for k_key in ("hi_end_ks", "lo_end_ks"):
        ks = cert.get(k_key)
        require(
            isinstance(ks, list)
            and len(ks) >= 1
            and all(isinstance(k, int) and not isinstance(k, bool) and 1 <= k <= 9 for k in ks),
            f"Invalid {k_key}: {ks}.",
        )

    seed = cert.get("seed_G0")
    require(isinstance(seed, dict) and seed.get("n_vars") == 15, f"Invalid seed_G0.n_vars: {seed}.")
    require(isinstance(seed.get("formula"), str) and len(seed["formula"].strip()) > 0, "Missing seed_G0.formula.")

    prec = cert.get("interval_precision_bits")
    require(
        isinstance(prec, int) and not isinstance(prec, bool) and 1 <= prec <= P,
        f"Invalid interval_precision_bits={prec} (verifier precision P={P}).",
    )


def run_full_certification(
    cert: dict,
    *,
    forged_flip_idx: int | None = None,
    verbose: bool = True,
    parallel_workers: int = 1,
    check_improvement_equality: bool = False,
) -> dict:
    validate_cert_schema(cert, check_improvement_equality=check_improvement_equality)
    L_tab, edges = build_and_verify_ag23_core(forged_flip_idx=forged_flip_idx)
    L_hat_iv = precompute_L_hat_iv(L_tab)

    C_f = parse_frac(cert["target_C_rational"])
    C_iv = iv_from_frac(C_f)
    b_min_f = parse_frac(cert["invariant_interval"]["b_min"])
    b_star_f = parse_frac(cert["invariant_interval"]["b_star"])
    b_max_f = parse_frac(cert["invariant_interval"]["b_max"])
    b_mid_f = parse_frac(cert["invariant_interval"]["b_mid"])
    require(b_min_f < b_star_f < b_max_f, "Invalid invariant interval ordering.")
    require(b_min_f < b_mid_f < b_max_f, "Invalid b_mid outside (b_min, b_max).")

    b_min_iv = iv_from_frac(b_min_f)
    b_max_iv = iv_from_frac(b_max_f)
    b_mid_iv = iv_from_frac(b_mid_f)
    A1_iv = iv_from_frac(parse_frac(cert["lyapunov_polynomial_phi"]["A1"]))
    A2_iv = iv_from_frac(parse_frac(cert["lyapunov_polynomial_phi"]["A2"]))
    A3_iv = iv_from_frac(parse_frac(cert["lyapunov_polynomial_phi"]["A3"]))
    delta_iv = iv_from_frac(parse_frac(cert["lyapunov_polynomial_phi"]["delta"]))
    x_max_iv = iv_from_frac(parse_frac(cert["eq4_private_loss_bound"]["x_abs_max"]))
    eq4_coeff_iv = iv_from_frac(parse_frac(cert["eq4_private_loss_bound"]["coeff_upper_bound"]))

    b0_f, inf0_f = verify_seed_G0(
        b_min_f, b_max_f,
        parse_frac(cert["seed_G0"]["expected_mean_rational"]),
        parse_frac(cert["seed_G0"]["expected_influence_rational"]),
    )

    wr_iv = basic_WR_iv(C_iv, L_tab, edges, max_j=17)
    eq4_lhs_16 = verify_eq4_self_proof(wr_iv[16][0], x_max_iv, eq4_coeff_iv)
    eq4_lhs_17 = verify_eq4_self_proof(wr_iv[17][0], x_max_iv, eq4_coeff_iv)

    depths = list(cert["tower_depths"])
    b_sig_list = list(cert["inner_gate_B_signal_bits"])
    hi_ks = list(cert["hi_end_ks"])
    lo_ks = list(cert["lo_end_ks"])
    raw_n_hi = cert["subdivision"]["n_sub_hi"]
    raw_n_lo = cert["subdivision"]["n_sub_lo"]
    require(
        isinstance(raw_n_hi, int) and not isinstance(raw_n_hi, bool) and raw_n_hi >= 1
        and isinstance(raw_n_lo, int) and not isinstance(raw_n_lo, bool) and raw_n_lo >= 1,
        f"Subdivision counts must be integers >= 1 (got n_sub_hi={raw_n_hi}, n_sub_lo={raw_n_lo}).",
    )
    n_hi = int(raw_n_hi)
    n_lo = int(raw_n_lo)

    sub_specs = []
    for idx in range(n_hi):
        lo_f = b_min_f + (b_star_f - b_min_f) * Fraction(idx, n_hi)
        hi_f = b_min_f + (b_star_f - b_min_f) * Fraction(idx + 1, n_hi)
        sub_specs.append(("hi", idx, lo_f, hi_f, hi_ks))
    for idx in range(n_lo):
        lo_f = b_star_f + (b_max_f - b_star_f) * Fraction(idx, n_lo)
        hi_f = b_star_f + (b_max_f - b_star_f) * Fraction(idx + 1, n_lo)
        sub_specs.append(("lo", idx, lo_f, hi_f, lo_ks))

    # Explicit contiguous exact union coverage check over [b_min, b_star] U [b_star, b_max] = [b_min, b_max]
    require(len(sub_specs) == n_hi + n_lo, "Sub-interval count mismatch.")
    require(sub_specs[0][2] == b_min_f, f"Coverage gap at b_min: {sub_specs[0][2]} != {b_min_f}.")
    require(sub_specs[n_hi - 1][3] == b_star_f, f"Coverage gap at hi/b_star: {sub_specs[n_hi - 1][3]} != {b_star_f}.")
    require(sub_specs[n_hi][2] == b_star_f, f"Coverage gap at lo/b_star: {sub_specs[n_hi][2]} != {b_star_f}.")
    require(sub_specs[-1][3] == b_max_f, f"Coverage gap at b_max: {sub_specs[-1][3]} != {b_max_f}.")
    for k in range(len(sub_specs)):
        require(sub_specs[k][2] < sub_specs[k][3], f"Degenerate sub-interval #{k}.")
        if k + 1 < len(sub_specs):
            require(sub_specs[k][3] == sub_specs[k + 1][2], f"Coverage gap between sub-intervals {k} and {k + 1}.")

    # Fast exact global precondition: verify Phi(b) < 0 across every sub-interval of B first
    for branch, idx, lo_f, hi_f, _ in sub_specs:
        mid_iv = iv_from_frac((lo_f + hi_f) / 2)
        h_hi = iv_from_frac((hi_f - lo_f) / 2)[1] + 2
        ctx_p = TMContext(h_hi)
        phi_chk = eval_phi_tm(
            ctx_p, ctx_p.var(mid_iv), ctx_p.const(b_mid_iv),
            ctx_p.const(A1_iv), ctx_p.const(A2_iv), ctx_p.const(A3_iv), ctx_p.const(delta_iv),
        )
        require(phi_chk[2][1] < 0, f"[{branch} #{idx}] Phi(b) >= 0: {iv_to_dec(phi_chk[2])}")

    # Permutation putting the 4 branch endpoints first (exact same 160-subinterval partition)
    prio_indices = []
    for p_idx in (0, n_hi - 1, n_hi, n_hi + n_lo - 1):
        if 0 <= p_idx < len(sub_specs) and p_idx not in prio_indices:
            prio_indices.append(p_idx)
    ordered_specs = [sub_specs[i] for i in prio_indices] + [
        s for i, s in enumerate(sub_specs) if i not in prio_indices
    ]

    tasks = [
        (
            branch, idx, lo_f.numerator, lo_f.denominator, hi_f.numerator, hi_f.denominator, eks,
            C_iv, wr_iv, depths, b_sig_list, L_hat_iv, edges,
            x_max_iv, eq4_coeff_iv, b_min_iv, b_max_iv, b_mid_iv,
            A1_iv, A2_iv, A3_iv, delta_iv,
        )
        for branch, idx, lo_f, hi_f, eks in ordered_specs
    ]

    min_delta_lo = None
    max_lam_hi = None
    max_phi_hi = None
    min_psiZ_lo = None

    if parallel_workers > 1:
        with ProcessPoolExecutor(max_workers=parallel_workers) as pool:
            for step_i, (phi_hi, lam_hi, delta_lo, psiZ_lo) in enumerate(pool.map(_eval_one_subinterval_worker, tasks), 1):
                max_phi_hi = phi_hi if max_phi_hi is None else max(max_phi_hi, phi_hi)
                max_lam_hi = lam_hi if max_lam_hi is None else max(max_lam_hi, lam_hi)
                min_delta_lo = delta_lo if min_delta_lo is None else min(min_delta_lo, delta_lo)
                min_psiZ_lo = psiZ_lo if min_psiZ_lo is None else min(min_psiZ_lo, psiZ_lo)
                if verbose and (step_i == 1 or step_i % 32 == 0 or step_i == len(tasks)):
                    print(f"    ... verified {step_i}/{len(tasks)} sub-intervals (parallel x{parallel_workers})", flush=True)
    else:
        for step_i, t in enumerate(tasks, 1):
            phi_hi, lam_hi, delta_lo, psiZ_lo = _eval_one_subinterval_worker(t)
            max_phi_hi = phi_hi if max_phi_hi is None else max(max_phi_hi, phi_hi)
            max_lam_hi = lam_hi if max_lam_hi is None else max(max_lam_hi, lam_hi)
            min_delta_lo = delta_lo if min_delta_lo is None else min(min_delta_lo, delta_lo)
            min_psiZ_lo = psiZ_lo if min_psiZ_lo is None else min(min_psiZ_lo, psiZ_lo)
            if verbose and (step_i == 1 or step_i % 32 == 0 or step_i == len(tasks)):
                print(f"    ... verified {step_i}/{len(tasks)} sub-intervals", flush=True)

    # Explicit finite round count N_max from G_0
    b0_iv = iv_from_frac(b0_f)
    inf0_iv = iv_from_frac(inf0_f)
    eta0_iv = iv_add(iv_h(b0_iv), iv_neg_p_log2_p(iv_sub(ONE_IV, iv_sq(b0_iv))))
    psi0_lb = iv_neg(iv_add(eta0_iv, iv_mul(C_iv, iv_add(iv_sub(inf0_iv, ONE_IV), iv_sq(b0_iv)))))
    ctx0 = TMContext(0)
    phi0_iv = eval_phi_tm(
        ctx0, ctx0.const(b0_iv), ctx0.const(b_mid_iv),
        ctx0.const(A1_iv), ctx0.const(A2_iv), ctx0.const(A3_iv), ctx0.const(delta_iv),
    )[2]
    rho0_iv = iv_add(iv_div(psi0_lb, b0_iv), phi0_iv)
    require(min_delta_lo is not None and min_delta_lo > 0, "min_delta_lo missing.")
    n_rounds_ub = 0 if rho0_iv[0] >= 0 else cdiv(-rho0_iv[0], min_delta_lo)

    summary = {
        "status": "CERTIFIED_PASS",
        "target_C": str(C_f),
        "subintervals_verified": len(sub_specs),
        "eq4_lhs_16": iv_to_dec(eq4_lhs_16, 12),
        "eq4_lhs_17": iv_to_dec(eq4_lhs_17, 12),
        "max_phi_hi": iv_to_dec((max_phi_hi, max_phi_hi), 12),
        "max_lam_hi": iv_to_dec((max_lam_hi, max_lam_hi), 12),
        "min_delta_lo": iv_to_dec((min_delta_lo, min_delta_lo), 12),
        "min_psiZ_lo": iv_to_dec((min_psiZ_lo, min_psiZ_lo), 12),
        "rho0_lb": iv_to_dec(rho0_iv, 8),
        "certified_max_rounds": n_rounds_ub,
    }
    if verbose:
        print(f"  [PASS] Target C = {C_f} across {len(sub_specs)} exact Taylor-Model sub-intervals:", flush=True)
        print(f"    Eq. (4) self-proof j=16: {summary['eq4_lhs_16']} < 0.032", flush=True)
        print(f"    Eq. (4) self-proof j=17: {summary['eq4_lhs_17']} < 0.032", flush=True)
        print(f"    max Phi(b) on B:         {summary['max_phi_hi']} < 0", flush=True)
        print(f"    max lambda(b) on B:      {summary['max_lam_hi']} <= 1", flush=True)
        print(f"    min Delta(b) on B:       {summary['min_delta_lo']} > 0", flush=True)
        print(f"    min Psi(Z(b)) on B:      {summary['min_psiZ_lo']} > 0", flush=True)
        print(f"    Seed G_0 rho_lb:         {summary['rho0_lb']} => N_rounds <= {n_rounds_ub}", flush=True)
    return summary


def run_calibration(L_tab, edges):
    c_num_lo = iv_from_frac(Fraction(6521845710923046575, 10 ** 18))
    c_num_hi = iv_from_frac(Fraction(6521845710923046576, 10 ** 18))
    w0_lo = basic_WR_iv(c_num_lo, L_tab, edges, max_j=0)[0][3]
    w0_hi = basic_WR_iv(c_num_hi, L_tab, edges, max_j=0)[0][3]
    require(w0_lo[0] > 0 and w0_hi[1] < 0, "[Num2026] calibration failed.")
    c_vat_lo = iv_from_frac(Fraction(6521851167347822397, 10 ** 18))
    c_vat_hi = iv_from_frac(Fraction(6521851167347822398, 10 ** 18))
    w17_lo = basic_WR_iv(c_vat_lo, L_tab, edges, max_j=17)[17][3]
    w17_hi = basic_WR_iv(c_vat_hi, L_tab, edges, max_j=17)[17][3]
    require(w17_lo[0] > 0 and w17_hi[1] < 0, "[Vat2026] calibration failed.")
    return {"num2026_bracket_ok": True, "vat2026_bracket_ok": True}


def run_negative_controls(base_cert: dict) -> list[dict]:
    def make_case(name: str, mutate_fn, flip_idx: int | None = None):
        c = copy.deepcopy(base_cert)
        mutate_fn(c)
        return (name, c, flip_idx)

    cases = [
        make_case("NC1_impossible_C_6.521851167690", lambda c: c.update({"target_C_rational": "6521851167690/1000000000000"})),
        make_case("NC2_above_peak_C_6.5218511676816", lambda c: c.update({"target_C_rational": "65218511676816/10000000000000"})),
        make_case("NC3_broken_invariance_b_max_too_small", lambda c: c["invariant_interval"].update({"b_max": "45000/100000000"})),
        make_case("NC4_violated_Phi_le_0_small_delta", lambda c: c["lyapunov_polynomial_phi"].update({"delta": "50/1000000"})),
        make_case("NC5_violated_lambda_le_1_tower_8887", lambda c: c.update({"tower_depths": [8, 8, 8, 7]})),
        make_case("NC6_forged_nonmonotone_core_L", lambda c: None, flip_idx=0),
        make_case("NC7_forged_seed_outside_interval", lambda c: c["seed_G0"].update({"expected_mean_rational": "1/16384"})),
        make_case("NC8_broken_A1_slope_zero", lambda c: c["lyapunov_polynomial_phi"].update({"A1": "0/1"})),
        make_case("NC9_linear_Lyapunov_A2_A3_zero_insufficient", lambda c: c["lyapunov_polynomial_phi"].update({"A2": "0/1", "A3": "0/1"})),
        make_case("NC10_forged_eq4_coeff_too_small", lambda c: c["eq4_private_loss_bound"].update({"coeff_upper_bound": "1/100"})),
        make_case("NC11_P1_forged_eq4_coeff_31868e_6", lambda c: c["eq4_private_loss_bound"].update({"coeff_upper_bound": "31868/1000000"})),
        make_case("NC12_P2_coverage_gap_n_sub_hi_zero", lambda c: c["subdivision"].update({"n_sub_hi": 0})),
        make_case("NC13_P3_illegal_bit0_in_inner_B", lambda c: c.update({"inner_gate_B_signal_bits": [0, 1, 2, 3, 4, 5, 6]})),
    ]
    results = []
    for name, c_mut, flip_idx in cases:
        rejected = False
        reason = ""
        try:
            run_full_certification(c_mut, forged_flip_idx=flip_idx, verbose=False)
        except VerificationError as exc:
            rejected = True
            reason = str(exc)
        require(rejected, f"NEGATIVE CONTROL FAILED TO REJECT: {name}!!")
        print(f"  [NEG-CTRL REJECTED] {name:46s} | {reason[:90]}", flush=True)
        results.append({"name": name, "rejected": rejected, "reason": reason})
    return results


def self_audit_no_floats_no_asserts() -> dict:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
    floats = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)]
    float_calls = [
        n.lineno for n in ast.walk(tree)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "float"
    ]
    require(not asserts, f"Found forbidden ast.Assert at lines {asserts}.")
    require(not floats and not float_calls, f"Found forbidden float literals/calls at lines {floats + float_calls}.")
    return {"ast_assert_count": 0, "ast_float_count": 0}


def main() -> int:
    t0 = time.perf_counter()
    cert_path = Path(__file__).resolve().parent / "c71a_lb_cert.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))

    def check_no_json_floats(obj, pth="root"):
        if isinstance(obj, float):
            raise VerificationError(f"Forbidden JSON float at {pth}: {obj}")
        if isinstance(obj, dict):
            for k, v in obj.items():
                check_no_json_floats(v, f"{pth}.{k}")
        elif isinstance(obj, list):
            for idx, v in enumerate(obj):
                check_no_json_floats(v, f"{pth}[{idx}]")

    check_no_json_floats(cert)
    ast_info = self_audit_no_floats_no_asserts()

    workers = min(8, os.cpu_count() or 4)
    print(f"=== ENGINE 1: ZERO-FLOAT 128-BIT TAYLOR-MODEL VERIFIER (C_71a WR #50, workers={workers}) ===", flush=True)
    print(f"  Python optimize flag (-O): {not __debug__} | AST: 0 asserts, 0 floats | JSON: 0 floats", flush=True)
    L_tab, edges = build_and_verify_ag23_core()
    cal = run_calibration(L_tab, edges)
    print("  [CALIBRATION PASS] [Num2026] & [Vat2026] exact 18-digit brackets reproduced.", flush=True)

    main_res = run_full_certification(cert, verbose=True, parallel_workers=workers, check_improvement_equality=True)
    print("\n=== RUNNING 13 FORGED NEGATIVE CONTROLS (INCL. REFEREE #12B PROBES P1/P2/P3) ===", flush=True)
    neg_res = run_negative_controls(cert)
    dt = int(time.perf_counter() - t0)
    print(f"\nALL CHECKS PASSED ({len(neg_res)}/13 negative controls rejected) in {dt}s.", flush=True)

    receipt = {
        "engine": "Engine 1 (Python stdlib 128/160-bit outward-rounded integer 1st-order Taylor models)",
        "optimize_mode_dash_O": not __debug__,
        "ast_audit": ast_info,
        "calibration": cal,
        "certification": main_res,
        "negative_controls_passed": len(neg_res),
        "negative_controls_total": len(neg_res),
        "negative_controls": neg_res,
        "elapsed_seconds": dt,
    }
    out_name = "engine1_receipt_O.json" if not __debug__ else "engine1_receipt.json"
    (Path(__file__).resolve().parent / out_name).write_text(
        json.dumps(receipt, indent=2) + "\n", encoding="utf-8"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
