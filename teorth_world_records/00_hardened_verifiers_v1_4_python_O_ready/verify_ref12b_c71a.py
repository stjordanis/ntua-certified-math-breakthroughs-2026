"""Hostile Referee #12B: Independent From-Scratch Zero-Float 192/224-Bit Outward Interval & Jet Verifier for C_71a.

ZERO shared code with Hunter edbaf570's verify_c71a_lb_independent.py or verify_c71a_lb_engine2.jl!
Independent mathematical & implementation choices:
  - 192-bit fixed-point outward intervals (S = 192, guard SG = 224) using `isqrt`-based
    4-step binary-root argument reduction for ln/log2 (zero lookup tables).
  - Rigorous 1st-order Taylor-Model Jets with full MVT enclosures AND cross-check of
    pivotal-probability sum `cg` against forward-mode AD derivative `M.dv = dM/db` on
    every sub-interval.
  - TRUE Eq. (4) Cauchy-Schwarz private-loss bound using `1/sqrt(m)` (catching Hunter's
    unconservative `sqrt((1-m)/m)` under-bound bug!).
  - Strict validation of ALL certificate fields (basic_spine_indices, U/V sets, A_Y_layer,
    inner_gate_B_signal_bits subset of {1..8}, contiguous gap-free partition of B,
    baseline improvement consistency, intermediate P_i > 0 and Q_i > 0 positivity).
  - Full exhaustive 2^15 Walsh-Hadamard transform of seed G_0 (Parseval=1, exact spectral
    influence == combinatorial influence, exact H(G_0) > 0, exact & conservative round bounds).
  - Zero float literals, zero float() calls, zero ast.Assert statements.
"""
from __future__ import annotations

import ast
import json
import sys
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path


class Ref12BFailure(RuntimeError):
    """Explicit verification failure (never stripped under python -O)."""


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise Ref12BFailure(msg)


def rat_from_str(text: str) -> Fraction:
    must(isinstance(text, str) and "/" in text, f"Expected 'p/q' rational string, got {text!r}")
    parts = text.split("/")
    must(len(parts) == 2, f"Malformed rational string {text!r}")
    p = int(parts[0])
    q = int(parts[1])
    must(q > 0, f"Non-positive rational denominator in {text!r}")
    return Fraction(p, q)


# ---------------------------------------------------------------------------
# Independent 192-bit Fixed-Point Outward Interval Arithmetic (Guard = 224 bits)
# ---------------------------------------------------------------------------
S_BITS = 192
SCALE = 1 << S_BITS
HALF_S = 1 << (S_BITS - 1)

SG_BITS = 224
SCALE_G = 1 << SG_BITS
SHIFT_G = SG_BITS - S_BITS

IV_ZERO = (0, 0)
IV_ONE = (SCALE, SCALE)


def ceil_div(a: int, b: int) -> int:
    must(b > 0, "ceil_div requires positive denominator")
    return -((-a) // b)


def iv_int(n: int) -> tuple[int, int]:
    v = n << S_BITS
    return (v, v)


def iv_rat(r: Fraction) -> tuple[int, int]:
    num = r.numerator << S_BITS
    den = r.denominator
    return (num // den, ceil_div(num, den))


def iv_add(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] + y[0], x[1] + y[1])


def iv_sub(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] - y[1], x[1] - y[0])


def iv_neg(x: tuple[int, int]) -> tuple[int, int]:
    return (-x[1], -x[0])


def iv_mul_int(x: tuple[int, int], k: int) -> tuple[int, int]:
    if k >= 0:
        return (x[0] * k, x[1] * k)
    return (x[1] * k, x[0] * k)


def iv_shl(x: tuple[int, int], k: int) -> tuple[int, int]:
    if k >= 0:
        return (x[0] << k, x[1] << k)
    s = -k
    return (x[0] >> s, ceil_div(x[1], 1 << s))


def iv_mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    a, b = x
    c, d = y
    if a >= 0 and c >= 0:
        return ((a * c) >> S_BITS, ceil_div(b * d, SCALE))
    p1 = a * c
    p2 = a * d
    p3 = b * c
    p4 = b * d
    return (min(p1, p2, p3, p4) >> S_BITS, ceil_div(max(p1, p2, p3, p4), SCALE))


def iv_sq(x: tuple[int, int]) -> tuple[int, int]:
    a, b = x
    if a >= 0:
        return ((a * a) >> S_BITS, ceil_div(b * b, SCALE))
    if b <= 0:
        return ((b * b) >> S_BITS, ceil_div(a * a, SCALE))
    m = -a if -a > b else b
    return (0, ceil_div(m * m, SCALE))


def iv_div(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    a, b = x
    c, d = y
    must(c > 0 or d < 0, "Interval division straddles zero")
    if d < 0:
        a, b = -b, -a
        c, d = -d, -c
    # Now 0 < c <= d
    aS = a << S_BITS
    bS = b << S_BITS
    if a >= 0:
        return (aS // d, ceil_div(bS, c))
    if b <= 0:
        return (aS // c, ceil_div(bS, d))
    return (aS // c, ceil_div(bS, c))


def iv_sqrt(x: tuple[int, int]) -> tuple[int, int]:
    a, b = x
    must(a >= 0, "Interval sqrt of negative interval")
    lo = math.isqrt(a << S_BITS)
    bS = b << S_BITS
    r = math.isqrt(bS)
    hi = r if r * r == bS else r + 1
    return (lo, hi)


def iv_abs(x: tuple[int, int]) -> tuple[int, int]:
    a, b = x
    if a >= 0:
        return (a, b)
    if b <= 0:
        return (-b, -a)
    return (0, -a if -a > b else b)


def iv_fmt(x: tuple[int, int], digits: int = 15) -> str:
    ten = 10 ** digits
    def one(v: int, round_up: bool) -> str:
        if v == 0:
            return "0." + "0" * digits
        neg = v < 0
        av = -v if neg else v
        if (round_up and not neg) or ((not round_up) and neg):
            sc = ceil_div(av * ten, SCALE)
        else:
            sc = (av * ten) // SCALE
        return ("-" if neg else "") + f"{sc // ten}.{sc % ten:0{digits}d}"
    return f"[{one(x[0], False)}, {one(x[1], True)}]"


# ---------------------------------------------------------------------------
# Independent isqrt-Reduced Outward Logarithm (ZERO lookup tables!)
# For w >= SCALE_G in guard precision: ln(w / SCALE_G) = 2*atanh((w-G)/(w+G)).
# ---------------------------------------------------------------------------
def _two_atanh_guard(p: int, q: int) -> tuple[int, int]:
    """Outward 224-bit guard enclosure of 2 * atanh(p/q) * 2^SG for 0 <= p < q."""
    must(0 <= p < q, "Invalid atanh argument")
    if p == 0:
        return (0, 0)
    p2 = p * p
    q2 = q * q
    # Exact series: sum_{m>=0} 2 * (p/q)^(2m+1) / (2m+1)
    t_lo = (2 * SCALE_G * p) // q
    t_hi = ceil_div(2 * SCALE_G * p, q)
    s_lo = t_lo
    s_hi = t_hi
    denom = 1
    while True:
        denom += 2
        t_lo = (t_lo * p2) // q2
        t_hi = ceil_div(t_hi * p2, q2)
        s_lo += t_lo // denom
        s_hi += ceil_div(t_hi, denom)
        if t_hi <= 4:
            # Rigorous geometric tail bound starting at denom + 2:
            # sum_{j>=1} t_hi * (p2/q2)^j / (denom + 2j) <= t_hi * p2 / ((denom + 2) * (q2 - p2))
            s_hi += ceil_div(t_hi * p2, (denom + 2) * (q2 - p2))
            break
    return (s_lo, s_hi)


LN2_G_LO, LN2_G_HI = _two_atanh_guard(1, 3)
LN2_IV = (LN2_G_LO >> SHIFT_G, ceil_div(LN2_G_HI, 1 << SHIFT_G))
INV_LN2_IV = iv_div(IV_ONE, LN2_IV)


def _compute_inv_e() -> tuple[int, int]:
    """Rigorous outward enclosure of e^{-1} = sum_{k>=0} (-1)^k / k! in 192-bit scale."""
    lo = 0
    hi = 0
    fact = 1
    # Stop at odd k = 99 so exact value in (S_99, S_99 + 1/100!) and 100! >> 2^224
    for k in range(100):
        if k > 0:
            fact *= k
        q_lo = SCALE_G // fact
        q_hi = ceil_div(SCALE_G, fact)
        if k % 2 == 0:
            lo += q_lo
            hi += q_hi
        else:
            lo -= q_hi
            hi -= q_lo
    # Remainder 0 < SCALE_G / 100! < 1
    return (lo >> SHIFT_G, ceil_div(hi + 1, 1 << SHIFT_G))


INV_E_IV = _compute_inv_e()
H_PEAK_HI = iv_div(INV_E_IV, LN2_IV)[1]


def log2_pt(a: int) -> tuple[int, int]:
    """Outward 192-bit enclosure of log2(a / 2^S_BITS) via 4 isqrt reductions."""
    must(a > 0, "log2 of non-positive integer")
    bl = a.bit_length()
    k = bl - 1 - S_BITS
    lead = 1 << (bl - 1)
    if a == lead:
        v = k << S_BITS
        return (v, v)
    # Normalize u = a / lead in (1, 2) represented in guard scale 2^SG:
    # u_g = a * 2^(SG - (bl - 1))
    shift = SG_BITS - (bl - 1)
    if shift >= 0:
        w_lo = a << shift
        w_hi = w_lo
    else:
        rs = -shift
        w_lo = a >> rs
        w_hi = ceil_div(a, 1 << rs)
    # 4 outward-rounded square roots so w in [1, 2^(1/16)) -> r < 0.0217
    for _ in range(4):
        w_lo = math.isqrt(w_lo << SG_BITS)
        t_hi = w_hi << SG_BITS
        r = math.isqrt(t_hi)
        w_hi = r if r * r == t_hi else r + 1
    # Since w_lo <= w_exact <= w_hi and ln is strictly increasing:
    ln_lo = _two_atanh_guard(w_lo - SCALE_G, w_lo + SCALE_G)[0] << 4
    ln_hi = _two_atanh_guard(w_hi - SCALE_G, w_hi + SCALE_G)[1] << 4
    frac_lo = (ln_lo << S_BITS) // LN2_G_HI
    frac_hi = ceil_div(ln_hi << S_BITS, LN2_G_LO)
    base = k << S_BITS
    return (base + frac_lo, base + frac_hi)


def iv_log2(x: tuple[int, int]) -> tuple[int, int]:
    a, b = x
    must(a > 0, "iv_log2 on non-positive interval")
    if a == b:
        return log2_pt(a)
    return (log2_pt(a)[0], log2_pt(b)[1])


# Self-verify 1/5 < e^(-3/2) so h''(u) > 0 on [-1/5, 1/5]
must(
    iv_div(iv_int(3), LN2_IV)[1] < iv_mul_int(iv_log2(iv_int(5)), 2)[0],
    "Failed self-proof 1/5 < e^(-3/2)",
)
FIFTH_BOUND = SCALE // 5


def neg_plog2p_pt(p: int) -> tuple[int, int]:
    if p <= 0 or p >= SCALE:
        return IV_ZERO
    lg_lo, lg_hi = log2_pt(p)
    return ((p * (-lg_hi)) >> S_BITS, ceil_div(p * (-lg_lo), SCALE))


def iv_neg_plog2p(p: tuple[int, int]) -> tuple[int, int]:
    a, b = p
    must(0 <= a and b <= SCALE, "p outside [0, 1] in iv_neg_plog2p")
    if b <= INV_E_IV[0]:
        return (neg_plog2p_pt(a)[0], neg_plog2p_pt(b)[1])
    if a >= INV_E_IV[1]:
        return (neg_plog2p_pt(b)[0], neg_plog2p_pt(a)[1])
    fa = neg_plog2p_pt(a)
    fb = neg_plog2p_pt(b)
    return (min(fa[0], fb[0]), H_PEAK_HI)


def iv_h(t: tuple[int, int]) -> tuple[int, int]:
    return iv_neg_plog2p(iv_sq(t))


def h_prime_pt(u: int) -> tuple[int, int]:
    if u == 0:
        return IV_ZERO
    au = -u if u < 0 else u
    u2 = iv_sq((au, au))
    val = iv_mul(iv_mul_int((au, au), 2), iv_neg(iv_add(iv_log2(u2), INV_LN2_IV)))
    return val if u > 0 else iv_neg(val)


def iv_h_prime(r: tuple[int, int]) -> tuple[int, int]:
    a, b = r
    if a == 0 and b == 0:
        return IV_ZERO
    if a > 0 or b < 0:
        return iv_mul(iv_mul_int(r, -2), iv_add(iv_log2(iv_sq(r)), INV_LN2_IV))
    must(-a <= FIFTH_BOUND and b <= FIFTH_BOUND, "Zero-crossing exceeds 1/5 in iv_h_prime")
    return (h_prime_pt(a)[0], h_prime_pt(b)[1])


def H2_pt(p: int) -> tuple[int, int]:
    if p <= 0 or p >= SCALE:
        return IV_ZERO
    return iv_add(neg_plog2p_pt(p), neg_plog2p_pt(SCALE - p))


def iv_H2(p: tuple[int, int]) -> tuple[int, int]:
    a, b = p
    must(0 <= a and b <= SCALE, "p outside [0, 1] in iv_H2")
    if b <= HALF_S:
        return (H2_pt(a)[0], H2_pt(b)[1])
    if a >= HALF_S:
        return (H2_pt(b)[0], H2_pt(a)[1])
    ha = H2_pt(a)
    hb = H2_pt(b)
    return (min(ha[0], hb[0]), SCALE)


# ---------------------------------------------------------------------------
# Independent 1st-Order Centered Jet Enclosure (vc, dv, rng, is_const)
# Note: explicitly tracks is_const so memoization can NEVER conflate const/non-const.
# ---------------------------------------------------------------------------
class JetSpace:
    __slots__ = ("rad_iv", "zero", "one")

    def __init__(self, rad_hi: int) -> None:
        must(rad_hi >= 0, "Negative radius")
        self.rad_iv = (-rad_hi, rad_hi)
        self.zero = (IV_ZERO, IV_ZERO, IV_ZERO, True)
        self.one = (IV_ONE, IV_ZERO, IV_ONE, True)

    def const(self, c: tuple[int, int]):
        return (c, IV_ZERO, c, True)

    def build(self, vc: tuple[int, int], dv: tuple[int, int], is_const: bool = False):
        if is_const or dv == IV_ZERO:
            return (vc, IV_ZERO, vc, True)
        return (vc, dv, iv_add(vc, iv_mul(dv, self.rad_iv)), False)

    def var(self, center: tuple[int, int]):
        return self.build(center, IV_ONE, False)

    def add(self, x, y):
        if x[3] and y[3]:
            v = iv_add(x[0], y[0])
            return (v, IV_ZERO, v, True)
        return self.build(iv_add(x[0], y[0]), iv_add(x[1], y[1]))

    def sub(self, x, y):
        if x[3] and y[3]:
            v = iv_sub(x[0], y[0])
            return (v, IV_ZERO, v, True)
        return self.build(iv_sub(x[0], y[0]), iv_sub(x[1], y[1]))

    def neg(self, x):
        return (iv_neg(x[0]), iv_neg(x[1]), iv_neg(x[2]), x[3])

    def shl(self, x, k: int):
        return (iv_shl(x[0], k), iv_shl(x[1], k), iv_shl(x[2], k), x[3])

    def mul(self, x, y):
        if x[3] and y[3]:
            v = iv_mul(x[0], y[0])
            return (v, IV_ZERO, v, True)
        vc = iv_mul(x[0], y[0])
        if x[3]:
            dv = iv_mul(x[0], y[1])
        elif y[3]:
            dv = iv_mul(x[1], y[0])
        else:
            dv = iv_add(iv_mul(x[1], y[2]), iv_mul(x[2], y[1]))
        return self.build(vc, dv)

    def sq(self, x):
        if x[3]:
            v = iv_sq(x[0])
            return (v, IV_ZERO, v, True)
        return self.build(iv_sq(x[0]), iv_mul_int(iv_mul(x[2], x[1]), 2))

    def div(self, x, y):
        vc = iv_div(x[0], y[0])
        if x[3] and y[3]:
            return (vc, IV_ZERO, vc, True)
        # Rigorous MVT quotient rule:
        # f'(b)g(b) - f(b)g'(b) = [f'(b)g(c) - f(c)g'(b)] + (b-c)[f'(b)g'(xi2) - f'(xi1)g'(b)]
        main = iv_sub(iv_mul(x[1], y[0]), iv_mul(x[0], y[1]))
        wA = x[1][1] - x[1][0]
        wB = y[1][1] - y[1][0]
        absA = max(abs(x[1][0]), abs(x[1][1]))
        absB = max(abs(y[1][0]), abs(y[1][1]))
        cross = ceil_div(wA * absB + absA * wB, SCALE)
        rem = iv_mul(self.rad_iv, (-cross, cross))
        dv = iv_div(iv_add(main, rem), iv_sq(y[2]))
        return self.build(vc, dv)

    def log2(self, x):
        vc = iv_log2(x[0])
        if x[3]:
            return (vc, IV_ZERO, vc, True)
        dv = iv_div(x[1], iv_mul(x[2], LN2_IV))
        return self.build(vc, dv)

    def h(self, x):
        vc = iv_h(x[0])
        if x[3]:
            return (vc, IV_ZERO, vc, True)
        dv = iv_mul(iv_h_prime(x[2]), x[1])
        return self.build(vc, dv)

    def H2_biased(self, x):
        pc = iv_shl(iv_add(IV_ONE, x[0]), -1)
        vc = iv_H2(pc)
        if x[3]:
            return (vc, IV_ZERO, vc, True)
        ratio = iv_div(iv_sub(IV_ONE, x[2]), iv_add(IV_ONE, x[2]))
        dH = iv_shl(iv_log2(ratio), -1)
        return self.build(vc, iv_mul(dH, x[1]))


# ---------------------------------------------------------------------------
# AG(2,3) Core Construction, Verification & Basic Spine (Eq. 3)
# ---------------------------------------------------------------------------
def verify_ag23_core(flip_entry: int | None = None):
    def cell(r: int, c: int) -> int:
        return 3 * (r % 3) + (c % 3)

    pos_lines = [sum(1 << cell(r, c) for c in range(3)) for r in range(3)] + [
        sum(1 << cell(r, c) for r in range(3)) for c in range(3)
    ]
    neg_lines = [sum(1 << cell(t, t + s) for t in range(3)) for s in range(3)] + [
        sum(1 << cell(t, -t + s) for t in range(3)) for s in range(3)
    ]
    L = [0] * 512
    zeros = set()
    for x in range(512):
        p = any((x & m) == m for m in pos_lines)
        n = any(((511 ^ x) & m) == m for m in neg_lines)
        must(not (p and n), f"AG(2,3) positive/negative overlap at {x}")
        if p:
            L[x] = 1
        elif n:
            L[x] = -1
        else:
            zeros.add(x)

    if flip_entry is not None:
        L[flip_entry] = -L[flip_entry] if L[flip_entry] != 0 else 1

    # Full 9 * 256 edge monotonicity check
    for x in range(512):
        for i in range(9):
            if not ((x >> i) & 1):
                must(L[x] <= L[x | (1 << i)], f"Core L non-monotone on ({x}, {x | (1 << i)})")

    must(L.count(1) == 247 and L.count(-1) == 247 and len(zeros) == 18, "Core counts invalid")

    edges: list[tuple[int, int, list[int]] | None] = [None] * 9
    for x in sorted(zeros):
        nbrs = [i for i in range(9) if (x ^ (1 << i)) in zeros]
        must(len(nbrs) == 1, f"Zero vertex {x} is not an isolated gap edge endpoint")
        i = nbrs[0]
        y = x ^ (1 << i)
        if x < y:
            must(edges[i] is None, f"Duplicate gap edge for bit {i}")
            sig = [1 if ((x >> j) & 1) else -1 for j in range(9)]
            sig[i] = 0
            edges[i] = (x, y, sig)
    must(all(e is not None for e in edges), "Missing gap edge")
    edges_clean = [e for e in edges if e is not None]

    # Explicit non-adjacency check between all pairs of distinct gap edges
    for i in range(9):
        for j in range(i + 1, 9):
            for u in edges_clean[i][:2]:
                for v in edges_clean[j][:2]:
                    must((u ^ v).bit_count() >= 2, f"Distinct gap edges {i},{j} are adjacent!")

    # Sign-change duality verification
    perm = [cell(r + c, r - c) for r in range(3) for c in range(3)]
    must(perm[0] == 0, "Duality permutation must fix bit 0")
    for x in range(512):
        y = 0
        for i in range(9):
            if not ((x >> i) & 1):
                y |= 1 << perm[i]
        must(L[y] == -L[x], f"Core L duality failed at {x}")

    # Uniform WHT of L
    wht = list(L)
    for b in range(9):
        step = 1 << b
        for base in range(0, 512, 2 * step):
            for j in range(base, base + step):
                u0, u1 = wht[j], wht[j + step]
                wht[j], wht[j + step] = u0 + u1, u1 - u0
    for i in range(9):
        must(wht[1 << i] == 114, f"Singleton WHT mismatch at bit {i}: {wht[1 << i]}")
    L_hat_iv = [iv_shl(iv_int(v), -9) for v in wht]
    return L, edges_clean, L_hat_iv, perm


def compute_basic_spine(C_iv: tuple[int, int], L: list[int], edges, max_j: int):
    L_w = list(L)
    D_w = [0] * 512
    for i in range(9):
        x0, x1, _ = edges[i]
        D_w[x0] = -1
        D_w[x1] = 1
    for b in range(9):
        step = 1 << b
        for base in range(0, 512, 2 * step):
            for j in range(base, base + step):
                L_w[j], L_w[j + step] = L_w[j] + L_w[j + step], L_w[j + step] - L_w[j]
                D_w[j], D_w[j + step] = D_w[j] + D_w[j + step], D_w[j + step] - D_w[j]
    L_iv = [iv_shl(iv_int(v), -9) for v in L_w]
    D_iv = [iv_shl(iv_int(v), -9) for v in D_w]
    nz = [S for S in range(1, 512) if L_w[S] != 0 or D_w[S] != 0]

    m = IV_ZERO
    psi_R = IV_ZERO
    spine = []
    for _ in range(max_j + 1):
        h_lo = 0
        h_hi = 0
        for S in nz:
            cS = iv_add(L_iv[S], iv_mul(m, D_iv[S]))
            hs = iv_h(cS)
            h_lo += hs[0]
            h_hi += hs[1]
        p_j = iv_shl(iv_add(iv_int(57), m), -8)
        inner = iv_sub(iv_sub(psi_R, iv_h(m)), iv_mul_int(iv_sq(m), 16))
        psi_W = iv_add(
            iv_sub(
                iv_add((h_lo, h_hi), iv_shl(iv_int(144), -8)),
                iv_shl(iv_mul_int(C_iv, 266), -8),
            ),
            iv_shl(iv_mul_int(inner, 9), -8),
        )
        spine.append((m, psi_R, p_j, psi_W))
        p2 = iv_sq(p_j)
        p3 = iv_mul(p2, p_j)
        p4 = iv_sq(p2)
        psi_R = iv_mul(iv_add(iv_add(IV_ONE, p_j), iv_add(p2, p3)), psi_W)
        m = p4
    return spine


def verify_eq4_true_bound(
    m_iv: tuple[int, int],
    x_max_iv: tuple[int, int],
    coeff_ub_iv: tuple[int, int],
) -> tuple[tuple[int, int], tuple[int, int]]:
    """Verify TRUE Cauchy-Schwarz Eq. (4) bound:
        m*(1-m) * (3/ln(2) + 2*log2(1/sqrt(m) + x_max)) < coeff_ub
    Also computes Hunter's unconservative sqrt((1-m)/m) expression for diagnostic comparison.
    """
    one_m = iv_sub(IV_ONE, m_iv)
    weight = iv_mul(m_iv, one_m)
    # TRUE Cauchy-Schwarz bound: 1 / sqrt(m)
    arg_true = iv_add(iv_sqrt(iv_div(IV_ONE, m_iv)), x_max_iv)
    lhs_true = iv_mul(weight, iv_add(iv_div(iv_int(3), LN2_IV), iv_mul_int(iv_log2(arg_true), 2)))
    must(
        lhs_true[1] < coeff_ub_iv[0],
        f"TRUE Eq. (4) bound FAILED: lhs_true={iv_fmt(lhs_true, 12)} >= ub={iv_fmt(coeff_ub_iv, 12)}",
    )
    # Diagnostic: Hunter's sqrt((1-m)/m) expression
    arg_hunter = iv_add(iv_sqrt(iv_div(one_m, m_iv)), x_max_iv)
    lhs_hunter = iv_mul(weight, iv_add(iv_div(iv_int(3), LN2_IV), iv_mul_int(iv_log2(arg_hunter), 2)))
    return lhs_true, lhs_hunter


# ---------------------------------------------------------------------------
# Gate Evaluation (Eq. 2) & Full Round Evaluation
# ---------------------------------------------------------------------------
def eval_core_N(
    js: JetSpace,
    xs: list,
    edge_specs: list,
    C_j,
    L_hat_j: list,
    edges,
    x_max_iv: tuple[int, int],
    eq4_j,
):
    is_z = [x[3] and x[0] == IV_ZERO for x in xs]
    vs = [js.one if is_z[i] else js.sub(js.one, js.sq(xs[i])) for i in range(9)]
    for i in range(9):
        must(vs[i][2][0] > 0, f"Variance v_{i} non-positive")

    # Exact uniform WHT of edge deltas
    delta = [js.zero] * 512
    for i in range(9):
        t_i, a_i, _, _ = edge_specs[i]
        x0, x1, _ = edges[i]
        delta[x0] = js.sub(t_i, a_i)
        delta[x1] = js.add(t_i, a_i)
    for b in range(9):
        step = 1 << b
        for base in range(0, 512, 2 * step):
            for j in range(base, base + step):
                u0, u1 = delta[j], delta[j + step]
                if u0 is js.zero and u1 is js.zero:
                    continue
                delta[j] = js.add(u0, u1)
                delta[j + step] = js.sub(u1, u0)

    f = [js.add(L_hat_j[T], js.shl(delta[T], -9)) for T in range(512)]

    # Upward Mobius transform: bits 1..8 first to isolate t0_exact = E[N | X_0 = 0]
    for b in range(1, 9):
        if is_z[b]:
            continue
        xb = xs[b]
        step = 1 << b
        for base in range(0, 512, 2 * step):
            for j in range(base, base + step):
                f[j] = js.add(f[j], js.mul(xb, f[j + step]))
    t0_exact = f[0]
    if not is_z[0]:
        x0v = xs[0]
        for base in range(0, 512, 2):
            f[base] = js.add(f[base], js.mul(x0v, f[base + 1]))

    M = f[0]
    Ps = [f[1 << i] for i in range(9)]
    for i in range(9):
        must(Ps[i][2][0] > 0, f"Pivotal probability P_{i} not strictly positive")

    # Product weights w_S and log2(w_S)
    w = [js.one] * 512
    logw = [js.zero] * 512
    log_vs = [js.zero if v is js.one else js.log2(v) for v in vs]
    for b in range(9):
        v = vs[b]
        step = 1 << b
        if v is js.one:
            for S in range(step):
                w[S | step] = w[S]
                logw[S | step] = logw[S]
            continue
        lv = log_vs[b]
        for S in range(step):
            w[S | step] = js.mul(w[S], v)
            logw[S | step] = js.add(logw[S], lv)

    H_vlo = 0
    H_vhi = 0
    H_dlo = 0
    H_dhi = 0
    memo_h: dict[tuple[tuple[int, int], tuple[int, int], bool], tuple[tuple[int, int], tuple[int, int]]] = {}
    for S in range(1, 512):
        fS = f[S]
        if fS[3] and fS[0] == IV_ZERO:
            continue
        key = (fS[0], fS[2], fS[3])
        pair = memo_h.get(key)
        if pair is None:
            pair = (iv_h(fS[0]), IV_ZERO if fS[3] else iv_h_prime(fS[2]))
            memo_h[key] = pair
        h_vc, dh_rng = pair
        hS = (h_vc, IV_ZERO, h_vc, True) if fS[3] else js.build(h_vc, iv_mul(dh_rng, fS[1]))
        if w[S] is js.one:
            term = hS
        else:
            term = js.mul(w[S], js.sub(hS, js.mul(js.sq(fS), logw[S])))
        H_vlo += term[0][0]
        H_vhi += term[0][1]
        H_dlo += term[1][0]
        H_dhi += term[1][1]
    H_ne = js.build((H_vlo, H_vhi), (H_dlo, H_dhi))

    oM2 = js.sub(js.one, js.sq(M))
    must(oM2[2][0] > 0, "1 - M^2 non-positive")
    sum_vP = js.zero
    for i in range(9):
        sum_vP = js.add(sum_vP, Ps[i] if vs[i] is js.one else js.mul(vs[i], Ps[i]))
    psi_core = js.sub(
        js.add(H_ne, js.mul(oM2, js.add(js.log2(oM2), C_j))),
        js.mul(C_j, sum_vP),
    )

    H2s = [js.one if is_z[i] else js.H2_biased(xs[i]) for i in range(9)]
    sum_H2 = js.zero
    for h2 in H2s:
        sum_H2 = js.add(sum_H2, h2)

    Qs = []
    psi_edges = js.zero
    q_base = js.const(iv_shl(IV_ONE, -8))
    for i in range(9):
        _, _, sig = edges[i]
        Qi = q_base
        for j in range(9):
            if j != i and not is_z[j]:
                fac = js.add(js.one, xs[j]) if sig[j] == 1 else js.sub(js.one, xs[j])
                Qi = js.mul(Qi, fac)
        must(Qi[2][0] > 0, f"Edge probability Q_{i} non-positive")
        Qs.append(Qi)
        ei = js.add(js.neg(js.log2(Qi)), js.sub(sum_H2, H2s[i]))
        t_i, a_i, psi_Bi, use_eq4 = edge_specs[i]
        if use_eq4:
            x_abs = iv_abs(xs[i][2])
            must(x_abs[1] <= x_max_iv[0], f"Eq. (4) |x_{i}|={iv_fmt(x_abs, 10)} > x_max")
            m = a_i
            loss = js.zero if is_z[i] else js.mul(js.sq(xs[i]), eq4_j)
            Pcal = js.add(
                js.sub(
                    js.sub(js.sub(psi_Bi, js.mul(C_j, js.sub(js.one, m))), js.h(m)),
                    loss,
                ),
                js.mul(js.sub(js.one, js.sq(m)), ei),
            )
        else:
            z_i = js.add(t_i, js.mul(a_i, xs[i]))
            g_i = js.sub(js.one, js.sq(z_i))
            must(g_i[2][0] > 0, f"Edge g_{i} = 1 - z_{i}^2 non-positive")
            va = js.mul(vs[i], a_i)
            va2 = js.mul(va, a_i)
            h_sa = (
                js.h(a_i)
                if vs[i] is js.one
                else js.mul(vs[i], js.sub(js.h(a_i), js.mul(js.sq(a_i), log_vs[i])))
            )
            Pcal = js.add(
                js.sub(
                    js.sub(js.sub(psi_Bi, js.mul(g_i, js.log2(g_i))), h_sa),
                    js.mul(C_j, js.sub(g_i, va)),
                ),
                js.mul(js.sub(g_i, va2), ei),
            )
        psi_edges = js.add(psi_edges, js.mul(Qi, Pcal))

    return M, js.add(psi_core, psi_edges), Ps, Qs, t0_exact


def eval_round_jet(
    js: JetSpace,
    b_j,
    C_j,
    spine,
    cfg: dict,
    end_ks: list[int],
    L_hat_j: list,
    edges,
    x_max_iv: tuple[int, int],
    eq4_j,
):
    U_set = set(cfg["U_bits"])
    V_set = set(cfg["V_bits"])
    AY_set = set(cfg["AY_bits"])
    AY_layer = cfg["AY_layer"]
    B_sig_set = set(cfg["B_sig_bits"])

    m_B = js.const(spine[cfg["j_B"]][0])
    psi_B = js.const(spine[cfg["j_B"]][1])
    m_A = js.const(spine[cfg["j_A"]][0])
    psi_A = js.const(spine[cfg["j_A"]][1])
    m_E = js.const(spine[cfg["j_E"]][0])
    psi_E = js.const(spine[cfg["j_E"]][1])

    specs_WB = [(js.zero, m_B, psi_B, True)] * 9
    specs_WA = [(js.zero, m_A, psi_A, True)] * 9
    specs_WE = [(js.zero, m_E, psi_E, True)] * 9

    # Inner gate B: 4 layers of W_{j_B} with signals on B_sig_set at outermost layer 3
    cm, cp, cg, ct, ca = js.zero, js.zero, js.zero, js.zero, js.one
    for lay in range(4):
        xs_L = [cm] + ([b_j if i in B_sig_set else js.zero for i in range(1, 9)] if lay == 3 else [js.zero] * 8)
        ML, pL, PL, _, t0L = eval_core_N(js, xs_L, specs_WB, C_j, L_hat_j, edges, x_max_iv, eq4_j)
        sg = js.zero
        if lay == 3:
            for i in B_sig_set:
                sg = js.add(sg, PL[i])
        ct = js.add(t0L, js.mul(PL[0], ct))
        ca = js.mul(PL[0], ca)
        cp = js.add(pL, js.mul(PL[0], cp))
        cg = js.add(sg, js.mul(PL[0], cg))
        cm = ML
    B0 = (ct, ca, cp, cg)

    def eval_A(xm, has_prev: bool, ym, yp, yg):
        xs_D = [xm] + [b_j if i in U_set else js.zero for i in range(1, 9)]
        specs_D = [
            (B0[0], B0[1], B0[2], False) if i in V_set else (js.zero, m_A, psi_A, True)
            for i in range(9)
        ]
        MD, pD, PD, QD, t0D = eval_core_N(js, xs_D, specs_D, C_j, L_hat_j, edges, x_max_iv, eq4_j)
        pg = js.zero
        for i in V_set:
            pg = js.add(pg, js.mul(QD[i], B0[3]))
        for i in U_set:
            pg = js.add(pg, PD[i])
        ctA, caA, cmA, cpA, cgA = t0D, PD[0], MD, pD, pg
        for lay in range(1, 4):
            inject_Y = (lay == AY_layer) and has_prev
            xs_L = [cmA] + [ym if (inject_Y and i in AY_set) else js.zero for i in range(1, 9)]
            ML, pL, PL, _, t0L = eval_core_N(js, xs_L, specs_WA, C_j, L_hat_j, edges, x_max_iv, eq4_j)
            yp_h = js.zero
            if inject_Y:
                for i in AY_set:
                    yp_h = js.add(yp_h, PL[i])
            ctA = js.add(t0L, js.mul(PL[0], ctA))
            caA = js.mul(PL[0], caA)
            cpA = js.add(js.add(pL, js.mul(PL[0], cpA)), js.mul(yp_h, yp))
            cgA = js.add(js.mul(PL[0], cgA), js.mul(yp_h, yg))
            cmA = ML
        return ctA, caA, cpA, cgA

    # Multi-level merging tower
    has_prev = False
    pm, pp, pg = js.zero, js.zero, js.zero
    for depth in cfg["depths"]:
        xm, xp, xg = js.zero, js.zero, js.zero
        for _ in range(depth):
            tA, aA, pA, gA = eval_A(xm, has_prev, pm, pp, pg)
            MJ, pJ, PJ, QJ, _ = eval_core_N(
                js, [xm] * 9, [(tA, aA, pA, False)] * 9, C_j, L_hat_j, edges, x_max_iv, eq4_j
            )
            sumP = js.zero
            sumQ = js.zero
            for i in range(9):
                sumP = js.add(sumP, PJ[i])
                sumQ = js.add(sumQ, QJ[i])
            xp = js.add(pJ, js.mul(sumP, xp))
            xg = js.add(js.mul(sumQ, gA), js.mul(sumP, xg))
            xm = MJ
        pm, pp, pg = xm, xp, xg
        has_prev = True

    # End-of-round expansion layers
    cm, cp, cg = pm, pp, pg
    for k in end_ks:
        xs_E = [cm if i < k else js.zero for i in range(9)]
        ME, pE, PE, _, _ = eval_core_N(js, xs_E, specs_WE, C_j, L_hat_j, edges, x_max_iv, eq4_j)
        mult = js.zero
        for i in range(k):
            mult = js.add(mult, PE[i])
        cp = js.add(pE, js.mul(mult, cp))
        cg = js.mul(mult, cg)
        cm = ME

    # INDEPENDENT AD DERIVATIVE CROSS-CHECK:
    # Pivotal-probability sum `cg` MUST equal AD derivative `cm.dv = dM/db`!
    must(
        cg[2][0] <= cm[1][1] and cm[1][0] <= cg[2][1],
        f"AD derivative mismatch: cg={iv_fmt(cg[2], 12)} vs dM/db={iv_fmt(cm[1], 12)}",
    )
    lam = js.div(js.mul(b_j, cg), cm)
    return cm, cp, cg, lam


def eval_phi_jet(js: JetSpace, x, b_mid, A1, A2, A3, delta):
    u = js.sub(x, b_mid)
    u2 = js.sq(u)
    u3 = js.mul(u2, u)
    return js.sub(js.add(js.sub(js.mul(A1, u), js.mul(A2, u2)), js.mul(A3, u3)), delta)


def verify_seed_G0_full(
    b_min_r: Fraction,
    b_max_r: Fraction,
    exp_mean: Fraction,
    exp_inf: Fraction,
    n_vars: int,
):
    must(n_vars == 15, f"Expected seed G_0 n_vars=15, got {n_vars}")
    N = 1 << n_vars
    and_mask = ((1 << 11) - 1) << 1
    or_mask = ((1 << 3) - 1) << 12
    tbl = [1 if ((x & 1) or (((x & and_mask) == and_mask) and (x & or_mask))) else -1 for x in range(N)]

    piv = 0
    for x in range(N):
        for i in range(n_vars):
            if not ((x >> i) & 1):
                y = x | (1 << i)
                must(tbl[x] <= tbl[y], f"Seed G_0 non-monotone on ({x}, {y})")
                if tbl[x] < tbl[y]:
                    piv += 1

    # Exact integer Walsh-Hadamard transform over all 32,768 subsets
    w = list(tbl)
    for b in range(n_vars):
        step = 1 << b
        for base in range(0, N, 2 * step):
            for j in range(base, base + step):
                u0, u1 = w[j], w[j + step]
                w[j], w[j + step] = u0 + u1, u1 - u0

    mean_r = Fraction(w[0], N)
    parseval = sum(v * v for v in w)
    must(parseval == N * N, f"G_0 Parseval failed: {parseval} != {N * N}")
    inf_spec = Fraction(sum(S.bit_count() * v * v for S, v in enumerate(w)), N * N)
    inf_comb = Fraction(piv, N >> 1)
    must(inf_spec == inf_comb, f"G_0 spectral vs combinatorial influence mismatch: {inf_spec} != {inf_comb}")
    must(mean_r == exp_mean, f"G_0 mean mismatch: {mean_r} != {exp_mean}")
    must(inf_spec == exp_inf, f"G_0 influence mismatch: {inf_spec} != {exp_inf}")
    must(b_min_r < mean_r < b_max_r, f"G_0 mean {mean_r} outside ({b_min_r}, {b_max_r})")

    # Rigorous outward 192-bit interval for exact H(G_0)
    H_lo = 0
    H_hi = 0
    memo_w: dict[int, tuple[int, int]] = {}
    for v in w:
        av = -v if v < 0 else v
        if av == 0:
            continue
        hv = memo_w.get(av)
        if hv is None:
            hv = iv_h(iv_shl(iv_int(av), -n_vars))
            memo_w[av] = hv
        H_lo += hv[0]
        H_hi += hv[1]
    must(H_lo > 0, "Exact H(G_0) must be strictly positive")
    return mean_r, inf_spec, (H_lo, H_hi)


def _worker_subinterval(args):
    (
        branch, idx, lo_num, lo_den, hi_num, hi_den, eks,
        C_iv, spine, cfg, L_hat_iv, edges, x_max_iv, eq4_iv,
        b_min_iv, b_max_iv, b_mid_iv, A1_iv, A2_iv, A3_iv, delta_iv,
    ) = args
    lo_r = Fraction(lo_num, lo_den)
    hi_r = Fraction(hi_num, hi_den)
    mid_r = (lo_r + hi_r) / 2
    rad_r = (hi_r - lo_r) / 2
    mid_iv = iv_rat(mid_r)
    rad_hi = iv_rat(rad_r)[1] + 2
    js = JetSpace(rad_hi)

    b_j = js.var(mid_iv)
    C_j = js.const(C_iv)
    L_hat_j = [js.const(v) for v in L_hat_iv]
    eq4_j = js.const(eq4_iv)
    b_mid_j = js.const(b_mid_iv)
    A1_j = js.const(A1_iv)
    A2_j = js.const(A2_iv)
    A3_j = js.const(A3_iv)
    delta_j = js.const(delta_iv)

    phi_b = eval_phi_jet(js, b_j, b_mid_j, A1_j, A2_j, A3_j, delta_j)
    must(phi_b[2][1] < 0, f"[{branch} #{idx}] Phi(b) >= 0: {iv_fmt(phi_b[2], 12)}")

    M_j, psi_j, cg_j, lam_j = eval_round_jet(js, b_j, C_j, spine, cfg, eks, L_hat_j, edges, x_max_iv, eq4_j)
    must(
        b_min_iv[1] <= M_j[2][0] and M_j[2][1] <= b_max_iv[0],
        f"[{branch} #{idx}] Invariance FAILED: M={iv_fmt(M_j[2], 12)}",
    )
    must(
        lam_j[2][0] > 0 and lam_j[2][1] <= SCALE,
        f"[{branch} #{idx}] Contraction FAILED: lam={iv_fmt(lam_j[2], 12)}",
    )

    phi_M = eval_phi_jet(js, M_j, b_mid_j, A1_j, A2_j, A3_j, delta_j)
    Delta_j = js.add(js.div(psi_j, M_j), js.sub(phi_M, js.mul(lam_j, phi_b)))
    must(Delta_j[2][0] > 0, f"[{branch} #{idx}] Drift FAILED: Delta={iv_fmt(Delta_j[2], 12)}")

    # Closing gate Z: bit 0 uniform, U_bits have +b, V_bits have -b, edges have R_{j_Z}
    m_Z = js.const(spine[cfg["j_Z"]][0])
    psi_Z_base = js.const(spine[cfg["j_Z"]][1])
    specs_Z = [(js.zero, m_Z, psi_Z_base, True)] * 9
    U_set = set(cfg["U_bits"])
    neg_b = js.neg(b_j)
    xs_Z = [js.zero] + [b_j if i in U_set else neg_b for i in range(1, 9)]
    MZ_j, psiZ_j, _, _, _ = eval_core_N(js, xs_Z, specs_Z, C_j, L_hat_j, edges, x_max_iv, eq4_j)
    must(MZ_j[2][0] <= 0 <= MZ_j[2][1], f"[{branch} #{idx}] Closing gate Z mean does not enclose 0")
    must(psiZ_j[2][0] > 0, f"[{branch} #{idx}] Closing gate Psi(Z) <= 0: {iv_fmt(psiZ_j[2], 12)}")

    # Max gap between cg and AD dM/db
    ad_diff = max(abs(cg_j[2][0] - M_j[1][0]), abs(cg_j[2][1] - M_j[1][1]))
    return (phi_b[2][1], lam_j[2][1], Delta_j[2][0], psiZ_j[2][0], ad_diff)


def certify_ref12b(
    cert: dict,
    *,
    flip_core_idx: int | None = None,
    sub_gap_drop_idx: int | None = None,
    parallel_workers: int = 1,
    verbose: bool = True,
) -> dict:
    # 0. Strict JSON zero-float check
    def no_floats(obj, path="root"):
        if isinstance(obj, float):
            raise Ref12BFailure(f"Forbidden float in cert at {path}")
        if isinstance(obj, dict):
            for k, v in obj.items():
                no_floats(v, f"{path}.{k}")
        elif isinstance(obj, list):
            for idx, v in enumerate(obj):
                no_floats(v, f"{path}[{idx}]")
    no_floats(cert)

    # 1. Core AG(2,3) verification
    L, edges, L_hat_iv, perm = verify_ag23_core(flip_entry=flip_core_idx)

    # 2. Strict certificate structural & wiring validation (reads ALL fields!)
    C_r = rat_from_str(cert["target_C_rational"])
    base_r = rat_from_str(cert["baseline_record_rational"])
    imp_r = rat_from_str(cert["strict_improvement_rational"])
    must(C_r > base_r, f"Target C={C_r} does not strictly beat baseline {base_r}")
    must(C_r - base_r == imp_r, f"Improvement mismatch: {C_r - base_r} != {imp_r}")

    spine_idx = cert["basic_spine_indices"]
    j_B = int(spine_idx["j_B"])
    j_A = int(spine_idx["j_A"])
    j_E = int(spine_idx["j_E"])
    j_Z = int(spine_idx["j_Z"])
    for nm, jv in (("j_B", j_B), ("j_A", j_A), ("j_E", j_E), ("j_Z", j_Z)):
        must(0 <= jv <= 30, f"Invalid spine index {nm}={jv}")
    max_j = max(j_B, j_A, j_E, j_Z)

    U_bits = [int(x) for x in cert["D_signal_bits_U"]]
    V_bits = [int(x) for x in cert["D_inner_B_edges_V"]]
    AY_bits = [int(x) for x in cert["A_Y_bits_U"]]
    AY_layer = int(cert["A_Y_layer"])
    B_sig_bits = [int(x) for x in cert["inner_gate_B_signal_bits"]]
    depths = [int(x) for x in cert["tower_depths"]]
    hi_ks = [int(x) for x in cert["hi_end_ks"]]
    lo_ks = [int(x) for x in cert["lo_end_ks"]]

    must(len(U_bits) == len(set(U_bits)) and len(V_bits) == len(set(V_bits)), "Duplicate bits in U or V")
    must(set(U_bits).isdisjoint(set(V_bits)) and (set(U_bits) | set(V_bits)) == set(range(1, 9)), "U, V must partition {1..8}")
    # Verify duality maps U <-> V (required for closing gate Z exact balance!)
    must({perm[i] for i in U_bits} == set(V_bits) and {perm[i] for i in V_bits} == set(U_bits), "Duality does not swap U and V")
    must(len(B_sig_bits) == len(set(B_sig_bits)) and set(B_sig_bits).issubset(set(range(1, 9))) and len(B_sig_bits) >= 1,
         f"Invalid inner_gate_B_signal_bits: {B_sig_bits}")
    must(AY_layer in (1, 2, 3), f"Invalid A_Y_layer: {AY_layer}")
    must(len(AY_bits) == len(set(AY_bits)) and set(AY_bits).issubset(set(range(1, 9))), f"Invalid A_Y_bits_U: {AY_bits}")
    must(len(depths) >= 1 and all(d >= 1 for d in depths), f"Invalid tower_depths: {depths}")
    must(len(hi_ks) >= 1 and all(1 <= k <= 9 for k in hi_ks), f"Invalid hi_end_ks: {hi_ks}")
    must(len(lo_ks) >= 1 and all(1 <= k <= 9 for k in lo_ks), f"Invalid lo_end_ks: {lo_ks}")

    # 3. Interval & Lyapunov parameters
    inv = cert["invariant_interval"]
    b_min_r = rat_from_str(inv["b_min"])
    b_star_r = rat_from_str(inv["b_star"])
    b_max_r = rat_from_str(inv["b_max"])
    b_mid_r = rat_from_str(inv["b_mid"])
    must(Fraction(0) < b_min_r < b_star_r < b_max_r < Fraction(1), "Invalid interval bounds")

    phi_cfg = cert["lyapunov_polynomial_phi"]
    A1_iv = iv_rat(rat_from_str(phi_cfg["A1"]))
    A2_iv = iv_rat(rat_from_str(phi_cfg["A2"]))
    A3_iv = iv_rat(rat_from_str(phi_cfg["A3"]))
    delta_iv = iv_rat(rat_from_str(phi_cfg["delta"]))

    eq4_cfg = cert["eq4_private_loss_bound"]
    x_max_r = rat_from_str(eq4_cfg["x_abs_max"])
    coeff_ub_r = rat_from_str(eq4_cfg["coeff_upper_bound"])
    must(Fraction(0) < x_max_r < Fraction(1), "Invalid x_abs_max")
    must(coeff_ub_r > Fraction(0), "Invalid coeff_upper_bound")
    x_max_iv = iv_rat(x_max_r)
    eq4_iv = iv_rat(coeff_ub_r)

    # 4. Seed G_0 exhaustive 2^15 WHT verification
    seed_cfg = cert["seed_G0"]
    b0_r, inf0_r, H0_iv = verify_seed_G0_full(
        b_min_r, b_max_r,
        rat_from_str(seed_cfg["expected_mean_rational"]),
        rat_from_str(seed_cfg["expected_influence_rational"]),
        int(seed_cfg["n_vars"]),
    )

    # 5. Basic spine & TRUE Eq. (4) verification on all spine levels used with Eq. (4)
    C_iv = iv_rat(C_r)
    spine = compute_basic_spine(C_iv, L, edges, max_j=max_j)
    eq4_report = {}
    for jv in sorted({j_B, j_A, j_E, j_Z}):
        true_lhs, hunter_lhs = verify_eq4_true_bound(spine[jv][0], x_max_iv, eq4_iv)
        eq4_report[str(jv)] = {
            "true_1_over_sqrt_m": iv_fmt(true_lhs, 12),
            "hunter_sqrt_1m_over_m": iv_fmt(hunter_lhs, 12),
            "coeff_ub": str(coeff_ub_r),
        }

    # 6. Contiguous exact rational partition of [b_min, b_max]
    n_hi = int(cert["subdivision"]["n_sub_hi"])
    n_lo = int(cert["subdivision"]["n_sub_lo"])
    must(n_hi >= 1 and n_lo >= 1, f"Subdivision counts must be >= 1, got hi={n_hi}, lo={n_lo}")

    sub_specs = []
    for i in range(n_hi):
        lo = b_min_r + (b_star_r - b_min_r) * Fraction(i, n_hi)
        hi = b_min_r + (b_star_r - b_min_r) * Fraction(i + 1, n_hi)
        sub_specs.append(("hi", i, lo, hi, hi_ks))
    for i in range(n_lo):
        lo = b_star_r + (b_max_r - b_star_r) * Fraction(i, n_lo)
        hi = b_star_r + (b_max_r - b_star_r) * Fraction(i + 1, n_lo)
        sub_specs.append(("lo", i, lo, hi, lo_ks))

    if sub_gap_drop_idx is not None:
        sub_specs.pop(sub_gap_drop_idx)

    # Explicit contiguous coverage verification: union of sub-intervals == [b_min, b_max] with 0 gaps!
    must(len(sub_specs) >= 2, "Insufficient subintervals")
    must(sub_specs[0][2] == b_min_r, f"Coverage gap at left endpoint: {sub_specs[0][2]} != {b_min_r}")
    must(sub_specs[-1][3] == b_max_r, f"Coverage gap at right endpoint: {sub_specs[-1][3]} != {b_max_r}")
    for k in range(len(sub_specs) - 1):
        must(sub_specs[k][3] == sub_specs[k + 1][2], f"Coverage GAP between subintervals {k} and {k+1}!")

    b_min_iv = iv_rat(b_min_r)
    b_max_iv = iv_rat(b_max_r)
    b_mid_iv = iv_rat(b_mid_r)

    # Fast global Phi(b) < 0 check first
    for branch, idx, lo_r, hi_r, _ in sub_specs:
        js_p = JetSpace(iv_rat((hi_r - lo_r) / 2)[1] + 2)
        phi_p = eval_phi_jet(
            js_p, js_p.var(iv_rat((lo_r + hi_r) / 2)), js_p.const(b_mid_iv),
            js_p.const(A1_iv), js_p.const(A2_iv), js_p.const(A3_iv), js_p.const(delta_iv),
        )
        must(phi_p[2][1] < 0, f"[{branch} #{idx}] Global Phi(b) >= 0: {iv_fmt(phi_p[2], 12)}")

    cfg = {
        "j_B": j_B, "j_A": j_A, "j_E": j_E, "j_Z": j_Z,
        "U_bits": U_bits, "V_bits": V_bits, "AY_bits": AY_bits,
        "AY_layer": AY_layer, "B_sig_bits": B_sig_bits, "depths": depths,
    }

    # Boundary-first order for fast failure on negative controls
    prio = []
    for p in (0, n_hi - 1, n_hi, len(sub_specs) - 1):
        if 0 <= p < len(sub_specs) and p not in prio:
            prio.append(p)
    ordered = [sub_specs[p] for p in prio] + [s for i, s in enumerate(sub_specs) if i not in prio]

    tasks = [
        (
            branch, idx, lo_r.numerator, lo_r.denominator, hi_r.numerator, hi_r.denominator, eks,
            C_iv, spine, cfg, L_hat_iv, edges, x_max_iv, eq4_iv,
            b_min_iv, b_max_iv, b_mid_iv, A1_iv, A2_iv, A3_iv, delta_iv,
        )
        for branch, idx, lo_r, hi_r, eks in ordered
    ]

    max_phi = None
    max_lam = None
    min_delta = None
    min_psiZ = None
    max_ad_diff = 0

    if parallel_workers > 1:
        with ProcessPoolExecutor(max_workers=parallel_workers) as pool:
            for step_i, (phi_hi, lam_hi, d_lo, z_lo, ad_diff) in enumerate(pool.map(_worker_subinterval, tasks), 1):
                max_phi = phi_hi if max_phi is None else max(max_phi, phi_hi)
                max_lam = lam_hi if max_lam is None else max(max_lam, lam_hi)
                min_delta = d_lo if min_delta is None else min(min_delta, d_lo)
                min_psiZ = z_lo if min_psiZ is None else min(min_psiZ, z_lo)
                max_ad_diff = max(max_ad_diff, ad_diff)
                if verbose and (step_i == 1 or step_i % 32 == 0 or step_i == len(tasks)):
                    print(f"    [Ref12B] verified {step_i}/{len(tasks)} sub-intervals (192-bit x{parallel_workers})", flush=True)
    else:
        for step_i, t in enumerate(tasks, 1):
            phi_hi, lam_hi, d_lo, z_lo, ad_diff = _worker_subinterval(t)
            max_phi = phi_hi if max_phi is None else max(max_phi, phi_hi)
            max_lam = lam_hi if max_lam is None else max(max_lam, lam_hi)
            min_delta = d_lo if min_delta is None else min(min_delta, d_lo)
            min_psiZ = z_lo if min_psiZ is None else min(min_psiZ, z_lo)
            max_ad_diff = max(max_ad_diff, ad_diff)
            if verbose and (step_i == 1 or step_i % 32 == 0 or step_i == len(tasks)):
                print(f"    [Ref12B] verified {step_i}/{len(tasks)} sub-intervals", flush=True)

    # 7. Finite-round transfer theorem from G_0 (both conservative H>=0 and exact H(G_0))
    b0_iv = iv_rat(b0_r)
    inf0_iv = iv_rat(inf0_r)
    eta0_iv = iv_add(iv_h(b0_iv), iv_neg_plog2p(iv_sub(IV_ONE, iv_sq(b0_iv))))
    base_cost = iv_add(eta0_iv, iv_mul(C_iv, iv_add(iv_sub(inf0_iv, IV_ONE), iv_sq(b0_iv))))
    psi0_cons = iv_neg(base_cost)
    psi0_exact = iv_sub(H0_iv, base_cost)

    js0 = JetSpace(0)
    phi0_iv = eval_phi_jet(
        js0, js0.const(b0_iv), js0.const(b_mid_iv),
        js0.const(A1_iv), js0.const(A2_iv), js0.const(A3_iv), js0.const(delta_iv),
    )[2]
    rho0_cons = iv_add(iv_div(psi0_cons, b0_iv), phi0_iv)
    rho0_exact = iv_add(iv_div(psi0_exact, b0_iv), phi0_iv)
    must(min_delta is not None and min_delta > 0, "min_delta missing or non-positive")
    n_rounds_cons = 0 if rho0_cons[0] >= 0 else ceil_div(-rho0_cons[0], min_delta)
    n_rounds_exact = 0 if rho0_exact[0] >= 0 else ceil_div(-rho0_exact[0], min_delta)

    res = {
        "status": "REF12B_INDEPENDENT_PASS",
        "precision_bits": S_BITS,
        "guard_bits": SG_BITS,
        "target_C": str(C_r),
        "subintervals_verified": len(sub_specs),
        "eq4_true_vs_hunter": eq4_report,
        "max_phi_hi": iv_fmt((max_phi, max_phi), 12),
        "max_lam_hi": iv_fmt((max_lam, max_lam), 12),
        "min_delta_lo": iv_fmt((min_delta, min_delta), 12),
        "min_psiZ_lo": iv_fmt((min_psiZ, min_psiZ), 12),
        "max_ad_deriv_diff_bound": iv_fmt((max_ad_diff, max_ad_diff), 12),
        "seed_G0_H_exact": iv_fmt(H0_iv, 12),
        "seed_G0_rho0_conservative": iv_fmt(rho0_cons, 8),
        "seed_G0_rho0_exact": iv_fmt(rho0_exact, 8),
        "certified_max_rounds_conservative": n_rounds_cons,
        "certified_max_rounds_exact": n_rounds_exact,
    }
    if verbose:
        print(json.dumps(res, indent=2), flush=True)
    return res


def calibrate_ref12b() -> dict:
    L, edges, _, _ = verify_ag23_core()
    # [Num2026]: 6.521845710923046575 < C_Num < 6.521845710923046576
    w0_lo = compute_basic_spine(iv_rat(Fraction(6521845710923046575, 10 ** 18)), L, edges, 0)[0][3]
    w0_hi = compute_basic_spine(iv_rat(Fraction(6521845710923046576, 10 ** 18)), L, edges, 0)[0][3]
    must(w0_lo[0] > 0 and w0_hi[1] < 0, "[Num2026] calibration failed")
    # [Vat2026]: 6.521851167347822397 < C_Vat < 6.521851167347822398
    w17_lo = compute_basic_spine(iv_rat(Fraction(6521851167347822397, 10 ** 18)), L, edges, 17)[17][3]
    w17_hi = compute_basic_spine(iv_rat(Fraction(6521851167347822398, 10 ** 18)), L, edges, 17)[17][3]
    must(w17_lo[0] > 0 and w17_hi[1] < 0, "[Vat2026] calibration failed")
    return {"num2026_18digit_ok": True, "vat2026_18digit_ok": True}


def self_ast_check() -> dict:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
    floats = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)]
    float_calls = [
        n.lineno for n in ast.walk(tree)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "float"
    ]
    must(not asserts and not floats and not float_calls, f"Self AST check failed: {asserts}, {floats}, {float_calls}")
    return {"ast_asserts": 0, "ast_floats": 0, "ast_float_calls": 0}


def main() -> int:
    t0 = time.perf_counter()
    ast_info = self_ast_check()
    cert_path = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else (Path(__file__).resolve().parent.parent / "c71a_lb" / "c71a_lb_cert.json")
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    workers = min(8, os.cpu_count() or 4)
    print(f"=== HOSTILE REFEREE #12B: INDEPENDENT 192/224-BIT VERIFIER (workers={workers}, -O={not __debug__}) ===", flush=True)
    cal = calibrate_ref12b()
    print("  [PASS] Independent calibration [Num2026] & [Vat2026] 18-digit brackets confirmed.", flush=True)
    res = certify_ref12b(cert, parallel_workers=workers, verbose=True)
    dt = int(time.perf_counter() - t0)
    out = {
        "optimize_dash_O": not __debug__,
        "self_ast": ast_info,
        "calibration": cal,
        "certification": res,
        "elapsed_seconds": dt,
    }
    out_file = "ref12b_independent_verify_O.json" if not __debug__ else "ref12b_independent_verify.json"
    (Path(__file__).resolve().parent / out_file).write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"=== REF12B INDEPENDENT VERIFICATION COMPLETE in {dt}s ===", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
