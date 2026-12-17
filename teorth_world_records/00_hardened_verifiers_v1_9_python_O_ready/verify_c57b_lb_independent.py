#!/usr/bin/env python3
"""
Engine 1 Independent Zero-Float Pure-Stdlib Verifier for C_57b Lower Bound (WR #53):
  Landau's Constant L >= 209/400 = 0.5225 (R = 209/200 = 1.0450, M_K = 35, r = 93/100).

Zero-trust verification properties:
  - Pure Python stdlib ONLY; ZERO float literals, ZERO float() calls, ZERO ast.Assert,
    ZERO eval/exec/compile/pickle/shell=True, ZERO hardcoded paths.
  - Independent 64-bit main / 128-bit guard outward-rounded fixed-point arithmetic
    (Stormer formula for pi, direct atanh log, direct Taylor sin/cos on [-pi/4, pi/4]).
  - Strict JSON parser forbidding ANY JSON float anywhere in the certificate.
  - Exhaustive schema validation of EVERY key at root, table, summary, and every tree node.
  - Independent symbolic Lagrange inversion of F(g(w)) = w up to degree 6 (c_3..c_6) in exact Fraction,
    full Lemma 1 audit (1 <= M_K <= 35, tail cancellation n=7..200 + algebraic proof, chi < 1,
    phi(x*) > Q(1-r), |l_3..l_5|, exact E_0, E_1, E_2, strict 2*pi*(B+E_j) < T_j).
  - Contiguous non-empty 3D binary-tree coverage over [0, h_top] x [1, R] x [a, b_max] with
    explicit S^1 arc-disjointness guards on every 3pt/4pt leaf.
  - Built-in positive calibration + 10 built-in forged negative controls (all rejected).
  - Bit-identical under `python` and `python -O`.
"""
from copy import deepcopy
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import sys
import time

S_BITS = 64
S_ONE = 1 << S_BITS
G_BITS = 128
G_ONE = 1 << G_BITS
G2S = G_BITS - S_BITS  # 64


class CertError(ValueError):
    """Raised on any schema, numeric, or mathematical verification failure."""


def require(cond, msg):
    if not cond:
        raise CertError(msg)


def forbid_json_float(token):
    raise CertError(f"JSON float forbidden: {token}")


def require_int(v, label):
    require(type(v) is int, f"{label}: expected exact int, got {type(v).__name__}")
    return v


def check_exact_keys(obj, expected, label):
    require(isinstance(obj, dict), f"{label}: expected dict")
    got = set(obj.keys())
    exp = set(expected)
    extra = sorted(got - exp)
    missing = sorted(exp - got)
    require(not extra, f"{label}: unexpected extra keys {extra}")
    require(not missing, f"{label}: missing required keys {missing}")


def strict_rat(val, label):
    require(isinstance(val, str) and len(val) > 0, f"{label}: expected rational string")
    for bad in (".", "e", "E", " ", "\t", "\n", "+"):
        require(bad not in val, f"{label}: forbidden char in rational: {val}")
    if "/" in val:
        parts = val.split("/")
        require(len(parts) == 2, f"{label}: bad fraction: {val}")
        p = int(parts[0])
        q = int(parts[1])
        require(q > 0, f"{label}: nonpositive denominator: {val}")
        return Fraction(p, q)
    return Fraction(int(val), 1)


def div_ceil(a, b):
    require(b > 0, "nonpositive denominator")
    return -((-a) // b)


def rshift_ceil(a, k):
    return -((-a) >> k)


def g2s_lo(x):
    return x >> G2S


def g2s_hi(x):
    return -((-x) >> G2S)


def isqrt_floor(n):
    require(n >= 0, "negative sqrt")
    return math.isqrt(n)


def isqrt_ceil(n):
    r = isqrt_floor(n)
    return r if r * r == n else r + 1


def frac_to_s(f):
    num = f.numerator << S_BITS
    den = f.denominator
    return (num // den, div_ceil(num, den))


def frac_to_g(f):
    num = f.numerator << G_BITS
    den = f.denominator
    return (num // den, div_ceil(num, den))


# =============================================================================
# 1. Independent 128-Bit Guard Transcendentals (Stormer pi, atanh ln, Taylor sin/cos)
# =============================================================================

def atan_inv_int_g(m):
    guard = 24
    W = G_ONE << guard
    lo = 0
    hi = 0
    m2 = m * m
    pm = m
    k = 0
    while True:
        d = (2 * k + 1) * pm
        tl = W // d
        th = tl + 1
        if (k & 1) == 0:
            lo += tl
            hi += th
        else:
            lo -= th
            hi -= tl
            if th <= 2:
                return (lo >> guard, rshift_ceil(hi + 4, guard))
        pm *= m2
        k += 1


def compute_pi_stormer_g():
    # Stormer's Machin-like formula: pi/4 = 44*atan(1/57) + 7*atan(1/239) - 12*atan(1/682) + 24*atan(1/12943)
    a57 = atan_inv_int_g(57)
    a239 = atan_inv_int_g(239)
    a682 = atan_inv_int_g(682)
    a12943 = atan_inv_int_g(12943)
    lo = 4 * (44 * a57[0] + 7 * a239[0] - 12 * a682[1] + 24 * a12943[0])
    hi = 4 * (44 * a57[1] + 7 * a239[1] - 12 * a682[0] + 24 * a12943[1])
    return (lo, hi)


def compute_ln2_g():
    guard = 24
    W = G_ONE << guard
    lo = 0
    hi = 0
    p3 = 3
    k = 0
    while True:
        d = (2 * k + 1) * p3
        tl = (2 * W) // d
        th = tl + 1
        lo += tl
        hi += th
        if th <= 2:
            return (lo >> guard, rshift_ceil(hi + 4, guard))
        p3 *= 9
        k += 1


PI_G = compute_pi_stormer_g()
HPI_G = (PI_G[0] >> 1, div_ceil(PI_G[1], 2))
QPI_G = (PI_G[0] >> 2, div_ceil(PI_G[1], 4))
TPI_G = (PI_G[0] << 1, PI_G[1] << 1)
LN2_G = compute_ln2_g()
ATAN_1_4_G = atan_inv_int_g(4)

PI_S = (g2s_lo(PI_G[0]), g2s_hi(PI_G[1]))
HPI_S = (g2s_lo(HPI_G[0]), g2s_hi(HPI_G[1]))
TPI_S = (g2s_lo(TPI_G[0]), g2s_hi(TPI_G[1]))


def log_ratio_g(num, den):
    require(num > 0 and den > 0, "log of nonpositive ratio")
    if num == den:
        return (0, 0)
    k2 = 0
    n, d = num, den
    while 2 * n < 3 * d and n < d:
        n <<= 1
        k2 -= 1
    while 2 * n > 3 * d:
        d <<= 1
        k2 += 1
    while 3 * n < 2 * d:
        n <<= 1
        k2 -= 1
    un = n - d
    ud = n + d
    sgn = 1
    if un < 0:
        un = -un
        sgn = -1
    guard = 24
    W = G_ONE << guard
    lo = 0
    hi = 0
    pn = un
    pd = ud
    u2n = un * un
    u2d = ud * ud
    m = 0
    while True:
        denom = (2 * m + 1) * pd
        tl = (2 * W * pn) // denom
        th = tl + 1
        lo += tl
        hi += th
        if th <= 2:
            tail = (2 * W * pn * u2n) // (denom * (u2d - u2n)) + 4
            hi += tail
            break
        pn *= u2n
        pd *= u2d
        m += 1
    if sgn < 0:
        lo, hi = -hi, -lo
    r_lo = lo >> guard
    r_hi = rshift_ceil(hi, guard)
    if k2 > 0:
        return (r_lo + k2 * LN2_G[0], r_hi + k2 * LN2_G[1])
    if k2 < 0:
        return (r_lo + k2 * LN2_G[1], r_hi + k2 * LN2_G[0])
    return (r_lo, r_hi)


def sincos_unit_g(x_g):
    """Sin/Cos enclosure for |x_g| <= pi/4 + eps at 128-bit guard scale."""
    neg = x_g < 0
    ax = -x_g if neg else x_g
    guard = 24
    W = G_ONE << guard
    # sin(ax) = sum (-1)^k ax^(2k+1) / (2k+1)!
    # cos(ax) = sum (-1)^k ax^(2k) / (2k)!
    s_lo = 0
    s_hi = 0
    c_lo = W
    c_hi = W
    term_lo = W
    term_hi = W
    k = 1
    while True:
        term_lo = (term_lo * ax) // (G_ONE * k)
        term_hi = div_ceil(term_hi * ax, G_ONE * k)
        r = k & 3
        if r == 1:
            s_lo += term_lo
            s_hi += term_hi
        elif r == 2:
            c_lo -= term_hi
            c_hi -= term_lo
        elif r == 3:
            s_lo -= term_hi
            s_hi -= term_lo
        else:
            c_lo += term_lo
            c_hi += term_hi
        if term_hi <= 2 and r == 0:
            s_lo -= 4
            s_hi += 4
            c_lo -= 4
            c_hi += 4
            break
        k += 1
    sl = max(-G_ONE, s_lo >> guard)
    sh = min(G_ONE, rshift_ceil(s_hi, guard))
    cl = max(-G_ONE, c_lo >> guard)
    ch = min(G_ONE, rshift_ceil(c_hi, guard))
    if neg:
        sl, sh = -sh, -sl
    return (sl, sh, cl, ch)


def sincos_point_g(x_g):
    # Reduce modulo pi/2 to [-pi/4, pi/4]
    hpi_mid = (HPI_G[0] + HPI_G[1]) >> 1
    q = (x_g + (hpi_mid >> 1)) // hpi_mid if x_g >= 0 else -((-x_g + (hpi_mid >> 1)) // hpi_mid)
    if q >= 0:
        rl = x_g - q * HPI_G[1]
        rh = x_g - q * HPI_G[0]
    else:
        rl = x_g - q * HPI_G[0]
        rh = x_g - q * HPI_G[1]
    s1l, s1h, c1l, c1h = sincos_unit_g(rl)
    s2l, s2h, c2l, c2h = sincos_unit_g(rh)
    # On [-pi/4 - eps, pi/4 + eps], sin is increasing; cos can peak at 0
    sl = min(s1l, s2l)
    sh = max(s1h, s2h)
    cl = min(c1l, c2l)
    ch = G_ONE if (rl <= 0 <= rh) else max(c1h, c2h)
    quad = q & 3
    if quad == 0:
        return (sl, sh, cl, ch)
    if quad == 1:
        return (cl, ch, -sh, -sl)
    if quad == 2:
        return (-sh, -sl, -ch, -cl)
    return (-ch, -cl, sl, sh)


def sincos_iv_g(a_g, b_g):
    sal, sah, cal, cah = sincos_point_g(a_g)
    if a_g == b_g:
        return (sal, sah, cal, cah)
    sbl, sbh, cbl, cbh = sincos_point_g(b_g)
    sl, sh = min(sal, sbl), max(sah, sbh)
    cl, ch = min(cal, cbl), max(cah, cbh)
    k0 = (a_g // HPI_G[1]) if a_g >= 0 else -div_ceil(-a_g, HPI_G[0])
    k1 = div_ceil(b_g, HPI_G[0]) if b_g >= 0 else -((-b_g) // HPI_G[1])
    if k1 - k0 >= 5:
        return (-G_ONE, G_ONE, -G_ONE, G_ONE)
    for k in range(k0, k1 + 1):
        pl = k * HPI_G[0] if k >= 0 else k * HPI_G[1]
        ph = k * HPI_G[1] if k >= 0 else k * HPI_G[0]
        if ph < a_g or pl > b_g:
            continue
        m = k & 3
        if m == 0:
            ch = G_ONE
        elif m == 1:
            sh = G_ONE
        elif m == 2:
            cl = -G_ONE
        else:
            sl = -G_ONE
    return (max(-G_ONE, sl), min(G_ONE, sh), max(-G_ONE, cl), min(G_ONE, ch))


def atan_unit_g(num, den):
    if num == 0:
        return (0, 0)
    if 2 * num > den:
        sub = atan_unit_g(den - num, den + num)
        return (QPI_G[0] - sub[1], QPI_G[1] - sub[0])
    if 4 * num > den:
        sub = atan_unit_g(4 * num - den, 4 * den + num)
        return (ATAN_1_4_G[0] + sub[0], ATAN_1_4_G[1] + sub[1])
    guard = 24
    W = G_ONE << guard
    lo = 0
    hi = 0
    pn = num
    pd = den
    n2 = num * num
    d2 = den * den
    k = 0
    while True:
        d = (2 * k + 1) * pd
        tl = (W * pn) // d
        th = tl + 1
        if (k & 1) == 0:
            lo += tl
            hi += th
        else:
            lo -= th
            hi -= tl
            if th <= 2:
                return (lo >> guard, rshift_ceil(hi + 4, guard))
        pn *= n2
        pd *= d2
        k += 1


def atan2_g(yn, xn):
    if xn == 0:
        if yn > 0:
            return HPI_G
        if yn < 0:
            return (-HPI_G[1], -HPI_G[0])
        raise CertError("atan2(0,0)")
    if yn == 0:
        return (0, 0) if xn > 0 else PI_G
    ax, ay = abs(xn), abs(yn)
    if ay <= ax:
        al, ah = atan_unit_g(ay, ax)
    else:
        bl, bh = atan_unit_g(ax, ay)
        al, ah = HPI_G[0] - bh, HPI_G[1] - bl
    if xn > 0 and yn > 0:
        return (al, ah)
    if xn < 0 and yn > 0:
        return (PI_G[0] - ah, PI_G[1] - al)
    if xn < 0 and yn < 0:
        return (al - PI_G[1], ah - PI_G[0])
    return (-ah, -al)


def q_point_g(d_g, K_num, K_den):
    if d_g >= G_ONE:
        return (0, 0)
    G3 = G_ONE * G_ONE * G_ONE
    ldl, ldh = log_ratio_g(d_g, G_ONE)
    Hl = (d_g * (G_ONE - ldh)) // G_ONE
    Hh = div_ceil(d_g * (G_ONE - ldl), G_ONE)
    lHl = log_ratio_g(Hl, G_ONE)[0]
    lHh = log_ratio_g(Hh, G_ONE)[1]
    iH2l = G3 // (Hh * Hh)
    iH2h = div_ceil(G3, Hl * Hl)
    pl = (K_num * (iH2l - G_ONE)) // K_den
    ph = div_ceil(K_num * (iH2h - G_ONE), K_den)
    return (max(0, -lHh - ph), max(0, -lHl - pl))


# =============================================================================
# 2. Independent Symbolic Lagrange Inversion & Lemma 1 Certification
# =============================================================================

def symbolic_lagrange_deg6():
    """Independently invert F(g(w)) = w up to degree 6 in exact multivariate rational arithmetic."""
    def padd(a, b, sc=Fraction(1, 1)):
        out = dict(a)
        for k, v in b.items():
            nv = out.get(k, Fraction(0, 1)) + sc * v
            if nv == 0:
                out.pop(k, None)
            else:
                out[k] = nv
        return out

    def pmul(a, b):
        out = {}
        for k1, v1 in a.items():
            for k2, v2 in b.items():
                k = (k1[0] + k2[0], k1[1] + k2[1], k1[2] + k2[2], k1[3] + k2[3])
                nv = out.get(k, Fraction(0, 1)) + v1 * v2
                if nv == 0:
                    out.pop(k, None)
                else:
                    out[k] = nv
        return out

    def smul(A, B, deg):
        out = [{} for _ in range(deg + 1)]
        for i in range(deg + 1):
            if not A[i]:
                continue
            for j in range(deg + 1 - i):
                if B[j]:
                    out[i + j] = padd(out[i + j], pmul(A[i], B[j]))
        return out

    ONE = {(0, 0, 0, 0): Fraction(1, 1)}
    L = [
        {}, {},
        {(1, 0, 0, 0): Fraction(1, 1)},
        {(0, 1, 0, 0): Fraction(1, 1)},
        {(0, 0, 1, 0): Fraction(1, 1)},
        {(0, 0, 0, 1): Fraction(1, 1)},
    ]
    L2 = smul(L, L, 5)
    expL = [{} for _ in range(6)]
    expL[0] = ONE
    for d in range(6):
        expL[d] = padd(padd(expL[d], L[d]), L2[d], Fraction(1, 2))
    F = [{}] + [padd({}, expL[d - 1], Fraction(2, d)) for d in range(1, 7)]
    g = [{}, {(0, 0, 0, 0): Fraction(1, 2)}, {}, {}, {}, {}, {}]
    for n in range(3, 7):
        gp = [ONE] + [{} for _ in range(6)]
        acc = {}
        for d in range(1, 7):
            gp = smul(gp, g, 6)
            acc = padd(acc, pmul(F[d], gp[n]))
        g[n] = padd({}, acc, Fraction(-1, 2))
    return g


def certify_lemma1(r, M_K, K, T0, T1, T2):
    require(0 < r < 1, "r out of (0,1)")
    require(1 <= M_K <= 35, f"M_K out of [1, 35]: {M_K}")
    require(K == r * r * Fraction(1, 4 * M_K), "K != r^2 / (4*M_K)")
    # Algebraic tail cancellation for all n >= 7:
    # Since M_K <= 35 = 7*5 <= n*(n-2), for all n >= 7 and j in {1, 2} we have n*(n+j) > M_K and n*(n-j) >= M_K,
    # hence (2*M_K - 2*n^2) + |n(n+j)-M_K| + |n(n-j)-M_K| = (2*M_K - 2*n^2) + (n^2+nj-M_K) + (n^2-nj-M_K) == 0!
    for n in range(7, 201):
        for j in (1, 2):
            tb = (2 * M_K - 2 * n * n) + abs(n * (n + j) - M_K) + abs((n - j) * n - M_K)
            require(tb <= 0, f"tail cancellation failed at n={n}, j={j}")

    x = r * r * Fraction(1, 4)
    U = Fraction(1, 1) - x
    d_min = Fraction(1, 1) - r
    dl, _ = frac_to_g(d_min)

    # 1. chi = 2K / H(1-r)^2 < 1
    _, ldh = log_ratio_g(d_min.numerator, d_min.denominator)
    Hmin_lo = (dl * (G_ONE - ldh)) // G_ONE
    require(2 * K.numerator * G_ONE * G_ONE < K.denominator * Hmin_lo * Hmin_lo, "chi >= 1")

    # 2. phi(x*) > Q(1-r) at x* = 2/(1-r^2)
    omr2 = Fraction(1, 1) - r * r
    xstar = Fraction(2 * omr2.denominator, omr2.numerator)
    lx_lo, _ = log_ratio_g(xstar.numerator, xstar.denominator)
    px = K * (xstar * xstar - Fraction(1, 1))
    Fx_lo = lx_lo - div_ceil(px.numerator * G_ONE, px.denominator)
    Qmin_hi = q_point_g(dl, K.numerator, K.denominator)[1]
    require(Fx_lo > Qmin_hi, "phi(x*) <= Q(1-r)")

    # 3. Certified |l_n| bounds via -2*log(1 - s^2) < bf * s^n
    l_bounds = {2: Fraction(1, 1)}
    for n, sf, bf in (
        (3, Fraction(39, 50), Fraction(3953, 1000)),
        (4, Fraction(21, 25), Fraction(4919, 1000)),
        (5, Fraction(87, 100), Fraction(5677, 1000)),
    ):
        oms2 = Fraction(1, 1) - sf * sf
        ll_lo, _ = log_ratio_g(oms2.numerator, oms2.denominator)
        rhs = bf * (sf ** n)
        require(-2 * ll_lo < (rhs.numerator * G_ONE) // rhs.denominator, f"|l_{n}| bound failed")
        l_bounds[n] = bf

    # 4. Evaluate symbolic Lagrange majorants
    g_sym = symbolic_lagrange_deg6()
    p = [Fraction(0, 1)] * 7
    p[1] = Fraction(1, 2)
    for n in range(3, 7):
        maj = Fraction(0, 1)
        for (e2, e3, e4, e5), coeff in g_sym[n].items():
            maj += abs(coeff) * (l_bounds[2] ** e2) * (l_bounds[3] ** e3) * (l_bounds[4] ** e4) * (l_bounds[5] ** e5)
        p[n] = maj

    def pm6(a, b):
        out = [Fraction(0, 1)] * 7
        for i in range(7):
            for j in range(7 - i):
                out[i + j] += a[i] * b[j]
        return out

    pows = [None, p]
    for _ in range(3):
        pows.append(pm6(pows[-1], p))

    invU = Fraction(U.denominator, U.numerator)
    S_val = x * invU - Fraction(1, M_K) * (x * (1 + x) * (invU ** 3) + 2 * x * (invU ** 2))
    require(S_val > 0, "S <= 0")

    E0 = Fraction(0, 1)
    for k in range(1, 5):
        for n in range(k + 2, 7):
            D = Fraction(1, 1) - Fraction(n * n, M_K)
            if D > 0:
                E0 += D * Fraction(1, k) * (r ** (2 * n)) * (pows[k][n] ** 2)

    Ej = {}
    for j in (1, 2):
        E = Fraction(0, 1)
        for k in range(1, 5):
            for n in range(k + 2, 7):
                D = Fraction(1, 1) - Fraction(n * n, M_K)
                if n + j >= 7:
                    D += Fraction(abs(M_K - n * (n + j)), 2 * M_K)
                if D > 0:
                    E += D * Fraction(1, k) * (r ** (2 * n)) * (pows[k][n] ** 2)
            for n in range(k + 2, 7 - j):
                E += Fraction(abs(M_K - n * (n + j)), M_K * k) * (r ** (2 * n + j)) * pows[k][n] * pows[k][n + j]
        Ej[j] = E

    lU_lo, _ = log_ratio_g(U.numerator, U.denominator)
    B_pen = K * (invU * invU - Fraction(1, 1))
    B_hi = -lU_lo - (B_pen.numerator * G_ONE) // B_pen.denominator

    for lbl, add_f, Tf in (
        ("T0", E0, T0),
        ("T1", Ej[1], T1),
        ("T2", r * r * Fraction(1, 8) + r * r * S_val * Fraction(1, 12) + Ej[2], T2),
    ):
        s_hi = B_hi + div_ceil(add_f.numerator * G_ONE, add_f.denominator)
        require(2 * PI_G[1] * s_hi * Tf.denominator < Tf.numerator * G_ONE * G_ONE, f"Lemma 1 {lbl} failed")
    return True


# =============================================================================
# 3. 64-Bit Arc Table & S^1 Disjoint-Arc Refutation Engine
# =============================================================================

_CS_CACHE = {}
_SC_CACHE = {}


def cos_sin_iv_s(a_lo, b_hi):
    key = (a_lo, b_hi)
    hit = _CS_CACHE.get(key)
    if hit is not None:
        return hit
    sl, sh, cl, ch = sincos_iv_g(a_lo << G2S, b_hi << G2S)
    res = (max(-S_ONE, g2s_lo(cl)), min(S_ONE, g2s_hi(ch)), max(-S_ONE, g2s_lo(sl)), min(S_ONE, g2s_hi(sh)))
    _CS_CACHE[key] = res
    return res


def mul_s(a, b, c, d):
    ps = (a * c, a * d, b * c, b * d)
    return (min(ps) >> S_BITS, rshift_ceil(max(ps), S_BITS))


def min_abs(lo, hi):
    if lo <= 0 <= hi:
        return 0
    return lo if lo > 0 else -hi


class ArcTable64:
    def __init__(self, r, K, NC, NT, NT_NZ, C_MIN, DC):
        self.r = r
        self.K = K
        self.NC = NC
        self.NT = NT
        self.NT_NZ = NT_NZ
        self.C_MIN = C_MIN
        self.DC = DC
        self.DT_G = (PI_G[0] // NT, div_ceil(PI_G[1], NT))
        self.DT_S = (g2s_lo(self.DT_G[0]), g2s_hi(self.DT_G[1]))
        self.cos_tb_lo_g = [0] * NT_NZ
        self.ic1_l = [0] * NT_NZ
        self.ic1_h = [0] * NT_NZ
        self.is1_l = [0] * NT_NZ
        self.is1_h = [0] * NT_NZ
        self.ic2_l = [0] * NT_NZ
        self.ic2_h = [0] * NT_NZ
        self.is2_l = [0] * NT_NZ
        self.is2_h = [0] * NT_NZ

        s1l, s1h, c1l, c1h = [0] * (NT_NZ + 1), [0] * (NT_NZ + 1), [0] * (NT_NZ + 1), [0] * (NT_NZ + 1)
        s2l, s2h, c2l, c2h = [0] * (NT_NZ + 1), [0] * (NT_NZ + 1), [0] * (NT_NZ + 1), [0] * (NT_NZ + 1)
        dtl, dth = self.DT_G
        for m in range(NT_NZ + 1):
            a, b, c, d = sincos_iv_g(m * dtl, m * dth)
            s1l[m], s1h[m], c1l[m], c1h[m] = a, b, c, d
            a2, b2, c2, d2 = sincos_iv_g((m * dtl) << 1, (m * dth) << 1)
            s2l[m], s2h[m], c2l[m], c2h[m] = a2, b2, c2, d2
        for m in range(NT_NZ):
            self.cos_tb_lo_g[m] = c1l[m + 1]
            self.ic1_l[m] = g2s_lo(s1l[m + 1] - s1h[m])
            self.ic1_h[m] = g2s_hi(s1h[m + 1] - s1l[m])
            self.is1_l[m] = g2s_lo(c1l[m] - c1h[m + 1])
            self.is1_h[m] = g2s_hi(c1h[m] - c1l[m + 1])
            self.ic2_l[m] = g2s_lo((s2l[m + 1] - s2h[m]) >> 1)
            self.ic2_h[m] = g2s_hi(rshift_ceil(s2h[m + 1] - s2l[m], 1))
            self.is2_l[m] = g2s_lo((c2l[m] - c2h[m + 1]) >> 1)
            self.is2_h[m] = g2s_hi(rshift_ceil(c2h[m] - c2l[m + 1], 1))
        self.rows = {}

    def row(self, ic):
        hit = self.rows.get(ic)
        if hit is not None:
            return hit
        c_f = self.C_MIN + ic * self.DC
        r_f = self.r
        c2r2 = c_f * c_f + r_f * r_f
        twocr = 2 * c_f * r_f
        c2r2_hi = div_ceil(c2r2.numerator * G_ONE, c2r2.denominator)
        twocr_lo = (twocr.numerator * G_ONE) // twocr.denominator
        twocr_hi = div_ceil(twocr.numerator * G_ONE, twocr.denominator)
        Kn, Kd = self.K.numerator, self.K.denominator
        dt_lo = self.DT_S[0]
        N = self.NT_NZ
        A0 = [0] * (N + 1)
        Ac1l, Ac1h = [0] * (N + 1), [0] * (N + 1)
        As1l, As1h = [0] * (N + 1), [0] * (N + 1)
        Ac2l, Ac2h = [0] * (N + 1), [0] * (N + 1)
        As2l, As2h = [0] * (N + 1), [0] * (N + 1)
        dmin_g = div_ceil((1 - r_f).numerator * G_ONE, (1 - r_f).denominator)
        for m in range(N):
            ctb = self.cos_tb_lo_g[m]
            sub_lo = (twocr_lo * ctb) // G_ONE if ctb >= 0 else (twocr_hi * ctb) // G_ONE
            d2_hi = c2r2_hi - sub_lo
            if d2_hi >= G_ONE:
                for m2 in range(m, N):
                    A0[m2 + 1] = A0[m]
                    Ac1l[m2 + 1], Ac1h[m2 + 1] = Ac1l[m], Ac1h[m]
                    As1l[m2 + 1], As1h[m2 + 1] = As1l[m], As1h[m]
                    Ac2l[m2 + 1], Ac2h[m2 + 1] = Ac2l[m], Ac2h[m]
                    As2l[m2 + 1], As2h[m2 + 1] = As2l[m], As2h[m]
                break
            d_hi = max(dmin_g, isqrt_ceil(max(0, d2_hi) * G_ONE))
            qs = max(0, q_point_g(d_hi, Kn, Kd)[0] >> G2S)
            if qs == 0:
                A0[m + 1] = A0[m]
                Ac1l[m + 1], Ac1h[m + 1] = Ac1l[m], Ac1h[m]
                As1l[m + 1], As1h[m + 1] = As1l[m], As1h[m]
                Ac2l[m + 1], Ac2h[m + 1] = Ac2l[m], Ac2h[m]
                As2l[m + 1], As2h[m + 1] = As2l[m], As2h[m]
            else:
                A0[m + 1] = A0[m] + ((qs * dt_lo) >> S_BITS)
                Ac1l[m + 1] = Ac1l[m] + ((qs * self.ic1_l[m]) >> S_BITS)
                Ac1h[m + 1] = Ac1h[m] + rshift_ceil(qs * self.ic1_h[m], S_BITS)
                As1l[m + 1] = As1l[m] + ((qs * self.is1_l[m]) >> S_BITS)
                As1h[m + 1] = As1h[m] + rshift_ceil(qs * self.is1_h[m], S_BITS)
                Ac2l[m + 1] = Ac2l[m] + ((qs * self.ic2_l[m]) >> S_BITS)
                Ac2h[m + 1] = Ac2h[m] + rshift_ceil(qs * self.ic2_h[m], S_BITS)
                As2l[m + 1] = As2l[m] + ((qs * self.is2_l[m]) >> S_BITS)
                As2h[m + 1] = As2h[m] + rshift_ceil(qs * self.is2_h[m], S_BITS)
        out = (A0, Ac1l, Ac1h, As1l, As1h, Ac2l, Ac2h, As2l, As2h)
        self.rows[ic] = out
        return out


ZERO_V = (0, 0, 0, 0, 0, 0, 0, 0, 0)


def vadd(a, b):
    return (
        a[0] + b[0],
        a[1] + b[1], a[2] + b[2],
        a[3] + b[3], a[4] + b[4],
        a[5] + b[5], a[6] + b[6],
        a[7] + b[7], a[8] + b[8],
    )


def arc_contrib(tbl, c_hi, th0_lo, th1_hi, ell_lo, ee_lo):
    if ell_lo <= 0 and ee_lo <= 0:
        return ZERO_V
    cmin_num, cmin_den = tbl.C_MIN.numerator, tbl.C_MIN.denominator
    dc_num, dc_den = tbl.DC.numerator, tbl.DC.denominator
    num = (c_hi * cmin_den - cmin_num * S_ONE) * dc_den
    den = S_ONE * cmin_den * dc_num
    ic = 0 if num <= 0 else div_ceil(num, den)
    if ic >= tbl.NC:
        return ZERO_V
    c_grid = tbl.C_MIN + ic * tbl.DC
    require(c_grid.numerator * S_ONE >= c_hi * c_grid.denominator, "modulus grid dominance failed")
    dt_hi = tbl.DT_S[1]
    kl = min(tbl.NT_NZ, ell_lo // dt_hi) if ell_lo > 0 else 0
    ke = min(tbl.NT_NZ, ee_lo // dt_hi) if ee_lo > 0 else 0
    if kl == 0 and ke == 0:
        return ZERO_V
    A0, Ac1l, Ac1h, As1l, As1h, Ac2l, Ac2h, As2l, As2h = tbl.row(ic)
    s0 = A0[kl] + A0[ke]
    C1l, C1h = Ac1l[kl] + Ac1l[ke], Ac1h[kl] + Ac1h[ke]
    S1l, S1h = As1l[ke] - As1h[kl], As1h[ke] - As1l[kl]
    C2l, C2h = Ac2l[kl] + Ac2l[ke], Ac2h[kl] + Ac2h[ke]
    S2l, S2h = As2l[ke] - As2h[kl], As2h[ke] - As2l[kl]
    c1l, c1h, s1l, s1h = cos_sin_iv_s(th0_lo, th1_hi)
    c2l, c2h, s2l, s2h = cos_sin_iv_s(th0_lo << 1, th1_hi << 1)
    p1 = mul_s(C1l, C1h, c1l, c1h)
    p2 = mul_s(-S1h, -S1l, s1l, s1h)
    q1 = mul_s(C1l, C1h, s1l, s1h)
    q2 = mul_s(S1l, S1h, c1l, c1h)
    r1 = mul_s(C2l, C2h, c2l, c2h)
    r2 = mul_s(-S2h, -S2l, s2l, s2h)
    w1 = mul_s(C2l, C2h, s2l, s2h)
    w2 = mul_s(S2l, S2h, c2l, c2h)
    return (
        s0,
        p1[0] + p2[0], p1[1] + p2[1],
        q1[0] + q2[0], q1[1] + q2[1],
        r1[0] + r2[0], r1[1] + r2[1],
        w1[0] + w2[0], w1[1] + w2[1],
    )


def vec_refutes(v, T0_hi, T1_hi, T2_hi):
    s0 = v[0]
    if s0 > T0_hi or s0 > T1_hi:
        return True
    n1, m1 = min_abs(v[1], v[2]), min_abs(v[3], v[4])
    d1 = T1_hi - s0
    if d1 * d1 < n1 * n1 + m1 * m1:
        return True
    if s0 > T2_hi:
        return True
    n2, m2 = min_abs(v[5], v[6]), min_abs(v[7], v[8])
    d2 = T2_hi - s0
    return d2 * d2 < n2 * n2 + m2 * m2


def s1_dist_lo(u0, u1, v0, v1):
    dl, dh = u0 - v1, u1 - v0
    best = PI_S[1]
    tpl, tph = TPI_S
    for k in (-2, -1, 0, 1, 2):
        sl = dl + (k * tpl if k >= 0 else k * tph)
        sh = dh + (k * tph if k >= 0 else k * tpl)
        if sl <= 0 <= sh:
            return 0
        dist = sl if sl > 0 else -sh
        if dist < best:
            best = dist
    return max(0, best)


def cmax_hi_s(ym_lo, ym_hi, ph_lo, ph_hi, R_hi, t0, t1):
    if ym_hi == 0:
        return R_hi
    amin = min(PI_S[0], s1_dist_lo(t0, t1, ph_lo, ph_hi))
    hit = _SC_CACHE.get(amin)
    if hit is None:
        sl_g, _, _, ch_g = sincos_iv_g(amin << G2S, amin << G2S)
        hit = (max(0, g2s_lo(sl_g)), min(S_ONE, g2s_hi(ch_g)))
        _SC_CACHE[amin] = hit
    slo, chi = hit
    t1_v = rshift_ceil((ym_hi if chi >= 0 else ym_lo) * chi, S_BITS)
    ys = (ym_lo * slo) >> S_BITS
    disc = R_hi * R_hi - ys * ys
    if disc < 0:
        return -S_ONE
    return t1_v + isqrt_ceil(disc)


def bmax_hi_s(R, a0, delta0):
    d0l, d0h = frac_to_g(delta0)
    sl, _, cl, _ = sincos_iv_g(d0l, d0h)
    sin_lo = max(0, g2s_lo(sl))
    cos_lo = max(0, g2s_lo(cl))
    R_hi = frac_to_s(R)[1]
    a0_lo = frac_to_s(a0)[0]
    asin_lo = (a0_lo * sin_lo) >> S_BITS
    disc = R_hi * R_hi - asin_lo * asin_lo
    require(disc >= 0, "negative bmax discriminant")
    return R_hi + isqrt_ceil(disc) - ((a0_lo * cos_lo) >> S_BITS)


def eval_upper(tbl, a1_hi, b1_hi, h0_lo, h1_hi, cv_hi, t0_lo, t1_hi):
    tm = (t0_lo + t1_hi) >> 1
    while tm < -h1_hi:
        t0_lo += TPI_S[0]
        t1_hi += TPI_S[1]
        tm = (t0_lo + t1_hi) >> 1
    while tm >= TPI_S[0] - h1_hi:
        t0_lo -= TPI_S[1]
        t1_hi -= TPI_S[0]
        tm = (t0_lo + t1_hi) >> 1
    hh = HPI_S[0] + h0_lo
    best = vadd(
        arc_contrib(tbl, a1_hi, -h1_hi, -h0_lo, 0, hh),
        arc_contrib(tbl, b1_hi, PI_S[0] + h0_lo, PI_S[1] + h1_hi, hh, 0),
    )
    if t0_lo < -h0_lo or t1_hi > PI_S[0] + h0_lo:
        return best
    sp = min(S_ONE >> 2, max(0, ((cv_hi - a1_hi) * 45) // 100))
    sq = min(S_ONE >> 2, max(0, ((cv_hi - b1_hi) * 45) // 100))
    u1 = max(-h0_lo, min(t0_lo, ((-h0_lo + tm) >> 1) + sp))
    u2 = min(PI_S[0] + h0_lo, max(t1_hi, ((tm + PI_S[0] + h0_lo) >> 1) - sq))
    if u1 > u2:
        return best
    require(-h0_lo <= u1 <= t0_lo <= t1_hi <= u2 <= PI_S[0] + h0_lo, "upper arc disjointness violated")
    res = vadd(
        vadd(
            arc_contrib(tbl, a1_hi, -h1_hi, -h0_lo, 0, u1 + h0_lo),
            arc_contrib(tbl, cv_hi, t0_lo, t1_hi, t0_lo - u1, u2 - t1_hi),
        ),
        arc_contrib(tbl, b1_hi, PI_S[0] + h0_lo, PI_S[1] + h1_hi, PI_S[0] + h0_lo - u2, 0),
    )
    return res if res[0] > best[0] else best


def eval_lower(tbl, a1_hi, b1_hi, h0_lo, h1_hi, cv_hi, t0_lo, t1_hi):
    tm = (t0_lo + t1_hi) >> 1
    while tm < h0_lo:
        t0_lo += TPI_S[0]
        t1_hi += TPI_S[1]
        tm = (t0_lo + t1_hi) >> 1
    while tm >= TPI_S[0] + h0_lo:
        t0_lo -= TPI_S[1]
        t1_hi -= TPI_S[0]
        tm = (t0_lo + t1_hi) >> 1
    hl = max(0, HPI_S[0] - h1_hi)
    best = vadd(
        arc_contrib(tbl, b1_hi, PI_S[0] + h0_lo, PI_S[1] + h1_hi, 0, hl),
        arc_contrib(tbl, a1_hi, TPI_S[0] - h1_hi, TPI_S[1] - h0_lo, hl, 0),
    )
    low_L = PI_S[1] + h1_hi
    low_R = TPI_S[0] - h1_hi
    if t0_lo < low_L or t1_hi > low_R:
        return best
    sq = min(S_ONE >> 2, max(0, ((cv_hi - b1_hi) * 45) // 100))
    sp = min(S_ONE >> 2, max(0, ((cv_hi - a1_hi) * 45) // 100))
    w1 = max(low_L, min(t0_lo, ((low_L + tm) >> 1) + sq))
    w2 = min(low_R, max(t1_hi, ((tm + low_R) >> 1) - sp))
    if w1 > w2:
        return best
    require(low_L <= w1 <= t0_lo <= t1_hi <= w2 <= low_R, "lower arc disjointness violated")
    res = vadd(
        vadd(
            arc_contrib(tbl, b1_hi, PI_S[0] + h0_lo, PI_S[1] + h1_hi, 0, w1 - low_L),
            arc_contrib(tbl, cv_hi, t0_lo, t1_hi, t0_lo - w1, w2 - t1_hi),
        ),
        arc_contrib(tbl, a1_hi, TPI_S[0] - h1_hi, TPI_S[1] - h0_lo, low_R - w2, 0),
    )
    return res if res[0] > best[0] else best


def center_polar(yx, yy, R):
    require(yx * yx + yy * yy < R * R, "|y| >= R outside open disk")
    if yx == 0 and yy == 0:
        return (0, 0, 0, 0)
    r2 = yx * yx + yy * yy
    n2 = r2.numerator << (2 * S_BITS)
    ym_lo = isqrt_floor(n2 // r2.denominator)
    ym_hi = isqrt_ceil(div_ceil(n2, r2.denominator))
    pl, ph = atan2_g(yy.numerator * yx.denominator, yx.numerator * yy.denominator)
    return (ym_lo, ym_hi, g2s_lo(pl), g2s_hi(ph))


def sector_bins(tbl, R, h0, h1, a0, a1, b0, b1, yx, yy, delta0, mode, Kbase, fine_sub):
    ym_lo, ym_hi, ph_lo, ph_hi = center_polar(yx, yy, R)
    R_hi = frac_to_s(R)[1]
    h0_lo = frac_to_s(h0)[0]
    h1_hi = frac_to_s(h1)[1]
    a0_lo, a1_hi = frac_to_s(a0)[0], frac_to_s(a1)[1]
    b0_lo, b1_hi = frac_to_s(b0)[0], frac_to_s(b1)[1]
    d0_hi = frac_to_s(delta0)[1]
    t35 = (35 * S_ONE) // 100
    t04 = (4 * S_ONE) // 100
    out = []
    for k in range(Kbase):
        n0, n1 = 2 * k - Kbase, 2 * (k + 1) - Kbase
        T0_lo = (n0 * PI_S[1]) // Kbase if n0 < 0 else (n0 * PI_S[0]) // Kbase
        T1_hi = div_ceil(n1 * PI_S[0], Kbase) if n1 < 0 else div_ceil(n1 * PI_S[1], Kbase)
        dp = s1_dist_lo(T0_lo, T1_hi, -h1_hi, -h0_lo)
        mm = b0_lo if dp >= d0_hi else a0_lo
        cm = cmax_hi_s(ym_lo, ym_hi, ph_lo, ph_hi, R_hi, T0_lo, T1_hi)
        if cm < mm:
            continue
        dq = s1_dist_lo(T0_lo, T1_hi, PI_S[0] + h0_lo, PI_S[1] + h1_hi)
        sub = fine_sub if (dp < t35 or dq < t35 or cm < mm + t04) else 1
        den = Kbase * sub
        for s in range(sub):
            m0 = n0 * sub + 2 * s
            m1 = m0 + 2
            t0_lo = (m0 * PI_S[1]) // den if m0 < 0 else (m0 * PI_S[0]) // den
            t1_hi = div_ceil(m1 * PI_S[0], den) if m1 < 0 else div_ceil(m1 * PI_S[1], den)
            dp2 = s1_dist_lo(t0_lo, t1_hi, -h1_hi, -h0_lo)
            mm2 = b0_lo if dp2 >= d0_hi else a0_lo
            cm2 = cmax_hi_s(ym_lo, ym_hi, ph_lo, ph_hi, R_hi, t0_lo, t1_hi)
            if cm2 < mm2:
                continue
            if mode == 1:
                out.append(eval_upper(tbl, a1_hi, b1_hi, h0_lo, h1_hi, cm2, t0_lo, t1_hi))
            elif mode == 0:
                out.append(eval_lower(tbl, a1_hi, b1_hi, h0_lo, h1_hi, cm2, t0_lo, t1_hi))
            else:
                out.append((t0_lo, t1_hi, cm2))
    return out


ROOT_KEYS = [
    "schema", "target_L", "R", "r", "M_K", "K", "delta0", "h_top", "b_top",
    "T0", "T1", "T2", "table", "h_cuts", "summary", "trees",
]


def verify_certificate(cert, tbl_reuse=None):
    check_exact_keys(cert, ROOT_KEYS, "root")
    require(cert["schema"] == "landau_c57b_exact_rational_tree_v1", f"bad schema: {cert['schema']}")
    target_L = strict_rat(cert["target_L"], "target_L")
    R = strict_rat(cert["R"], "R")
    r = strict_rat(cert["r"], "r")
    M_K = require_int(cert["M_K"], "M_K")
    K = strict_rat(cert["K"], "K")
    delta0 = strict_rat(cert["delta0"], "delta0")
    h_top = strict_rat(cert["h_top"], "h_top")
    b_top = strict_rat(cert["b_top"], "b_top")
    T0 = strict_rat(cert["T0"], "T0")
    T1 = strict_rat(cert["T1"], "T1")
    T2 = strict_rat(cert["T2"], "T2")

    require(R == 2 * target_L and R > 1, "R != 2*target_L or R <= 1")
    require(0 < delta0 < 1, "delta0 out of (0,1)")
    require(T0 < T1 < T2, "T0 < T1 < T2 violated")

    # Verify h_top covers pi/2 - delta0/2 strictly!
    d0_lo_g = frac_to_g(delta0)[0]
    htop_lo_g = frac_to_g(h_top)[0]
    require(htop_lo_g > HPI_G[1] - (d0_lo_g >> 1), "h_top does not cover pi/2 - delta0/2")

    # Verify b_top >= bmax(R, 1, delta0) strictly!
    bmax_global = bmax_hi_s(R, Fraction(1, 1), delta0)
    require(frac_to_s(b_top)[0] >= bmax_global, "b_top below global bmax(R, 1, delta0)")

    # Certify Lemma 1 from scratch!
    certify_lemma1(r, M_K, K, T0, T1, T2)

    tcfg = cert["table"]
    check_exact_keys(tcfg, ["NC", "NT", "NT_NZ", "C_MIN", "DC"], "table")
    NC = require_int(tcfg["NC"], "table.NC")
    NT = require_int(tcfg["NT"], "table.NT")
    NT_NZ = require_int(tcfg["NT_NZ"], "table.NT_NZ")
    C_MIN = strict_rat(tcfg["C_MIN"], "table.C_MIN")
    DC = strict_rat(tcfg["DC"], "table.DC")
    require(NC > 0 and 0 < NT_NZ <= NT and C_MIN == 1 and DC > 0, "bad table parameters")

    raw_cuts = cert["h_cuts"]
    require(isinstance(raw_cuts, list) and len(raw_cuts) >= 2, "h_cuts must have >= 2 entries")
    h_cuts = [strict_rat(x, f"h_cuts[{i}]") for i, x in enumerate(raw_cuts)]
    require(h_cuts[0] == 0 and h_cuts[-1] == h_top, "h_cuts must span [0, h_top] contiguously")
    for i in range(len(h_cuts) - 1):
        require(h_cuts[i] < h_cuts[i + 1], f"non-increasing h_cuts at {i}")

    trees = cert["trees"]
    require(isinstance(trees, list) and len(trees) == len(h_cuts) - 1, "trees length != len(h_cuts)-1")

    tbl = tbl_reuse if (tbl_reuse is not None and tbl_reuse.r == r and tbl_reuse.K == K and tbl_reuse.DC == DC and tbl_reuse.NT == NT and tbl_reuse.NC == NC) else ArcTable64(r, K, NC, NT, NT_NZ, C_MIN, DC)

    T0_hi = frac_to_s(T0)[1]
    T1_hi = frac_to_s(T1)[1]
    T2_hi = frac_to_s(T2)[1]

    stats = {"total_nodes": 0, "certified_leaves": 0, "leaves_2pt": 0, "leaves_3pt": 0, "leaves_4pt": 0, "pruned_leaves": 0}

    def check_node(nd, h0, h1, a0, a1, b0, b1):
        require(isinstance(nd, dict) and "t" in nd and "bm" in nd, "malformed node")
        t = nd["t"]
        bm = strict_rat(nd["bm"], "node.bm")
        require(frac_to_s(bm)[0] >= bmax_hi_s(R, a0, delta0), "node.bm below exact bmax(R, a0, delta0)")
        b0e = max(b0, a0)
        b1e = min(b1, bm)
        stats["total_nodes"] += 1

        if t == "prune":
            check_exact_keys(nd, ["t", "bm"], "prune")
            require(b0e >= b1e, "illegal prune on non-empty box")
            stats["pruned_leaves"] += 1
            return

        require(b0e < b1e, "non-prune node on empty box")
        if t == "split":
            check_exact_keys(nd, ["t", "bm", "ax", "m", "L", "R"], "split")
            ax = nd["ax"]
            m = strict_rat(nd["m"], "split.m")
            if ax == "h":
                require(h0 < m < h1, "split h out of bounds")
                check_node(nd["L"], h0, m, a0, a1, b0e, b1e)
                check_node(nd["R"], m, h1, a0, a1, b0e, b1e)
            elif ax == "a":
                require(a0 < m < a1, "split a out of bounds")
                check_node(nd["L"], h0, h1, a0, m, b0e, b1e)
                check_node(nd["R"], h0, h1, m, a1, b0e, b1e)
            elif ax == "b":
                require(b0e < m < b1e, "split b out of bounds")
                check_node(nd["L"], h0, h1, a0, a1, b0e, m)
                check_node(nd["R"], h0, h1, a0, a1, m, b1e)
            else:
                raise CertError(f"bad split axis: {ax}")
            return

        h0_lo, h1_hi = frac_to_s(h0)[0], frac_to_s(h1)[1]
        a1_hi, b1_hi = frac_to_s(a1)[1], frac_to_s(b1e)[1]

        if t == "2pt":
            check_exact_keys(nd, ["t", "bm"], "2pt")
            hl = max(0, HPI_S[0] - h1_hi)
            hh = HPI_S[0] + h0_lo
            v = vadd(
                arc_contrib(tbl, a1_hi, -h1_hi, -h0_lo, hl, hh),
                arc_contrib(tbl, b1_hi, PI_S[0] + h0_lo, PI_S[1] + h1_hi, hh, hl),
            )
            require(vec_refutes(v, T0_hi, T1_hi, T2_hi), "2pt leaf failed refutation")
            stats["certified_leaves"] += 1
            stats["leaves_2pt"] += 1
            return

        if t == "3pt":
            check_exact_keys(nd, ["t", "bm", "y", "K", "f"], "3pt")
            require(isinstance(nd["y"], list) and len(nd["y"]) == 2, "bad 3pt y")
            yx, yy = strict_rat(nd["y"][0], "y[0]"), strict_rat(nd["y"][1], "y[1]")
            Kb = require_int(nd["K"], "K")
            fs = require_int(nd["f"], "f")
            require(Kb >= 4 and fs >= 1, "bad K/f")
            hl = max(0, HPI_S[0] - h1_hi)
            hh = HPI_S[0] + h0_lo
            up2 = vadd(arc_contrib(tbl, a1_hi, -h1_hi, -h0_lo, 0, hh), arc_contrib(tbl, b1_hi, PI_S[0] + h0_lo, PI_S[1] + h1_hi, hh, 0))
            lo2 = vadd(arc_contrib(tbl, b1_hi, PI_S[0] + h0_lo, PI_S[1] + h1_hi, 0, hl), arc_contrib(tbl, a1_hi, TPI_S[0] - h1_hi, TPI_S[1] - h0_lo, hl, 0))
            bins = sector_bins(tbl, R, h0, h1, a0, a1, b0e, b1e, yx, yy, delta0, 2, Kb, fs)
            for t0_lo, t1_hi, cm2 in bins:
                vu = vadd(eval_upper(tbl, a1_hi, b1_hi, h0_lo, h1_hi, cm2, t0_lo, t1_hi), lo2)
                if vec_refutes(vu, T0_hi, T1_hi, T2_hi):
                    continue
                vl = vadd(up2, eval_lower(tbl, a1_hi, b1_hi, h0_lo, h1_hi, cm2, t0_lo, t1_hi))
                require(vec_refutes(vl, T0_hi, T1_hi, T2_hi), "3pt leaf failed refutation")
            stats["certified_leaves"] += 1
            stats["leaves_3pt"] += 1
            return

        if t == "4pt":
            check_exact_keys(nd, ["t", "bm", "yp", "ym", "K", "f"], "4pt")
            require(isinstance(nd["yp"], list) and len(nd["yp"]) == 2, "bad 4pt yp")
            require(isinstance(nd["ym"], list) and len(nd["ym"]) == 2, "bad 4pt ym")
            ypx, ypy = strict_rat(nd["yp"][0], "yp[0]"), strict_rat(nd["yp"][1], "yp[1]")
            ymx, ymy = strict_rat(nd["ym"][0], "ym[0]"), strict_rat(nd["ym"][1], "ym[1]")
            Kb = require_int(nd["K"], "K")
            fs = require_int(nd["f"], "f")
            require(Kb >= 4 and fs >= 1, "bad K/f")
            vp = sector_bins(tbl, R, h0, h1, a0, a1, b0e, b1e, ypx, ypy, delta0, 1, Kb, fs)
            vm = sector_bins(tbl, R, h0, h1, a0, a1, b0e, b1e, ymx, ymy, delta0, 0, Kb, fs)
            if vp and vm:
                vm.sort(key=lambda z: z[0])
                min_m0 = vm[0][0]
                for u0, u1, u2, u3, u4, u5, u6, u7, u8 in vp:
                    if u0 + min_m0 > T0_hi:
                        continue
                    for w0, w1, w2, w3, w4, w5, w6, w7, w8 in vm:
                        s0 = u0 + w0
                        if s0 > T0_hi:
                            break
                        if s0 <= T1_hi:
                            n1 = min_abs(u1 + w1, u2 + w2)
                            m1 = min_abs(u3 + w3, u4 + w4)
                            d1 = T1_hi - s0
                            if d1 * d1 < n1 * n1 + m1 * m1:
                                continue
                            if s0 <= T2_hi:
                                n2 = min_abs(u5 + w5, u6 + w6)
                                m2 = min_abs(u7 + w7, u8 + w8)
                                d2 = T2_hi - s0
                                if d2 * d2 < n2 * n2 + m2 * m2:
                                    continue
                                raise CertError("4pt leaf failed refutation")
            stats["certified_leaves"] += 1
            stats["leaves_4pt"] += 1
            return

        raise CertError(f"unknown node type: {t}")

    for i in range(len(trees)):
        check_node(trees[i], h_cuts[i], h_cuts[i + 1], Fraction(1, 1), R, Fraction(1, 1), b_top)

    sm = cert["summary"]
    check_exact_keys(sm, ["total_nodes", "certified_leaves", "leaves_2pt", "leaves_3pt", "leaves_4pt", "pruned_leaves"], "summary")
    for k, v in stats.items():
        require(require_int(sm[k], f"summary.{k}") == v, f"summary.{k} mismatch: {sm[k]} != {v}")

    return {
        "target_L": f"{target_L.numerator}/{target_L.denominator}",
        "R": f"{R.numerator}/{R.denominator}",
        "r": f"{r.numerator}/{r.denominator}",
        "M_K": M_K,
        "K": f"{K.numerator}/{K.denominator}",
        "T0": f"{T0.numerator}/{T0.denominator}",
        "T1": f"{T1.numerator}/{T1.denominator}",
        "T2": f"{T2.numerator}/{T2.denominator}",
        "slabs_verified": len(trees),
        "summary": stats,
        "status": "CERTIFIED_PASS",
    }, tbl


def run_positive_calibration():
    """Verify Kawane/Nightfall published Lemma 1 parameters (r=23/25, M_K=26) pass our independent Lemma 1."""
    ok = certify_lemma1(
        Fraction(23, 25), 26, Fraction(529, 65000),
        Fraction(1473229981, 1000000000),
        Fraction(1481848147, 1000000000),
        Fraction(140081737, 62500000),
    )
    require(ok, "Kawane/Nightfall Lemma 1 calibration failed")
    return {"kawane_nw2026_lemma1_calibration": "PASS"}


def run_negative_controls(cert, tbl):
    results = {}

    def expect_fail(name, fn):
        try:
            fn()
        except CertError as exc:
            results[name] = f"REJECTED: {exc}"
            return
        raise CertError(f"Negative control {name} was UNEXPECTEDLY ACCEPTED!")

    expect_fail("NC1_json_float_injected", lambda: json.loads('{"R": 1.045}', parse_float=forbid_json_float))

    def nc2():
        c = dict(cert)
        c["rogue_key"] = 1
        verify_certificate(c, tbl_reuse=tbl)
    expect_fail("NC2_schema_extra_key", nc2)

    def nc3():
        c = dict(cert)
        c["T0"] = "1"
        verify_certificate(c, tbl_reuse=tbl)
    expect_fail("NC3_overtight_T0", nc3)

    def nc4():
        c = dict(cert)
        c["M_K"] = 36
        c["K"] = "8649/1440000"
        verify_certificate(c, tbl_reuse=tbl)
    expect_fail("NC4_invalid_MK_above_35", nc4)

    def nc5():
        c = dict(cert)
        c["R"] = "21/20"
        verify_certificate(c, tbl_reuse=tbl)
    expect_fail("NC5_bad_R_not_2L", nc5)

    def nc6():
        c = dict(cert)
        c["h_cuts"] = ["1/100"] + cert["h_cuts"][1:]
        verify_certificate(c, tbl_reuse=tbl)
    expect_fail("NC6_h_cuts_gap_start", nc6)

    def nc7():
        c = dict(cert)
        c["b_top"] = "101/100"
        verify_certificate(c, tbl_reuse=tbl)
    expect_fail("NC7_b_top_too_small", nc7)

    def nc8():
        c = dict(cert)
        c["trees"] = deepcopy(cert["trees"])
        c["trees"][0]["m"] = "1/2"
        verify_certificate(c, tbl_reuse=tbl)
    expect_fail("NC8_split_out_of_bounds", nc8)

    def nc9():
        c = dict(cert)
        c["trees"] = deepcopy(cert["trees"])
        c["trees"][5] = {"t": "4pt", "bm": cert["b_top"], "yp": ["2", "0"], "ym": ["0", "0"], "K": 60, "f": 4}
        verify_certificate(c, tbl_reuse=tbl)
    expect_fail("NC9_4pt_center_outside_disk", nc9)

    def nc10():
        c = dict(cert)
        c["target_L"] = "53/100"
        c["R"] = "53/50"
        c["b_top"] = "3/2"
        c["trees"] = deepcopy(cert["trees"])
        c["trees"][5] = {"t": "2pt", "bm": "3/2"}
        verify_certificate(c, tbl_reuse=tbl)
    expect_fail("NC10_unsound_enlarged_R_2pt", nc10)

    return {"count": len(results), "controls": results}


def main():
    t0 = time.monotonic_ns()
    here = Path(__file__).resolve().parent
    cert_path = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else (here / "c57b_lb_cert.json")
    raw = cert_path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"), parse_float=forbid_json_float)

    calib = run_positive_calibration()
    ver, tbl = verify_certificate(cert)
    ncs = run_negative_controls(cert, tbl)
    elapsed_ms = (time.monotonic_ns() - t0) // 1000000

    out = {
        "engine": "Engine1_PurePython_ZeroFloat_64_128bit",
        "constant": "C_57b",
        "cert_file": cert_path.name,
        "cert_sha256": sha,
        "optimize_flag": int(sys.flags.optimize),
        "elapsed_ms": elapsed_ms,
        "calibration": calib,
        "verification": ver,
        "negative_controls": ncs,
    }
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
