#!/usr/bin/env python3
"""
Hostile Referee #14 Clean-Room Engine-3 Verifier for C_57b LB (WR #53):
  Landau's Constant L >= 209/400 = 0.5225 (R = 209/200, M_K = 35, r = 93/100).

ZERO shared code with Hunter Delta's Engine 1 or Engine 2:
  - Uses SymPy symbolic power-series inversion of F(g(w)) = w up to degree 6 to
    independently certify c_3..c_6 in exact rational arithmetic.
  - Uses mpmath.iv outward interval arithmetic (dps = 80 for Lemma 1, dps = 50 = 166 bits
    for arc tables & S^1 trig) converted via exact binary-mantissa outward rounding to
    scale 2^80 integers (distinct scale & transcendental engine from both Engine 1 and Engine 2).
  - Strictly validates ALL schema keys, strict K >= 4 and f >= 1 on 3pt/4pt leaves
    (catching Engine 2's vacuous K=0/f=0 vulnerability!), strict |y| < R, gap-free coverage
    of [0, h_top] x [1, R] x [a, bmax(R, a, delta0)], exact S^1 arc disjointness, and
    strict Fourier violation against T0, T1, T2 across all 4,142 nodes / 2,074 leaves.
  - Zero floats, zero ast.Assert, zero eval/exec/pickle/shell=True, zero hardcoded paths.
"""
from __future__ import annotations

import hashlib
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

import sympy as sp
from mpmath import iv

SCALE_BITS = 80
SCALE_ONE = 1 << SCALE_BITS


class Ref14Error(ValueError):
    """Explicit clean-room verification failure (active under python -O)."""


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise Ref14Error(msg)


def reject_float(tok: str):
    raise Ref14Error(f"Forbidden JSON float token: {tok}")


def parse_q(val, name: str) -> Fraction:
    must(isinstance(val, str) and len(val) > 0, f"{name}: expected non-empty rational string")
    for ch in (".", "e", "E", " ", "\t", "\n", "\r", "+", "_"):
        must(ch not in val, f"{name}: forbidden char in {val!r}")
    if "/" in val:
        parts = val.split("/")
        must(len(parts) == 2 and parts[0] != "" and parts[1] != "", f"{name}: bad fraction {val!r}")
        p = int(parts[0])
        q = int(parts[1])
        must(q > 0, f"{name}: nonpositive den")
        return Fraction(p, q)
    return Fraction(int(val), 1)


def parse_i(val, name: str) -> int:
    must(type(val) is int, f"{name}: expected int, got {type(val).__name__}")
    return val


def exact_keys(d: dict, expected: set[str], name: str) -> None:
    must(isinstance(d, dict), f"{name}: expected dict")
    got = set(d.keys())
    must(got == expected, f"{name}: keys mismatch missing={sorted(expected - got)} extra={sorted(got - expected)}")


def cdiv(a: int, b: int) -> int:
    must(b > 0, "nonpositive div")
    return -((-a) // b)


def isqrt_up(n: int) -> int:
    must(n >= 0, "negative isqrt")
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def q_to_iv(q: Fraction):
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)


def tup_to_scaled_dn(tup) -> int:
    """Exact floor(x * 2^SCALE_BITS) from mpmath binary tuple (sign, man, exp, bc)."""
    sign, man, exp, _ = tup
    must(isinstance(exp, int), "non-finite mpf encountered")
    if man == 0:
        return 0
    signed_man = -man if sign else man
    shift = exp + SCALE_BITS
    if shift >= 0:
        return signed_man << shift
    return signed_man >> (-shift)


def tup_to_scaled_up(tup) -> int:
    """Exact ceil(x * 2^SCALE_BITS) from mpmath binary tuple (sign, man, exp, bc)."""
    sign, man, exp, _ = tup
    must(isinstance(exp, int), "non-finite mpf encountered")
    if man == 0:
        return 0
    signed_man = -man if sign else man
    shift = exp + SCALE_BITS
    if shift >= 0:
        return signed_man << shift
    return -((-signed_man) >> (-shift))


def iv_to_s(z) -> tuple[int, int]:
    return tup_to_scaled_dn(z._mpi_[0]), tup_to_scaled_up(z._mpi_[1])


def q_to_s(q: Fraction) -> tuple[int, int]:
    num = q.numerator << SCALE_BITS
    return num // q.denominator, cdiv(num, q.denominator)


def s_iv_to_mpmath(lo_s: int, hi_s: int):
    """Exact mpmath.iv interval enclosing [lo_s / 2^SCALE_BITS, hi_s / 2^SCALE_BITS]."""
    return iv.mpf([iv.mpf(lo_s) / iv.mpf(SCALE_ONE), iv.mpf(hi_s) / iv.mpf(SCALE_ONE)])


def mul_iv_s(al: int, ah: int, bl: int, bh: int) -> tuple[int, int]:
    prods = (al * bl, al * bh, ah * bl, ah * bh)
    return min(prods) >> SCALE_BITS, -((-max(prods)) >> SCALE_BITS)


def min_abs_s(lo: int, hi: int) -> int:
    if lo <= 0 <= hi:
        return 0
    return lo if lo > 0 else -hi


# ---------------------------------------------------------------------------
# 1. SymPy Independent Lagrange Inversion & mpmath.iv (dps=80) Lemma 1 Audit
# ---------------------------------------------------------------------------

def sympy_lagrange_deg6() -> dict[int, sp.Expr]:
    """Symbolically invert F(g(w)) = w up to w^6 via SymPy (zero shared code)."""
    z, w = sp.symbols("z w")
    l2, l3, l4, l5 = sp.symbols("l2 l3 l4 l5")
    c3, c4, c5, c6 = sp.symbols("c3 c4 c5 c6")
    L_poly = l2 * z**2 + l3 * z**3 + l4 * z**4 + l5 * z**5
    # F'(z) = 2 * exp(L(z)) up to z^5 -> integrate to F(z) up to z^6
    Fprime = 2 * (1 + L_poly + sp.Rational(1, 2) * L_poly**2)
    Fprime_trunc = sp.Poly(sp.expand(Fprime), z).trunc if False else sp.expand(Fprime)
    # Keep terms up to z^5
    F_poly = sp.Integer(0)
    poly_fp = sp.Poly(Fprime_trunc, z)
    for deg in range(6):
        coeff = poly_fp.nth(deg)
        F_poly += coeff * z**(deg + 1) / (deg + 1)
    g_poly = sp.Rational(1, 2) * w + c3 * w**3 + c4 * w**4 + c5 * w**5 + c6 * w**6
    comp = sp.expand(F_poly.subs(z, g_poly) - w)
    p_comp = sp.Poly(comp, w)
    sol = sp.solve([p_comp.nth(3), p_comp.nth(4), p_comp.nth(5), p_comp.nth(6)], [c3, c4, c5, c6], dict=True)
    must(len(sol) == 1, "SymPy Lagrange inversion did not yield unique solution")
    s = sol[0]
    return {3: sp.expand(s[c3]), 4: sp.expand(s[c4]), 5: sp.expand(s[c5]), 6: sp.expand(s[c6])}


def certify_lemma1_cleanroom(r: Fraction, M_K: int, K: Fraction, T0: Fraction, T1: Fraction, T2: Fraction) -> dict:
    iv.dps = 80
    must(0 < r < 1, "r out of (0,1)")
    must(1 <= M_K <= 35, f"M_K = {M_K} out of degree-6 tail-cancellation ceiling [1, 35]")
    must(K == r * r * Fraction(1, 4 * M_K), "K != r^2 / (4*M_K)")

    # Verify algebraic tail cancellation for n >= 7:
    # For n >= 7, j in {1, 2}, M_K <= 35: n*(n+j) >= 56 > M_K and n*(n-j) >= 35 >= M_K,
    # hence (2*M_K - 2*n^2) + |n(n+j) - M_K| + |n(n-j) - M_K| = 0 identically.
    for n in range(7, 250):
        for j in (1, 2):
            must((2 * M_K - 2 * n * n) + abs(n * (n + j) - M_K) + abs(n * (n - j) - M_K) <= 0,
                 f"tail cancellation failed at n={n}, j={j}")

    K_iv = q_to_iv(K)
    d_min = Fraction(1, 1) - r
    d_iv = q_to_iv(d_min)
    H_min_iv = d_iv * (iv.mpf(1) - iv.log(d_iv))
    chi_iv = (iv.mpf(2) * K_iv) / (H_min_iv * H_min_iv)
    must(chi_iv.b < iv.mpf(1), f"chi >= 1: {chi_iv}")

    # phi(x*) > Q(1 - r) at x* = 2 / (1 - r^2)
    xstar = Fraction(2, 1) / (Fraction(1, 1) - r * r)
    xs_iv = q_to_iv(xstar)
    phi_xstar = iv.log(xs_iv) - K_iv * (xs_iv * xs_iv - iv.mpf(1))
    Q_dmin = -iv.log(H_min_iv) - K_iv * (iv.mpf(1) / (H_min_iv * H_min_iv) - iv.mpf(1))
    must(phi_xstar.a > Q_dmin.b, f"phi(x*) <= Q(1-r): {phi_xstar} vs {Q_dmin}")

    # Certify |l_3|, |l_4|, |l_5| bounds via -2*log(1 - s^2) < b_n * s^n
    l_bounds = {2: Fraction(1, 1)}
    for n, sf, bf in (
        (3, Fraction(39, 50), Fraction(3953, 1000)),
        (4, Fraction(21, 25), Fraction(4919, 1000)),
        (5, Fraction(87, 100), Fraction(5677, 1000)),
    ):
        lhs = -iv.mpf(2) * iv.log(q_to_iv(Fraction(1, 1) - sf * sf))
        rhs = q_to_iv(bf * (sf ** n))
        must(lhs.b < rhs.a, f"|l_{n}| bound failed: {lhs} vs {rhs}")
        l_bounds[n] = bf

    # Independently evaluate SymPy Lagrange inversion majorants
    l2, l3, l4, l5 = sp.symbols("l2 l3 l4 l5")
    c_exprs = sympy_lagrange_deg6()
    p = [Fraction(0)] * 7
    p[1] = Fraction(1, 2)
    for n in range(3, 7):
        poly_n = sp.Poly(c_exprs[n], l2, l3, l4, l5)
        maj = Fraction(0)
        for monom, coeff in poly_n.terms():
            e2, e3, e4, e5 = monom
            c_q = Fraction(int(coeff.p), int(coeff.q))
            maj += abs(c_q) * (l_bounds[2]**e2) * (l_bounds[3]**e3) * (l_bounds[4]**e4) * (l_bounds[5]**e5)
        p[n] = maj

    # Exact polynomial powers p^1..p^4 truncated to degree 6
    def poly_mul6(a, b):
        out = [Fraction(0)] * 7
        for i in range(7):
            for j in range(7 - i):
                out[i + j] += a[i] * b[j]
        return out

    pows = [None, p]
    for _ in range(3):
        pows.append(poly_mul6(pows[-1], p))

    x = (r * r) / Fraction(4, 1)
    U = Fraction(1, 1) - x
    invU = Fraction(1, 1) / U
    S_val = x * invU - Fraction(1, M_K) * (x * (1 + x) * (invU ** 3) + 2 * x * (invU ** 2))
    must(S_val > 0, f"S_val <= 0: {S_val}")

    E0 = Fraction(0)
    for k in range(1, 5):
        for n in range(k + 2, 7):
            D = Fraction(1, 1) - Fraction(n * n, M_K)
            if D > 0:
                E0 += D * Fraction(1, k) * (r ** (2 * n)) * (pows[k][n] ** 2)

    Ej: dict[int, Fraction] = {}
    for j in (1, 2):
        E = Fraction(0)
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

    # Check bit-lengths of E0, E1, E2, S_val (also auditing Julia's 256-bit bf_up assumption!)
    max_lemma1_rat_bits = max(
        max(q.numerator.bit_length(), q.denominator.bit_length())
        for q in (E0, Ej[1], Ej[2], S_val, r * r / 8 + r * r * S_val / 12 + Ej[2])
    )

    U_iv = q_to_iv(U)
    B_iv = -iv.log(U_iv) - K_iv * (iv.mpf(1) / (U_iv * U_iv) - iv.mpf(1))
    two_pi = iv.mpf(2) * iv.pi
    margins = {}
    for lbl, add_q, T_q in (
        ("T0", E0, T0),
        ("T1", Ej[1], T1),
        ("T2", r * r * Fraction(1, 8) + r * r * S_val * Fraction(1, 12) + Ej[2], T2),
    ):
        lhs = two_pi * (B_iv + q_to_iv(add_q))
        rhs = q_to_iv(T_q)
        must(lhs.b < rhs.a, f"Lemma 1 {lbl} violated: lhs={lhs}, rhs={rhs}")
        margins[lbl] = str(rhs.a - lhs.b)[:20]

    return {
        "lemma1_status": "PASS",
        "max_lemma1_rat_bits": max_lemma1_rat_bits,
        "margins": margins,
        "c_majorants": {f"c{n}": f"{p[n].numerator}/{p[n].denominator}" for n in range(3, 7)},
    }


# ---------------------------------------------------------------------------
# 2. Clean-Room mpmath.iv (dps=50 -> scale 2^80) Arc Tables & S^1 Disjoint-Arc Engine
# ---------------------------------------------------------------------------

class CleanArcTable80:
    def __init__(self, r: Fraction, K: Fraction, NC: int, NT: int, NT_NZ: int, C_MIN: Fraction, DC: Fraction):
        iv.dps = 50
        self.r = r
        self.K = K
        self.K_iv = q_to_iv(K)
        self.NC = NC
        self.NT = NT
        self.NT_NZ = NT_NZ
        self.C_MIN = C_MIN
        self.DC = DC

        self.pi_s = iv_to_s(iv.pi)
        self.hpi_s = iv_to_s(iv.pi / iv.mpf(2))
        self.tpi_s = iv_to_s(iv.mpf(2) * iv.pi)

        dt_iv = iv.pi / iv.mpf(NT)
        self.dt_s = iv_to_s(dt_iv)

        # Precompute exact outward enclosures of cos/sin at knots m*dt and 2*m*dt via mpmath.iv
        self.cos_tb_lo = []
        self.ic1l = [0] * NT_NZ
        self.ic1h = [0] * NT_NZ
        self.is1l = [0] * NT_NZ
        self.is1h = [0] * NT_NZ
        self.ic2l = [0] * NT_NZ
        self.ic2h = [0] * NT_NZ
        self.is2l = [0] * NT_NZ
        self.is2h = [0] * NT_NZ

        c1_iv = [None] * (NT_NZ + 1)
        s1_iv = [None] * (NT_NZ + 1)
        c2_iv = [None] * (NT_NZ + 1)
        s2_iv = [None] * (NT_NZ + 1)
        for m in range(NT_NZ + 1):
            ang = iv.mpf(m) * dt_iv
            c1_iv[m] = iv.cos(ang)
            s1_iv[m] = iv.sin(ang)
            ang2 = iv.mpf(2) * ang
            c2_iv[m] = iv.cos(ang2)
            s2_iv[m] = iv.sin(ang2)

        for m in range(NT_NZ):
            self.cos_tb_lo.append(c1_iv[m + 1].a)
            self.ic1l[m], self.ic1h[m] = iv_to_s(s1_iv[m + 1] - s1_iv[m])
            self.is1l[m], self.is1h[m] = iv_to_s(c1_iv[m] - c1_iv[m + 1])
            self.ic2l[m], self.ic2h[m] = iv_to_s((s2_iv[m + 1] - s2_iv[m]) / iv.mpf(2))
            self.is2l[m], self.is2h[m] = iv_to_s((c2_iv[m] - c2_iv[m + 1]) / iv.mpf(2))

        self.rows: dict[int, tuple] = {}
        self.cs_cache: dict[tuple[int, int], tuple[int, int, int, int]] = {}
        self.sc_point_cache: dict[int, tuple[int, int]] = {}

    def cos_sin_iv_s(self, lo_s: int, hi_s: int) -> tuple[int, int, int, int]:
        key = (lo_s, hi_s)
        hit = self.cs_cache.get(key)
        if hit is not None:
            return hit
        iv.dps = 50
        ang = s_iv_to_mpmath(lo_s, hi_s)
        cl, ch = iv_to_s(iv.cos(ang))
        sl, sh = iv_to_s(iv.sin(ang))
        res = (max(-SCALE_ONE, cl), min(SCALE_ONE, ch), max(-SCALE_ONE, sl), min(SCALE_ONE, sh))
        self.cs_cache[key] = res
        return res

    def row(self, ic: int):
        hit = self.rows.get(ic)
        if hit is not None:
            return hit
        iv.dps = 50
        c_q = self.C_MIN + ic * self.DC
        r_q = self.r
        c2r2_iv = q_to_iv(c_q * c_q + r_q * r_q)
        twocr_iv = q_to_iv(2 * c_q * r_q)
        dmin_iv = q_to_iv(Fraction(1, 1) - r_q)
        K_iv = self.K_iv
        N = self.NT_NZ
        dt_lo = self.dt_s[0]

        A0 = [0] * (N + 1)
        Ac1l, Ac1h = [0] * (N + 1), [0] * (N + 1)
        As1l, As1h = [0] * (N + 1), [0] * (N + 1)
        Ac2l, Ac2h = [0] * (N + 1), [0] * (N + 1)
        As2l, As2h = [0] * (N + 1), [0] * (N + 1)

        for m in range(N):
            # Lower bound on cos((m+1)*dt) -> upper bound on d^2 = c^2 + r^2 - 2*c*r*cos((m+1)*dt)
            cos_lo = iv.mpf(self.cos_tb_lo[m])
            d2_iv = c2r2_iv - twocr_iv * cos_lo
            if d2_iv.b >= iv.mpf(1):
                for m2 in range(m, N):
                    A0[m2 + 1] = A0[m]
                    Ac1l[m2 + 1], Ac1h[m2 + 1] = Ac1l[m], Ac1h[m]
                    As1l[m2 + 1], As1h[m2 + 1] = As1l[m], As1h[m]
                    Ac2l[m2 + 1], Ac2h[m2 + 1] = Ac2l[m], Ac2h[m]
                    As2l[m2 + 1], As2h[m2 + 1] = As2l[m], As2h[m]
                break
            d2_b = d2_iv.b
            if d2_b <= iv.mpf(0):
                d_hi_pt = dmin_iv.b
            else:
                sq_b = iv.sqrt(d2_b).b
                d_hi_pt = dmin_iv.b if dmin_iv.b >= sq_b else sq_b
            if d_hi_pt >= iv.mpf(1):
                qs = 0
            else:
                H_iv = d_hi_pt * (iv.mpf(1) - iv.log(d_hi_pt))
                Q_iv = -iv.log(H_iv) - K_iv * (iv.mpf(1) / (H_iv * H_iv) - iv.mpf(1))
                qs = max(0, tup_to_scaled_dn(Q_iv._mpi_[0]))
            if qs == 0:
                A0[m + 1] = A0[m]
                Ac1l[m + 1], Ac1h[m + 1] = Ac1l[m], Ac1h[m]
                As1l[m + 1], As1h[m + 1] = As1l[m], As1h[m]
                Ac2l[m + 1], Ac2h[m + 1] = Ac2l[m], Ac2h[m]
                As2l[m + 1], As2h[m + 1] = As2l[m], As2h[m]
            else:
                A0[m + 1] = A0[m] + ((qs * dt_lo) >> SCALE_BITS)
                Ac1l[m + 1] = Ac1l[m] + ((qs * self.ic1l[m]) >> SCALE_BITS)
                Ac1h[m + 1] = Ac1h[m] + (-((-qs * self.ic1h[m]) >> SCALE_BITS))
                As1l[m + 1] = As1l[m] + ((qs * self.is1l[m]) >> SCALE_BITS)
                As1h[m + 1] = As1h[m] + (-((-qs * self.is1h[m]) >> SCALE_BITS))
                Ac2l[m + 1] = Ac2l[m] + ((qs * self.ic2l[m]) >> SCALE_BITS)
                Ac2h[m + 1] = Ac2h[m] + (-((-qs * self.ic2h[m]) >> SCALE_BITS))
                As2l[m + 1] = As2l[m] + ((qs * self.is2l[m]) >> SCALE_BITS)
                As2h[m + 1] = As2h[m] + (-((-qs * self.is2h[m]) >> SCALE_BITS))

        out = (A0, Ac1l, Ac1h, As1l, As1h, Ac2l, Ac2h, As2l, As2h)
        self.rows[ic] = out
        return out


ZERO9 = (0, 0, 0, 0, 0, 0, 0, 0, 0)


def add9(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3], a[4] + b[4],
            a[5] + b[5], a[6] + b[6], a[7] + b[7], a[8] + b[8])


def arc_sum(tbl: CleanArcTable80, c_hi: int, th0_lo: int, th1_hi: int, ell_lo: int, ee_lo: int):
    if ell_lo <= 0 and ee_lo <= 0:
        return ZERO9
    num = (c_hi * tbl.C_MIN.denominator - tbl.C_MIN.numerator * SCALE_ONE) * tbl.DC.denominator
    den = SCALE_ONE * tbl.C_MIN.denominator * tbl.DC.numerator
    ic = 0 if num <= 0 else cdiv(num, den)
    if ic >= tbl.NC:
        return ZERO9
    c_grid = tbl.C_MIN + ic * tbl.DC
    must(c_grid.numerator * SCALE_ONE >= c_hi * c_grid.denominator, "modulus grid dominance failed")
    dt_hi = tbl.dt_s[1]
    kl = min(tbl.NT_NZ, ell_lo // dt_hi) if ell_lo > 0 else 0
    ke = min(tbl.NT_NZ, ee_lo // dt_hi) if ee_lo > 0 else 0
    if kl == 0 and ke == 0:
        return ZERO9
    A0, Ac1l, Ac1h, As1l, As1h, Ac2l, Ac2h, As2l, As2h = tbl.row(ic)
    s0 = A0[kl] + A0[ke]
    C1l, C1h = Ac1l[kl] + Ac1l[ke], Ac1h[kl] + Ac1h[ke]
    S1l, S1h = As1l[ke] - As1h[kl], As1h[ke] - As1l[kl]
    C2l, C2h = Ac2l[kl] + Ac2l[ke], Ac2h[kl] + Ac2h[ke]
    S2l, S2h = As2l[ke] - As2h[kl], As2h[ke] - As2l[kl]
    c1l, c1h, s1l, s1h = tbl.cos_sin_iv_s(th0_lo, th1_hi)
    c2l, c2h, s2l, s2h = tbl.cos_sin_iv_s(th0_lo << 1, th1_hi << 1)
    p1 = mul_iv_s(C1l, C1h, c1l, c1h)
    p2 = mul_iv_s(-S1h, -S1l, s1l, s1h)
    q1 = mul_iv_s(C1l, C1h, s1l, s1h)
    q2 = mul_iv_s(S1l, S1h, c1l, c1h)
    r1 = mul_iv_s(C2l, C2h, c2l, c2h)
    r2 = mul_iv_s(-S2h, -S2l, s2l, s2h)
    w1 = mul_iv_s(C2l, C2h, s2l, s2h)
    w2 = mul_iv_s(S2l, S2h, c2l, c2h)
    return (s0, p1[0] + p2[0], p1[1] + p2[1], q1[0] + q2[0], q1[1] + q2[1],
            r1[0] + r2[0], r1[1] + r2[1], w1[0] + w2[0], w1[1] + w2[1])


def refutes_fourier(v, T0_hi: int, T1_hi: int, T2_hi: int) -> bool:
    s0 = v[0]
    if s0 > T0_hi or s0 > T1_hi:
        return True
    n1, m1 = min_abs_s(v[1], v[2]), min_abs_s(v[3], v[4])
    d1 = T1_hi - s0
    if d1 * d1 < n1 * n1 + m1 * m1:
        return True
    if s0 > T2_hi:
        return True
    n2, m2 = min_abs_s(v[5], v[6]), min_abs_s(v[7], v[8])
    d2 = T2_hi - s0
    return d2 * d2 < n2 * n2 + m2 * m2


def s1_dist_lower(tbl: CleanArcTable80, u0: int, u1: int, v0: int, v1: int) -> int:
    dl, dh = u0 - v1, u1 - v0
    best = tbl.pi_s[1]
    tpl, tph = tbl.tpi_s
    for k in (-2, -1, 0, 1, 2):
        sl = dl + (k * tpl if k >= 0 else k * tph)
        sh = dh + (k * tph if k >= 0 else k * tpl)
        if sl <= 0 <= sh:
            return 0
        dist = sl if sl > 0 else -sh
        if dist < best:
            best = dist
    return max(0, best)


def cmax_upper(tbl: CleanArcTable80, ym_lo: int, ym_hi: int, ph_lo: int, ph_hi: int, R_hi: int, t0: int, t1: int) -> int:
    if ym_hi == 0:
        return R_hi
    amin = min(tbl.pi_s[0], s1_dist_lower(tbl, t0, t1, ph_lo, ph_hi))
    hit = tbl.sc_point_cache.get(amin)
    if hit is None:
        _, chi, slo, _ = tbl.cos_sin_iv_s(amin, amin)
        hit = (max(0, slo), min(SCALE_ONE, chi))
        tbl.sc_point_cache[amin] = hit
    slo, chi = hit
    t1_v = -((-((ym_hi if chi >= 0 else ym_lo) * chi)) >> SCALE_BITS)
    ys = (ym_lo * slo) >> SCALE_BITS
    disc = R_hi * R_hi - ys * ys
    if disc < 0:
        return -SCALE_ONE
    return t1_v + isqrt_up(disc)


def bmax_upper(R: Fraction, a0: Fraction, delta0: Fraction) -> int:
    iv.dps = 50
    R_iv = q_to_iv(R)
    a_iv = q_to_iv(a0)
    d0_iv = q_to_iv(delta0)
    s_iv = iv.sin(d0_iv)
    c_iv = iv.cos(d0_iv)
    disc_iv = R_iv * R_iv - (a_iv * s_iv) ** 2
    must(disc_iv.a >= iv.mpf(0), "negative bmax discriminant")
    bm_iv = R_iv + iv.sqrt(disc_iv) - a_iv * c_iv
    return tup_to_scaled_up(bm_iv._mpi_[1])


def center_polar_iv(yx: Fraction, yy: Fraction, R: Fraction) -> tuple[int, int, int, int]:
    must(yx * yx + yy * yy < R * R, "center |y| >= R outside open disk")
    if yx == 0 and yy == 0:
        return 0, 0, 0, 0
    iv.dps = 50
    r2_iv = q_to_iv(yx * yx + yy * yy)
    ym_lo, ym_hi = iv_to_s(iv.sqrt(r2_iv))
    if yy == 0:
        if yx > 0:
            pl, ph = 0, 0
        else:
            pl, ph = iv_to_s(iv.pi)
    elif yx == 0:
        hlo, hhi = iv_to_s(iv.pi / iv.mpf(2))
        pl, ph = (hlo, hhi) if yy > 0 else (-hhi, -hlo)
    else:
        phi = iv.atan2(q_to_iv(yy), q_to_iv(yx))
        pl, ph = iv_to_s(phi)
    return ym_lo, ym_hi, pl, ph


def eval_upper_sector(tbl: CleanArcTable80, a1_hi, b1_hi, h0_lo, h1_hi, cv_hi, t0_lo, t1_hi):
    tm = (t0_lo + t1_hi) >> 1
    while tm < -h1_hi:
        t0_lo += tbl.tpi_s[0]
        t1_hi += tbl.tpi_s[1]
        tm = (t0_lo + t1_hi) >> 1
    while tm >= tbl.tpi_s[0] - h1_hi:
        t0_lo -= tbl.tpi_s[1]
        t1_hi -= tbl.tpi_s[0]
        tm = (t0_lo + t1_hi) >> 1
    hh = tbl.hpi_s[0] + h0_lo
    best = add9(
        arc_sum(tbl, a1_hi, -h1_hi, -h0_lo, 0, hh),
        arc_sum(tbl, b1_hi, tbl.pi_s[0] + h0_lo, tbl.pi_s[1] + h1_hi, hh, 0),
    )
    if t0_lo < -h0_lo or t1_hi > tbl.pi_s[0] + h0_lo:
        return best
    sp = min(SCALE_ONE >> 2, max(0, ((cv_hi - a1_hi) * 45) // 100))
    sq = min(SCALE_ONE >> 2, max(0, ((cv_hi - b1_hi) * 45) // 100))
    u1 = max(-h0_lo, min(t0_lo, ((-h0_lo + tm) >> 1) + sp))
    u2 = min(tbl.pi_s[0] + h0_lo, max(t1_hi, ((tm + tbl.pi_s[0] + h0_lo) >> 1) - sq))
    if u1 > u2:
        return best
    must(-h0_lo <= u1 <= t0_lo <= t1_hi <= u2 <= tbl.pi_s[0] + h0_lo, "upper arc disjointness violated")
    res = add9(
        add9(
            arc_sum(tbl, a1_hi, -h1_hi, -h0_lo, 0, u1 + h0_lo),
            arc_sum(tbl, cv_hi, t0_lo, t1_hi, t0_lo - u1, u2 - t1_hi),
        ),
        arc_sum(tbl, b1_hi, tbl.pi_s[0] + h0_lo, tbl.pi_s[1] + h1_hi, tbl.pi_s[0] + h0_lo - u2, 0),
    )
    return res if res[0] > best[0] else best


def eval_lower_sector(tbl: CleanArcTable80, a1_hi, b1_hi, h0_lo, h1_hi, cv_hi, t0_lo, t1_hi):
    tm = (t0_lo + t1_hi) >> 1
    while tm < h0_lo:
        t0_lo += tbl.tpi_s[0]
        t1_hi += tbl.tpi_s[1]
        tm = (t0_lo + t1_hi) >> 1
    while tm >= tbl.tpi_s[0] + h0_lo:
        t0_lo -= tbl.tpi_s[1]
        t1_hi -= tbl.tpi_s[0]
        tm = (t0_lo + t1_hi) >> 1
    hl = max(0, tbl.hpi_s[0] - h1_hi)
    best = add9(
        arc_sum(tbl, b1_hi, tbl.pi_s[0] + h0_lo, tbl.pi_s[1] + h1_hi, 0, hl),
        arc_sum(tbl, a1_hi, tbl.tpi_s[0] - h1_hi, tbl.tpi_s[1] - h0_lo, hl, 0),
    )
    low_L = tbl.pi_s[1] + h1_hi
    low_R = tbl.tpi_s[0] - h1_hi
    if t0_lo < low_L or t1_hi > low_R:
        return best
    sq = min(SCALE_ONE >> 2, max(0, ((cv_hi - b1_hi) * 45) // 100))
    sp = min(SCALE_ONE >> 2, max(0, ((cv_hi - a1_hi) * 45) // 100))
    w1 = max(low_L, min(t0_lo, ((low_L + tm) >> 1) + sq))
    w2 = min(low_R, max(t1_hi, ((tm + low_R) >> 1) - sp))
    if w1 > w2:
        return best
    must(low_L <= w1 <= t0_lo <= t1_hi <= w2 <= low_R, "lower arc disjointness violated")
    res = add9(
        add9(
            arc_sum(tbl, b1_hi, tbl.pi_s[0] + h0_lo, tbl.pi_s[1] + h1_hi, 0, w1 - low_L),
            arc_sum(tbl, cv_hi, t0_lo, t1_hi, t0_lo - w1, w2 - t1_hi),
        ),
        arc_sum(tbl, a1_hi, tbl.tpi_s[0] - h1_hi, tbl.tpi_s[1] - h0_lo, low_R - w2, 0),
    )
    return res if res[0] > best[0] else best


def sector_bins_clean(tbl: CleanArcTable80, R, h0, h1, a0, a1, b0, b1, yx, yy, delta0, mode: int, Kb: int, fs: int):
    must(Kb >= 4 and fs >= 1, f"invalid angular discretization K={Kb}, f={fs}")
    ym_lo, ym_hi, ph_lo, ph_hi = center_polar_iv(yx, yy, R)
    R_hi = q_to_s(R)[1]
    h0_lo, h1_hi = q_to_s(h0)[0], q_to_s(h1)[1]
    a0_lo, a1_hi = q_to_s(a0)[0], q_to_s(a1)[1]
    b0_lo, b1_hi = q_to_s(b0)[0], q_to_s(b1)[1]
    d0_hi = q_to_s(delta0)[1]
    t35 = (35 * SCALE_ONE) // 100
    t04 = (4 * SCALE_ONE) // 100
    pi_lo, pi_hi = tbl.pi_s
    out = []
    for k in range(Kb):
        n0, n1 = 2 * k - Kb, 2 * (k + 1) - Kb
        T0_lo = (n0 * pi_hi) // Kb if n0 < 0 else (n0 * pi_lo) // Kb
        T1_hi = cdiv(n1 * pi_lo, Kb) if n1 < 0 else cdiv(n1 * pi_hi, Kb)
        dp = s1_dist_lower(tbl, T0_lo, T1_hi, -h1_hi, -h0_lo)
        mm = b0_lo if dp >= d0_hi else a0_lo
        cm = cmax_upper(tbl, ym_lo, ym_hi, ph_lo, ph_hi, R_hi, T0_lo, T1_hi)
        if cm < mm:
            continue
        dq = s1_dist_lower(tbl, T0_lo, T1_hi, pi_lo + h0_lo, pi_hi + h1_hi)
        sub = fs if (dp < t35 or dq < t35 or cm < mm + t04) else 1
        den = Kb * sub
        for s in range(sub):
            m0 = n0 * sub + 2 * s
            m1 = m0 + 2
            t0_lo = (m0 * pi_hi) // den if m0 < 0 else (m0 * pi_lo) // den
            t1_hi = cdiv(m1 * pi_lo, den) if m1 < 0 else cdiv(m1 * pi_hi, den)
            dp2 = s1_dist_lower(tbl, t0_lo, t1_hi, -h1_hi, -h0_lo)
            mm2 = b0_lo if dp2 >= d0_hi else a0_lo
            cm2 = cmax_upper(tbl, ym_lo, ym_hi, ph_lo, ph_hi, R_hi, t0_lo, t1_hi)
            if cm2 < mm2:
                continue
            if mode == 1:
                out.append(eval_upper_sector(tbl, a1_hi, b1_hi, h0_lo, h1_hi, cm2, t0_lo, t1_hi))
            elif mode == 0:
                out.append(eval_lower_sector(tbl, a1_hi, b1_hi, h0_lo, h1_hi, cm2, t0_lo, t1_hi))
            else:
                out.append((t0_lo, t1_hi, cm2))
    return out


ROOT_KEYS = {
    "schema", "target_L", "R", "r", "M_K", "K", "delta0", "h_top", "b_top",
    "T0", "T1", "T2", "table", "h_cuts", "summary", "trees",
}


def verify_c57b_cleanroom(cert: dict) -> dict:
    exact_keys(cert, ROOT_KEYS, "root")
    must(cert["schema"] == "landau_c57b_exact_rational_tree_v1", "bad schema")

    target_L = parse_q(cert["target_L"], "target_L")
    R = parse_q(cert["R"], "R")
    r = parse_q(cert["r"], "r")
    M_K = parse_i(cert["M_K"], "M_K")
    K = parse_q(cert["K"], "K")
    delta0 = parse_q(cert["delta0"], "delta0")
    h_top = parse_q(cert["h_top"], "h_top")
    b_top = parse_q(cert["b_top"], "b_top")
    T0 = parse_q(cert["T0"], "T0")
    T1 = parse_q(cert["T1"], "T1")
    T2 = parse_q(cert["T2"], "T2")

    must(R == 2 * target_L and R > 1, "R != 2*target_L or R <= 1")
    must(0 < delta0 < Fraction(1, 2), "delta0 out of (0, 1/2)")
    must(T0 < T1 < T2, "T0 < T1 < T2 failed")

    # Independent Lemma 1 certification (SymPy + mpmath.iv dps=80)
    l1_info = certify_lemma1_cleanroom(r, M_K, K, T0, T1, T2)

    # Check h_top > pi/2 - delta0/2 strictly in mpmath.iv dps=80
    iv.dps = 80
    must(q_to_iv(h_top).a > (iv.pi / iv.mpf(2) - q_to_iv(delta0) / iv.mpf(2)).b,
         "h_top does not cover pi/2 - delta0/2")
    # Check b_top >= bmax(R, 1, delta0)
    must(q_to_s(b_top)[0] >= bmax_upper(R, Fraction(1, 1), delta0), "b_top < bmax(R, 1, delta0)")

    tcfg = cert["table"]
    exact_keys(tcfg, {"NC", "NT", "NT_NZ", "C_MIN", "DC"}, "table")
    NC = parse_i(tcfg["NC"], "NC")
    NT = parse_i(tcfg["NT"], "NT")
    NT_NZ = parse_i(tcfg["NT_NZ"], "NT_NZ")
    C_MIN = parse_q(tcfg["C_MIN"], "C_MIN")
    DC = parse_q(tcfg["DC"], "DC")
    must(NC > 0 and 0 < NT_NZ <= NT and C_MIN == 1 and DC > 0, "bad table config")

    h_cuts = [parse_q(x, f"h_cuts[{i}]") for i, x in enumerate(cert["h_cuts"])]
    must(len(h_cuts) >= 2 and h_cuts[0] == 0 and h_cuts[-1] == h_top, "h_cuts must span [0, h_top]")
    for i in range(len(h_cuts) - 1):
        must(h_cuts[i] < h_cuts[i + 1], f"h_cuts not strictly increasing at {i}")

    trees = cert["trees"]
    must(isinstance(trees, list) and len(trees) == len(h_cuts) - 1, "trees len != slabs")

    tbl = CleanArcTable80(r, K, NC, NT, NT_NZ, C_MIN, DC)
    T0_hi = q_to_s(T0)[1]
    T1_hi = q_to_s(T1)[1]
    T2_hi = q_to_s(T2)[1]

    counts = {"total_nodes": 0, "certified_leaves": 0, "leaves_2pt": 0, "leaves_3pt": 0, "leaves_4pt": 0, "pruned_leaves": 0}
    empty_sector_4pt = 0

    def walk(nd, h0: Fraction, h1: Fraction, a0: Fraction, a1: Fraction, b0: Fraction, b1: Fraction):
        nonlocal empty_sector_4pt
        must(isinstance(nd, dict) and "t" in nd and "bm" in nd, "malformed node")
        must(h0 < h1 and a0 < a1 and b0 < b1, "degenerate box")
        t = nd["t"]
        bm = parse_q(nd["bm"], "node.bm")
        must(q_to_s(bm)[0] >= bmax_upper(R, a0, delta0), "node.bm < bmax(R, a0, delta0)")
        b0e = max(b0, a0)
        b1e = min(b1, bm)
        counts["total_nodes"] += 1

        if t == "prune":
            exact_keys(nd, {"t", "bm"}, "prune")
            must(b0e >= b1e, "illegal prune on nonempty box")
            counts["pruned_leaves"] += 1
            return

        must(b0e < b1e, "non-prune node on empty box")
        if t == "split":
            exact_keys(nd, {"t", "bm", "ax", "m", "L", "R"}, "split")
            ax = nd["ax"]
            mid = parse_q(nd["m"], "split.m")
            if ax == "h":
                must(h0 < mid < h1, "split h out of bounds")
                walk(nd["L"], h0, mid, a0, a1, b0e, b1e)
                walk(nd["R"], mid, h1, a0, a1, b0e, b1e)
            elif ax == "a":
                must(a0 < mid < a1, "split a out of bounds")
                walk(nd["L"], h0, h1, a0, mid, b0e, b1e)
                walk(nd["R"], h0, h1, mid, a1, b0e, b1e)
            elif ax == "b":
                must(b0e < mid < b1e, "split b out of bounds")
                walk(nd["L"], h0, h1, a0, a1, b0e, mid)
                walk(nd["R"], h0, h1, a0, a1, mid, b1e)
            else:
                raise Ref14Error(f"bad split axis {ax!r}")
            return

        h0_lo, h1_hi = q_to_s(h0)[0], q_to_s(h1)[1]
        a1_hi, b1_hi = q_to_s(a1)[1], q_to_s(b1e)[1]

        if t == "2pt":
            exact_keys(nd, {"t", "bm"}, "2pt")
            hl = max(0, tbl.hpi_s[0] - h1_hi)
            hh = tbl.hpi_s[0] + h0_lo
            v = add9(
                arc_sum(tbl, a1_hi, -h1_hi, -h0_lo, hl, hh),
                arc_sum(tbl, b1_hi, tbl.pi_s[0] + h0_lo, tbl.pi_s[1] + h1_hi, hh, hl),
            )
            must(refutes_fourier(v, T0_hi, T1_hi, T2_hi), "2pt leaf failed refutation")
            counts["certified_leaves"] += 1
            counts["leaves_2pt"] += 1
            return

        if t == "3pt":
            exact_keys(nd, {"t", "bm", "y", "K", "f"}, "3pt")
            must(isinstance(nd["y"], list) and len(nd["y"]) == 2, "bad 3pt y")
            yx, yy = parse_q(nd["y"][0], "y[0]"), parse_q(nd["y"][1], "y[1]")
            Kb, fs = parse_i(nd["K"], "K"), parse_i(nd["f"], "f")
            hl = max(0, tbl.hpi_s[0] - h1_hi)
            hh = tbl.hpi_s[0] + h0_lo
            up2 = add9(arc_sum(tbl, a1_hi, -h1_hi, -h0_lo, 0, hh),
                       arc_sum(tbl, b1_hi, tbl.pi_s[0] + h0_lo, tbl.pi_s[1] + h1_hi, hh, 0))
            lo2 = add9(arc_sum(tbl, b1_hi, tbl.pi_s[0] + h0_lo, tbl.pi_s[1] + h1_hi, 0, hl),
                       arc_sum(tbl, a1_hi, tbl.tpi_s[0] - h1_hi, tbl.tpi_s[1] - h0_lo, hl, 0))
            bins = sector_bins_clean(tbl, R, h0, h1, a0, a1, b0e, b1e, yx, yy, delta0, 2, Kb, fs)
            for t0_lo, t1_hi, cm2 in bins:
                vu = add9(eval_upper_sector(tbl, a1_hi, b1_hi, h0_lo, h1_hi, cm2, t0_lo, t1_hi), lo2)
                if refutes_fourier(vu, T0_hi, T1_hi, T2_hi):
                    continue
                vl = add9(up2, eval_lower_sector(tbl, a1_hi, b1_hi, h0_lo, h1_hi, cm2, t0_lo, t1_hi))
                must(refutes_fourier(vl, T0_hi, T1_hi, T2_hi), "3pt leaf failed refutation")
            counts["certified_leaves"] += 1
            counts["leaves_3pt"] += 1
            return

        if t == "4pt":
            exact_keys(nd, {"t", "bm", "yp", "ym", "K", "f"}, "4pt")
            must(isinstance(nd["yp"], list) and len(nd["yp"]) == 2, "bad 4pt yp")
            must(isinstance(nd["ym"], list) and len(nd["ym"]) == 2, "bad 4pt ym")
            ypx, ypy = parse_q(nd["yp"][0], "yp[0]"), parse_q(nd["yp"][1], "yp[1]")
            ymx, ymy = parse_q(nd["ym"][0], "ym[0]"), parse_q(nd["ym"][1], "ym[1]")
            Kb, fs = parse_i(nd["K"], "K"), parse_i(nd["f"], "f")
            vp = sector_bins_clean(tbl, R, h0, h1, a0, a1, b0e, b1e, ypx, ypy, delta0, 1, Kb, fs)
            vm = sector_bins_clean(tbl, R, h0, h1, a0, a1, b0e, b1e, ymx, ymy, delta0, 0, Kb, fs)
            if not vp or not vm:
                empty_sector_4pt += 1
            else:
                vm.sort(key=lambda z: z[0])
                min_m0 = vm[0][0]
                for u in vp:
                    if u[0] + min_m0 > T0_hi:
                        continue
                    for w in vm:
                        s0 = u[0] + w[0]
                        if s0 > T0_hi:
                            break
                        must(refutes_fourier(add9(u, w), T0_hi, T1_hi, T2_hi), "4pt pair failed refutation")
            counts["certified_leaves"] += 1
            counts["leaves_4pt"] += 1
            return

        raise Ref14Error(f"unknown node type {t!r}")

    for i in range(len(trees)):
        walk(trees[i], h_cuts[i], h_cuts[i + 1], Fraction(1, 1), R, Fraction(1, 1), b_top)

    sm = cert["summary"]
    exact_keys(sm, {"total_nodes", "certified_leaves", "leaves_2pt", "leaves_3pt", "leaves_4pt", "pruned_leaves"}, "summary")
    for k, v in counts.items():
        must(parse_i(sm[k], f"summary.{k}") == v, f"summary.{k} mismatch")

    return {
        "engine": "Ref14_CleanRoom_Engine3_C57b_SymPy_mpmath_iv_2p80",
        "status": "CERTIFIED_PASS",
        "target_L": f"{target_L.numerator}/{target_L.denominator}",
        "R": f"{R.numerator}/{R.denominator}",
        "M_K": M_K,
        "r": f"{r.numerator}/{r.denominator}",
        "K": f"{K.numerator}/{K.denominator}",
        "lemma1": l1_info,
        "slabs_verified": len(trees),
        "rows_computed": len(tbl.rows),
        "empty_sector_4pt_leaves": empty_sector_4pt,
        "summary": counts,
    }


def main() -> None:
    t0 = time.monotonic_ns()
    here = Path(__file__).resolve().parent
    cert_path = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else (here.parent / "c57b_lb" / "c57b_lb_cert.json")
    raw = cert_path.read_bytes()
    cert = json.loads(raw.decode("utf-8"), parse_float=reject_float)
    res = verify_c57b_cleanroom(cert)
    res["cert_sha256"] = hashlib.sha256(raw).hexdigest()
    res["elapsed_ms"] = (time.monotonic_ns() - t0) // 1_000_000
    print(json.dumps(res, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
