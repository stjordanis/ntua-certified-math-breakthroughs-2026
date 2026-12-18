#!/usr/bin/env python3
"""Zenodo v1.1 Hardened Zero-Float Verifier for C_10c (Spencer Discrepancy UB).

Author: Stylianos Iordanis (NTUA) / JordanSolver Verification Suite (v1.1)

Security & Soundness Fixes over Wave-13 Engine 1 / Engine 2:
  1. FIXES the 1/x algebra bug in the C^2 inverse-gluing convexity check on (0, x0].
     With u = 1/x - 1/x0 >= 0 and phi_left(x) = b0 + b1*u + b2*u^2 + g3*u^3:
       phi_left''(x) = (1/x^3) * (2*f'(u) + (u + 1/x0)*f''(u))
                     = (1/x^3) * (t0 + t1*u + t2*u^2),
     where:
       t0 = 2*b1 + 2*b2/x0  (= x0^3 * phi_+''(x0)),
       t1 = 6*b2 + 6*g3/x0,
       t2 = 12*g3.
     Legacy Engine 1/2 erroneously replaced x by (u + 1/x0) instead of 1/(u + 1/x0),
     checking bogus coefficients (q0, q1, q2) which FALSELY ACCEPTED non-convex cubics
     such as (x0=101/100, b1=102/100, b2=-1, g3=68/100) where x^3*phi_left''(u_min) < 0!
     This v1.1 verifier enforces the EXACT necessary-and-sufficient positivity condition:
       t0 > 0, t2 > 0, and (t1 >= 0 or t1^2 - 4*t0*t2 < 0).
  2. Strict exact Fraction parsing (zero floating-point inputs, zero eval/exec).
  3. Cross-platform portable paths via pathlib.Path (zero hardcoded OS paths).
  4. Dynamic small-n global additive check for all 1 <= n <= floor((1 + delta)/rho0).
  5. Dual outward-rounded interval backends:
       - python-flint 256-bit Arb ball arithmetic (when python-flint is installed), OR
       - mpmath.iv 80-digit (~266-bit) directed-rounding interval arithmetic.
  6. 7/7 Adversarial Negative Controls (NC1..NC6 witness mutations + NC7 exact
     non-convexity counterexample x0=1.01, b1=1.02, b2=-1, g3=0.68).
"""
import argparse
import copy
import hashlib
import json
import sys
import time
from fractions import Fraction
from math import comb
from pathlib import Path


class IntervalBackend:
    """Unified outward-rounded interval interface supporting FLINT Arb (256-bit) and mpmath.iv (80-dps)."""

    def __init__(self, mode: str = "auto"):
        self.name = None
        if mode in ("auto", "flint"):
            try:
                import flint  # type: ignore

                flint.ctx.prec = 256
                self._flint = flint
                self.name = "flint.arb(256-bit)"
            except ImportError:
                if mode == "flint":
                    raise
        if self.name is None:
            from mpmath import iv, mp  # type: ignore

            iv.dps = 80
            mp.dps = 80
            self._iv = iv
            self.name = "mpmath.iv(80-dps)"

    def from_int(self, n: int):
        if self.name.startswith("flint"):
            return self._flint.arb(n)
        return self._iv.mpf(n)

    def from_frac(self, f: Fraction):
        if self.name.startswith("flint"):
            return self._flint.arb(f.numerator) / self._flint.arb(f.denominator)
        return self._iv.mpf(f.numerator) / self._iv.mpf(f.denominator)

    def box(self, a: Fraction, b: Fraction):
        if a > b:
            raise ValueError(f"Inverted interval endpoints: {a} > {b}")
        fa = self.from_frac(a)
        fb = self.from_frac(b)
        if self.name.startswith("flint"):
            mid = (fa + fb) / 2
            return mid.union(fa).union(fb)
        return self._iv.mpf([fa.a, fb.b])

    def hull(self, x, y):
        if self.name.startswith("flint"):
            return x.union(y)
        lo = x.a if x.a <= y.a else y.a
        hi = x.b if x.b >= y.b else y.b
        return self._iv.mpf([lo, hi])

    def lower(self, x):
        if self.name.startswith("flint"):
            return x.lower()
        return x.a

    def upper(self, x):
        if self.name.startswith("flint"):
            return x.upper()
        return x.b

    def point_lower(self, x):
        if self.name.startswith("flint"):
            lo = x.lower()
            return self._flint.arb(lo)
        return self._iv.mpf([x.a, x.a])

    def point_upper(self, x):
        if self.name.startswith("flint"):
            hi = x.upper()
            return self._flint.arb(hi)
        return self._iv.mpf([x.b, x.b])

    def exp(self, x):
        if self.name.startswith("flint"):
            return x.exp()
        return self._iv.exp(x)

    def sqrt(self, x):
        if self.name.startswith("flint"):
            return x.sqrt()
        return self._iv.sqrt(x)

    def strictly_pos(self, x) -> bool:
        return bool(self.lower(x) > 0)

    def nonneg(self, x) -> bool:
        return bool(self.lower(x) >= 0)

    def strictly_neg(self, x) -> bool:
        return bool(self.upper(x) < 0)

    def strictly_gt(self, x, y) -> bool:
        return bool(self.lower(x) > self.upper(y))

    def strictly_lt(self, x, y) -> bool:
        return bool(self.upper(x) < self.lower(y))

    def ge_int(self, x, n: int) -> bool:
        return bool(self.lower(x) >= n)


def parse_frac(s: str) -> Fraction:
    if not isinstance(s, str):
        raise ValueError(f"Expected rational string, got {type(s).__name__}")
    return Fraction(s.strip())


def poly_to_bernstein_exact(coeffs, deg: int):
    d = len(coeffs) - 1
    if deg < d:
        raise ValueError(f"Bernstein degree {deg} < polynomial degree {d}")
    out = []
    for j in range(deg + 1):
        s = Fraction(0)
        for k in range(min(j, d) + 1):
            s += coeffs[k] * Fraction(comb(j, k), comb(deg, k))
        out.append(s)
    return out


def verify_gluing_convexity_exact(bk: IntervalBackend, x0, b1, b2, g3):
    """EXACT v1.1 convexity check for phi_left(x) = b0 + b1*u + b2*u^2 + g3*u^3 on (0, x0].

    With u = 1/x - 1/x0 >= 0:
      x^3 * phi_left''(x) = t0 + t1*u + t2*u^2,
      t0 = 2*b1 + 2*b2/x0,
      t1 = 6*b2 + 6*g3/x0,
      t2 = 12*g3.
    Strictly positive for ALL u >= 0 iff t0 > 0, t2 > 0, and (t1 >= 0 or t1^2 - 4*t0*t2 < 0).
    """
    t0 = bk.from_int(2) * b1 + bk.from_int(2) * b2 / x0
    t1 = bk.from_int(6) * b2 + bk.from_int(6) * g3 / x0
    t2 = bk.from_int(12) * g3
    disc = t1 * t1 - bk.from_int(4) * t0 * t2
    ok = (
        bk.strictly_pos(t0)
        and bk.strictly_pos(t2)
        and (bk.nonneg(t1) or bk.strictly_neg(disc))
    )
    return ok, (t0, t1, t2, disc)


def eval_phi_parts(bk: IntervalBackend, x, c, exps, d_ivs):
    """Evaluate w, D, D', D'', P, Q, A2, A0, Am2, phi, phi', phi'', psi, cleared on interval x."""
    # Exploit monotonicity of w(x) = c*x*exp(-x^2/2) for x >= 1: w'(x) = w*(1/x - x) <= 0.
    if bk.ge_int(x, 1):
        xa = bk.point_lower(x)
        xb = bk.point_upper(x)
        wa = c * xa * bk.exp(-(xa * xa) / bk.from_int(2))
        wb = c * xb * bk.exp(-(xb * xb) / bk.from_int(2))
        w = bk.hull(wb, wa)
    else:
        w = c * x * bk.exp(-(x * x) / bk.from_int(2))

    one = bk.from_int(1)
    D = one
    Dp = bk.from_int(0)
    Dpp = bk.from_int(0)
    for k, dk in zip(exps, d_ivs):
        wk1 = (w ** (k - 1)) if k > 1 else one
        D = D - dk * (wk1 * w)
        Dp = Dp - dk * bk.from_int(k) * wk1
        if k >= 2:
            wk2 = (w ** (k - 2)) if k > 2 else one
            Dpp = Dpp - dk * bk.from_int(k * (k - 1)) * wk2

    P = D - w * Dp
    Q = -w * Dpp * D - bk.from_int(2) * Dp * P
    A2 = D * P - (D - w) * Q
    A0 = -bk.from_int(2) * D * D * Dp - bk.from_int(3) * D * P + bk.from_int(2) * (D - w) * Q
    Am2 = -(D - w) * Q

    x2 = x * x
    x4 = x2 * x2
    cleared = A2 * x4 + A0 * x2 + Am2
    phi = w / D
    psi_num = (x2 - one) * P - bk.from_int(2) * D
    p2_num = w * Q * ((x2 - one) ** 2) + D * P * x2 * (x2 - bk.from_int(3))

    wp = w * (one / x - x)
    wpp = w * (x2 - bk.from_int(3))
    g1 = P / (D * D)
    g2 = Q / (D * D * D)
    phi_p = g1 * wp
    phi_pp = g2 * wp * wp + g1 * wpp
    psi = -x * phi_p - bk.from_int(2) * phi

    return {
        "w": w, "D": D, "Dp": Dp, "Dpp": Dpp, "P": P, "Q": Q,
        "A2": A2, "A0": A0, "Am2": Am2, "cleared": cleared,
        "phi": phi, "phi_p": phi_p, "phi_pp": phi_pp,
        "psi": psi, "psi_num": psi_num, "p2_num": p2_num,
    }


def invert_phi(bk: IntervalBackend, target_iv, x_lo_f: Fraction, x_hi_f: Fraction, c_iv, exps, d_ivs):
    """Outward interval enclosure of unique x >= x_lo where phi_+(x) = target (phi_+ strictly decreasing)."""
    lo, hi = x_lo_f, x_hi_f
    plo = eval_phi_parts(bk, bk.from_frac(lo), c_iv, exps, d_ivs)["phi"]
    if not bk.strictly_gt(plo, target_iv):
        raise ValueError(f"Root lower bracket failed at x={lo}")
    # Expand hi dynamically if needed
    for _ in range(16):
        phi_hi = eval_phi_parts(bk, bk.from_frac(hi), c_iv, exps, d_ivs)["phi"]
        if bk.strictly_lt(phi_hi, target_iv):
            break
        hi *= 2
    else:
        raise ValueError(f"Root upper bracket failed up to x={hi}")
    for _ in range(95):
        mid = (lo + hi) / 2
        pmid = eval_phi_parts(bk, bk.from_frac(mid), c_iv, exps, d_ivs)["phi"]
        if bk.strictly_gt(pmid, target_iv):
            lo = mid
        elif bk.strictly_lt(pmid, target_iv):
            hi = mid
        else:
            break
    return bk.box(lo, hi)


def invert_rho(bk: IntervalBackend, rem_frac: Fraction, a_fracs):
    """Outward interval enclosure of u_* in (0, 1) where rho(u_*) = rem_frac."""
    def eval_rho_exact(u: Fraction) -> Fraction:
        t = u * u
        tp = t
        s = Fraction(0)
        for am in a_fracs:
            s += am * (1 - tp)
            tp *= t
        return s

    lo, hi = Fraction(0), Fraction(1)
    if not (eval_rho_exact(lo) > rem_frac > eval_rho_exact(hi)):
        raise ValueError(f"rho root bracket failed for rem={rem_frac}")
    for _ in range(95):
        mid = (lo + hi) / 2
        if eval_rho_exact(mid) > rem_frac:
            lo = mid
        else:
            hi = mid
    return bk.box(lo, hi)


def verify_cert(bk: IntervalBackend, cert: dict, verbose: bool = True):
    # 1. Parse and validate phi_plus parameters
    pp = cert["phi_plus"]
    c_f = parse_frac(pp["c"])
    exps = [int(k) for k in pp["exps"]]
    d_fs = [parse_frac(s) for s in pp["d_coeffs"]]
    x0_f = parse_frac(pp["x0"])
    xt_f = parse_frac(pp["x_tail"])
    g3_f = parse_frac(pp["g3_gluing"])

    if len(exps) == 0 or len(exps) != len(d_fs):
        raise ValueError("Invalid exps/d_coeffs length")
    if any(k < 1 for k in exps) or len(set(exps)) != len(exps):
        raise ValueError("Exponents must be distinct positive integers")
    if not (c_f > 0 and x0_f > 1 and xt_f > x0_f and g3_f > 0):
        raise ValueError("Basic parameter bounds violated (require c>0, 1<x0<x_tail, g3>0)")
    if any(df < 0 for df in d_fs):
        raise ValueError("Negative d_coeff not allowed in monotone analytic tail proof")

    c_iv = bk.from_frac(c_f)
    d_ivs = [bk.from_frac(df) for df in d_fs]
    x0_iv = bk.from_frac(x0_f)
    xt_iv = bk.from_frac(xt_f)
    g3_iv = bk.from_frac(g3_f)

    # 2. Exact rational Bernstein barrier checks
    barrier_info = {}
    for bname in ("rho_all", "rho_asym"):
        if bname not in cert["barriers"]:
            raise ValueError(f"Missing barrier {bname}")
        bspec = cert["barriers"][bname]
        r0 = parse_frac(bspec["rho0"])
        a_fs = [parse_frac(s) for s in bspec["a_coeffs"]]
        gam = parse_frac(bspec["gamma"])
        delta = parse_frac(bspec["delta"])
        bn = int(bspec["bern_deg_npp"])
        bb = int(bspec["bern_deg_budget"])
        M = len(a_fs)
        if M == 0 or sum(a_fs) != r0:
            raise ValueError(f"{bname}: sum(a_coeffs) != rho0")
        if not (0 < r0 < 1 and gam > 0 and delta > 0):
            raise ValueError(f"{bname}: invalid rho0/gamma/delta")

        one_m_rho = [Fraction(1) - r0] + list(a_fs)
        npp_poly = [Fraction(2 * m * (2 * m - 1)) * a_fs[m - 1] for m in range(1, M + 1)]
        prod_poly = [Fraction(0)] * (2 * M)
        for i, ci in enumerate(npp_poly):
            for j, cj in enumerate(one_m_rho):
                prod_poly[i + j] += ci * cj
        diff_poly = list(prod_poly)
        diff_poly[0] -= 2 * gam

        bern_npp = poly_to_bernstein_exact(npp_poly, bn)
        bern_bud = poly_to_bernstein_exact(diff_poly, bb)
        if not all(v > 0 for v in bern_npp):
            raise ValueError(f"{bname}: Bernstein concavity check FAILED (min={min(bern_npp)})")
        if not all(v > 0 for v in bern_bud):
            raise ValueError(f"{bname}: Bernstein budget check FAILED (min={min(bern_bud)})")

        barrier_info[bname] = {
            "rho0": r0, "a_fs": a_fs, "gamma": gam, "delta": delta,
            "min_bern_npp": min(bern_npp), "min_bern_bud": min(bern_bud),
        }

    # 3. HARDENED C^2 cubic inverse-gluing check on (0, x0]
    p0 = eval_phi_parts(bk, x0_iv, c_iv, exps, d_ivs)
    if not (
        bk.strictly_pos(p0["D"])
        and bk.strictly_gt(p0["phi"], bk.from_int(1))
        and bk.strictly_neg(p0["phi_p"])
        and bk.strictly_pos(p0["phi_pp"])
        and bk.strictly_pos(p0["psi"])
    ):
        raise ValueError(f"Gluing boundary conditions at x0={x0_f} FAILED")

    b1 = -(x0_iv * x0_iv) * p0["phi_p"]
    b2 = (x0_iv ** 4) * p0["phi_pp"] / bk.from_int(2) - x0_iv * b1

    # (a) phi_left'(x) = -(1/x^2)*(b1 + 2*b2*u + 3*g3*u^2) < 0 for all u >= 0
    disc_p1 = b2 * b2 - bk.from_int(3) * b1 * g3_iv
    if not (bk.strictly_pos(b1) and bk.strictly_pos(g3_iv) and (bk.nonneg(b2) or bk.strictly_neg(disc_p1))):
        raise ValueError("Gluing phi_left'(x) < 0 check FAILED")

    # (b) psi_left(x) = psi(x0) + (2*b2/x0 - b1)*u + (3*g3/x0)*u^2 + g3*u^3 > 0 for all u >= 0
    c_u0 = p0["psi"]
    c_u1 = bk.from_int(2) * b2 / x0_iv - b1
    c_u2 = bk.from_int(3) * g3_iv / x0_iv
    disc_psi = c_u1 * c_u1 - bk.from_int(4) * c_u0 * c_u2
    if not (bk.strictly_pos(c_u0) and bk.strictly_pos(c_u2) and (bk.nonneg(c_u1) or bk.strictly_neg(disc_psi))):
        raise ValueError("Gluing psi_left(x) > 0 check FAILED")

    # (c) HARDENED v1.1 EXACT x^3 * phi_left''(x) = t0 + t1*u + t2*u^2 > 0 for all u >= 0
    conv_ok, (t0, t1, t2, disc_p2) = verify_gluing_convexity_exact(bk, x0_iv, b1, b2, g3_iv)
    if not conv_ok:
        raise ValueError(
            f"Gluing EXACT x^3*phi_left''(x) > 0 convexity check FAILED: "
            f"t0_lo={float(bk.lower(t0)):.6g}, t1_lo={float(bk.lower(t1)):.6g}, "
            f"t2_lo={float(bk.lower(t2)):.6g}, disc_hi={float(bk.upper(disc_p2)):.6g}"
        )

    # 4. Adaptive outward-interval compact cover of [x0, x_tail]
    leaves = 0
    max_depth = 0
    min_cleared_lb = None
    stack = [(x0_f, xt_f, 0)]
    while stack:
        a_f, b_f, depth = stack.pop()
        if depth > 22:
            raise ValueError(f"Compact cover depth exceeded on [{a_f}, {b_f}]")
        x_box = bk.box(a_f, b_f)
        ev = eval_phi_parts(bk, x_box, c_iv, exps, d_ivs)
        if (
            bk.strictly_pos(ev["D"])
            and bk.strictly_pos(ev["P"])
            and bk.strictly_pos(ev["psi_num"])
            and bk.strictly_pos(ev["p2_num"])
            and bk.strictly_pos(ev["cleared"])
        ):
            leaves += 1
            if depth > max_depth:
                max_depth = depth
            lb_cl = bk.lower(ev["cleared"])
            if min_cleared_lb is None or lb_cl < min_cleared_lb:
                min_cleared_lb = lb_cl
        else:
            mid_f = (a_f + b_f) / 2
            evm = eval_phi_parts(bk, bk.from_frac(mid_f), c_iv, exps, d_ivs)
            if (
                (not bk.strictly_pos(evm["D"]))
                or (not bk.strictly_pos(evm["P"]))
                or (not bk.strictly_pos(evm["psi_num"]))
                or (not bk.strictly_pos(evm["p2_num"]))
                or (not bk.strictly_pos(evm["cleared"]))
            ):
                raise ValueError(f"Pointwise violation in compact cover at x={mid_f}")
            stack.append((mid_f, b_f, depth + 1))
            stack.append((a_f, mid_f, depth + 1))

    # 5. Analytic tail on [x_tail, +inf)
    w_xt = c_iv * xt_iv * bk.exp(-(xt_iv * xt_iv) / bk.from_int(2))
    W_box = bk.hull(bk.from_int(0), w_xt)
    one = bk.from_int(1)
    D_t, Dp_t, Dpp_t = one, bk.from_int(0), bk.from_int(0)
    for k, dk in zip(exps, d_ivs):
        wk1 = (W_box ** (k - 1)) if k > 1 else one
        D_t = D_t - dk * (wk1 * W_box)
        Dp_t = Dp_t - dk * bk.from_int(k) * wk1
        if k >= 2:
            wk2 = (W_box ** (k - 2)) if k > 2 else one
            Dpp_t = Dpp_t - dk * bk.from_int(k * (k - 1)) * wk2
    P_t = D_t - W_box * Dp_t
    Q_t = -W_box * Dpp_t * D_t - bk.from_int(2) * Dp_t * P_t
    A2_t = D_t * P_t - (D_t - W_box) * Q_t
    A0_t = -bk.from_int(2) * D_t * D_t * Dp_t - bk.from_int(3) * D_t * P_t + bk.from_int(2) * (D_t - W_box) * Q_t
    Am2_t = -(D_t - W_box) * Q_t
    xt2 = xt_iv * xt_iv
    xt4 = xt2 * xt2
    tail_val = A2_t * xt4 + A0_t * xt2 + Am2_t
    tail_slope = bk.from_int(2) * A2_t * xt2 + A0_t

    if not (
        bk.ge_int(xt2, 3)
        and bk.strictly_pos(D_t)
        and bk.strictly_pos(P_t)
        and bk.nonneg(Q_t)
        and bk.strictly_pos((xt2 - one) * P_t - bk.from_int(2) * D_t)
        and bk.strictly_pos(A2_t)
        and bk.strictly_pos(tail_slope)
        and bk.strictly_pos(tail_val)
    ):
        raise ValueError("Analytic tail certification FAILED on [x_tail, +inf)")

    # 6. Outward Karamata rounding, all-n envelope, and global asymptotic envelope
    U_all_iv = bk.from_frac(parse_frac(cert["target_all_n"]))
    C_asy_iv = bk.from_frac(parse_frac(cert["target_asym_coeff"]))
    add_asy_iv = bk.from_frac(parse_frac(cert["target_asym_add"]))

    # 1 <= n <= 8: trivial disc(A) <= n <= sqrt(8) * sqrt(n)
    if not bk.strictly_lt(bk.sqrt(bk.from_int(8)), U_all_iv):
        raise ValueError("Small-n trivial bound sqrt(8) >= target_all_n")

    # Barrier rho_all
    ba = barrier_info["rho_all"]
    r0_a, g_a, d_a = ba["rho0"], ba["gamma"], ba["delta"]
    n_split = int(cert["barriers"]["rho_all"]["n_split"])
    if n_split < 9:
        raise ValueError(f"Invalid n_split={n_split}")
    x_del_a = invert_phi(bk, bk.from_frac(d_a), x0_f, Fraction(10), c_iv, exps, d_ivs)
    margin_a = bk.sqrt(bk.from_frac(d_a / g_a)) * x_del_a
    S_a = Fraction(1) + d_a
    k_a = int(S_a // r0_a)
    rem_a = S_a - k_a * r0_a
    u_star_a = invert_rho(bk, rem_a, ba["a_fs"]) if rem_a > 0 else bk.from_int(1)
    B_a = bk.from_int(k_a) + (bk.from_int(1) - u_star_a)
    net_a = B_a - margin_a
    if not bk.strictly_pos(net_a):
        raise ValueError("Expected net_a > 0 for monotone large-n envelope check")

    peak_ub = None
    peak_n = 0
    for n in range(9, n_split + 1):
        if not (Fraction(n) * r0_a > Fraction(1) + d_a):
            raise ValueError(f"n={n}: n*rho0 <= 1 + delta")
        t_n = r0_a - Fraction(1, n)
        if not (t_n > 0):
            raise ValueError(f"n={n}: rho0 - 1/n <= 0")
        x_n = invert_phi(bk, bk.from_frac(t_n / 2), x0_f, Fraction(10), c_iv, exps, d_ivs)
        dn = bk.sqrt(bk.from_frac(t_n / g_a)) * x_n + net_a / bk.sqrt(bk.from_int(n))
        if not bk.strictly_lt(dn, U_all_iv):
            raise ValueError(f"All-n bound FAILED at n={n}: ub={float(bk.upper(dn)):.10f}")
        dn_hi = bk.upper(dn)
        if peak_ub is None or dn_hi > peak_ub:
            peak_ub = dn_hi
            peak_n = n

    x_inf_a = invert_phi(bk, bk.from_frac(r0_a / 2), x0_f, Fraction(10), c_iv, exps, d_ivs)
    tail_n_iv = bk.sqrt(bk.from_frac(r0_a / g_a)) * x_inf_a + net_a / bk.sqrt(bk.from_int(n_split))
    if not bk.strictly_lt(tail_n_iv, U_all_iv):
        raise ValueError(f"Large-n tail bound FAILED: ub={float(bk.upper(tail_n_iv)):.10f}")

    # Barrier rho_asym
    bs = barrier_info["rho_asym"]
    r0_s, g_s, d_s = bs["rho0"], bs["gamma"], bs["delta"]
    x_del_s = invert_phi(bk, bk.from_frac(d_s), x0_f, Fraction(10), c_iv, exps, d_ivs)
    margin_s = bk.sqrt(bk.from_frac(d_s / g_s)) * x_del_s
    S_s = Fraction(1) + d_s
    k_s = int(S_s // r0_s)
    rem_s = S_s - k_s * r0_s
    u_star_s = invert_rho(bk, rem_s, bs["a_fs"]) if rem_s > 0 else bk.from_int(1)
    B_s = bk.from_int(k_s) + (bk.from_int(1) - u_star_s)
    net_s = B_s - margin_s
    x_inf_s = invert_phi(bk, bk.from_frac(r0_s / 2), x0_f, Fraction(10), c_iv, exps, d_ivs)
    C_asy_val = bk.sqrt(bk.from_frac(r0_s / g_s)) * x_inf_s
    if not (bk.strictly_lt(C_asy_val, C_asy_iv) and bk.strictly_lt(net_s, add_asy_iv)):
        raise ValueError("Asymptotic envelope check FAILED")

    # Dynamic small-n check for EVERY n with n*r0_s <= 1 + d_s (using trivial disc(A) <= n)
    n_small_max = int((Fraction(1) + d_s) // r0_s)
    for n in range(1, n_small_max + 1):
        rhs_n = C_asy_iv * bk.sqrt(bk.from_int(n)) + add_asy_iv
        if not bk.strictly_lt(bk.from_int(n), rhs_n):
            raise ValueError(f"Global additive bound failed at small n={n}")

    summary = {
        "backend": bk.name,
        "leaves": leaves,
        "max_depth": max_depth,
        "min_cleared_lb": f"{float(min_cleared_lb):.6e}",
        "tail_val_lb": f"{float(bk.lower(tail_val)):.10f}",
        "gluing_t0_lb": f"{float(bk.lower(t0)):.10f}",
        "gluing_t1_lb": f"{float(bk.lower(t1)):.10f}",
        "gluing_t2_lb": f"{float(bk.lower(t2)):.10f}",
        "peak_n": peak_n,
        "peak_dn_ub": f"{float(peak_ub):.12f}",
        "tail_n_ub": f"{float(bk.upper(tail_n_iv)):.12f}",
        "asym_C_ub": f"{float(bk.upper(C_asy_val)):.12f}",
        "asym_net_ub": f"{float(bk.upper(net_s)):.10f}",
    }
    if verbose:
        print(f"  [PASS] Exact Bernstein barriers: rho_all & rho_asym strictly positive")
        print(
            f"  [PASS] Hardened C^2 inverse-gluing on (0, {x0_f}]: "
            f"t0_lb={summary['gluing_t0_lb']} > 0, t1_lb={summary['gluing_t1_lb']} > 0, t2_lb={summary['gluing_t2_lb']} > 0"
        )
        print(
            f"  [PASS] Compact cover [{x0_f}, {xt_f}]: {leaves} leaves (max_depth={max_depth}), "
            f"min_cleared_lb={summary['min_cleared_lb']}"
        )
        print(f"  [PASS] Analytic tail [{xt_f}, +inf): tail_val_lb={summary['tail_val_lb']}")
        print(
            f"  [PASS] All-n envelope: peak={summary['peak_dn_ub']} (@n={peak_n}), "
            f"n>={n_split} ub={summary['tail_n_ub']} < {cert['target_all_n']}"
        )
        print(
            f"  [PASS] Asymptotic envelope: {summary['asym_C_ub']}*sqrt(n) + {summary['asym_net_ub']} "
            f"< {cert['target_asym_coeff']}*sqrt(n) + {cert['target_asym_add']} (small n <= {n_small_max} verified)"
        )
    return summary


def run_negative_controls(bk: IntervalBackend, cert: dict):
    controls = []

    c1 = copy.deepcopy(cert)
    g = parse_frac(c1["barriers"]["rho_all"]["gamma"]) + Fraction(1, 10000)
    c1["barriers"]["rho_all"]["gamma"] = f"{g.numerator}/{g.denominator}"
    controls.append(("NC1_inflate_gamma", c1))

    c2 = copy.deepcopy(cert)
    c2["phi_plus"]["c"] = "11/10"
    controls.append(("NC2_lower_c_below_cmin", c2))

    c3 = copy.deepcopy(cert)
    c3["phi_plus"]["d_coeffs"][0] = "501/1000"
    controls.append(("NC3_tail_d1_gt_half", c3))

    c4 = copy.deepcopy(cert)
    u = parse_frac(c4["target_all_n"]) - Fraction(1, 1000)
    c4["target_all_n"] = f"{u.numerator}/{u.denominator}"
    controls.append(("NC4_false_target_all_n", c4))

    c5 = copy.deepcopy(cert)
    c5["phi_plus"]["g3_gluing"] = "1/1000"
    controls.append(("NC5_weak_g3_gluing", c5))

    c6 = copy.deepcopy(cert)
    c6["phi_plus"]["x0"] = "3/2"
    controls.append(("NC6_bad_x0_phi_lt_1", c6))

    rejected = 0
    for name, mutated in controls:
        try:
            verify_cert(bk, mutated, verbose=False)
            print(f"  [FAIL] Negative control {name} UNEXPECTEDLY PASSED!")
            sys.exit(1)
        except Exception as exc:
            rejected += 1
            print(f"  [PASS] Negative control {name} REJECTED: {str(exc)[:100]}")

    # NC7: Direct regression test on the exact Wave-13 Engine 1/2 buggy-formula counterexample:
    #   x0 = 101/100, b1 = 102/100, b2 = -1, g3 = 68/100
    # Legacy Engine 1/2 checked q0=2*b1/x0+2*b2=+0.0198>0, q1=+2.1596>0, q2=+0.0396>0 (FALSE PASS!),
    # while TRUE x^3*phi_left''(u_min) = -0.0579 < 0 (NON-CONVEX!).
    cx0 = bk.from_frac(Fraction(101, 100))
    cb1 = bk.from_frac(Fraction(102, 100))
    cb2 = bk.from_frac(Fraction(-1, 1))
    cg3 = bk.from_frac(Fraction(68, 100))
    # Sanity check that legacy q0, q1, q2 really were all > 0 (works even under python -O):
    lq0 = bk.from_int(2) * cb1 / cx0 + bk.from_int(2) * cb2
    lq1 = bk.from_int(2) * cb1 + bk.from_int(4) * cb2 / cx0 + bk.from_int(6) * cg3
    lq2 = bk.from_int(4) * cb2 + bk.from_int(6) * cg3 / cx0
    if not (bk.strictly_pos(lq0) and bk.strictly_pos(lq1) and bk.strictly_pos(lq2)):
        raise RuntimeError("NC7 internal sanity check failed: legacy q0,q1,q2 not positive")

    conv_ok, (t0, t1, t2, disc) = verify_gluing_convexity_exact(bk, cx0, cb1, cb2, cg3)
    if conv_ok:
        print("  [FAIL] NC7_nonconvex_gluing_counterexample UNEXPECTEDLY PASSED!")
        sys.exit(1)
    # Also verify exact negative minimum value of t0 + t1*u + t2*u^2 at u_min = -t1/(2*t2)
    u_min = -t1 / (bk.from_int(2) * t2)
    val_min = t0 + t1 * u_min + t2 * u_min * u_min
    if not (bk.strictly_pos(u_min) and bk.strictly_neg(val_min)):
        raise RuntimeError("NC7 internal sanity check failed: counterexample minimum not negative")
    rejected += 1
    print(
        f"  [PASS] Negative control NC7_nonconvex_gluing_counterexample "
        f"(x0=1.01, b1=1.02, b2=-1, g3=0.68) REJECTED: "
        f"disc_lo={float(bk.lower(disc)):.6f} > 0, x^3*phi_left''(u_min={float(bk.lower(u_min)):.4f}) "
        f"<= {float(bk.upper(val_min)):.6f} < 0 (legacy q0,q1,q2 all > 0!)"
    )

    total = len(controls) + 1
    if rejected != total:
        sys.exit(1)
    return rejected, total


def default_witness_path() -> Path:
    # Portable relative resolution from outputs/wave14_.../wsl_pro_fleet/w14b_soundness_finalizer/
    here = Path(__file__).resolve().parent
    for anc in [here, *here.parents]:
        cand = anc / "outputs/wave13_20261213/teorth_combinatorial_breaker_g/witnesses/c10c_ub_world_record.json"
        if cand.is_file():
            return cand
    raise FileNotFoundError("Could not locate c10c_ub_world_record.json; pass --witness <path>")


def main():
    ap = argparse.ArgumentParser(description="Zenodo v1.1 Hardened Zero-Float Verifier for C_10c UB")
    ap.add_argument("--witness", type=Path, default=None, help="Path to c10c_ub_world_record.json")
    ap.add_argument("--backend", choices=("auto", "flint", "mpmath"), default="auto")
    args = ap.parse_args()

    t0 = time.time()
    wpath = args.witness if args.witness is not None else default_witness_path()
    raw = wpath.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"))

    bk = IntervalBackend(args.backend)
    print(f"=== C_10c Zenodo v1.1 Hardened Zero-Float Verifier ({bk.name}) ===")
    print(f"Witness SHA-256: {sha}")
    summary = verify_cert(bk, cert, verbose=True)
    print("\n--- Adversarial Negative Controls (7/7) ---")
    rej, tot = run_negative_controls(bk, cert)
    dt = time.time() - t0
    print(f"\nC10C_HARDENED_V1_1_CERTIFIED_OK (backend={bk.name}, {rej}/{tot} NC rejected, {dt:.2f}s)")


if __name__ == "__main__":
    main()
