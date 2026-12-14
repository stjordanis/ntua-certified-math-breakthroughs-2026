#!/usr/bin/env python3
r"""
Engine 1 (FLINT Arb 0.9.0, 120-dps point/convexity + 40-dps branch-and-bound)
independent verifier for C_6a >= 0.38288525996679779655820455520290980187032023097207.

Verifies ALL components of [CS2026] Theorem 1.2 (Lemmas 6.1, 6.2 & Propositions A.4-A.6):
  1. Exact parameter & SOTA improvement checks (m0 = 1 - c_lb, alpha0 >= 1/(2m0), alpha0 + beta0 = 1, 0 < tau0 < 1).
  2. Lemma 6.1 / Prop A.4: g_{ell0}(45/64) > 1/2 and P_{tau0}(x, y) > 0 on ALL of [0, 45/64]^2.
  3. Prop A.5: Global 1D inequalities W0(v) >= (8/5) G(v) and G(16v) >= (178/25) G(v) on
     [10^-3, 8] (rigorous interval cover) + analytic bounds on (0, 10^-3] & [8, inf) + all 3 scalar margins.
  4. Prop A.6: Strict convexity (H_tt > 0, det H > 0) on B = [tc - h, tc + h] x [0, h]
     and exact strong-convexity global lower bound F0(tc, tc) - Ft(tc, tc)^2 / (2 lambda_min) > 0.
  5. Compact complement: F0(t(1-xi), t(1+xi)) > 0 on ALL of ([2^-11, 17] x [0, 15/17]) \ (Cases 1-3 U B).
  6. 4/4 adversarial negative controls rejected.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import time
from fractions import Fraction
from pathlib import Path
import flint

REPO_ROOT = Path(__file__).resolve().parents[4]
DEFAULT_CERT_PATH = REPO_ROOT / "outputs" / "wave15_20261214" / "teorth_breaker_h" / "certificates" / "c6a_lb_wr_cert.json"
DEFAULT_OUT_PATH = Path(__file__).resolve().parent.parent / "logs" / "c6a_engine1_flint_v1_1_receipt.json"


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def f2a(f: Fraction) -> flint.arb:
    return flint.arb(flint.fmpz(f.numerator)) / flint.arb(flint.fmpz(f.denominator))


def G0(u: flint.arb) -> flint.arb:
    e = (-u).exp()
    return u - (u.exp() - 1) * (1 - e).log()


def G1(u: flint.arb) -> flint.arb:
    e = (-u).exp()
    return -(u.exp()) * (1 - e).log()


def G2(u: flint.arb) -> flint.arb:
    e = (-u).exp()
    return -(u.exp()) * (1 - e).log() - 1 / (1 - e)


def W0_jet(u: flint.arb, tau: flint.arb, order: int):
    z0 = (-u).exp()
    if order == 0:
        g = z0 * z0 * (1 + tau * (1 - z0) * (1 - z0))
        return (2 * u).exp() * (-g * g.log() - (1 - g) * (1 - g).log())
    if order == 1:
        z1 = -z0
        omz = 1 - z0
        omz1 = -z1
        fac = 1 + tau * omz * omz
        fac1 = 2 * tau * omz * omz1
        z2 = z0 * z0
        z2_1 = 2 * z0 * z1
        g = z2 * fac
        g1 = z2_1 * fac + z2 * fac1
        hg = -g * g.log() - (1 - g) * (1 - g).log()
        hg1 = g1 * ((1 - g) / g).log()
        e2u = (2 * u).exp()
        return (e2u * hg, e2u * (2 * hg + hg1))

    def jmul(a, b):
        return (a[0] * b[0], a[1] * b[0] + a[0] * b[1], a[2] * b[0] + 2 * a[1] * b[1] + a[0] * b[2])

    def jadd(a, b):
        return (a[0] + b[0], a[1] + b[1], a[2] + b[2])

    def jsub(a, b):
        return (a[0] - b[0], a[1] - b[1], a[2] - b[2])

    def jsc(a, c):
        return (a[0] * c, a[1] * c, a[2] * c)

    def jlog(a):
        return (a[0].log(), a[1] / a[0], (a[2] * a[0] - a[1] * a[1]) / (a[0] * a[0]))

    z = (z0, -z0, z0)
    one = (flint.arb(1), flint.arb(0), flint.arb(0))
    omz = jsub(one, z)
    g = jmul(jmul(z, z), jadd(one, jsc(jmul(omz, omz), tau)))
    omg = jsub(one, g)
    hg = jsub(jsc(jmul(g, jlog(g)), -1), jmul(omg, jlog(omg)))
    e2u0 = (2 * u).exp()
    return jmul((e2u0, 2 * e2u0, 4 * e2u0), hg)


def F0_hess_td(t: flint.arb, d: flint.arb, m0: flint.arb, alpha0: flint.arb, beta0: flint.arb, tau0: flint.arb):
    s = t - d
    sg = t + d
    g2t = (G0(2 * t), 2 * G1(2 * t), 4 * G2(2 * t))
    gs = (G0(s), G1(s), G2(s))
    gsg = (G0(sg), G1(sg), G2(sg))
    Ws = W0_jet(s, tau0, 2)
    Wsg = W0_jet(sg, tau0, 2)

    def jsqrt(a):
        r0 = a[0].sqrt()
        r1 = a[1] / (2 * r0)
        r2 = (a[2] - 2 * r1 * r1) / (2 * r0)
        return (r0, r1, r2)

    Rs = jsqrt(Ws)
    Rsg = jsqrt(Wsg)
    val = alpha0 * g2t[0] - (gs[0] + gsg[0]) / (2 * m0) + beta0 * Rs[0] * Rsg[0]
    ft = alpha0 * g2t[1] - (gs[1] + gsg[1]) / (2 * m0) + beta0 * (Rs[1] * Rsg[0] + Rs[0] * Rsg[1])
    ftt = alpha0 * g2t[2] - (gs[2] + gsg[2]) / (2 * m0) + beta0 * (Rs[2] * Rsg[0] + 2 * Rs[1] * Rsg[1] + Rs[0] * Rsg[2])
    fdd = -(gs[2] + gsg[2]) / (2 * m0) + beta0 * (Rs[2] * Rsg[0] - 2 * Rs[1] * Rsg[1] + Rs[0] * Rsg[2])
    ftd = -(-gs[2] + gsg[2]) / (2 * m0) + beta0 * (-Rs[2] * Rsg[0] + Rs[0] * Rsg[2])
    return val, ft, ftt, ftd, fdd


def verify_case(
    c_lb_f: Fraction,
    ell0_f: Fraction,
    alpha0_f: Fraction,
    beta0_f: Fraction,
    tc_f: Fraction,
    h_f: Fraction,
    full_comp: bool = True,
) -> dict:
    m0_f = 1 - c_lb_f
    tau0_f = ell0_f * ell0_f

    checks = {
        "tau0_in_0_1": Fraction(0) < tau0_f < Fraction(1),
        "alpha0_in_0_1": Fraction(0) < alpha0_f < Fraction(1),
        "beta0_in_0_1": Fraction(0) < beta0_f < Fraction(1),
        "alpha_plus_beta_eq_1": alpha0_f + beta0_f == Fraction(1),
        "alpha0_ge_half_over_m0": alpha0_f >= Fraction(1, 2) / m0_f,
    }
    if not all(checks.values()):
        return {"ok": False, "checks": checks, "reason": "Basic parameter domain failed"}

    # Step 1: High-precision (120 dps) point check at (tc, 0) + scalar margins + g(45/64) > 1/2
    flint.ctx.dps = 120
    m0 = f2a(m0_f)
    alpha0 = f2a(alpha0_f)
    beta0 = f2a(beta0_f)
    tau0 = f2a(tau0_f)
    tc = f2a(tc_f)
    h = f2a(h_f)

    x45 = flint.arb(45) / 64
    g45 = x45 * x45 * (1 + tau0 * (1 - x45) * (1 - x45))
    checks["g_45_64_gt_half"] = bool((g45 - flint.arb(1) / 2) > 0)

    c1_margin = (flint.arb(8) * beta0 / 5) * (flint.arb(178) / 25).sqrt() - 1 / (2 * m0)
    c2_margin = beta0 * W0_jet(flint.arb(2), tau0, 0) - 1 / (2 * m0)
    c3_margin = 8 * beta0 * flint.arb(2).log() - 1 / (2 * m0)
    checks["prop_A5_case1_margin_gt_0"] = bool(c1_margin > 0)
    checks["prop_A5_case2_margin_gt_0"] = bool(c2_margin > 0)
    checks["prop_A5_case3_margin_gt_0"] = bool(c3_margin > 0)

    val_tc, ft_tc, ftt_tc, _, _ = F0_hess_td(tc, flint.arb(0), m0, alpha0, beta0, tau0)
    checks["F0_tc_tc_gt_0"] = bool(val_tc > 0)
    if not all(checks.values()):
        return {
            "ok": False,
            "checks": checks,
            "F0_tc_tc": val_tc.str(18),
            "Ft_tc_tc": ft_tc.str(15),
            "reason": "Point or scalar check failed",
        }

    # Step 2: 40-dps interval covers for Prop A.4, Prop A.5 [1e-3, 8], Prop A.6 (B), and complement
    flint.ctx.dps = 40
    m0_40 = f2a(m0_f)
    alpha0_40 = f2a(alpha0_f)
    beta0_40 = f2a(beta0_f)
    tau0_40 = f2a(tau0_f)
    tc_40 = f2a(tc_f)
    h_40 = f2a(h_f)

    # 2a. Prop A.4: P(x, y) = W*(1+tau(1-2x)(1-y))*(1+tau(1-x)(1-2y)) - tau*(1 - x*y*W) > 0 on [0, 45/64]^2
    pA4_stack = [(flint.arb(0), flint.arb(45) / 64, flint.arb(0), flint.arb(45) / 64)]
    pA4_cells = 0
    pA4_min = flint.arb("1e9")
    while pA4_stack:
        xL, xR, yL, yR = pA4_stack.pop()
        xb = (xL + xR) / 2 + flint.arb(0, (xR - xL) / 2)
        yb = (yL + yR) / 2 + flint.arb(0, (yR - yL) / 2)
        W = 1 + tau0_40 * (1 - xb) * (1 - yb)
        P = W * (1 + tau0_40 * (1 - 2 * xb) * (1 - yb)) * (1 + tau0_40 * (1 - xb) * (1 - 2 * yb)) - tau0_40 * (1 - xb * yb * W)
        if bool(P > 0):
            pA4_cells += 1
            if float(P.lower()) < float(pA4_min.lower()):
                pA4_min = flint.arb(P.lower())
        else:
            if float((xR - xL).upper()) >= float((yR - yL).upper()):
                xm = (xL + xR) / 2
                pA4_stack.append((xL, xm, yL, yR))
                pA4_stack.append((xm, xR, yL, yR))
            else:
                ym = (yL + yR) / 2
                pA4_stack.append((xL, xR, yL, ym))
                pA4_stack.append((xL, xR, ym, yR))
    checks["prop_A4_certified"] = pA4_cells > 0 and bool(pA4_min > 0)

    # 2b. Prop A.5 1D interval covers on [1/1000, 8]: W0(v) > (8/5)G(v) and G(16v) > (178/25)G(v)
    # Using strict monotonicity of W0 and G: on [vL, vR], W0(v) - (8/5)G(v) >= W0(vL) - (8/5)G(vR)!
    def cover_1d(fn_lb, lo: flint.arb, hi: flint.arb):
        st = [(lo, hi)]
        cnt = 0
        mn = flint.arb("1e9")
        while st:
            a, b = st.pop()
            v = fn_lb(a, b)
            if bool(v > 0):
                cnt += 1
                if float(v.lower()) < float(mn.lower()):
                    mn = flint.arb(v.lower())
            else:
                m = (a + b) / 2
                st.append((a, m))
                st.append((m, b))
        return cnt, mn

    w_cells, w_min = cover_1d(
        lambda a, b: W0_jet(a, tau0_40, 0) - (flint.arb(8) / 5) * G0(b),
        flint.arb(1) / 1000,
        flint.arb(8),
    )
    g16_cells, g16_min = cover_1d(
        lambda a, b: G0(16 * a) - (flint.arb(178) / 25) * G0(b),
        flint.arb(1) / 1000,
        flint.arb(8),
    )
    # Also verify analytic tail constants at v = 1/1000 and v = 8
    # Small v <= 10^-3: W0(v)/G(v) >= 2*(L - ln2 + 1 - 2e-3) / (1 + 1.001*(L + 0.001)) with L = ln(1000)
    L0 = flint.arb(1000).log()
    small_W_ratio = 2 * (L0 - flint.arb(2).log() + flint.arb(998) / 1000) / (1 + (flint.arb(1001) / 1000) * (L0 + flint.arb(1) / 1000))
    small_G16_ratio = 16 * (1 - flint.arb(16).log() + L0) / (1 + (flint.arb(1001) / 1000) * (L0 + flint.arb(1) / 1000))
    # Large v >= 8: W0(v) >= (1 + tau0*(1 - e^-8)^2)*(16 - ln(1+tau0) + 1 - 2*e^-16) vs (8/5)*(8 + 1)
    # Wait: linear slope in v for v >= 8: slope_W = 2*(1 + tau0*(1-e^-8)^2) > 8/5, and value at v=8 > (8/5)*9
    c_tail = 1 + tau0_40 * (1 - flint.arb(-8).exp()) ** 2
    large_W_slope = 2 * c_tail - flint.arb(8) / 5
    large_W_at8 = c_tail * (16 - (1 + tau0_40).log() + 1 - 2 * flint.arb(-16).exp()) - (flint.arb(8) / 5) * 9
    checks["prop_A5_1d_and_tails"] = (
        bool(w_min > 0)
        and bool(g16_min > 0)
        and bool((small_W_ratio - flint.arb(8) / 5) > 0)
        and bool((small_G16_ratio - flint.arb(178) / 25) > 0)
        and bool(large_W_slope > 0)
        and bool(large_W_at8 > 0)
    )

    # 2c. Prop A.6: Strict convexity on B = [tc - h, tc + h] x [0, h]
    b_stack = [(tc_40 - h_40, tc_40 + h_40, flint.arb(0), h_40)]
    b_cells = 0
    min_ftt = flint.arb("1e9")
    min_det = flint.arb("1e9")
    min_lmin = flint.arb("1e9")
    while b_stack:
        tL, tR, dL, dR = b_stack.pop()
        tb = (tL + tR) / 2 + flint.arb(0, (tR - tL) / 2)
        db = (dL + dR) / 2 + flint.arb(0, (dR - dL) / 2)
        _, _, Htt, Htd, Hdd = F0_hess_td(tb, db, m0_40, alpha0_40, beta0_40, tau0_40)
        det = Htt * Hdd - Htd * Htd
        if bool(Htt > 0) and bool(det > 0):
            b_cells += 1
            lmin = det / (Htt + Hdd)
            if float(Htt.lower()) < float(min_ftt.lower()):
                min_ftt = flint.arb(Htt.lower())
            if float(det.lower()) < float(min_det.lower()):
                min_det = flint.arb(det.lower())
            if float(lmin.lower()) < float(min_lmin.lower()):
                min_lmin = flint.arb(lmin.lower())
        else:
            if float((tR - tL).upper()) >= float((dR - dL).upper()):
                tm = (tL + tR) / 2
                b_stack.append((tL, tm, dL, dR))
                b_stack.append((tm, tR, dL, dR))
            else:
                dm = (dL + dR) / 2
                b_stack.append((tL, tR, dL, dm))
                b_stack.append((tL, tR, dm, dR))

    # Global strong-convexity lower bound on ALL of B (evaluated in 120 dps!)
    flint.ctx.dps = 120
    B_global_lb = val_tc - (ft_tc * ft_tc) / (2 * flint.arb(min_lmin.lower()))
    checks["prop_A6_B_strictly_convex"] = b_cells > 0 and bool(min_lmin > 0)
    checks["prop_A6_B_global_lb_gt_0"] = bool(B_global_lb > 0)

    # 2d. Compact complement in (t, xi) centered form
    comp_cells = 0
    comp_pruned = 0
    comp_min = flint.arb("1e9")
    if full_comp and checks["prop_A6_B_global_lb_gt_0"]:
        flint.ctx.dps = 40

        def F0_centered_txi(tL: flint.arb, tR: flint.arb, xL: flint.arb, xR: flint.arb) -> flint.arb:
            tm = (tL + tR) / 2
            xm = (xL + xR) / 2
            dt = (tR - tL) / 2
            dx = (xR - xL) / 2
            tb = tm + flint.arb(0, dt)
            xb = xm + flint.arb(0, dx)
            sm = tm * (1 - xm)
            sgm = tm * (1 + xm)
            vm = (
                alpha0_40 * G0(2 * tm)
                - (G0(sm) + G0(sgm)) / (2 * m0_40)
                + beta0_40 * (W0_jet(sm, tau0_40, 0) * W0_jet(sgm, tau0_40, 0)).sqrt()
            )
            if not bool(vm > 0):
                return vm
            sb = tb * (1 - xb)
            sgb = tb * (1 + xb)
            if not bool(sb > 0):
                return flint.arb(-1)
            g2t_1 = 2 * G1(2 * tb)
            gs_1 = G1(sb)
            gsg_1 = G1(sgb)
            Ws0, Ws1 = W0_jet(sb, tau0_40, 1)
            Wsg0, Wsg1 = W0_jet(sgb, tau0_40, 1)
            Rs0 = Ws0.sqrt()
            Rsg0 = Wsg0.sqrt()
            Rs1 = Ws1 / (2 * Rs0)
            Rsg1 = Wsg1 / (2 * Rsg0)
            dF_ds = -gs_1 / (2 * m0_40) + beta0_40 * Rs1 * Rsg0
            dF_dsg = -gsg_1 / (2 * m0_40) + beta0_40 * Rs0 * Rsg1
            dF_dt = alpha0_40 * g2t_1 + (1 - xb) * dF_ds + (1 + xb) * dF_dsg
            dF_dx = tb * (-dF_ds + dF_dsg)
            return vm - abs(dF_dt) * dt - abs(dF_dx) * dx

        edges = [
            flint.arb(1) / 2048, flint.arb(1) / 1024, flint.arb(1) / 512, flint.arb(1) / 256,
            flint.arb(1) / 128, flint.arb(1) / 64, flint.arb(1) / 32, flint.arb(1) / 16,
            flint.arb(1) / 8, flint.arb(1) / 4, tc_40 - h_40, tc_40 + h_40,
            flint.arb(1), flint.arb(2), flint.arb(4), flint.arb(8), flint.arb(17),
        ]
        xi_max = flint.arb(15) / 17
        stack2 = [(edges[i], edges[i + 1], flint.arb(0), xi_max) for i in range(len(edges) - 1)]
        while stack2:
            tL, tR, xL, xR = stack2.pop()
            if bool(tL * (1 - xR) > 2):
                comp_pruned += 1
                continue
            if bool(tR * (1 + xR) < flint.arb(1) / 1024):
                comp_pruned += 1
                continue
            if bool(tL >= tc_40 - h_40) and bool(tR <= tc_40 + h_40) and bool(tR * xR <= h_40):
                comp_pruned += 1
                continue
            lb = F0_centered_txi(tL, tR, xL, xR)
            if bool(lb > 0):
                comp_cells += 1
                if float(lb.lower()) < float(comp_min.lower()):
                    comp_min = flint.arb(lb.lower())
            else:
                if float(((tR - tL) / tL).upper()) >= float((xR - xL).upper()):
                    tm = (tL + tR) / 2
                    stack2.append((tL, tm, xL, xR))
                    stack2.append((tm, tR, xL, xR))
                else:
                    xm = (xL + xR) / 2
                    stack2.append((tL, tR, xL, xm))
                    stack2.append((tL, tR, xm, xR))
        checks["compact_complement_certified"] = comp_cells > 0 and bool(comp_min > 0)

    return {
        "ok": all(checks.values()),
        "checks": checks,
        "F0_tc_tc": val_tc.str(20),
        "Ft_tc_tc": ft_tc.str(15),
        "B_global_lb": B_global_lb.str(20),
        "B_cells": b_cells,
        "B_min_ftt": min_ftt.str(10),
        "B_min_det": min_det.str(10),
        "B_min_lmin": min_lmin.str(10),
        "prop_A4_cells": pA4_cells,
        "prop_A4_min": pA4_min.str(10),
        "prop_A5_W_cells": w_cells,
        "prop_A5_G16_cells": g16_cells,
        "prop_A5_case1_margin": c1_margin.str(12),
        "prop_A5_case2_margin": c2_margin.str(12),
        "prop_A5_case3_margin": c3_margin.str(12),
        "complement_cells": comp_cells,
        "complement_pruned": comp_pruned,
        "complement_min": comp_min.str(12) if comp_cells > 0 else None,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert", type=Path, default=DEFAULT_CERT_PATH)
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT_PATH)
    args = ap.parse_args()
    cert_path, out_path = args.cert, args.out
    t0 = time.perf_counter()
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    to_f = lambda pair: Fraction(int(pair[0]), int(pair[1]))
    c_lb_f = to_f(cert["c_lb_rational"])
    sota_f = to_f(cert["sota_lb_rational"])
    ell0_f = to_f(cert["ell0_rational"])
    alpha0_f = to_f(cert["alpha0_rational"])
    beta0_f = to_f(cert["beta0_rational"])
    tc_f = to_f(cert["tc_rational"])
    h_f = to_f(cert["convexity_box_halfwidth_rational"])

    _require(c_lb_f > sota_f, "c_lb does not strictly beat [CS2026] SOTA!")

    pos = verify_case(c_lb_f, ell0_f, alpha0_f, beta0_f, tc_f, h_f, full_comp=True)
    _require(pos["ok"], f"Positive check FAILED: {pos}")

    # 4 Adversarial Negative Controls (100% must be rejected!)
    ncs = {}
    # NC1: Supercritical c strictly ABOVE C_* (+2e-50 above c_lb)
    c_nc1 = c_lb_f + Fraction(2, 10 ** 50)
    m_nc1 = 1 - c_nc1
    a_nc1 = Fraction(1, 2) / m_nc1
    nc1 = verify_case(c_nc1, ell0_f, a_nc1, 1 - a_nc1, tc_f, h_f, full_comp=False)
    ncs["NC1_supercritical_c_above_C_star"] = {"rejected": not nc1["ok"], "detail": nc1}

    # NC2: [CS2026]'s old ell_0 = 1409/2000 = 0.7045 cannot certify our 50-digit c_lb!
    nc2 = verify_case(c_lb_f, Fraction(1409, 2000), alpha0_f, beta0_f, tc_f, h_f, full_comp=False)
    ncs["NC2_old_CS2026_ell0_off_peak"] = {"rejected": not nc2["ok"], "detail": nc2}

    # NC3: Invalid tau = 1 (violates 0 < tau < 1 and Lemma 6.1)
    nc3 = verify_case(c_lb_f, Fraction(1, 1), alpha0_f, beta0_f, tc_f, h_f, full_comp=False)
    ncs["NC3_invalid_tau_ge_1"] = {"rejected": not nc3["ok"], "detail": nc3}

    # NC4: Perturbed alpha0 = alpha0 + 1e-10 (with beta = 1 - alpha) breaks F0(tc, tc) > 0
    a_nc4 = alpha0_f + Fraction(1, 10 ** 10)
    nc4 = verify_case(c_lb_f, ell0_f, a_nc4, 1 - a_nc4, tc_f, h_f, full_comp=False)
    ncs["NC4_corrupted_alpha_perturbation"] = {"rejected": not nc4["ok"], "detail": nc4}

    nc_rej = sum(1 for v in ncs.values() if v["rejected"])
    _require(nc_rej == 4, f"Expected 4/4 NCs rejected, got {nc_rej}/4")

    elapsed = round(time.perf_counter() - t0, 3)
    receipt = {
        "constant": "C_6a",
        "engine": "Engine 1: FLINT Arb 0.9.0 (120-dps point + 40-dps Prop A.4/A.5/A.6 + (t,xi) Centered Form)",
        "status": "CERTIFIED_OK",
        "c_lb_decimal": cert["c_lb_decimal"],
        "sota_lb_decimal": cert["sota_lb_decimal"],
        "strict_beat_verified": True,
        "positive_check": pos,
        "negative_controls": ncs,
        "negative_controls_rejected": f"{nc_rej}/4",
        "elapsed_seconds": elapsed,
        "cert_sha256": hashlib.sha256(cert_path.read_bytes()).hexdigest(),
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"[Engine 1 FLINT] C_6a CERTIFIED_OK in {elapsed}s | B_lb={pos['B_global_lb']} | cells=B:{pos['B_cells']}+C:{pos['complement_cells']} | NCs={nc_rej}/4")


if __name__ == "__main__":
    main()
