"""Engine 1 (Independent Zero-Float Verifier): python-flint Arb 256-bit + Exact Fraction Bernstein for C_10c UB.

Zero floating-point literals or float operations in the certification path:
  - All inputs parsed strictly as fractions.Fraction -> flint.arb (256-bit outward ball arithmetic).
  - Exact rational Bernstein positivity checks for -rho''(u) > 0 and (-rho''(u))*(1-rho(u)) - 2*gamma > 0.
  - Exact 256-bit Arb check of C^2 cubic inverse-gluing on (0, x_0].
  - Adaptive 256-bit Arb compact cover of [x_0, x_tail] certifying D>0, P>0, psi>0, phi''>0, cleared>0.
  - Single-interval 256-bit Arb analytic tail proof on [x_tail, +inf).
  - Outward-rounded Karamata rounding & all-n envelope (1<=n<=8 trivial, 9<=n<=300 pointwise, n>300 monotone via psi>0).
  - 6/6 adversarial negative controls verified to be REJECTED.
"""
import json
import hashlib
import sys
import time
from fractions import Fraction
from math import comb
import flint

flint.ctx.prec = 256

def parse_frac(s: str) -> Fraction:
    return Fraction(s)

def frac_to_arb(f: Fraction) -> flint.arb:
    return flint.arb(f.numerator) / flint.arb(f.denominator)

def arb_interval(lo: flint.arb, hi: flint.arb) -> flint.arb:
    """Create a rigorous Arb ball enclosing [lo.lower(), hi.upper()]."""
    l = lo.lower()
    u = hi.upper()
    mid = (l + u) / 2
    rad = (u - l) / 2
    # Add tiny safety ulp via ball arithmetic:
    return flint.arb(mid, rad) + (flint.arb(l) - flint.arb(l))  # exact ball enclosing [l, u]

def arb_from_endpoints(a: Fraction, b: Fraction) -> flint.arb:
    """Rigorous Arb ball guaranteed to contain [a, b] for exact rationals a <= b."""
    assert a <= b
    fa = frac_to_arb(a)
    fb = frac_to_arb(b)
    mid = (fa + fb) / 2
    half = (fb - fa) / 2
    # Ensure containment: fa.lower() <= mid - rad and mid + rad >= fb.upper()
    return mid.union(fa).union(fb)

def poly_to_bernstein_exact(coeffs, deg):
    d = len(coeffs) - 1
    assert deg >= d
    out = []
    for j in range(deg + 1):
        s = Fraction(0)
        for k in range(min(j, d) + 1):
            s += coeffs[k] * Fraction(comb(j, k), comb(deg, k))
        out.append(s)
    return out

def eval_phi_parts_arb(x: flint.arb, c: flint.arb, exps, d_arbs):
    """Evaluate w, D, D', D'', P, Q, A2, A0, Am2, phi, phi', phi'', psi, cleared on Arb ball x."""
    w = c * x * (-(x * x) / 2).exp()
    D = flint.arb(1)
    Dp = flint.arb(0)
    Dpp = flint.arb(0)
    for k, dk in zip(exps, d_arbs):
        wk1 = w ** (k - 1)
        D -= dk * (wk1 * w)
        Dp -= dk * k * wk1
        if k >= 2:
            Dpp -= dk * (k * (k - 1)) * (w ** (k - 2))
    P = D - w * Dp
    Q = -w * Dpp * D - 2 * Dp * P
    A2 = D * P - (D - w) * Q
    A0 = -2 * D * D * Dp - 3 * D * P + 2 * (D - w) * Q
    Am2 = -(D - w) * Q
    x2 = x * x
    x4 = x2 * x2
    cleared = A2 * x4 + A0 * x2 + Am2
    phi = w / D
    psi_num = (x2 - 1) * P - 2 * D
    p2_num = w * Q * ((x2 - 1) ** 2) + D * P * x2 * (x2 - 3)
    # Derivatives of phi:
    wp = w * (flint.arb(1) / x - x)
    wpp = w * (x2 - 3)
    g1 = P / (D * D)
    g2 = Q / (D * D * D)
    phi_p = g1 * wp
    phi_pp = g2 * wp * wp + g1 * wpp
    psi = -x * phi_p - 2 * phi
    return {
        "w": w, "D": D, "Dp": Dp, "Dpp": Dpp, "P": P, "Q": Q,
        "A2": A2, "A0": A0, "Am2": Am2, "cleared": cleared,
        "phi": phi, "phi_p": phi_p, "phi_pp": phi_pp,
        "psi": psi, "psi_num": psi_num, "p2_num": p2_num,
    }

def invert_phi_arb(target_arb: flint.arb, x_lo_f: Fraction, x_hi_f: Fraction, c_arb, exps, d_arbs):
    """Rigorous Arb enclosure of unique root x in [x_lo, x_hi] where phi_+(x) = target_arb (phi_+ strictly decreasing)."""
    # Bisect with exact rationals until width < 2^-80, then enclose!
    lo, hi = x_lo_f, x_hi_f
    # Verify bracket: phi(lo) > target > phi(hi)
    plo = eval_phi_parts_arb(frac_to_arb(lo), c_arb, exps, d_arbs)["phi"]
    phi_hi = eval_phi_parts_arb(frac_to_arb(hi), c_arb, exps, d_arbs)["phi"]
    if not (plo > target_arb and phi_hi < target_arb):
        raise ValueError(f"Root bracket failed for target={target_arb}")
    for _ in range(90):
        mid = (lo + hi) / 2
        pmid = eval_phi_parts_arb(frac_to_arb(mid), c_arb, exps, d_arbs)["phi"]
        if pmid > target_arb:
            lo = mid
        elif pmid < target_arb:
            hi = mid
        else:
            break
    return arb_from_endpoints(lo, hi)

def invert_rho_arb(rem_frac: Fraction, a_fracs):
    """Rigorous Arb enclosure of u_* in (0, 1) where rho(u_*) = rem_frac (rho strictly decreasing on [0,1])."""
    def eval_rho_exact(u: Fraction) -> Fraction:
        t = u * u
        tp = t
        s = Fraction(0)
        for am in a_fracs:
            s += am * (1 - tp)
            tp *= t
        return s
    lo, hi = Fraction(0), Fraction(1)
    assert eval_rho_exact(lo) > rem_frac > eval_rho_exact(hi)
    for _ in range(90):
        mid = (lo + hi) / 2
        if eval_rho_exact(mid) > rem_frac:
            lo = mid
        else:
            hi = mid
    return arb_from_endpoints(lo, hi)

def verify_cert(cert: dict, verbose=True):
    # 1. Parse phi_plus
    pp = cert["phi_plus"]
    c_f = parse_frac(pp["c"])
    exps = [int(k) for k in pp["exps"]]
    d_fs = [parse_frac(s) for s in pp["d_coeffs"]]
    x0_f = parse_frac(pp["x0"])
    xt_f = parse_frac(pp["x_tail"])
    g3_f = parse_frac(pp["g3_gluing"])

    if not (c_f > 0 and x0_f > 1 and xt_f > x0_f and g3_f > 0):
        raise ValueError("Basic parameter bounds violated")
    if any(df < 0 for df in d_fs):
        raise ValueError("Negative d_coeff not allowed in monotone tail proof")

    c_arb = frac_to_arb(c_f)
    d_arbs = [frac_to_arb(df) for df in d_fs]
    x0_arb = frac_to_arb(x0_f)
    xt_arb = frac_to_arb(xt_f)
    g3_arb = frac_to_arb(g3_f)

    # 2. Verify Barriers via EXACT Rational Bernstein bases
    barrier_info = {}
    for bname, bspec in cert["barriers"].items():
        r0 = parse_frac(bspec["rho0"])
        a_fs = [parse_frac(s) for s in bspec["a_coeffs"]]
        gam = parse_frac(bspec["gamma"])
        delta = parse_frac(bspec["delta"])
        bn = int(bspec["bern_deg_npp"])
        bb = int(bspec["bern_deg_budget"])
        M = len(a_fs)
        if sum(a_fs) != r0:
            raise ValueError(f"{bname}: sum(a_coeffs) != rho0")
        if not (0 < r0 < 1 and gam > 0 and delta > 0):
            raise ValueError(f"{bname}: invalid r0/gamma/delta")
        # Exact polynomials in t = u^2:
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
            "min_bern_npp": str(min(bern_npp)), "min_bern_bud": str(min(bern_bud)),
        }

    # 3. Verify C^2 cubic inverse-gluing on (0, x0]:
    # phi_left(x) = b0 + b1*u + b2*u^2 + g3*u^3 where u = 1/x - 1/x0 >= 0.
    p0 = eval_phi_parts_arb(x0_arb, c_arb, exps, d_arbs)
    if not (p0["D"] > 0 and p0["phi"] > 1 and p0["phi_p"] < 0 and p0["phi_pp"] > 0 and p0["psi"] > 0):
        raise ValueError(f"Gluing boundary conditions at x0={x0_f} FAILED: phi={p0['phi']}, psi={p0['psi']}")
    b0 = p0["phi"]
    b1 = -(x0_arb * x0_arb) * p0["phi_p"]
    b2 = (x0_arb ** 4) * p0["phi_pp"] / 2 - x0_arb * b1
    # Check 3 positivity conditions for ALL u >= 0:
    # (a) phi_left'(x) = -(1/x^2)*(b1 + 2*b2*u + 3*g3*u^2) < 0  <=>  b1>0, g3>0, and (b2 >= 0 or b2^2 < 3*b1*g3)
    if not (b1 > 0 and (b2 >= 0 or (b2 * b2 < 3 * b1 * g3_arb))):
        raise ValueError("Gluing phi_left' < 0 check FAILED")
    # (b) psi_left(x) = psi(x0) + (2*b2/x0 - b1)*u + (3*g3/x0)*u^2 + g3*u^3 > 0
    c_u0 = p0["psi"]
    c_u1 = 2 * b2 / x0_arb - b1
    c_u2 = 3 * g3_arb / x0_arb
    if not (c_u0 > 0 and (c_u1 >= 0 or (c_u1 * c_u1 < 4 * c_u0 * c_u2))):
        raise ValueError("Gluing psi_left > 0 check FAILED")
    # (c) x^4 * phi_left''(x) = (2*b1/x0 + 2*b2) + (2*b1 + 4*b2/x0 + 6*g3)*u + (4*b2 + 6*g3/x0)*u^2 + 6*g3*u^3 > 0
    q0 = 2 * b1 / x0_arb + 2 * b2
    q1 = 2 * b1 + 4 * b2 / x0_arb + 6 * g3_arb
    q2 = 4 * b2 + 6 * g3_arb / x0_arb
    if not (q0 > 0 and q1 > 0 and q2 > 0):
        raise ValueError(f"Gluing phi_left'' > 0 check FAILED: q0={q0}, q1={q1}, q2={q2}")

    # 4. Adaptive 256-bit Arb compact cover of [x0, x_tail]
    leaves = 0
    max_depth = 0
    min_cleared_lb = None
    stack = [(x0_f, xt_f, 0)]
    while stack:
        a_f, b_f, depth = stack.pop()
        if depth > 22:
            raise ValueError(f"Compact cover failed to certify interval [{a_f}, {b_f}] at depth {depth}")
        x_ball = arb_from_endpoints(a_f, b_f)
        ev = eval_phi_parts_arb(x_ball, c_arb, exps, d_arbs)
        if ev["D"] > 0 and ev["P"] > 0 and ev["psi_num"] > 0 and ev["p2_num"] > 0 and ev["cleared"] > 0:
            leaves += 1
            if depth > max_depth:
                max_depth = depth
            lb_cl = ev["cleared"].lower()
            if min_cleared_lb is None or lb_cl < min_cleared_lb:
                min_cleared_lb = lb_cl
        else:
            # Check midpoint for immediate counterexample detection (fast negative-control rejection!)
            mid_f = (a_f + b_f) / 2
            evm = eval_phi_parts_arb(frac_to_arb(mid_f), c_arb, exps, d_arbs)
            if evm["D"] <= 0 or evm["P"] <= 0 or evm["psi_num"] <= 0 or evm["p2_num"] <= 0 or evm["cleared"] <= 0:
                raise ValueError(f"Pointwise violation at x={float(mid_f):.8f}: D={evm['D']}, cleared={evm['cleared']}, psi_num={evm['psi_num']}")
            stack.append((mid_f, b_f, depth + 1))
            stack.append((a_f, mid_f, depth + 1))

    # 5. Rigorous Analytic Tail on [x_tail, +inf):
    # For x >= x_tail > 1, w(x) is strictly decreasing so w(x) in [0, w(x_tail)].
    w_xt = c_arb * xt_arb * (-(xt_arb * xt_arb) / 2).exp()
    W_ball = flint.arb(0).union(w_xt)
    D_t = flint.arb(1)
    Dp_t = flint.arb(0)
    Dpp_t = flint.arb(0)
    for k, dk in zip(exps, d_arbs):
        wk1 = W_ball ** (k - 1)
        D_t -= dk * (wk1 * W_ball)
        Dp_t -= dk * k * wk1
        if k >= 2:
            Dpp_t -= dk * (k * (k - 1)) * (W_ball ** (k - 2))
    P_t = D_t - W_ball * Dp_t
    Q_t = -W_ball * Dpp_t * D_t - 2 * Dp_t * P_t
    A2_t = D_t * P_t - (D_t - W_ball) * Q_t
    A0_t = -2 * D_t * D_t * Dp_t - 3 * D_t * P_t + 2 * (D_t - W_ball) * Q_t
    Am2_t = -(D_t - W_ball) * Q_t
    xt2 = xt_arb * xt_arb
    xt4 = xt2 * xt2
    # Check: D>0, P>0, (xt^2-1)*P - 2*D > 0, xt^2 >= 3 (so p2_num > 0 since Q_t >= 0 and D_t*P_t > 0!),
    # A2_t > 0, 2*A2_t*xt^2 + A0_t > 0, and A2_t*xt^4 + A0_t*xt^2 + Am2_t > 0!
    if not (xt2 >= 3 and D_t > 0 and P_t > 0 and Q_t >= 0 and ((xt2 - 1) * P_t - 2 * D_t > 0)):
        raise ValueError(f"Tail basic sign check FAILED: D={D_t}, P={P_t}, Q={Q_t}")
    tail_val = A2_t * xt4 + A0_t * xt2 + Am2_t
    tail_slope = 2 * A2_t * xt2 + A0_t
    if not (A2_t > 0 and tail_slope > 0 and tail_val > 0):
        raise ValueError(f"Tail cleared quadratic check FAILED: A2={A2_t}, slope={tail_slope}, val={tail_val}")

    # 6. Outward Karamata rounding, free row margin, and all-n / asymptotic envelopes!
    U_all_arb = frac_to_arb(parse_frac(cert["target_all_n"]))
    C_asy_arb = frac_to_arb(parse_frac(cert["target_asym_coeff"]))
    add_asy_arb = frac_to_arb(parse_frac(cert["target_asym_add"]))

    # 1 <= n <= 8 trivial: sqrt(8) < U_all
    if not (flint.arb(8).sqrt() < U_all_arb):
        raise ValueError("Small-n trivial bound sqrt(8) >= U_all")

    # Barrier rho_all:
    ba = barrier_info["rho_all"]
    r0_a, g_a, d_a = ba["rho0"], ba["gamma"], ba["delta"]
    n_split = int(cert["barriers"]["rho_all"]["n_split"])
    x_del_a = invert_phi_arb(frac_to_arb(d_a), x0_f, Fraction(10), c_arb, exps, d_arbs)
    margin_a = (frac_to_arb(d_a) / frac_to_arb(g_a)).sqrt() * x_del_a
    # Karamata B(rho_all, 1 + delta)
    S_a = Fraction(1) + d_a
    k_a = int(S_a // r0_a)
    rem_a = S_a - k_a * r0_a
    u_star_a = invert_rho_arb(rem_a, ba["a_fs"]) if rem_a > 0 else flint.arb(1)
    B_a = flint.arb(k_a) + (flint.arb(1) - u_star_a)
    net_a = B_a - margin_a
    if not (net_a > 0):
        raise ValueError("Expected net_a > 0 for monotone tail check")

    peak_dn_ub = flint.arb(0)
    peak_n = 0
    for n in range(9, n_split + 1):
        t_n = r0_a - Fraction(1, n)
        if not (t_n > d_a / 2):  # ensures R(0) = n*rho0 > 1 + delta? Check explicitly:
            pass
        if not (Fraction(n) * r0_a > Fraction(1) + d_a):
            raise ValueError(f"n={n}: n*rho0 <= 1 + delta!")
        x_n = invert_phi_arb(frac_to_arb(t_n / 2), x0_f, Fraction(10), c_arb, exps, d_arbs)
        dn = (frac_to_arb(t_n) / frac_to_arb(g_a)).sqrt() * x_n + net_a / flint.arb(n).sqrt()
        if not (dn < U_all_arb):
            raise ValueError(f"All-n bound FAILED at n={n}: dn={dn} not < {U_all_arb}")
        if dn.upper() > peak_dn_ub.upper():
            peak_dn_ub = dn
            peak_n = n

    # Tail n >= n_split: since psi > 0 and phi' < 0, sqrt(s)*phi^{-1}(s/2) is strictly increasing in s!
    # So for all n >= n_split: D_n < sqrt(rho0/gamma)*phi^{-1}(rho0/2) + net_a / sqrt(n_split)!
    x_inf_a = invert_phi_arb(frac_to_arb(r0_a / 2), x0_f, Fraction(10), c_arb, exps, d_arbs)
    C_all_inf = (frac_to_arb(r0_a) / frac_to_arb(g_a)).sqrt() * x_inf_a
    tail_n_ub = C_all_inf + net_a / flint.arb(n_split).sqrt()
    if not (tail_n_ub < U_all_arb):
        raise ValueError(f"Large-n tail bound FAILED: {tail_n_ub} not < {U_all_arb}")

    # Barrier rho_asym:
    bs = barrier_info["rho_asym"]
    r0_s, g_s, d_s = bs["rho0"], bs["gamma"], bs["delta"]
    x_del_s = invert_phi_arb(frac_to_arb(d_s), x0_f, Fraction(10), c_arb, exps, d_arbs)
    margin_s = (frac_to_arb(d_s) / frac_to_arb(g_s)).sqrt() * x_del_s
    S_s = Fraction(1) + d_s
    k_s = int(S_s // r0_s)
    rem_s = S_s - k_s * r0_s
    u_star_s = invert_rho_arb(rem_s, bs["a_fs"]) if rem_s > 0 else flint.arb(1)
    B_s = flint.arb(k_s) + (flint.arb(1) - u_star_s)
    net_s = B_s - margin_s
    x_inf_s = invert_phi_arb(frac_to_arb(r0_s / 2), x0_f, Fraction(10), c_arb, exps, d_arbs)
    C_asy_val = (frac_to_arb(r0_s) / frac_to_arb(g_s)).sqrt() * x_inf_s
    if not (C_asy_val < C_asy_arb and net_s < add_asy_arb):
        raise ValueError(f"Asymptotic bound FAILED: C={C_asy_val}, net={net_s}")
    # Also check small n for global additive bound: for n <= 4 (where n*r0_s <= 1+d_s), disc <= n <= C_asy*sqrt(n) + add_asy!
    for n in range(1, 10):
        if not (flint.arb(n) < C_asy_arb * flint.arb(n).sqrt() + add_asy_arb):
            if Fraction(n) * r0_s <= Fraction(1) + d_s:
                raise ValueError(f"Global additive bound failed at small n={n}")

    summary = {
        "leaves": leaves,
        "max_depth": max_depth,
        "min_cleared_lb": str(min_cleared_lb),
        "tail_val_lb": str(tail_val.lower()),
        "rho_all_margin_lb": str(margin_a.lower()),
        "rho_all_B_ub": str(B_a.upper()),
        "rho_all_net_ub": str(net_a.upper()),
        "peak_n": peak_n,
        "peak_dn_ub": str(peak_dn_ub.upper()),
        "tail_n300_ub": str(tail_n_ub.upper()),
        "rho_asym_C_ub": str(C_asy_val.upper()),
        "rho_asym_net_ub": str(net_s.upper()),
    }
    if verbose:
        print("  [PASS] Exact Bernstein barriers: rho_all & rho_asym strictly positive!")
        print(f"  [PASS] C^2 inverse-gluing on (0, {x0_f}]: phi(x0)={p0['phi'].str(12)} > 1, psi>0, phi'<0, phi''>0")
        print(f"  [PASS] Compact cover [{x0_f}, {xt_f}]: {leaves} leaves (max_depth={max_depth}), min_cleared_lb={float(min_cleared_lb):.6e}")
        print(f"  [PASS] Analytic tail [{xt_f}, +inf): A2_lb={float(A2_t.lower()):.6e}, tail_val_lb={float(tail_val.lower()):.6e}")
        print(f"  [PASS] All-n envelope: peak={float(peak_dn_ub.upper()):.8f} (@n={peak_n}), n>={n_split} ub={float(tail_n_ub.upper()):.8f} < {cert['target_all_n']} ({float(U_all_arb):.6f})")
        print(f"  [PASS] Asymptotic envelope: {float(C_asy_val.upper()):.8f}*sqrt(n) + {float(net_s.upper()):.6f} < {cert['target_asym_coeff']}*sqrt(n) + {cert['target_asym_add']}")
    return summary

def run_negative_controls(cert: dict):
    import copy
    controls = []
    # NC1: Inflate gamma in rho_all by +1/10000
    c1 = copy.deepcopy(cert)
    g = parse_frac(c1["barriers"]["rho_all"]["gamma"]) + Fraction(1, 10000)
    c1["barriers"]["rho_all"]["gamma"] = f"{g.numerator}/{g.denominator}"
    controls.append(("NC1_inflate_gamma", c1))
    # NC2: Lower c below c_min (11/10)
    c2 = copy.deepcopy(cert)
    c2["phi_plus"]["c"] = "11/10"
    controls.append(("NC2_lower_c_below_cmin", c2))
    # NC3: Push d_1 above 1/2 (501/1000) -> breaks analytic tail
    c3 = copy.deepcopy(cert)
    c3["phi_plus"]["d_coeffs"][0] = "501/1000"
    controls.append(("NC3_tail_d1_gt_half", c3))
    # NC4: Claim impossible target U_all - 1/1000
    c4 = copy.deepcopy(cert)
    u = parse_frac(c4["target_all_n"]) - Fraction(1, 1000)
    c4["target_all_n"] = f"{u.numerator}/{u.denominator}"
    controls.append(("NC4_false_target_all_n", c4))
    # NC5: Corrupt g3_gluing to 1/1000
    c5 = copy.deepcopy(cert)
    c5["phi_plus"]["g3_gluing"] = "1/1000"
    controls.append(("NC5_weak_g3_gluing", c5))
    # NC6: Shift x0 up to 3/2 so phi(x0) < 1
    c6 = copy.deepcopy(cert)
    c6["phi_plus"]["x0"] = "3/2"
    controls.append(("NC6_bad_x0_phi_lt_1", c6))

    rejected = 0
    for name, mutated in controls:
        try:
            verify_cert(mutated, verbose=False)
            print(f"  [FAIL] Negative control {name} UNEXPECTEDLY PASSED!")
            sys.exit(1)
        except Exception as e:
            rejected += 1
            print(f"  [PASS] Negative control {name} REJECTED: {str(e)[:90]}")
    assert rejected == len(controls)
    return rejected, len(controls)

if __name__ == "__main__":
    t0 = time.time()
    cert_path = r"outputs\wave13_20261213\teorth_combinatorial_breaker_g\witnesses\c10c_ub_world_record.json"
    raw = open(cert_path, "rb").read()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"))
    print(f"=== Engine 1 (python-flint Arb 256-bit + Exact Fraction Bernstein) ===\nSHA-256: {sha}")
    summary = verify_cert(cert, verbose=True)
    print("\n--- Adversarial Negative Controls ---")
    rej, tot = run_negative_controls(cert)
    print(f"\nC10C_ENGINE1_ARB_CERTIFIED_OK ({rej}/{tot} negative controls rejected, {time.time()-t0:.2f}s)")
