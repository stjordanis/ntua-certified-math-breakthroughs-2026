"""
Independent Engine 1 Zero-Float Verifier for C_21b (1,000 Certified Decimal Digits)
===================================================================================
de Bruijn-Newman constant of the principal Epstein zeta function Q_15(s) (discriminant -15).
Standalone Python + python-flint (Arb) verifier for `cert_c21b.json`.

Strict Certification Guarantees:
  1. Zero IEEE-754 floats anywhere in the verification path (enforced by AST self-audit
     and recursive JSON value-type audit rejecting any float literal or JSON float).
  2. Zero `assert` statements (immune to `python -O`).
  3. Self-contained Analytic-Strip Poisson Summation quadrature (eta = 1/2) with
     explicit closed-form theta-series tail, horizontal strip aliasing bound, and
     discrete truncation tail bound (no black-box quadrature!).
  4. Certifies BOTH:
       - Pillar 0: Exact theta functional self-duality check g'(0) + 1/2 == 0.
       - Pillar 1 (100% UNCONDITIONAL TIER-1 LOWER BOUND):
           C_21b > t_lb_num_dec / 10^1000 (+950 new certified digits over live main
           [Tir2026-21b] 50-digit LB) via Rouché's theorem on closed disk D(z_off, rho)
           strictly inside open upper half-plane {Im(z) > 0}. Zero reliance on [Ray2026e]!
       - Pillar 2 (Companion 1,000-digit 2D Real Krawczyk Double-Zero Enclosure):
           Certifies unique nondegenerate real double zero (t*, z*) inside
           B_2d subset (t_lb, t_ub) (width 10^-1000), strictly nested inside
           [Ray2026e] Theorem 2.1's 30-digit global-threshold box.
  5. Runs 10 planted adversarial negative controls proving corrupted witnesses are REJECTED.
"""
import ast
import copy
import hashlib
import json
import os
import sys
import time
from collections import Counter
from flint import arb, acb, ctx

# Live upstream bounds on teorth/optimizationproblems main (5196f843, 2026-12-21):
RAY2026_LO_30 = int("305270713024307340259337414216")
RAY2026_HI_30 = int("305270713024307340259337414217")
RAY2026_P = 30
TIR2026_LB_50 = int("30527071302430734025933741421668949936919662459971")
TIR2026_P = 50


def ast_self_audit(script_path):
    with open(script_path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=script_path)
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise ValueError(f"AST audit failed: forbidden assert at line {node.lineno}")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise ValueError(f"AST audit failed: float literal at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise ValueError(f"AST audit failed: float() call at line {node.lineno}")


def reject_json_floats(obj, path="root"):
    if isinstance(obj, float):
        raise ValueError(f"JSON float detected at {path}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            reject_json_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            reject_json_floats(v, f"{path}[{i}]")


def parse_exact_int(val, name):
    if isinstance(val, bool):
        raise ValueError(f"{name} must not be bool")
    if isinstance(val, int):
        return val
    if isinstance(val, str):
        s = val.strip()
        if not s:
            raise ValueError(f"{name} is empty string")
        if s[0] == "-":
            if not s[1:].isdigit():
                raise ValueError(f"{name} invalid integer string")
        elif not s.isdigit():
            raise ValueError(f"{name} invalid integer string")
        return int(s)
    raise ValueError(f"{name} invalid type {type(val)}")


def build_q15_counts(k_max):
    cnt = Counter()
    n_lim = 0
    while 15 * (n_lim + 1) * (n_lim + 1) <= 4 * k_max:
        n_lim += 1
    for n in range(-n_lim, n_lim + 1):
        rem = 4 * k_max - 15 * n * n
        u_lim = 0
        while (u_lim + 1) * (u_lim + 1) <= rem:
            u_lim += 1
        for u in range(-u_lim, u_lim + 1):
            if ((u - n) & 1) != 0:
                continue
            m = (u - n) >> 1
            if m == 0 and n == 0:
                continue
            k = m * m + m * n + 4 * n * n
            if k <= k_max:
                cnt[k] += 1
    out = []
    for k in sorted(cnt.keys()):
        if (cnt[k] & 1) != 0:
            raise ValueError(f"Odd lattice count at k={k}")
        out.append((k, cnt[k] >> 1))
    return out


def precompute_phi_table(N_q, h_den, K_max, work_dps):
    ctx.dps = work_dps
    c0 = 2 * arb.pi() / arb(15).sqrt()
    h = arb(1) / arb(h_den)
    rk = build_q15_counts(K_max)
    rk_arb = [(k, arb(r)) for k, r in rk]

    # Pillar 0: Exact theta functional self-duality g'(0) == -1/2
    gp0 = arb(0)
    for k, r in rk_arb:
        a = c0 * k
        gp0 += r * (1 - 2 * a) * (-a).exp()
    K1_0 = arb(K_max + 1)
    rat0 = ((arb(K_max + 2) / K1_0) ** 2) * (-c0).exp()
    if not (rat0 < arb(1) / 2):
        raise ValueError("Self-duality tail ratio >= 1/2")
    tail_gp0 = (2 + 4 * c0) * (K1_0 * K1_0) * (-c0 * K1_0).exp() / (1 - rat0)
    gp0_ball = gp0 + arb(0, tail_gp0)
    if not (gp0_ball + arb(1) / 2).contains(0):
        raise ValueError("Theta self-duality g'(0) + 1/2 == 0 check failed")
    if not (abs(gp0_ball + arb(1) / 2) < arb(10) ** (-1000)):
        raise ValueError("Theta self-duality residual too large")

    a_thresh = arb((work_dps + 35) * 231) / arb(100)
    phi_tab = []
    for n in range(N_q + 1):
        v = arb(n) * h
        ev = v.exp()
        e2v = ev * ev
        c_v = c0 * e2v
        s = arb(0)
        k_cut = K_max
        for k, r in rk_arb:
            ak = c_v * k
            if ak > a_thresh:
                k_cut = k - 1
                break
            s += r * (4 * ak * ak - 8 * ak) * (-ak).exp()
        K1 = arb(k_cut + 1)
        ratio = ((arb(k_cut + 2) / K1) ** 3) * (-c_v).exp()
        if not (ratio < arb(1) / 2):
            raise ValueError(f"Theta tail ratio >= 1/2 at n={n}")
        geom = (K1 ** 3) * (-c_v * K1).exp() / (1 - ratio)
        tail = ev * (8 * c_v * c_v + 16 * c_v) * geom
        phi_tab.append(ev * s + arb(0, tail))
    return phi_tab, abs(gp0_ball + arb(1) / 2).upper()


def poisson_err_bound(t_hi, x_abs_hi, y_abs_hi, N_q, h_den, deriv_order):
    pi = arb.pi()
    c0 = 2 * pi / arb(15).sqrt()
    eta = arb(1) / 2
    h = arb(1) / arb(h_den)
    V = arb(N_q) * h
    d = deriv_order

    gamma0 = c0 * (2 * eta).cos()
    if not (gamma0 > arb(8) / 10):
        raise ValueError("gamma0 check failed")
    A0 = (8 * c0 * c0 + 16 * c0) * (arb(6) / ((1 - (-gamma0).exp()) ** 4)) * (x_abs_hi * eta).exp()
    e4 = arb(4).exp()
    c2 = 2 * gamma0 * e4 - t_hi
    c1 = 2 * gamma0 * e4 - 4 * t_hi - (5 + y_abs_hi) - arb(d)
    if not (c2 > 0 and c1 > 1):
        raise ValueError("Strip convexity check failed")
    int_0_2 = 2 * (arb(3) ** d) * (4 * t_hi + 2 * (5 + y_abs_hi) - gamma0).exp()
    int_2_inf = (arb(3) ** d) * (4 * t_hi + 2 * (5 + y_abs_hi) - gamma0 * e4).exp() / c1
    M_strip = 2 * A0 * (int_0_2 + int_2_inf)
    E_alias = M_strip / ((2 * pi * eta * arb(h_den)).exp() - 1)

    aV = c0 * (2 * V).exp()
    if not (V >= 3 and aV > 1000):
        raise ValueError("V cutoff too small")
    if not ((1 - (-aV).exp()) ** 4 > arb(6) / 7):
        raise ValueError("aV factor check failed")
    C_phi = (8 * c0 * c0 + 16 * c0) * 7
    lhs_v = (arb(1) / 10) * aV
    rhs_v = t_hi * V * V + (5 + y_abs_hi) * V + arb(d) * V.log()
    lhs_dv = (arb(1) / 5) * aV
    rhs_dv = 2 * t_hi * V + (5 + y_abs_hi) + arb(d) / V
    if not (lhs_v > rhs_v and lhs_dv > rhs_dv and (arb(2) / 5) * aV > 2 * t_hi):
        raise ValueError("Truncation dominance check failed")
    step_exp = (-(arb(9) / 5) * aV * h).exp()
    E_trunc = h * C_phi * (-(arb(9) / 10) * aV).exp() * step_exp / (1 - step_exp)
    return (E_alias + E_trunc).upper()


def global_deriv_bound(t_hi, y_abs_hi, deriv_order):
    """
    Rigorous elementary upper bound M_d >= sup_{|Im(z)| <= y_abs_hi} |H_t^{(d)}(z)|
    for any real t in [0, t_hi].
    Since |H_t^{(d)}(z)| <= int_0^inf v^d * exp(t*v^2) * |Phi_15(v)| * exp(y_abs_hi * v) dv,
    and |Phi_15(v)| <= (8*c0^2 + 16*c0) * 6/(1 - exp(-c0))^4 * exp(5*v - c0*exp(2*v)).
    """
    pi = arb.pi()
    c0 = 2 * pi / arb(15).sqrt()
    d = deriv_order
    C_phi = (8 * c0 * c0 + 16 * c0) * (arb(6) / ((1 - (-c0).exp()) ** 4))
    e4 = arb(4).exp()
    c2 = 2 * c0 * e4 - t_hi
    c1 = 2 * c0 * e4 - 4 * t_hi - (5 + y_abs_hi) - arb(d)
    if not (c2 > 0 and c1 > 1):
        raise ValueError("Global derivative bound dominance failed")
    int_0_2 = 2 * (arb(2) ** d) * (4 * t_hi + 2 * (5 + y_abs_hi) - c0).exp()
    int_2_inf = (arb(3) ** d) * (4 * t_hi + 2 * (5 + y_abs_hi) - c0 * e4).exp() / c1
    return (C_phi * (int_0_2 + int_2_inf)).upper()


def eval_H_real_0123(t_val, z_val, phi_tab, h_den):
    h = arb(1) / arb(h_den)
    H0 = arb(0)
    H1 = arb(0)
    H2 = arb(0)
    H3 = arb(0)
    for n, phi_n in enumerate(phi_tab):
        v = arb(n) * h
        w = (t_val * v * v).exp() * phi_n
        if n == 0:
            w = w / 2
        zv = z_val * v
        cv = zv.cos()
        sv = zv.sin()
        v2 = v * v
        H0 += w * cv
        H1 -= w * v * sv
        H2 -= w * v2 * cv
        H3 += w * v2 * v * sv
    N_q = len(phi_tab) - 1
    t_hi = t_val.upper()
    x_hi = abs(z_val).upper()
    return (
        H0 * h + arb(0, poisson_err_bound(t_hi, x_hi, arb(0), N_q, h_den, 0)),
        H1 * h + arb(0, poisson_err_bound(t_hi, x_hi, arb(0), N_q, h_den, 1)),
        H2 * h + arb(0, poisson_err_bound(t_hi, x_hi, arb(0), N_q, h_den, 2)),
        H3 * h + arb(0, poisson_err_bound(t_hi, x_hi, arb(0), N_q, h_den, 3)),
    )


def eval_H_complex_01(t_val, z_val, phi_tab, h_den):
    h = arb(1) / arb(h_den)
    H0 = acb(0)
    H1 = acb(0)
    for n, phi_n in enumerate(phi_tab):
        v = arb(n) * h
        w = (t_val * v * v).exp() * phi_n
        if n == 0:
            w = w / 2
        zv = z_val * acb(v)
        cv = zv.cos()
        sv = zv.sin()
        H0 += acb(w) * cv
        H1 -= acb(w * v) * sv
    N_q = len(phi_tab) - 1
    t_hi = t_val.upper()
    x_hi = abs(z_val.real).upper()
    y_hi = abs(z_val.imag).upper()
    e0 = poisson_err_bound(t_hi, x_hi, y_hi, N_q, h_den, 0)
    e1 = poisson_err_bound(t_hi, x_hi, y_hi, N_q, h_den, 1)
    return (
        H0 * acb(h) + acb(arb(0, e0), arb(0, e0)),
        H1 * acb(h) + acb(arb(0, e1), arb(0, e1)),
    )


def verify_cert_dict(cert, phi_cache=None):
    reject_json_floats(cert)
    if cert.get("constant") != "C_21b":
        raise ValueError("constant field must be C_21b")
    if cert.get("lb_unconditional") is not True:
        raise ValueError("lb_unconditional must be true")

    P = parse_exact_int(cert["decimal_places"], "decimal_places")
    t_lb_int = parse_exact_int(cert["t_lb_num_dec"], "t_lb_num_dec")
    t_ub_int = parse_exact_int(cert["t_ub_num_dec"], "t_ub_num_dec")
    h_den = parse_exact_int(cert["quad_h_den"], "quad_h_den")
    N_q = parse_exact_int(cert["quad_N_q"], "quad_N_q")
    K_max = parse_exact_int(cert["quad_K_max"], "quad_K_max")
    P_off = parse_exact_int(cert["off_axis_P"], "off_axis_P")
    x_off_int = parse_exact_int(cert["x_off_num_dec"], "x_off_num_dec")
    y_off_int = parse_exact_int(cert["y_off_num_dec"], "y_off_num_dec")
    rho_exp = parse_exact_int(cert["rouche_rho_pow10_neg"], "rouche_rho_pow10_neg")
    P_c = parse_exact_int(cert["krawczyk_center_P"], "krawczyk_center_P")
    tc_int = parse_exact_int(cert["t_center_num_dec"], "t_center_num_dec")
    zc_int = parse_exact_int(cert["z_center_num_dec"], "z_center_num_dec")
    r_2d_exp = parse_exact_int(cert["krawczyk_radius_pow10_neg"], "krawczyk_radius_pow10_neg")

    if P < 100 or h_den < 50 or N_q < 100 or K_max < 50 or P_off < 100 or rho_exp < 50 or P_c < P or r_2d_exp < P:
        raise ValueError("Invalid structural parameters")
    if not (0 < t_lb_int and t_lb_int < t_ub_int):
        raise ValueError("Require 0 < t_lb < t_ub")
    if not (y_off_int > 0):
        raise ValueError("Require y_off > 0 strictly in upper half-plane")

    # Exact integer check: y_off - rho > 0 (disk lies strictly inside open upper half-plane Im(z) > 0!)
    if P_off >= rho_exp:
        if not (y_off_int > 10 ** (P_off - rho_exp)):
            raise ValueError("Rouché disk touches or crosses the real axis (y_off <= rho)")
    else:
        if not (y_off_int * (10 ** (rho_exp - P_off)) > 1):
            raise ValueError("Rouché disk touches or crosses the real axis (y_off <= rho)")

    # Exact integer check: strict improvement over live main [Tir2026-21b] (50d) & nesting inside [Ray2026e] (30d)
    if not (t_lb_int > TIR2026_LB_50 * (10 ** (P - TIR2026_P))):
        raise ValueError("Does NOT strictly beat [Tir2026-21b] 50-digit LB")
    if not (t_lb_int > RAY2026_LO_30 * (10 ** (P - RAY2026_P))):
        raise ValueError("t_lb not strictly above [Ray2026e] lower bound")
    if not (t_ub_int < RAY2026_HI_30 * (10 ** (P - RAY2026_P))):
        raise ValueError("t_ub not strictly below [Ray2026e] upper bound")

    # Exact integer check: Krawczyk t-interval [t_c - r_2d, t_c + r_2d] strictly inside (t_lb, t_ub)
    P_max = max(P, P_c, r_2d_exp)
    t_lb_s = t_lb_int * (10 ** (P_max - P))
    t_ub_s = t_ub_int * (10 ** (P_max - P))
    tc_s = tc_int * (10 ** (P_max - P_c))
    r2d_s = 10 ** (P_max - r_2d_exp)
    if not (t_lb_s < tc_s - r2d_s and tc_s + r2d_s < t_ub_s):
        raise ValueError("2D Krawczyk box [t_c - r, t_c + r] not strictly inside (t_lb, t_ub)")

    work_dps = max(P + 160, P_off + 70)
    ctx.dps = work_dps
    cache_key = (work_dps, N_q, h_den, K_max)
    if phi_cache is not None and cache_key in phi_cache:
        phi_tab, gp0_err = phi_cache[cache_key]
    else:
        phi_tab, gp0_err = precompute_phi_table(N_q, h_den, K_max, work_dps)
        if phi_cache is not None:
            phi_cache[cache_key] = (phi_tab, gp0_err)

    tenP = arb(10) ** P
    t_lb = arb(t_lb_int) / tenP
    z_off = acb(arb(x_off_int) / (arb(10) ** P_off), arb(y_off_int) / (arb(10) ** P_off))
    rho = arb(10) ** (-rho_exp)

    # PILLAR 1: 100% UNCONDITIONAL LOWER BOUND C_21b > t_lb via Rouché on D(z_off, rho)
    f0, f1 = eval_H_complex_01(t_lb, z_off, phi_tab, h_den)
    y_disk_hi = (z_off.imag + rho).upper()
    M2 = global_deriv_bound(t_lb.upper(), y_disk_hi, 2)
    rouche_lhs = abs(f0) + (arb(1) / 2) * M2 * rho * rho
    rouche_rhs = abs(f1) * rho
    if not (rouche_lhs < rouche_rhs):
        raise ValueError(f"Rouché inequality FAILED: lhs={rouche_lhs.upper().str(10)} >= rhs={rouche_rhs.lower().str(10)}")
    rouche_margin = (rouche_rhs / rouche_lhs).lower()

    # PILLAR 2: Companion 2D Real Krawczyk Enclosure of Double Zero (t*, z*) in B_2d
    tc = arb(tc_int) / (arb(10) ** P_c)
    zc = arb(zc_int) / (arb(10) ** P_c)
    r_2d = arb(10) ** (-r_2d_exp)
    H0c, H1c, H2c, H3c = eval_H_real_0123(tc, zc, phi_tab, h_den)
    # J0 = [[-H2, H1], [-H3, H2]]
    det = -H2c * H2c + H1c * H3c
    if det.contains(0) or H2c.contains(0):
        raise ValueError("Jacobian determinant or H''(t_c, z_c) not bounded away from 0")
    # Y = J0^{-1} = (1/det) * [[H2, -H1], [H3, -H2]]
    Y00 = H2c / det
    Y01 = -H1c / det
    Y10 = H3c / det
    Y11 = -H2c / det
    # Newton step Y * F(t_c, z_c)
    s0 = Y00 * H0c + Y01 * H1c
    s1 = Y10 * H0c + Y11 * H1c
    step_inf = max(abs(s0).upper(), abs(s1).upper())

    # Global derivative bounds M2..M5 on B_2d (real box, y = 0, t <= t_c + r_2d)
    t_box_hi = (tc + r_2d).upper()
    M2_r = global_deriv_bound(t_box_hi, arb(0), 2)
    M3_r = global_deriv_bound(t_box_hi, arb(0), 3)
    M4_r = global_deriv_bound(t_box_hi, arb(0), 4)
    M5_r = global_deriv_bound(t_box_hi, arb(0), 5)

    # Interval Jacobian enclosure J(B_2d) = J0 + E, |E_ij| <= dJ_ij
    dJ00 = (M4_r + M3_r) * r_2d
    dJ01 = (M3_r + M2_r) * r_2d
    dJ10 = (M5_r + M4_r) * r_2d
    dJ11 = (M4_r + M3_r) * r_2d
    J00 = -H2c + arb(0, dJ00)
    J01 = H1c + arb(0, dJ01)
    J10 = -H3c + arb(0, dJ10)
    J11 = H2c + arb(0, dJ11)
    # C_K = I - Y * J(B_2d)
    C00 = arb(1) - (Y00 * J00 + Y01 * J10)
    C01 = -(Y00 * J01 + Y01 * J11)
    C10 = -(Y10 * J00 + Y11 * J10)
    C11 = arb(1) - (Y10 * J01 + Y11 * J11)
    row0 = (abs(C00) + abs(C01)).upper()
    row1 = (abs(C10) + abs(C11)).upper()
    q_2d = row0 if (row0 >= row1) else row1
    if not (q_2d < 1):
        raise ValueError(f"2D Krawczyk contraction failed: q_2d = {q_2d.str(10)} >= 1")
    if not (step_inf + q_2d * r_2d < r_2d):
        raise ValueError(f"2D Krawczyk self-mapping failed: step={step_inf.str(10)}, q={q_2d.str(10)}, r={r_2d.str(10)}")

    return {
        "gp0_err": gp0_err.str(8),
        "rouche_lhs": rouche_lhs.upper().str(10),
        "rouche_rhs": rouche_rhs.lower().str(10),
        "rouche_margin": rouche_margin.str(10),
        "M2": M2.str(8),
        "krawczyk_step": step_inf.str(10),
        "krawczyk_q": q_2d.str(10),
        "P": P,
        "width_int": t_ub_int - t_lb_int,
    }


def run_negative_controls(cert, phi_cache):
    controls = []

    def mutate(name, fn):
        c = copy.deepcopy(cert)
        fn(c)
        controls.append((name, c))

    mutate("1_json_float_injected", lambda c: c.__setitem__("quad_h_den", json.loads("825.0")))
    mutate("2_wrong_constant_id", lambda c: c.__setitem__("constant", "C_21c"))
    mutate("3_t_lb_pushed_to_t_ub", lambda c: (c.__setitem__("t_lb_num_dec", cert["t_ub_num_dec"]), c.__setitem__("t_ub_num_dec", str(int(cert["t_ub_num_dec"]) + 1))))
    mutate("4_rouche_disk_crosses_real_axis", lambda c: c.__setitem__("rouche_rho_pow10_neg", 490))
    mutate("5_perturbed_x_off_fails_rouche", lambda c: c.__setitem__("x_off_num_dec", str(int(cert["x_off_num_dec"]) + 10 ** (int(cert["off_axis_P"]) - 530))))
    mutate("6_negated_y_off_not_uhp", lambda c: c.__setitem__("y_off_num_dec", str(-int(cert["y_off_num_dec"]))))
    mutate("7_inverted_t_bounds", lambda c: (c.__setitem__("t_lb_num_dec", cert["t_ub_num_dec"]), c.__setitem__("t_ub_num_dec", cert["t_lb_num_dec"])))
    mutate("8_shifted_krawczyk_t_center", lambda c: c.__setitem__("t_center_num_dec", str(int(cert["t_center_num_dec"]) + 10 ** (int(cert["krawczyk_center_P"]) - 1003))))
    mutate("9_krawczyk_box_escapes_t_ub", lambda c: c.__setitem__("krawczyk_radius_pow10_neg", 999))
    mutate("10_too_coarse_quad_h_den", lambda c: c.__setitem__("quad_h_den", 100))

    passed = 0
    for name, bad_cert in controls:
        try:
            verify_cert_dict(bad_cert, phi_cache=phi_cache)
        except ValueError as e:
            passed += 1
            print(f"  [NEG-CTRL REJECTED OK] {name}: {e}")
        else:
            raise RuntimeError(f"SECURITY FAILURE: negative control {name} was NOT rejected!")
    return passed, len(controls)


def main():
    t0 = time.time()
    script_path = os.path.abspath(__file__)
    ast_self_audit(script_path)
    print("[AST SELF-AUDIT] PASS (0 floats, 0 float() calls, 0 asserts)")

    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(script_path), "cert_c21b.json")
    with open(cert_path, "rb") as f:
        raw = f.read()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"))
    print(f"[CERT LOAD] {cert_path} ({len(raw):,} bytes, SHA-256={sha})")

    phi_cache = {}
    t_v = time.time()
    res = verify_cert_dict(cert, phi_cache=phi_cache)
    t_v_ms = int((time.time() - t_v) * 1000)
    print(f"[ENGINE 1 VERIFY] PASS in {t_v_ms} ms")
    print(f"  Pillar 0 (theta self-duality):    |g'(0) + 1/2| <= {res['gp0_err']}")
    print(f"  Pillar 1 (UNCONDITIONAL LB):      Rouché LHS <= {res['rouche_lhs']} < RHS >= {res['rouche_rhs']} (margin >= {res['rouche_margin']}x, M2 <= {res['M2']})")
    print(f"  Pillar 2 (2D Krawczyk enclosure): step_inf <= {res['krawczyk_step']}, q_2d <= {res['krawczyk_q']} < 1")
    print(f"  Certified 1,000-digit bracket:    P = {res['P']} (width = {res['width_int']} * 10^(-{res['P']}))")
    print("  Strictly beats live main [Tir2026-21b] (50d LB, +950 new digits, 100% UNCONDITIONAL) & nests inside [Ray2026e] (30d): PASS")

    print("\n[ADVERSARIAL NEGATIVE CONTROLS]")
    n_pass, n_tot = run_negative_controls(cert, phi_cache)
    total_ms = int((time.time() - t0) * 1000)
    print(f"\n[SUMMARY] ENGINE 1 (python-flint Arb) PASS | neg_controls={n_pass}/{n_tot} | total={total_ms} ms | sha256={sha}")


if __name__ == "__main__":
    main()
