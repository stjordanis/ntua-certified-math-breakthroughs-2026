"""
Independent Engine 1 Zero-Float Verifier for C_21c (1,000 Certified Decimal Digits)
===================================================================================
de Bruijn-Newman constant of the Davenport-Heilbronn function D(s).
Standalone Python + python-flint (Arb) verifier for `cert_c21c.json`.

Strict Certification Guarantees:
  1. Zero IEEE-754 floats anywhere in the verification path (enforced by AST self-audit,
     strict raw JSON parser forbidding float literals, and recursive JSON value-type audit).
  2. Zero `assert` statements (every mathematical obligation raises ValueError; immune
     to `python -O`).
  3. Self-contained Analytic-Strip Poisson Summation quadrature (eta = 1/4 < pi/8) with
     explicit closed-form theta-series tail, horizontal strip aliasing bound, discrete
     quadrature tail bound, and global derivative bounds M_3, M_4, M_5 (no black-box
     integrators!).
  4. Certifies ALL 3 pillars:
       - Pillar 0: Exact modular theta functional equation theta_DH(2/3) == (3/2)^(3/2) * theta_DH(3/2)
                   to > 1,200 digits, confirming Phi_DH(-v) == Phi_DH(v).
       - Pillar 1 (100% UNCONDITIONAL TIER-1 LOWER BOUND):
           C_21c > t_lb_num_dec / 10^1000 (+880 new certified digits over live main
           [Tir2026-21c-v2] 120-digit LB) via Rouche's theorem on closed disk D(z_off, rho)
           strictly inside open upper half-plane {Im(z) > 0}. Zero reliance on [Ray2026f]!
       - Pillar 2 (Companion 1,000-digit 2D Real Krawczyk Double-Zero Enclosure):
           Certifies unique nondegenerate real double zero (t*, z*) inside
           B_2d subset (t_lb, t_ub) (width 10^-1000), strictly nested inside
           [Ray2026f] Theorem 2.2's 30-digit global-threshold box.
  5. Runs 10 planted adversarial negative controls proving corrupted witnesses are REJECTED.
"""
import ast
import copy
import hashlib
import json
import os
import sys
import time
from flint import arb, acb, ctx

# Live upstream bounds on teorth/optimizationproblems main (5196f843, 2026-12-21):
RAY2026_LO_30 = int("230607361896454609860659507485")
RAY2026_HI_30 = int("230607361896454609860659507486")
RAY2026_P = 30
TIR2026_LB_120 = int(
    "230607361896454609860659507485535027597918436770159633845891"
    "238585085722604652798531080245854305543741662285472855001218"
)
TIR2026_P = 120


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


def parse_json_no_floats(raw_text):
    def _forbid_float(s):
        raise ValueError(f"JSON float literal rejected: {s}")
    return json.loads(raw_text, parse_float=_forbid_float)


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


def make_dh_coeffs():
    s5 = arb(5).sqrt()
    kap = ((arb(10) - 2 * s5).sqrt() - 2) / (s5 - 1)
    if not (kap > 0 and kap < 1):
        raise ValueError("kappa must lie in (0, 1)")
    return [arb(0), arb(1), kap, -kap, arb(-1)]


def eval_theta_dh_rigorous(x_arb, c_mod, N_terms):
    pi5 = arb.pi() / 5
    c_val = pi5 * x_arb
    s = arb(0)
    for n in range(1, N_terms + 1):
        cm = c_mod[n % 5]
        if cm == 0:
            continue
        s += cm * n * (-c_val * (n * n)).exp()
    M = N_terms + 1
    if not (2 * c_val * (M * M) > 1):
        raise ValueError("Theta tail monotonicity check 2*c*M^2 > 1 failed")
    tail = (arb(M) + arb(1) / (2 * c_val)) * (-c_val * (M * M)).exp()
    return s + arb(0, tail.upper())


def precompute_phi_table(N_q, h_den, N_max, work_dps):
    ctx.dps = work_dps
    c_mod = make_dh_coeffs()
    pi5 = arb.pi() / 5
    h = arb(1) / arb(h_den)

    # Pillar 0: Modular functional equation theta_DH(2/3) == (3/2)^(3/2) * theta_DH(3/2)
    x_a = arb(3) / arb(2)
    x_inv = arb(2) / arb(3)
    N_fe = 95
    th_inv = eval_theta_dh_rigorous(x_inv, c_mod, N_fe)
    th_x = eval_theta_dh_rigorous(x_a, c_mod, N_fe)
    fe_diff = th_inv - (x_a * x_a.sqrt()) * th_x
    if not fe_diff.contains(0):
        raise ValueError("Pillar 0 modular symmetry check theta_DH(2/3) == (3/2)^(3/2) theta_DH(3/2) failed")
    if not (abs(fe_diff) < arb(10) ** (-1200)):
        raise ValueError("Pillar 0 modular symmetry residual >= 10^-1200")

    a_thresh = arb((work_dps + 40) * 231) / arb(100)
    phi_tab = []
    for idx in range(N_q + 1):
        v = arb(idx) * h
        e3v = (3 * v).exp()
        c_v = pi5 * (4 * v).exp()
        s = arb(0)
        n_cut = N_max
        for n in range(1, N_max + 1):
            cm = c_mod[n % 5]
            if cm == 0:
                continue
            a = c_v * (n * n)
            if a > a_thresh:
                n_cut = n - 1
                break
            s += cm * n * (-a).exp()
        M = n_cut + 1
        if not (2 * c_v * (M * M) > 1):
            raise ValueError(f"Theta tail monotonicity failed at node {idx}")
        tail = 8 * e3v * (arb(M) + arb(1) / (2 * c_v)) * (-c_v * (M * M)).exp()
        phi_tab.append(8 * e3v * s + arb(0, tail.upper()))
    return phi_tab, abs(fe_diff).upper()


def poisson_err_bound(t_hi, x_hi, y_hi, N_q, h_den, eta, deriv_order):
    """
    Rigorous upper bound E_alias + E_tail on |H^{(d)}(z) - T_{h, N_q}^{(d)}(t, z)|
    via Analytic-Strip Poisson Summation on |Im(v)| <= eta < pi/8.
    """
    pi = arb.pi()
    pi5 = pi / 5
    h = arb(1) / arb(h_den)
    V = arb(N_q) * h
    d = deriv_order

    if not (eta > 0 and 4 * eta < pi / 2):
        raise ValueError("Strip half-width eta must satisfy 0 < eta < pi/8")
    gamma0 = pi5 * (4 * eta).cos()
    if not (8 * gamma0 > 1):
        raise ValueError("Strip theta bound condition 8*gamma0 > 1 failed")
    C_th = 1 + (2 + arb(1) / (2 * gamma0)) * (-3 * gamma0).exp()

    e4 = arb(4).exp()
    psi_d2 = 16 * gamma0 * e4 - 2 * t_hi
    psi_d1 = 4 * gamma0 * e4 - 2 * t_hi - (3 + y_hi + arb(d))
    if not (psi_d2 > 0 and psi_d1 > 0):
        raise ValueError("Strip convexity conditions psi''(1) > 0 and psi'(1) > 0 failed")
    psi_1 = gamma0 * e4 - t_hi - (3 + y_hi + arb(d))

    one_p_eta_d = (1 + eta) ** d
    int_0_1 = one_p_eta_d * (t_hi + 3 + y_hi - gamma0).exp()
    int_1_inf = one_p_eta_d * (-psi_1).exp() / psi_d1
    M_strip = 16 * C_th * (x_hi * eta).exp() * (int_0_1 + int_1_inf)

    denom_alias = (2 * pi * eta * arb(h_den)).exp() - 1
    if not (denom_alias > 0):
        raise ValueError("Aliasing denominator must be > 0")
    E_alias = 2 * M_strip / denom_alias

    # Discrete truncation tail 2*h * sum_{n > N_q} |f(n*h)| on real axis
    if not (V >= 2):
        raise ValueError("Quadrature truncation point V = N_q / h_den must be >= 2")
    C_th_r = 1 + (2 + arb(1) / (2 * pi5)) * (-3 * pi5).exp()
    e4V = (4 * V).exp()
    phi_d2 = 16 * pi5 * e4V - 2 * t_hi
    phi_d1 = 4 * pi5 * e4V - 2 * t_hi * V - (3 + y_hi + arb(d))
    if not (phi_d2 > 0 and phi_d1 > 0):
        raise ValueError("Real tail convexity conditions failed")
    phi_V = pi5 * e4V - t_hi * V * V - (3 + y_hi + arb(d)) * V
    r_tail = (-phi_d1 * h).exp()
    if not (r_tail < 1):
        raise ValueError("Real tail geometric ratio >= 1")
    E_tail = 16 * C_th_r * h * (-phi_V).exp() * r_tail / (1 - r_tail)

    return (E_alias + E_tail).upper()


def global_deriv_bound(t_hi, y_hi, k):
    """
    Elementary closed-form upper bound M_k >= sup_{t in [0, t_hi], |Im(z)| <= y_hi} |H_{DH, t}^{(k)}(z)|.
    """
    pi5 = arb.pi() / 5
    C_th_r = 1 + (2 + arb(1) / (2 * pi5)) * (-3 * pi5).exp()
    e4 = arb(4).exp()
    phi_d2 = 16 * pi5 * e4 - 2 * t_hi
    phi_d1 = 4 * pi5 * e4 - 2 * t_hi - (3 + y_hi + arb(k))
    if not (phi_d2 > 0 and phi_d1 > 0):
        raise ValueError(f"Global derivative bound convexity failed for k={k}")
    phi_1 = pi5 * e4 - t_hi - (3 + y_hi + arb(k))
    int_0_1 = (t_hi + 3 + y_hi - pi5).exp()
    int_1_inf = (-phi_1).exp() / phi_d1
    return (16 * C_th_r * (int_0_1 + int_1_inf)).upper()


def eval_H_real_rigorous(t_a, z_a, phi_tab, N_q, h_den, eta):
    h = arb(1) / arb(h_den)
    dz = z_a * h
    c1, s1 = dz.cos(), dz.sin()
    cn, sn = arb(1), arb(0)
    H0 = arb(0); H1 = arb(0); H2 = arb(0); H3 = arb(0)
    for n in range(N_q + 1):
        v = arb(n) * h
        w = (t_a * v * v).exp() * phi_tab[n]
        if n == 0:
            w = w / 2
        v2 = v * v
        H0 += w * cn
        H1 -= w * v * sn
        H2 -= w * v2 * cn
        H3 += w * v2 * v * sn
        cn, sn = cn * c1 - sn * s1, sn * c1 + cn * s1
    s2h = 2 * h
    t_hi = t_a.upper()
    x_hi = abs(z_a).upper()
    y_hi = arb(0)
    e0 = poisson_err_bound(t_hi, x_hi, y_hi, N_q, h_den, eta, 0)
    e1 = poisson_err_bound(t_hi, x_hi, y_hi, N_q, h_den, eta, 1)
    e2 = poisson_err_bound(t_hi, x_hi, y_hi, N_q, h_den, eta, 2)
    e3 = poisson_err_bound(t_hi, x_hi, y_hi, N_q, h_den, eta, 3)
    return (
        H0 * s2h + arb(0, e0),
        H1 * s2h + arb(0, e1),
        H2 * s2h + arb(0, e2),
        H3 * s2h + arb(0, e3),
    )


def eval_H_complex_rigorous(t_a, x_a, y_a, phi_tab, N_q, h_den, eta):
    h = arb(1) / arb(h_den)
    dx = x_a * h
    dy = y_a * h
    c1, s1 = dx.cos(), dx.sin()
    ch1, sh1 = dy.cosh(), dy.sinh()
    cn, sn = arb(1), arb(0)
    chn, shn = arb(1), arb(0)
    H0r = arb(0); H0i = arb(0)
    H1r = arb(0); H1i = arb(0)
    H2r = arb(0); H2i = arb(0)
    for n in range(N_q + 1):
        v = arb(n) * h
        w = (t_a * v * v).exp() * phi_tab[n]
        if n == 0:
            w = w / 2
        v2 = v * v
        cos_r = cn * chn
        cos_i = -sn * shn
        sin_r = sn * chn
        sin_i = cn * shn
        H0r += w * cos_r
        H0i += w * cos_i
        H1r -= w * v * sin_r
        H1i -= w * v * sin_i
        H2r -= w * v2 * cos_r
        H2i -= w * v2 * cos_i
        cn, sn = cn * c1 - sn * s1, sn * c1 + cn * s1
        chn, shn = chn * ch1 + shn * sh1, shn * ch1 + chn * sh1
    s2h = 2 * h
    t_hi = t_a.upper()
    x_hi = abs(x_a).upper()
    y_hi = abs(y_a).upper()
    e0 = poisson_err_bound(t_hi, x_hi, y_hi, N_q, h_den, eta, 0)
    e1 = poisson_err_bound(t_hi, x_hi, y_hi, N_q, h_den, eta, 1)
    e2 = poisson_err_bound(t_hi, x_hi, y_hi, N_q, h_den, eta, 2)
    return (
        acb(H0r * s2h + arb(0, e0), H0i * s2h + arb(0, e0)),
        acb(H1r * s2h + arb(0, e1), H1i * s2h + arb(0, e1)),
        acb(H2r * s2h + arb(0, e2), H2i * s2h + arb(0, e2)),
    )


def verify_certificate_dict(cert, cached_phi=None, verbose=True):
    reject_json_floats(cert)
    if cert.get("constant") != "C_21c":
        raise ValueError(f"Unexpected constant: {cert.get('constant')}")

    P_dec = parse_exact_int(cert["target_decimal_digits"], "target_decimal_digits")
    if P_dec < 120:
        raise ValueError("target_decimal_digits too small")
    t_lb_int = parse_exact_int(cert["t_lb_num_dec"], "t_lb_num_dec")
    t_ub_int = parse_exact_int(cert["t_ub_num_dec"], "t_ub_num_dec")
    if not (0 < t_lb_int < t_ub_int):
        raise ValueError("Invalid t_lb_num_dec / t_ub_num_dec ordering")

    # Live upstream strict nesting check
    if not (t_lb_int * (10 ** TIR2026_P) > TIR2026_LB_120 * (10 ** P_dec)):
        raise ValueError("t_lb does not strictly beat live main [Tir2026-21c-v2] (120d)")
    if not (t_lb_int * (10 ** RAY2026_P) > RAY2026_LO_30 * (10 ** P_dec)):
        raise ValueError("t_lb not strictly above [Ray2026f] 30d lower endpoint")
    if not (t_ub_int * (10 ** RAY2026_P) < RAY2026_HI_30 * (10 ** P_dec)):
        raise ValueError("t_ub does not strictly beat [Ray2026f] 30d upper endpoint")

    ow = cert["off_axis_rouche_witness"]
    off_P = parse_exact_int(ow["coord_P"], "coord_P")
    x_off_int = parse_exact_int(ow["x_off_num_dec"], "x_off_num_dec")
    y_off_int = parse_exact_int(ow["y_off_num_dec"], "y_off_num_dec")
    rho_exp = parse_exact_int(ow["rho_exp_neg10"], "rho_exp_neg10")
    if off_P < 100 or rho_exp < 100:
        raise ValueError("Invalid off-axis precision/radius exponent")
    if not (y_off_int > 0):
        raise ValueError("y_off must be strictly positive (open upper half-plane)")

    kw = cert["double_zero_krawczyk_witness"]
    center_P = parse_exact_int(kw["center_P"], "center_P")
    t_c_int = parse_exact_int(kw["t_center_num_dec"], "t_center_num_dec")
    z_c_int = parse_exact_int(kw["z_center_num_dec"], "z_center_num_dec")
    r_2d_exp = parse_exact_int(kw["r_2d_exp_neg10"], "r_2d_exp_neg10")
    if center_P < P_dec or r_2d_exp < 100:
        raise ValueError("Invalid Krawczyk center_P or r_2d_exp_neg10")

    qp = cert["quadrature_params"]
    eta_num = parse_exact_int(qp["strip_eta_num"], "strip_eta_num")
    eta_den = parse_exact_int(qp["strip_eta_den"], "strip_eta_den")
    h_den = parse_exact_int(qp["quad_h_den"], "quad_h_den")
    N_q = parse_exact_int(qp["quad_N_q"], "quad_N_q")
    N_max = parse_exact_int(qp["theta_N_max"], "theta_N_max")
    work_dps = parse_exact_int(qp["work_dps"], "work_dps")
    if eta_num <= 0 or eta_den <= 0 or h_den < 50 or N_q < 100 or N_max < 20 or work_dps < P_dec + 150:
        raise ValueError("Invalid quadrature_params")

    ctx.dps = work_dps
    eta = arb(eta_num) / arb(eta_den)

    cache_key = (N_q, h_den, N_max, work_dps)
    if cached_phi is not None and cached_phi[0] == cache_key:
        phi_tab, fe_res_ub = cached_phi[1], cached_phi[2]
    else:
        phi_tab, fe_res_ub = precompute_phi_table(N_q, h_den, N_max, work_dps)

    # =========================================================================
    # Pillar 1: 100% UNCONDITIONAL Tier-1 Lower Bound via Rouche's Theorem
    # =========================================================================
    tenP = arb(10) ** P_dec
    tenO = arb(10) ** off_P
    t_lb_arb = arb(t_lb_int) / tenP
    x_off_arb = arb(x_off_int) / tenO
    y_off_arb = arb(y_off_int) / tenO
    rho_arb = arb(10) ** (-rho_exp)

    if not (y_off_arb - rho_arb > 0):
        raise ValueError("Rouche closed disk D(z_off, rho) crosses real axis (y_off <= rho)")

    H0_off, H1_off, H2_off = eval_H_complex_rigorous(t_lb_arb, x_off_arb, y_off_arb, phi_tab, N_q, h_den, eta)
    M3_off = global_deriv_bound(t_lb_arb.upper(), (y_off_arb + rho_arb).upper(), 3)
    # Complex FTC along radius of D(z_off, rho): |H''(z)| <= |H''(z_off)| + M3_off * rho
    M2_off = (abs(H2_off) + M3_off * rho_arb).upper()

    rouche_lhs = abs(H0_off) + (M2_off * rho_arb * rho_arb) / 2
    rouche_rhs = abs(H1_off) * rho_arb
    if not (rouche_lhs < rouche_rhs):
        raise ValueError(
            f"Pillar 1 Rouche failed: LHS={rouche_lhs.upper().str(12, radius=False)} >= RHS={rouche_rhs.lower().str(12, radius=False)}"
        )
    rouche_margin = rouche_rhs.lower() / rouche_lhs.upper()

    # =========================================================================
    # Pillar 2: 1,000-Digit 2D Real Krawczyk Double-Zero Enclosure
    # =========================================================================
    # Exact integer box containment: t_lb < t_c - r_2d < t_c + r_2d < t_ub
    max_P = max(P_dec, center_P, r_2d_exp)
    t_lb_s = t_lb_int * (10 ** (max_P - P_dec))
    t_ub_s = t_ub_int * (10 ** (max_P - P_dec))
    t_c_s = t_c_int * (10 ** (max_P - center_P))
    r_2d_s = 10 ** (max_P - r_2d_exp)
    if not (t_lb_s < t_c_s - r_2d_s and t_c_s + r_2d_s < t_ub_s):
        raise ValueError("Krawczyk box [t_c - r_2d, t_c + r_2d] does not lie strictly inside (t_lb, t_ub)")
    tenC = arb(10) ** center_P
    t_c_arb = arb(t_c_int) / tenC
    z_c_arb = arb(z_c_int) / tenC
    r_2d_arb = arb(10) ** (-r_2d_exp)

    H0_c, H1_c, H2_c, H3_c = eval_H_real_rigorous(t_c_arb, z_c_arb, phi_tab, N_q, h_den, eta)

    # Jacobian J(t, z) = [[-H2, H1], [-H3, H2]], det = -H2^2 + H1*H3
    det = -H2_c * H2_c + H1_c * H3_c
    if det.contains(0):
        raise ValueError("Pillar 2 Jacobian determinant contains 0")
    A00 = H2_c / det
    A01 = -H1_c / det
    A10 = H3_c / det
    A11 = -H2_c / det
    norm_A_inf = max(abs(A00) + abs(A01), abs(A10) + abs(A11)).upper()

    t_box_hi = (t_c_arb + r_2d_arb).upper()
    M3_box = global_deriv_bound(t_box_hi, arb(0), 3)
    M4_box = global_deriv_bound(t_box_hi, arb(0), 4)
    M5_box = global_deriv_bound(t_box_hi, arb(0), 5)

    # Nondegeneracy on B_2d: |H''(t, z)| > 0 everywhere on B_2d
    H2_shift = (M4_box + M3_box) * r_2d_arb
    if not (abs(H2_c) > H2_shift):
        raise ValueError("Pillar 2 nondegeneracy |H''| > 0 on B_2d failed")
    M2_box = (abs(H2_c) + H2_shift).upper()

    delta_row1 = (M4_box + 2 * M3_box + M2_box) * r_2d_arb
    delta_row2 = (M5_box + 2 * M4_box + M3_box) * r_2d_arb
    delta_J = max(delta_row1.upper(), delta_row2.upper())
    q_2d = (norm_A_inf * delta_J).upper()
    if not (q_2d < 1):
        raise ValueError(f"Pillar 2 Krawczyk contraction failed: q_2d={q_2d} >= 1")

    step_t = abs(A00 * H0_c + A01 * H1_c)
    step_z = abs(A10 * H0_c + A11 * H1_c)
    step_inf = max(step_t.upper(), step_z.upper())
    if not (step_inf + q_2d * r_2d_arb < r_2d_arb):
        raise ValueError(
            f"Pillar 2 Krawczyk self-mapping failed: step_inf={step_inf.str(12, radius=False)}, q_2d={q_2d.str(12, radius=False)}"
        )

    if verbose:
        print(f"  Pillar 0 (theta modular symmetry): |theta_DH(2/3) - (3/2)^(3/2) theta_DH(3/2)| <= {fe_res_ub.str(10, radius=False)} [PASS]")
        print(f"  Pillar 1 (UNCONDITIONAL Rouche LB, +{P_dec - TIR2026_P} digits over live 120d):")
        print(f"    y_off - rho >= {(y_off_arb - rho_arb).lower().str(10, radius=False)} > 0, M2_off <= {M2_off.str(10, radius=False)}")
        print(f"    LHS <= {rouche_lhs.upper().str(10, radius=False)} < {rouche_rhs.lower().str(10, radius=False)} <= RHS (margin >= {rouche_margin.lower().str(10, radius=False)}x) [PASS]")
        print(f"  Pillar 2 (2D Real Krawczyk double zero, +{P_dec - RAY2026_P} digits over live [Ray2026f] 30d UB):")
        print(f"    |H''(t_c, z_c)| >= {abs(H2_c).lower().str(10, radius=False)}, M3..M5 <= ({M3_box.str(6, radius=False)}, {M4_box.str(6, radius=False)}, {M5_box.str(6, radius=False)})")
        print(f"    step_inf <= {step_inf.str(10, radius=False)}, q_2d <= {q_2d.str(10, radius=False)} < 1, width = {t_ub_int - t_lb_int} * 10^(-{P_dec}) [PASS]")

    return (cache_key, phi_tab, fe_res_ub)


def run_negative_controls(base_cert, cached_phi):
    raw_rejected = False
    try:
        parse_json_no_floats('{"x": 1.5}')
    except ValueError:
        raw_rejected = True
    if not raw_rejected:
        raise ValueError("Strict raw JSON parser failed to reject float literal!")

    def make_mut(fn):
        c = copy.deepcopy(base_cert)
        fn(c)
        return c

    bad_float = json.loads("1950.0")

    cases = [
        ("1_json_float_injected", make_mut(lambda c: c["quadrature_params"].__setitem__("quad_h_den", bad_float))),
        ("2_wrong_constant_id", make_mut(lambda c: c.__setitem__("constant", "C_21b"))),
        ("3_t_lb_pushed_to_t_ub", make_mut(lambda c: (
            c.__setitem__("t_lb_num_dec", c["t_ub_num_dec"]),
            c.__setitem__("t_ub_num_dec", str(int(c["t_ub_num_dec"]) + 1)),
        ))),
        ("4_rouche_disk_crosses_real_axis", make_mut(lambda c: c["off_axis_rouche_witness"].__setitem__("rho_exp_neg10", 490))),
        ("5_perturbed_x_off_fails_rouche", make_mut(lambda c: c["off_axis_rouche_witness"].__setitem__(
            "x_off_num_dec", str(int(c["off_axis_rouche_witness"]["x_off_num_dec"]) + (10 ** (int(c["off_axis_rouche_witness"]["coord_P"]) - 530)))
        ))),
        ("6_negated_y_off_not_uhp", make_mut(lambda c: c["off_axis_rouche_witness"].__setitem__(
            "y_off_num_dec", str(-int(c["off_axis_rouche_witness"]["y_off_num_dec"]))
        ))),
        ("7_inverted_t_bounds", make_mut(lambda c: (
            c.__setitem__("t_lb_num_dec", base_cert["t_ub_num_dec"]),
            c.__setitem__("t_ub_num_dec", base_cert["t_lb_num_dec"]),
        ))),
        ("8_shifted_krawczyk_t_center", make_mut(lambda c: c["double_zero_krawczyk_witness"].__setitem__(
            "t_center_num_dec", str(int(c["double_zero_krawczyk_witness"]["t_center_num_dec"]) + (10 ** (int(c["double_zero_krawczyk_witness"]["center_P"]) - 1003)))
        ))),
        ("9_krawczyk_box_escapes_t_ub", make_mut(lambda c: c["double_zero_krawczyk_witness"].__setitem__("r_2d_exp_neg10", 999))),
        ("10_too_coarse_quad_h_den", make_mut(lambda c: (
            c["quadrature_params"].__setitem__("quad_h_den", 400),
            c["quadrature_params"].__setitem__("quad_N_q", 860),
        ))),
    ]

    rejected = 0
    for name, bad in cases:
        try:
            verify_certificate_dict(bad, cached_phi=cached_phi, verbose=False)
        except Exception as exc:
            rejected += 1
            print(f"  [NC REJECTED] {name}: {exc}")
        else:
            raise ValueError(f"Negative control {name} unexpectedly PASSED!")
    if rejected != len(cases):
        raise ValueError(f"Expected {len(cases)} rejected negative controls, got {rejected}")
    return rejected, len(cases)


def main():
    t0 = time.perf_counter()
    script_path = os.path.abspath(__file__)
    ast_self_audit(script_path)
    print("AST Self-Audit: PASS (0 float literals, 0 float() calls, 0 asserts)")

    if len(sys.argv) < 2:
        raise ValueError("Usage: python -B -O verify_c21c_independent.py <cert_c21c.json>")
    cert_path = sys.argv[1]
    with open(cert_path, "rb") as f:
        raw_bytes = f.read()
    sha256_hex = hashlib.sha256(raw_bytes).hexdigest()
    cert = parse_json_no_floats(raw_bytes.decode("utf-8"))
    print(f"Certificate: {cert_path} ({len(raw_bytes)} bytes, SHA-256={sha256_hex})")

    t_v0 = time.perf_counter()
    cached_phi = verify_certificate_dict(cert, cached_phi=None, verbose=True)
    t_v1 = time.perf_counter()

    print("Running 10 planted adversarial negative controls...")
    rej, tot = run_negative_controls(cert, cached_phi)
    t_end = time.perf_counter()

    verify_ms = int((t_v1 - t_v0) * 1000)
    total_ms = int((t_end - t0) * 1000)
    print(f"ENGINE 1 (Windows Python -B -O + python-flint Arb): PASS | NCs={rej}/{tot} REJECTED | verify_ms={verify_ms} | total_ms={total_ms}")


if __name__ == "__main__":
    main()
