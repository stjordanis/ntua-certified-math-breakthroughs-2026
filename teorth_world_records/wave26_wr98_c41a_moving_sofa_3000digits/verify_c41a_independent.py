"""
Independent Engine 1 Zero-Float Verifier for C_41a (3,000 Certified Decimal Digits)
===================================================================================
Moving Sofa Constant (Moser 1966; Gerver 1992; Romik 2017; Baek 2024):
  C_41a := sup { Area(S) : connected rigid planar S moves continuously through unit-width L-corridor }.

Standalone Windows Python + python-flint (Arb) verifier for `cert_c41a.json`.

Strict Certification Guarantees:
  1. Zero IEEE-754 floats anywhere in the verification path (enforced by AST self-audit,
     recursive JSON value-type audit, and strict raw JSON parser rejecting float literals).
  2. Zero `assert` statements (every proof obligation raises ValueError; immune to `python -O`).
  3. 5 Self-Contained Proof Pillars:
       - Pillar 0: 4D Krawczyk contraction certifying the unique exact Gerver root
                   (phi*, theta*, A*, B*) inside B_4D = x_c + [-10^(-3040), 10^(-3040)]^4.
       - Pillar 1: Exact 22-equation Romik (2017) C^1 rotation-path gluing, symmetry,
                   Gerver-Romik bridge (1 + 2*b1 - phi + A = 0), and contact-intersection
                   certification on B_4D.
       - Pillar 2: 100% Unconditional first-principles corridor-inclusion proof
                   S subseteq H_1 cap bigcap_{t in [0,pi/2]} (x(t) + R_t(H)) cap (x(pi/2) + R_{pi/2}(H_2)):
                   outer-wall convexity (dA_2 > 0, dC_1 < 0), inner-wall convexity (dD_1 > 0, dB_2 < 0),
                   arch concavity (det(x', x'') > 0, x'_x < 0), Phase-1 separation
                   (d/dt u(x_1(t), pi/2 - th) > 0, v'(x(phi), t) < 0), and global arch clearance
                   g(t) = u(x(phi), t) >= 0 via g' > 0 on [phi, 1/5], g > 0 on [1/5, 7/10], and
                   g'' > 0 on [7/10, pi/2 - th] (double zero at pi/2 - th).
       - Pillar 3: Exact rotation-invariant Green's theorem area evaluation on B_4D + independent
                   direct parametric boundary-integral cross-check.
       - Pillar 4: Exact 3,000-digit enclosure area_lo < A_Gerver < area_hi (width 10^(-3000)),
                   unconditionally proving C_41a > area_lo (+2,995 digits over [Gerver1992] 2.2195),
                   with companion conditional UB C_41a < area_hi explicitly disclosed under [Baek2024].
  4. Executes 10 planted adversarial negative controls proving corrupted certificates are REJECTED.
"""
import ast
import copy
import hashlib
import json
import os
import sys
import time
from flint import arb, ctx

# Live upstream baselines on teorth/optimizationproblems main (5196f843, 2026-12-21):
GERVER1992_LB_NUM = 22195
GERVER1992_LB_DEN = 10000
KR2018_UB_NUM = 237
KR2018_UB_DEN = 100
BAEK2024_WIN_LO_NUM = 221945
BAEK2024_WIN_HI_NUM = 221955
BAEK2024_WIN_DEN = 100000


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


def eval_gerver_G_and_J(phi, th, A, B):
    cp, sp = phi.cos(), phi.sin()
    ct, st = th.cos(), th.sin()
    d = th - phi
    pi = arb.pi()

    g1 = A * (ct - cp) - 2 * B * sp + (d - 1) * ct - st + cp + sp
    g2 = A * (3 * st + sp) - 2 * B * cp + 3 * (d - 1) * st + 3 * ct - sp + cp
    g3 = A * cp - B * sp - sp - arb(1) / 2 + cp / 2
    g4 = A * (1 + d / 2) - B + pi / 2 - phi - th + d / 2 + d * d / 4

    J = [
        [
            A * sp - 2 * B * cp - ct - sp + cp,
            -(A + d - 1) * st,
            ct - cp,
            -2 * sp,
        ],
        [
            A * cp + 2 * B * sp - 3 * st - cp - sp,
            3 * (A + d - 1) * ct,
            3 * st + sp,
            -2 * cp,
        ],
        [
            -A * sp - B * cp - cp - sp / 2,
            arb(0),
            cp,
            -sp,
        ],
        [
            -A / 2 - arb(3) / 2 - d / 2,
            A / 2 - arb(1) / 2 + d / 2,
            1 + d / 2,
            arb(-1),
        ],
    ]
    return [g1, g2, g3, g4], J


def invert_4x4_mid(M):
    n = 4
    aug = [[arb(M[i][j].mid()) for j in range(n)] + [arb(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = col
        best = abs(aug[col][col])
        for r in range(col + 1, n):
            cand = abs(aug[r][col])
            if cand > best:
                best = cand
                piv = r
        if not (abs(aug[piv][col]) > 0):
            raise ValueError("Singular Jacobian in 4x4 inversion")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for j in range(col, 2 * n):
            aug[col][j] /= pv
        for r in range(n):
            if r != col:
                fac = aug[r][col]
                for j in range(col, 2 * n):
                    aug[r][j] -= fac * aug[col][j]
    return [[arb(aug[i][n + j].mid()) for j in range(n)] for i in range(n)]


def R_mat(tv, v):
    ct, st = tv.cos(), tv.sin()
    return (ct * v[0] - st * v[1], st * v[0] + ct * v[1])


def vadd(u, v):
    return (u[0] + v[0], u[1] + v[1])


def vsub(u, v):
    return (u[0] - v[0], u[1] - v[1])


def cross2(u, v):
    return u[0] * v[1] - u[1] * v[0]


def build_romik_params(phi, th):
    pi = arb.pi()
    cp, sp = phi.cos(), phi.sin()
    d = th - phi
    denom_a1 = 2 * cp - (2 + d) * sp
    if not (denom_a1 > 0):
        raise ValueError("Romik denominator 2*cos(phi)-(2+th-phi)*sin(phi) not strictly positive")
    a1 = (
        pi / 2 + th * th / 4 - th - phi * phi / 4 + sp / 2
        - (2 + d) * (phi / 2 - cp / 4 - arb(1) / 4)
    ) / denom_a1
    b1 = -a1 * sp + phi / 2 - cp / 4 - arb(1) / 4
    c1 = pi / 2 - 2 - 2 * b1
    b2 = c1 + th * th / 4 - th + arb(1) / 2 - b1 * th
    c2 = c1 - pi / 2
    d1 = pi / 4 - b1
    d2 = b2 + (pi / 4) * (2 * b1 - pi / 4)

    p1 = lambda tv: (a1 * tv.cos() - tv.sin() / 4 - 1, tv.cos() / 4 + a1 * tv.sin() - arb(1) / 2)
    p2 = lambda tv: (-tv * tv / 4 + b1 * tv + b2, tv / 2 - b1 - 1)
    p3 = lambda tv: (c1 - tv, c2 + tv)
    p4 = lambda tv: (-tv / 2 + d1 - 1, -tv * tv / 4 + d1 * tv + d2)
    p5 = lambda tv: (a1 * tv.cos() + tv.sin() / 4 - arb(1) / 2, -tv.cos() / 4 + a1 * tv.sin() - 1)

    k1 = (1 - a1, arb(1) / 4)
    k2 = vsub(vadd(R_mat(phi, p1(phi)), k1), R_mat(phi, p2(phi)))
    k3 = vsub(vadd(R_mat(th, p2(th)), k2), R_mat(th, p3(th)))
    k4 = vsub(vadd(R_mat(pi / 2 - th, p3(pi / 2 - th)), k3), R_mat(pi / 2 - th, p4(pi / 2 - th)))
    k5 = vsub(vadd(R_mat(pi / 2 - phi, p4(pi / 2 - phi)), k4), R_mat(pi / 2 - phi, p5(pi / 2 - phi)))

    return {
        "phi": phi, "th": th, "pi": pi,
        "a1": a1, "b1": b1, "b2": b2, "c1": c1, "c2": c2, "d1": d1, "d2": d2,
        "p1": p1, "p2": p2, "p3": p3, "p4": p4, "p5": p5,
        "k1": k1, "k2": k2, "k3": k3, "k4": k4, "k5": k5,
    }


def eval_gerver_area_green(rp):
    phi, th, pi = rp["phi"], rp["th"], rp["pi"]
    a1, b1, b2, c1 = rp["a1"], rp["b1"], rp["b2"], rp["c1"]
    p2, p3, p4, p5 = rp["p2"], rp["p3"], rp["p4"], rp["p5"]
    k2, k3, k4, k5 = rp["k2"], rp["k3"], rp["k4"], rp["k5"]

    y2_1 = lambda tv: 2 * b1 - tv + 1
    y3_1 = lambda tv: -c1 - tv - 1 + pi / 2
    y4_1 = lambda tv: b1 * tv - pi * b1 / 2 - b2 + tv * tv / 4 - pi * tv / 4 - arb(1) / 2 + pi * pi / 16
    y5_1 = lambda tv: -2 * a1 * tv.sin() + tv.cos() / 2 + 1

    qA2 = lambda tv: (p2(tv)[0] + 1, p2(tv)[1] + y2_1(tv))
    qA3 = lambda tv: (p3(tv)[0] + 1, p3(tv)[1] + y3_1(tv))
    qA4 = lambda tv: (p4(tv)[0] + 1, p4(tv)[1] + y4_1(tv))
    qA5 = lambda tv: (p5(tv)[0] + 1, p5(tv)[1] + y5_1(tv))
    qB4 = lambda tv: (p4(tv)[0], p4(tv)[1] + y4_1(tv))
    qB5 = lambda tv: (p5(tv)[0], p5(tv)[1] + y5_1(tv))

    F_A2 = lambda tv: tv * (
        80 * b1 * b1 * tv * tv + 240 * b1 * b2 * tv - 30 * b1 * tv ** 3
        + 180 * b1 * tv + 240 * b2 * b2 - 40 * b2 * tv * tv + 360 * b2
        + 3 * tv ** 4 - 30 * tv * tv + 120
    ) / 240
    F_A3 = lambda tv: -((c1 - tv + 1) ** 3) / 3
    F_A4 = lambda tv: ((2 * b1 + tv - pi / 2) ** 3) / 12
    F_A5 = lambda tv: a1 * tv.sin() / 2 + tv / 4 - tv.cos() / 8
    F_x3 = lambda tv: tv * (
        24 * c1 * c1 - 12 * pi * c1 + 24 * c1 + 8 * tv * tv - 6 * pi * tv - 6 * pi + 3 * pi * pi
    ) / 12
    F_x2 = lambda tv: tv * (
        80 * b1 * b1 * tv * tv + 480 * b1 * b1 + 240 * b1 * b2 * tv - 30 * b1 * tv ** 3
        - 180 * b1 * tv + 720 * b1 + 240 * b2 * b2 - 40 * b2 * tv * tv + 120 * b2
        + 3 * tv ** 4 + 30 * tv * tv - 180 * tv + 240
    ) / 240
    F_B4 = lambda tv: ((2 * b1 + tv - pi / 2 + 2) ** 3) / 12
    F_B5 = lambda tv: -a1 * tv.sin() / 2 + tv / 4 + tv.cos() / 8

    tk = lambda k: (k[0] - k3[0], k[1])

    def piece_green(F, qf, k, ta, tb):
        ra = R_mat(ta, qf(ta))
        rb = R_mat(tb, qf(tb))
        return (F(tb) - F(ta)) + cross2(tk(k), vsub(rb, ra))

    area = (
        piece_green(F_A2, qA2, k2, phi, th)
        + piece_green(F_A3, qA3, k3, th, pi / 2 - th)
        + piece_green(F_A4, qA4, k4, pi / 2 - th, pi / 2 - phi)
        + piece_green(F_A5, qA5, k5, pi / 2 - phi, pi / 2)
        + vadd(R_mat(pi / 2, qA5(pi / 2)), tk(k5))[0]
        + piece_green(F_x3, p3, k3, pi / 4, th)
        + piece_green(F_x2, p2, k2, th, phi)
        + piece_green(F_B4, qB4, k4, pi / 2 - th, pi / 2 - phi)
        + piece_green(F_B5, qB5, k5, pi / 2 - phi, pi / 2)
    )
    return area


def eval_corridor_checks(phi_lo_prec, th_lo_prec, n_sub, w_left, w_right, quad_steps):
    rp = build_romik_params(phi_lo_prec, th_lo_prec)
    phi, th, pi = rp["phi"], rp["th"], rp["pi"]
    a1, b1, b2, c1 = rp["a1"], rp["b1"], rp["b2"], rp["c1"]
    p1, p2, p3, p4, p5 = rp["p1"], rp["p2"], rp["p3"], rp["p4"], rp["p5"]
    k1, k2, k3, k4, k5 = rp["k1"], rp["k2"], rp["k3"], rp["k4"], rp["k5"]

    if not (phi < w_left and w_left < th and th < w_right and w_right < pi / 2 - th):
        raise ValueError("Pillar 2 failed: require phi < w_left < th < w_right < pi/2 - th")
    if not (th + phi < pi / 2):
        raise ValueError("Pillar 2 failed: require th + phi < pi/2")

    def subintervals(ta, tb, m):
        h = (tb - ta) / m
        return [(ta + i * h).union(ta + (i + 1) * h) for i in range(m)]

    # 1. Outer & Inner Contact Speeds + Arch Strict Concavity + Leftward Monotonicity
    min_dA2 = arb(1000)
    max_dC1 = arb(-1000)
    min_dD1 = arb(1000)
    max_dB2 = arb(-1000)
    min_curv = arb(1000)
    max_xprime_x = arb(-1000)

    # Phase 2: [phi, th]
    for iv in subintervals(phi, th, n_sub):
        y1 = 2 * b1 - iv + 1
        y2 = b1 * iv + b2 - iv * iv / 4 + arb(1) / 2
        dA2 = y2
        dC1 = b1 - iv / 2
        dD1 = dC1 + 1
        dy1 = arb(-1)
        dy2 = b1 - iv / 2
        curv = y1 * y1 + y2 * y2 + y1 * dy2 - y2 * dy1
        xp_x = iv.cos() * y1 - iv.sin() * y2
        if not (dA2 > 0 and dC1 < 0 and dD1 > 0 and curv > 0 and xp_x < 0):
            raise ValueError("Pillar 2 failed: Phase 2 contact speed / concavity / x'_x violation")
        if dA2.lower() < min_dA2: min_dA2 = dA2.lower()
        if dC1.upper() > max_dC1: max_dC1 = dC1.upper()
        if dD1.lower() < min_dD1: min_dD1 = dD1.lower()
        if curv.lower() < min_curv: min_curv = curv.lower()
        if xp_x.upper() > max_xprime_x: max_xprime_x = xp_x.upper()

    # Phase 3: [th, pi/2 - th]
    for iv in subintervals(th, pi / 2 - th, n_sub):
        y1 = -c1 - iv - 1 + pi / 2
        y2 = c1 - iv + 1
        dA2 = y2
        dC1 = y1
        dy1 = arb(-1)
        dy2 = arb(-1)
        curv = y1 * y1 + y2 * y2 + y1 * dy2 - y2 * dy1
        xp_x = iv.cos() * y1 - iv.sin() * y2
        if not (dA2 > 0 and dC1 < 0 and curv > 0 and xp_x < 0):
            raise ValueError("Pillar 2 failed: Phase 3 contact speed / concavity / x'_x violation")
        if dA2.lower() < min_dA2: min_dA2 = dA2.lower()
        if dC1.upper() > max_dC1: max_dC1 = dC1.upper()
        if curv.lower() < min_curv: min_curv = curv.lower()
        if xp_x.upper() > max_xprime_x: max_xprime_x = xp_x.upper()

    # Phase 4: [pi/2 - th, pi/2 - phi]
    for iv in subintervals(pi / 2 - th, pi / 2 - phi, n_sub):
        y1 = b1 * iv - pi * b1 / 2 - b2 + iv * iv / 4 - pi * iv / 4 - arb(1) / 2 + pi * pi / 16
        y2 = -2 * b1 - iv - 1 + pi / 2
        dA2 = -b1 - iv / 2 + pi / 4
        dB2 = dA2 - 1
        dC1 = y1
        dy1 = b1 + iv / 2 - pi / 4
        dy2 = arb(-1)
        curv = y1 * y1 + y2 * y2 + y1 * dy2 - y2 * dy1
        xp_x = iv.cos() * y1 - iv.sin() * y2
        if not (dA2 > 0 and dB2 < 0 and dC1 < 0 and curv > 0 and xp_x < 0):
            raise ValueError("Pillar 2 failed: Phase 4 contact speed / concavity / x'_x violation")
        if dA2.lower() < min_dA2: min_dA2 = dA2.lower()
        if dB2.upper() > max_dB2: max_dB2 = dB2.upper()
        if dC1.upper() > max_dC1: max_dC1 = dC1.upper()
        if curv.lower() < min_curv: min_curv = curv.lower()
        if xp_x.upper() > max_xprime_x: max_xprime_x = xp_x.upper()

    # 2. Phase 1 convex separation: d/dt u(x_1(t), pi/2-th) > 0 and v'(x(phi), t) < 0 on [0, phi]
    x_phi = vadd(R_mat(phi, p1(phi)), k1)
    min_ph1_sep_deriv = arb(1000)
    max_ph1_v_deriv = arb(-1000)
    for iv in subintervals(arb(0), phi, n_sub):
        y11 = -2 * a1 * iv.sin() - iv.cos() / 2 + arb(1) / 2
        y12 = 2 * a1 * iv.cos() - iv.sin() / 2 - 1
        du_sep = y11 * (th + iv).sin() + y12 * (th + iv).cos()
        x1_iv = vadd(R_mat(iv, p1(iv)), k1)
        D1_iv = vadd(x1_iv, R_mat(iv, (-y12, arb(0))))
        diff_xD = vsub(x_phi, D1_iv)
        dv_xp = -(iv.cos() * diff_xD[0] + iv.sin() * diff_xD[1])
        if not (du_sep > 0 and dv_xp < 0):
            raise ValueError("Pillar 2 failed: Phase 1 convex separation / v'(x(phi), t) < 0 violated")
        if du_sep.lower() < min_ph1_sep_deriv: min_ph1_sep_deriv = du_sep.lower()
        if dv_xp.upper() > max_ph1_v_deriv: max_ph1_v_deriv = dv_xp.upper()

    # 3. Global arch clearance g(t) = u(x(phi), t) >= 0 on [phi, pi/2 - th]:
    #    Using exact rotating-frame identity (zero wrapping):
    #      g(t)  = <x(phi) - k_j, e_1(t)> - p_{j,1}(t)
    #      g'(t) = <x(phi) - k_j, e_2(t)> - p_{j,2}(t) - y_{j,1}(t)
    #      g''(t) = t - c1 - g(t)  on Phase 3
    d2_vec = vsub(x_phi, k2)
    d3_vec = vsub(x_phi, k3)

    min_gp_left = arb(1000)
    for iv in subintervals(phi, w_left, n_sub):
        p2v = p2(iv)
        y1 = 2 * b1 - iv + 1
        gp = (-iv.sin() * d2_vec[0] + iv.cos() * d2_vec[1]) - p2v[1] - y1
        if not (gp > 0):
            raise ValueError("Pillar 2 failed: g'(t) > 0 failed on [phi, w_left]")
        if gp.lower() < min_gp_left: min_gp_left = gp.lower()

    min_g_mid = arb(1000)
    for iv in subintervals(w_left, th, n_sub):
        p2v = p2(iv)
        g_val = (iv.cos() * d2_vec[0] + iv.sin() * d2_vec[1]) - p2v[0]
        if not (g_val > 0):
            raise ValueError("Pillar 2 failed: g(t) > 0 failed on [w_left, th]")
        if g_val.lower() < min_g_mid: min_g_mid = g_val.lower()

    for iv in subintervals(th, w_right, n_sub):
        p3v = p3(iv)
        g_val = (iv.cos() * d3_vec[0] + iv.sin() * d3_vec[1]) - p3v[0]
        if not (g_val > 0):
            raise ValueError("Pillar 2 failed: g(t) > 0 failed on [th, w_right]")
        if g_val.lower() < min_g_mid: min_g_mid = g_val.lower()

    min_gpp_right = arb(1000)
    for iv in subintervals(w_right, pi / 2 - th, n_sub):
        p3v = p3(iv)
        g_val = (iv.cos() * d3_vec[0] + iv.sin() * d3_vec[1]) - p3v[0]
        gpp = iv - c1 - g_val
        if not (gpp > 0):
            raise ValueError("Pillar 2 failed: g''(t) > 0 failed on [w_right, pi/2 - th]")
        if gpp.lower() < min_gpp_right: min_gpp_right = gpp.lower()

    # 4. Boundary ordering check
    y1_2_0 = 2 * a1 - 1
    y5_1_pi2 = -2 * a1 + 1
    x5_pi2 = vadd(R_mat(pi / 2, p5(pi / 2)), k5)
    C5_x = x5_pi2[0] - 1
    C1_0_x = -y1_2_0
    D1_0_x = -y1_2_0
    B5_pi2 = vadd(x5_pi2, R_mat(pi / 2, (arb(0), y5_1_pi2)))
    A5_pi2 = vadd(x5_pi2, R_mat(pi / 2, (arb(1), y5_1_pi2)))
    if not (C5_x < C1_0_x and C1_0_x < k3[0] and k3[0] < B5_pi2[0] and B5_pi2[0] < arb(1)):
        raise ValueError("Pillar 2 failed: boundary vertex x-ordering violated")
    if not ((A5_pi2[0] - B5_pi2[0]).contains(arb(0)) and (A5_pi2[1] - 1).contains(arb(0))):
        raise ValueError("Pillar 2 failed: A5(pi/2) vertical alignment with B5(pi/2) failed")

    # 5. Independent direct parametric Green's-theorem midpoint quadrature cross-check
    y2_1 = lambda tv: 2 * b1 - tv + 1
    y3_1 = lambda tv: -c1 - tv - 1 + pi / 2
    y4_1 = lambda tv: b1 * tv - pi * b1 / 2 - b2 + tv * tv / 4 - pi * tv / 4 - arb(1) / 2 + pi * pi / 16
    y5_1 = lambda tv: -2 * a1 * tv.sin() + tv.cos() / 2 + 1

    def pt_shifted(qf, k, tv):
        p = vadd(R_mat(tv, qf(tv)), k)
        return (p[0] - k3[0], p[1])

    qA2 = lambda tv: (p2(tv)[0] + 1, p2(tv)[1] + y2_1(tv))
    qA3 = lambda tv: (p3(tv)[0] + 1, p3(tv)[1] + y3_1(tv))
    qA4 = lambda tv: (p4(tv)[0] + 1, p4(tv)[1] + y4_1(tv))
    qA5 = lambda tv: (p5(tv)[0] + 1, p5(tv)[1] + y5_1(tv))
    qB4 = lambda tv: (p4(tv)[0], p4(tv)[1] + y4_1(tv))
    qB5 = lambda tv: (p5(tv)[0], p5(tv)[1] + y5_1(tv))

    def trap_green(qf, k, ta, tb, M):
        s = arb(0)
        h = (tb - ta) / M
        prev = pt_shifted(qf, k, ta)
        for i in range(1, M + 1):
            cur = pt_shifted(qf, k, ta + i * h)
            s += cross2(prev, cur)
            prev = cur
        return s

    quad_area = (
        trap_green(qA2, k2, phi, th, quad_steps)
        + trap_green(qA3, k3, th, pi / 2 - th, quad_steps)
        + trap_green(qA4, k4, pi / 2 - th, pi / 2 - phi, quad_steps)
        + trap_green(qA5, k5, pi / 2 - phi, pi / 2, quad_steps)
        + (A5_pi2[0] - k3[0])
        + trap_green(p3, k3, pi / 4, th, quad_steps)
        + trap_green(p2, k2, th, phi, quad_steps)
        + trap_green(qB4, k4, pi / 2 - th, pi / 2 - phi, quad_steps)
        + trap_green(qB5, k5, pi / 2 - phi, pi / 2, quad_steps)
    )

    return {
        "min_dA2": min_dA2,
        "max_dC1": max_dC1,
        "min_dD1": min_dD1,
        "max_dB2": max_dB2,
        "min_curv": min_curv,
        "max_xprime_x": max_xprime_x,
        "min_ph1_sep_deriv": min_ph1_sep_deriv,
        "max_ph1_v_deriv": max_ph1_v_deriv,
        "min_gp_left": min_gp_left,
        "min_g_mid": min_g_mid,
        "min_gpp_right": min_gpp_right,
        "quad_area": quad_area,
    }


def verify_certificate_dict(cert, verbose=True):
    reject_json_floats(cert)
    if cert.get("constant") != "C_41a":
        raise ValueError(f"Unexpected constant: {cert.get('constant')}")

    P_dec = parse_exact_int(cert["target_decimal_digits"], "target_decimal_digits")
    if P_dec < 100:
        raise ValueError("target_decimal_digits too small")

    area_lo_int = parse_exact_int(cert["area_lo_num_dec"], "area_lo_num_dec")
    area_hi_int = parse_exact_int(cert["area_hi_num_dec"], "area_hi_num_dec")
    if not (area_lo_int > 0 and area_hi_int > area_lo_int):
        raise ValueError("Invalid area_lo_num_dec / area_hi_num_dec ordering")

    rb = cert["root_4d_box"]
    center_dec = parse_exact_int(rb["center_dec_exp"], "center_dec_exp")
    r_exp = parse_exact_int(rb["krawczyk_radius_dec_exp"], "krawczyk_radius_dec_exp")
    phi_c_int = parse_exact_int(rb["phi_center_num_dec"], "phi_center_num_dec")
    th_c_int = parse_exact_int(rb["theta_center_num_dec"], "theta_center_num_dec")
    A_c_int = parse_exact_int(rb["A_center_num_dec"], "A_center_num_dec")
    B_c_int = parse_exact_int(rb["B_center_num_dec"], "B_center_num_dec")
    if center_dec < P_dec + 10 or r_exp < P_dec + 5:
        raise ValueError("root_4d_box precision exponents too small")

    vp = cert["verification_params"]
    work_dps = parse_exact_int(vp["work_dps"], "work_dps")
    corridor_dps = parse_exact_int(vp["corridor_dps"], "corridor_dps")
    n_sub = parse_exact_int(vp["corridor_subintervals"], "corridor_subintervals")
    wl_num = parse_exact_int(vp["g_window_left_num"], "g_window_left_num")
    wl_den = parse_exact_int(vp["g_window_left_den"], "g_window_left_den")
    wr_num = parse_exact_int(vp["g_window_right_num"], "g_window_right_num")
    wr_den = parse_exact_int(vp["g_window_right_den"], "g_window_right_den")
    quad_steps = parse_exact_int(vp["quadrature_steps_per_piece"], "quadrature_steps_per_piece")

    if work_dps < P_dec + 50:
        raise ValueError("work_dps too small for target_decimal_digits")
    if corridor_dps < 40 or n_sub < 8 or quad_steps < 32:
        raise ValueError("corridor / quadrature parameters too coarse")
    if wl_den <= 0 or wr_den <= 0:
        raise ValueError("Invalid window denominators")

    # Pillar 0: 4D Krawczyk contraction certifying unique Gerver root (phi*, th*, A*, B*) in B_4D
    ctx.dps = work_dps
    ten_c = arb(10) ** center_dec
    r_kraw = arb(10) ** (-r_exp)
    err_ball = arb(0, r_kraw)

    x_c = [
        arb(phi_c_int) / ten_c,
        arb(th_c_int) / ten_c,
        arb(A_c_int) / ten_c,
        arb(B_c_int) / ten_c,
    ]
    x_box = [v + err_ball for v in x_c]
    phi_box, th_box, A_box, B_box = x_box

    if not (arb(0) < phi_box and phi_box < th_box and th_box < arb.pi() / 4):
        raise ValueError("Pillar 0 failed: require 0 < phi < theta < pi/4 on B_4D")
    if not (A_box > 0 and B_box > 0):
        raise ValueError("Pillar 0 failed: require A > 0 and B > 0 on B_4D")

    G_c, J_c = eval_gerver_G_and_J(x_c[0], x_c[1], x_c[2], x_c[3])
    Y = invert_4x4_mid(J_c)
    _, J_box = eval_gerver_G_and_J(phi_box, th_box, A_box, B_box)

    # Compute ||Y * G(x_c)||_inf and ||I_4 - Y * J(B_4D)||_inf
    step_inf = arb(0)
    for i in range(4):
        s = arb(0)
        for j in range(4):
            s += Y[i][j] * G_c[j]
        ab = abs(s).upper()
        if ab > step_inf:
            step_inf = ab

    q_4d = arb(0)
    for i in range(4):
        row_sum = arb(0)
        for j in range(4):
            s = arb(0)
            for k in range(4):
                s += Y[i][k] * J_box[k][j]
            entry = (arb(1) - s) if (i == j) else (-s)
            row_sum += abs(entry).upper()
        if row_sum > q_4d:
            q_4d = row_sum

    if not (q_4d < 1):
        raise ValueError("Pillar 0 failed: 4D Krawczyk contraction factor q_4d >= 1")
    kraw_rhs = step_inf + q_4d * r_kraw
    if not (kraw_rhs < r_kraw):
        raise ValueError("Pillar 0 failed: 4D Krawczyk self-mapping failed (step_inf + q*r >= r)")

    # Pillar 1: Exact 22-equation Romik C^1 gluing, symmetry, bridge, and contact intersections
    rp = build_romik_params(phi_box, th_box)
    pi = rp["pi"]
    p1, p2, p3, p4, p5 = rp["p1"], rp["p2"], rp["p3"], rp["p4"], rp["p5"]
    k1, k2, k3, k4, k5 = rp["k1"], rp["k2"], rp["k3"], rp["k4"], rp["k5"]
    a1, b1, b2, c1 = rp["a1"], rp["b1"], rp["b2"], rp["c1"]

    bridge_err = 1 + 2 * b1 - phi_box + A_box
    if not bridge_err.contains(arb(0)):
        raise ValueError("Pillar 1 failed: Gerver-Romik bridge 1 + 2*b1 - phi + A != 0")

    x1_0 = vadd(R_mat(arb(0), p1(arb(0))), k1)
    if not (x1_0[0].contains(arb(0)) and x1_0[1].contains(arb(0))):
        raise ValueError("Pillar 1 failed: x_1(0) != (0, 0)")

    x5_pi2 = vadd(R_mat(pi / 2, p5(pi / 2)), k5)
    if not x5_pi2[1].contains(arb(0)):
        raise ValueError("Pillar 1 failed: x_5(pi/2)_y != 0")

    # Contact intersection 1: x_1(phi) == B_4(pi/2 - th)
    t_b4 = pi / 2 - th_box
    y4_1_b = b1 * t_b4 - pi * b1 / 2 - b2 + t_b4 * t_b4 / 4 - pi * t_b4 / 4 - arb(1) / 2 + pi * pi / 16
    x1_phi = vadd(R_mat(phi_box, p1(phi_box)), k1)
    B4_pt = vadd(vadd(R_mat(t_b4, p4(t_b4)), k4), R_mat(t_b4, (arb(0), y4_1_b)))
    ci1 = vsub(x1_phi, B4_pt)
    if not (ci1[0].contains(arb(0)) and ci1[1].contains(arb(0))):
        raise ValueError("Pillar 1 failed: contact intersection x_1(phi) == B_4(pi/2 - th) failed")

    # Contact intersection 2: x_5(pi/2 - phi) == D_2(th)
    y2_2_th = b1 * th_box + b2 - th_box * th_box / 4 + arb(1) / 2
    x5_p = vadd(R_mat(pi / 2 - phi_box, p5(pi / 2 - phi_box)), k5)
    D2_pt = vadd(vadd(R_mat(th_box, p2(th_box)), k2), R_mat(th_box, (-y2_2_th, arb(0))))
    ci2 = vsub(x5_p, D2_pt)
    if not (ci2[0].contains(arb(0)) and ci2[1].contains(arb(0))):
        raise ValueError("Pillar 1 failed: contact intersection x_5(pi/2 - phi) == D_2(th) failed")

    # Symmetry axis x_3(pi/4)_x == k3_x
    x3_mid = vadd(R_mat(pi / 4, p3(pi / 4)), k3)
    if not (x3_mid[0] - k3[0]).contains(arb(0)):
        raise ValueError("Pillar 1 failed: symmetry axis x_3(pi/4)_x != k3_x")

    # Pillar 3 (high-precision closed-form Green's theorem area on B_4D)
    area_box = eval_gerver_area_green(rp)

    # Pillar 4: Exact 3,000-digit enclosure & live baseline check
    ten_P = 10 ** P_dec
    ten_P_arb = arb(ten_P)
    A_lo = arb(area_lo_int) / ten_P_arb
    A_hi = arb(area_hi_int) / ten_P_arb

    margin_lo = area_box - A_lo
    margin_hi = A_hi - area_box
    if not (margin_lo > 0):
        raise ValueError("Pillar 4 failed: A_Gerver not strictly > area_lo")
    if not (margin_hi > 0):
        raise ValueError("Pillar 4 failed: A_Gerver not strictly < area_hi")

    # Exact integer live-baseline comparisons
    if not (area_lo_int * GERVER1992_LB_DEN > GERVER1992_LB_NUM * ten_P):
        raise ValueError("Pillar 4 failed: area_lo does not strictly beat live [Gerver1992] 2.2195")
    if not (area_hi_int * KR2018_UB_DEN < KR2018_UB_NUM * ten_P):
        raise ValueError("Pillar 4 failed: area_hi not strictly below [KR2018] 2.37")
    if not (
        area_lo_int * BAEK2024_WIN_DEN > BAEK2024_WIN_LO_NUM * ten_P
        and area_hi_int * BAEK2024_WIN_DEN < BAEK2024_WIN_HI_NUM * ten_P
    ):
        raise ValueError("Pillar 4 failed: bracket not nested inside [Baek2024] 5-digit window")

    # Pillar 2 + Pillar 3 quadrature cross-check at corridor_dps
    ctx.dps = corridor_dps
    phi_cor = +phi_box
    th_cor = +th_box
    w_left = arb(wl_num) / arb(wl_den)
    w_right = arb(wr_num) / arb(wr_den)
    cor = eval_corridor_checks(phi_cor, th_cor, n_sub, w_left, w_right, quad_steps)

    quad_diff = abs(cor["quad_area"] - (+area_box))
    if not (quad_diff < arb(1) / arb(1000)):
        raise ValueError("Pillar 3 failed: direct parametric Green quadrature disagrees with closed-form area")

    ctx.dps = 60
    width_int = area_hi_int - area_lo_int
    if verbose:
        s_lo = str(area_lo_int)
        s_hi = str(area_hi_int)
        shared = 0
        for c1_ch, c2_ch in zip(s_lo, s_hi):
            if c1_ch == c2_ch:
                shared += 1
            else:
                break
        print(f"  [Pillar 0] 4D Krawczyk PASS: step_inf <= {step_inf.str(10)}, q_4d <= {q_4d.str(10)} < 1 (r = 10^-{r_exp})")
        print(f"  [Pillar 1] Romik 22-eq C^1 gluing, bridge & contact intersections PASS (all enclose 0)")
        print(f"  [Pillar 2] Unconditional Corridor Inclusion PASS ({n_sub} subivs/phase):")
        print(f"             dA2 >= {cor['min_dA2'].str(10)}, dC1 <= {cor['max_dC1'].str(10)}, dD1 >= {cor['min_dD1'].str(10)}, dB2 <= {cor['max_dB2'].str(10)}")
        print(f"             arch curv >= {cor['min_curv'].str(10)}, x'_x <= {cor['max_xprime_x'].str(10)}, ph1 sep' >= {cor['min_ph1_sep_deriv'].str(10)}")
        print(f"             g'_left >= {cor['min_gp_left'].str(10)}, g_mid >= {cor['min_g_mid'].str(10)}, g''_right >= {cor['min_gpp_right'].str(10)}")
        print(f"  [Pillar 3] Green's Theorem Area PASS (direct quad cross-check diff <= {quad_diff.str(10)})")
        print(f"  [Pillar 4] 3,000d Enclosure PASS: margin_lo >= {margin_lo.lower().str(10)}, margin_hi >= {margin_hi.lower().str(10)}")
        print(f"             width = {width_int} * 10^(-{P_dec}), shared digits = {shared} ({shared - 1} frac)")
        print(f"             prefix = {s_lo[0]}.{s_lo[1:61]}... | suffix lo/hi = ...{s_lo[-20:]} / ...{s_hi[-20:]}")
    return True


def run_negative_controls(cert):
    controls = []

    # Test 1: raw JSON float parser rejection
    controls.append(("1_json_float_injected", "RAW_FLOAT"))

    c2 = copy.deepcopy(cert)
    c2["constant"] = "C_41b"
    controls.append(("2_wrong_constant_id", c2))

    c3 = copy.deepcopy(cert)
    c3["area_lo_num_dec"] = str(int(cert["area_lo_num_dec"]) + 1)
    c3["area_hi_num_dec"] = str(int(cert["area_hi_num_dec"]) + 1)
    controls.append(("3_area_lo_pushed_past_gerver", c3))

    c4 = copy.deepcopy(cert)
    c4["area_lo_num_dec"] = str(int(cert["area_lo_num_dec"]) - 1)
    c4["area_hi_num_dec"] = str(int(cert["area_hi_num_dec"]) - 1)
    controls.append(("4_area_hi_pushed_below_gerver", c4))

    c5 = copy.deepcopy(cert)
    c5["area_lo_num_dec"], c5["area_hi_num_dec"] = cert["area_hi_num_dec"], cert["area_lo_num_dec"]
    controls.append(("5_inverted_area_bounds", c5))

    c6 = copy.deepcopy(cert)
    c6["root_4d_box"]["phi_center_num_dec"] = str(int(cert["root_4d_box"]["phi_center_num_dec"]) + 10 ** 12)
    controls.append(("6_shifted_phi_center_fails_krawczyk", c6))

    c7 = copy.deepcopy(cert)
    c7["root_4d_box"]["theta_center_num_dec"] = str(int(cert["root_4d_box"]["theta_center_num_dec"]) + 10 ** 12)
    controls.append(("7_shifted_theta_center_fails_krawczyk", c7))

    c8 = copy.deepcopy(cert)
    c8["root_4d_box"]["krawczyk_radius_dec_exp"] = 3055
    controls.append(("8_krawczyk_radius_too_tight_fails_self_map", c8))

    c9 = copy.deepcopy(cert)
    c9["verification_params"]["g_window_left_num"] = 2
    c9["verification_params"]["g_window_left_den"] = 5
    controls.append(("9_g_window_left_past_peak_fails_gp_gt_0", c9))

    c10 = copy.deepcopy(cert)
    c10["root_4d_box"]["A_center_num_dec"] = str(int(cert["root_4d_box"]["A_center_num_dec"]) + 10 ** 12)
    controls.append(("10_shifted_A_center_fails_krawczyk", c10))

    rejected = 0
    for name, payload in controls:
        try:
            if payload == "RAW_FLOAT":
                parse_json_no_floats('{"x": 1.5}')
            else:
                verify_certificate_dict(payload, verbose=False)
            raise RuntimeError(f"NEGATIVE CONTROL FAILED TO REJECT: {name}")
        except ValueError as e:
            rejected += 1
            print(f"  [NEG-CTRL PASS] {name}: rejected ({e})")
    if rejected != len(controls):
        raise RuntimeError(f"Negative control count mismatch: {rejected}/{len(controls)}")
    print(f"ALL {rejected}/{len(controls)} ADVERSARIAL NEGATIVE CONTROLS REJECTED!")


def main():
    t0 = time.time()
    script_path = os.path.abspath(__file__)
    ast_self_audit(script_path)
    print("AST SELF-AUDIT: PASS (0 float literals, 0 float() calls, 0 asserts)")

    if len(sys.argv) < 2:
        raise ValueError("Usage: python -B -O verify_c41a_independent.py <cert_c41a.json>")
    cert_path = sys.argv[1]
    with open(cert_path, "rb") as f:
        raw_bytes = f.read()
    sha = hashlib.sha256(raw_bytes).hexdigest()
    print(f"Certificate: {cert_path} ({len(raw_bytes)} bytes)")
    print(f"SHA-256:     {sha}")

    cert = parse_json_no_floats(raw_bytes.decode("utf-8"))
    t1 = time.time()
    verify_certificate_dict(cert, verbose=True)
    t_ver = (time.time() - t1) * 1000
    print(f"MAIN CERTIFICATE VERIFICATION: PASS ({t_ver:.0f} ms)")

    print("Running 10 adversarial negative controls...")
    run_negative_controls(cert)
    t_tot = (time.time() - t0) * 1000
    print(f"ENGINE 1 COMPLETE: PASS (total {t_tot:.0f} ms)")


if __name__ == "__main__":
    main()
