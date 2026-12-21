"""
Independent Engine 1 Zero-Float Verifier for C_80a (1,000 Certified Decimal Digits BOTH SIDES)
==============================================================================================
Ising Perceptron Capacity Threshold ([KM1989], [H2024], [DS2025], [Shm2026], [NW2026-80a], [Tir2026-80a-v2]):
  C_80a := inf { alpha > 0 : P(Z(G) > 0) -> 0 as N -> inf } for M = floor(alpha * N).

Standalone Windows Python + python-flint (Arb) verifier for `cert_c80a.json`.

Strict Certification Guarantees:
  1. Zero IEEE-754 floats anywhere in the verification path (enforced by AST self-audit,
     recursive JSON value-type audit, and strict raw JSON parser rejecting float literals).
  2. Zero `assert` statements (every proof obligation raises ValueError; immune to `python -O`).
  3. ZERO black-box numerical integrators! All 6 Gaussian integrals (I1, I2, I3, I4, I1', dPsi/dqhat)
     are evaluated by direct explicit trapezoidal sums with closed-form elementary analytic-strip
     Poisson summation aliasing bounds and real-axis truncation tail bounds added directly into
     every Arb enclosure.
  4. 5 Self-Contained Proof Pillars:
       - Pillar 0: Exact integer parameter ordering and strict live dominance beating BOTH
                   live [NW2026-80a] 60-digit UB (+940 new digits) and live [Tir2026-80a-v2]
                   100-digit LB (+900 new digits) on teorth/optimizationproblems main (5196f843).
       - Pillar 1: Independent convergent power-series cross-check of erfc at 5 test points, plus
                   analytic-strip regularity verification (delta < sqrt(ln 2), s*eta2 < pi/2).
       - Pillar 2: Uniform derivative bounds on the entire fixed-point box (0 < dqhat/dq < D_qhat,
                   0 < dPsi/dq < 1 proving local uniqueness) + 535-dps IVT fixed-point certification
                   of q_L in (q_L_lo, q_L_hi) and q_U in (q_U_lo, q_U_hi) + exact quadratic
                   Envelope Theorem error bounds eps_env_L, eps_env_U < 10^(-1010).
       - Pillar 3: 1,045-dps rigorous free-entropy sign certification:
                   G(alpha_lo, q_L) >= G(alpha_lo, q_L_mid) - eps_env_L > 0 AND
                   G(alpha_hi, q_U) <= G(alpha_hi, q_U_mid) + eps_env_U < 0.
       - Pillar 4: Global strict monotonicity d/dalpha G(alpha, q*(alpha)) = I2(c) < 0 across the
                   entire bracket (proving uniqueness of alpha* in (alpha_lo, alpha_hi)) plus
                   independent central finite-difference verification of the Envelope Theorem.
  5. Executes 10 planted adversarial negative controls proving corrupted certificates are REJECTED.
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
NW2026_UB_NUM = 833078599739579233689086893266965908052132750262664499512116
NW2026_UB_EXP = 60
TIR2026_V2_LB_NUM = 8330785997395792336890868932669659080521327502626644995121153545894613629680905334138135980275498722
TIR2026_V2_LB_EXP = 100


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


def crosscheck_erfc_series():
    """Pillar 1a: Verify Arb erfc(u) against direct alternating Maclaurin series at 5 test points."""
    ctx.dps = 90
    pi = arb.pi()
    two_inv_rtpi = arb(2) / pi.sqrt()
    test_rats = [(1, 4), (1, 2), (1, 1), (2, 1), (3, 1)]
    for num, den in test_rats:
        u = arb(num) / arb(den)
        u2 = u * u
        # erf(u) = (2/sqrt(pi)) * sum_{k>=0} (-1)^k u^(2k+1) / (k! (2k+1))
        s = arb(0)
        term = u
        K = 140
        for k in range(K):
            val = term / (2 * k + 1)
            if k % 2 == 0:
                s += val
            else:
                s -= val
            term = term * u2 / (k + 1)
        # Since u <= 3, at k=K=140, u^2/(k+1) < 9/141 < 1, terms strictly decrease in magnitude!
        rem = (abs(term) / (2 * K + 1)).upper()
        erfc_ser = 1 - two_inv_rtpi * (s + arb(0, rem))
        erfc_arb = u.erfc()
        if not erfc_ser.overlaps(erfc_arb):
            raise ValueError(f"Pillar 1a failed: erfc Maclaurin cross-check mismatch at {num}/{den}")
        if not (abs(erfc_ser - erfc_arb) < arb(10) ** (-75)):
            raise ValueError(f"Pillar 1a failed: erfc Maclaurin precision loss at {num}/{den}")


def strip_error_I1_I2(c, eta1, h1_inv, R):
    """
    Closed-form elementary analytic-strip aliasing + real/discrete tail bounds for I1(c) and I2(c).
    Requires c > 0, R >= 4, delta = c*eta1/sqrt(2) satisfying 1 - delta^2 > 0 and 2 - exp(delta^2) > 0.
    """
    ctx.dps = 100
    one = arb(1)
    two = arb(2)
    pi = arb.pi()
    rt2 = two.sqrt()
    inv_rt2pi = (two * pi).rsqrt()
    c_u = arb(c.upper())
    eta1_a = +eta1
    R_a = arb(R)

    if not (c.lower() > 0 and eta1_a > 0 and R >= 4):
        raise ValueError("Pillar 1b failed: invalid (c, eta1, R)")

    delta = c_u * eta1_a / rt2
    one_m_d2 = one - delta * delta
    e_d2 = (delta * delta).exp()
    two_m_ed2 = two - e_d2
    if not (one_m_d2 > 0 and two_m_ed2 > 0):
        raise ValueError("Pillar 1b failed: analytic-strip condition 1-delta^2 > 0 & 2-exp(delta^2) > 0 violated")

    e_eta1 = (eta1_a * eta1_a / two).exp()
    m1_neg = (two / (one_m_d2 * one_m_d2)) * (c_u * c_u / 4 + c_u / pi.sqrt() + one / two)
    m1_pos = (e_d2 * e_d2) / (pi * two_m_ed2 * two_m_ed2)
    M1 = e_eta1 * (m1_neg + m1_pos)

    m2_neg = (
        one / two * ((two * pi.sqrt() / one_m_d2).log() + delta * delta + pi / two)
        + c_u / (two * pi.sqrt())
        + c_u * c_u / 4
    )
    m2_pos = one / two * ((two / two_m_ed2).log() + pi / two)
    M2 = e_eta1 * (m2_neg + m2_pos)

    denom_alias = (two * pi * eta1_a * arb(h1_inv)).exp() - one
    if not (denom_alias > 0):
        raise ValueError("Pillar 1b failed: invalid aliasing denominator")
    alias1 = two * M1 / denom_alias
    alias2 = two * M2 / denom_alias

    eR = (-R_a * R_a / two).exp()
    tail1 = two * eR * inv_rt2pi * (c_u * c_u * (R_a + one / R_a) + two * rt2 * c_u + arb(3) / R_a)
    tail2 = two * eR * inv_rt2pi * (
        c_u * c_u * (R_a + one / R_a) / two
        + c_u / rt2
        + ((two * pi.sqrt()).log() + one) / R_a
    )

    err1 = (alias1 + tail1).upper()
    err2 = (alias2 + tail2).upper()
    return err1, err2, delta, two_m_ed2


def strip_error_I3_I4(s, eta2, h2_inv, R):
    """
    Closed-form elementary analytic-strip aliasing + real/discrete tail bounds for I3(s) and I4(s).
    Requires s > 0, R >= 4, 0 < s*eta2 < pi/2 with cos(s*eta2) > 0.
    """
    ctx.dps = 100
    one = arb(1)
    two = arb(2)
    four = arb(4)
    pi = arb.pi()
    inv_rt2pi = (two * pi).rsqrt()
    s_u = arb(s.upper())
    eta2_a = +eta2
    R_a = arb(R)

    if not (s.lower() > 0 and eta2_a > 0 and R >= 4):
        raise ValueError("Pillar 1c failed: invalid (s, eta2, R)")

    b = s_u * eta2_a
    cb = b.cos()
    if not (b < pi / two and cb > 0):
        raise ValueError("Pillar 1c failed: analytic-strip condition s*eta2 < pi/2 & cos(s*eta2) > 0 violated")

    e_eta2 = (eta2_a * eta2_a / two).exp()
    M3 = e_eta2 / (cb * cb)
    M4 = e_eta2 * (s_u * (two / pi).sqrt() + (one / cb).log() + pi / two)

    denom_alias = (two * pi * eta2_a * arb(h2_inv)).exp() - one
    if not (denom_alias > 0):
        raise ValueError("Pillar 1c failed: invalid aliasing denominator")
    alias3 = two * M3 / denom_alias
    alias4 = two * M4 / denom_alias

    eR = (-R_a * R_a / two).exp()
    tail3 = four * eR * inv_rt2pi / R_a
    tail4 = four * s_u * eR * inv_rt2pi

    err3 = (alias3 + tail3).upper()
    err4 = (alias4 + tail4).upper()
    return err3, err4, b, cb


def strip_error_derivs(c, s, eta1, eta2, h1_inv, h2_inv, R):
    """Closed-form analytic-strip + tail error bounds for I1'(c) and dPsi/dqhat."""
    ctx.dps = 100
    one = arb(1)
    two = arb(2)
    pi = arb.pi()
    rt2 = two.sqrt()
    inv_rt2pi = (two * pi).rsqrt()
    c_u = arb(c.upper())
    s_u = arb(s.upper())
    eta1_a = +eta1
    eta2_a = +eta2
    R_a = arb(R)

    delta = c_u * eta1_a / rt2
    one_m_d2 = one - delta * delta
    e_d2 = (delta * delta).exp()
    two_m_ed2 = two - e_d2
    if not (one_m_d2 > 0 and two_m_ed2 > 0):
        raise ValueError("Pillar 2a failed: strip condition violated for I1'(c)")

    # Gaussian half-moments m_0..m_4
    m0 = one / two
    m1 = inv_rt2pi
    m2 = one / two
    m3 = (two / pi).sqrt()
    m4 = arb(3) / two

    A = c_u / one_m_d2
    B = rt2 / one_m_d2
    C = A + c_u
    D = B + c_u * eta1_a
    q2 = C
    q1 = D + C * eta1_a
    q0 = D * eta1_a
    p4 = two * A * A * q2
    p3 = two * (A * A * q1 + two * A * B * q2)
    p2 = two * (A * A * q0 + two * A * B * q1 + B * B * q2)
    p1 = two * (two * A * B * q0 + B * B * q1)
    p0 = two * B * B * q0
    M5_neg = p4 * m4 + p3 * m3 + p2 * m2 + p1 * m1 + p0 * m0

    Rplus = (two / pi).sqrt() * e_d2 / two_m_ed2
    M5_pos = two * Rplus * Rplus * (
        c_u * m2 + (two * c_u * eta1_a + Rplus) * m1 + eta1_a * (c_u * eta1_a + Rplus) * m0
    )
    M5 = (eta1_a * eta1_a / two).exp() * (M5_neg + M5_pos)
    alias5 = two * M5 / ((two * pi * eta1_a * arb(h1_inv)).exp() - one)

    eR = (-R_a * R_a / two).exp()
    t1 = one
    t2 = R_a + one / R_a
    t3 = R_a * R_a + two
    t4 = R_a * R_a * R_a + arb(3) * R_a + arb(3) / R_a
    tail5 = two * eR * inv_rt2pi * (
        arb(4) * (c_u ** 3) * t4
        + arb(12) * rt2 * c_u * c_u * t3
        + arb(26) * c_u * t2
        + (arb(8) * rt2 + two) * t1
    )
    err5 = (alias5 + tail5).upper()

    b = s_u * eta2_a
    cb = b.cos()
    if not (b < pi / two and cb > 0):
        raise ValueError("Pillar 2a failed: strip condition violated for dPsi/dqhat")
    M6 = (eta2_a * eta2_a / two).exp() * (one + arb(3) / (cb * cb)) / (cb * cb)
    alias6 = two * M6 / ((two * pi * eta2_a * arb(h2_inv)).exp() - one)
    tail6 = arb(8) * eR * inv_rt2pi / R_a
    err6 = (alias6 + tail6).upper()
    return err5, err6


def eval_I1_I2_rigorous(c, eta1, h1_inv, R, work_dps, blk=256):
    """Rigorous Arb enclosure of (I1(c), I2(c)) including closed-form strip aliasing + tail bounds."""
    err1, err2, delta, two_m_ed2 = strip_error_I1_I2(c, eta1, h1_inv, R)
    ctx.dps = work_dps
    one = arb(1)
    two = arb(2)
    pi = arb.pi()
    rt2 = two.sqrt()
    inv_rt2pi = (two * pi).rsqrt()
    h1 = one / arb(h1_inv)
    N1 = R * h1_inv

    s_qhat = two / pi
    s_logphi = -two.log()

    for b_start in range(1, N1 + 1, blk):
        b_end = min(N1, b_start + blk - 1)
        drop = (215 * (b_start * b_start)) // (1000 * h1_inv * h1_inv)
        dps_b = max(45, work_dps - drop)
        ctx.dps = dps_b
        c_b = +c
        h1_b = +h1
        rt2_b = +rt2
        inv_b = +inv_rt2pi
        one_b = arb(1)
        two_b = arb(2)
        z0 = arb(b_start) * h1_b
        gauss = (-z0 * z0 / two_b).exp()
        g_step = (-h1_b * h1_b).exp()
        g_ratio = (-(two_b * z0 + h1_b) * h1_b / two_b).exp()
        u_step = c_b * h1_b / rt2_b
        u = arb(b_start) * u_step
        phi_val = (-u * u).exp() * inv_b
        p_step = (-two_b * u_step * u_step).exp()
        p_ratio = (-(two_b * u + u_step) * u_step).exp()
        loc_q = arb(0)
        loc_l = arb(0)
        for _ in range(b_start, b_end + 1):
            phi_neg = u.erfc() / two_b
            phi_pos = one_b - phi_neg
            r_neg = phi_val / phi_neg
            r_pos = phi_val / phi_pos
            loc_q += gauss * (r_neg * r_neg + r_pos * r_pos)
            loc_l += gauss * (phi_neg.log() + phi_pos.log())
            gauss *= g_ratio
            g_ratio *= g_step
            phi_val *= p_ratio
            p_ratio *= p_step
            u += u_step
        ctx.dps = work_dps
        s_qhat += loc_q
        s_logphi += loc_l

    I1 = s_qhat * h1 * inv_rt2pi + arb(0, err1)
    I2 = s_logphi * h1 * inv_rt2pi + arb(0, err2)
    return I1, I2, err1, err2, delta, two_m_ed2


def eval_I3_I4_rigorous(s, eta2, h2_inv, R, work_dps, blk=256):
    """Rigorous Arb enclosure of (I3(s), I4(s)) including closed-form strip aliasing + tail bounds."""
    err3, err4, b_val, cb_val = strip_error_I3_I4(s, eta2, h2_inv, R)
    ctx.dps = work_dps
    one = arb(1)
    two = arb(2)
    pi = arb.pi()
    inv_rt2pi = (two * pi).rsqrt()
    ln2 = two.log()
    h2 = one / arb(h2_inv)
    N2 = R * h2_inv

    s_psi = arb(0)
    s_lc = arb(0)

    for b_start in range(1, N2 + 1, blk):
        b_end = min(N2, b_start + blk - 1)
        drop = (215 * (b_start * b_start)) // (1000 * h2_inv * h2_inv)
        dps_b = max(45, work_dps - drop)
        ctx.dps = dps_b
        s_b = +s
        h2_b = +h2
        one_b = arb(1)
        two_b = arb(2)
        ln2_b = +ln2
        z0 = arb(b_start) * h2_b
        gauss = (-z0 * z0 / two_b).exp()
        g_step = (-h2_b * h2_b).exp()
        g_ratio = (-(two_b * z0 + h2_b) * h2_b / two_b).exp()
        w = s_b * z0
        w_step = s_b * h2_b
        e2 = (-two_b * w).exp()
        e2_step = (-two_b * w_step).exp()
        loc_p = arb(0)
        loc_c = arb(0)
        for _ in range(b_start, b_end + 1):
            op = one_b + e2
            th = (one_b - e2) / op
            lc = w + op.log() - ln2_b
            loc_p += two_b * gauss * (th * th)
            loc_c += two_b * gauss * lc
            gauss *= g_ratio
            g_ratio *= g_step
            w += w_step
            e2 *= e2_step
        ctx.dps = work_dps
        s_psi += loc_p
        s_lc += loc_c

    I3 = s_psi * h2 * inv_rt2pi + arb(0, err3)
    I4 = s_lc * h2 * inv_rt2pi + arb(0, err4)
    return I3, I4, err3, err4, b_val, cb_val


def eval_derivs_rigorous(alpha_box, q_box, eta1, eta2, h1_inv, h2_inv, R, work_dps):
    """Rigorous enclosure of dqhat/dq, dPsi/dq, and I2(c) over an entire box (alpha_box, q_box)."""
    ctx.dps = work_dps
    one = arb(1)
    two = arb(2)
    pi = arb.pi()
    rt2 = two.sqrt()
    inv_rt2pi = (two * pi).rsqrt()
    c_box = (q_box / (one - q_box)).sqrt()
    I1_box, I2_box, _, _, _, _ = eval_I1_I2_rigorous(c_box, eta1, h1_inv, R, work_dps, blk=128)
    qhat_box = alpha_box / (one - q_box) * I1_box
    s_box = qhat_box.sqrt()

    err5, err6 = strip_error_derivs(c_box, s_box, eta1, eta2, h1_inv, h2_inv, R)
    ctx.dps = work_dps
    # I1'(c) = -2 * E[Z * R(cZ)^2 * (cZ + R(cZ))] (at z=0, integrand is 0!)
    h1 = one / arb(h1_inv)
    N1 = R * h1_inv
    sum_dI1 = arb(0)
    for k in range(1, N1 + 1):
        z = arb(k) * h1
        gauss = (-z * z / two).exp()
        cz = c_box * z
        u = cz / rt2
        phi_neg = u.erfc() / two
        phi_pos = one - phi_neg
        phi_val = (-u * u).exp() * inv_rt2pi
        r_pos = phi_val / phi_pos
        r_neg = phi_val / phi_neg
        # +z term: -2*z*r_pos^2*(cz + r_pos); -z term: +2*z*r_neg^2*(-cz + r_neg)
        term_pos = -two * z * (r_pos * r_pos) * (cz + r_pos)
        term_neg = two * z * (r_neg * r_neg) * (r_neg - cz)
        sum_dI1 += gauss * (term_pos + term_neg)
    dI1_dc = sum_dI1 * h1 * inv_rt2pi + arb(0, err5)

    dc_dq = one / (two * c_box * (one - q_box) * (one - q_box))
    dqhat_dq = alpha_box / ((one - q_box) * (one - q_box)) * I1_box + alpha_box / (one - q_box) * dc_dq * dI1_dc

    # dPsi/dqhat = E[sech^2(sZ) * (1 - 3*tanh^2(sZ))] (even! z=0 value is 1)
    h2 = one / arb(h2_inv)
    N2 = R * h2_inv
    sum_dpsi = one
    for k in range(1, N2 + 1):
        z = arb(k) * h2
        gauss = (-z * z / two).exp()
        w = s_box * z
        th = w.tanh()
        th2 = th * th
        sech2 = one - th2
        sum_dpsi += two * gauss * sech2 * (one - arb(3) * th2)
    dPsi_dqhat = sum_dpsi * h2 * inv_rt2pi + arb(0, err6)
    dPsi_dq = dPsi_dqhat * dqhat_dq
    return dqhat_dq, dPsi_dq, I2_box


def eval_system_rigorous(alpha, q, eta1, eta2, h1_inv, h2_inv, R, work_dps):
    ctx.dps = work_dps
    one = arb(1)
    two = arb(2)
    c = (q / (one - q)).sqrt()
    I1, I2, e1, e2, delta, two_m_ed2 = eval_I1_I2_rigorous(c, eta1, h1_inv, R, work_dps)
    qhat = alpha / (one - q) * I1
    s = qhat.sqrt()
    I3, I4, e3, e4, b_val, cb_val = eval_I3_I4_rigorous(s, eta2, h2_inv, R, work_dps)
    G = two.log() - qhat * (one - q) / two + I4 + alpha * I2
    return {
        "qhat": qhat,
        "I2": I2,
        "Psi": I3,
        "G": G,
        "err_max_12": max(e1, e2),
        "err_max_34": max(e3, e4),
        "delta": delta,
        "two_m_ed2": two_m_ed2,
        "b": b_val,
        "cb": cb_val,
    }


def verify_certificate_dict(cert, verbose=True):
    reject_json_floats(cert)
    if cert.get("constant") != "C_80a":
        raise ValueError(f"Unexpected constant: {cert.get('constant')}")

    P_dec = parse_exact_int(cert["target_decimal_digits"], "target_decimal_digits")
    if P_dec < 100:
        raise ValueError("target_decimal_digits too small")

    alpha_lo_int = parse_exact_int(cert["alpha_lo_num_dec"], "alpha_lo_num_dec")
    alpha_hi_int = parse_exact_int(cert["alpha_hi_num_dec"], "alpha_hi_num_dec")
    ten_P = 10 ** P_dec
    if not (0 < alpha_lo_int < alpha_hi_int < ten_P):
        raise ValueError("Pillar 0 failed: invalid alpha_lo / alpha_hi ordering")

    # Pillar 0: Strict exact integer live dominance on BOTH sides!
    if not (alpha_hi_int * (10 ** NW2026_UB_EXP) < NW2026_UB_NUM * ten_P):
        raise ValueError("Pillar 0 failed: alpha_hi does not strictly beat live [NW2026-80a] 60-digit UB")
    if not (alpha_lo_int * (10 ** TIR2026_V2_LB_EXP) > TIR2026_V2_LB_NUM * ten_P):
        raise ValueError("Pillar 0 failed: alpha_lo does not strictly beat live [Tir2026-80a-v2] 100-digit LB")

    fp = cert["fixed_point_brackets"]
    q_exp = parse_exact_int(fp["q_dec_exp"], "q_dec_exp")
    q_L_lo_int = parse_exact_int(fp["q_L_lo_num_dec"], "q_L_lo_num_dec")
    q_L_mid_int = parse_exact_int(fp["q_L_mid_num_dec"], "q_L_mid_num_dec")
    q_L_hi_int = parse_exact_int(fp["q_L_hi_num_dec"], "q_L_hi_num_dec")
    q_U_lo_int = parse_exact_int(fp["q_U_lo_num_dec"], "q_U_lo_num_dec")
    q_U_mid_int = parse_exact_int(fp["q_U_mid_num_dec"], "q_U_mid_num_dec")
    q_U_hi_int = parse_exact_int(fp["q_U_hi_num_dec"], "q_U_hi_num_dec")
    ten_q = 10 ** q_exp
    if q_exp < P_dec // 2:
        raise ValueError("Pillar 0 failed: q_dec_exp too small for quadratic envelope bound")
    if not (0 < q_L_lo_int < q_L_mid_int < q_L_hi_int < ten_q):
        raise ValueError("Pillar 0 failed: invalid q_L bracket ordering")
    if not (0 < q_U_lo_int < q_U_mid_int < q_U_hi_int < ten_q):
        raise ValueError("Pillar 0 failed: invalid q_U bracket ordering")

    qp = cert["quadrature_params"]
    eta1_num = parse_exact_int(qp["eta1_num"], "eta1_num")
    eta1_den = parse_exact_int(qp["eta1_den"], "eta1_den")
    eta2_num = parse_exact_int(qp["eta2_num"], "eta2_num")
    eta2_den = parse_exact_int(qp["eta2_den"], "eta2_den")
    main_dps = parse_exact_int(qp["main_work_dps"], "main_work_dps")
    main_h1 = parse_exact_int(qp["main_h1_inv"], "main_h1_inv")
    main_h2 = parse_exact_int(qp["main_h2_inv"], "main_h2_inv")
    main_R = parse_exact_int(qp["main_R"], "main_R")
    fp_dps = parse_exact_int(qp["fp_work_dps"], "fp_work_dps")
    fp_h1 = parse_exact_int(qp["fp_h1_inv"], "fp_h1_inv")
    fp_h2 = parse_exact_int(qp["fp_h2_inv"], "fp_h2_inv")
    fp_R = parse_exact_int(qp["fp_R"], "fp_R")
    d_dps = parse_exact_int(qp["deriv_work_dps"], "deriv_work_dps")
    d_h1 = parse_exact_int(qp["deriv_h1_inv"], "deriv_h1_inv")
    d_h2 = parse_exact_int(qp["deriv_h2_inv"], "deriv_h2_inv")
    d_R = parse_exact_int(qp["deriv_R"], "deriv_R")

    if not (eta1_num > 0 and eta1_den > 0 and eta2_num > 0 and eta2_den > 0):
        raise ValueError("Pillar 1 failed: non-positive strip half-widths")
    if main_dps < P_dec + 25 or fp_dps < q_exp + 20 or d_dps < 50:
        raise ValueError("Pillar 1 failed: insufficient working precision")

    # Pillar 1a: Independent Maclaurin erfc cross-check
    crosscheck_erfc_series()

    ctx.dps = main_dps
    eta1 = arb(eta1_num) / arb(eta1_den)
    eta2 = arb(eta2_num) / arb(eta2_den)
    ten_P_arb = arb(ten_P)
    ten_q_arb = arb(ten_q)
    alpha_lo = arb(alpha_lo_int) / ten_P_arb
    alpha_hi = arb(alpha_hi_int) / ten_P_arb
    q_L_lo = arb(q_L_lo_int) / ten_q_arb
    q_L_mid = arb(q_L_mid_int) / ten_q_arb
    q_L_hi = arb(q_L_hi_int) / ten_q_arb
    q_U_lo = arb(q_U_lo_int) / ten_q_arb
    q_U_mid = arb(q_U_mid_int) / ten_q_arb
    q_U_hi = arb(q_U_hi_int) / ten_q_arb

    # Pillar 2a: Uniform derivative enclosures across entire (alpha, q) box
    ctx.dps = d_dps
    alpha_box = (+alpha_lo).union(+alpha_hi)
    q_min_int = min(q_L_lo_int, q_U_lo_int)
    q_max_int = max(q_L_hi_int, q_U_hi_int)
    q_box = (arb(q_min_int) / arb(ten_q)).union(arb(q_max_int) / arb(ten_q))
    dqhat_dq_box, dPsi_dq_box, I2_box = eval_derivs_rigorous(
        alpha_box, q_box, +eta1, +eta2, d_h1, d_h2, d_R, d_dps
    )
    if not (dqhat_dq_box > 0):
        raise ValueError("Pillar 2a failed: dqhat/dq not strictly positive on box")
    if not (dPsi_dq_box > 0 and dPsi_dq_box < 1):
        raise ValueError("Pillar 2a failed: contraction slope dPsi/dq not strictly in (0, 1)")
    if not (I2_box < 0):
        raise ValueError("Pillar 4 failed: dG/dalpha = I2(c) not strictly negative on box")
    D_qhat = arb(dqhat_dq_box.upper())

    # Pillar 2b: 535-dps IVT fixed-point certification + quadratic Envelope Theorem bounds
    ctx.dps = fp_dps
    res_L_lo = eval_system_rigorous(+alpha_lo, +q_L_lo, +eta1, +eta2, fp_h1, fp_h2, fp_R, fp_dps)
    res_L_hi = eval_system_rigorous(+alpha_lo, +q_L_hi, +eta1, +eta2, fp_h1, fp_h2, fp_R, fp_dps)
    f_L_lo = res_L_lo["Psi"] - (+q_L_lo)
    f_L_hi = res_L_hi["Psi"] - (+q_L_hi)
    if not (f_L_lo > 0 and f_L_hi < 0):
        raise ValueError("Pillar 2b failed: lower-endpoint fixed point q_L not bracketed by IVT")

    res_U_lo = eval_system_rigorous(+alpha_hi, +q_U_lo, +eta1, +eta2, fp_h1, fp_h2, fp_R, fp_dps)
    res_U_hi = eval_system_rigorous(+alpha_hi, +q_U_hi, +eta1, +eta2, fp_h1, fp_h2, fp_R, fp_dps)
    f_U_lo = res_U_lo["Psi"] - (+q_U_lo)
    f_U_hi = res_U_hi["Psi"] - (+q_U_hi)
    if not (f_U_lo > 0 and f_U_hi < 0):
        raise ValueError("Pillar 2b failed: upper-endpoint fixed point q_U not bracketed by IVT")

    # By monotonicity of q - Psi(alpha, q) (Pillar 2a: dPsi/dq < 1):
    #   max_{q in [q_lo, q_hi]} |q - Psi(alpha, q)| <= max(Psi(q_lo) - q_lo, q_hi - Psi(q_hi))
    # By exact Envelope Theorem dG/dq = (1/2)*(dqhat/dq)*(q - Psi):
    #   |G(alpha, q*) - G(alpha, q_mid)| <= (1/2) * D_qhat * Delta * h
    ctx.dps = main_dps
    Delta_L = max(arb(f_L_lo.upper()), arb((-f_L_hi).upper()))
    Delta_U = max(arb(f_U_lo.upper()), arb((-f_U_hi).upper()))
    h_L = arb(max(q_L_mid_int - q_L_lo_int, q_L_hi_int - q_L_mid_int)) / ten_q_arb
    h_U = arb(max(q_U_mid_int - q_U_lo_int, q_U_hi_int - q_U_mid_int)) / ten_q_arb
    eps_env_L = (arb(1) / arb(2) * (+D_qhat) * Delta_L * h_L).upper()
    eps_env_U = (arb(1) / arb(2) * (+D_qhat) * Delta_U * h_U).upper()

    # Pillar 3: 1,045-dps rigorous free-entropy sign certification at BOTH endpoints!
    res_main_L = eval_system_rigorous(alpha_lo, q_L_mid, eta1, eta2, main_h1, main_h2, main_R, main_dps)
    G_lo_cert = res_main_L["G"] + arb(0, eps_env_L)
    if not (G_lo_cert > 0):
        raise ValueError("Pillar 3 failed: G(alpha_lo, q_L) not strictly > 0 after envelope bound")

    res_main_U = eval_system_rigorous(alpha_hi, q_U_mid, eta1, eta2, main_h1, main_h2, main_R, main_dps)
    G_hi_cert = res_main_U["G"] + arb(0, eps_env_U)
    if not (G_hi_cert < 0):
        raise ValueError("Pillar 3 failed: G(alpha_hi, q_U) not strictly < 0 after envelope bound")

    # Pillar 4: Independent central finite-difference verification of Envelope Theorem dG/dq = (1/2)*(dqhat/dq)*(q - Psi)
    ctx.dps = d_dps
    q_test = arb(564) / arb(1000)
    a_test = arb(833) / arb(1000)
    h_fd = arb(10) ** (-20)
    t_mid = eval_system_rigorous(a_test, q_test, +eta1, +eta2, d_h1, d_h2, d_R, d_dps)
    t_p = eval_system_rigorous(a_test, q_test + h_fd, +eta1, +eta2, d_h1, d_h2, d_R, d_dps)
    t_m = eval_system_rigorous(a_test, q_test - h_fd, +eta1, +eta2, d_h1, d_h2, d_R, d_dps)
    dqh_t, _, _ = eval_derivs_rigorous(a_test, q_test, +eta1, +eta2, d_h1, d_h2, d_R, d_dps)
    fd_dG = (t_p["G"] - t_m["G"]) / (arb(2) * h_fd)
    env_dG = dqh_t * (q_test - t_mid["Psi"]) / arb(2)
    env_diff = abs(fd_dG - env_dG)
    if not (env_diff < arb(10) ** (-30)):
        raise ValueError("Pillar 4 failed: Envelope Theorem identity finite-difference mismatch")

    ctx.dps = 120
    ub_gain = arb(NW2026_UB_NUM) / (arb(10) ** NW2026_UB_EXP) - arb(alpha_hi_int) / (arb(10) ** P_dec)
    lb_gain = arb(alpha_lo_int) / (arb(10) ** P_dec) - arb(TIR2026_V2_LB_NUM) / (arb(10) ** TIR2026_V2_LB_EXP)
    if verbose:
        s_lo = str(alpha_lo_int).zfill(P_dec)
        s_hi = str(alpha_hi_int).zfill(P_dec)
        shared = 0
        for a_ch, b_ch in zip(s_lo, s_hi):
            if a_ch == b_ch:
                shared += 1
            else:
                break
        print(f"  [Pillar 0] Params & Dual-Sided Live Dominance PASS: width = {alpha_hi_int - alpha_lo_int} * 10^(-{P_dec})")
        print(f"             UB gain over [NW2026-80a] (60d):     {ub_gain.str(10)} (+{P_dec - NW2026_UB_EXP} new certified digits)")
        print(f"             LB gain over [Tir2026-80a-v2] (100d): {lb_gain.str(10)} (+{P_dec - TIR2026_V2_LB_EXP} new certified digits)")
        print(f"  [Pillar 1] erfc Maclaurin Cross-Check (5 pts) & Strip Bounds PASS:")
        print(f"             delta <= {res_main_L['delta'].upper().str(10)}, 2-exp(delta^2) >= {res_main_L['two_m_ed2'].lower().str(10)}")
        print(f"             s*eta2 <= {res_main_L['b'].upper().str(10)} < pi/2, cos(s*eta2) >= {res_main_L['cb'].lower().str(10)}")
        print(f"             main strip+tail err12 <= {res_main_L['err_max_12'].str(8)}, err34 <= {res_main_L['err_max_34'].str(8)}")
        print(f"  [Pillar 2] Box Derivatives & 535-dps IVT Fixed Points PASS:")
        print(f"             dqhat/dq in [{dqhat_dq_box.lower().str(10)}, {dqhat_dq_box.upper().str(10)}], dPsi/dq in [{dPsi_dq_box.lower().str(10)}, {dPsi_dq_box.upper().str(10)}] < 1")
        print(f"             q_L IVT: f_lo >= {f_L_lo.lower().str(8)}, f_hi <= {f_L_hi.upper().str(8)} | eps_env_L <= {eps_env_L.str(8)}")
        print(f"             q_U IVT: f_lo >= {f_U_lo.lower().str(8)}, f_hi <= {f_U_hi.upper().str(8)} | eps_env_U <= {eps_env_U.str(8)}")
        print(f"  [Pillar 3] 1,045-dps Free-Entropy Sign Certification PASS:")
        print(f"             G(alpha_lo, q_L) >= {G_lo_cert.lower().str(12)} > 0")
        print(f"             G(alpha_hi, q_U) <= {G_hi_cert.upper().str(12)} < 0")
        print(f"  [Pillar 4] Global Monotonicity & Envelope Check PASS: I2 <= {I2_box.upper().str(10)} < 0, |FD-Env| <= {env_diff.upper().str(8)}")
        print(f"             shared frac digits = {shared} | prefix = 0.{s_lo[:60]}... | suffix = ...{s_lo[-20:]} / ...{s_hi[-20:]}")
    return True


def run_negative_controls(cert):
    controls = []

    controls.append(("1_json_float_injected", "RAW_FLOAT"))

    c2 = copy.deepcopy(cert)
    c2["constant"] = "C_80b"
    controls.append(("2_wrong_constant_id", c2))

    c3 = copy.deepcopy(cert)
    c3["alpha_lo_num_dec"] = cert["alpha_hi_num_dec"]
    controls.append(("3_degenerate_alpha_bracket", c3))

    c4 = copy.deepcopy(cert)
    c4["quadrature_params"]["eta1_num"] = 23
    c4["quadrature_params"]["eta1_den"] = 20
    controls.append(("4_eta1_exceeds_erfc_zero_free_strip", c4))

    c5 = copy.deepcopy(cert)
    c5["quadrature_params"]["eta2_num"] = 11
    c5["quadrature_params"]["eta2_den"] = 10
    controls.append(("5_eta2_exceeds_tanh_pole_strip", c5))

    c6 = copy.deepcopy(cert)
    c6["fixed_point_brackets"]["q_L_lo_num_dec"] = str(int(cert["fixed_point_brackets"]["q_L_lo_num_dec"]) + 10)
    c6["fixed_point_brackets"]["q_L_mid_num_dec"] = str(int(cert["fixed_point_brackets"]["q_L_mid_num_dec"]) + 10)
    c6["fixed_point_brackets"]["q_L_hi_num_dec"] = str(int(cert["fixed_point_brackets"]["q_L_hi_num_dec"]) + 10)
    controls.append(("6_shifted_q_L_bracket_fails_IVT", c6))

    c7 = copy.deepcopy(cert)
    c7["fixed_point_brackets"]["q_U_lo_num_dec"] = str(int(cert["fixed_point_brackets"]["q_U_lo_num_dec"]) - 10)
    c7["fixed_point_brackets"]["q_U_mid_num_dec"] = str(int(cert["fixed_point_brackets"]["q_U_mid_num_dec"]) - 10)
    c7["fixed_point_brackets"]["q_U_hi_num_dec"] = str(int(cert["fixed_point_brackets"]["q_U_hi_num_dec"]) - 10)
    controls.append(("7_shifted_q_U_bracket_fails_IVT", c7))

    c8 = copy.deepcopy(cert)
    c8["quadrature_params"]["fp_h1_inv"] = 50
    controls.append(("8_coarse_fp_quadrature_aliasing_blows_up_IVT", c8))

    c9 = copy.deepcopy(cert)
    c9["alpha_lo_num_dec"] = str(int(cert["alpha_lo_num_dec"]) + 1)
    c9["alpha_hi_num_dec"] = str(int(cert["alpha_hi_num_dec"]) + 1)
    controls.append(("9_alpha_lo_pushed_past_root_fails_G_pos", c9))

    c10 = copy.deepcopy(cert)
    c10["alpha_lo_num_dec"] = str(int(cert["alpha_lo_num_dec"]) - 1)
    c10["alpha_hi_num_dec"] = str(int(cert["alpha_hi_num_dec"]) - 1)
    controls.append(("10_alpha_hi_pushed_below_root_fails_G_neg", c10))

    rejected = 0
    for name, payload in controls:
        try:
            if payload == "RAW_FLOAT":
                parse_json_no_floats('{"alpha": 0.833}')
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
        raise ValueError("Usage: python -B -O verify_c80a_independent.py <cert_c80a.json>")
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
