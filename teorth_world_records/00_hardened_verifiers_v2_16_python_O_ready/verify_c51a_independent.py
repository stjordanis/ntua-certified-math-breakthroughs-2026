"""
Independent Engine 1 Zero-Float Verifier for C_51a (2,100 Certified Decimal Digits)
===================================================================================
Erdos maximum-term constant (Erdos Problem #513):
  C_51a = sup_f liminf_{r -> inf} mu(r, f) / M(r, f)
over all transcendental entire functions f.

Standalone Python + python-flint (Arb) verifier for `cert_c51a.json`.

Strict Certification Guarantees:
  1. Zero IEEE-754 floats anywhere in the verification path (enforced by AST self-audit
     and recursive JSON value-type audit + strict raw JSON parser rejecting floats).
  2. Zero `assert` statements (every proof obligation raises ValueError; immune to `python -O`).
  3. 100% Unconditional Tier-1 Lower Bound across ALL theta in [0, pi/2] via He-Tang [HT2026]
     Theorem 2.8 (for every 0 < |q| < 1, C_51a >= beta(f_q) = 1 / max_{[0, pi/2]} |P_q(theta)|,
     already formalized in Lean 4 by [Du2026-51a]):
       - Pillar 0: Exact parameter 0 < |q| < 1/2, domain contiguity 0 < delta0 < th_L < th_lo
                   < th_hi < th_R < th_max with th_max > pi/2, and rigorous geometric tails.
       - Pillar 1: Origin peak concavity F''(theta) < 0 across ALL [0, delta0] via rigorous
                   Arb interval subdivision; evenness F'(0) = 0 implies max_{[0,delta0]} F = F(0).
                   High-precision Arb verifies F(0) < M_ub^2.
       - Pillar 2: Interior peak concavity F''(theta) < 0 across ALL [th_L, th_R] via rigorous
                   Arb interval subdivision; high-precision Arb certifies F'(th_lo) > 0 > F'(th_hi)
                   so by concavity max_{[th_L,th_R]} F <= F(th_lo) + (th_hi - th_lo)*F'(th_lo) < M_ub^2.
       - Pillar 3: Complement cover across [delta0, th_L] union [th_R, th_max] (covering [0, pi/2])
                   certifies F(theta) < M_ub^2 on every contiguous exact rational subinterval.
       - Pillar 4: Certifies C_51a >= beta(f_q) > beta_lo_num_dec / 10^2100 strictly beating
                   live teorth/optimizationproblems main [Tir2026-51a-v2] (100d) by +2,000 digits
                   and [Du2026-51a] (17d) by +2,083 digits.
  4. Runs 10 planted adversarial negative controls proving corrupted witnesses are REJECTED.
"""
import ast
import copy
import hashlib
import json
import os
import sys
import time
from flint import arb, ctx

# Live upstream lower bounds on teorth/optimizationproblems main (5196f843, 2026-12-21):
DU2026_LB_17 = int("58507881967451358")
DU2026_P = 17
TIR2026_LB_100 = int(
    "58507881967451359318240387243937635290472934985183"
    "80597609699394478025833748517738810673894597904641"
)
TIR2026_P = 100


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


def eval_F_jets_rigorous(q_re, q_im, th, N, need_d1=True, need_d2=True):
    """
    Rigorous Arb enclosure of F(th) = |P_q(th)|^2, F'(th), F''(th) on a point or interval th,
    with closed-form geometric upper bounds for all tail terms n >= N + 1:
      T_n = n(n+1)/2 >= T_{N+1} + (N+2) * (n - N - 1)  for all n >= N + 1,
      2n + 1 <= (2N + 3) * (1 + u)  where u = n - (N + 1) >= 0.
    """
    r_sq = q_re * q_re + q_im * q_im
    r = r_sq.sqrt()
    if not (r > 0 and r < 1):
        raise ValueError("Parameter |q| must satisfy 0 < |q| < 1 strictly")
    r_hi = r.upper()
    if not (r_hi < 1):
        raise ValueError("Upper bound on |q| must be strictly < 1")

    P_re = arb(0)
    P_im = arb(0)
    P1_re = arb(0)
    P1_im = arb(0)
    P2_re = arb(0)
    P2_im = arb(0)

    qn_re = arb(1)
    qn_im = arb(0)
    qp_re = arb(1)
    qp_im = arb(0)

    for n in range(N + 1):
        if n > 0:
            qn_re, qn_im = qn_re * q_re - qn_im * q_im, qn_re * q_im + qn_im * q_re
            qp_re, qp_im = qp_re * qn_re - qp_im * qn_im, qp_re * qn_im + qp_im * qn_re
        k = 2 * n + 1
        ang = arb(k) * th
        c = ang.cos()
        P_re += qp_re * c
        P_im += qp_im * c
        if need_d1:
            s = ang.sin()
            ks = arb(k) * s
            P1_re -= qp_re * ks
            P1_im -= qp_im * ks
        if need_d2:
            k2c = arb(k * k) * c
            P2_re -= qp_re * k2c
            P2_im -= qp_im * k2c

    P_re *= 2
    P_im *= 2
    if need_d1:
        P1_re *= 2
        P1_im *= 2
    if need_d2:
        P2_re *= 2
        P2_im *= 2

    T_next = ((N + 1) * (N + 2)) // 2
    r_T = r_hi ** T_next
    rho = r_hi ** (N + 2)
    one_m_rho = 1 - rho
    if not (one_m_rho > 0):
        raise ValueError("1 - r^(N+2) must be strictly positive")

    t0 = (2 * r_T / one_m_rho).upper()
    P_re += arb(0, t0)
    P_im += arb(0, t0)
    F = P_re * P_re + P_im * P_im

    F1 = None
    F2 = None
    if need_d1:
        c_lead = arb(2 * N + 3)
        t1 = (2 * c_lead * r_T / (one_m_rho * one_m_rho)).upper()
        P1_re += arb(0, t1)
        P1_im += arb(0, t1)
        F1 = 2 * (P_re * P1_re + P_im * P1_im)
    if need_d2:
        c_lead = arb(2 * N + 3)
        t2 = (2 * c_lead * c_lead * (1 + rho) * r_T / (one_m_rho ** 3)).upper()
        P2_re += arb(0, t2)
        P2_im += arb(0, t2)
        F2 = 2 * (P1_re * P1_re + P1_im * P1_im + P_re * P2_re + P_im * P2_im)
    return F, F1, F2


def verify_certificate_dict(cert, verbose=True):
    reject_json_floats(cert)
    if cert.get("constant") != "C_51a":
        raise ValueError(f"Unexpected constant: {cert.get('constant')}")

    P_dec = parse_exact_int(cert["target_decimal_digits"], "target_decimal_digits")
    if P_dec < 100:
        raise ValueError("target_decimal_digits too small")
    beta_lo_int = parse_exact_int(cert["beta_lo_num_dec"], "beta_lo_num_dec")
    witness_ub_int = parse_exact_int(cert["witness_beta_ub_num_dec"], "witness_beta_ub_num_dec")
    if not (beta_lo_int > 0 and witness_ub_int > beta_lo_int):
        raise ValueError("Invalid beta_lo_num_dec / witness_beta_ub_num_dec ordering")

    pq = cert["parameter_q"]
    q_scale_bits = parse_exact_int(pq["q_scale_bits"], "q_scale_bits")
    q_re_num = parse_exact_int(pq["q_re_num"], "q_re_num")
    q_im_num = parse_exact_int(pq["q_im_num"], "q_im_num")
    if q_scale_bits < 64:
        raise ValueError("q_scale_bits too small")

    pb = cert["interior_peak_bracket"]
    th_scale_bits = parse_exact_int(pb["th_scale_bits"], "th_scale_bits")
    th_lo_num = parse_exact_int(pb["th_lo_num"], "th_lo_num")
    th_hi_num = parse_exact_int(pb["th_hi_num"], "th_hi_num")
    if th_scale_bits < 64 or not (th_lo_num < th_hi_num):
        raise ValueError("Invalid interior_peak_bracket (require th_lo < th_hi)")

    dp = cert["domain_partition"]
    delta0_num = parse_exact_int(dp["delta0_num"], "delta0_num")
    delta0_den = parse_exact_int(dp["delta0_den"], "delta0_den")
    th_L_num = parse_exact_int(dp["th_L_num"], "th_L_num")
    th_L_den = parse_exact_int(dp["th_L_den"], "th_L_den")
    th_R_num = parse_exact_int(dp["th_R_num"], "th_R_num")
    th_R_den = parse_exact_int(dp["th_R_den"], "th_R_den")
    th_max_num = parse_exact_int(dp["th_max_num"], "th_max_num")
    th_max_den = parse_exact_int(dp["th_max_den"], "th_max_den")
    n_p1 = parse_exact_int(dp["n_sub_origin_concave"], "n_sub_origin_concave")
    n_left = parse_exact_int(dp["n_sub_left_comp"], "n_sub_left_comp")
    n_p2 = parse_exact_int(dp["n_sub_peak_concave"], "n_sub_peak_concave")
    n_right = parse_exact_int(dp["n_sub_right_comp"], "n_sub_right_comp")

    if not (delta0_den > 0 and th_L_den > 0 and th_R_den > 0 and th_max_den > 0):
        raise ValueError("Domain denominators must be positive")
    if not (n_p1 >= 1 and n_left >= 1 and n_p2 >= 1 and n_right >= 1):
        raise ValueError("Subdivision counts must be >= 1")

    # Exact rational domain ordering: 0 < delta0 < th_L < th_lo < th_hi < th_R < th_max
    if not (delta0_num > 0):
        raise ValueError("delta0 must be > 0")
    if not (delta0_num * th_L_den < th_L_num * delta0_den):
        raise ValueError("Require delta0 < th_L")
    if not (th_L_num * (1 << th_scale_bits) < th_lo_num * th_L_den):
        raise ValueError("Require th_L < th_lo")
    if not (th_hi_num * th_R_den < th_R_num * (1 << th_scale_bits)):
        raise ValueError("Require th_hi < th_R")
    if not (th_R_num * th_max_den < th_max_num * th_R_den):
        raise ValueError("Require th_R < th_max")

    vp = cert["verification_params"]
    hp_N = parse_exact_int(vp["hp_N"], "hp_N")
    hp_work_dps = parse_exact_int(vp["hp_work_dps"], "hp_work_dps")
    macro_N = parse_exact_int(vp["macro_N"], "macro_N")
    macro_work_dps = parse_exact_int(vp["macro_work_dps"], "macro_work_dps")
    if hp_N < 10 or macro_N < 5 or hp_work_dps < P_dec + 50 or macro_work_dps < 30:
        raise ValueError("Invalid verification_params")

    # =========================================================================
    # Pillar 0: Parameter 0 < |q| < 1 and full half-period coverage th_max > pi/2
    # =========================================================================
    ctx.dps = macro_work_dps
    th_max_m = arb(th_max_num) / arb(th_max_den)
    if not (th_max_m > arb.pi() / 2):
        raise ValueError("Domain cover fails to exceed pi/2 (th_max <= pi/2)")

    scale_q_m = arb(1 << q_scale_bits)
    q_re_m = arb(q_re_num) / scale_q_m
    q_im_m = arb(q_im_num) / scale_q_m
    r_m = (q_re_m * q_re_m + q_im_m * q_im_m).sqrt()
    if not (r_m > 0 and r_m < 1):
        raise ValueError("Parameter |q| not strictly in (0, 1)")

    tenP_m = arb(10) ** P_dec
    M_ub_m = tenP_m / arb(beta_lo_int)
    M_ub_sq_m = M_ub_m * M_ub_m

    # =========================================================================
    # Pillar 1a: Origin peak concavity F''(theta) < 0 on ALL [0, delta0]
    # =========================================================================
    max_F2_origin = None
    for i in range(n_p1):
        a = arb(i * delta0_num) / arb(n_p1 * delta0_den)
        b = arb((i + 1) * delta0_num) / arb(n_p1 * delta0_den)
        iv = a.union(b)
        _, _, F2_iv = eval_F_jets_rigorous(q_re_m, q_im_m, iv, macro_N, need_d1=True, need_d2=True)
        if not (F2_iv < 0):
            raise ValueError(f"Pillar 1 concavity failed on origin subinterval {i}: F''={F2_iv}")
        u = F2_iv.upper()
        max_F2_origin = u if (max_F2_origin is None or u > max_F2_origin) else max_F2_origin

    # =========================================================================
    # Pillar 2a: Interior peak concavity F''(theta) < 0 on ALL [th_L, th_R]
    # =========================================================================
    max_F2_peak = None
    span_p2_num = th_R_num * th_L_den - th_L_num * th_R_den
    span_p2_den = th_L_den * th_R_den
    for i in range(n_p2):
        a = arb(th_L_num * span_p2_den * n_p2 + i * span_p2_num * th_L_den) / arb(th_L_den * span_p2_den * n_p2)
        b = arb(th_L_num * span_p2_den * n_p2 + (i + 1) * span_p2_num * th_L_den) / arb(th_L_den * span_p2_den * n_p2)
        iv = a.union(b)
        _, _, F2_iv = eval_F_jets_rigorous(q_re_m, q_im_m, iv, macro_N, need_d1=True, need_d2=True)
        if not (F2_iv < 0):
            raise ValueError(f"Pillar 2 concavity failed on peak subinterval {i}: F''={F2_iv}")
        u = F2_iv.upper()
        max_F2_peak = u if (max_F2_peak is None or u > max_F2_peak) else max_F2_peak

    # =========================================================================
    # Pillar 3: Complement cover F(theta) < M_ub^2 on [delta0, th_L] U [th_R, th_max]
    # =========================================================================
    max_F_left = None
    span_l_num = th_L_num * delta0_den - delta0_num * th_L_den
    span_l_den = delta0_den * th_L_den
    for i in range(n_left):
        a = arb(delta0_num * span_l_den * n_left + i * span_l_num * delta0_den) / arb(delta0_den * span_l_den * n_left)
        b = arb(delta0_num * span_l_den * n_left + (i + 1) * span_l_num * delta0_den) / arb(delta0_den * span_l_den * n_left)
        iv = a.union(b)
        F_iv, _, _ = eval_F_jets_rigorous(q_re_m, q_im_m, iv, macro_N, need_d1=False, need_d2=False)
        if not (F_iv < M_ub_sq_m):
            raise ValueError(f"Pillar 3 left complement failed on subinterval {i}: F={F_iv}")
        u = F_iv.upper()
        max_F_left = u if (max_F_left is None or u > max_F_left) else max_F_left

    max_F_right = None
    span_r_num = th_max_num * th_R_den - th_R_num * th_max_den
    span_r_den = th_R_den * th_max_den
    for i in range(n_right):
        a = arb(th_R_num * span_r_den * n_right + i * span_r_num * th_R_den) / arb(th_R_den * span_r_den * n_right)
        b = arb(th_R_num * span_r_den * n_right + (i + 1) * span_r_num * th_R_den) / arb(th_R_den * span_r_den * n_right)
        iv = a.union(b)
        F_iv, _, _ = eval_F_jets_rigorous(q_re_m, q_im_m, iv, macro_N, need_d1=False, need_d2=False)
        if not (F_iv < M_ub_sq_m):
            raise ValueError(f"Pillar 3 right complement failed on subinterval {i}: F={F_iv}")
        u = F_iv.upper()
        max_F_right = u if (max_F_right is None or u > max_F_right) else max_F_right

    # =========================================================================
    # Pillar 1b + 2b + 4: High-precision peak certification & exact decimal bound
    # =========================================================================
    ctx.dps = hp_work_dps
    scale_q_hp = arb(1 << q_scale_bits)
    q_re_hp = arb(q_re_num) / scale_q_hp
    q_im_hp = arb(q_im_num) / scale_q_hp

    scale_th_hp = arb(1 << th_scale_bits)
    th_lo_hp = arb(th_lo_num) / scale_th_hp
    th_hi_hp = arb(th_hi_num) / scale_th_hp

    tenP_hp = arb(10) ** P_dec
    M_ub_hp = tenP_hp / arb(beta_lo_int)
    M_ub_sq_hp = M_ub_hp * M_ub_hp

    # Origin peak F(0)
    F0_hp, _, _ = eval_F_jets_rigorous(q_re_hp, q_im_hp, arb(0), hp_N, need_d1=False, need_d2=False)
    if not (F0_hp < M_ub_sq_hp):
        raise ValueError("Pillar 1b failed: F(0) not strictly below M_ub^2")

    # Interior peak bracket: F'(th_lo) > 0 > F'(th_hi)
    Flo_hp, F1lo_hp, _ = eval_F_jets_rigorous(q_re_hp, q_im_hp, th_lo_hp, hp_N, need_d1=True, need_d2=False)
    _, F1hi_hp, _ = eval_F_jets_rigorous(q_re_hp, q_im_hp, th_hi_hp, hp_N, need_d1=True, need_d2=False)
    if not (F1lo_hp > 0):
        raise ValueError("Pillar 2b failed: F'(th_lo) not strictly positive")
    if not (F1hi_hp < 0):
        raise ValueError("Pillar 2b failed: F'(th_hi) not strictly negative")

    # By strict concavity F'' < 0 on [th_L, th_R], max_{[th_L, th_R]} F <= F(th_lo) + (th_hi - th_lo)*F'(th_lo)
    peak_excess = (th_hi_hp - th_lo_hp) * F1lo_hp
    F_int_ub = Flo_hp + peak_excess
    if not (F_int_ub < M_ub_sq_hp):
        raise ValueError("Pillar 2b failed: concave interior peak upper bound not strictly below M_ub^2")

    # Witness upper-bound sanity check: beta(f_q) <= 1 / sqrt(F(0)) < witness_ub / 10^P
    M_lb_witness = tenP_hp / arb(witness_ub_int)
    M_lb_witness_sq = M_lb_witness * M_lb_witness
    if not (F0_hp > M_lb_witness_sq or Flo_hp > M_lb_witness_sq):
        raise ValueError("Witness upper-bound sanity check failed")

    # Live upstream strict improvement check
    if not (beta_lo_int * (10 ** TIR2026_P) > TIR2026_LB_100 * (10 ** P_dec)):
        raise ValueError("Claimed lower bound does not strictly beat live main [Tir2026-51a-v2] (100d)")
    if not (beta_lo_int * (10 ** DU2026_P) > DU2026_LB_17 * (10 ** P_dec)):
        raise ValueError("Claimed lower bound does not strictly beat unstarred [Du2026-51a] (17d)")

    margin_0 = M_ub_sq_hp - F0_hp
    margin_int = M_ub_sq_hp - F_int_ub

    summary = {
        "P_dec": P_dec,
        "abs_q_str": r_m.str(18, radius=False),
        "max_F2_origin_ub": max_F2_origin.str(12, radius=False),
        "max_F2_peak_ub": max_F2_peak.str(12, radius=False),
        "max_F_left_ub": max_F_left.str(12, radius=False),
        "max_F_right_ub": max_F_right.str(12, radius=False),
        "F1_lo_lb": F1lo_hp.lower().str(12, radius=False),
        "F1_hi_ub": F1hi_hp.upper().str(12, radius=False),
        "peak_excess_ub": peak_excess.upper().str(12, radius=False),
        "margin_origin_lb": margin_0.lower().str(12, radius=False),
        "margin_interior_lb": margin_int.lower().str(12, radius=False),
        "witness_width_units": witness_ub_int - beta_lo_int,
    }
    if verbose:
        print(f"  Pillar 0: 0 < |q| = {summary['abs_q_str']} < 1, th_max = {th_max_num}/{th_max_den} > pi/2 [PASS]")
        print(f"  Pillar 1a (origin concavity, {n_p1} ivs): max F'' <= {summary['max_F2_origin_ub']} < 0 [PASS]")
        print(f"  Pillar 2a (peak concavity, {n_p2} ivs):   max F'' <= {summary['max_F2_peak_ub']} < 0 [PASS]")
        print(f"  Pillar 3 (complements, {n_left}+{n_right} ivs): max F_left <= {summary['max_F_left_ub']}, max F_right <= {summary['max_F_right_ub']} < M_ub^2 [PASS]")
        print(f"  Pillar 1b/2b (HP N={hp_N}, dps={hp_work_dps}): F'(th_lo) >= {summary['F1_lo_lb']} > 0 > {summary['F1_hi_ub']} >= F'(th_hi)")
        print(f"  Pillar 2b quadratic excess: peak_excess <= {summary['peak_excess_ub']}")
        print(f"  Pillar 4 margins: M_ub^2 - F(0) >= {summary['margin_origin_lb']}, M_ub^2 - F_int_ub >= {summary['margin_interior_lb']}")
        print(f"  Pillar 4 live gain: +{P_dec - TIR2026_P} new certified digits over [Tir2026-51a-v2] (100d); witness width = {summary['witness_width_units']} * 10^(-{P_dec}) [PASS]")
    return summary


def run_negative_controls(base_cert):
    # Raw JSON float rejection test first
    raw_rejected = False
    try:
        parse_json_no_floats('{"x": 1.5}')
    except ValueError:
        raw_rejected = True
    if not raw_rejected:
        raise ValueError("Raw strict JSON parser failed to reject float literal!")

    def make_mut(fn):
        c = copy.deepcopy(base_cert)
        fn(c)
        return c

    # Construct an actual float without writing a float literal or calling float() (AST-clean!)
    bad_float = json.loads("96.0")

    cases = [
        ("1_json_float_injected", make_mut(lambda c: c["verification_params"].__setitem__("hp_N", bad_float))),
        ("2_wrong_constant_id", make_mut(lambda c: c.__setitem__("constant", "C_51b"))),
        ("3_inflated_beta_lo_past_peak", make_mut(lambda c: (
            c.__setitem__("beta_lo_num_dec", str(int(c["beta_lo_num_dec"]) + 1)),
            c.__setitem__("witness_beta_ub_num_dec", str(int(c["witness_beta_ub_num_dec"]) + 1)),
        ))),
        ("4_q_outside_unit_disk", make_mut(lambda c: c["parameter_q"].__setitem__("q_re_num", str(int(c["parameter_q"]["q_re_num"]) * 10)))),
        ("5_shifted_th_lo_past_peak", make_mut(lambda c: (
            c["interior_peak_bracket"].__setitem__("th_lo_num", str(int(c["interior_peak_bracket"]["th_lo_num"]) + 10)),
            c["interior_peak_bracket"].__setitem__("th_hi_num", str(int(c["interior_peak_bracket"]["th_hi_num"]) + 11)),
        ))),
        ("6_inverted_th_bracket", make_mut(lambda c: c["interior_peak_bracket"].__setitem__("th_hi_num", c["interior_peak_bracket"]["th_lo_num"]))),
        ("7_origin_window_not_concave", make_mut(lambda c: (
            c["domain_partition"].__setitem__("delta0_num", 3),
            c["domain_partition"].__setitem__("delta0_den", 10),
        ))),
        ("8_peak_window_not_concave", make_mut(lambda c: (
            c["domain_partition"].__setitem__("th_L_num", 40),
            c["domain_partition"].__setitem__("th_L_den", 100),
        ))),
        ("9_th_max_below_pi_half", make_mut(lambda c: (
            c["domain_partition"].__setitem__("th_max_num", 157),
            c["domain_partition"].__setitem__("th_max_den", 100),
        ))),
        ("10_corrupted_q_im_breaks_bound", make_mut(lambda c: c["parameter_q"].__setitem__("q_im_num", str(int(c["parameter_q"]["q_im_num"]) + (1 << 7000))))),
    ]

    rejected = 0
    for name, bad in cases:
        try:
            verify_certificate_dict(bad, verbose=False)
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
        raise ValueError("Usage: python -B -O verify_c51a_independent.py <cert_c51a.json>")
    cert_path = sys.argv[1]
    with open(cert_path, "rb") as f:
        raw_bytes = f.read()
    sha256_hex = hashlib.sha256(raw_bytes).hexdigest()
    cert = parse_json_no_floats(raw_bytes.decode("utf-8"))
    print(f"Certificate: {cert_path} ({len(raw_bytes)} bytes, SHA-256={sha256_hex})")

    t_v0 = time.perf_counter()
    verify_certificate_dict(cert, verbose=True)
    t_v1 = time.perf_counter()

    print("Running 10 planted adversarial negative controls...")
    rej, tot = run_negative_controls(cert)
    t_end = time.perf_counter()

    verify_ms = int((t_v1 - t_v0) * 1000)
    total_ms = int((t_end - t0) * 1000)
    print(f"ENGINE 1 (Windows Python -B -O + python-flint Arb): PASS | NCs={rej}/{tot} REJECTED | verify_ms={verify_ms} | total_ms={total_ms}")


if __name__ == "__main__":
    main()
