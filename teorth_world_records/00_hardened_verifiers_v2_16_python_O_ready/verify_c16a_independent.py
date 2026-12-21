"""
Independent Engine 1 Zero-Float Verifier for C_16a
==================================================
Brezis-Gallouet-Wainger remainder constant on the 2D torus T^2:
  C_16a = max_{delta >= 1} [ 4*pi*Theta(delta) - ln(delta) - ln(1 + ln(delta)) ]

Standalone Python + python-flint (Arb) verifier for `cert_c16a.json`.

Strict Certification Guarantees:
  1. Zero IEEE-754 floats anywhere in the verification path (enforced by AST self-audit
     and recursive JSON value-type audit rejecting any float literal or JSON float).
  2. Zero `assert` statements (every mathematical obligation raises ValueError; immune
     to `python -O`).
  3. 100% Unconditional Two-Sided Proof across ALL delta in [1, infinity):
       - Exact 1D Poisson row summation + exact exponential tail + exact alternating
         Hurwitz zeta tail (verified 3*lambda < M^2).
       - Pillar 1 (Large-delta tail, delta >= D_cut): elementary integral test on
         monotone decreasing f_lam(x) = 1/x - 1/sqrt(x^2 + lam) with K0 = 16 proves
         F_obj(delta) < claimed_lo for all delta >= D_cut.
       - Pillar 2 (Macro cover, [1, 39/10] union [396/100, D_cut]): exact rational
         contiguity + strict convexity of U_mu(delta) + strict convex midpoint bound
         G_up(mu) prove F_obj(delta) < claimed_lo on every subinterval.
       - Pillar 3 (Peak bijection & monotonicity on [120/1000, 125/1000]): rigorous
         Arb subdivision certifies delta(mu_max) < 39/10, delta(mu_min) > 396/100,
         delta'(mu) < 0 (recording D_max >= sup(-delta')), and R'(mu) > 0 everywhere.
       - Pillar 4 (High-precision maximizer enclosure at mu_- < mu_+): certifies
         R(mu_-) < 0 < R(mu_+), proving unique global maximizer mu* in (mu_-, mu_+)
         and unconditional two-sided bounds:
           Phi(mu_-) <= C_16a <= Phi(mu_-) + (mu_+ - mu_-) * (-R(mu_-)) * D_max.
       - Pillar 5 (Exact decimal endpoints & strict live upstream nesting):
         lo_num_dec / 10^P < Phi(mu_-) <= C_16a <= Phi_ub < hi_num_dec / 10^P,
         strictly beating BOTH live teorth/optimizationproblems main (5196f843)
         [Tir2026-16a-v2] (120-digit LB) and [Du2026-16a] (50-digit UB).
  4. Executes 10 planted adversarial negative controls proving corrupted witnesses
     are REJECTED.
"""
import ast
import copy
import hashlib
import json
import os
import sys
import time
from flint import arb, ctx

# Live upstream bounds on teorth/optimizationproblems main (5196f843, 2026-12-21):
DU2026_UB_50 = int("215622552815421295612277864548108101727619762889531")
DU2026_P = 50
TIR2026_LB_120 = int(
    "2"
    "15622552815421295612277864548108101727619762889530"
    "56451401990725646762423498786216794921134400995939"
    "25460645412571684020"
)
TIR2026_UB_120 = TIR2026_LB_120 + 1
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
    raise ValueError(f"{name} has invalid type {type(val)}")


def eval_F_derivs(lam, M, K_exp, J_zeta, need_d2=False):
    pi = arb.pi()
    two_pi = 2 * pi
    sq = lam.sqrt()

    def g_exp_d(s):
        E = (two_pi * s).exp()
        D = E - 1
        inv_s = arb(1) / s
        inv_s2 = inv_s * inv_s
        inv_s3 = inv_s2 * inv_s
        inv_D = arb(1) / D
        inv_D2 = inv_D * inv_D
        g0 = two_pi * inv_s * inv_D
        h1 = pi * inv_s3 * inv_D + 2 * pi * pi * E * inv_s2 * inv_D2
        if not need_d2:
            return g0, h1, None
        inv_s4 = inv_s3 * inv_s
        inv_D3 = inv_D2 * inv_D
        h1_p = (
            -3 * pi * inv_s4 * inv_D
            - 6 * pi * pi * inv_s3 * E * inv_D2
            - 4 * pi * pi * pi * inv_s2 * E * (E + 1) * inv_D3
        )
        h2 = h1_p * (inv_s / 2)
        return g0, h1, h2

    g0_exp, h1_0_exp, h2_0_exp = g_exp_d(sq)
    F0 = (pi * pi) / 3 + arb(1) / lam - (pi / sq + g0_exp)
    F1 = (pi / (2 * sq * lam) + h1_0_exp) - arb(1) / (lam * lam)
    F2 = (-3 * pi / (4 * sq * lam * lam) + h2_0_exp) + arb(2) / (lam * lam * lam) if need_d2 else None

    e0 = arb(0)
    e1 = arb(0)
    e2 = arb(0)
    for x in range(1, K_exp + 1):
        xa = arb(x)
        r2 = xa * xa + lam
        sx = r2.sqrt()
        g_x = two_pi / (xa * ((two_pi * xa).exp() - 1))
        g_sx, h1_sx, h2_sx = g_exp_d(sx)
        e0 += g_x - g_sx
        e1 += h1_sx
        if need_d2:
            e2 += h2_sx

    geom = (-(two_pi * (K_exp + 1))).exp() / (1 - (-two_pi).exp())
    Ka = arb(K_exp)
    e0 += arb(0, (4 * pi / Ka) * geom)
    e1 += arb(0, (2 * pi / (Ka ** 3) + 8 * pi * pi / (Ka ** 2)) * geom)
    if need_d2:
        t2 = (3 * pi / (Ka ** 5) + 12 * pi * pi / (Ka ** 4) + 16 * (pi ** 3) / (Ka ** 3)) * geom
        e2 += arb(0, t2)

    a0 = arb(0)
    a1 = arb(0)
    a2 = arb(0)
    for x in range(1, M):
        xa = arb(x)
        r2 = xa * xa + lam
        sx = r2.sqrt()
        a0 += arb(1) / xa - arb(1) / sx
        a1 += arb(1) / (r2 * sx)
        if need_d2:
            a2 += arb(1) / (r2 * r2 * sx)
    a0 *= 2 * pi
    a1 *= pi
    if need_d2:
        a2 *= -3 * pi / 2

    if not (3 * lam < arb(M * M)):
        raise ValueError("Alternating Hurwitz zeta condition 3*lam < M^2 failed")

    M_arb = arb(M)
    z0 = arb(0)
    z1 = arb(0)
    z2 = arb(0)
    if not need_d2:
        c_prev = arb(1)
        lam_prev = arb(1)
        for m in range(1, J_zeta + 1):
            zm = arb.zeta(arb(2 * m + 1), M_arb)
            k = m - 1
            t1 = (2 * k + 1) * c_prev * lam_prev * zm
            z1 += t1 if (k % 2 == 0) else -t1
            c_m = c_prev * (2 * m - 1) / (2 * m)
            lam_m = lam_prev * lam
            t0 = c_m * lam_m * zm
            z0 += t0 if (m % 2 == 1) else -t0
            c_prev = c_m
            lam_prev = lam_m
        zm_next = arb.zeta(arb(2 * J_zeta + 3), M_arb)
        r1 = (2 * J_zeta + 1) * c_prev * lam_prev * zm_next
        r0 = (c_prev * (2 * J_zeta + 1) / (2 * J_zeta + 2)) * (lam_prev * lam) * zm_next
        z0 = 2 * pi * (z0 + arb(0, r0))
        z1 = pi * (z1 + arb(0, r1))
        return F0 + a0 + z0 + 2 * e0, F1 + a1 + z1 + 2 * e1, None

    zetas = [None] * (J_zeta + 3)
    for m in range(1, J_zeta + 3):
        zetas[m] = arb.zeta(arb(2 * m + 1), M_arb)
    c_arr = [arb(1)] * (J_zeta + 3)
    lam_arr = [arb(1)] * (J_zeta + 3)
    for m in range(1, J_zeta + 3):
        c_arr[m] = c_arr[m - 1] * (2 * m - 1) / (2 * m)
        lam_arr[m] = lam_arr[m - 1] * lam
    for m in range(1, J_zeta + 1):
        t = c_arr[m] * lam_arr[m] * zetas[m]
        z0 += t if (m % 2 == 1) else -t
    z0 = 2 * pi * (z0 + arb(0, c_arr[J_zeta + 1] * lam_arr[J_zeta + 1] * zetas[J_zeta + 1]))
    for k in range(0, J_zeta):
        t = (2 * k + 1) * c_arr[k] * lam_arr[k] * zetas[k + 1]
        z1 += t if (k % 2 == 0) else -t
    z1 = pi * (z1 + arb(0, (2 * J_zeta + 1) * c_arr[J_zeta] * lam_arr[J_zeta] * zetas[J_zeta + 1]))
    for j in range(0, J_zeta - 1):
        t = (2 * j + 1) * (2 * j + 3) * c_arr[j] * lam_arr[j] * zetas[j + 2]
        z2 += t if (j % 2 == 0) else -t
    jn = J_zeta - 1
    z2 = -(pi / 2) * (z2 + arb(0, (2 * jn + 1) * (2 * jn + 3) * c_arr[jn] * lam_arr[jn] * zetas[jn + 2]))
    return F0 + a0 + z0 + 2 * e0, F1 + a1 + z1 + 2 * e1, F2 + a2 + z2 + 2 * e2


def eval_Phi_R_delta(mu, M, K_exp, J_zeta, need_d2=False):
    lam = arb(1) / mu
    F, Fp, Fpp = eval_F_derivs(lam, M, K_exp, J_zeta, need_d2=need_d2)
    S0 = F
    S2 = lam * lam * Fp
    S1 = S0 - lam * Fp
    if not (S1 > 0 and S2 > 0):
        raise ValueError("S1, S2 must be strictly positive")
    delta = S2 / S1
    if not (delta > 1):
        raise ValueError("delta must exceed 1")
    ln_d = delta.log()
    Phi = (S0 * S0) / (arb.pi() * S1) - ln_d - (1 + ln_d).log()
    R = (mu / arb.pi()) * S0 - (arb(1) / delta) * (arb(1) + arb(1) / (1 + ln_d))
    if not need_d2:
        return Phi, R, delta, None, None
    S2p = -2 * (lam ** 3) * Fp - (lam ** 4) * Fpp
    S1p = -2 * S2 - mu * S2p
    delta_p = (S2p * S1 - S2 * S1p) / (S1 * S1)
    g_p = -(arb(1) / (delta * delta)) * (arb(1) + (2 + ln_d) / ((1 + ln_d) ** 2))
    R_p = S1 / arb.pi() - g_p * delta_p
    return Phi, R, delta, delta_p, R_p


def eval_G_convex_upper(mu, M_alg, K_exp):
    """
    Rigorous upper bound on G(mu) = F(1/mu) for any mu > 0 using exact 1D Poisson
    row summation and strict convexity of f_lam(t) = 1/t - 1/sqrt(t^2 + lam) on (0, inf):
      f_lam(x) < int_{x - 1/2}^{x + 1/2} f_lam(t) dt  for all x >= 1.
    """
    pi = arb.pi()
    two_pi = 2 * pi
    lam = arb(1) / mu
    sq = lam.sqrt()
    E0 = (two_pi * sq).exp()
    F0 = (pi * pi) / 3 + arb(1) / lam - (pi / sq + two_pi / (sq * (E0 - 1)))

    e0 = arb(0)
    for x in range(1, K_exp + 1):
        xa = arb(x)
        sx = (xa * xa + lam).sqrt()
        e0 += two_pi / (xa * ((two_pi * xa).exp() - 1)) - two_pi / (sx * ((two_pi * sx).exp() - 1))
    geom = (-(two_pi * (K_exp + 1))).exp() / (1 - (-two_pi).exp())
    e0 += arb(0, (4 * pi / arb(K_exp)) * geom)

    a0 = arb(0)
    for x in range(1, M_alg):
        xa = arb(x)
        a0 += arb(1) / xa - arb(1) / (xa * xa + lam).sqrt()
    c_mid = arb(2 * M_alg - 1) / 2
    tail_upper = ((c_mid + (c_mid * c_mid + lam).sqrt()) / (2 * c_mid)).log()
    return F0 + 2 * pi * (a0 + tail_upper) + 2 * e0


def verify_macro_chain(intervals, start_num, start_den, end_num, end_den, M_alg, K_exp, threshold_arb, label):
    if not isinstance(intervals, list) or len(intervals) < 1:
        raise ValueError(f"{label} macro cover is empty")
    pi = arb.pi()
    cur_n, cur_d = start_num, start_den
    worst_u = None
    for idx, entry in enumerate(intervals):
        if not isinstance(entry, list) or len(entry) != 6:
            raise ValueError(f"{label}[{idx}] must have 6 exact integers")
        an = parse_exact_int(entry[0], f"{label}[{idx}].an")
        ad = parse_exact_int(entry[1], f"{label}[{idx}].ad")
        bn = parse_exact_int(entry[2], f"{label}[{idx}].bn")
        bd = parse_exact_int(entry[3], f"{label}[{idx}].bd")
        mn = parse_exact_int(entry[4], f"{label}[{idx}].mn")
        md = parse_exact_int(entry[5], f"{label}[{idx}].md")
        if ad <= 0 or bd <= 0 or mn <= 0 or md <= 0 or an <= 0 or bn <= 0:
            raise ValueError(f"{label}[{idx}] non-positive rational entry")
        if an * cur_d != cur_n * ad:
            raise ValueError(f"{label}[{idx}] contiguity break: expected {cur_n}/{cur_d}, got {an}/{ad}")
        if not (an * bd < bn * ad):
            raise ValueError(f"{label}[{idx}] requires a < b")
        a_arb = arb(an) / arb(ad)
        b_arb = arb(bn) / arb(bd)
        mu_arb = arb(mn) / arb(md)
        Gu = eval_G_convex_upper(mu_arb, M_alg, K_exp)
        for pt in (a_arb, b_arb):
            ln_d = pt.log()
            val = ((1 + mu_arb * pt) / pi) * Gu - ln_d - (1 + ln_d).log()
            if not (val < threshold_arb):
                raise ValueError(f"{label}[{idx}] upper bound failed: U_mu = {val.upper().str(12)} >= threshold")
            uv = val.upper()
            if worst_u is None or uv > worst_u:
                worst_u = uv
        cur_n, cur_d = bn, bd
    if cur_n * end_den != end_num * cur_d:
        raise ValueError(f"{label} cover ends at {cur_n}/{cur_d}, expected {end_num}/{end_den}")
    return worst_u


def verify_cert_dict(cert, hp_cache=None):
    """
    Independently verify a C_16a two-sided unconditional certificate dictionary.
    Raises ValueError on any mathematical, structural, or rigor violation.
    """
    reject_json_floats(cert)
    if cert.get("constant") != "C_16a":
        raise ValueError("constant field must be C_16a")
    if cert.get("unconditional") is not True:
        raise ValueError("unconditional flag must be true")

    scale_bits = parse_exact_int(cert["scale_bits"], "scale_bits")
    mu_lo_num = parse_exact_int(cert["mu_lo_num"], "mu_lo_num")
    mu_hi_num = parse_exact_int(cert["mu_hi_num"], "mu_hi_num")
    mu_mono_lo_n = parse_exact_int(cert["mu_mono_lo_num"], "mu_mono_lo_num")
    mu_mono_lo_d = parse_exact_int(cert["mu_mono_lo_den"], "mu_mono_lo_den")
    mu_mono_hi_n = parse_exact_int(cert["mu_mono_hi_num"], "mu_mono_hi_num")
    mu_mono_hi_d = parse_exact_int(cert["mu_mono_hi_den"], "mu_mono_hi_den")
    N_mono = parse_exact_int(cert["mono_subintervals"], "mono_subintervals")
    mono_M = parse_exact_int(cert["mono_M"], "mono_M")
    mono_K_exp = parse_exact_int(cert["mono_K_exp"], "mono_K_exp")
    mono_J_zeta = parse_exact_int(cert["mono_J_zeta"], "mono_J_zeta")
    pk_d_lo_n = parse_exact_int(cert["peak_delta_lo_num"], "peak_delta_lo_num")
    pk_d_lo_d = parse_exact_int(cert["peak_delta_lo_den"], "peak_delta_lo_den")
    pk_d_hi_n = parse_exact_int(cert["peak_delta_hi_num"], "peak_delta_hi_num")
    pk_d_hi_d = parse_exact_int(cert["peak_delta_hi_den"], "peak_delta_hi_den")
    D_cut = parse_exact_int(cert["tail_delta_cut"], "tail_delta_cut")
    K0 = parse_exact_int(cert["tail_K0"], "tail_K0")
    macro_M_alg = parse_exact_int(cert["macro_M_alg"], "macro_M_alg")
    macro_K_exp = parse_exact_int(cert["macro_K_exp"], "macro_K_exp")
    hp_M = parse_exact_int(cert["hp_M"], "hp_M")
    hp_K_exp = parse_exact_int(cert["hp_K_exp"], "hp_K_exp")
    hp_J_zeta = parse_exact_int(cert["hp_J_zeta"], "hp_J_zeta")
    P = parse_exact_int(cert["decimal_places"], "decimal_places")
    lo_int = parse_exact_int(cert["lo_num_dec"], "lo_num_dec")
    hi_int = parse_exact_int(cert["hi_num_dec"], "hi_num_dec")

    if scale_bits < 100 or N_mono < 1 or D_cut < 100 or K0 < 1 or macro_M_alg < 4 or macro_K_exp < 4:
        raise ValueError("Invalid structural parameters")
    if hp_M < 10 or hp_K_exp < 10 or hp_J_zeta < 10 or P < 120:
        raise ValueError("Invalid high-precision parameters")
    if not (mu_mono_lo_n > 0 and mu_mono_lo_d > 0 and mu_mono_hi_n > 0 and mu_mono_hi_d > 0):
        raise ValueError("Invalid monotonicity bracket")
    if not (mu_mono_lo_n * mu_mono_hi_d < mu_mono_hi_n * mu_mono_lo_d):
        raise ValueError("Require mu_mono_lo < mu_mono_hi")
    if not (pk_d_lo_n > pk_d_lo_d and pk_d_lo_d > 0 and pk_d_hi_d > 0):
        raise ValueError("Require peak_delta_lo > 1")
    if not (pk_d_lo_n * pk_d_hi_d < pk_d_hi_n * pk_d_lo_d):
        raise ValueError("Require peak_delta_lo < peak_delta_hi")
    if not (pk_d_hi_n < D_cut * pk_d_hi_d):
        raise ValueError("Require peak_delta_hi < tail_delta_cut")
    if not (0 < mu_lo_num and mu_lo_num < mu_hi_num):
        raise ValueError("Require 0 < mu_lo_num < mu_hi_num")
    # Strict containment mu_mono_lo < mu_- < mu_+ < mu_mono_hi in exact integer arithmetic
    pow2B = 1 << scale_bits
    if not (mu_mono_lo_n * pow2B < mu_lo_num * mu_mono_lo_d):
        raise ValueError("mu_- must lie strictly above mu_mono_lo")
    if not (mu_hi_num * mu_mono_hi_d < mu_mono_hi_n * pow2B):
        raise ValueError("mu_+ must lie strictly below mu_mono_hi")
    if not (0 < lo_int and lo_int < hi_int):
        raise ValueError("Require 0 < lo_num_dec < hi_num_dec")

    # Exact integer check of strict nesting inside live main [Tir2026-16a-v2] (120 digits) & [Du2026-16a] (50 digits)
    tir_scale = 10 ** (P - TIR2026_P)
    du_scale = 10 ** (P - DU2026_P)
    if not (lo_int > TIR2026_LB_120 * tir_scale):
        raise ValueError("Does NOT strictly beat [Tir2026-16a-v2] 120-digit LB")
    if not (hi_int < DU2026_UB_50 * du_scale):
        raise ValueError("Does NOT strictly beat [Du2026-16a] 50-digit UB")
    if not (hi_int < TIR2026_UB_120 * tir_scale):
        raise ValueError("Does NOT strictly nest inside [Tir2026-16a-v2] 120-digit UB")

    # PILLAR 1: Unconditional large-delta tail bound for ALL delta >= D_cut
    ctx.dps = 60
    pi = arb.pi()
    claimed_lo_lowprec = arb(lo_int) / (arb(10) ** P)
    t0 = arb(D_cut).log()
    e_const = arb(1).exp()
    if not (t0 > e_const):
        raise ValueError("Require ln(tail_delta_cut) > e for monotone ln(t)/t bound")
    lam0 = arb(D_cut) * t0
    if not (lam0 > 1):
        raise ValueError("Require lam0 > 1")
    C_exp_over_pi = arb(4) / (((2 * pi).exp() - 1) * (1 - (-2 * pi).exp()))
    # Strict convexity of f_lam(t) = 1/t - 1/sqrt(t^2+lam) on (0, inf):
    # sum_{x >= K0} f_lam(x) < int_{K0 - 1/2}^inf f_lam(t) dt, and sum_{x=1}^{K0-1} f_lam(x) < H_{K0-1}.
    H_prev = arb(0)
    for k in range(1, K0):
        H_prev += arb(1) / arb(k)
    c_mid = arb(2 * K0 - 1) / arb(2)
    tail_log_corr = ((1 + (c_mid * c_mid) / lam0).sqrt() + c_mid / lam0.sqrt()).log()
    C_tail = pi / 3 + C_exp_over_pi + 2 * (H_prev - (2 * c_mid).log() + tail_log_corr)
    if not (C_tail > 0):
        raise ValueError("Require C_tail > 0 for monotone tail bound")
    U_tail_ub = arb(1) + t0.log() / t0 + (arb(1) + arb(1) / t0) * C_tail
    if not (U_tail_ub < claimed_lo_lowprec):
        raise ValueError(f"Large-delta tail bound failed: U_tail_ub = {U_tail_ub.upper().str(12)} >= claimed_lo")

    # PILLAR 2: Exact rational macro cover of [1, peak_delta_lo] U [peak_delta_hi, D_cut]
    worst_left = verify_macro_chain(
        cert["macro_left_intervals"], 1, 1, pk_d_lo_n, pk_d_lo_d,
        macro_M_alg, macro_K_exp, claimed_lo_lowprec, "macro_left"
    )
    worst_right = verify_macro_chain(
        cert["macro_right_intervals"], pk_d_hi_n, pk_d_hi_d, D_cut, 1,
        macro_M_alg, macro_K_exp, claimed_lo_lowprec, "macro_right"
    )

    # PILLAR 3: Peak bijection & strict monotonicity on [mu_mono_lo, mu_mono_hi]
    mu_a = arb(mu_mono_lo_n) / arb(mu_mono_lo_d)
    mu_b = arb(mu_mono_hi_n) / arb(mu_mono_hi_d)
    d_at_max = eval_Phi_R_delta(mu_b, mono_M, mono_K_exp, mono_J_zeta, need_d2=False)[2]
    d_at_min = eval_Phi_R_delta(mu_a, mono_M, mono_K_exp, mono_J_zeta, need_d2=False)[2]
    if not (d_at_max < arb(pk_d_lo_n) / arb(pk_d_lo_d)):
        raise ValueError("delta(mu_mono_hi) >= peak_delta_lo")
    if not (d_at_min > arb(pk_d_hi_n) / arb(pk_d_hi_d)):
        raise ValueError("delta(mu_mono_lo) <= peak_delta_hi")

    D_max = arb(0)
    min_Rp = None
    span = mu_b - mu_a
    for i in range(N_mono):
        x0 = mu_a + span * arb(i) / arb(N_mono)
        x1 = mu_a + span * arb(i + 1) / arb(N_mono)
        iv = arb((x0 + x1) / 2, (x1 - x0) / 2)
        _, _, _, dp_iv, Rp_iv = eval_Phi_R_delta(iv, mono_M, mono_K_exp, mono_J_zeta, need_d2=True)
        if not (dp_iv < 0):
            raise ValueError(f"Monotonicity delta'(mu) < 0 failed on subinterval {i}")
        if not (Rp_iv > 0):
            raise ValueError(f"Monotonicity R'(mu) > 0 failed on subinterval {i}")
        u_neg_dp = (-dp_iv).upper()
        if u_neg_dp > D_max:
            D_max = u_neg_dp
        l_Rp = Rp_iv.lower()
        if min_Rp is None or l_Rp < min_Rp:
            min_Rp = l_Rp

    # Convert D_max to an exact integer upper bound D_max_int for clean high-prec transfer
    D_max_int = 1
    while not (D_max < arb(D_max_int)):
        D_max_int += 1

    # PILLAR 4: High-precision peak bracketing at mu_- and mu_+
    work_dps = max(P + 140, (scale_bits * 63) // 100 + 140)
    ctx.dps = work_dps
    hp_key = (work_dps, scale_bits, mu_lo_num, mu_hi_num, hp_M, hp_K_exp, hp_J_zeta)
    if hp_cache is not None and hp_key in hp_cache:
        Phi_lo, R_lo, R_hi = hp_cache[hp_key]
    else:
        inv_2B = arb(2) ** (-scale_bits)
        mu_lo = arb(mu_lo_num) * inv_2B
        mu_hi = arb(mu_hi_num) * inv_2B
        Phi_lo, R_lo, _, _, _ = eval_Phi_R_delta(mu_lo, hp_M, hp_K_exp, hp_J_zeta, need_d2=False)
        _, R_hi, _, _, _ = eval_Phi_R_delta(mu_hi, hp_M, hp_K_exp, hp_J_zeta, need_d2=False)
        if hp_cache is not None:
            hp_cache[hp_key] = (Phi_lo, R_lo, R_hi)

    if not (R_lo < 0):
        raise ValueError(f"Sign check R(mu_-) < 0 failed: R_lo = {R_lo.str(12)}")
    if not (R_hi > 0):
        raise ValueError(f"Sign check R(mu_+) > 0 failed: R_hi = {R_hi.str(12)}")

    width_mu = arb(mu_hi_num - mu_lo_num) * (arb(2) ** (-scale_bits))
    peak_gap = width_mu * (-R_lo) * arb(D_max_int)
    C_lo = Phi_lo
    C_hi = Phi_lo + peak_gap

    # PILLAR 5: Certify exact decimal endpoints strictly bracket [C_lo, C_hi]
    tenP = arb(10) ** P
    claimed_lo = arb(lo_int) / tenP
    claimed_hi = arb(hi_int) / tenP
    if not (claimed_lo < C_lo):
        raise ValueError("Claimed lower bound NOT strictly below certified Phi(mu_-)")
    if not (C_hi < claimed_hi):
        raise ValueError("Claimed upper bound NOT strictly above certified Phi(mu_-) + peak_gap")

    lo_s = str(lo_int)
    hi_s = str(hi_int)
    shared = 0
    while shared < len(lo_s) and lo_s[shared] == hi_s[shared]:
        shared += 1

    return {
        "U_tail_ub": U_tail_ub.upper().str(12),
        "worst_left": worst_left.str(12),
        "worst_right": worst_right.str(12),
        "D_max": D_max.str(10),
        "min_Rp": min_Rp.str(10),
        "R_lo": R_lo.str(10),
        "R_hi": R_hi.str(10),
        "peak_gap": peak_gap.upper().str(10),
        "shared_total_digits": shared,
        "shared_fractional_digits": shared - 1,
        "width_int": hi_int - lo_int,
        "P": P,
        "n_left": len(cert["macro_left_intervals"]),
        "n_right": len(cert["macro_right_intervals"]),
    }


def run_negative_controls(cert, hp_cache):
    controls = []

    def mutate(name, fn):
        c = copy.deepcopy(cert)
        fn(c)
        controls.append((name, c))

    mutate("1_json_float_injected", lambda c: c.__setitem__("hp_M", json.loads("300.0")))
    mutate("2_wrong_constant_id", lambda c: c.__setitem__("constant", "C_17a"))
    mutate("3_tightened_lo_past_C_lo", lambda c: c.__setitem__("lo_num_dec", str(int(c["lo_num_dec"]) + int(c["width_num_dec"]) // 2 + 1)))
    mutate("4_tightened_hi_past_C_hi", lambda c: c.__setitem__("hi_num_dec", str(int(c["hi_num_dec"]) - int(c["width_num_dec"]) // 2 - 1)))
    mutate("5_inverted_bounds", lambda c: (c.__setitem__("lo_num_dec", cert["hi_num_dec"]), c.__setitem__("hi_num_dec", cert["lo_num_dec"])))
    mutate("6_shifted_mu_lo_past_root", lambda c: (c.__setitem__("mu_lo_num", str(int(cert["mu_hi_num"]))), c.__setitem__("mu_hi_num", str(int(cert["mu_hi_num"]) + 1))))
    mutate("7_mu_hi_not_above_mu_lo", lambda c: c.__setitem__("mu_hi_num", cert["mu_lo_num"]))
    mutate("8_macro_gap_introduced", lambda c: c["macro_left_intervals"][0].__setitem__(2, int(c["macro_left_intervals"][0][2]) - 1))
    mutate("9_corrupted_macro_mu_near_peak", lambda c: c["macro_left_intervals"][-1].__setitem__(4, int(c["macro_left_intervals"][-1][4]) * 10))
    mutate("10_tail_delta_cut_too_small", lambda c: c.__setitem__("tail_delta_cut", 100))

    passed = 0
    for name, bad_cert in controls:
        try:
            verify_cert_dict(bad_cert, hp_cache=hp_cache)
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

    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(script_path), "cert_c16a.json")
    with open(cert_path, "rb") as f:
        raw = f.read()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"))
    print(f"[CERT LOAD] {cert_path} ({len(raw):,} bytes, SHA-256={sha})")

    hp_cache = {}
    t_v = time.time()
    res = verify_cert_dict(cert, hp_cache=hp_cache)
    t_v_ms = int((time.time() - t_v) * 1000)
    print(f"[ENGINE 1 VERIFY] PASS in {t_v_ms} ms")
    print(f"  Pillar 1 (tail delta >= D_cut):   U_tail_ub <= {res['U_tail_ub']} < claimed_lo")
    print(f"  Pillar 2 (macro cover {res['n_left']}+{res['n_right']} ivs): worst_left <= {res['worst_left']}, worst_right <= {res['worst_right']}")
    print(f"  Pillar 3 (monotonicity):          D_max <= {res['D_max']}, min R' >= {res['min_Rp']} > 0")
    print(f"  Pillar 4 (peak bracket):          R(mu_-) = {res['R_lo']} < 0 < R(mu_+) = {res['R_hi']}")
    print(f"                                    peak_gap <= {res['peak_gap']}")
    print(f"  Pillar 5 (certified enclosure):   {res['shared_fractional_digits']} shared fractional digits ({res['shared_total_digits']} total), width = {res['width_int']} * 10^(-{res['P']})")
    print("  Strict two-sided nesting inside live main ([Tir2026-16a-v2] 120d LB & [Du2026-16a] 50d UB): PASS")

    print("\n[ADVERSARIAL NEGATIVE CONTROLS]")
    n_pass, n_tot = run_negative_controls(cert, hp_cache)
    total_ms = int((time.time() - t0) * 1000)
    print(f"\n[SUMMARY] ENGINE 1 (python-flint Arb) PASS | neg_controls={n_pass}/{n_tot} | total={total_ms} ms | sha256={sha}")


if __name__ == "__main__":
    main()
