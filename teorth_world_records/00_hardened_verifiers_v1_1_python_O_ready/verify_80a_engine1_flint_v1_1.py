#!/usr/bin/env python3
"""
C_{80a} (Zero-margin Ising Perceptron Capacity Threshold)
Independent Zero-Float Verifier — Engine 1 (python-flint 0.9.0, 350-bit Arb + acb.integral).

Verifies:
  1. Exact rational strict dominance over live Dec 12, 2026 SOTA [Fen2026]
     (LB 0.8330785997395* and UB 0.8330785997396*).
  2. Full Shmalo [Shm2026] parameter rectangle [0.833078599, 0.833078600] x [0.5639, 0.5640]:
     - T_alpha maps [0.5639, 0.5640] strictly into itself;
     - Strict contraction 0 < dT_alpha/dq < 0.85 < 1 everywhere (uniqueness + C^1 of q(alpha));
     - Strict envelope derivative dF/dalpha = E[log Phi(u Z)] < -1.0 < 0 everywhere.
  3. At alpha_lb: IVT g(q_lo) > 0, g(q_hi) < 0, and F(alpha_lb, [q_lo, q_hi]) > 0.
  4. At alpha_ub: IVT g(q_lo) > 0, g(q_hi) < 0, and F(alpha_ub, [q_lo, q_hi]) < 0.
  5. 4/4 adversarial negative-control mutation tests MUST BE REJECTED.
"""
import copy
import argparse
import hashlib
import json
import time
from fractions import Fraction
from pathlib import Path
import flint

REPO_ROOT = Path(__file__).resolve().parents[4]
DEFAULT_cert_path = REPO_ROOT / "outputs/wave13_20261213/teorth_analytic_breaker_f/certificates/c80a_double_wr_cert.json"
DEFAULT_receipt_path = Path(__file__).resolve().parent.parent / "logs" / "c80a_engine1_flint_v1_1_receipt.json"


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def rat_to_arb(pair):
    return flint.arb(int(pair[0])) / flint.arb(int(pair[1]))


def eval_gardner_arb(alpha, q, L=22, tol_bits=200):
    arb = flint.arb
    acb = flint.acb
    u = (q / (1 - q)).sqrt()
    inv_s2pi = (2 * arb.pi()).rsqrt()
    inv_s2 = arb(2).rsqrt()
    half = arb("0.5")

    u_c = acb(u)
    inv_s2pi_c = acb(inv_s2pi)
    inv_s2_c = acb(inv_s2)
    half_c = acb(half)
    L_arb = arb(L)
    phi_L = (-L_arb * L_arb * half).exp() * inv_s2pi
    rtol = 2.0 ** (-tol_bits)

    def f_I2(z, _):
        uz = u_c * z
        ph = (-uz * uz * half_c).exp() * inv_s2pi_c
        Ph = half_c * (-uz * inv_s2_c).erfc()
        return (-z * z * half_c).exp() * inv_s2pi_c * (ph / Ph) ** 2

    def f_E2(z, _):
        uz = u_c * z
        Ph = half_c * (-uz * inv_s2_c).erfc()
        return (-z * z * half_c).exp() * inv_s2pi_c * Ph.log()

    I2_main = acb.integral(f_I2, acb(-L), acb(L), rel_tol=rtol).real
    A1 = u + arb(1) / (u * L_arb * L_arb)
    I2_tail_ub = (arb(2) / (arb.pi() * L_arb) + A1 * A1 * (L_arb + arb(1) / L_arb)) * phi_L
    I2 = I2_main + arb(I2_tail_ub * half, I2_tail_ub * half)

    qhat = alpha / (1 - q) * I2
    sq = qhat.sqrt()
    sq_c = acb(sq)

    def f_qnew(z, _):
        return (-z * z * half_c).exp() * inv_s2pi_c * (sq_c * z).tanh() ** 2

    def f_E1(z, _):
        w = sq_c * z
        return (-z * z * half_c).exp() * inv_s2pi_c * (w + (acb(1) + (-acb(2) * w).exp()).log())

    qnew_main = arb(2) * acb.integral(f_qnew, acb(0), acb(L), rel_tol=rtol).real
    qnew_tail_ub = (arb(2) / L_arb) * phi_L
    q_new = qnew_main + arb(qnew_tail_ub * half, qnew_tail_ub * half)

    E1_main = arb(2) * acb.integral(f_E1, acb(0), acb(L), rel_tol=rtol).real
    E1_tail_ub = arb(2) * (sq + arb(2).log() / L_arb) * phi_L
    E1 = E1_main + arb(E1_tail_ub * half, E1_tail_ub * half)

    E2_main = acb.integral(f_E2, acb(-L), acb(L), rel_tol=rtol).real
    A2 = half * u * u + arb(3) * u / L_arb + arb(3) / (u * L_arb ** 3)
    E2_tail_mag = (arb(2).log() / L_arb + A2 * (L_arb + arb(1) / L_arb)) * phi_L
    E2 = E2_main + arb(-E2_tail_mag * half, E2_tail_mag * half)

    F = -half * qhat * (1 - q) + E1 + alpha * E2
    return {"I2": I2, "qhat": qhat, "q_new": q_new, "g": q_new - q, "E1": E1, "E2": E2, "F": F}


def verify_contraction_on_shmalo_rect(cert):
    """
    Certify across the full Shmalo rectangle [a_lo, a_hi] x [q_lo, q_hi] that:
      1. T_alpha(q) in (q_lo, q_hi)
      2. E2(u) < -1.0 < 0 (envelope derivative dF/dalpha < 0)
      3. 0 < dT_alpha/dq < 0.85 < 1 (strict contraction => unique C^1 fixed point q(alpha))
    """
    arb = flint.arb
    acb = flint.acb
    a_lo = rat_to_arb(cert["shmalo_rect_alpha_rat"][0])
    a_hi = rat_to_arb(cert["shmalo_rect_alpha_rat"][1])
    q_lo = rat_to_arb(cert["shmalo_rect_q_rat"][0])
    q_hi = rat_to_arb(cert["shmalo_rect_q_rat"][1])
    a_iv = arb((a_lo + a_hi) / 2, (a_hi - a_lo) / 2)
    q_iv = arb((q_lo + q_hi) / 2, (q_hi - q_lo) / 2)

    L = 16
    L_arb = arb(L)
    half = arb("0.5")
    inv_s2pi = (2 * arb.pi()).rsqrt()
    inv_s2 = arb(2).rsqrt()
    phi_L = (-L_arb * L_arb * half).exp() * inv_s2pi

    r = eval_gardner_arb(a_iv, q_iv, L=L, tol_bits=55)
    # Check self-mapping T_alpha([q_lo, q_hi]) subset (q_lo, q_hi) via monotonicity + endpoints!
    r_qlo = eval_gardner_arb(a_iv, q_lo, L=L, tol_bits=55)
    r_qhi = eval_gardner_arb(a_iv, q_hi, L=L, tol_bits=55)
    maps_inside = bool(r_qlo["q_new"] > q_lo) and bool(r_qhi["q_new"] < q_hi)
    env_neg = bool(r["E2"] < arb(-1))

    # Derivative dT/dq = (dT/dqhat) * (dqhat/dq):
    #   dT/dqhat = (1/sigma) * E[Z * tanh(sigma Z) * sech^2(sigma Z)]
    #   dI2/du   = -2 * E[Z * R(uZ)^2 * (uZ + R(uZ))]
    #   dqhat/dq = alpha/(1-q)^2 * (I2 + (1-q) * (dI2/du) * du/dq), du/dq = 1/(2*sqrt(q)*(1-q)^{3/2})
    u = (q_iv / (1 - q_iv)).sqrt()
    sq = r["qhat"].sqrt()
    u_c = acb(u)
    sq_c = acb(sq)
    inv_s2pi_c = acb(inv_s2pi)
    inv_s2_c = acb(inv_s2)
    half_c = acb(half)
    rtol = 2.0 ** (-55)

    def f_dT_dqhat(z, _):
        th = (sq_c * z).tanh()
        sech2 = acb(1) - th * th
        return (-z * z * half_c).exp() * inv_s2pi_c * z * th * sech2

    # Integrand is even in z, bounded on |z|>=L by |z| * phi(z) => tail <= 2*phi(L)
    dT_main = arb(2) * acb.integral(f_dT_dqhat, acb(0), acb(L), rel_tol=rtol).real
    dT_tail = arb(2) * phi_L
    dT_dqhat = (dT_main + arb(0, dT_tail)) / sq

    def f_dI2_du(z, _):
        uz = u_c * z
        ph = (-uz * uz * half_c).exp() * inv_s2pi_c
        Ph = half_c * (-uz * inv_s2_c).erfc()
        R = ph / Ph
        return (-z * z * half_c).exp() * inv_s2pi_c * (-acb(2)) * z * R * R * (uz + R)

    dI2_main = acb.integral(f_dI2_du, acb(-L), acb(L), rel_tol=rtol).real
    # Tail bound for |2 z R(uz)^2 (uz + R(uz))|:
    # For z>=L: R(uz) <= 1, |uz + R| <= uz + 1, so integrand <= 2 (u z^2 + z) phi(z)
    # For z<=-L (y=-z>=L): R(-uy) < uy + 1/(uL), |R(-uy) - uy| < 1/(uL) (Mills!) => |2 y R^2 / (uL)| <= 2 A1^2 y^3/(uL) phi(y)
    # Use very generous safe bound: |2 z R^2 (uz + R)| <= 4 * (u+1)^3 * (|z|^3 + 1) * phi(z)
    # int_L^inf (y^3 + 1) phi(y) dy <= (L^2 + 2 + 1/L) * phi(L)
    dI2_tail = arb(8) * (u + 1) ** 3 * (L_arb * L_arb + 3) * phi_L
    dI2_du = dI2_main + arb(0, dI2_tail)

    du_dq = arb(1) / (arb(2) * q_iv.sqrt() * (1 - q_iv) ** arb("1.5"))
    dqhat_dq = a_iv / ((1 - q_iv) ** 2) * (r["I2"] + (1 - q_iv) * dI2_du * du_dq)
    dT_dq = dT_dqhat * dqhat_dq
    is_contraction = bool(dT_dq > arb(0)) and bool(dT_dq < arb("0.85"))
    return {
        "maps_inside": maps_inside,
        "env_neg": env_neg,
        "is_contraction": is_contraction,
        "E2_enclosure": r["E2"].str(18),
        "T_rect_enclosure": r["q_new"].str(18),
        "dT_dq_enclosure": dT_dq.str(18),
    }


def verify_cert(cert, check_rect=True):
    flint.ctx.dps = 105
    # 1. Exact rational SOTA comparison
    sota_lb = Fraction(*cert["sota_lb_rat"])
    sota_ub = Fraction(*cert["sota_ub_rat"])
    a_lb = Fraction(*cert["alpha_lb_rat"])
    a_ub = Fraction(*cert["alpha_ub_rat"])
    if not (a_lb > sota_lb):
        return False, f"alpha_lb ({float(a_lb)}) does not strictly beat SOTA LB ({float(sota_lb)})", {}
    if not (a_ub < sota_ub):
        return False, f"alpha_ub ({float(a_ub)}) does not strictly beat SOTA UB ({float(sota_ub)})", {}
    if not (a_lb < a_ub):
        return False, "alpha_lb >= alpha_ub", {}

    ql_L = Fraction(*cert["lb_q_bracket_rat"][0])
    qh_L = Fraction(*cert["lb_q_bracket_rat"][1])
    ql_U = Fraction(*cert["ub_q_bracket_rat"][0])
    qh_U = Fraction(*cert["ub_q_bracket_rat"][1])
    q_rect_lo = Fraction(*cert["shmalo_rect_q_rat"][0])
    q_rect_hi = Fraction(*cert["shmalo_rect_q_rat"][1])
    if not (q_rect_lo < ql_L < qh_L < q_rect_hi and q_rect_lo < ql_U < qh_U < q_rect_hi):
        return False, "q brackets outside Shmalo rectangle", {}

    rect_info = {}
    if check_rect:
        rect_info = verify_contraction_on_shmalo_rect(cert)
        if not (rect_info["maps_inside"] and rect_info["env_neg"] and rect_info["is_contraction"]):
            return False, f"Shmalo rectangle contraction/monotonicity failed: {rect_info}", rect_info

    arb = flint.arb
    L = int(cert["tail_cutoff_L"])

    # 2. Certify LB endpoint
    a_lb_arb = rat_to_arb(cert["alpha_lb_rat"])
    qlL_arb = rat_to_arb(cert["lb_q_bracket_rat"][0])
    qhL_arb = rat_to_arb(cert["lb_q_bracket_rat"][1])
    r_lo_L = eval_gardner_arb(a_lb_arb, qlL_arb, L=L, tol_bits=200)
    r_hi_L = eval_gardner_arb(a_lb_arb, qhL_arb, L=L, tol_bits=200)
    if not bool(r_lo_L["g"] > 0):
        return False, f"LB IVT failed: g(q_lo) = {r_lo_L['g'].str(18)} not > 0", {}
    if not bool(r_hi_L["g"] < 0):
        return False, f"LB IVT failed: g(q_hi) = {r_hi_L['g'].str(18)} not < 0", {}
    q_iv_L = arb((qlL_arb + qhL_arb) / 2, (qhL_arb - qlL_arb) / 2)
    r_iv_L = eval_gardner_arb(a_lb_arb, q_iv_L, L=L, tol_bits=200)
    if not bool(r_iv_L["F"] > 0):
        return False, f"LB sign failed: F(alpha_lb, [q_lo, q_hi]) = {r_iv_L['F'].str(22)} not > 0", {}

    # 3. Certify UB endpoint
    a_ub_arb = rat_to_arb(cert["alpha_ub_rat"])
    qlU_arb = rat_to_arb(cert["ub_q_bracket_rat"][0])
    qhU_arb = rat_to_arb(cert["ub_q_bracket_rat"][1])
    r_lo_U = eval_gardner_arb(a_ub_arb, qlU_arb, L=L, tol_bits=200)
    r_hi_U = eval_gardner_arb(a_ub_arb, qhU_arb, L=L, tol_bits=200)
    if not bool(r_lo_U["g"] > 0):
        return False, f"UB IVT failed: g(q_lo) = {r_lo_U['g'].str(18)} not > 0", {}
    if not bool(r_hi_U["g"] < 0):
        return False, f"UB IVT failed: g(q_hi) = {r_hi_U['g'].str(18)} not < 0", {}
    q_iv_U = arb((qlU_arb + qhU_arb) / 2, (qhU_arb - qlU_arb) / 2)
    r_iv_U = eval_gardner_arb(a_ub_arb, q_iv_U, L=L, tol_bits=200)
    if not bool(r_iv_U["F"] < 0):
        return False, f"UB sign failed: F(alpha_ub, [q_lo, q_hi]) = {r_iv_U['F'].str(22)} not < 0", {}

    return True, "PASS", {
        "rect": rect_info,
        "lb_g_lo": r_lo_L["g"].str(20),
        "lb_g_hi": r_hi_L["g"].str(20),
        "lb_F": r_iv_L["F"].str(24),
        "ub_g_lo": r_lo_U["g"].str(20),
        "ub_g_hi": r_hi_U["g"].str(20),
        "ub_F": r_iv_U["F"].str(24),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert", type=Path, default=DEFAULT_cert_path)
    ap.add_argument("--out", type=Path, default=DEFAULT_receipt_path)
    args = ap.parse_args()
    cert_path, receipt_path = args.cert, args.out
    t0 = time.time()
    cert_bytes = cert_path.read_bytes()
    sha = hashlib.sha256(cert_bytes).hexdigest()
    cert = json.loads(cert_bytes.decode("utf-8"))

    ok, msg, details = verify_cert(cert, check_rect=True)
    t_main = time.time() - t0
    print(f"[Engine 1 FLINT-Arb] Main verification: {msg} ({t_main:.2f}s)")
    print(f"  Shmalo rect: {details.get('rect')}")
    print(f"  LB F = {details.get('lb_F')}")
    print(f"  UB F = {details.get('ub_F')}")
    _require(ok, f"Main verification failed: {msg}")

    # 4 Adversarial Negative Controls (MUST ALL REJECT!)
    ncs = []
    # NC1: Shift BOTH alpha_lb and alpha_ub upward by +1e-50 so alpha_lb > alpha_* while alpha_lb < alpha_ub!
    # Must fail specifically on the Gardner free-energy sign check F(alpha_lb) > 0!
    c1 = copy.deepcopy(cert)
    f1l = Fraction(*c1["alpha_lb_rat"]) + Fraction(1, 10 ** 50)
    f1u = Fraction(*c1["alpha_ub_rat"]) + Fraction(1, 10 ** 50)
    c1["alpha_lb_rat"] = [f1l.numerator, f1l.denominator]
    c1["alpha_ub_rat"] = [f1u.numerator, f1u.denominator]
    c1["lb_q_bracket_rat"] = copy.deepcopy(cert["ub_q_bracket_rat"])
    ok1, m1, _ = verify_cert(c1, check_rect=False)
    ncs.append({"name": "NC1_alpha_lb_above_star_F_sign", "rejected": not ok1, "reason": m1})

    # NC2: Shift BOTH alpha_lb and alpha_ub downward by -1e-50 so alpha_ub < alpha_* while alpha_lb < alpha_ub!
    # Must fail specifically on the Gardner free-energy sign check F(alpha_ub) < 0!
    c2 = copy.deepcopy(cert)
    f2l = Fraction(*c2["alpha_lb_rat"]) - Fraction(1, 10 ** 50)
    f2u = Fraction(*c2["alpha_ub_rat"]) - Fraction(1, 10 ** 50)
    c2["alpha_lb_rat"] = [f2l.numerator, f2l.denominator]
    c2["alpha_ub_rat"] = [f2u.numerator, f2u.denominator]
    c2["ub_q_bracket_rat"] = copy.deepcopy(cert["lb_q_bracket_rat"])
    ok2, m2, _ = verify_cert(c2, check_rect=False)
    ncs.append({"name": "NC2_alpha_ub_below_star_F_sign", "rejected": not ok2, "reason": m2})

    # NC3: Corrupt lb_q_bracket upward by +1e-53 (IVT must fail!)
    c3 = copy.deepcopy(cert)
    for k in (0, 1):
        fk = Fraction(*c3["lb_q_bracket_rat"][k]) + Fraction(1, 10 ** 53)
        c3["lb_q_bracket_rat"][k] = [fk.numerator, fk.denominator]
    ok3, m3, _ = verify_cert(c3, check_rect=False)
    ncs.append({"name": "NC3_corrupt_q_bracket", "rejected": not ok3, "reason": m3})

    # NC4: Weaken alpha_lb below SOTA LB
    c4 = copy.deepcopy(cert)
    c4["alpha_lb_rat"] = [8330785997394, 10000000000000]
    ok4, m4, _ = verify_cert(c4, check_rect=False)
    ncs.append({"name": "NC4_weaken_below_sota", "rejected": not ok4, "reason": m4})

    for nc in ncs:
        print(f"  {nc['name']}: rejected={nc['rejected']} ({nc['reason']})")
        _require(nc["rejected"], f"Negative control {nc['name']} WAS NOT REJECTED!")

    receipt = {
        "engine": "Engine 1: python-flint 0.9.0 (350-bit Arb + acb.integral + Mills tails)",
        "cert_sha256": sha,
        "status": "PASS",
        "details": details,
        "negative_controls": ncs,
        "negative_controls_passed": f"{sum(1 for x in ncs if x['rejected'])}/{len(ncs)}",
        "wall_time_s": round(time.time() - t0, 3),
    }
    receipt_path.parent.mkdir(parents=True, exist_ok=True)
    receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(f"Saved {receipt_path} in {time.time()-t0:.2f}s — ALL CHECKS + 4/4 NCs PASSED!")


if __name__ == "__main__":
    main()
