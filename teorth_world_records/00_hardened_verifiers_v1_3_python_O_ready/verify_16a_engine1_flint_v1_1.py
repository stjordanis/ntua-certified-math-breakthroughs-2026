#!/usr/bin/env python3
"""
Engine 1 (Independent 350-bit python-flint Arb Verifier + 4 Negative Controls)
for C_{16a} (Brezis-Gallouet-Wainger remainder constant on T^2).
"""
import copy
import argparse
import hashlib
import json
import time
from fractions import Fraction
from pathlib import Path
import flint

flint.ctx.dps = 115
arb = flint.arb

REPO_ROOT = Path(__file__).resolve().parents[4]
DEFAULT_cert_path = REPO_ROOT / "outputs/wave13_20261213/teorth_analytic_breaker_f/certificates/c16a_double_wr_cert.json"
DEFAULT_receipt_path = Path(__file__).resolve().parent.parent / "logs" / "c16a_engine1_flint_v1_1_receipt.json"


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def rat_to_arb(s: str) -> arb:
    f = Fraction(s)
    return arb(f.numerator) / arb(f.denominator)


def coth_pi(u: arb) -> arb:
    return arb(1) + arb(2) / ((arb(2) * arb.pi() * u).exp() - arb(1))


def exp_tail_factor(u: arb) -> arb:
    return arb(2) / ((arb(2) * arb.pi() * u).exp() - arb(1))


def eval_G_S1_S2_rigorous(mu: arb, N_rows: int = 110, M_terms: int = 46):
    pi = arb.pi()
    a2 = arb(1) / mu
    a = a2.sqrt()
    N_eff = max(N_rows, int(float(a.upper()) * 2.5) + 12)
    Nf = arb(N_eff)
    _require(bool(Nf > a), "Binomial series requires N_eff > a")

    G = pi * pi / arb(3) - (pi / a) * coth_pi(a) + arb(1) / a2
    sh_a = (pi * a).sinh()
    S2_sum = (pi / (arb(2) * a**3)) * coth_pi(a) + (pi * pi / (arb(2) * a2)) / (sh_a * sh_a) - arb(1) / (a2 * a2)

    for x in range(1, N_eff + 1):
        xf = arb(x)
        x2 = xf * xf
        s = (x2 + a2).sqrt()
        G += arb(2) * pi * ((arb(1) / xf - arb(1) / s) + (exp_tail_factor(xf) / xf - exp_tail_factor(s) / s))
        sh_s = (pi * s).sinh()
        S2_sum += arb(2) * ((pi / (arb(2) * s**3)) * coth_pi(s) + (pi * pi / (arb(2) * (x2 + a2))) / (sh_s * sh_s))

    # Alternating binomial tail for G
    tail_G = arb(0)
    c_bin = arb(1)
    a2_pow = arb(1)
    for m in range(1, M_terms + 1):
        c_bin = c_bin * arb(2 * m - 1) / arb(2 * m)
        a2_pow *= a2
        sgn = arb(1) if (m % 2 == 1) else arb(-1)
        tail_G += sgn * c_bin * a2_pow * arb(2 * m + 1).zeta(Nf + arb(1))
    rem_G = (c_bin * arb(2 * M_terms + 1) / arb(2 * M_terms + 2)) * (a2_pow * a2) * arb(2 * M_terms + 3).zeta(Nf + arb(1))
    tail_G += arb(0, rem_G.upper())

    # Alternating binomial tail for S2_sum
    tail_S2 = arb(0)
    c_bin = arb(1)
    a2_pow = arb(1)
    for m in range(0, M_terms + 1):
        if m > 0:
            c_bin = c_bin * arb(2 * m - 1) / arb(2 * m)
            a2_pow *= a2
        sgn = arb(1) if (m % 2 == 0) else arb(-1)
        tail_S2 += sgn * arb(2 * m + 1) * c_bin * a2_pow * arb(2 * m + 3).zeta(Nf + arb(1))
    rem_S2 = arb(2 * M_terms + 3) * (c_bin * arb(2 * M_terms + 1) / arb(2 * M_terms + 2)) * (a2_pow * a2) * arb(2 * M_terms + 5).zeta(Nf + arb(1))
    tail_S2 += arb(0, rem_S2.upper())

    # Exponential tail remainder for x >= N_eff+1
    # 4*pi * sum_{x>=N+1} 1/(x*(e^{2pi x}-1)) < 4*pi * 2 / (N * e^{2pi N} * (1 - e^{-2pi})) < 20 * e^{-2pi N}
    exp_G = arb(20) * (-arb(2) * pi * Nf).exp()
    exp_S2 = arb(250) * (-arb(2) * pi * Nf).exp()
    G += arb(2) * pi * tail_G + arb(0, exp_G.upper())
    S2_sum += pi * tail_S2 + arb(0, exp_S2.upper())
    S2 = a2 * a2 * S2_sum
    S1 = G - mu * S2
    return G, S1, S2


def eval_G_only(mu: arb, N_rows: int = 55, M_terms: int = 34):
    pi = arb.pi()
    a2 = arb(1) / mu
    a = a2.sqrt()
    N_eff = max(N_rows, int(float(a.upper()) * 1.9) + 10)
    Nf = arb(N_eff)
    G = pi * pi / arb(3) - (pi / a) * coth_pi(a) + arb(1) / a2
    for x in range(1, N_eff + 1):
        xf = arb(x)
        x2 = xf * xf
        s = (x2 + a2).sqrt()
        G += arb(2) * pi * ((arb(1) / xf - arb(1) / s) + (exp_tail_factor(xf) / xf - exp_tail_factor(s) / s))
    tail_G = arb(0)
    c_bin = arb(1)
    a2_pow = arb(1)
    for m in range(1, M_terms + 1):
        c_bin = c_bin * arb(2 * m - 1) / arb(2 * m)
        a2_pow *= a2
        sgn = arb(1) if (m % 2 == 1) else arb(-1)
        tail_G += sgn * c_bin * a2_pow * arb(2 * m + 1).zeta(Nf + arb(1))
    rem_G = (c_bin * arb(2 * M_terms + 1) / arb(2 * M_terms + 2)) * (a2_pow * a2) * arb(2 * M_terms + 3).zeta(Nf + arb(1))
    tail_G += arb(0, rem_G.upper())
    G += arb(2) * pi * tail_G + arb(0, (arb(20) * (-arb(2) * pi * Nf).exp()).upper())
    return G


def verify_cert(cert: dict, quick_ub: bool = False):
    lb_target = rat_to_arb(cert["certified_lb_exact"])
    ub_target = rat_to_arb(cert["certified_ub_exact"])
    mu_lb = rat_to_arb(cert["lb_witness"]["mu_exact"])
    if not (mu_lb > arb(0)):
        return False, "LB mu <= 0"

    # 1. Verify LB (untruncated conditional extremal u_k = 1/(|k|^2 (1 + mu |k|^2)))
    G, S1, S2 = eval_G_S1_S2_rigorous(mu_lb, N_rows=110, M_terms=46)
    if not (S1 > arb(0) and S2 > arb(0)):
        return False, "Non-positive S1 or S2"
    delta = S2 / S1
    if not (delta >= arb(1)):
        return False, "delta < 1"
    L_val = G * G / (arb.pi() * S1) - delta.log() - (arb(1) + delta.log()).log()
    if not (L_val > lb_target):
        return False, f"LB check failed: L={L_val.str(60)} <= target={lb_target.str(60)}"

    # 2. Verify UB cover contiguity + convex endpoint inequalities
    cov = cert["ub_cover"]
    ivs = cov["intervals"]
    if len(ivs) == 0:
        return False, "Empty interval cover"
    if Fraction(ivs[0]["dL"]) != Fraction(1, 1):
        return False, "Cover does not start at delta = 1"
    D0_rat = Fraction(cov["delta_tail_cutoff"])
    if Fraction(ivs[-1]["dR"]) != D0_rat:
        return False, "Cover does not reach delta_tail_cutoff"

    for i, iv in enumerate(ivs):
        dL = Fraction(iv["dL"])
        dR = Fraction(iv["dR"])
        mu_r = Fraction(iv["mu"])
        if not (dL < dR and mu_r > 0):
            return False, f"Invalid interval/mu at {i}"
        if i + 1 < len(ivs) and dR != Fraction(ivs[i + 1]["dL"]):
            return False, f"Gap between interval {i} and {i+1}"

    worst_ub = arb("-1000")
    check_indices = range(len(ivs)) if not quick_ub else [0, len(ivs) // 2, len(ivs) - 1]
    for i in check_indices:
        iv = ivs[i]
        dL_a = rat_to_arb(iv["dL"])
        dR_a = rat_to_arb(iv["dR"])
        mu_a = rat_to_arb(iv["mu"])
        near = abs(float(dL_a.mid()) - 3.9288361657) < 0.01
        G_a = eval_G_only(mu_a, N_rows=(85 if near else 45), M_terms=(40 if near else 22))
        uL = G_a * (arb(1) + mu_a * dL_a) / arb.pi() - dL_a.log() - (arb(1) + dL_a.log()).log()
        uR = G_a * (arb(1) + mu_a * dR_a) / arb.pi() - dR_a.log() - (arb(1) + dR_a.log()).log()
        if not (uL < ub_target and uR < ub_target):
            return False, f"UB endpoint check failed at interval {i}: uL={uL.str(58)}, uR={uR.str(58)}"
        if uL.upper() > worst_ub.upper():
            worst_ub = uL
        if uR.upper() > worst_ub.upper():
            worst_ub = uR

    # 3. Verify analytic tail for all delta >= D0_rat
    D0 = arb(D0_rat.numerator) / arb(D0_rat.denominator)
    lnD0 = D0.log()
    a0_sq = D0 * lnD0
    a0 = a0_sq.sqrt()
    M_tail = int(cov["tail_M"])
    Mh = arb(2 * M_tail + 1) / arb(2)
    H_M = sum((arb(1) / arb(j) for j in range(1, M_tail + 1)), arb(0))
    exp_sum = sum((arb(1) / (arb(x) * ((arb(2) * arb.pi() * arb(x)).exp() - arb(1))) for x in range(1, 12)), arb(0))
    exp_sum += arb(2) * (-arb(24) * arb.pi()).exp()
    C_tail = (
        arb.pi() / arb(3)
        + arb(2) * (H_M - (arb(2) * Mh).log())
        + arb(4) * exp_sum
        + arb(1) / (arb.pi() * a0_sq)
        + arb(2) * (Mh / a0 + (arb(1) + (Mh * Mh) / a0_sq).sqrt()).log()
    )
    # Check monotonicity condition: (ln(u) + C_tail)/u is decreasing for u >= exp(1 - C_tail)
    if not (lnD0 > (arb(1) - C_tail).exp()):
        return False, "Tail monotonicity condition failed"
    tail_ub = arb(1) + C_tail + (lnD0.log() + C_tail) / lnD0
    if not (tail_ub < ub_target):
        return False, f"Analytic tail failed: tail_ub={tail_ub.str(20)}"

    return True, {
        "L_lb_enclosed": L_val.str(62),
        "delta_star_enclosed": delta.str(60),
        "worst_ub_endpoint_enclosed": worst_ub.str(60),
        "tail_ub_enclosed": tail_ub.str(25),
        "num_intervals_checked": len(list(check_indices)),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert", type=Path, default=DEFAULT_cert_path)
    ap.add_argument("--out", type=Path, default=DEFAULT_receipt_path)
    args = ap.parse_args()
    cert_path, receipt_path = args.cert, args.out
    t0 = time.time()
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    sha = hashlib.sha256(cert_path.read_bytes()).hexdigest()

    ok, info = verify_cert(cert, quick_ub=False)
    print(f"Engine 1 (FLINT Arb 350-bit) Main Verify: PASS={ok} ({time.time() - t0:.2f}s)")
    print(json.dumps(info, indent=2))
    _require(ok, f"Main verification failed: {info}")

    # 4 Adversarial Negative Controls (must ALL be REJECTED!)
    ncs = []

    # NC1: Inflate claimed LB above true value (+2e-52)
    c1 = copy.deepcopy(cert)
    f_lb = Fraction(c1["certified_lb_exact"]) + Fraction(2, 10**52)
    c1["certified_lb_exact"] = f"{f_lb.numerator}/{f_lb.denominator}"
    ok1, msg1 = verify_cert(c1, quick_ub=True)
    ncs.append({"id": "NC1_inflate_LB", "rejected": (not ok1), "reason": str(msg1)})

    # NC2: Deflate claimed UB below true value (-2e-52)
    c2 = copy.deepcopy(cert)
    f_ub = Fraction(c2["certified_ub_exact"]) - Fraction(2, 10**52)
    c2["certified_ub_exact"] = f"{f_ub.numerator}/{f_ub.denominator}"
    ok2, msg2 = verify_cert(c2, quick_ub=False)
    ncs.append({"id": "NC2_deflate_UB", "rejected": (not ok2), "reason": str(msg2)})

    # NC3: Introduce a gap in interval cover contiguity
    c3 = copy.deepcopy(cert)
    c3["ub_cover"]["intervals"][10]["dR"] = c3["ub_cover"]["intervals"][10]["dL"]
    ok3, msg3 = verify_cert(c3, quick_ub=True)
    ncs.append({"id": "NC3_cover_gap", "rejected": (not ok3), "reason": str(msg3)})

    # NC4: Corrupt mu in the center interval
    c4 = copy.deepcopy(cert)
    mid_idx = next(i for i, iv in enumerate(c4["ub_cover"]["intervals"]) if iv["mu"] == c4["lb_witness"]["mu_exact"])
    c4["ub_cover"]["intervals"][mid_idx]["mu"] = "1/5"
    ok4, msg4 = verify_cert(c4, quick_ub=False)
    ncs.append({"id": "NC4_corrupt_center_mu", "rejected": (not ok4), "reason": str(msg4)})

    for nc in ncs:
        print(f"  {nc['id']}: REJECTED={nc['rejected']} ({nc['reason'][:90]})")
        _require(nc["rejected"], f"Negative control {nc['id']} was NOT rejected!")

    receipt = {
        "engine": "Engine 1: python-flint 0.9.0 Arb (115 dps / ~382 bits)",
        "certificate_path": str(cert_path),
        "certificate_sha256": sha,
        "status": "PASS",
        "wall_seconds": round(time.time() - t0, 3),
        "details": info,
        "negative_controls": ncs,
        "negative_controls_rejected": f"{sum(x['rejected'] for x in ncs)}/{len(ncs)}",
    }
    receipt_path.parent.mkdir(parents=True, exist_ok=True)
    receipt_path.write_text(json.dumps(receipt, indent=2), encoding="utf-8")
    print(f"Saved receipt to {receipt_path}")


if __name__ == "__main__":
    main()
