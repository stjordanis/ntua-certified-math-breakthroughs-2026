#!/usr/bin/env python3
"""
Engine 2 (Zero-FLINT, Zero-Shared-Code Pure-Python mpmath.iv Verifier + 4 Negative Controls)
for C_{16a} (Brezis-Gallouet-Wainger remainder constant on T^2).

Uses an independent Euler-Maclaurin Bernoulli-number enclosure of the Hurwitz tails
(ZERO calls to flint, ZERO calls to zeta()), outward-rounded mpmath.iv at 95 decimal digits.
"""
import copy
import argparse
import hashlib
import json
import time
from fractions import Fraction
from pathlib import Path
import mpmath
from mpmath import iv

iv.dps = 95

REPO_ROOT = Path(__file__).resolve().parents[4]
DEFAULT_cert_path = REPO_ROOT / "outputs/wave13_20261213/teorth_analytic_breaker_f/certificates/c16a_double_wr_cert.json"
DEFAULT_receipt_path = Path(__file__).resolve().parent.parent / "logs" / "c16a_engine2_mpmath_v1_1_receipt.json"


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")

# Precompute exact rational Bernoulli numbers B_{2k} for k = 1..16 via Akiyama-Tanigawa!
def compute_bernoulli_even(max_k=16):
    # Exact Fractions
    A = [Fraction(0)] * (2 * max_k + 2)
    B = {}
    for m in range(2 * max_k + 1):
        A[m] = Fraction(1, m + 1)
        for j in range(m, 0, -1):
            A[j - 1] = j * (A[j - 1] - A[j])
        if m >= 2 and m % 2 == 0:
            B[m] = A[0]
    return B

BERN_EVEN = compute_bernoulli_even(24)


def rat_to_iv(s: str):
    f = Fraction(s)
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def hurwitz_tail_em(s: int, N1: int, K_bern: int = 10):
    """
    Rigorous outward enclosure of sum_{x = N1}^inf x^{-s} (for integer s >= 3, N1 >= 2)
    using exact Euler-Maclaurin with Bernoulli numbers B_{2k}.
    Since f(x) = x^{-s} has derivatives of alternating sign, the remainder R_K lies
    strictly between 0 and the next Bernoulli term (k = K_bern + 1)!
    """
    n = iv.mpf(N1)
    # Integral_{N1}^inf x^{-s} dx = N1^{1-s} / (s-1)
    n_inv = iv.mpf(1) / n
    p = n_inv ** (s - 1)
    total = p / iv.mpf(s - 1) + (p * n_inv) / iv.mpf(2)

    # Falling product s*(s+1)*...*(s+2k-2) / (2k)! * B_{2k} * N1^{-(s+2k-1)}
    # Check k=1: B_2/2! * s * N1^{-(s+1)} = (1/12) * s * N1^{-(s+1)}
    # Verify: sum_{x>=N1} x^{-s} = N1^{1-s}/(s-1) + 1/2 N1^{-s} + (s/12) N1^{-(s+1)} - ...
    coeff = iv.mpf(1)
    n_pow = p * n_inv  # N1^{-s}
    for k in range(1, K_bern + 2):
        # Update rising product / (2k)!
        # For k=1: factor = s / 2; for k>=2: multiply by (s+2k-3)*(s+2k-2) / ((2k-1)*(2k))
        if k == 1:
            coeff = iv.mpf(s) / iv.mpf(2)
            n_pow = n_pow * n_inv  # N1^{-(s+1)}
        else:
            coeff = coeff * iv.mpf((s + 2 * k - 3) * (s + 2 * k - 2)) / iv.mpf((2 * k - 1) * (2 * k))
            n_pow = n_pow * n_inv * n_inv  # N1^{-(s+2k-1)}
        b_rat = BERN_EVEN[2 * k]
        term = (iv.mpf(b_rat.numerator) / iv.mpf(b_rat.denominator)) * coeff * n_pow
        if k <= K_bern:
            total = total + term
        else:
            # Remainder lies strictly between 0 and term!
            lo = min(iv.mpf(0).a, term.a)
            hi = max(iv.mpf(0).b, term.b)
            total = total + iv.mpf([lo, hi])
    return total


def eval_G_S1_S2_mpmath(mu, N_rows=85, M_terms=42):
    pi = iv.pi
    a2 = iv.mpf(1) / mu
    a = iv.sqrt(a2)
    N_eff = max(N_rows, int(float(a.b) * 2.4) + 10)
    Nf = iv.mpf(N_eff)

    def coth_pi(u):
        return iv.mpf(1) + iv.mpf(2) / (iv.exp(iv.mpf(2) * pi * u) - iv.mpf(1))

    def expp(u):
        return iv.mpf(2) / (iv.exp(iv.mpf(2) * pi * u) - iv.mpf(1))

    def sinh_iv(u):
        eu = iv.exp(u)
        return (eu - iv.mpf(1) / eu) / iv.mpf(2)

    G = pi * pi / iv.mpf(3) - (pi / a) * coth_pi(a) + iv.mpf(1) / a2
    sh_a = sinh_iv(pi * a)
    S2_sum = (pi / (iv.mpf(2) * a**3)) * coth_pi(a) + (pi * pi / (iv.mpf(2) * a2)) / (sh_a * sh_a) - iv.mpf(1) / (a2 * a2)

    for x in range(1, N_eff + 1):
        xf = iv.mpf(x)
        x2 = xf * xf
        s = iv.sqrt(x2 + a2)
        G = G + iv.mpf(2) * pi * ((iv.mpf(1) / xf - iv.mpf(1) / s) + (expp(xf) / xf - expp(s) / s))
        sh_s = sinh_iv(pi * s)
        S2_sum = S2_sum + iv.mpf(2) * ((pi / (iv.mpf(2) * s**3)) * coth_pi(s) + (pi * pi / (iv.mpf(2) * (x2 + a2))) / (sh_s * sh_s))

    # Alternating binomial tail with independent Euler-Maclaurin Hurwitz sums
    tail_G = iv.mpf(0)
    c_bin = iv.mpf(1)
    a2_pow = iv.mpf(1)
    for m in range(1, M_terms + 1):
        c_bin = c_bin * iv.mpf(2 * m - 1) / iv.mpf(2 * m)
        a2_pow = a2_pow * a2
        sgn = iv.mpf(1) if (m % 2 == 1) else iv.mpf(-1)
        tail_G = tail_G + sgn * c_bin * a2_pow * hurwitz_tail_em(2 * m + 1, N_eff + 1, K_bern=18)
    rem_G = (c_bin * iv.mpf(2 * M_terms + 1) / iv.mpf(2 * M_terms + 2)) * (a2_pow * a2) * hurwitz_tail_em(2 * M_terms + 3, N_eff + 1, K_bern=8)
    tail_G = tail_G + iv.mpf([-rem_G.b, rem_G.b])

    tail_S2 = iv.mpf(0)
    c_bin = iv.mpf(1)
    a2_pow = iv.mpf(1)
    for m in range(0, M_terms + 1):
        if m > 0:
            c_bin = c_bin * iv.mpf(2 * m - 1) / iv.mpf(2 * m)
            a2_pow = a2_pow * a2
        sgn = iv.mpf(1) if (m % 2 == 0) else iv.mpf(-1)
        tail_S2 = tail_S2 + sgn * iv.mpf(2 * m + 1) * c_bin * a2_pow * hurwitz_tail_em(2 * m + 3, N_eff + 1, K_bern=18)
    rem_S2 = iv.mpf(2 * M_terms + 3) * (c_bin * iv.mpf(2 * M_terms + 1) / iv.mpf(2 * M_terms + 2)) * (a2_pow * a2) * hurwitz_tail_em(2 * M_terms + 5, N_eff + 1, K_bern=8)
    tail_S2 = tail_S2 + iv.mpf([-rem_S2.b, rem_S2.b])

    exp_G = iv.mpf(20) * iv.exp(-iv.mpf(2) * pi * Nf)
    exp_S2 = iv.mpf(250) * iv.exp(-iv.mpf(2) * pi * Nf)
    G = G + iv.mpf(2) * pi * tail_G + iv.mpf([-exp_G.b, exp_G.b])
    S2_sum = S2_sum + pi * tail_S2 + iv.mpf([-exp_S2.b, exp_S2.b])
    S2 = a2 * a2 * S2_sum
    S1 = G - mu * S2
    return G, S1, S2


def eval_G_only_mpmath(mu, N_rows=50, M_terms=32):
    pi = iv.pi
    a2 = iv.mpf(1) / mu
    a = iv.sqrt(a2)
    N_eff = max(N_rows, int(float(a.b) * 1.9) + 10)
    Nf = iv.mpf(N_eff)

    def coth_pi(u):
        return iv.mpf(1) + iv.mpf(2) / (iv.exp(iv.mpf(2) * pi * u) - iv.mpf(1))

    def expp(u):
        return iv.mpf(2) / (iv.exp(iv.mpf(2) * pi * u) - iv.mpf(1))

    G = pi * pi / iv.mpf(3) - (pi / a) * coth_pi(a) + iv.mpf(1) / a2
    for x in range(1, N_eff + 1):
        xf = iv.mpf(x)
        s = iv.sqrt(xf * xf + a2)
        G = G + iv.mpf(2) * pi * ((iv.mpf(1) / xf - iv.mpf(1) / s) + (expp(xf) / xf - expp(s) / s))

    tail_G = iv.mpf(0)
    c_bin = iv.mpf(1)
    a2_pow = iv.mpf(1)
    for m in range(1, M_terms + 1):
        c_bin = c_bin * iv.mpf(2 * m - 1) / iv.mpf(2 * m)
        a2_pow = a2_pow * a2
        sgn = iv.mpf(1) if (m % 2 == 1) else iv.mpf(-1)
        tail_G = tail_G + sgn * c_bin * a2_pow * hurwitz_tail_em(2 * m + 1, N_eff + 1, K_bern=(18 if N_rows >= 80 else 10))
    rem_G = (c_bin * iv.mpf(2 * M_terms + 1) / iv.mpf(2 * M_terms + 2)) * (a2_pow * a2) * hurwitz_tail_em(2 * M_terms + 3, N_eff + 1, K_bern=5)
    tail_G = tail_G + iv.mpf([-rem_G.b, rem_G.b])
    exp_G = iv.mpf(20) * iv.exp(-iv.mpf(2) * pi * Nf)
    return G + iv.mpf(2) * pi * tail_G + iv.mpf([-exp_G.b, exp_G.b])


def verify_cert(cert: dict, full_ub: bool = True):
    lb_t = rat_to_iv(cert["certified_lb_exact"])
    ub_t = rat_to_iv(cert["certified_ub_exact"])
    mu_lb = rat_to_iv(cert["lb_witness"]["mu_exact"])
    if not (mu_lb.a > 0):
        return False, "mu <= 0"

    G, S1, S2 = eval_G_S1_S2_mpmath(mu_lb, N_rows=120, M_terms=44)
    if not (S1.a > 0 and S2.a > 0):
        return False, "Non-positive S1/S2"
    delta = S2 / S1
    if not (delta.a >= 1):
        return False, "delta < 1"
    L_val = G * G / (iv.pi * S1) - iv.log(delta) - iv.log(iv.mpf(1) + iv.log(delta))
    if not (L_val.a > lb_t.b):
        return False, f"LB failed: L.a={mpmath.nstr(L_val.a, 58)} <= lb.b={mpmath.nstr(lb_t.b, 58)}"

    cov = cert["ub_cover"]
    ivs = cov["intervals"]
    if Fraction(ivs[0]["dL"]) != Fraction(1, 1) or Fraction(ivs[-1]["dR"]) != Fraction(cov["delta_tail_cutoff"]):
        return False, "Cover endpoints mismatch"
    for i, iv_rec in enumerate(ivs):
        dL = Fraction(iv_rec["dL"]); dR = Fraction(iv_rec["dR"]); mr = Fraction(iv_rec["mu"])
        if not (dL < dR and mr > 0):
            return False, f"Bad interval {i}"
        if i + 1 < len(ivs) and dR != Fraction(ivs[i + 1]["dL"]):
            return False, f"Gap at {i}"

    worst_ub_b = iv.mpf(-1000).b
    if full_ub:
        for i, iv_rec in enumerate(ivs):
            dL_i = rat_to_iv(iv_rec["dL"])
            dR_i = rat_to_iv(iv_rec["dR"])
            mu_i = rat_to_iv(iv_rec["mu"])
            near = abs(float(dL_i.a) - 3.9288361657) < 0.01
            G_i = eval_G_only_mpmath(mu_i, N_rows=(110 if near else 45), M_terms=(40 if near else 20))
            uL = G_i * (iv.mpf(1) + mu_i * dL_i) / iv.pi - iv.log(dL_i) - iv.log(iv.mpf(1) + iv.log(dL_i))
            uR = G_i * (iv.mpf(1) + mu_i * dR_i) / iv.pi - iv.log(dR_i) - iv.log(iv.mpf(1) + iv.log(dR_i))
            if not (uL.b < ub_t.a and uR.b < ub_t.a):
                return False, f"UB failed at interval {i}: uL.b={mpmath.nstr(uL.b, 58)}, uR.b={mpmath.nstr(uR.b, 58)}"
            if uL.b > worst_ub_b: worst_ub_b = uL.b
            if uR.b > worst_ub_b: worst_ub_b = uR.b

    # Analytic tail
    D0_rat = Fraction(cov["delta_tail_cutoff"])
    D0 = iv.mpf(D0_rat.numerator) / iv.mpf(D0_rat.denominator)
    lnD0 = iv.log(D0)
    a0_sq = D0 * lnD0
    a0 = iv.sqrt(a0_sq)
    M_tail = int(cov["tail_M"])
    Mh = iv.mpf(2 * M_tail + 1) / iv.mpf(2)
    H_M = sum((iv.mpf(1) / iv.mpf(j) for j in range(1, M_tail + 1)), iv.mpf(0))
    exp_sum = sum((iv.mpf(1) / (iv.mpf(x) * (iv.exp(iv.mpf(2) * iv.pi * iv.mpf(x)) - iv.mpf(1))) for x in range(1, 12)), iv.mpf(0))
    exp_sum = exp_sum + iv.mpf(2) * iv.exp(-iv.mpf(24) * iv.pi)
    C_tail = (
        iv.pi / iv.mpf(3)
        + iv.mpf(2) * (H_M - iv.log(iv.mpf(2) * Mh))
        + iv.mpf(4) * exp_sum
        + iv.mpf(1) / (iv.pi * a0_sq)
        + iv.mpf(2) * iv.log(Mh / a0 + iv.sqrt(iv.mpf(1) + (Mh * Mh) / a0_sq))
    )
    if not (lnD0.a > iv.exp(iv.mpf(1) - C_tail).b):
        return False, "Tail monotonicity failed"
    tail_ub = iv.mpf(1) + C_tail + (iv.log(lnD0) + C_tail) / lnD0
    if not (tail_ub.b < ub_t.a):
        return False, f"Analytic tail failed: {tail_ub.b}"

    return True, {
        "L_lb_lower": mpmath.nstr(L_val.a, 60),
        "L_lb_upper": mpmath.nstr(L_val.b, 60),
        "worst_ub_upper": mpmath.nstr(worst_ub_b, 60),
        "tail_ub_upper": mpmath.nstr(tail_ub.b, 25),
        "num_intervals_checked": len(ivs) if full_ub else 0,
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

    ok, info = verify_cert(cert, full_ub=True)
    print(f"Engine 2 (mpmath.iv 95-dps Euler-Maclaurin) Main Verify: PASS={ok} ({time.time() - t0:.2f}s)")
    print(json.dumps(info, indent=2))
    _require(ok, f"Engine 2 failed: {info}")

    ncs = []
    c1 = copy.deepcopy(cert)
    f_lb = Fraction(c1["certified_lb_exact"]) + Fraction(2, 10**52)
    c1["certified_lb_exact"] = f"{f_lb.numerator}/{f_lb.denominator}"
    ok1, m1 = verify_cert(c1, full_ub=False)
    ncs.append({"id": "NC1_inflate_LB", "rejected": (not ok1), "reason": str(m1)})

    c2 = copy.deepcopy(cert)
    f_ub = Fraction(c2["certified_ub_exact"]) - Fraction(2, 10**52)
    c2["certified_ub_exact"] = f"{f_ub.numerator}/{f_ub.denominator}"
    ok2, m2 = verify_cert(c2, full_ub=True)
    ncs.append({"id": "NC2_deflate_UB", "rejected": (not ok2), "reason": str(m2)})

    c3 = copy.deepcopy(cert)
    c3["ub_cover"]["intervals"][5]["dL"] = "2/1"
    ok3, m3 = verify_cert(c3, full_ub=False)
    ncs.append({"id": "NC3_cover_gap", "rejected": (not ok3), "reason": str(m3)})

    c4 = copy.deepcopy(cert)
    c4["ub_cover"]["delta_tail_cutoff"] = "10/1"
    c4["ub_cover"]["intervals"][-1]["dR"] = "10/1"
    ok4, m4 = verify_cert(c4, full_ub=False)
    ncs.append({"id": "NC4_bad_tail_cutoff", "rejected": (not ok4), "reason": str(m4)})

    for nc in ncs:
        print(f"  {nc['id']}: REJECTED={nc['rejected']} ({nc['reason'][:90]})")
        _require(nc["rejected"], f"NC {nc['id']} NOT rejected!")

    receipt = {
        "engine": "Engine 2: Pure-Python mpmath.iv (95 dps, Euler-Maclaurin Bernoulli tails, zero FLINT)",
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
