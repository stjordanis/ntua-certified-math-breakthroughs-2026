#!/usr/bin/env python3
"""
Engine 1 (FLINT Arb 0.9.0, 100-dps rigorous ball arithmetic + Petras acb.integral)
independent verifier for C_24a <= 683842/100000 = 6.83842.

Checks every analytic hypothesis of the Sharp 1D Extremal All-Dimension Theorem:
  - a > 0, C > 6, 9a <= 2 (so b_min = pi/(9a) >= pi/2), 1 - 18a > 0 (so u*exp(-a u^2/4) increasing on [0,6]),
  - exact strict improvement C < 683885/100000,
  - h_gauss(a, C) via rigorous complex-strip acb.integral,
  - E_sharp(a, C) via BOTH monotone telescoping sum AND direct acb.integral cross-check,
  - margin = h_gauss - E_sharp - 2 > 0,
  - 4/4 adversarial negative controls rejected.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import time
from fractions import Fraction
from pathlib import Path
import flint

REPO_ROOT = Path(__file__).resolve().parents[4]
DEFAULT_CERT_PATH = REPO_ROOT / "outputs" / "wave15_20261214" / "teorth_breaker_h" / "certificates" / "c24a_ub_wr_cert.json"
DEFAULT_OUT_PATH = Path(__file__).resolve().parent.parent / "logs" / "c24a_engine1_flint_v1_1_receipt.json"


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def frac_to_arb(f: Fraction) -> flint.arb:
    return flint.arb(flint.fmpz(f.numerator)) / flint.arb(flint.fmpz(f.denominator))


def verify_case(a_f: Fraction, C_f: Fraction, M_th: int, u_blocks: list[dict], do_cross_check: bool = False) -> dict:
    checks = {
        "a_gt_0": a_f > 0,
        "C_gt_6": C_f > 6,
        "bmin_ge_pi_over_2": 9 * a_f <= 2,          # pi/(9a) >= pi/2 <=> 9a <= 2
        "kappa_le_pi_over_2": 9 * a_f < Fraction(3, 2),
        "u_exp_increasing_on_0_6": 18 * a_f < 1,    # 1 - a*u^2/2 > 0 on [0, 6] <=> 18a < 1
    }
    if not all(checks.values()):
        return {"ok": False, "checks": checks, "reason": "Domain hypothesis failed"}

    pi = flint.arb.pi()
    a = frac_to_arb(a_f)
    C = frac_to_arb(C_f)

    Za = 2 * flint.acb.integral(lambda s, _: (-a * s * s).exp(), 0, 3).real
    ap = pi / (2 * C) + a * C / pi
    am = pi / (2 * C) - a * C / pi
    c = 2 * a * C / pi

    def H_acb(s, _):
        def Gc(z):
            return z * (1 + (z / flint.acb(2).sqrt()).erf()) / 2 + (-z * z / 2).exp() / (2 * pi).sqrt()
        return (-a * s * s).exp() * (Gc(c * s) + Gc(-c * s) - Gc(-3 * ap + am * s) - Gc(-3 * ap - am * s))

    Im = flint.acb.integral(H_acb, 0, 3).real
    hg = (2 / (ap * Za)) * Im

    bmin = pi / (9 * a)
    checks["bmin_arb_ge_pi_over_2"] = bool((bmin - pi / 2) > 0)
    Lam = 1 / (1 - (-pi * bmin).exp())

    _require(M_th % 2 == 0, f"M_th must be even, got {M_th}")
    th = [pi / 2 + (pi * j) / M_th for j in range(M_th + 1)]
    cj = [(-th[j + 1].cos()) if j < M_th // 2 else (-th[j].cos()) for j in range(M_th)]

    def Q_hat(k: flint.arb) -> flint.arb:
        vals = [(-k * t).exp() / t for t in th]
        s = flint.arb(0)
        for j in range(M_th):
            s += cj[j] * (vals[j] - vals[j + 1])
        return s + (2 / (5 * pi)) * (-(5 * pi / 2) * k).exp()

    tot = flint.arb(0)
    for blk in u_blocks:
        u0 = frac_to_arb(Fraction(blk["u0"]))
        u1 = frac_to_arb(Fraction(blk["u1"]))
        n = int(blk["cells"])
        h = (u1 - u0) / n
        for i in range(n):
            uL = u0 + i * h
            uR = u0 + (i + 1) * h
            tot += h * (uR * (-a * uR * uR / 4).exp()) * (1 - (-a * (6 - uL) * (6 - uL) / 4).exp()) * Q_hat(pi / (a * C * uR))

    E_mono = (2 * Lam / (pi * Za)) * tot
    margin = hg - E_mono - 2
    checks["margin_gt_0"] = bool(margin > 0)

    out = {
        "ok": all(checks.values()),
        "checks": checks,
        "Z_a": Za.str(20),
        "h_gauss": hg.str(20),
        "E_sharp_mono_ub": E_mono.str(20),
        "margin": margin.str(16),
        "margin_lower": margin.lower().str(15, radius=False),
    }

    if do_cross_check:
        # Independent continuous acb.integral cross-check of int_0^6 F(u) Q_hat(k(u)) du
        def Q_hat_acb(k):
            vals = [(-k * t).exp() / t for t in th]
            s = flint.acb(0)
            for j in range(M_th):
                s += cj[j] * (vals[j] - vals[j + 1])
            return s + (2 / (5 * pi)) * (-(5 * pi / 2) * k).exp()

        k1 = pi / (a * C)
        e01 = (1 * (-a / 4).exp()) * (1 - (-a * 36 / 4).exp()) * Q_hat(k1)
        e16 = flint.acb.integral(
            lambda u, _: u * (-a * u * u / 4).exp() * (1 - (-a * (6 - u) * (6 - u) / 4).exp()) * Q_hat_acb(pi / (a * C * u)),
            1, 6,
        ).real
        E_cont = (2 * Lam / (pi * Za)) * (e01 + e16)
        out["E_sharp_acb_integral_crosscheck"] = E_cont.str(20)
        out["margin_acb_integral_crosscheck"] = (hg - E_cont - 2).str(16)
        _require(bool((E_mono - E_cont) > 0), "Monotone bound must strictly enclose continuous integral!")

    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert", type=Path, default=DEFAULT_CERT_PATH)
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT_PATH)
    args = ap.parse_args()
    cert_path, out_path = args.cert, args.out
    t0 = time.perf_counter()
    flint.ctx.dps = 100
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    a_f = Fraction(int(cert["a_rational"][0]), int(cert["a_rational"][1]))
    C_f = Fraction(int(cert["c_ub_rational"][0]), int(cert["c_ub_rational"][1]))
    sota_f = Fraction(int(cert["sota_ub_rational"][0]), int(cert["sota_ub_rational"][1]))
    _require(C_f < sota_f, "C does not strictly beat SOTA")

    M_th = int(cert["monotone_grid_spec"]["M_theta"])
    u_blocks = cert["monotone_grid_spec"]["u_blocks"]

    pos = verify_case(a_f, C_f, M_th, u_blocks, do_cross_check=True)
    _require(pos["ok"], f"Positive check FAILED: {pos}")

    # 4 Adversarial Negative Controls (must all be rejected)
    ncs = {}
    nc1 = verify_case(a_f, Fraction(68383, 10000), M_th, u_blocks)
    ncs["NC1_below_gaussian_limit_6.8383"] = {"rejected": not nc1["ok"], "detail": nc1}

    nc2 = verify_case(a_f, Fraction(683841, 100000), M_th, u_blocks)
    ncs["NC2_below_sharp_defect_threshold_6.83841"] = {"rejected": not nc2["ok"], "detail": nc2}

    nc3 = verify_case(Fraction(1, 10), C_f, M_th, u_blocks)
    ncs["NC3_invalid_a_violates_18a_lt_1"] = {"rejected": not nc3["ok"], "detail": nc3}

    nc4 = verify_case(a_f, Fraction(6, 1), M_th, u_blocks)
    ncs["NC4_invalid_C_le_6"] = {"rejected": not nc4["ok"], "detail": nc4}

    nc_rejected = sum(1 for v in ncs.values() if v["rejected"])
    _require(nc_rejected == 4, f"Expected 4/4 NCs rejected, got {nc_rejected}/4")

    elapsed = round(time.perf_counter() - t0, 3)
    receipt = {
        "constant": "C_24a",
        "engine": "Engine 1: FLINT Arb 0.9.0 (100 dps) + Petras acb.integral + Telescoping Monotone Sum",
        "status": "CERTIFIED_OK",
        "c_ub_decimal": cert["c_ub_decimal"],
        "sota_ub_decimal": cert["sota_ub_decimal"],
        "strict_beat_verified": True,
        "positive_check": pos,
        "negative_controls": ncs,
        "negative_controls_rejected": f"{nc_rejected}/4",
        "elapsed_seconds": elapsed,
        "cert_sha256": hashlib.sha256(cert_path.read_bytes()).hexdigest(),
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"[Engine 1 FLINT] C_24a CERTIFIED_OK in {elapsed}s | margin={pos['margin']} | NCs={nc_rejected}/4")


if __name__ == "__main__":
    main()
