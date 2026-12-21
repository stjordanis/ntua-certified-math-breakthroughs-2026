#!/usr/bin/env python3
"""
Engine 1 (FLINT Arb 0.9.0, 140-dps rigorous ball arithmetic) independent verifier
for C_55a (Coefficient of the Acyclic Chromatic Index) 50-digit world-record upper bound.

Zero-shared-code independent verification:
  - Recomputes exact integer tree counts t(n, i) up to N from scratch using
    python-flint's C-level exact polynomial ring fmpz_poly (Z[w]).
  - Verifies every hypothesis of Lemma C of [Feng2026-55a] / [Rex2026]:
      gamma > 0, q = 1 - exp(-1/gamma), a = 1/(gamma*q),
      z0 > q, A > a, A > 1, 0 < r = A^(1/4)*z0 < 1, y0 > 0,
      y0 - z0*(1 + A*Psi(y0, X_2, ..., X_J, tail)) > 0,
      exact identity c_ub == 2 + gamma, and strict beat c_ub < 3.047766084.
  - Runs 4 adversarial negative controls and requires 4/4 rejection.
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
DEFAULT_CERT_PATH = REPO_ROOT / "outputs" / "wave15_20261214" / "teorth_breaker_h" / "certificates" / "c55a_ub_wr_cert.json"
DEFAULT_OUT_PATH = Path(__file__).resolve().parent.parent / "logs" / "c55a_engine1_flint_v1_1_receipt.json"


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def compute_t_ni_fmpz_poly(N: int) -> tuple[list[flint.fmpz_poly], str]:
    """Compute T_n(w) in Z[w] using FLINT C-level fmpz_poly logarithmic-derivative recurrence."""
    zero = flint.fmpz_poly([])
    one = flint.fmpz_poly([1])
    w_shift = flint.fmpz_poly([0, 1])

    T = [zero for _ in range(N + 1)]
    T[1] = one

    Ep = [zero for _ in range(N + 1)]
    Em = [zero for _ in range(N + 1)]
    Ep[0] = one
    Em[0] = one

    ap = [zero for _ in range(N + 1)]
    am = [zero for _ in range(N + 1)]

    def poly_scale_var(p: flint.fmpz_poly, j: int, mult: int) -> flint.fmpz_poly:
        """Return mult * p(w^j) as an fmpz_poly."""
        deg = p.degree()
        if deg < 0:
            return zero
        coeffs = [0] * (deg * j + 1)
        for k in range(deg + 1):
            c = int(p[k])
            if c:
                coeffs[k * j] = mult * c
        return flint.fmpz_poly(coeffs)

    def add_scaled(d: int) -> None:
        Td = T[d]
        if Td.degree() < 0:
            return
        for j in range(1, N // d + 1):
            m = d * j
            sgn = 1 if (j % 2 == 0) else -1
            scaled = poly_scale_var(Td, j, d)
            ap[m] = ap[m] + scaled
            am[m] = am[m] + (scaled if sgn == 1 else -scaled)

    add_scaled(1)

    for n in range(1, N):
        sp = zero
        sm = zero
        for m in range(1, n + 1):
            if ap[m].degree() >= 0 and Ep[n - m].degree() >= 0:
                sp = sp + ap[m] * Ep[n - m]
            if am[m].degree() >= 0 and Em[n - m].degree() >= 0:
                sm = sm + am[m] * Em[n - m]
        # Exact division by n in Z[w]
        ep_coeffs = []
        for k in range(sp.degree() + 1):
            v = int(sp[k])
            if v % n != 0:
                raise RuntimeError(f"Non-exact division in Ep[{n}] at w^{k}")
            ep_coeffs.append(v // n)
        Ep[n] = flint.fmpz_poly(ep_coeffs)

        em_coeffs = []
        for k in range(sm.degree() + 1):
            v = int(sm[k])
            if v % n != 0:
                raise RuntimeError(f"Non-exact division in Em[{n}] at w^{k}")
            em_coeffs.append(v // n)
        Em[n] = flint.fmpz_poly(em_coeffs)

        # Compute [z^n](T(z,w)^2 + T(z^2,w^2))
        sq = zero
        for a in range(1, n):
            if T[a].degree() >= 0 and T[n - a].degree() >= 0:
                sq = sq + T[a] * T[n - a]
        if n % 2 == 0 and T[n // 2].degree() >= 0:
            sq = sq + poly_scale_var(T[n // 2], 2, 1)

        comb = Ep[n] + Em[n] - sq
        psi_coeffs = []
        for k in range(comb.degree() + 1):
            v = int(comb[k])
            if v % 2 != 0:
                raise RuntimeError(f"Odd coefficient in Psi[{n}] at w^{k}")
            val = v // 2
            if val < 0:
                raise RuntimeError(f"Negative tree count at n={n+1}, i={k+1}: {val}")
            psi_coeffs.append(val)
        T[n + 1] = flint.fmpz_poly(psi_coeffs) * w_shift
        add_scaled(n + 1)

    # Canonical SHA-256 digest of all t(n, i) up to N
    h = hashlib.sha256()
    for n in range(1, N + 1):
        p = T[n]
        for k in range(p.degree() + 1):
            v = int(p[k])
            if v:
                h.update(f"{n},{k}:{v}\n".encode("ascii"))
    return T, h.hexdigest()


def frac_to_arb(f: Fraction) -> flint.arb:
    return flint.arb(flint.fmpz(f.numerator)) / flint.arb(flint.fmpz(f.denominator))


def is_strictly_pos(x: flint.arb) -> bool:
    return bool(x > 0)


def verify_lemma_c(
    T: list[flint.fmpz_poly],
    gamma_f: Fraction,
    z0_f: Fraction,
    A_f: Fraction,
    y0_f: Fraction,
    N: int,
    J: int,
) -> dict:
    g = frac_to_arb(gamma_f)
    z0 = frac_to_arb(z0_f)
    A = frac_to_arb(A_f)
    y0 = frac_to_arb(y0_f)

    checks = {}
    checks["gamma_gt_0"] = is_strictly_pos(g)
    checks["y0_gt_0"] = is_strictly_pos(y0)
    checks["A_gt_1"] = is_strictly_pos(A - 1)
    checks["z0_gt_0"] = is_strictly_pos(z0)
    if not all(checks.values()):
        return {"ok": False, "checks": checks, "reason": "Basic positivity check failed"}

    q = 1 - (-1 / g).exp()
    a = 1 / (g * q)
    r = (A ** (flint.arb(1) / 4)) * z0

    dz = z0 - q
    dA = A - a
    dr = 1 - r

    checks["z0_gt_q"] = is_strictly_pos(dz)
    checks["A_gt_a"] = is_strictly_pos(dA)
    checks["r_lt_1"] = is_strictly_pos(dr)
    if not (checks["z0_gt_q"] and checks["A_gt_a"] and checks["r_lt_1"]):
        return {
            "ok": False,
            "checks": checks,
            "dz": dz.str(15),
            "dA": dA.str(15),
            "r": r.str(15),
            "reason": "Parameter domain hypothesis failed",
        }

    # Evaluate X_j for 2 <= j <= J
    X = {}
    for j in range(2, J + 1):
        zj = z0 ** j
        Aj = A ** j
        # Precompute powers of Aj up to max_i = N // 4 + 2
        max_i = N // 4 + 2
        Aj_pows = [flint.arb(1)] * (max_i + 1)
        for k in range(1, max_i + 1):
            Aj_pows[k] = Aj_pows[k - 1] * Aj
        s = flint.arb(0)
        z_pow = zj
        for n in range(1, N + 1):
            p = T[n]
            deg = p.degree()
            if deg >= 0:
                inner = flint.arb(0)
                for k in range(deg + 1):
                    c = int(p[k])
                    if c:
                        inner += flint.arb(flint.fmpz(c)) * Aj_pows[k]
                s += inner * z_pow
            z_pow *= zj
        X[j] = s + (r ** ((j - 1) * (N + 1))) * y0

    # Closed-form tails for j > J
    sp_fin = flint.arb(0)
    sm_fin = flint.arb(0)
    r_pow = r
    for j in range(1, J + 1):
        term = r_pow / j
        sp_fin += term
        sm_fin += term if (j % 2 == 0) else -term
        r_pow *= r

    scale = X[2] / (r * r)
    tail_p = scale * (-(1 - r).log() - sp_fin)
    tail_m = scale * (-(1 + r).log() - sm_fin)

    Sp = y0 + tail_p
    Sm = -y0 + tail_m
    for j in range(2, J + 1):
        term = X[j] / j
        Sp += term
        Sm += term if (j % 2 == 0) else -term

    Psi = (Sp.exp() + Sm.exp()) / 2 - 1 - (y0 * y0 + X[2]) / 2
    rhs = z0 * (1 + A * Psi)
    margin = y0 - rhs

    checks["margin_gt_0"] = is_strictly_pos(margin)
    return {
        "ok": all(checks.values()),
        "checks": checks,
        "dz": dz.str(15),
        "dA": dA.str(15),
        "r": r.str(20),
        "X2": X[2].str(20),
        "margin": margin.str(20),
        "margin_lower": margin.lower().str(15, radius=False),
        "margin_upper": margin.upper().str(15, radius=False),
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert", type=Path, default=DEFAULT_CERT_PATH)
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT_PATH)
    args = ap.parse_args()
    cert_path, out_path = args.cert, args.out
    t0 = time.perf_counter()
    flint.ctx.dps = 140
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    N = int(cert["N"])
    J = int(cert["J"])
    gamma_f = Fraction(int(cert["gamma_rational"][0]), int(cert["gamma_rational"][1]))
    c_ub_f = Fraction(int(cert["c_ub_rational"][0]), int(cert["c_ub_rational"][1]))
    z0_f = Fraction(int(cert["z0_rational"][0]), int(cert["z0_rational"][1]))
    A_f = Fraction(int(cert["A_rational"][0]), int(cert["A_rational"][1]))
    y0_f = Fraction(int(cert["y0_rational"][0]), int(cert["y0_rational"][1]))

    _require(c_ub_f == 2 + gamma_f, "c_ub != 2 + gamma")
    _require(c_ub_f < Fraction("3.047766084"), "c_ub does not strictly beat SOTA 3.047766084")

    T, t_digest = compute_t_ni_fmpz_poly(N)
    # Independent small-n combinatorial checks
    _require(list(int(T[1][k]) for k in range(T[1].degree() + 1)) == [1], "T[1] mismatch")
    _require(T[2].degree() < 0 and T[3].degree() < 0 and T[4].degree() < 0, "T[2..4] nonzero")
    _require([int(T[5][k]) for k in range(T[5].degree() + 1)] == [0, 1], "T[5] mismatch")
    _require([int(T[7][k]) for k in range(T[7].degree() + 1)] == [0, 1], "T[7] mismatch")
    _require([int(T[9][k]) for k in range(T[9].degree() + 1)] == [0, 1, 1], "T[9] mismatch")

    pos = verify_lemma_c(T, gamma_f, z0_f, A_f, y0_f, N, J)
    _require(pos["ok"], f"Positive check FAILED: {pos}")

    # 4 Adversarial Negative Controls (100% must be rejected)
    ncs = {}

    # NC1: Supercritical gamma strictly BELOW gamma* (3.047766...075 < 2 + gamma*)
    # with re-centered z0_bad > q(gamma_bad), A_bad > a(gamma_bad)
    gamma_nc1 = gamma_f - Fraction(2, 10 ** 49)
    g1 = frac_to_arb(gamma_nc1)
    q1 = 1 - (-1 / g1).exp()
    a1 = 1 / (g1 * q1)
    z0_nc1 = Fraction(int(Fraction((q1 + flint.arb("1e-54")).upper().str(80, radius=False)) * 10**54) + 1, 10**54)
    A_nc1 = Fraction(int(Fraction((a1 + flint.arb("1e-54")).upper().str(80, radius=False)) * 10**54) + 1, 10**54)
    nc1 = verify_lemma_c(T, gamma_nc1, z0_nc1, A_nc1, y0_f, N, J)
    ncs["NC1_supercritical_gamma_below_threshold"] = {"rejected": not nc1["ok"], "detail": nc1}

    # NC2: Violate z0 > q
    nc2 = verify_lemma_c(T, gamma_f, z0_f - Fraction(1, 10**45), A_f, y0_f, N, J)
    ncs["NC2_z0_below_q"] = {"rejected": not nc2["ok"], "detail": nc2}

    # NC3: Violate A > a
    nc3 = verify_lemma_c(T, gamma_f, z0_f, A_f - Fraction(1, 10**45), y0_f, N, J)
    ncs["NC3_A_below_a"] = {"rejected": not nc3["ok"], "detail": nc3}

    # NC4: Perturb y0 off tangent point by +1e-20
    nc4 = verify_lemma_c(T, gamma_f, z0_f, A_f, y0_f + Fraction(1, 10**20), N, J)
    ncs["NC4_corrupted_y0"] = {"rejected": not nc4["ok"], "detail": nc4}

    nc_rejected = sum(1 for v in ncs.values() if v["rejected"])
    _require(nc_rejected == 4, f"Expected 4/4 NCs rejected, got {nc_rejected}/4")

    elapsed = round(time.perf_counter() - t0, 3)
    receipt = {
        "constant": "C_55a",
        "engine": "Engine 1: FLINT Arb 0.9.0 (140 dps) + C-level fmpz_poly Polya Recurrence",
        "status": "CERTIFIED_OK",
        "c_ub_decimal": cert["c_ub_decimal"],
        "sota_ub": cert["sota_ub"],
        "strict_beat_verified": True,
        "N": N,
        "J": J,
        "t_ni_sha256": t_digest,
        "positive_check": pos,
        "negative_controls": ncs,
        "negative_controls_rejected": f"{nc_rejected}/4",
        "elapsed_seconds": elapsed,
        "cert_sha256": hashlib.sha256(cert_path.read_bytes()).hexdigest(),
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(f"[Engine 1 FLINT] C_55a CERTIFIED_OK in {elapsed}s | margin={pos['margin']} | NCs={nc_rejected}/4 | t_ni_sha256={t_digest[:16]}")


if __name__ == "__main__":
    main()
