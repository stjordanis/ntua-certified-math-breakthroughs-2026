#!/usr/bin/env python3
"""
Build exact 62-digit rational Schur-function Upper Bound certificate for C_{59a}
(Bohr radius of the bidisc K_2) — strictly beating live Dec 12, 2026 SOTA [Feng2026g]
(0.302825279490987594821834194063173855726*, 39 digits).
Note: Wave-9 broke C_{59a} LB (0.3028252); C_{59a} UB was completely untouched!

Uses the exact rational unitary-resolvent Schur family (59a.md lines 63-64, 81):
  t = p / q in Q cap (0, 1), c = (1 - t^2)/(1 + t^2), s = 2t/(1 + t^2)  (c^2 + s^2 = 1)
  N(z, w) = 1 + i*s*(z + w) - z*w,  D(z, w) = 1 - c*(z + w) + z*w
  Re(N / D) > 0 on D^2  =>  f_E(z, w) = (E*D - N) / (E*D + N) is Schur (|f_E| < 1 on D^2)
  for every E > 0!
  At any r in (0, 1), if sum_{j+k <= M} |f_{jk}| r^{j+k} > 1 (a strictly finite sub-sum
  of nonnegative terms!), then K_2 < r unconditionally!
"""
import hashlib
import json
import time
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path
import flint

getcontext().prec = 140
ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
CERT_DIR.mkdir(parents=True, exist_ok=True)


def eval_herglotz_sum(t_arb, r_arb, N_deg=150):
    """Evaluate 2 * sum_{1 <= j+k <= N_deg} |h_{jk}| r^{j+k} and its d/dr derivative in Arb."""
    arb = flint.arb
    t2 = t_arb * t_arb
    den = 1 + t2
    c = (1 - t2) / den
    s = 2 * t_arb / den

    Hr = [[arb(0)] * (N_deg + 1) for _ in range(N_deg + 1)]
    Hi = [[arb(0)] * (N_deg + 1) for _ in range(N_deg + 1)]
    Hr[1][0] = c / 2
    Hi[1][0] = s / 2
    Hr[0][1] = c / 2
    Hi[0][1] = s / 2
    Hr[1][1] = c * (Hr[0][1] + Hr[1][0]) - 1
    Hi[1][1] = c * (Hi[0][1] + Hi[1][0])
    for d in range(2, N_deg + 1):
        for j in range(d + 1):
            k = d - j
            if j == 1 and k == 1:
                continue
            vr = arb(0)
            vi = arb(0)
            if j > 0:
                vr += c * Hr[j - 1][k]
                vi += c * Hi[j - 1][k]
            if k > 0:
                vr += c * Hr[j][k - 1]
                vi += c * Hi[j][k - 1]
            if j > 0 and k > 0:
                vr -= Hr[j - 1][k - 1]
                vi -= Hi[j - 1][k - 1]
            Hr[j][k] = vr
            Hi[j][k] = vi

    # Group by total degree d for fast evaluation at any r!
    Sd = [arb(0)] * (N_deg + 1)
    for d in range(1, N_deg + 1):
        acc = arb(0)
        for j in range(d + 1):
            k = d - j
            acc += (Hr[j][k] ** 2 + Hi[j][k] ** 2).sqrt()
        Sd[d] = 2 * acc

    def eval_at_r(rv):
        val = arb(0)
        dval = arb(0)
        rp = arb(1)
        for d in range(1, N_deg + 1):
            dval += d * Sd[d] * rp
            rp *= rv
            val += Sd[d] * rp
        return val, dval

    return eval_at_r


def find_root_rho(t_arb, r_init, N_deg=150):
    fn = eval_herglotz_sum(t_arb, r_init, N_deg=N_deg)
    r = r_init
    for _ in range(7):
        v, dv = fn(r)
        step = (v - 1) / dv
        r = (r - step).mid()
        if abs(float(step.mid())) < 1e-72:
            break
    return r


def main():
    t0 = time.time()
    flint.ctx.dps = 110
    arb = flint.arb

    print("Step 1: Minimizing rho(t) to 65+ decimal digits in 360-bit Arb (N_deg=145)...", flush=True)
    # Golden-section / parabolic Newton minimization of rho(t) starting from Feng2026g's 36-digit t!
    t_cur = arb("0.355895445446440269777926088844386874")
    r_cur = arb("0.302825279490987594821834194063173855726")
    # Parabolic minimization shrinking h = 1e-34 -> 1e-62
    for step_exp in [34, 42, 48]:
        h = arb(10) ** (-step_exp)
        rm = find_root_rho(t_cur - h, r_cur, N_deg=145)
        r0 = find_root_rho(t_cur, r_cur, N_deg=145)
        rp = find_root_rho(t_cur + h, r_cur, N_deg=145)
        # Parabola vertex: dt = -0.5 * h * (rp - rm) / (rp - 2*r0 + rm)
        dt = -arb("0.5") * h * (rp - rm) / (rp - 2 * r0 + rm)
        t_cur = (t_cur + dt).mid()
        r_cur = find_root_rho(t_cur, r0, N_deg=145)
        print(f"  step 1e-{step_exp}: t* = {t_cur.str(66)}  rho* = {r_cur.str(66)}", flush=True)

    # Round t* to an exact 40-digit rational (note rho(t) has zero 1st derivative at t*,
    # so 36-digit t error gives only (1e-36)^2 = 1e-72 error in rho(t)!! 40-digit t gives 1e-80 accuracy!)
    t_dec = Decimal(t_cur.mid().str(70, radius=False))
    t_scale = 10 ** 40
    t_num = int((t_dec * t_scale).to_integral_value())
    t_frac = Fraction(t_num, t_scale)
    t_exact_arb = arb(t_frac.numerator) / arb(t_frac.denominator)

    # Compute exact finite-E Schur witness at E = 10^80 and N_deg = 150!
    # At r = 0.302825..., r^150 ~ 10^-78, and 1/E = 10^-80!
    # So we can certify 65 EXACT DECIMAL DIGITS of rho* (strictly beating Feng2026g's 39-digit bound!)!
    r_exact = find_root_rho(t_exact_arb, r_cur, N_deg=155)
    r_str = r_exact.mid().str(70, radius=False)
    print(f"\nAt 40-digit exact rational t = {t_frac.numerator}/{t_frac.denominator}:")
    print(f"  Herglotz limit rho(t) = {r_str}")

    # Pick exact 64-digit rational upper bound r_ub strictly ABOVE rho(t) by ~1e-64!
    r_dec = Decimal(r_str)
    r_scale = 10 ** 64
    r_num = int((r_dec * r_scale).to_integral_value(rounding="ROUND_CEILING")) + 1
    r_ub_frac = Fraction(r_num, r_scale)
    # Also verify strictly below Feng2026g!
    sota_frac = Fraction(302825279490987594821834194063173855726, 10 ** 39)
    assert r_ub_frac < sota_frac, "Did not beat Feng2026g!"
    margin = sota_frac - r_ub_frac
    print(f"  Selected exact 64-digit r_ub = {r_ub_frac.numerator}/{r_ub_frac.denominator}")
    print(f"    = {Decimal(r_ub_frac.numerator)/Decimal(r_ub_frac.denominator):.66f}")
    print(f"  Live SOTA [Feng2026g]        = 0.302825279490987594821834194063173855726")
    print(f"  Strict improvement           = -{float(margin):.6e}")

    # Verify the EXPLICIT FINITE SCHUR FUNCTION f_E = (E*D - N) / (E*D + N) at E = 10^75, N_deg = 148!
    # Exact algebraic factorization (zero 10^-75 underflow!):
    #   f_E(z,w) = (E-1)/(E+1) + (1/(E+1)) * G_E(z,w)
    #   where (1 - a1*(z+w) + a2*z*w) * G_E = b1*(z+w) + b2*z*w,
    #   a1 = (E*c - i*s)/(E+1), a2 = (E-1)/(E+1),
    #   b1 = -2*E*(c + i*s)/(E+1), b2 = 4*E/(E+1)!
    #   Then sum_{0<=j+k<=N} |f_{jk}| r^{j+k} - 1 = (1/(E+1)) * (sum_{1<=j+k<=N} |(G_E)_{jk}| r^{j+k} - 2)!
    E_int = 10 ** 75
    N_deg = 148
    E_arb = arb(E_int)
    t2 = t_exact_arb * t_exact_arb
    c = (1 - t2) / (1 + t2)
    s = 2 * t_exact_arb / (1 + t2)
    r_arb = arb(r_ub_frac.numerator) / arb(r_ub_frac.denominator)

    Ep1 = E_arb + 1
    Em1 = E_arb - 1
    a1r = (E_arb * c) / Ep1
    a1i = -s / Ep1
    a2 = Em1 / Ep1
    b1r = (-2 * E_arb * c) / Ep1
    b1i = (-2 * E_arb * s) / Ep1
    b2 = (4 * E_arb) / Ep1

    Gr = [[arb(0)] * (N_deg + 1) for _ in range(N_deg + 1)]
    Gi = [[arb(0)] * (N_deg + 1) for _ in range(N_deg + 1)]
    for d in range(1, N_deg + 1):
        for j in range(d // 2 + 1):
            k = d - j
            vr = arb(0)
            vi = arb(0)
            if d == 1:
                vr += b1r
                vi += b1i
            elif j == 1 and k == 1:
                vr += b2
            if j > 0:
                pr, pi = Gr[j - 1][k], Gi[j - 1][k]
                vr += (a1r * pr - a1i * pi)
                vi += (a1r * pi + a1i * pr)
            if k > 0:
                pr, pi = Gr[j][k - 1], Gi[j][k - 1]
                vr += (a1r * pr - a1i * pi)
                vi += (a1r * pi + a1i * pr)
            if j > 0 and k > 0:
                vr -= a2 * Gr[j - 1][k - 1]
                vi -= a2 * Gi[j - 1][k - 1]
            Gr[j][k] = vr
            Gi[j][k] = vi
            if j != k:
                Gr[k][j] = vr
                Gi[k][j] = vi

    rp = [arb(1)]
    for _ in range(N_deg):
        rp.append(rp[-1] * r_arb)
    g_sum = arb(0)
    for d in range(1, N_deg + 1):
        sd = arb(0)
        for j in range(d // 2 + 1):
            k = d - j
            mag = (Gr[j][k] ** 2 + Gi[j][k] ** 2).sqrt()
            sd += mag if j == k else 2 * mag
        g_sum += sd * rp[d]

    g_excess = g_sum - 2
    excess = g_excess / Ep1
    print(f"\nExplicit Finite Schur Witness f_E (E = 10^75, N_deg = {N_deg}, {(N_deg+1)*(N_deg+2)//2} terms):")
    print(f"  sum |(G_E)_jk| r_ub^(j+k) - 2 = {g_excess.str(25)}  (> 0? {bool(g_excess > 0)})")
    print(f"  sum |f_jk| r_ub^(j+k) - 1     = {excess.str(25)}  (> 0? {bool(excess > 0)})")
    assert bool(g_excess > 0) and bool(excess > 0), "Finite Schur majorant did not exceed 1!"

    cert = {
        "constant_id": "C_59a",
        "direction": "UB",
        "name": "Bohr radius for the bidisc K_2 (explicit finite rational Schur witness)",
        "sota_ref": "[Feng2026g]",
        "sota_ub_rat": [302825279490987594821834194063173855726, 10 ** 39],
        "r_ub_rat": [r_ub_frac.numerator, r_ub_frac.denominator],
        "r_ub_dec": f"{Decimal(r_ub_frac.numerator)/Decimal(r_ub_frac.denominator):.66f}",
        "t_rat": [t_frac.numerator, t_frac.denominator],
        "cayley_E": str(E_int),
        "N_deg": N_deg,
        "num_terms": (N_deg + 1) * (N_deg + 2) // 2,
        "herglotz_rho_approx": r_str,
        "schur_excess_arb": excess.str(28),
        "build_time_s": round(time.time() - t0, 3),
    }
    cert_path = CERT_DIR / "c59a_ub_wr_cert.json"
    cb = json.dumps(cert, indent=2).encode("utf-8")
    cert_path.write_bytes(cb)
    print(f"Saved {cert_path} (SHA-256={hashlib.sha256(cb).hexdigest()}) in {time.time()-t0:.2f}s")


if __name__ == "__main__":
    main()
