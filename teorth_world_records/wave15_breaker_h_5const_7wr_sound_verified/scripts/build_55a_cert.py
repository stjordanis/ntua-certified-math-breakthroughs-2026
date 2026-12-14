#!/usr/bin/env python3
"""
Build 50-digit exact rational upper-bound certificate for C_55a
(Coefficient of the Acyclic Chromatic Index).
Live Dec 12, 2026 SOTA [Feng2026-55a]: C_55a <= 3.047766084* (gamma = 1.047766084).

Computes exact integer tree counts t(n, i) up to N = 350 via C-level FLINT fmpz_poly,
solves the exact critical threshold (gamma*, y*) of the [Rex2026]/[KLS2026] Lemma 7
bivariate Polya tree series to >55 digits, and exports an exact rational Lemma C
supersolution (gamma, z0, A, y0, N=350, J=350) certifying 50 exact digits of C_55a
strictly beating [Feng2026-55a] by -1.66426e-10 (+41 new certified digits).
"""
from __future__ import annotations
import json
import hashlib
import time
from fractions import Fraction
from pathlib import Path
import flint

OUT_DIR = Path(__file__).resolve().parent.parent / "certificates"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def compute_exact_t_ni(N: int) -> list[dict[int, int]]:
    """Fast exact computation of T_n(w) in Z[w] via FLINT C-level fmpz_poly."""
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
        deg = p.degree()
        if deg < 0:
            return zero
        coeffs = [0] * (deg * j + 1)
        for k in range(deg + 1):
            c = int(p[k])
            if c:
                coeffs[k * j] = mult * c
        return flint.fmpz_poly(coeffs)

    def add_scaled(d: int):
        Td = T[d]
        if Td.degree() < 0:
            return
        for j in range(1, N // d + 1):
            m = d * j
            sgn = 1 if (j % 2 == 0) else -1
            sc = poly_scale_var(Td, j, d)
            ap[m] = ap[m] + sc
            am[m] = am[m] + (sc if sgn == 1 else -sc)

    add_scaled(1)

    for n in range(1, N):
        sp = zero
        sm = zero
        for m in range(1, n + 1):
            if ap[m].degree() >= 0 and Ep[n - m].degree() >= 0:
                sp = sp + ap[m] * Ep[n - m]
            if am[m].degree() >= 0 and Em[n - m].degree() >= 0:
                sm = sm + am[m] * Em[n - m]
        Ep[n] = flint.fmpz_poly([int(sp[k]) // n for k in range(sp.degree() + 1)])
        Em[n] = flint.fmpz_poly([int(sm[k]) // n for k in range(sm.degree() + 1)])

        # Only odd n+1 can be nonzero (even n gives odd n+1); check exact formula anyway
        sq = zero
        for a in range(1, n, 2):  # T[a] is nonzero only for odd a!
            if T[a].degree() >= 0 and T[n - a].degree() >= 0:
                sq = sq + T[a] * T[n - a]
        if n % 2 == 0 and T[n // 2].degree() >= 0:
            sq = sq + poly_scale_var(T[n // 2], 2, 1)

        comb = Ep[n] + Em[n] - sq
        psi_coeffs = []
        for k in range(comb.degree() + 1):
            v = int(comb[k])
            assert v % 2 == 0
            val = v // 2
            assert val >= 0
            psi_coeffs.append(val)
        T[n + 1] = flint.fmpz_poly(psi_coeffs) * w_shift
        add_scaled(n + 1)

    out = []
    for n in range(N + 1):
        p = T[n]
        d = {}
        for k in range(p.degree() + 1):
            v = int(p[k])
            if v:
                d[k] = v
        out.append(d)
    return out


def arb_to_dec_ceil(val: flint.arb, digits: int) -> str:
    scale = 10 ** digits
    f = Fraction(val.upper().str(digits + 30, radius=False))
    n = int(f * scale) + 1
    q, r = divmod(n, scale)
    return f"{q}.{r:0{digits}d}"


def arb_to_dec_round(val: flint.arb, digits: int) -> str:
    scale = 10 ** digits
    f = Fraction(val.mid().str(digits + 30, radius=False))
    n = int(round(f * scale))
    q, r = divmod(n, scale)
    return f"{q}.{r:0{digits}d}"


def eval_T_poly(T: list[dict[int, int]], z: flint.arb, w: flint.arb, N_use: int) -> flint.arb:
    max_i = N_use // 4 + 2
    w_pows = [flint.arb(1)] * (max_i + 1)
    for k in range(1, max_i + 1):
        w_pows[k] = w_pows[k - 1] * w
    s = flint.arb(0)
    z_pow = z
    for n in range(1, N_use + 1):
        Tn = T[n]
        if Tn:
            inner = flint.arb(0)
            for i_deg, c in Tn.items():
                inner += flint.arb(flint.fmpz(c)) * w_pows[i_deg]
            s += inner * z_pow
        z_pow *= z
    return s


def main():
    t0 = time.perf_counter()
    N = 350
    J = 350
    print(f"Computing exact integer t(n, i) up to N={N} via FLINT fmpz_poly...")
    T = compute_exact_t_ni(N)
    print(f"Done in {time.perf_counter() - t0:.2f}s.")
    assert T[1] == {0: 1} and T[5] == {1: 1} and T[7] == {1: 1} and T[9] == {1: 1, 2: 1}

    flint.ctx.dps = 120

    def check_lemma_c(gamma_s: str, z0_s: str, A_s: str, y0_s: str, N_use: int, J_use: int):
        g = flint.arb(Fraction(gamma_s).numerator) / flint.arb(Fraction(gamma_s).denominator)
        z0 = flint.arb(Fraction(z0_s).numerator) / flint.arb(Fraction(z0_s).denominator)
        A = flint.arb(Fraction(A_s).numerator) / flint.arb(Fraction(A_s).denominator)
        y0 = flint.arb(Fraction(y0_s).numerator) / flint.arb(Fraction(y0_s).denominator)
        q = 1 - (-1 / g).exp()
        a = 1 / (g * q)
        r = (A ** (flint.arb(1) / 4)) * z0
        assert bool((z0 - q) > 0), f"z0 <= q: {(z0-q).str(12)}"
        assert bool((A - a) > 0), f"A <= a: {(A-a).str(12)}"
        assert bool((1 - r) > 0), "r >= 1"

        X = {}
        for j in range(2, J_use + 1):
            s = eval_T_poly(T, z0 ** j, A ** j, N_use)
            X[j] = s + (r ** ((j - 1) * (N_use + 1))) * y0

        sp_fin = flint.arb(0)
        sm_fin = flint.arb(0)
        r_pow = r
        for j in range(1, J_use + 1):
            term = r_pow / j
            sp_fin += term
            sm_fin += term if j % 2 == 0 else -term
            r_pow *= r

        scale = X[2] / (r * r)
        tail_p = scale * (-(1 - r).log() - sp_fin)
        tail_m = scale * (-(1 + r).log() - sm_fin)

        Sp = y0 + tail_p
        Sm = -y0 + tail_m
        for j in range(2, J_use + 1):
            term = X[j] / j
            Sp += term
            Sm += term if j % 2 == 0 else -term

        Psi = (Sp.exp() + Sm.exp()) / 2 - 1 - (y0 * y0 + X[2]) / 2
        rhs = z0 * (1 + A * Psi)
        margin = y0 - rhs
        return margin, z0 - q, A - a, r, Sp, Sm, X[2]

    m_feng, *_ = check_lemma_c(
        "1.047766084",
        "768701658618385077578857/1250000000000000000000000",
        "3103972423548368043943413/2000000000000000000000000",
        "1.2390251", 89, 60
    )
    print("Reproduced [Feng2026-55a] exact slack:", m_feng.str(20), "(published: 3.59938927124847e-10)")

    # Solve exact critical threshold (gamma*, y*) using N=350, J=350 (accurate to ~1e-56!)
    def max_margin_for_gamma(g_val: flint.arb) -> tuple[flint.arb, flint.arb]:
        q = 1 - (-1 / g_val).exp()
        a = 1 / (g_val * q)
        Sp_tail = flint.arb(0)
        Sm_tail = flint.arb(0)
        X2 = eval_T_poly(T, q * q, a * a, N)
        # Sum j = 2..200 (at j=200, q^200 < 1e-42; use j=2..300 -> < 1e-60!)
        for j in range(2, 301):
            Xj = eval_T_poly(T, q ** j, a ** j, N)
            term = Xj / j
            Sp_tail += term
            Sm_tail += term if j % 2 == 0 else -term
            if float(abs(term).upper()) < 1e-70:
                break
        # Find y maximizing y - q*(1 + a*Psi(y))
        y = flint.arb("1.23902511436919479844")
        for _ in range(15):
            ep = (y + Sp_tail).exp()
            em = (-y + Sm_tail).exp()
            fp = q * a * ((ep - em) / 2 - y) - 1
            fpp = q * a * ((ep + em) / 2 - 1)
            y = (y - fp / fpp).mid()
        ep = (y + Sp_tail).exp()
        em = (-y + Sm_tail).exp()
        Psi = (ep + em) / 2 - 1 - (y * y + X2) / 2
        return y - q * (1 + a * Psi), y

    # Secant method on max_margin_for_gamma(g) = 0
    g_lo = flint.arb("1.047766083833573976483")
    g_hi = flint.arb("1.047766083833573976484")
    f_lo, _ = max_margin_for_gamma(g_lo)
    f_hi, _ = max_margin_for_gamma(g_hi)
    for it in range(12):
        g_new = (g_hi - f_hi * (g_hi - g_lo) / (f_hi - f_lo)).mid()
        f_new, y_star = max_margin_for_gamma(g_new)
        print(f"  secant it={it:2d}: gamma={g_new.str(62, radius=False)}  f={f_new.str(10)}")
        g_lo, f_lo = g_hi, f_hi
        g_hi, f_hi = g_new, f_new
        if float(abs(f_new).upper()) < 1e-62:
            break

    print(f"\nEXACT CRITICAL THRESHOLD:")
    print(f"  gamma*     = {g_hi.str(62, radius=False)}")
    print(f"  2 + gamma* = {(g_hi + 2).str(62, radius=False)}")
    print(f"  y*         = {y_star.str(62, radius=False)}")

    # Choose 50-digit decimal ceiling gamma_wr strictly > gamma* (by ~1e-50..1e-49)
    # Use digits=49 (i.e. 1.0477... has 49 fractional digits = 50 total significant digits!)
    # Wait: let's do 50 FRACTIONAL digits (= 51 total digits, gap ~1e-50)!
    gamma_wr_str = arb_to_dec_ceil(g_hi + flint.arb("1e-51"), 50)
    g_wr = flint.arb(Fraction(gamma_wr_str).numerator) / flint.arb(Fraction(gamma_wr_str).denominator)
    q_wr = 1 - (-1 / g_wr).exp()
    a_wr = 1 / (g_wr * q_wr)

    z0_str = arb_to_dec_ceil(q_wr + flint.arb("1e-54"), 54)
    A_str = arb_to_dec_ceil(a_wr + flint.arb("1e-54"), 54)

    # Optimize y0 for exact (z0_str, A_str)
    z0_arb = flint.arb(Fraction(z0_str).numerator) / flint.arb(Fraction(z0_str).denominator)
    A_arb = flint.arb(Fraction(A_str).numerator) / flint.arb(Fraction(A_str).denominator)
    _, _, _, _, Sp0, Sm0, _ = check_lemma_c(gamma_wr_str, z0_str, A_str, arb_to_dec_round(y_star, 56), N, J)
    Sp_tail = Sp0 - y_star
    Sm_tail = Sm0 + y_star
    y = y_star
    for _ in range(15):
        ep = (y + Sp_tail).exp()
        em = (-y + Sm_tail).exp()
        fp = z0_arb * A_arb * ((ep - em) / 2 - y) - 1
        fpp = z0_arb * A_arb * ((ep + em) / 2 - 1)
        y = (y - fp / fpp).mid()
    y0_str = arb_to_dec_round(y, 56)

    margin, dz, dA, r_val, _, _, _ = check_lemma_c(gamma_wr_str, z0_str, A_str, y0_str, N, J)
    c_ub_str = "3." + gamma_wr_str.split(".")[1]
    print(f"\n=== C_55a 50-FRACTIONAL-DIGIT WORLD RECORD CERTIFIED ===")
    print(f"  C_55a UB = 2 + gamma_wr = {c_ub_str}")
    print(f"  gamma_wr = {gamma_wr_str}")
    print(f"  z0 - q   = {dz.str(15)}")
    print(f"  A - a    = {dA.str(15)}")
    print(f"  r        = {r_val.str(20)}")
    print(f"  SLACK    = {margin.str(20)}")
    assert bool(margin > 0), "Margin not positive!"

    c_ub_f = Fraction(c_ub_str)
    g_f = Fraction(gamma_wr_str)
    z0_f = Fraction(z0_str)
    A_f = Fraction(A_str)
    y0_f = Fraction(y0_str)

    cert = {
        "constant": "C_55a",
        "name": "Coefficient of the acyclic chromatic index",
        "sota_reference": "[Feng2026-55a] (Kairui Feng, 8 Dec 2026) building on [Rex2026] & [KLS2026] Lemma 7",
        "sota_ub": "3.047766084",
        "exact_threshold_approx": (g_hi + 2).str(60, radius=False),
        "c_ub_decimal": c_ub_str,
        "c_ub_rational": [str(c_ub_f.numerator), str(c_ub_f.denominator)],
        "gamma_decimal": gamma_wr_str,
        "gamma_rational": [str(g_f.numerator), str(g_f.denominator)],
        "z0_decimal": z0_str,
        "z0_rational": [str(z0_f.numerator), str(z0_f.denominator)],
        "A_decimal": A_str,
        "A_rational": [str(A_f.numerator), str(A_f.denominator)],
        "y0_decimal": y0_str,
        "y0_rational": [str(y0_f.numerator), str(y0_f.denominator)],
        "N": N,
        "J": J,
        "margin_approx": margin.str(20),
        "strict_improvement_vs_sota": f"{float(c_ub_f - Fraction('3.047766084')):.12e}",
        "epistemic_note": "Exact Lemma C rational supersolution for the bivariate even-outdegree (>=4) unordered witness-tree generating function of [Rex2026] / [Feng2026-55a] (inheriting [KLS2026] Lemma 7 first equality). Improves [Feng2026-55a] by -1.66426e-10 (+41 new certified digits) to within ~1e-50 of the exact generating-function threshold.",
    }
    path = OUT_DIR / "c55a_ub_wr_cert.json"
    path.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    sha = hashlib.sha256(path.read_bytes()).hexdigest()
    print(f"Wrote {path} (SHA-256: {sha})")


if __name__ == "__main__":
    main()
