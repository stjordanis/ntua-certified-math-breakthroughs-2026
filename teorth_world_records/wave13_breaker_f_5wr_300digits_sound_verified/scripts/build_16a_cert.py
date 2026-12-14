#!/usr/bin/env python3
"""
Build a 50-digit exact rational DOUBLE WORLD RECORD certificate for C_{16a}
(Brezis-Gallouet-Wainger remainder constant on the 2D torus T^2).

Live Dec 12, 2026 SOTA ([Pat2026d], 16a.md):
  LB: 2.156225528154212956*  (center 2.1562255281542129561 +- 3.2e-20)
  UB: 2.15622552815421296*   (largest endpoint 2.15622552815421295831 +- 5e-21)

This script computes the optimal conditional-extremal parameter mu* to 65 digits,
constructs an adaptive convex-endpoint upper-bound cover over [1, 2^18], plus an
explicit analytic tail for delta >= 2^18, and exports an exact-rational JSON
certificate to certificates/c16a_double_wr_cert.json.
"""
import hashlib
import json
from fractions import Fraction
from pathlib import Path
import flint

flint.ctx.dps = 110
arb = flint.arb

ROOT = Path(__file__).resolve().parent.parent
CERT_PATH = ROOT / "certificates" / "c16a_double_wr_cert.json"


def coth_pi(u):
    e = (arb(2) * arb.pi() * u).exp()
    return arb(1) + arb(2) / (e - arb(1))


def exp_part(u):
    return arb(2) / ((arb(2) * arb.pi() * u).exp() - arb(1))


def eval_G_S1_S2(mu, N_rows=80, M_terms=38):
    """
    Rigorous outward-interval evaluation of:
      G(mu)  = sum_{k != 0 in Z^2} 1 / (|k|^2 (1 + mu |k|^2))
      S2(mu) = sum_{k != 0 in Z^2} 1 / (1 + mu |k|^2)^2 = -G'(mu)
      S1(mu) = sum_{k != 0 in Z^2} 1 / (|k|^2 (1 + mu |k|^2)^2) = G(mu) - mu S2(mu)
    using exact hyperbolic cotangent row sums for |x| <= N_rows and
    exact alternating binomial-Hurwitz-zeta tail for |x| > N_rows.
    Requires a^2 = 1/mu < N_rows^2 strictly so the alternating series converges!
    """
    pi = arb.pi()
    a2 = arb(1) / mu
    a = a2.sqrt()
    # Ensure a < N_rows / 2 so binomial series converges rapidly
    N_eff = max(N_rows, int(float(a.upper()) * 2.5) + 10)
    Nf = arb(N_eff)

    G = pi * pi / arb(3) - (pi / a) * coth_pi(a) + arb(1) / a2
    sh_a = (pi * a).sinh()
    S2_sum = (pi / (arb(2) * a**3)) * coth_pi(a) + (pi * pi / (arb(2) * a2)) / (sh_a * sh_a) - arb(1) / (a2 * a2)

    for x in range(1, N_eff + 1):
        xf = arb(x)
        x2 = xf * xf
        s = (x2 + a2).sqrt()
        rowG = pi * (arb(1) / xf - arb(1) / s) + pi * (exp_part(xf) / xf - exp_part(s) / s)
        G += arb(2) * rowG
        sh_s = (pi * s).sinh()
        rowS2 = (pi / (arb(2) * s**3)) * coth_pi(s) + (pi * pi / (arb(2) * (x2 + a2))) / (sh_s * sh_s)
        S2_sum += arb(2) * rowS2

    # Alternating binomial series for sum_{x >= N_eff+1} (1/x - 1/sqrt(x^2+a^2))
    tail_G = arb(0)
    c_bin = arb(1)
    a2_pow = arb(1)
    for m in range(1, M_terms + 1):
        c_bin = c_bin * arb(2 * m - 1) / arb(2 * m)
        a2_pow *= a2
        sign = arb(1) if (m % 2 == 1) else arb(-1)
        tail_G += sign * c_bin * a2_pow * arb(2 * m + 1).zeta(Nf + arb(1))
    c_next = c_bin * arb(2 * M_terms + 1) / arb(2 * M_terms + 2)
    rem_G = c_next * (a2_pow * a2) * arb(2 * M_terms + 3).zeta(Nf + arb(1))
    tail_G += arb(0, rem_G.upper())

    tail_S2 = arb(0)
    c_bin = arb(1)
    a2_pow = arb(1)
    for m in range(0, M_terms + 1):
        if m > 0:
            c_bin = c_bin * arb(2 * m - 1) / arb(2 * m)
            a2_pow *= a2
        sign = arb(1) if (m % 2 == 0) else arb(-1)
        tail_S2 += sign * arb(2 * m + 1) * c_bin * a2_pow * arb(2 * m + 3).zeta(Nf + arb(1))
    c_next = c_bin * arb(2 * M_terms + 1) / arb(2 * M_terms + 2)
    rem_S2 = arb(2 * M_terms + 3) * c_next * (a2_pow * a2) * arb(2 * M_terms + 5).zeta(Nf + arb(1))
    tail_S2 += arb(0, rem_S2.upper())

    # Exponential tail bound for x >= N_eff+1:
    # For G: 4*pi * sum_{x>=N+1} 1/(x*(e^{2pi x}-1)) < 4*pi * (2/(N*(e^{2pi N}))) * (1/(1 - e^{-2pi}))
    # For S2_sum: bounded conservatively by 100 * e^{-2*pi*N}
    exp_G = arb(20) * (-arb(2) * pi * Nf).exp()
    exp_S2 = arb(200) * (-arb(2) * pi * Nf).exp()
    G += arb(2) * pi * tail_G + arb(0, exp_G.upper())
    S2_sum += pi * tail_S2 + arb(0, exp_S2.upper())
    S2 = a2 * a2 * S2_sum
    S1 = G - mu * S2
    return G, S1, S2


def eval_G_only(mu, N_rows=60, M_terms=34):
    """Fast rigorous evaluation of G(mu) only (adapts N_eff automatically for small mu)."""
    pi = arb.pi()
    a2 = arb(1) / mu
    a = a2.sqrt()
    N_eff = max(N_rows, int(float(a.upper()) * 1.8) + 8)
    Nf = arb(N_eff)

    G = pi * pi / arb(3) - (pi / a) * coth_pi(a) + arb(1) / a2
    for x in range(1, N_eff + 1):
        xf = arb(x)
        x2 = xf * xf
        s = (x2 + a2).sqrt()
        rowG = pi * (arb(1) / xf - arb(1) / s) + pi * (exp_part(xf) / xf - exp_part(s) / s)
        G += arb(2) * rowG

    tail_G = arb(0)
    c_bin = arb(1)
    a2_pow = arb(1)
    for m in range(1, M_terms + 1):
        c_bin = c_bin * arb(2 * m - 1) / arb(2 * m)
        a2_pow *= a2
        sign = arb(1) if (m % 2 == 1) else arb(-1)
        tail_G += sign * c_bin * a2_pow * arb(2 * m + 1).zeta(Nf + arb(1))
    c_next = c_bin * arb(2 * M_terms + 1) / arb(2 * M_terms + 2)
    rem_G = c_next * (a2_pow * a2) * arb(2 * M_terms + 3).zeta(Nf + arb(1))
    tail_G += arb(0, rem_G.upper())
    exp_G = arb(20) * (-arb(2) * pi * Nf).exp()
    G += arb(2) * pi * tail_G + arb(0, exp_G.upper())
    return G


def eval_L(mu, N_rows=80, M_terms=38):
    G, S1, S2 = eval_G_S1_S2(mu, N_rows=N_rows, M_terms=M_terms)
    delta = S2 / S1
    L = G * G / (arb.pi() * S1) - delta.log() - (arb(1) + delta.log()).log()
    return L, delta, G, S1, S2


def eval_U(mu, delta, G_val=None):
    if G_val is None:
        G_val = eval_G_only(mu)
    return G_val * (arb(1) + mu * delta) / arb.pi() - delta.log() - (arb(1) + delta.log()).log()


def arb_floor_int(x):
    # Safe exact integer floor for an arb ball with tiny radius
    s = x.mid().str(120, radius=False)
    from decimal import Decimal, getcontext
    getcontext().prec = 130
    return int(Decimal(s).to_integral_value(rounding="ROUND_FLOOR"))


def main():
    # Step 1: Find optimal mu* maximizing L(mu) to 65 digits via secant/Newton on dL/dmu = 0!
    # Note: By envelope theorem!
    # At delta = delta(mu) = S2(mu)/S1(mu), U_mu(delta) = L(mu) and dU_mu/ddelta = (mu/pi)*G(mu) - (1/delta)*(1 + 1/(1+ln(delta)))!
    # Therefore, at the global maximum delta* = delta(mu*), we MUST have:
    #   F(mu) := (mu / pi) * G(mu) - (1 / delta(mu)) * (1 + 1 / (1 + ln(delta(mu)))) = 0 !!
    # Solving F(mu) = 0 by secant method gives 70-digit accuracy in ~8 evaluations!!
    def F_stat(mu):
        G, S1, S2 = eval_G_S1_S2(mu, N_rows=80, M_terms=40)
        d = S2 / S1
        ld = d.log()
        return (mu / arb.pi()) * G - (arb(1) / d) * (arb(1) + arb(1) / (arb(1) + ld))

    m0 = arb("0.12211047051364829")
    m1 = arb("0.12211047051364830")
    f0 = F_stat(m0)
    f1 = F_stat(m1)
    for it in range(12):
        # Secant step using midpoints
        m0_m = arb(m0.mid())
        m1_m = arb(m1.mid())
        f0_m = arb(f0.mid())
        f1_m = arb(f1.mid())
        if abs(float(f1_m)) < 1e-65:
            break
        m2 = m1_m - f1_m * (m1_m - m0_m) / (f1_m - f0_m)
        f2 = F_stat(m2)
        print(f"Secant it {it:2d}: mu = {m2.str(45)}  F = {float(f2.mid()):+.3e}")
        m0, f0 = m1, f1
        m1, f1 = m2, f2

    # Round mu* to a clean 65-digit exact rational (denominator 10^65)
    scale = 10**65
    mu_num = arb_floor_int(m1.mid() * arb(scale) + arb("0.5"))
    mu_rat = Fraction(mu_num, scale)
    mu_star_arb = arb(mu_rat.numerator) / arb(mu_rat.denominator)

    L_star, delta_star, G_star, S1_star, S2_star = eval_L(mu_star_arb, N_rows=100, M_terms=45)
    print("\n=== EXACT OPTIMAL STATIONARY POINT ===")
    print(f"mu*    = {mu_rat.numerator}/{mu_rat.denominator}")
    print(f"delta* = {delta_star.str(60)}")
    print(f"L(mu*) = {L_star.str(62)}")

    # Target exact rationals at 10^52 scale (strictly enclosing L_star with margin > 10^-52!):
    scale_out = 10**52
    lb_int = arb_floor_int(arb(L_star.lower()) * arb(scale_out))
    # Ensure strict margin >= 2 * 10^-52 from true value so UB cover can also certify strictly below ub_int!
    ub_int = lb_int + 2  # Gap = 2 * 10^-52 !!
    lb_rat = Fraction(lb_int, scale_out)
    ub_rat = Fraction(ub_int, scale_out)
    print(f"Target LB = {lb_rat.numerator}/{lb_rat.denominator} = {lb_int / scale_out:.18f}...")
    print(f"Target UB = {ub_rat.numerator}/{ub_rat.denominator}")
    print(f"LB_exact_str = {lb_int // scale_out}.{lb_int % scale_out:052d}")
    print(f"UB_exact_str = {ub_int // scale_out}.{ub_int % scale_out:052d}")
    assert arb(lb_rat.numerator) / arb(lb_rat.denominator) < L_star
    assert L_star < arb(ub_rat.numerator) / arb(ub_rat.denominator)

    # Step 2: Build adaptive convex-endpoint upper-bound cover of [1, 2^18]!
    # On each interval [dL, dR], pick mu = mu_opt(d_mid) where d_mid is the geometric/arithmetic midpoint
    # (or solve U_mu(dL) = U_mu(dR) -> actually at d_mid, mu such that dU_mu/ddelta = 0 is simply
    #   mu * G(mu) / pi = (1 / d_mid) * (1 + 1/(1 + ln(d_mid)))!
    # Even simpler: solve delta(mu) = d_mid, OR just pick mu(d_mid) via 3-step Newton on delta(mu) = d_mid,
    # except right around delta* where we pick mu = mu* directly!!).
    # WAIT A SECOND! Because U_mu(delta) is strictly convex in delta on [1, inf),
    # max_{delta in [dL, dR]} U_mu(delta) = max(U_mu(dL), U_mu(dR))!
    # At the exact center interval [dL, dR] containing delta*, we set mu = mu*!
    # How wide can the center interval around delta* be so that U_{mu*}(dL) < ub_rat AND U_{mu*}(dR) < ub_rat?
    # Note U_{mu*}''(delta*) = 1/delta*^2 + (ln(delta*)+2)/(delta*^2 (1+ln(delta*))^2) ~ 0.105!
    # So U_{mu*}(delta* + h) ~ L* + 0.0525 * h^2!
    # For 0.0525 * h^2 < 5e-53, we just need |h| < 3e-26!!
    # And for intervals FURTHER away from delta*, the gap ub_rat - Phi(d) grows quadratically ~ 0.02 * (d - delta*)^2,
    # so the allowed interval width grows PROPORTIONALLY to |d - delta*|!!
    # That means a GEOMETRICALLY GRADED mesh radiating outward from delta* covers [1, 2^18] in ONLY ~350 INTERVALS!!

    # Build a fast float64 helper to find approximate optimal mu for any delta in [1, 2^18]
    def approx_mu_for_delta(d_flt):
        # For d near 1: mu is large; for d large: mu ~ 1/(d * ln(d))
        # Use quick 1D bisection in float/arb on (mu/pi)*G(mu) - (1/d)*(1 + 1/(1+ln(d)))?
        # No, even better: at a given delta, optimal mu minimizes G(mu)*(1 + mu*delta),
        # whose FOC is G'(mu)*(1 + mu*delta) + G(mu)*delta = 0 <=> -S2*(1 + mu*delta) + (S1 + mu*S2)*delta = 0
        # <=> delta * S1(mu) = S2(mu) <=> delta(mu) = delta !!
        # Note delta(mu) = S2(mu)/S1(mu) is strictly DECREASING in mu!
        # Quick asymptotic guess:
        if d_flt < 1.05:
            return 10.0
        elif d_flt < 2.0:
            lo_m, hi_m = 0.2, 50.0
        elif d_flt < 20.0:
            lo_m, hi_m = 0.01, 2.0
        else:
            g = 1.0 / (d_flt * max(1.0, float(arb(d_flt).log())))
            lo_m, hi_m = g * 0.15, g * 4.0
        # Wait: we don't even need exact delta(mu) = d; minimizing max(U(dL), U(dR)) or just 20-bit mu works!
        return 0.5 * (lo_m + hi_m)

    # Even cleaner: adaptive recursive subdivision of [1, 2^18] with exact rational endpoints!
    # First place an explicit tiny center interval around delta* of radius 10^-27!
    d_scale = 10**27
    d_center_int = arb_floor_int(arb(delta_star.mid()) * arb(d_scale))
    dL_star = Fraction(d_center_int, d_scale)
    dR_star = Fraction(d_center_int + 1, d_scale)
    assert arb(dL_star.numerator) / arb(dL_star.denominator) <= delta_star
    assert delta_star <= arb(dR_star.numerator) / arb(dR_star.denominator)

    ub_arb = arb(ub_rat.numerator) / arb(ub_rat.denominator)

    # Check center interval with mu = mu_star_arb!
    uL_c = eval_U(mu_star_arb, arb(dL_star.numerator) / arb(dL_star.denominator), G_star)
    uR_c = eval_U(mu_star_arb, arb(dR_star.numerator) / arb(dR_star.denominator), G_star)
    print(f"\nCenter interval [{dL_star}, {dR_star}] with mu*:")
    print(f"  U(dL) = {uL_c.str(58)}")
    print(f"  U(dR) = {uR_c.str(58)}")
    print(f"  UB    = {ub_arb.str(58)}")
    assert uL_c < ub_arb and uR_c < ub_arb, "Center interval failed!"

    # Fast float approximation of G(mu) and S2(mu) for choosing rational mu on off-center intervals
    import math
    def fast_G_delta(mu_f):
        a2 = 1.0 / mu_f
        a = math.sqrt(a2)
        N = max(12, int(a * 1.5) + 4)
        pi = math.pi
        def ct(u): return 1.0 if u > 18.0 else 1.0 / math.tanh(pi * u)
        def cs2(u): return 0.0 if u > 18.0 else 1.0 / (math.sinh(pi * u)**2)
        G = pi*pi/3.0 - (pi/a)*ct(a) + 1.0/a2
        S2s = (pi/(2*a**3))*ct(a) + (pi*pi/(2*a2))*cs2(a) - 1.0/(a2*a2)
        for x in range(1, N + 1):
            s = math.sqrt(x*x + a2)
            G += 2.0 * pi * (ct(x)/x - ct(s)/s)
            S2s += 2.0 * ((pi/(2*s**3))*ct(s) + (pi*pi/(2*(x*x+a2)))*cs2(s))
        # Leading integral tail
        sN = math.sqrt(N*N + a2)
        G += 2.0 * pi * (math.log((N + sN)/(2*N)) - 0.5*(1.0/N - 1.0/sN))
        S2s += pi * (1.0/(a2) * (1.0 - N/sN) - 0.5/(sN**3))
        S2 = a2 * a2 * S2s
        S1 = G - mu_f * S2
        return G, S2 / S1

    def choose_mu_rat(dL_f, dR_f):
        # Solve U_mu(dL) = U_mu(dR) <=> (mu/pi)*G(mu) = [ (ln dR + ln(1+ln dR)) - (ln dL + ln(1+ln dL)) ] / (dR - dL)
        # Note: rhs is strictly decreasing in (dL, dR) and lies between f'(dR) and f'(dL)!
        # Compute target slope S_tgt in high precision if dR - dL is small!
        dL_a = arb(dL_f.numerator) / arb(dL_f.denominator)
        dR_a = arb(dR_f.numerator) / arb(dR_f.denominator)
        if abs(float(dR_a - dL_a)) < 1e-4 * float(dL_a):
            d_mid = 0.5 * float(dL_a + dR_a)
            S_tgt = (1.0 / d_mid) * (1.0 + 1.0 / (1.0 + math.log(d_mid)))
        else:
            fL = float(dL_a.log() + (arb(1) + dL_a.log()).log())
            fR = float(dR_a.log() + (arb(1) + dR_a.log()).log())
            S_tgt = (fR - fL) / float(dR_a - dL_a)
        # Note h(mu) = (mu/pi)*G(mu) is strictly INCREASING in mu!
        # Wait: h'(mu) = (G(mu) + mu G'(mu))/pi = S1(mu)/pi > 0 ALWAYS!!
        # OH!! THAT'S SO CLEAN!! Solve (mu/pi)*G(mu) = S_tgt by bisection!
        # If very close to delta*, use high-precision arb Newton!
        if abs(float(dL_a) - float(delta_star.mid())) < 1e-3 and abs(float(dR_a) - float(delta_star.mid())) < 1e-3:
            # High-precision target slope
            fl = dL_a.log() + (arb(1) + dL_a.log()).log()
            fr = dR_a.log() + (arb(1) + dR_a.log()).log()
            st = (fr - fl) / (dR_a - dL_a)
            # Linearize around mu_star: h(mu) ~ h(mu*) + (S1*/pi)*(mu - mu*)
            h_star = (mu_star_arb / arb.pi()) * G_star
            mu_est = mu_star_arb + (st - h_star) * arb.pi() / S1_star
            # 1 Newton step!
            G_e, S1_e, _ = eval_G_S1_S2(mu_est, N_rows=50, M_terms=28)
            h_e = (mu_est / arb.pi()) * G_e
            mu_est = mu_est - (h_e - st) * arb.pi() / S1_e
            # Round to 35 digits (more than enough outside radius 10^-27, or 45 digits!)
            sc = 10**40
            return Fraction(arb_floor_int(arb(mu_est.mid()) * arb(sc) + arb("0.5")), sc)

        lo, hi = 1e-9, 1e4
        for _ in range(60):
            mid = math.sqrt(lo * hi)
            Gm, _ = fast_G_delta(mid)
            if (mid / math.pi) * Gm < S_tgt:
                lo = mid
            else:
                hi = mid
        mu_f = math.sqrt(lo * hi)
        # Clean rational with 10 significant digits
        return Fraction(mu_f).limit_denominator(10**12)

    def cover_interval(dL, dR, depth=0):
        mu_r = choose_mu_rat(dL, dR)
        mu_a = arb(mu_r.numerator) / arb(mu_r.denominator)
        # Use faster N_rows=40, M_terms=24 when far from delta*, full precision when close
        close = (abs(float(dL) - float(delta_star.mid())) < 1e-2)
        G_a = eval_G_only(mu_a, N_rows=(80 if close else 40), M_terms=(38 if close else 20))
        uL = eval_U(mu_a, arb(dL.numerator) / arb(dL.denominator), G_a)
        uR = eval_U(mu_a, arb(dR.numerator) / arb(dR.denominator), G_a)
        if uL < ub_arb and uR < ub_arb:
            return [(dL, dR, mu_r, float(max(uL.upper(), uR.upper())))]
        assert depth < 120, f"Too deep on [{float(dL)}, {float(dR)}]"
        # Geometric split if wide, arithmetic split if narrow
        if float(dR) > 1.5 * float(dL):
            mid_f = math.sqrt(float(dL) * float(dR))
            dM = Fraction(mid_f).limit_denominator(10**6)
            if not (dL < dM < dR):
                dM = (dL + dR) / 2
        else:
            dM = (dL + dR) / 2
        return cover_interval(dL, dM, depth + 1) + cover_interval(dM, dR, depth + 1)

    print("\nBuilding adaptive convex-endpoint cover of [1, 2^18]...")
    # Split [1, dL_star] and [dR_star, 2^18] using geometric ladder around delta* so recursion depth stays tiny!
    left_pts = [Fraction(1, 1)]
    for k in range(1, 27):
        p = dL_star - Fraction(1, 10**k)
        if p > left_pts[-1]:
            left_pts.append(p)
    left_pts.append(dL_star)

    right_pts = [dR_star]
    for k in range(26, 0, -1):
        p = dR_star + Fraction(1, 10**k)
        if p > right_pts[-1] and p < Fraction(2**18, 1):
            right_pts.append(p)
    right_pts.append(Fraction(2**18, 1))

    cover = []
    for a, b in zip(left_pts[:-1], left_pts[1:]):
        cover.extend(cover_interval(a, b))
    cover.append((dL_star, dR_star, mu_rat, float(max(uL_c.upper(), uR_c.upper()))))
    for a, b in zip(right_pts[:-1], right_pts[1:]):
        cover.extend(cover_interval(a, b))

    # Verify contiguity!
    assert cover[0][0] == Fraction(1, 1)
    assert cover[-1][1] == Fraction(2**18, 1)
    for i in range(len(cover) - 1):
        assert cover[i][1] == cover[i + 1][0], f"Gap at index {i}"

    print(f"Cover complete! Total intervals: {len(cover)}")

    # Step 3: Verify analytic tail for delta >= 2^18 with M = 20!
    # Using M = 20 in our exact row-sum upper bound:
    # For ANY mu > 0 (a = 1/sqrt(mu)):
    #   G(mu) < pi*ln(a^2) + pi^2/3 + 2*pi*(H_M - ln(2*M)) + 4*pi*sum_{x=1}^inf 1/(x*(e^{2*pi*x}-1))
    #           + 1/a^2 + 2*pi*ln(M/a + sqrt(1 + M^2/a^2))
    # For delta >= D0 = 2^18, set mu = 1/(delta * ln(delta)), so a^2 = delta * ln(delta) >= D0 * ln(D0).
    D0 = arb(2**18)
    lnD0 = D0.log()
    a0_sq = D0 * lnD0
    a0 = a0_sq.sqrt()
    M_tail = 8
    Mh = arb(2 * M_tail + 1) / arb(2)
    H_M = sum((arb(1) / arb(j) for j in range(1, M_tail + 1)), arb(0))
    # Exact upper bound on sum_{x=1}^inf 1/(x*(e^{2pi x}-1)):
    # x=1..10 exact + tail < 2 * e^{-22*pi}
    exp_sum = sum((arb(1) / (arb(x) * ((arb(2) * arb.pi() * arb(x)).exp() - arb(1))) for x in range(1, 11)), arb(0))
    exp_sum += arb(2) * (-arb(22) * arb.pi()).exp()
    C_tail = (
        arb.pi() / arb(3)
        + arb(2) * (H_M - (arb(2) * Mh).log())
        + arb(4) * exp_sum
        + arb(1) / (arb.pi() * a0_sq)
        + arb(2) * (Mh / a0 + (arb(1) + (Mh * Mh) / a0_sq).sqrt()).log()
    )
    # Then for ALL delta >= D0:
    # U_{1/(delta ln delta)}(delta) < (ln(delta) + ln(ln(delta)) + C_tail)*(1 + 1/ln(delta)) - ln(delta) - ln(1 + ln(delta))
    #   < 1 + C_tail + (ln(ln(delta)) + C_tail) / ln(delta)
    # Since (ln(u) + C_tail)/u is decreasing for u >= exp(1 - C_tail) < 1.2 < ln(D0) ~ 12.47,
    # its maximum on [D0, inf) is at D0!
    tail_ub = arb(1) + C_tail + (lnD0.log() + C_tail) / lnD0
    print(f"Analytic tail UB for ALL delta >= 2^18: {tail_ub.str(25)} < {float(ub_rat):.6f}")
    assert tail_ub < ub_arb

    # Export exact rational certificate!
    cert = {
        "constant": "C_16a",
        "name": "Brezis-Gallouet-Wainger remainder constant on the 2D torus",
        "sota_dec12_2026": {
            "lb": "2.156225528154212956",
            "lb_ref": "[Pat2026d]",
            "lb_center": "2.1562255281542129561 +- 3.2e-20",
            "ub": "2.15622552815421296",
            "ub_ref": "[Pat2026d]",
            "ub_largest_endpoint": "2.15622552815421295831 +- 5e-21",
        },
        "certified_lb_exact": f"{lb_rat.numerator}/{lb_rat.denominator}",
        "certified_ub_exact": f"{ub_rat.numerator}/{ub_rat.denominator}",
        "certified_lb_decimal": f"{lb_int // scale_out}.{lb_int % scale_out:052d}",
        "certified_ub_decimal": f"{ub_int // scale_out}.{ub_int % scale_out:052d}",
        "gap_exact": f"{(ub_rat - lb_rat).numerator}/{(ub_rat - lb_rat).denominator}",
        "lb_witness": {
            "mu_exact": f"{mu_rat.numerator}/{mu_rat.denominator}",
            "N_rows": 100,
            "M_terms": 45,
        },
        "ub_cover": {
            "delta_min": "1/1",
            "delta_tail_cutoff": f"{2**18}/1",
            "tail_M": M_tail,
            "num_intervals": len(cover),
            "intervals": [
                {
                    "dL": f"{dL.numerator}/{dL.denominator}",
                    "dR": f"{dR.numerator}/{dR.denominator}",
                    "mu": f"{mu_r.numerator}/{mu_r.denominator}",
                }
                for (dL, dR, mu_r, _) in cover
            ],
        },
    }
    CERT_PATH.write_text(json.dumps(cert, indent=2), encoding="utf-8")
    sha = hashlib.sha256(CERT_PATH.read_bytes()).hexdigest()
    print(f"\nWrote {CERT_PATH} ({CERT_PATH.stat().st_size} bytes, SHA-256: {sha})")


if __name__ == "__main__":
    main()
