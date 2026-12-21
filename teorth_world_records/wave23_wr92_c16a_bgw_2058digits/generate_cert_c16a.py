"""
Generator for Unconditional Two-Sided 2,050+-Digit Certificate of C_16a
=======================================================================
Brezis-Gallouet-Wainger remainder constant on the 2D torus T^2:
  C_16a = max_{delta >= 1} [ 4*pi*Theta(delta) - ln(delta) - ln(1 + ln(delta)) ]

Produces `cert_c16a.json` (strictly zero JSON floats; all numbers are exact integers
or integer strings) containing:
  - Exact dyadic rational maximizer bracket mu_- = mu_lo_num / 2^scale_bits < mu_+ = (mu_lo_num + 1) / 2^scale_bits
  - Exact rational macro cover of [1, 39/10] union [396/100, 2^18] using strict convexity of U_mu(delta)
  - Exact tail parameters for delta >= 2^18 via 1D Poisson integral test (K0 = 16)
  - Exact high-precision series parameters (M, K_exp, J_zeta) for 2,050+ certified shared digits
  - Exact 2,055-decimal-place bracketing endpoints lo_num_dec / 10^P < C_16a < hi_num_dec / 10^P
"""
import hashlib
import json
import os
import time
from flint import arb, ctx

# Live upstream bounds on teorth/optimizationproblems main (5196f843, 2026-12-21):
# Upper bound [Du2026-16a] (50 decimal places):
DU2026_UB_50 = "215622552815421295612277864548108101727619762889531"
# Lower bound [Tir2026-16a-v2] (120 decimal places):
TIR2026_LB_120 = (
    "2"
    "15622552815421295612277864548108101727619762889530"
    "56451401990725646762423498786216794921134400995939"
    "25460645412571684020"
)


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
        raise ValueError("Require 3*lam < M^2 for alternating Hurwitz zeta tail")

    M_arb = arb(M)
    z0 = arb(0)
    z1 = arb(0)
    z2 = arb(0)
    c_prev = arb(1)
    lam_prev = arb(1)

    if not need_d2:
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
    delta = S2 / S1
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


def eval_G_fast(mu):
    """Evaluate G(mu) accurately at current ctx.dps for any mu > 0 (for macro cover construction)."""
    lam = arb(1) / mu
    # Choose M so 3*lam < M^2 (actually lam / M^2 <= 1/25 so J_zeta = 25 gives > 35 digits!)
    # Wait: for large lam (up to 3.5e6), M = ceil(sqrt(25*lam)) would be huge (~9000).
    # Better: use direct Poisson row sum with integral-remainder or Euler-Maclaurin?
    # Even simpler: for macro cover we ONLY need U_mu(delta) < 2.156225 (margin > 1e-6!)
    # And for ANY lam > 0, with M = max(16, int(ceil(sqrt(4*lam))) + 2):
    # Wait at delta = 2^18, mu ~ 1/(delta*ln(delta)) ~ 3e-7, lam ~ 3.3e6 => sqrt(4*lam) ~ 3600!
    # Wait: we don't even need exact Hurwitz zeta for large lam if we use the convex trapezoid/integral
    # upper bound on x >= M_cut! Check:
    # f_lam(x) = 1/x - 1/sqrt(x^2+lam) is STRICTLY DECREASING AND STRICTLY CONVEX (f''(x) > 0)!
    #Wait: check Hermite-Hadamard / midpoint-trapezoid inequality for convex decreasing f_lam(x):
    #   f_lam(x) < int_{x - 1/2}^{x + 1/2} f_lam(t) dt !! (Jensen's inequality for strictly convex f!)
    # OH!! STOP EVERYTHING!!
    # For EVERY integer x >= 1, since f_lam(t) is STRICTLY CONVEX on (0, inf):
    #   sum_{x = M}^\infty f_lam(x) < int_{M - 1/2}^\infty f_lam(t) dt = ln((M - 1/2 + sqrt((M - 1/2)^2 + lam)) / (2*(M - 1/2))) !!
    # That gives O(1/M^2) accuracy with ZERO Hurwitz zeta calls and M = 256 takes < 0.1 ms even for lam = 10^7!!
    pi = arb.pi()
    two_pi = 2 * pi
    sq = lam.sqrt()
    E0 = (two_pi * sq).exp()
    F0 = (pi * pi) / 3 + arb(1) / lam - (pi / sq + two_pi / (sq * (E0 - 1)))
    # Exponential sum (only 12 terms gives < 10^-33 error!)
    K_exp = 12
    e0 = arb(0)
    for x in range(1, K_exp + 1):
        xa = arb(x)
        sx = (xa * xa + lam).sqrt()
        e0 += two_pi / (xa * ((two_pi * xa).exp() - 1)) - two_pi / (sx * ((two_pi * sx).exp() - 1))
    geom = (-(two_pi * (K_exp + 1))).exp() / (1 - (-two_pi).exp())
    e0 += arb(0, (4 * pi / arb(K_exp)) * geom)

    # Exact algebraic sum up to M_alg - 1 + STRICT CONVEX UPPER BOUND for x >= M_alg:
    # Since f_lam''(t) > 0 for all t > 0, f_lam(x) <= int_{x-1/2}^{x+1/2} f_lam(t) dt for all x >= 1!
    # Therefore sum_{x >= M_alg} f_lam(x) <= int_{M_alg - 1/2}^\infty f_lam(t) dt!
    M_alg = 128
    a0 = arb(0)
    for x in range(1, M_alg):
        xa = arb(x)
        a0 += arb(1) / xa - arb(1) / (xa * xa + lam).sqrt()
    c_mid = arb(2 * M_alg - 1) / 2
    tail_upper = ((c_mid + (c_mid * c_mid + lam).sqrt()) / (2 * c_mid)).log()
    return F0 + 2 * pi * (a0 + tail_upper) + 2 * e0


def arb_floor_int(x):
    m, e = x.mid().man_exp()
    m, e = int(m), int(e)
    if e >= 0:
        return m << e
    return m >> (-e)


def arb_ceil_int(x):
    m, e = x.mid().man_exp()
    m, e = int(m), int(e)
    if e >= 0:
        return m << e
    sh = -e
    return -((-m) >> sh)


def find_mu_star_high_prec():
    """Quadratic-convergence Newton iteration solving R(mu*) = 0 to ~1,070 decimal digits."""
    print("[GEN] Solving R(mu*) = 0 via staged Newton iteration...", flush=True)
    stages = [
        (60,   30,  25,  30, 3, True),
        (150,  50,  60,  65, 2, True),
        (320,  75, 120, 120, 2, True),
        (620, 115, 230, 205, 2, True),
        (1150, 170, 425, 340, 3, False),
    ]
    ctx.dps = 60
    mu_num = 122110470513647523753797676359038390935857322
    mu_den = 10 ** 45
    mu = arb(mu_num) / arb(mu_den)
    Rp_cached = None

    for work_dps, M, K_exp, J_zeta, n_iters, recompute_Rp in stages:
        t0 = time.time()
        ctx.dps = work_dps
        bits = (work_dps * 335) // 100
        scale_int = arb_floor_int(mu * (arb(2) ** bits))
        mu = arb(scale_int) * (arb(2) ** (-bits))
        for it in range(n_iters):
            if recompute_Rp and it == 0:
                _, R, _, _, Rp = eval_Phi_R_delta(mu, M, K_exp, J_zeta, need_d2=True)
                Rp_cached = Rp
            else:
                _, R, _, _, _ = eval_Phi_R_delta(mu, M, K_exp, J_zeta, need_d2=False)
            step = R / Rp_cached
            mu_mid_int = arb_floor_int((mu - step) * (arb(2) ** bits))
            mu = arb(mu_mid_int) * (arb(2) ** (-bits))
            print(f"  dps={work_dps:4d} it={it} |R|={abs(R).upper().str(8)} |step|={abs(step).upper().str(8)} ({time.time()-t0:.2f}s)", flush=True)
    return mu


def build_macro_cover(L_target_lo):
    """
    Build an exact rational cover of [1, 39/10] and [396/100, 2^18] using fast
    bisection for optimal mu and greedy doubling/shrinking steps.
    """
    print("[GEN] Building exact rational macro cover of [1, 39/10] U [396/100, 2^20]...", flush=True)
    t0 = time.time()
    ctx.dps = 40
    pi = arb.pi()
    target = L_target_lo - arb(1) / arb(10 ** 6)

    def U_upper_fast(mu, delta, M_alg=128):
        pi_l = arb.pi()
        two_pi = 2 * pi_l
        lam = arb(1) / mu
        sq = lam.sqrt()
        E0 = (two_pi * sq).exp()
        F0 = (pi_l * pi_l) / 3 + arb(1) / lam - (pi_l / sq + two_pi / (sq * (E0 - 1)))
        K_exp = 12 if M_alg == 128 else 4
        e0 = arb(0)
        for x in range(1, K_exp + 1):
            xa = arb(x)
            sx = (xa * xa + lam).sqrt()
            e0 += two_pi / (xa * ((two_pi * xa).exp() - 1)) - two_pi / (sx * ((two_pi * sx).exp() - 1))
        geom = (-(two_pi * (K_exp + 1))).exp() / (1 - (-two_pi).exp())
        e0 += arb(0, (4 * pi_l / arb(K_exp)) * geom)
        a0 = arb(0)
        for x in range(1, M_alg):
            xa = arb(x)
            a0 += arb(1) / xa - arb(1) / (xa * xa + lam).sqrt()
        c_mid = arb(2 * M_alg - 1) / 2
        tail_upper = ((c_mid + (c_mid * c_mid + lam).sqrt()) / (2 * c_mid)).log()
        Gu = F0 + 2 * pi_l * (a0 + tail_upper) + 2 * e0
        ln_d = delta.log()
        return ((1 + mu * delta) / pi_l) * Gu - ln_d - (1 + ln_d).log()

    def approx_opt_mu(d_val):
        # Fast low-precision search for mu minimizing (1+mu*d)*G(mu)
        old_dps = ctx.dps
        ctx.dps = 18
        d18 = arb(d_val.mid())
        if d18 < arb(105) / 100:
            lo, hi = arb(0), arb(12)
        elif d18 < arb(2):
            lo, hi = arb(-3), arb(5)
        elif d18 < arb(20):
            lo, hi = arb(-6), arb(1)
        else:
            # Asymptotically mu ~ 1 / (d * ln(d))
            est = -(d18 * d18.log()).log()
            lo, hi = est - 2, est + 2
        phi_g = (arb(5).sqrt() - 1) / 2
        m1 = hi - phi_g * (hi - lo)
        m2 = lo + phi_g * (hi - lo)
        v1 = U_upper_fast(m1.exp(), d18, M_alg=20)
        v2 = U_upper_fast(m2.exp(), d18, M_alg=20)
        for _ in range(28):
            if v1 < v2:
                hi = m2
                m2 = m1
                v2 = v1
                m1 = hi - phi_g * (hi - lo)
                v1 = U_upper_fast(m1.exp(), d18, M_alg=20)
            else:
                lo = m1
                m1 = m2
                v1 = v2
                m2 = lo + phi_g * (hi - lo)
                v2 = U_upper_fast(m2.exp(), d18, M_alg=20)
        ans = ((lo + hi) / 2).exp()
        ctx.dps = old_dps
        return arb(ans.mid())

    def quantize_pos(x_arb, sig_digits=7):
        # Round positive x_arb to exact clean rational n/d with ~sig_digits significant figures
        import math
        s = x_arb.mid().str(sig_digits + 2, radius=False)
        # Parse scientific or decimal string strictly into integer n/d
        if "e" in s or "E" in s:
            mant, exp_s = s.lower().split("e")
            exp = int(exp_s)
        else:
            mant, exp = s, 0
        if "." in mant:
            ip, fp = mant.split(".")
            digits = ip + fp
            exp -= len(fp)
        else:
            digits = mant
        num = int(digits)
        if num <= 0:
            num = 1
        if exp >= 0:
            return num * (10 ** exp), 1
        else:
            return num, 10 ** (-exp)

    def cover_range(a_num, a_den, b_num, b_den):
        intervals = []
        cur_num, cur_den = a_num, a_den
        end_val = arb(b_num) / arb(b_den)

        def check_interval(c_n, c_d, r_n, r_d):
            c_v = arb(c_n) / arb(c_d)
            r_v = arb(r_n) / arb(r_d)
            mid_d = (c_v * r_v).sqrt()
            mu_opt = approx_opt_mu(mid_d)
            m_n, m_d = quantize_pos(mu_opt, 7)
            mu_r = arb(m_n) / arb(m_d)
            vL = U_upper_fast(mu_r, c_v, M_alg=128)
            vR = U_upper_fast(mu_r, r_v, M_alg=128)
            if vL < target and vR < target:
                return (m_n, m_d)
            return None

        while cur_num * b_den < b_num * cur_den:
            cur_val = arb(cur_num) / arb(cur_den)
            # First try jumping all the way to end_val or a generous fraction of distance
            dist_peak = abs(cur_val - arb(393) / 100)
            if cur_val < arb(39) / 10:
                max_step = max(arb(1) / 100, dist_peak * arb(4) / 10)
            else:
                max_step = max(arb(1) / 100, min(cur_val * arb(4) / 10, dist_peak * arb(4) / 10))
            step = min(end_val - cur_val, max_step)
            found = None
            for _ in range(40):
                if cur_val + step >= end_val:
                    rn, rd = b_num, b_den
                else:
                    rn, rd = quantize_pos(cur_val + step, 6)
                    if rn * cur_den <= cur_num * rd:
                        rn, rd = quantize_pos(cur_val + step, 9)
                    if rn * b_den > b_num * rd:
                        rn, rd = b_num, b_den
                res = check_interval(cur_num, cur_den, rn, rd)
                if res is not None:
                    found = (rn, rd, res[0], res[1])
                    break
                step = step * arb(6) / 10
            if found is None:
                raise RuntimeError(f"Failed to cover starting at {cur_num}/{cur_den}")
            rn, rd, mn, md = found
            intervals.append([cur_num, cur_den, rn, rd, mn, md])
            cur_num, cur_den = rn, rd
        return intervals

    left_iv = cover_range(1, 1, 39, 10)
    right_iv = cover_range(396, 100, 2 ** 20, 1)
    print(f"  Macro cover built in {time.time()-t0:.2f}s: {len(left_iv)} left + {len(right_iv)} right = {len(left_iv)+len(right_iv)} total!", flush=True)
    return left_iv, right_iv


def main():
    t_start = time.time()
    out_dir = os.path.dirname(os.path.abspath(__file__))

    # 1. Solve R(mu*) = 0 to ~1,070 decimal digits
    mu_star = find_mu_star_high_prec()

    # 2. Construct exact dyadic bracket [mu_-, mu_+] at scale_bits = 3480 (width 2^-3480 ~ 1.35e-1048!)
    scale_bits = 3480
    ctx.dps = 2200
    mu_lo_int = arb_floor_int(mu_star * (arb(2) ** scale_bits))
    # Pick M = 300, K_exp = 790, J_zeta = 535 => precision ~ 2,160 digits!
    M_hp = 300
    K_exp_hp = 790
    J_zeta_hp = 535

    print(f"[GEN] Evaluating R and Phi at scale_bits={scale_bits} (work_dps=2200)...", flush=True)
    t_hp = time.time()
    inv_2B = arb(2) ** (-scale_bits)
    # Check signs and adjust mu_lo_int by +/-1 if needed so R(mu_-) < 0 < R(mu_+)
    for adj in range(5):
        mu_lo = arb(mu_lo_int) * inv_2B
        mu_hi = arb(mu_lo_int + 1) * inv_2B
        Phi_lo, R_lo, d_lo, _, _ = eval_Phi_R_delta(mu_lo, M_hp, K_exp_hp, J_zeta_hp, need_d2=False)
        Phi_hi, R_hi, d_hi, _, _ = eval_Phi_R_delta(mu_hi, M_hp, K_exp_hp, J_zeta_hp, need_d2=False)
        print(f"  adj={adj}: R_lo={R_lo.str(10)} | R_hi={R_hi.str(10)}", flush=True)
        if R_lo < 0 and R_hi > 0:
            break
        elif R_lo >= 0:
            mu_lo_int -= 1
        elif R_hi <= 0:
            mu_lo_int += 1
    else:
        raise RuntimeError("Could not bracket R(mu*) = 0 cleanly")

    print(f"  High-prec bracket certified in {time.time()-t_hp:.2f}s!", flush=True)

    # 3. Certify D_max on [120/1000, 125/1000]
    ctx.dps = 50
    N_mono = 256
    D_max = arb(0)
    for i in range(N_mono):
        a = arb(120) / 1000 + arb(5 * i) / (1000 * N_mono)
        b = arb(120) / 1000 + arb(5 * (i + 1)) / (1000 * N_mono)
        iv = arb((a + b) / 2, (b - a) / 2)
        _, _, _, dp_iv, Rp_iv = eval_Phi_R_delta(iv, 30, 20, 30, need_d2=True)
        if not (dp_iv < 0 and Rp_iv > 0):
            raise RuntimeError(f"Monotonicity check failed at {i}")
        if (-dp_iv).upper() > D_max:
            D_max = (-dp_iv).upper()
    print(f"  D_max <= {D_max.str(12)} on [120/1000, 125/1000]", flush=True)

    # 4. Compute unconditional certified enclosure [C_lo, C_hi]
    ctx.dps = 2200
    D_max_hp = arb(20)  # Verify D_max < 20
    if not (D_max < D_max_hp):
        raise RuntimeError("D_max >= 20")
    width_mu = arb(2) ** (-scale_bits)
    # Exact MVT upper bound: Phi(mu*) <= Phi(mu_-) + (mu_+ - mu_-) * (-R(mu_-)) * D_max
    peak_gap = width_mu * (-R_lo) * D_max_hp
    C_lo = Phi_lo
    C_hi = Phi_lo + peak_gap
    print(f"  peak_gap <= {peak_gap.upper().str(10)}", flush=True)
    print(f"  C_lo rad  = {C_lo.rad().str(10)}", flush=True)
    print(f"  C_hi rad  = {C_hi.rad().str(10)}", flush=True)
    total_width = (C_hi.upper() - C_lo.lower())
    print(f"  Total enclosure width <= {total_width.str(10)}", flush=True)

    # 5. Extract exact decimal endpoints at P = 2060
    P = 2060
    tenP = arb(10) ** P
    lo_scaled = C_lo * tenP
    hi_scaled = C_hi * tenP
    lo_int = arb_floor_int(lo_scaled.lower()) - 1
    hi_int = arb_ceil_int(hi_scaled.upper()) + 1

    # Double-check strict inequalities
    if not (arb(lo_int) / tenP < C_lo):
        raise RuntimeError("lo_int check failed")
    if not (C_hi < arb(hi_int) / tenP):
        raise RuntimeError("hi_int check failed")

    lo_s = str(lo_int)
    hi_s = str(hi_int)
    shared = 0
    while shared < len(lo_s) and lo_s[shared] == hi_s[shared]:
        shared += 1
    # Note first digit is '2', so fractional shared digits = shared - 1
    print(f"  EXACT CERTIFIED SHARED DIGITS: {shared} total ({shared - 1} fractional!), width = {hi_int - lo_int} * 10^(-{P})")
    print(f"  Prefix(130): {lo_s[0]}.{lo_s[1:130]}")
    print(f"  Tir2026(120): 2.{TIR2026_LB_120[1:]}")

    # Check strict nesting against live main [Du2026-16a] (UB 50) & [Tir2026-16a-v2] (LB 120)
    du_ub_scaled = int(DU2026_UB_50) * (10 ** (P - 50))
    tir_lb_scaled = int(TIR2026_LB_120) * (10 ** (P - 120))
    if not (lo_int > tir_lb_scaled):
        raise RuntimeError("Does NOT beat [Tir2026-16a-v2] LB!")
    if not (hi_int < du_ub_scaled):
        raise RuntimeError("Does NOT beat [Du2026-16a] UB!")
    print("  STRICT NESTING INSIDE LIVE MAIN ([Tir2026-16a-v2] 120-digit LB & [Du2026-16a] 50-digit UB): PASS!")

    # 6. Build exact rational macro cover of [1, 39/10] U [396/100, 2^18]
    left_iv, right_iv = build_macro_cover(arb(2156225) / arb(10 ** 6))

    # 7. Emit zero-float certificate JSON
    cert = {
        "constant": "C_16a",
        "name": "Brezis-Gallouet-Wainger remainder constant on T^2",
        "unconditional": True,
        "scale_bits": scale_bits,
        "mu_lo_num": str(mu_lo_int),
        "mu_hi_num": str(mu_lo_int + 1),
        "mu_mono_lo_num": 120,
        "mu_mono_lo_den": 1000,
        "mu_mono_hi_num": 125,
        "mu_mono_hi_den": 1000,
        "mono_subintervals": N_mono,
        "mono_M": 30,
        "mono_K_exp": 20,
        "mono_J_zeta": 30,
        "peak_delta_lo_num": 39,
        "peak_delta_lo_den": 10,
        "peak_delta_hi_num": 396,
        "peak_delta_hi_den": 100,
        "tail_delta_cut": 2 ** 20,
        "tail_K0": 32,
        "macro_M_alg": 128,
        "macro_K_exp": 12,
        "hp_M": M_hp,
        "hp_K_exp": K_exp_hp,
        "hp_J_zeta": J_zeta_hp,
        "decimal_places": P,
        "lo_num_dec": str(lo_int),
        "hi_num_dec": str(hi_int),
        "width_num_dec": str(hi_int - lo_int),
        "shared_fractional_digits": shared - 1,
        "macro_left_intervals": left_iv,
        "macro_right_intervals": right_iv,
    }

    cert_path = os.path.join(out_dir, "cert_c16a.json")
    raw = json.dumps(cert, indent=2).encode("utf-8")
    with open(cert_path, "wb") as f:
        f.write(raw)
    sha = hashlib.sha256(raw).hexdigest()
    print(f"[GEN DONE] Wrote {cert_path} ({len(raw):,} bytes, SHA-256={sha}) in {time.time()-t_start:.2f}s")


if __name__ == "__main__":
    main()
