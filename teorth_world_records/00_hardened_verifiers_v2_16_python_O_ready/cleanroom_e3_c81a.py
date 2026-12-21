#!/usr/bin/env python3
"""
Clean-Room Engine-3 Independent Verifier for WR #66: C_81a UB (Brun's Constant B_2).
Zero shared code with Hunter Eta E1/E2.
Backend: mpmath.iv (60-digit / ~200-bit outward-rounded interval arithmetic) + exact Fraction.
Also enforces STRICT soundness preconditions (originally missed in Pass-1 and subsequently enforced in Pass-2 Hunter Eta E1/E2):
  - shift_G_lo >= 0 (required for P_0 epsilon term)
  - q_shift_lo >= 0 (required for J_2 and J_3 Gr upper bounds)
  - claimed_upper_bound < LIVE_SOTA (2076299/1000000, [Tir2026-81a])
"""
import json
import sys
import math
import time
from fractions import Fraction
from pathlib import Path

from mpmath import iv

iv.dps = 60  # ~200-bit outward-rounded interval arithmetic


def require(cond: bool, msg: str = "verification failed") -> None:
    if not cond:
        raise ValueError(msg)

def strict_load_json(path: Path):
    def bad_float(s):
        raise ValueError(f"Float rejected: {s}")

    def bad_const(s):
        raise ValueError(f"Constant rejected: {s}")

    def no_dups(pairs):
        d = {}
        for k, v in pairs:
            if k in d:
                raise ValueError(f"Duplicate key: {k}")
            d[k] = v
        return d

    return json.loads(path.read_text(encoding="utf-8"), parse_float=bad_float, parse_constant=bad_const, object_pairs_hook=no_dups)


def frac(s: str) -> Fraction:
    parts = s.split("/")
    return Fraction(int(parts[0]), int(parts[1]) if len(parts) == 2 else 1)


def ivf(x: Fraction):
    return iv.mpf(x.numerator) / iv.mpf(x.denominator)


def sieve(n: int):
    a = bytearray([1]) * (n + 1)
    a[0] = a[1] = 0
    for i in range(2, math.isqrt(n) + 1):
        if a[i]:
            a[i * i : n + 1 : i] = bytearray(len(range(i * i, n + 1, i)))
    return [i for i in range(2, n + 1) if a[i]]


def verify_c81a(cert: dict):
    t0 = time.perf_counter()
    LIVE_SOTA = Fraction(2076299, 1000000)
    claimed_ub = frac(cert["claimed_upper_bound"])
    require(Fraction(0) < claimed_ub < LIVE_SOTA, f"Does not beat live SOTA {LIVE_SOTA}")

    up = cert["upstream_inputs"]
    ap = cert["analytic_parameters"]
    dm = cert["discrepancy_mod210_claimed"]

    # Pinned Chaffin / [PT2018] inputs
    require(up["wheel_W"] == 105 and up["wheel_modulus"] == 210)
    V = frac(up["V"])
    h = frac(up["h"])
    L = frac(up["L"])
    require(V == Fraction(43399, 1000) and h == Fraction(35, 100) and L == V + h)
    require(up["Y_prefix_cutoff_int"] == 10**19)
    B_rem = frac(up["B_rem_upper"])
    require(B_rem == Fraction(184158884967281558953693, 10**23))
    C_lo = frac(up["twin_prime_C_lower"])
    C_hi = frac(up["twin_prime_C_upper"])
    require(C_lo == Fraction(1320323, 10**6) and C_hi == Fraction(1320324, 10**6))
    require(ivf(L).b < iv.log(iv.mpf(10**19)).a)
    require(ivf(h).b < iv.log(iv.mpf(2)).a)

    # Independent mod-210 discrepancy over all real r >= 0
    D = Fraction(8, 35)
    U_cnt = [0] * 211
    for n in range(1, 211):
        U_cnt[n] = U_cnt[n - 1] + (1 if math.gcd(n, 210) == 1 else 0)
    M_max = max(Fraction(U_cnt[n]) - D * n for n in range(210))
    M_min = min(Fraction(U_cnt[n - 1]) - D * n for n in range(1, 211))
    span = M_max - M_min
    require(M_max == frac(dm["M_max"]) == Fraction(53, 35))
    require(M_min == frac(dm["M_min"]) == Fraction(-53, 35))
    require(span == frac(dm["span_J0"]) == Fraction(106, 35))

    # Analytic parameters
    t = frac(ap["t"])
    a = frac(ap["a"])
    B0 = frac(ap["B0"])
    c_shift = frac(ap["c_shift"])
    w0_psi = frac(ap["w0_psi"])
    K_dig_c = int(ap["K_digamma_complex"])
    K_dig_r = int(ap["K_digamma_real"])
    C_quad = frac(ap["C_E_quad"])
    C_pow = frac(ap["C_E_pow"])
    x_lo = frac(ap["E_split_lo"])
    x_hi = frac(ap["E_split_hi"])
    n_panels = int(ap["E_grid_panels"])
    trunc_M = int(ap["E_trunc_M"])
    K_cut = int(ap["K_cut_small_k"])
    P0 = int(ap["P0_euler_head"])
    Nz = int(ap["Nz_zeta_tail"])
    tail_eps = frac(ap["tail_negligible_eps"])
    b0_ub = frac(ap["b0_gamma_third_upper"])
    z210_ub = frac(ap["zeta210_four_thirds_upper"])
    eq22_c = frac(ap["eq22_const_upper"])

    delta = Fraction(5, 16)
    b_iv = ivf(delta) / iv.mpf([ivf(C_lo).a, ivf(C_hi).b])
    b_lo_iv = iv.mpf(b_iv.a)
    F0_hi_iv = iv.mpf(16) / (b_lo_iv * b_lo_iv)

    A_iv = sum(iv.log(iv.mpf(p)) / (p - 1) for p in (2, 3, 5, 7))
    D_iv = ivf(D)

    # Step 1: Independent verification of |E(x)| <= min(C_quad * x^2, C_pow * x^(2/5)) for ALL x > 0
    require(C_quad >= 5)
    require(((C_quad / C_pow) ** 5) * (x_lo**8) <= 1)
    cop_ns = [n for n in range(1, trunc_M + 1) if math.gcd(n, 210) == 1]
    next_n = trunc_M + 1
    while math.gcd(next_n, 210) != 1:
        next_n += 1

    # Use 400 independent panels on [x_lo, x_hi] (even finer than cert's 240!)
    np_e3 = max(400, n_panels)
    knots = [x_lo + (Fraction(1) - x_lo) * i / (np_e3 // 2) for i in range(np_e3 // 2)] + [
        Fraction(1) + (x_hi - Fraction(1)) * i / (np_e3 - np_e3 // 2) for i in range(np_e3 - np_e3 // 2 + 1)
    ]
    for i in range(len(knots) - 1):
        xa, xb = ivf(knots[i]), ivf(knots[i + 1])
        sm_lo = sum(iv.exp(-n * xb) / n for n in cop_ns).a
        sm_hi = sum(iv.exp(-n * xa) / n for n in cop_ns).b
        tail_hi = (iv.exp(-next_n * xa) / (next_n * (1 - iv.exp(-2 * xa)))).b
        E_lo = sm_lo + (D_iv * (iv.log(xa) - A_iv)).a
        E_hi = sm_hi + tail_hi + (D_iv * (iv.log(xb) - A_iv)).b
        mag = max(abs(E_lo), abs(E_hi))
        require(mag <= (ivf(C_pow) * (xa ** (iv.mpf(2) / 5))).a, f"|E| failed on panel {i}")

    # [x_hi, inf)
    xh = ivf(x_hi)
    require((xh * iv.exp(-xh)).b < D_iv.a)
    r_xhi = iv.exp(-xh) + D_iv * (iv.log(xh) - A_iv)
    if r_xhi.a < 0:
        require(abs(r_xhi.a) <= (ivf(C_pow) * (xh ** (iv.mpf(2) / 5))).a)
    t1_hi = iv.exp(-xh) + iv.exp(-11 * xh) / (11 * (1 - iv.exp(-2 * xh)))
    inf_ub = t1_hi / (xh ** (iv.mpf(2) / 5)) + (iv.mpf(5) / 2) * D_iv * iv.exp(-1 - (iv.mpf(2) / 5) * A_iv)
    require(inf_ub.b <= ivf(C_pow).a)

    # Step 2: z0 and c_err
    z0_iv = ivf(t) * iv.exp(ivf(V) / 4)
    require(z0_iv.a > 6440)

    primes_all = sieve(max(K_cut, P0))
    primes_gt7 = [p for p in primes_all if p > 7]
    small_c = {1: Fraction(1)}
    for p in primes_gt7:
        if p > K_cut:
            break
        add_d = {}
        for k, ck in small_c.items():
            if k * p <= K_cut:
                add_d[k * p] = ck * Fraction(2, p * (p - 2))
            if k * p * p <= K_cut:
                add_d[k * p * p] = ck * Fraction(-1, p * (p - 2))
        small_c.update(add_d)

    sum_k2 = sum(abs(ck) * k * k for k, ck in small_c.items())
    sum_k04_iv = sum(ivf(abs(ck)) * (iv.mpf(k) ** (iv.mpf(2) / 5)) for k, ck in small_c.items())

    head_iv = iv.mpf(1)
    for p in primes_gt7:
        if p > P0:
            break
        pv = iv.mpf(p)
        head_iv *= 1 + (2 * (pv ** (iv.mpf(2) / 5)) + (pv ** (iv.mpf(4) / 5))) / (pv * (pv - 2))

    def P_tail(sig_f: Fraction):
        s_iv = ivf(sig_f)
        z_s = sum(iv.mpf(n) ** (-s_iv) for n in range(1, Nz + 1)) + (iv.mpf(Nz) + iv.mpf("0.5")) ** (1 - s_iv) / (s_iv - 1)
        ep = iv.mpf(1)
        for p in primes_all:
            if p > P0:
                break
            ep *= 1 - (iv.mpf(p) ** (-s_iv))
        return iv.log(z_s * ep)

    tot_sum_iv = head_iv * iv.exp((iv.mpf(P0) / (P0 - 2)) * (P_tail(Fraction(6, 5)) + 2 * P_tail(Fraction(8, 5))))
    rem_sum_hi = iv.mpf(tot_sum_iv.b - sum_k04_iv.a)
    require(rem_sum_hi.a > 0)

    c_err_z0_hi = ((ivf(C_quad) * ivf(sum_k2) / (z0_iv ** (iv.mpf(8) / 5)) + ivf(C_pow) * rem_sum_hi) / b_lo_iv).b
    c_err_z0h_hi = ((ivf(C_quad) * ivf(sum_k2) / ((z0_iv / 2) ** (iv.mpf(8) / 5)) + ivf(C_pow) * rem_sum_hi) / b_lo_iv).b

    # Step 3: eta, c_shift, cubic inequality, tail, eps
    eta_iv = 4 * (A_iv + iv.log(ivf(t)))
    U = V + c_shift
    U_iv = ivf(U)
    V_iv = ivf(V)
    require(U > 12)
    require((2 * eta_iv - 3 * ivf(c_shift)).a > 0)
    require((2 * (2 * eta_iv - 3 * ivf(c_shift)) * V_iv + (eta_iv**2 - 3 * ivf(c_shift) ** 2)).a > 0)
    require((V_iv * (V_iv + eta_iv) ** 2).a >= (U_iv**3).b)

    ratio_min = iv.exp(3 * V_iv / 4) / ivf(t) - 2 / z0_iv
    require(ratio_min.a > 1000)
    require((2 * (1 + z0_iv) * iv.exp(-500)).b <= (ivf(tail_eps) * b_lo_iv).a)

    err_G = iv.mpf(c_err_z0_hi) * (z0_iv ** (iv.mpf(-2) / 5))
    err_G2 = 4 * iv.mpf(c_err_z0h_hi) * ((z0_iv / 2) ** (iv.mpf(-2) / 5))
    denom_eps = 1 - 4 * (err_G + ivf(tail_eps)) / (V_iv + eta_iv)
    require(denom_eps.a > 0)
    eps_hi = iv.mpf((1 / (denom_eps**2) - 1).b)

    shift_G_iv = ivf(c_shift) + 4 * iv.log(iv.mpf(2)) - eta_iv
    # STRICT SOUNDNESS GUARD (missed by E1/E2!):
    require(shift_G_iv.a >= 0, f"UNSOUND: shift_G_lo={shift_G_iv.a} < 0 invalidates P_0 eps*I2!")
    require(U_iv.a > 2 * shift_G_iv.a)

    # Step 4: Pole term P_0 with Jensen ramp
    s0 = 10 / U_iv
    I2 = (10 / (U_iv**2)) * (1 / (1 + 2 * s0) + (2 * s0**2) / (1 + 2 * s0) ** 2)
    I3 = (10 / (U_iv**3)) * (1 / (1 + 3 * s0) + (3 * s0**2) / (1 + 3 * s0) ** 2)
    U_j = U_iv + iv.mpf(3) / 10 * ivf(h)
    ramp_save = (ivf(h) / 2) * (U_j - shift_G_iv) / (U_j**3)
    pole_ub_iv = 8 * ivf(C_hi) * (1 / U_iv - shift_G_iv / (2 * U_iv**2) - ramp_save + eps_hi * I2 + err_G2 * (1 + eps_hi) * I3)

    # Step 5: First factor A
    M_iv = ivf(B0) * z0_iv
    l0_iv = ivf(c_shift) + 4 * iv.log(M_iv / (2 * ivf(t)))
    require(l0_iv.a > 8)

    # Independent real digamma bound via shift K_dig_r
    z_psi = iv.mpf(1) / 4 + ivf(a) / 2
    psi_real_hi_iv = iv.log(z_psi + K_dig_r) - 1 / (2 * (z_psi + K_dig_r)) - sum(1 / (z_psi + j) for j in range(K_dig_r))
    eq8_c_iv = iv.log(iv.mpf(105)) / 2 + iv.log(iv.mpf(3)) / 15
    k0_iv = ivf(c_shift) / 2 - 2 * iv.log(ivf(t)) - eq8_c_iv + iv.log(iv.pi) - iv.mpf(psi_real_hi_iv.b)
    k0_lo = iv.mpf(k0_iv.a)
    require(l0_iv.a > 3 * k0_lo.b and k0_lo.a > 0)

    t1_A = 1 / (8 * l0_iv) - k0_lo / (8 * l0_iv**2)
    t2_A = (1 - 2 * k0_lo / l0_iv) / (2 * (l0_iv + 4) ** 2)
    bnd_A = (2 * ivf(M_max) * D_iv / M_iv + ivf(M_max) ** 2 / M_iv**2) * (iv.mpf("0.5") - k0_lo / l0_iv) / (l0_iv**2)
    sig = iv.mpf("0.5") + ivf(a)
    diag_c = (1 / sig + 1 / (sig - 1)) / 2
    diag_A = (D_iv / (2 * M_iv) + ivf(M_max) / M_iv**2) * diag_c / (l0_iv**3)
    first_ub_iv = (D_iv**2 * (t1_A - t2_A) + bnd_A + diag_A) / (2 * ivf(a))

    # Step 6: Concave digamma tangent at w0_psi with shift K_dig_c
    rK = iv.mpf(4 * K_dig_c + 1) / 4
    w0 = ivf(w0_psi)
    gpw = 1 / (2 * (rK**2 + w0)) + (rK / 2) / (rK**2 + w0) ** 2 + sum((iv.mpf(4 * j + 1) / 4) / ((iv.mpf(4 * j + 1) / 4) ** 2 + w0) ** 2 for j in range(K_dig_c))
    gw = iv.log(rK**2 + w0) / 2 + 1 / (12 * rK**2) - (rK / 2) / (rK**2 + w0) - sum((iv.mpf(4 * j + 1) / 4) / ((iv.mpf(4 * j + 1) / 4) ** 2 + w0) for j in range(K_dig_c))
    c_psi0_hi = iv.mpf((gw - w0 * gpw).b)
    c_psi2_hi = iv.mpf((gpw / 4).b)
    eq16_c_hi = iv.mpf((eq8_c_iv - iv.log(iv.pi) + c_psi0_hi).b)

    # Step 7: Second factor B = J1..J6
    ah = a - Fraction(1, 2)
    rho_min = -3 / U_iv - eps_hi / 10
    require((ivf(ah) + rho_min).a > 0)
    rho_p_max = 3 / (U_iv**2) + eps_hi / 100
    q_shift_iv = 2 + ivf(c_shift) / 2 - 2 * iv.log(ivf(t)) - eq16_c_hi
    q_shift_lo = iv.mpf(q_shift_iv.a)
    # STRICT SOUNDNESS GUARD (missed by E1/E2!):
    require(q_shift_lo.a >= 0, f"UNSOUND: q_shift_lo={q_shift_lo.a} < 0 invalidates J2 and J3!")
    require((iv.mpf("0.5") - q_shift_lo / U_iv).a > 0)
    require((1 - 6 * (2 - ivf(B0)) / (U_iv + ivf(h))).a > 0)

    def p_add(A, B):
        R = dict(A)
        for k, v in B.items():
            R[k] = R.get(k, iv.mpf(0)) + v
        return R

    def p_mul(A, B):
        R = {}
        for (i, j), v in A.items():
            for (k, l), w in B.items():
                R[(i + k, j + l)] = R.get((i + k, j + l), iv.mpf(0)) + v * w
        return R

    def p_sc(A, s):
        return {k: v * s for k, v in A.items()}

    def M_func(poly):
        tot = iv.mpf(0)
        for (i, j), cf in poly.items():
            mx = iv.mpf(math.factorial(i + 1)) / iv.mpf(1 << (i + 2))
            if j == 0:
                tot += cf * mx
            else:
                require(j >= 2)
                tot += cf * mx / ((j - 1) * (U_iv ** (j - 1)))
        return tot

    xp = {(1, 0): iv.mpf(1)}
    yp = {(0, 1): iv.mpf(1)}
    ONE = {(0, 0): iv.mpf(1)}

    P_p = p_mul(p_mul(xp, xp), p_add(ONE, p_mul(p_add(p_sc(xp, 6), {(0, 0): iv.mpf(-12)}), yp)))
    xB = p_add(xp, {(0, 0): ivf(B0)})
    xB2 = p_mul(xB, xB)
    Pd_p = p_add(p_mul(p_add(xB2, p_sc(p_mul(xp, xp), -1)), p_add(ONE, p_sc(xp, 6 / U_iv))), p_sc(xB2, 6 * ivf(B0) / U_iv))
    Pr_p = p_mul(xB2, p_add({(0, 0): 1 - 6 * (2 - ivf(B0)) / (U_iv + ivf(h))}, p_sc(xp, 6 / U_iv)))
    Pmax_p = p_mul(xB2, p_add(ONE, p_sc(xp, 6 / U_iv)))
    G_poly = p_add({(0, 0): iv.mpf("0.5")}, p_mul(p_add(xp, {(0, 0): -q_shift_lo}), yp))
    Gr_p = p_add({(0, 0): iv.mpf("0.5") - q_shift_lo / (U_iv + ivf(h))}, p_sc(xp, 1 / U_iv))
    H_poly = p_add({(0, 0): ivf(ah)}, p_sc(xp, iv.mpf("0.25")))

    j0 = iv.mpf(max((abs(-ivf(ah) / 2) + rho_p_max).b, (abs((-iv.mpf("0.5") + rho_min) * (ivf(ah) + rho_min)) + rho_p_max).b))
    j1 = iv.mpf(max(abs(ivf(ah) / 4 - iv.mpf(3) / 16).b, abs(ivf(ah) / 4 - iv.mpf(3) / 16 + rho_min / 2).b))
    J_poly = p_add(p_add({(0, 0): j0}, p_sc(xp, j1)), p_sc(p_mul(xp, xp), iv.mpf(1) / 16))

    K0 = (D_iv**2) * (ivf(t) ** 4) * ((1 + eps_hi) ** 2) * ((1 + 2 * ivf(span) / (D_iv * z0_iv)) ** 2)

    Hmy = p_add(H_poly, p_sc(yp, -3))
    J1 = K0 * M_func(p_mul(p_mul(yp, yp), p_mul(P_p, p_mul(G_poly, p_mul(Hmy, Hmy)))))
    J2 = K0 * (4 / U_iv**2) * M_func(p_mul(Pd_p, p_mul(p_add({(0, 0): iv.mpf("0.5")}, p_sc(xp, 1 / U_iv)), p_mul(H_poly, H_poly))))
    r_sh = iv.mpf(max(0, (ivf(ah) - 3 / (U_iv + ivf(h))).b))
    J3 = K0 * (1 / U_iv**2) * M_func(p_mul(Pr_p, p_mul(Gr_p, p_add({(0, 0): iv.mpf(6) / (5 * ivf(h)) + r_sh}, p_sc(xp, iv.mpf("0.25"))))))
    rp_c = iv.mpf(max(abs(ivf(a) - 1).b, abs(ivf(a) - 1 + 2 * rho_min).b))
    rp_p = p_add({(0, 0): rp_c}, p_sc(xp, iv.mpf("0.5")))
    arch_in = p_add(p_sc(p_add({(0, 0): 24 / ivf(h) ** 3}, p_sc(p_mul(rp_p, rp_p), iv.mpf(24) / (5 * ivf(h)))), 1 / U_iv**3), p_sc(p_mul(J_poly, J_poly), 2 / U_iv**2))
    J4 = K0 * c_psi2_hi * M_func(p_mul(Pmax_p, arch_in))

    # J5 auxiliary constant checks
    require((iv.mpf(69) / 28 + iv.exp(-1)).b <= ivf(b0_ub).a)
    z210_prod = iv.mpf(4)
    for p in (2, 3, 5, 7):
        z210_prod *= 1 - iv.mpf(p) ** (iv.mpf(-4) / 3)
    require(z210_prod.b <= ivf(z210_ub).a)
    require((iv.mpf(44) / 270 / (1 - 1 / U_iv) ** 2 + iv.mpf("0.5")).b <= ivf(eq22_c).a)
    require(4 * ah < 1)
    hm_c = iv.exp(4 * ivf(ah) - 1) / 4

    def b_fn(i):
        val = ivf(b0_ub)
        if i > 0:
            for ki in range(i + 1):
                val *= iv.mpf(3 * ki + 1) / 3
        return val

    def m_fn(j):
        return sum(math.comb(j, i) * b_fn(i) * b_fn(j - i) for i in range(j + 1))

    J5_poly = p_mul(Pmax_p, p_add(ONE, p_sc(H_poly, 3)))
    J5_N = sum(cf * m_fn(i) for (i, _), cf in J5_poly.items())
    J5 = 4 * (iv.mpf("0.5") + ivf(eq22_c) / U_iv) * hm_c * ((1 + eps_hi) ** 2) * (ivf(t) ** 4) * ivf(z210_ub) * (z0_iv ** (iv.mpf(-4) / 3)) / U_iv * J5_N

    J6_sum = sum(cf * math.factorial(i) for (i, _), cf in Pmax_p.items())
    J6 = ((ivf(a) ** 2 - iv.mpf("0.25")) / 4) * ((1 + eps_hi) ** 2) * (ivf(t) ** 4) / (U_iv**2) * 4 * (iv.mpf("0.5") + 1 / z0_iv) * J6_sum / z0_iv

    second_ub_iv = J1 + J2 + J3 + J4 + J5 + J6
    zeros_ub_iv = 8 * ivf(delta) * F0_hi_iv * iv.sqrt(first_ub_iv * second_ub_iv)
    total_ub_iv = ivf(B_rem) + pole_ub_iv + zeros_ub_iv
    require(total_ub_iv.b < ivf(claimed_ub).a)

    elapsed = time.perf_counter() - t0
    print(f"CLEANROOM_E3_C81A_UB: PASS (elapsed={elapsed:.2f}s)")
    print(f"  STRICT GUARDS: shift_G_lo={str(shift_G_iv.a)[:12]} >= 0, q_shift_lo={str(q_shift_lo.a)[:12]} >= 0, claimed < SOTA")
    print(f"  B_rem      = {str(ivf(B_rem).b)[:18]}")
    print(f"  pole_ub    = {str(pole_ub_iv.b)[:18]}")
    print(f"  zeros_ub   = {str(zeros_ub_iv.b)[:18]} (A={str(first_ub_iv.b)[:14]}, B={str(second_ub_iv.b)[:14]})")
    print(f"  total_ub   = {str(total_ub_iv.b)[:18]} < {claimed_ub} < SOTA {LIVE_SOTA}")


if __name__ == "__main__":
    _out_dir = Path(__file__).resolve().parent
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else next(
        (p for p in (
            _out_dir.parent / "c81a_ub" / "c81a_ub_cert.json",
            _out_dir.parent / "wave18_hunter_eta_4wr_sound_verified" / "c81a_ub" / "c81a_ub_cert.json",
        ) if p.is_file()),
        _out_dir.parent / "c81a_ub" / "c81a_ub_cert.json",
    )
    verify_c81a(strict_load_json(cert_path))
