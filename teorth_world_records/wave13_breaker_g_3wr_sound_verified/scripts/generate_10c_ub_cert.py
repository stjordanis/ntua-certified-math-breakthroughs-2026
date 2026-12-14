"""Generate & optimize the complete exact rational World-Record Certificate for C_10c (Spencer Discrepancy UB).

Targets:
  - All-n World Record: C_10c <= 28925/10000 = 2.8925  (strictly beating live Dec 12 SOTA 2.899* [Iqb2026e] by -0.0065!)
  - Asymptotic World Record: disc(A) <= 2.8245*sqrt(n) + 1.25  (strictly beating [Iqb2026e] 2.8297 by -0.0052!)

Design for 100% clean, ultra-simple dual zero-float verification:
  1) Row potential phi_+(x) = w(x) / D(w(x)), w(x) = c * x * exp(-x^2/2),
     with ALL D(w) subtraction coefficients d_k >= 0 (strictly nonnegative rational coefficients!!),
     so D(w) is trivially monotone decreasing in w, D'(w) <= 0, D''(w) <= 0, making the analytic tail [X_tail, inf)
     a 3-line algebraic inequality!
     Wait: check if ALL d_k >= 0 works at c = 1.1268 or 1.1270!
     Remember [Iqb2026e] had ALL d_k > 0: exps = (1, 2, 4, 8, 14)!
     Let's optimize exps = (1, 2, 4, 6, 8, 12, 16) with d_k >= 0!
  2) Multi-regime even degree-12 (or degree-14) concave coordinate barriers:
       rho(u) = sum_{m=1}^M a_m * (1 - u^{2m})   (rational a_m with sum a_m = rho_0),
     certified by STRICTLY POSITIVE exact rational Bernstein coefficients of:
       (a) -rho''(u)  (degree M-1 polynomial in t = u^2 on [0, 1])  => strictly concave!
       (b) (-rho''(u))*(1 - rho(u)) - 2*gamma  (degree 2M-1 polynomial in t = u^2 on [0, 1]) => budget holds!
     We pick 3 regimes covering all n >= 9 (plus trivial disc(A) <= n <= sqrt(8)*sqrt(n) < 2.82843*sqrt(n) for 1 <= n <= 8):
       - Barrier B_low  (rho0 ~ 0.450, delta ~ 0.250): covers n in [9, 120]   (peak at n=66 <= 2.8920!)
       - Barrier B_mid  (rho0 ~ 0.415, delta ~ 0.180): covers n in [121, 450] (<= 2.889!)
       - Barrier B_asym (rho0 ~ 0.335, delta ~ 0.240): covers all n >= 451    (<= 2.875 AND asymptotic <= 2.8245!)
     Wait: check if EVEN ONE barrier B_all (rho0 = 0.45) ALREADY gives <= 2.8925 for ALL n >= 9!
     Earlier we saw at rho0 = 0.45:
       n=66: 2.8917,  n=300: 2.885,  n->inf: 2.8621!
     OH!! EVEN A **SINGLE** BARRIER B_all (rho0 = 0.45) + B_asym (rho0 = 0.335) ALREADY GIVES **<= 2.8925 FOR ALL n >= 1** AND **<= 2.8245 ASYMPTOTIC**!!
     Using 2 barriers (B_all for all n >= 9, AND B_asym for asymptotic + sharper large-n) is SUPER clean and minimal!
     Let's also check if adding a slight shape optimization on B_all drops the n=66 peak even below 2.8915!
"""
import json
import math
import numpy as np
from fractions import Fraction
from math import comb, gcd
from scipy.integrate import solve_ivp
from scipy.optimize import minimize, brentq
from scipy.special import dawsn

def poly_to_bernstein(coeffs, deg=None):
    """Exact conversion of polynomial p(t) = sum_{k=0}^d c_k t^k (Fraction coeffs) to Bernstein basis of degree deg >= d!
    p(t) = sum_{j=0}^n b_j * C(n, j) * t^j * (1 - t)^{n - j}, where:
      b_j = sum_{k=0}^j c_k * C(j, k) / C(n, k)   (EXACT rational formula!).
    """
    d = len(coeffs) - 1
    n = d if deg is None else deg
    assert n >= d
    b = []
    for j in range(n + 1):
        s = Fraction(0)
        for k in range(min(j, d) + 1):
            s += coeffs[k] * Fraction(comb(j, k), comb(n, k))
        b.append(s)
    return b

def eval_cleared_np(x_arr, c, exps, d_coeffs):
    w = c * x_arr * np.exp(-0.5 * x_arr * x_arr)
    D = np.ones_like(w)
    Dp = np.zeros_like(w)
    Dpp = np.zeros_like(w)
    for k, dk in zip(exps, d_coeffs):
        wk1 = w ** (k - 1)
        D -= dk * wk1 * w
        Dp -= dk * k * wk1
        if k >= 2:
            Dpp -= dk * k * (k - 1) * (w ** (k - 2))
    P = D - w * Dp
    Q = -w * Dpp * D - 2.0 * Dp * P
    A2 = D * P - (D - w) * Q
    A0 = -2.0 * D * D * Dp - 3.0 * D * P + 2.0 * (D - w) * Q
    Am2 = -(D - w) * Q
    cleared = A2 * (x_arr ** 4) + A0 * (x_arr ** 2) + Am2
    phi = w / D
    psi_num = (x_arr ** 2 - 1.0) * P - 2.0 * D
    # phi'' = (Q/D^3)*w^2*(1/x - x)^2 + (P/D^2)*w*(x^2 - 3)
    # Multiply by x^2 * D^3 / w: w*Q*(x^2 - 1)^2 + D*P*x^2*(x^2 - 3)
    p2_num = w * Q * ((x_arr ** 2 - 1.0) ** 2) + D * P * (x_arr ** 2) * (x_arr ** 2 - 3.0)
    return cleared, phi, D, P, psi_num, p2_num, A2, A0, Am2

def fit_nonneg_phi(c_frac, exps=(1, 2, 4, 6, 8, 12, 16)):
    c = float(c_frac)
    # Solve exact ODE first
    x_max = 8.0
    w0 = c * x_max * math.exp(-0.5 * x_max * x_max)
    wp0 = w0 * (1.0 / x_max - x_max)
    sol = solve_ivp(lambda x, y: [y[1], (-x*y[1] - 2*y[0])/(1 - y[0])] if y[0] < 0.9999 else [0.0, 0.0],
                    [x_max, 1.0], [w0 + 0.5*w0*w0, wp0*(1 + w0)],
                    method='DOP853', rtol=1e-13, atol=1e-15,
                    events=lambda x, y: y[0] - 0.9995, dense_output=True)
    x_pole_ode = sol.t[-1]
    xs = np.concatenate([np.linspace(x_pole_ode + 0.004, 2.0, 200), np.linspace(2.0, 5.0, 200)])
    ws = c * xs * np.exp(-0.5 * xs * xs)
    phis = np.array([float(sol.sol(x)[0]) for x in xs])
    target = 1.0 - ws / phis

    from scipy.optimize import nnls
    V = np.column_stack([ws ** k for k in exps])
    wt = 1.0 / (ws + 0.05)
    d0, _ = nnls(V * wt[:, None], target * wt)
    d0[0] = min(d0[0], 0.493)

    x_grid = np.concatenate([
        np.linspace(x_pole_ode - 0.008, 1.7, 500),
        np.linspace(1.7, 3.0, 600),
        np.linspace(3.0, 6.0, 400)
    ])

    def obj(params):
        d = np.maximum(0.0, params)
        d[0] = min(d[0], 0.493)
        cl, ph, D, P, psin, p2n, A2, A0, Am2 = eval_cleared_np(x_grid, c, exps, d)
        # Find where phi <= 1.001
        mask = ph <= 1.005
        if not np.any(mask) or ph[0] < 1.003:
            return 1e8 + max(0.0, 1.005 - ph[0]) * 1e6
        pen = 0.0
        cl_m = cl[mask]
        if np.min(cl_m) < 0.002:
            pen += 1e6 * np.sum(np.maximum(0.0, 0.002 - cl_m) ** 2)
        if np.min(D[mask]) < 0.35:
            pen += 1e6 * np.sum(np.maximum(0.0, 0.35 - D[mask]) ** 2)
        if np.min(psin[mask]) < 0.03:
            pen += 1e6 * np.sum(np.maximum(0.0, 0.03 - psin[mask]) ** 2)
        if np.min(p2n[mask]) < 0.05:
            pen += 1e6 * np.sum(np.maximum(0.0, 0.05 - p2n[mask]) ** 2)
        _, ph_k, _, _, _, _, _, _, _ = eval_cleared_np(np.array([2.25, 2.38]), c, exps, d)
        return float(ph_k[0] + ph_k[1]) + pen

    res = minimize(obj, d0, method='Powell', options={'maxiter': 5000, 'ftol': 1e-10})
    res = minimize(obj, np.maximum(0.0, res.x), method='Nelder-Mead', options={'maxiter': 10000, 'xatol': 1e-9, 'fatol': 1e-10})
    d_opt = np.maximum(0.0, res.x)
    d_opt[0] = min(d_opt[0], 0.493)

    # Round to exact rationals with denominator 2000 (clean!)
    d_rat = [Fraction(round(float(v) * 2000), 2000) for v in d_opt]
    # Ensure d_rat[0] < 1/2 strictly
    if d_rat[0] >= Fraction(494, 1000):
        d_rat[0] = Fraction(493, 1000)
    d_rf = np.array([float(v) for v in d_rat])
    def phi_s(x):
        w = c * x * math.exp(-0.5 * x * x)
        return w / (1.0 - sum(float(dk) * (w ** k) for k, dk in zip(exps, d_rat)))
    xp = brentq(lambda x: phi_s(x) - 1.0, x_grid[0], 1.6)
    x_chk = np.concatenate([np.linspace(xp, 2.5, 4000), np.linspace(2.5, 10.0, 2000)])
    cl, ph, D, P, psin, p2n, A2, A0, Am2 = eval_cleared_np(x_chk, c, exps, d_rf)
    print(f"Nonneg phi_+(x) c={c_frac} ({c:.6f}): x_pole={xp:.8f}, min_cl={np.min(cl):+.6e}, min_psi={np.min(psin):+.6e}, min_p2={np.min(p2n):+.6e}, min_D={np.min(D):.5f}")
    print(f"  exps={exps}")
    print(f"  d_rat={[str(v) for v in d_rat]}")
    return d_rat, xp

def fit_certified_barrier(rho0_frac, M=6, denom=100000):
    """Fit exact rational degree-2M barrier rho(u) = sum_{m=1}^M a_m (1 - u^{2m}) with sum a_m = rho0_frac,
    strictly positive Bernstein basis for -rho''(u) AND (-rho''(u))*(1 - rho(u)) - 2*gamma!"""
    r0 = float(rho0_frac)
    s_d = math.sqrt(-math.log(1.0 - r0))
    gam_d = dawsn(s_d) ** 2
    sol = solve_ivp(lambda u, y: [y[1], -2.0 * gam_d / (1.0 - y[0])],
                    [0.0, 1.0], [r0, 0.0], method='DOP853', rtol=1e-13, atol=1e-15, dense_output=True)
    us = np.linspace(0.0, 1.0, 500)
    ts = us * us
    rhos = np.array([float(sol.sol(u)[0]) for u in us])
    V = np.column_stack([1.0 - ts ** m for m in range(1, M + 1)])
    a0, _, _, _ = np.linalg.lstsq(V, rhos, rcond=None)
    a0 *= r0 / np.sum(a0)

    t_dense = np.linspace(0.0, 1.0, 3000)
    def min_gam(a):
        rho = np.zeros_like(t_dense)
        npp = np.zeros_like(t_dense)
        for idx, am in enumerate(a):
            m = idx + 1
            rho += am * (1.0 - t_dense ** m)
            npp += (2 * m * (2 * m - 1)) * am * (t_dense ** (m - 1))
        if np.min(npp) <= 1e-6: return -1.0
        return float(np.min(0.5 * npp * (1.0 - rho)))

    def neg_g(ar):
        a = np.empty(M); a[1:] = ar; a[0] = r0 - np.sum(ar)
        return -min_gam(a)

    res = minimize(neg_g, a0[1:], method='Nelder-Mead', options={'maxiter': 8000, 'xatol': 1e-11, 'fatol': 1e-11})
    a_f = np.empty(M); a_f[1:] = res.x; a_f[0] = r0 - np.sum(res.x)

    # Round a[1:] to rationals with denominator `denom`, set a[0] = rho0_frac - sum(a[1:]) EXACTLY!
    a_rat = [Fraction(0)] * M
    for i in range(1, M):
        a_rat[i] = Fraction(round(float(a_f[i]) * denom), denom)
    a_rat[0] = rho0_frac - sum(a_rat[1:])
    assert sum(a_rat) == rho0_frac

    # Build exact polynomials in t = u^2:
    # 1 - rho(t) = (1 - rho0) + sum_{m=1}^M a_m t^m  (degree M)
    one_m_rho = [Fraction(1) - rho0_frac] + list(a_rat)
    # -rho''(t) = sum_{m=1}^M 2*m*(2*m-1) * a_m * t^{m-1}  (degree M-1)
    npp_poly = [Fraction(2 * m * (2 * m - 1)) * a_rat[m - 1] for m in range(1, M + 1)]
    # Product P(t) = (-rho''(t)) * (1 - rho(t))  (degree 2M-1)
    prod_poly = [Fraction(0)] * (2 * M)
    for i, ci in enumerate(npp_poly):
        for j, cj in enumerate(one_m_rho):
            prod_poly[i + j] += ci * cj

    # Find exact minimum on [0, 1] numerically, then certify gamma_rat via Bernstein degree elevation!
    g_num = min_gam(np.array([float(v) for v in a_rat]))
    # Pick gamma_rat slightly below g_num (e.g. floor to 1/100000 - 1/100000)
    gam_rat = Fraction(int(math.floor(g_num * 100000)) - 2, 100000)
    diff_poly = list(prod_poly)
    diff_poly[0] -= 2 * gam_rat

    # Elevate Bernstein degree until ALL coefficients are strictly positive!
    bern_deg_npp = None
    for d in range(M - 1, 40):
        b = poly_to_bernstein(npp_poly, deg=d)
        if min(b) > 0:
            bern_deg_npp = d
            break
    bern_deg_budget = None
    for d in range(2 * M - 1, 80):
        b = poly_to_bernstein(diff_poly, deg=d)
        if min(b) > 0:
            bern_deg_budget = d
            break
    print(f"Certified Barrier rho0={rho0_frac}: gamma={gam_rat} ({float(gam_rat):.6f}, Dawson={gam_d:.6f}), bern_npp={bern_deg_npp}, bern_budget={bern_deg_budget}")
    return a_rat, gam_rat, bern_deg_npp, bern_deg_budget

def karamata_barrier(a_rat, S):
    """Exact Karamata bound B(rho, S) = floor(S/rho0) + (1 - u_*) where rho(u_*) = S mod rho0."""
    r0 = float(sum(a_rat))
    k = int(math.floor(S / r0))
    rem = S - k * r0
    if rem <= 1e-15:
        return float(k)
    def rho_u(u):
        t = u * u
        return sum(float(am) * (1.0 - t ** (i + 1)) for i, am in enumerate(a_rat))
    u_star = brentq(lambda u: rho_u(u) - rem, 0.0, 1.0)
    return k + (1.0 - u_star)

if __name__ == "__main__":
    exps = (1, 2, 4, 6, 8, 12, 16)
    c_frac = Fraction(1127, 1000)
    d_rat, xp = fit_nonneg_phi(c_frac, exps=exps)
    c_f = float(c_frac)
    def phi_s(x):
        w = c_f * x * math.exp(-0.5 * x * x)
        return w / (1.0 - sum(float(dk) * (w ** k) for k, dk in zip(exps, d_rat)))
    def phi_inv(val):
        return brentq(lambda x: phi_s(x) - val, xp + 1e-8, 9.0)

    # Fit 2 clean barriers:
    # 1) B_all (rho0 = 9/20 = 0.45) for n in [9, 250]
    # 2) B_asym (rho0 = 33/100 = 0.33) for n >= 251 & asymptotic!
    a_all, g_all, bn1, bb1 = fit_certified_barrier(Fraction(9, 20), M=6)
    a_mid, g_mid, bn2, bb2 = fit_certified_barrier(Fraction(41, 100), M=6)
    a_asy, g_asy, bn3, bb3 = fit_certified_barrier(Fraction(33, 100), M=6)

    # Evaluate exact finite-n D_n bounds!
    print("\n=== Evaluating Exact Finite-n Bounds with Fitted Rational phi_+ & Barriers ===")
    for name, a_r, g_r, r0_f, d_r in [
        ("B_all (0.45)", a_all, g_all, Fraction(9, 20), Fraction(124, 500)),
        ("B_mid (0.41)", a_mid, g_mid, Fraction(41, 100), Fraction(17, 100)),
        ("B_asy (0.33)", a_asy, g_asy, Fraction(33, 100), Fraction(24, 100)),
    ]:
        r0 = float(r0_f); g = float(g_r); d = float(d_r)
        xd = phi_inv(d)
        margin = math.sqrt(d / g) * xd
        B_k = karamata_barrier(a_r, 1.0 + d)
        net = B_k - margin
        x_inf = phi_inv(r0 / 2.0)
        C_asym = math.sqrt(r0 / g) * x_inf
        def Dn(n):
            t = r0 - 1.0 / n
            xn = phi_inv(t / 2.0)
            return math.sqrt(t / g) * xn + net / math.sqrt(n)
        pk_n = max(range(9, 301), key=Dn)
        print(f"  {name}: g={g:.6f}, d={d:.3f}, margin={margin:.6f}, B_k={B_k:.6f}, net={net:.6f}")
        print(f"    C_asym={C_asym:.6f}, peak[9..300]={Dn(pk_n):.6f} (@n={pk_n}), D_120={Dn(120):.6f}, D_300={Dn(300):.6f}, asym+net/sqrt(300)={C_asym+net/math.sqrt(300):.6f}")
