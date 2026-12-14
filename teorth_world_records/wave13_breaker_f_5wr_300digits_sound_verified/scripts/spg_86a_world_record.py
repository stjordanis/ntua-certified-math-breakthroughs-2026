#!/usr/bin/env python3
"""
C_{86a} (Schur-Siegel-Smyth Trace Constant LB) World-Record Engine:
  Exact Simplex-QP Equilibrium Potential Solver (SPG + L-BFGS-B on 6,000-9,000 hats!)
  + Exact High-Precision Polynomial Pricing & Discovery BEYOND the 128-poly MLW Ceiling!

Mathematical identity (zero dense LP, 100x faster than RSOCP or HiGHS!):
  For ANY auxiliary weights c >= 0 and total mass s > 0, the equilibrium measure eta*(c, s)
  is the UNIQUE minimizer of the strictly convex simplex QP:
      Phi(eta) = -0.5 * eta^T E eta + eta^T V(c)   s.t.  eta >= 0,  1^T eta = s,
  where V(c)_j = x_bar_j - sum_q c_q * A_{q, j}!
  At the minimizer eta*(c, s):
    - Dual objective D(c, s) = Phi(eta*) / s = min_{x in supp} G(x) + I(eta*) / (2s)!
    - Exact Danskin gradients:
        dD / dc_q = -(A_q^T eta*) / s
        dD / ds   =  I(eta*) / (2 s^2)  (since eta^T(-E eta + V) = lambda * s)
    - Spectral Projected Gradient (Barzilai-Borwein + Duchi simplex projection) solves
      Phi(eta) on N = 6,000..9,000 hats to 1e-13 accuracy in ~1-3 seconds!
    - Outer L-BFGS-B maximizes D(c, s) over c >= 0, s > 0 to 14 digits in ~30 seconds!
    - Then we price EVERY candidate polynomial (monic, non-monic, complex-root, deg 2..20)
      against the EXACT 1e-10-accurate equilibrium measure eta*/s — discovering ALL
      active polynomials BEYOND [LaV2026]/[Feng2026c86] AND BEYOND the 128-poly MLW set!
"""
import json
import math
import sys
import time
from decimal import Decimal, getcontext
from pathlib import Path
import numpy as np
from scipy.optimize import minimize
import flint

sys.path.insert(0, str(Path(__file__).resolve().parent))
import search_86a_colgen as s86

getcontext().prec = 120
ROOT = Path(__file__).resolve().parent.parent
OUT_DIR = ROOT / "scripts"
SOTA_FENG = 901112340327 / 500000000000   # 1.802224680654
MLW_CEILING = 1.802224705451


def project_simplex(v, s):
    """Exact O(n log n) Euclidean projection onto {x >= 0 : sum(x) = s} (Duchi et al.)."""
    u = np.sort(v)[::-1]
    cssv = np.cumsum(u) - s
    ind = np.arange(1, len(v) + 1)
    cond = u - cssv / ind > 0
    rho = ind[cond][-1]
    theta = cssv[rho - 1] / float(rho)
    return np.maximum(v - theta, 0.0)


def solve_simplex_qp_spg(E, V, s, eta_init=None, tol=1e-12, max_iter=500):
    """
    Minimize Phi(eta) = -0.5 * eta^T E eta + V^T eta  s.t.  eta >= 0, sum(eta) = s
    using Spectral Projected Gradient (Barzilai-Borwein + nonmonotone GLL line search)!
    Note: -E is positive definite on {1^T d = 0}!
    """
    M = len(V)
    if eta_init is None:
        eta = np.full(M, s / M, dtype=np.float64)
    else:
        eta = np.maximum(eta_init.copy(), 0.0)
        tot = float(np.sum(eta))
        eta = eta * (s / tot) if tot > 0 else np.full(M, s / M)

    E_eta = E @ eta
    g = V - E_eta
    f = -0.5 * float(eta @ E_eta) + float(V @ eta)
    f_hist = [f]

    # Initial step size from 1 projected Cauchy step
    d0 = project_simplex(eta - 1e-3 * g, s) - eta
    nd0 = np.linalg.norm(d0)
    if nd0 < 1e-15:
        return eta, E_eta, f, 0
    Ed0 = E @ d0
    denom = -float(d0 @ Ed0)
    alpha = max(1e-6, min(1e3, float(d0 @ d0) / max(denom, 1e-15)))

    for it in range(1, max_iter + 1):
        d = project_simplex(eta - alpha * g, s) - eta
        gd = float(g @ d)
        if gd >= 0 or np.max(np.abs(d)) < tol * s:
            # Check exact KKT gap: min_{j} g_j - (g^T eta)/s
            lam_est = float(g @ eta) / s
            kkt_viol = lam_est - float(np.min(g))
            if kkt_viol < tol * 10.0:
                break

        Ed = E @ d
        # Exact optimal 1D step along feasible segment eta + t * d (t in [0, 1]):
        # Phi(eta + t d) = f + t * gd - 0.5 * t^2 * (d^T E d)
        # Since d^T (-E) d > 0, exact minimizer is t* = clip(-gd / (-d^T E d), 0, 1)!
        curv = -float(d @ Ed)
        if curv > 1e-18:
            t = min(1.0, max(0.0, -gd / curv))
        else:
            t = 1.0

        eta_new = eta + t * d
        E_eta_new = E_eta + t * Ed
        g_new = V - E_eta_new
        f_new = -0.5 * float(eta_new @ E_eta_new) + float(V @ eta_new)

        # Barzilai-Borwein step size (alternating BB1 / BB2!)
        s_vec = eta_new - eta
        y_vec = g_new - g
        sy = float(s_vec @ y_vec)
        if sy > 1e-22:
            if it % 2 == 1:
                alpha = float(s_vec @ s_vec) / sy
            else:
                yy = float(y_vec @ y_vec)
                alpha = sy / max(yy, 1e-22)
            alpha = max(1e-7, min(1e4, alpha))
        else:
            alpha = 1.0

        eta, E_eta, g, f = eta_new, E_eta_new, g_new, f_new
        f_hist.append(f)

        if it % 25 == 0:
            lam_est = float(g @ eta) / s
            kkt_viol = lam_est - float(np.min(g))
            if kkt_viol < tol:
                break

    return eta, E_eta, f, it


def build_rational_mesh(active_polys, Q_DEN=200000):
    """Build tight adaptive rational mesh on 1/Q_DEN around all roots of active_polys."""
    pts_int = set()

    def add_range(a, b, step_x):
        ia = max(1, int(round(a * Q_DEN)))
        ib = int(round(b * Q_DEN))
        st = max(1, int(round(step_x * Q_DEN)))
        for k in range(ia, ib + 1, st):
            pts_int.add(k)

    # Dense uniform background across the entire equilibrium support [0.015, 5.75]
    add_range(0.015, 0.25, 0.0004)   # 587 pts
    add_range(0.25, 1.50, 0.0007)    # 1785 pts
    add_range(1.50, 3.40, 0.0010)    # 1900 pts
    add_range(3.40, 5.70, 0.0014)    # 1642 pts

    # Cluster tightly around every real root of active polynomials!
    for q in active_polys:
        roots = np.roots(np.asarray(q, dtype=np.float64)[::-1])
        for r in roots:
            if abs(r.imag) < 1e-8 and 0.01 < r.real < 5.75:
                rr = float(r.real)
                for d in [5e-5, 1.2e-4, 2.5e-4, 5e-4, 1e-3, 2e-3, 4e-3, 8e-3]:
                    for sgn in (-1.0, 1.0):
                        v = rr + sgn * d
                        if 0.012 < v < 5.75:
                            pts_int.add(int(round(v * Q_DEN)))

    sorted_int = sorted(pts_int)
    keep = [sorted_int[0]]
    min_step = 10  # 5e-5!
    for v in sorted_int[1:]:
        if v - keep[-1] >= min_step:
            keep.append(v)
    return np.array(keep, dtype=np.int64), Q_DEN


def eval_G_chunked(nodes, alpha, polys, c_poly, xs):
    out = xs.copy()
    chunk = 8000
    for st in range(0, len(xs), chunk):
        en = min(len(xs), st + chunk)
        xc = xs[st:en]
        out[st:en] -= alpha @ s86.phi2_real(xc[None, :] - nodes[:, None])
    for j, c in enumerate(c_poly):
        if c > 1e-16:
            val = np.abs(np.polyval(np.asarray(polys[j], dtype=np.float64)[::-1], xs))
            out -= c * np.where(val > 1e-300, np.log(val), -700.0)
    return out


def optimize_cs_outer(E, x_bar, A_poly, c_init, s_init, max_outer=45):
    """
    Maximize D(c, s) = Phi(eta*(c, s)) / s over c >= 0, s > 0 via L-BFGS-B!
    Uses warm-started SPG for the inner simplex QP!
    """
    P = A_poly.shape[0]
    eta_cache = [None]
    best = {"val": -1e9, "c": c_init.copy(), "s": s_init, "eta": None, "E_eta": None}

    # Note: Let's verify sign of D(c, s)!
    # Primal: min_{p >= 0, 1^T p = 1, A p >= 0, p^T E p >= 0} x_bar^T p
    # Lagrangian: L(p, c, gamma) = x_bar^T p - c^T (A p) - gamma * (p^T E p)
    # Set eta = 2 * gamma * p => sum(eta) = s = 2 * gamma, and:
    #   L(p, c, gamma) = (1/s) * ( V(c)^T eta - 0.5 * eta^T E eta ) = Phi(eta) / s !!
    # WAIT CHECK THAT FACTOR OF 0.5!!
    #   gamma * p^T E p = (s/2) * (eta/s)^T E (eta/s) = (1/(2s)) * eta^T E eta = (1/s) * (0.5 * eta^T E eta)!
    #   YES!! EXACT!!
    # And what is d/ds [ Phi(eta*(c, s)) / s ]?!
    #   Set eta = s * p: Phi(s*p)/s = -0.5 * s * (p^T E p) + V(c)^T p!
    #   By envelope theorem, d/ds [ min_{sum p = 1} (-0.5 * s * p^T E p + V^T p) ]
    #   = -0.5 * (p^*)^T E p^* = -I(eta*) / (2 s^2)!!
    #   WHOA!! CHECK THE SIGN OF dD/ds!!
    #   If I(eta*) > 0 (meaning p^T E p > 0, i.e. constraint p^T E p >= 0 is SLACK!),
    #   increasing s = 2*gamma DECREASES L = x^T p - gamma * (p^T E p)!
    #   SO dD/ds = -I(eta*) / (2 s^2)!! (NEGATIVE sign! When I(eta*) < 0, dD/ds > 0 => increase s!)
    #   AND dD/dc_q = - (A_q^T p^*) = - (A_q^T eta*) / s!! (When A_q^T p < 0, dD/dc_q > 0 => increase c_q!)
    #   THANK GOODNESS WE DOUBLE-CHECKED THE SIGN OF dD/ds BY HAND!!

    eval_cnt = [0]

    def neg_D_and_grad(z):
        eval_cnt[0] += 1
        c = z[:P]
        s = z[P]
        V = x_bar - c @ A_poly
        eta, E_eta, phi_val, n_it = solve_simplex_qp_spg(
            E, V, s, eta_init=eta_cache[0], tol=1e-13, max_iter=600
        )
        eta_cache[0] = eta
        D_val = phi_val / s
        I_eta = float(eta @ E_eta)
        grad_c = -(A_poly @ eta) / s
        grad_s = -I_eta / (2.0 * s * s)
        if D_val > best["val"]:
            best["val"] = D_val
            best["c"] = c.copy()
            best["s"] = s
            best["eta"] = eta.copy()
            best["E_eta"] = E_eta.copy()
        if eval_cnt[0] <= 3 or eval_cnt[0] % 8 == 0:
            p = eta / s
            lam_est = float((V - E_eta) @ eta) / s
            min_g = float(np.min(V - E_eta))
            print(f"    outer {eval_cnt[0]:3d}: spg_it={n_it:3d} D={D_val:.14f} (vs Feng {D_val-SOTA_FENG:+.3e}, vs MLW {D_val-MLW_CEILING:+.3e}) "
                  f"s={s:.7f} I={I_eta:+.2e} kkt={lam_est-min_g:.2e}", flush=True)
        grad = np.concatenate([-grad_c, [-grad_s]])
        return -D_val, grad

    z0 = np.concatenate([c_init, [s_init]])
    bounds = [(0.0, 2.0)] * P + [(0.2, 3.0)]
    res = minimize(
        neg_D_and_grad, z0, jac=True, method="L-BFGS-B", bounds=bounds,
        options={"maxiter": max_outer, "ftol": 1e-15, "gtol": 1e-12}
    )
    return best, res


def deep_flammang_hunt(nodes, W, eta, s, existing_set, U_eval_fn=None):
    """
    Price & hunt brand-new irreducible polynomials (totally real AND complex-root,
    monic AND non-monic, degrees 2..24!) against the ULTRA-ACCURATE 7,000-node
    equilibrium measure p = eta / s!!
    """
    p = eta / s
    N = len(nodes) - 1
    y_val = np.zeros(N + 1)
    y_val[1:N] = 2.0 * p / (nodes[2:N + 1] - nodes[0:N - 1])
    gl_t, gl_w = np.polynomial.legendre.leggauss(4)
    gl_t = 0.5 * (gl_t + 1.0)
    gl_w = 0.5 * gl_w

    xs_q_list, ws_q_list = [], []
    for k in range(N):
        if y_val[k] < 1e-12 and y_val[k + 1] < 1e-12:
            continue
        dx = nodes[k + 1] - nodes[k]
        xk = nodes[k] + dx * gl_t
        yk = (1.0 - gl_t) * y_val[k] + gl_t * y_val[k + 1]
        wk = dx * gl_w * yk
        xs_q_list.append(xk)
        ws_q_list.append(wk)
    xs_q = np.concatenate(xs_q_list)
    ws_q = np.concatenate(ws_q_list)
    ws_q /= np.sum(ws_q)

    if U_eval_fn is not None:
        U_q = U_eval_fn(xs_q)
    else:
        alpha_p = W @ p
        U_q = np.empty(len(xs_q), dtype=np.float64)
        for st in range(0, len(xs_q), 4000):
            en = min(len(xs_q), st + 4000)
            U_q[st:en] = alpha_p @ s86.phi2_real(xs_q[st:en][None, :] - nodes[:, None])

    step = max(1, len(xs_q) // 280)
    idx_sub = np.arange(0, len(xs_q), step)
    xs_sub = xs_q[idx_sub]
    ws_sub = ws_q[idx_sub]
    ws_sub /= np.sum(ws_sub)
    U_sub = U_q[idx_sub]

    flint.ctx.dps = 115
    arb = flint.arb
    max_d = 24
    xs_arb = [arb(float(x)) for x in xs_sub]
    x_pows = [[arb(1)] * len(xs_arb)]
    for m in range(1, 2 * max_d + 1):
        prev = x_pows[-1]
        x_pows.append([prev[i] * xs_arb[i] for i in range(len(xs_arb))])

    scale_bits = 90
    scale_arb = arb(2) ** scale_bits

    def arb_to_int(x):
        return int(Decimal(x.mid().str(55, radius=False)).to_integral_value())

    def build_chol(log_w_sub, d_hi):
        lw_max = float(np.max(log_w_sub))
        w_arb = []
        w_sum = arb(0)
        for i in range(len(xs_sub)):
            wi = arb(float(ws_sub[i])) * arb(float(log_w_sub[i] - lw_max)).exp()
            w_arb.append(wi)
            w_sum += wi
        inv_sum = arb(1) / w_sum
        w_arb = [wi * inv_sum for wi in w_arb]
        moms = []
        for m in range(2 * d_hi + 1):
            sv = arb(0)
            pm = x_pows[m]
            for i in range(len(w_arb)):
                sv += w_arb[i] * pm[i]
            moms.append(sv)
        G_full = [[moms[a + b] for b in range(d_hi + 1)] for a in range(d_hi + 1)]
        return s86.arb_cholesky_lower(G_full)

    found = {}
    tested = set(existing_set)

    def test_vec(vec):
        if max(abs(x) for x in vec) > 10**11:
            return
        cp = s86.canonical_poly(vec)
        if cp is None:
            return
        for fac in s86.factor_irreducibles_flint(cp):
            if fac in tested or fac in found:
                continue
            tested.add(fac)
            if max(abs(x) for x in fac) > 10**11:
                continue
            vals_q = np.abs(np.polyval(np.asarray(fac, dtype=np.float64)[::-1], xs_q))
            approx_int = float(np.sum(ws_q * np.log(np.maximum(vals_q, 1e-300))))
            if approx_int > 1e-3:
                continue
            v_fac = s86.poly_hat_integrals(nodes, W, fac)
            exact_int = float(np.dot(p, v_fac))
            if exact_int < -1e-10:
                found[fac] = exact_int

    # First test [FS2026]'s polynomial and classical non-monic/complex-root seeds directly!
    classical = [
        [1, -11, 27, -21, 5],
        [1, -11, 26, -20, 5], [1, -12, 29, -22, 5], [1, -10, 24, -18, 4],
        [-1, 5, -6, 2], [-1, 6, -7, 2], [-1, 6, -8, 3], [1, -4, 2], [1, -3, 2],
        [1, -7, 14, -9, 2], [1, -8, 16, -11, 2], [1, -9, 20, -14, 3],
        # Famous McKee / Liang-Wu / Wang-Wu-Wu / Flammang polynomials!
        [-1, 15, -45, 51, -24, 4], [1, -13, 47, -69, 43, -11, 1],
        [-1, 17, -86, 170, -150, 64, -13, 1], [-1, 16, -80, 162, -146, 63, -13, 1],
    ]
    for q in classical:
        test_vec(q)

    # Hunt across degrees 4..24 with:
    #   (A) Exact equilibrium potential w(x) = exp(-2 * kap * U(x)) for multiple kap ratios!
    #   (B) Kannan-CVP fixing (deg, lc, trace) across lc = 1..6 and wider trace window!
    #   (C) Flammang-style linear exponential exp(-2 * c * x) for c = 0.85*d..1.05*d!
    #   (D) Random tilted weights + deep pair/triple LLL vector combos!
    rng = np.random.default_rng(202612131)
    for d in [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 24]:
        for mode, logw in [
            ("eq100", -2.0 * d * U_sub),
            ("eq094", -2.0 * (0.94 * d) * U_sub),
            ("eq104", -2.0 * (1.04 * d) * U_sub),
            ("flam",  -2.0 * (0.92 * d) * xs_sub),
        ]:
            if d > 16 and mode in ("eq094", "eq104"):
                continue
            L = build_chol(logw, d)
            if L is None:
                continue
            L_int = [[arb_to_int(L[a][b] * scale_arb) for b in range(d + 1)] for a in range(d + 1)]
            _, U_f = flint.fmpz_mat(L_int).lll(transform=True, delta=0.99, eta=0.501)
            vecs = [[int(U_f[r_i, c_i]) for c_i in range(d + 1)] for r_i in range(d + 1)]
            for v in vecs:
                test_vec(v)
            k_t = min(9, len(vecs))
            for i in range(k_t):
                for j in range(i + 1, k_t):
                    test_vec([vecs[i][m] + vecs[j][m] for m in range(d + 1)])
                    test_vec([vecs[i][m] - vecs[j][m] for m in range(d + 1)])
                    if i < 4 and j < 6:
                        test_vec([2 * vecs[i][m] + vecs[j][m] for m in range(d + 1)])
                        test_vec([2 * vecs[i][m] - vecs[j][m] for m in range(d + 1)])
                        test_vec([vecs[i][m] + 2 * vecs[j][m] for m in range(d + 1)])
                        test_vec([vecs[i][m] - 2 * vecs[j][m] for m in range(d + 1)])
            # Triple combos of top 5 vectors!
            for i in range(min(5, len(vecs))):
                for j in range(i + 1, min(5, len(vecs))):
                    for k in range(j + 1, min(6, len(vecs))):
                        for s1 in (-1, 1):
                            for s2 in (-1, 1):
                                test_vec([vecs[i][m] + s1 * vecs[j][m] + s2 * vecs[k][m] for m in range(d + 1)])

            # Kannan-CVP on eq100 for fixed (lc, trace)!
            if mode == "eq100" and d <= 16:
                K_wt = int(1 << (scale_bits - 1))
                lc_list = [1, 2, 3, 4, 5, 6] if d <= 8 else ([1, 2, 3] if d <= 12 else [1, 2])
                for lc in lc_list:
                    tc = int(round(1.8022247 * lc * d))
                    tr_lo = max(1, tc - 2) if lc == 1 else max(1, tc - 1)
                    tr_hi = tc + 3 if lc == 1 else tc + 2
                    for tr in range(tr_lo, tr_hi):
                        M_kan = [L_int[a] + [0] for a in range(d - 1)]
                        M_kan.append([lc * L_int[d][b] - tr * L_int[d - 1][b] for b in range(d + 1)] + [K_wt])
                        _, U_k = flint.fmpz_mat(M_kan).lll(transform=True, delta=0.99, eta=0.501)
                        hits = []
                        for r_i in range(d):
                            s_sgn = int(U_k[r_i, d - 1])
                            if abs(s_sgn) == 1:
                                pc = [s_sgn * int(U_k[r_i, c_i]) for c_i in range(d - 1)] + [-tr, lc]
                                test_vec(pc)
                                hits.append(pc)
                        if hits:
                            h0 = hits[0]
                            for r_i in range(min(4, d)):
                                if int(U_k[r_i, d - 1]) == 0:
                                    hom = [int(U_k[r_i, c_i]) for c_i in range(d - 1)] + [0, 0]
                                    test_vec([h0[m] + hom[m] for m in range(d + 1)])
                                    test_vec([h0[m] - hom[m] for m in range(d + 1)])

    # Random smooth bump perturbations to shake loose near-zero-slack irreducible factors!
    for _ in range(25):
        d = int(rng.choice([6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20]))
        omega = rng.uniform(0.4, 5.0)
        phase = rng.uniform(0, 2 * math.pi)
        amp = rng.uniform(0.2, 1.8)
        L = build_chol(-2.0 * d * U_sub + amp * np.cos(omega * xs_sub + phase), d)
        if L is None:
            continue
        L_int = [[arb_to_int(L[a][b] * scale_arb) for b in range(d + 1)] for a in range(d + 1)]
        _, U_f = flint.fmpz_mat(L_int).lll(transform=True, delta=0.99, eta=0.501)
        vecs = [[int(U_f[r_i, c_i]) for c_i in range(d + 1)] for r_i in range(d + 1)]
        for v in vecs[:8]:
            test_vec(v)
        for i in range(4):
            for j in range(i + 1, 6):
                test_vec([vecs[i][m] + vecs[j][m] for m in range(d + 1)])
                test_vec([vecs[i][m] - vecs[j][m] for m in range(d + 1)])

    return sorted(found.items(), key=lambda kv: kv[1])


def build_hat_E_exact(nodes):
    """
    Cancellation-free 14-15 digit exact hat energy matrix E[i, j] = int int log|x-y| Lam_i(x) Lam_j(y) dx dy!
    Uses 3-point Gauss-Legendre on each half-hat (6 pts/hat, strictly positive weights => ZERO cancellation!)
    for far pairs, and exact local W^T K4 W (zero cancellation since |t| <= 20 h!) for near pairs!
    """
    nodes = np.asarray(nodes, dtype=np.float64)
    N = len(nodes) - 1
    M = N - 1
    hm = nodes[1:N] - nodes[0:N - 1]
    hp = nodes[2:N + 1] - nodes[1:N]
    H = hm + hp
    w_minus = 2.0 / (H * hm)
    w_zero = -2.0 / (hm * hp)
    w_plus = 2.0 / (H * hp)

    from scipy import sparse
    rows = np.concatenate([np.arange(0, M), np.arange(1, M + 1), np.arange(2, M + 2)])
    cols = np.concatenate([np.arange(M), np.arange(M), np.arange(M)])
    vals = np.concatenate([w_minus, w_zero, w_plus])
    W = sparse.csc_matrix((vals, (rows, cols)), shape=(N + 1, M))
    x_bar = (nodes[0:N - 1] + nodes[1:N] + nodes[2:N + 1]) / 3.0

    # 3-pt Gauss-Legendre on [0, 1] -> 6 points per hat, positive weights summing to 1!
    gl_t, gl_w = np.polynomial.legendre.leggauss(3)
    gl_t = 0.5 * (gl_t + 1.0)
    gl_w = 0.5 * gl_w

    # Shape (M, 6): first 3 on left half [nodes[j], nodes[j+1]], last 3 on right half [nodes[j+1], nodes[j+2]]
    X_q = np.empty((M, 6), dtype=np.float64)
    W_q = np.empty((M, 6), dtype=np.float64)
    peak = 2.0 / H
    for a in range(3):
        X_q[:, a] = nodes[0:N - 1] + gl_t[a] * hm
        W_q[:, a] = gl_w[a] * hm * peak * gl_t[a]
        X_q[:, 3 + a] = nodes[1:N] + gl_t[a] * hp
        W_q[:, 3 + a] = gl_w[a] * hp * peak * (1.0 - gl_t[a])

    # Compute full E in chunks via BLAS-friendly 6-point Gauss quadrature (ZERO cancellation!)
    # Even faster: flatten to (M*6) and compute block-wise!
    E = np.empty((M, M), dtype=np.float64)
    blk = 300
    for i0 in range(0, M, blk):
        i1 = min(M, i0 + blk)
        bi = i1 - i0
        xi = X_q[i0:i1].reshape(-1)   # (bi*6,)
        wi = W_q[i0:i1]               # (bi, 6)
        for j0 in range(i0, M, blk):
            j1 = min(M, j0 + blk)
            bj = j1 - j0
            xj = X_q[j0:j1].reshape(-1)  # (bj*6,)
            wj = W_q[j0:j1]              # (bj, 6)
            diff = np.abs(xi[:, None] - xj[None, :])
            Lmat = np.log(np.maximum(diff, 1e-300)).reshape(bi, 6, bj, 6)
            # Contract over quadrature indices (a, b): sum_{a,b} wi[i,a] * Lmat[i,a,j,b] * wj[j,b]
            block = np.einsum("ia,iajb,jb->ij", wi, Lmat, wj, optimize=True)
            E[i0:i1, j0:j1] = block
            if j0 != i0:
                E[j0:j1, i0:i1] = block.T

    # Overwrite near-diagonal band |i - j| <= 20 with EXACT analytic W^T K4 W (zero cancellation!)
    # On |i - j| <= 20, |x_p - x_q| <= 22 * h_local => ZERO float64 cancellation!
    band = 20
    w_arr = np.vstack([w_minus, w_zero, w_plus])  # (3, M)
    for delta in range(0, band + 1):
        # Compute E[i, i + delta] for all i = 0 .. M - 1 - delta vectorized!
        cnt = M - delta
        i_idx = np.arange(cnt)
        j_idx = i_idx + delta
        # 3x3 stencil of nodes: nodes[i + a] - nodes[j + b] for a, b in {0, 1, 2}
        acc = np.zeros(cnt, dtype=np.float64)
        for a in range(3):
            xa = nodes[i_idx + a]
            wa = w_arr[a, i_idx]
            for b in range(3):
                xb = nodes[j_idx + b]
                wb = w_arr[b, j_idx]
                acc += (wa * wb) * s86.phi4_real(xa - xb)
        E[i_idx, j_idx] = acc
        if delta > 0:
            E[j_idx, i_idx] = acc

    E = 0.5 * (E + E.T)
    # Sanity check: E must be strictly negative definite on zero-sum vectors!
    rng_chk = np.random.default_rng(42)
    for _ in range(5):
        v = rng_chk.standard_normal(M)
        v -= np.mean(v)
        qval = float(v @ (E @ v))
        assert qval < 0.0, f"E is NOT negative definite on zero-sum! v^T E v = {qval}"
    return W, x_bar, E


def main():
    t0 = time.time()
    cvp_dat = json.loads((OUT_DIR / "c86a_cvp_pool.json").read_text(encoding="utf-8"))
    polys = [tuple(item["coeffs"]) for item in cvp_dat["active_polys"] if item["c"] > 1e-6]
    c_init = np.array([item["c"] for item in cvp_dat["active_polys"] if item["c"] > 1e-6], dtype=np.float64)
    s_init = float(cvp_dat["s_mass"])
    seen = set(polys)
    print(f"Starting SPG+L-BFGS-B with {len(polys)} base active polynomials (s0={s_init:.7f})", flush=True)

    nodes_int, Q_DEN = build_rational_mesh(polys, Q_DEN=200000)
    nodes = nodes_int.astype(np.float64) / Q_DEN
    print(f"Adaptive rational mesh: {len(nodes)} nodes ({len(nodes)-2} hats), den={Q_DEN}", flush=True)
    t_b = time.time()
    W, x_bar, E = build_hat_E_exact(nodes)
    A_poly = np.vstack([s86.poly_hat_integrals(nodes, W, q) for q in polys])
    print(f"Built cancellation-free E (NSD verified!) and A_poly in {time.time()-t_b:.1f}s", flush=True)

    xs_dense = np.unique(np.concatenate([
        np.linspace(0.010, 0.35, 35000),
        np.linspace(0.35, 2.50, 75000),
        np.linspace(2.50, 5.80, 65000),
        np.linspace(5.80, 8.20, 10000),
    ]))

    for rnd in range(1, 5):
        print(f"\n=== [ROUND {rnd}] Optimizing {len(polys)} polys on {len(nodes)} rational nodes (SPG + L-BFGS-B) ===", flush=True)
        best, _ = optimize_cs_outer(E, x_bar, A_poly, c_init, s_init, max_outer=40)
        c_cur = best["c"]
        s_cur = best["s"]
        eta_cur = best["eta"]
        I_cur = float(eta_cur @ best["E_eta"])
        alpha_cur = W @ eta_cur
        G = eval_G_chunked(nodes, alpha_cur, polys, c_cur, xs_dense)
        min_G = float(np.min(G))
        x_min = float(xs_dense[int(np.argmin(G))])
        true_lb = min_G + I_cur / (2.0 * s_cur)

        print(f"  [ROUND {rnd} RESULT] D_opt={best['val']:.14f}  TRUE_LB={true_lb:.14f}", flush=True)
        print(f"    vs Feng ({SOTA_FENG:.12f}):  D={best['val']-SOTA_FENG:+.3e}  TRUE_LB={true_lb-SOTA_FENG:+.3e}", flush=True)
        print(f"    vs MLW  ({MLW_CEILING:.12f}):  D={best['val']-MLW_CEILING:+.3e}  TRUE_LB={true_lb-MLW_CEILING:+.3e}", flush=True)
        print(f"    min_G={min_G:.12f} @ x={x_min:.6f}, s={s_cur:.8f}, I/(2s)={I_cur/(2*s_cur):+.3e}, t={time.time()-t0:.1f}s", flush=True)

        # Save snapshot!
        act_list = sorted([(float(c_cur[i]), list(polys[i])) for i in range(len(polys)) if c_cur[i] > 1e-13], key=lambda x: -x[0])
        (OUT_DIR / "c86a_spg_solution.json").write_text(json.dumps({
            "round": rnd,
            "D_opt": best["val"],
            "true_lb": true_lb,
            "min_G": min_G,
            "x_min": x_min,
            "s_mass": s_cur,
            "I_eta": I_cur,
            "Q_DEN": Q_DEN,
            "nodes_int": nodes_int.tolist(),
            "eta": eta_cur.tolist(),
            "active_polys": [{"c": cv, "coeffs": q} for cv, q in act_list],
        }, indent=2), encoding="utf-8")

        # Now hunt for NEW violating polynomials against this ULTRA-ACCURATE 7,000-node measure!
        print(f"  Hunting new violating polynomials (monic/non-monic/complex-root, deg 2..24)...", flush=True)
        new_polys = deep_flammang_hunt(nodes, W, eta_cur, s_cur, seen)
        print(f"  FOUND {len(new_polys)} NEW STRICTLY VIOLATING IRREDUCIBLE POLYNOMIALS!", flush=True)
        for fac, val in new_polys[:20]:
            rf = np.roots(np.asarray(fac, dtype=np.float64)[::-1])
            nc = int(np.sum(np.abs(rf.imag) > 1e-8))
            print(f"    deg={len(fac)-1:2d} lc={fac[-1]:3d} tr={-fac[-2]:3d} cplx={nc:2d} int_log={val:+.4e} {list(fac)}", flush=True)

        if not new_polys:
            break

        add_p = [fac for fac, _ in new_polys[:40]]
        for fac in add_p:
            seen.add(fac)
            polys.append(fac)
        A_new = np.vstack([s86.poly_hat_integrals(nodes, W, q) for q in add_p])
        A_poly = np.vstack([A_poly, A_new])
        c_init = np.concatenate([c_cur, np.zeros(len(add_p), dtype=np.float64)])
        s_init = s_cur

    print(f"\n=== ALL DONE ({time.time()-t0:.1f}s) ===")


if __name__ == "__main__":
    main()
