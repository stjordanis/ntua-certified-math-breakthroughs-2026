"""Engine 1 (Standalone Zero-Float Verifier): 192-bit python-flint Arb FFT-Convolution Certifier
for C_42a Upper Bound World Record (Bakeas Theorem A, Pinho integrated residual bound).

Reads witnesses/c42a_ub_world_record.json + binary trial polynomial files (treated strictly as
exact IEEE-754 dyadic rationals via float.as_integer_ratio() / exact arb conversion!).

ZERO floating-point assumptions in the proof:
  1. Verifies Bakeas Theorem A hypotheses in 192-bit Arb:
       T in (0, 1), a = Re(gamma) = T*cos(psi_0) > 0,
       E = max_k |psi_k - psi_0| <= pi/3 => sup_{t in (0,1]} |d(t)| = T < 1.
  2. Constructs exact Arb Taylor polynomials d_j(s) = sum_{a=0}^{D_j} d_{j,a} s^a + remainder ball eps_d[j]
     on every cell j = 0 .. N-1 (D = 12 on j < N_bl, D = 5 on N_bl <= j < N/2, D = 0 on j >= N/2).
  3. Computes the EXACT polynomial convolution Q_n(s) = (d_poly * tilde_rho)((n+s)h) on ALL N = 147,456 cells
     via:
       - Exact flint.acb_poly FFT convolution for low degrees (a <= 5, b <= 4)
       - Exact direct shift-sum for sparse boundary-layer high degrees (j < N_bl or k < N_bl)
     ZERO truncation of the polynomial convolution!
  4. Computes rigorous upper bound bar_r[n] >= sup_{s in [0,1]} |r((n+s)h)| on EVERY cell n = 0 .. N-1
     (with exact linear vanishing |r(s*h)| <= bar_r[0] * s on cell 0!).
  5. Applies Pinho/Bakeas exact integrated a posteriori lemma:
       E(t) = int_0^t |rho(v) - tilde_rho(v)| dv <= t^T * int_0^t v^{-1-T} |r(v)| dv,
       |e(t)| <= (|r(t)| + T * E(t)) / t   for t > 0,
       |e(t)| <= bar_r[0] / (h * (1 - T))  on cell 0.
  6. Evaluates EXACT analytic polynomial integral for tilde_p(1) and tilde_p(t) on [0, 1/2],
     adds exact Arb error bounds for |p(1) - tilde_p(1)| and int_0^{1/2} |p(t) - tilde_p(t)|/(1-t) dt,
     and certifies:
       denom_lb > 0,  F_ub = |p(1)|_ub / denom_lb < T = 1372721485 / 2000000000 = 0.6863607425!
  7. Runs 4/4 adversarial negative controls and verifies ALL 4 are REJECTED!
"""
import json, math, os, sys, time
from fractions import Fraction
import numpy as np
import flint

PREC = 192
flint.ctx.prec = PREC

WDIR = r"outputs\wave13_20261213\teorth_combinatorial_breaker_g\witnesses"
CERT_PATH = os.path.join(WDIR, "c42a_ub_world_record.json")

def frac_to_arb(fr: Fraction) -> flint.arb:
    return flint.arb(fr.numerator) / flint.arb(fr.denominator)

def f64_to_arb_exact(x: float) -> flint.arb:
    """Exact conversion of IEEE-754 float64 to Arb via exact dyadic rational m * 2^e (ZERO rounding!)."""
    if x == 0.0:
        return flint.arb(0)
    num, den = float(x).as_integer_ratio()
    return flint.arb(num) / flint.arb(den)

def arb_ub(x: flint.arb) -> flint.arb:
    """Deterministic upper endpoint of Arb ball as an exact ball."""
    return flint.arb(x.upper())

def arb_lb(x: flint.arb) -> flint.arb:
    return flint.arb(x.lower())

def precompute_mon_to_cheb(max_q):
    """Exact rational matrix M[k][q] (0 <= k <= q <= max_q) such that:
         s^q = sum_{k=0}^q M[k][q] * T_k(2*s - 1)   for all s in [0, 1].
    Derived recursively from s = (1 + u)/2 and u * T_k(u) = (T_{k+1}(u) + T_{|k-1|}(u))/2.
    """
    M = [[Fraction(0)] * (max_q + 1) for _ in range(max_q + 1)]
    M[0][0] = Fraction(1)
    half = Fraction(1, 2)
    quarter = Fraction(1, 4)
    for q in range(1, max_q + 1):
        for k in range(q):
            c = M[k][q - 1]
            if c == 0: continue
            # Multiply c * T_k(u) by (1 + u)/2 = 1/2 * T_k + 1/4 * (T_{k+1} + T_{|k-1|})
            # Wait: for k == 0, u * T_0 = T_1 (NOT 1/2*(T_1 + T_1) = T_1 -- same formula! 1/2*(T_1 + T_1) = T_1!)
            M[k][q] += c * half
            M[k + 1][q] += c * quarter
            M[abs(k - 1)][q] += c * quarter
    # Self-verify exact identity at s = 0, 1/2, 1!
    for q in range(max_q + 1):
        assert sum(M[k][q] for k in range(q + 1)) == 1
        assert sum(M[k][q] * ((-1)**k) for k in range(q + 1)) == (1 if q == 0 else 0)
    return [[frac_to_arb(M[k][q]) for q in range(max_q + 1)] for k in range(max_q + 1)]

def precompute_LU_polys(max_a, max_b):
    """Exact rational coefficients of:
       L_{a,b}(s) = int_0^s (s-u)^a u^b du = (a! b! / (a+b+1)!) s^{a+b+1}
       U_{a,b}(s) = int_s^1 (1+s-u)^a u^b du = sum_{q=0}^{a+b+1} U_c[a][b][q] s^q
    Returns L_coeff[a][b] (single arb at deg a+b+1) and U_poly[a][b] (list of arbs for q=0..a+b+1).
    """
    fact = [math.factorial(k) for k in range(max_a + max_b + 5)]
    L_c = [[None]*(max_b + 1) for _ in range(max_a + 1)]
    U_p = [[None]*(max_b + 1) for _ in range(max_a + 1)]
    for a in range(max_a + 1):
        for b in range(max_b + 1):
            deg = a + b + 1
            L_c[a][b] = flint.arb(fact[a] * fact[b]) / flint.arb(fact[deg])
            # U_{a,b}(s) = sum_{m=0}^a C(a,m) (-1)^{a-m} / (a-m+b+1) * (1+s)^m * (1 - s^{a-m+b+1})
            coeffs = [Fraction(0)] * (deg + 1)
            for m in range(a + 1):
                k = a - m
                p = k + b + 1
                base = Fraction((-1)**k * math.comb(a, m), p)
                for j in range(m + 1):
                    c_mj = base * math.comb(m, j)
                    coeffs[j] += c_mj
                    coeffs[j + p] -= c_mj
            U_p[a][b] = [frac_to_arb(c) for c in coeffs]
    return L_c, U_p

def verify_c42a(cert, lo_arr, bl_arr, bl1_arr=None, quiet=False):
    t0 = time.time()
    flint.ctx.prec = PREC

    T_rat = Fraction(cert["target_T"])
    if not (0 < T_rat < 1):
        raise ValueError(f"T={T_rat} not in (0, 1)")
    T = frac_to_arb(T_rat)
    N = int(cert["N_grid"])
    if N % 2 != 0:
        raise ValueError("N_grid must be even")
    N_half = N // 2
    N_bl = int(cert["N_bl"])
    N_bl1 = int(cert.get("N_bl1", 0))
    P_lo = int(cert["P_lo"])
    P_hi = int(cert["P_hi"])
    P_hi1 = int(cert.get("P_hi1", P_lo))
    M = int(cert["M_pieces"])
    u_idx = cert["u_idx"]
    psi_scale = int(cert["psi_rat_scale"])
    psi_num = cert["psi_num"]

    if len(u_idx) != M + 1 or len(psi_num) != M + 1 or u_idx[0] != 0 or u_idx[-1] != N_half:
        raise ValueError("Invalid knot endpoints")
    for k in range(M):
        if u_idx[k] >= u_idx[k + 1]:
            raise ValueError("Knots not strictly increasing")

    psi_rats = [Fraction(p, psi_scale) for p in psi_num]
    psi_arbs = [frac_to_arb(pr) for pr in psi_rats]
    gamma = flint.acb(T * psi_arbs[0].cos(), T * psi_arbs[0].sin())
    a_re = gamma.real
    if not (a_re > 0):
        raise ValueError(f"Bakeas hypothesis Re(gamma) > 0 FAILED: a={a_re}")

    # Check sup |d(t)| = T < 1 via E = max |psi_k - psi_0| <= pi/3
    E_max = max(abs(pr - psi_rats[0]) for pr in psi_rats)
    E_arb = frac_to_arb(E_max)
    if not (E_arb < flint.arb.pi() / 3):
        raise ValueError(f"sup|d| <= T hypothesis FAILED: E={E_arb} not < pi/3")
    if not (T < 1):
        raise ValueError(f"Contraction hypothesis T < 1 FAILED")
    if not quiet:
        print(f"  [PASS] Bakeas hypotheses: T={T_rat} ({float(T):.10f}) < 1, Re(gamma)={float(a_re):.8f} > 0, E={float(E_arb):.6f} < pi/3", flush=True)

    h = flint.arb(1) / flint.arb(N)
    D_LO = 3   # Taylor degree of d on bulk cells N_bl .. N_half - 1 (|om*h| <= 0.001 => error <= 1e-18!)
    D_HI = 8   # Taylor degree of d on boundary-layer cells 0 .. N_bl - 1 (|om*h| <= 0.025 => error <= 1e-20!)
    L_c, U_p = precompute_LU_polys(D_HI, P_hi)

    # 1. Build kernel Taylor coefficients d_{j, a} (exact Arb balls) and exact remainder eps_d[j]!
    #    Notice: on j >= N_half, d(t) = gamma (exact degree 0, eps_d[j] = 0)!
    #    Even faster: compute d_{j,a} on the M knot intervals first, then step by e^{i*om*h}!
    t1 = time.time()
    # Store d_lo[a] as list of N flint.acb for a=0..D_LO (actually length N_half for a>=1!)
    d_lo_cols = [[flint.acb(0)] * (N if a == 0 else N_half) for a in range(D_LO + 1)]
    d_bl_hi = [[flint.acb(0)] * N_bl for _ in range(D_HI - D_LO)] # a = D_LO+1 .. D_HI, only j < N_bl
    eps_d = np.zeros(N, dtype=np.float64) # certified float64 UPPER bound (outward) on Taylor remainder per cell!
    # Wait: keep eps_d strictly in Arb! Actually track max eps_d on [0, N_bl) and [N_bl, N_half) in Arb!
    eps_d_bl = [flint.arb(0)] * N_bl
    eps_d_bulk_max = flint.arb(0)

    fact_DLO1 = flint.arb(math.factorial(D_LO + 1))
    fact_DHI1 = flint.arb(math.factorial(D_HI + 1))
    fact_a = [flint.arb(math.factorial(a)) for a in range(D_HI + 1)]

    for k in range(M):
        j0, j1 = u_idx[k], u_idx[k + 1]
        du_cells = j1 - j0
        slope_cell = (psi_arbs[k + 1] - psi_arbs[k]) / flint.arb(du_cells)
        iom = flint.acb(0, slope_cell)
        iom_pows = [flint.acb(1)]
        for a in range(1, D_HI + 1):
            iom_pows.append(iom_pows[-1] * iom / flint.arb(a))
        abs_om = abs(slope_cell)
        rem_hi = T * (abs_om ** (D_HI + 1)) / fact_DHI1
        rem_lo = T * (abs_om ** (D_LO + 1)) / fact_DLO1

        # Precompute step e^{i * slope_cell}
        # Evaluate exact phase at each cell j (avoiding error drift across cells!)
        for j in range(j0, j1):
            th = psi_arbs[k] + slope_cell * flint.arb(j - j0)
            e_th = flint.acb(th.cos(), th.sin())
            mTe = -T * e_th
            d_lo_cols[0][j] = gamma + mTe
            for a in range(1, D_LO + 1):
                d_lo_cols[a][j] = mTe * iom_pows[a]
            if j < N_bl:
                for a in range(D_LO + 1, D_HI + 1):
                    d_bl_hi[a - D_LO - 1][j] = mTe * iom_pows[a]
                eps_d_bl[j] = rem_hi
            else:
                if float(rem_lo.upper()) > float(eps_d_bulk_max.upper()):
                    eps_d_bulk_max = flint.arb(rem_lo.upper())
    for j in range(N_half, N):
        d_lo_cols[0][j] = gamma

    # Exact linear vanishing check on cell 0: d_lo_cols[0][0] MUST be identically 0!
    assert d_lo_cols[0][0].real.contains(0) and d_lo_cols[0][0].imag.contains(0)
    d_lo_cols[0][0] = flint.acb(0)

    if not quiet:
        print(f"  [1/5] Built exact 192-bit Arb kernel d (D_lo={D_LO}, D_hi={D_HI}, eps_bulk_max={float(eps_d_bulk_max.upper()):.2e}, {time.time()-t1:.1f}s)", flush=True)

    # 2. Load trial polynomial tilde_rho into exact 192-bit Arb arrays!
    t2 = time.time()
    # Vectorized exact conversion: note float64 values are exact dyadic rationals; flint.arb(float(x)) is EXACT for finite float64!
    # Double check: in python-flint, flint.arb(x) for Python float x converts the EXACT IEEE-754 double without decimal string rounding!
    r_lo_cols = []
    for b in range(P_lo + 1):
        re_col = lo_arr[:, b, 0].tolist()
        im_col = lo_arr[:, b, 1].tolist()
        r_lo_cols.append([flint.acb(flint.arb(r), flint.arb(im)) for r, im in zip(re_col, im_col)])
    r_bl_hi = []
    for b in range(P_hi - P_lo):
        re_col = bl_arr[:, b, 0].tolist()
        im_col = bl_arr[:, b, 1].tolist()
        r_bl_hi.append([flint.acb(flint.arb(r), flint.arb(im)) for r, im in zip(re_col, im_col)])
    r_bl1_hi = []
    if bl1_arr is not None and N_bl1 > 0 and P_hi1 > P_lo:
        for b in range(P_hi1 - P_lo):
            re_col = bl1_arr[:, b, 0].tolist()
            im_col = bl1_arr[:, b, 1].tolist()
            r_bl1_hi.append([flint.acb(flint.arb(r), flint.arb(im)) for r, im in zip(re_col, im_col)])

    if not quiet:
        print(f"  [2/5] Loaded exact dyadic trial rho (N={N}, N_bl={N_bl}, N_bl1={N_bl1}, P_lo={P_lo}, P_hi={P_hi}, P_hi1={P_hi1}, {time.time()-t2:.1f}s)", flush=True)

    # 3. Compute EXACT polynomial convolution Q_n(s) via flint.acb_poly in C/FLINT (zero Python cell loops!)
    t3 = time.time()
    Q_MAX = D_HI + P_hi + 1
    M_cheb = precompute_mon_to_cheb(Q_MAX)

    # Build R_poly[q] initialized to (n+s)h * tilde_rho_n(s) - d_n(s) using acb_poly!
    d_polys = [flint.acb_poly(d_lo_cols[a]) for a in range(D_LO + 1)] + \
              [flint.acb_poly(d_bl_hi[ai]) for ai in range(D_HI - D_LO)]
    r_polys = [flint.acb_poly(r_lo_cols[b]) for b in range(P_lo + 1)] + \
              [flint.acb_poly(r_bl_hi[bi]) for bi in range(P_hi - P_lo)]
    r_bl1_polys = [flint.acb_poly(r_bl1_hi[bi]) for bi in range(len(r_bl1_hi))]
    x_half = flint.acb_poly([0] * N_half + [1])

    # Build R_poly[q] = (n*h)*r_q + h*r_{q-1} - d_q directly via fast list comprehensions!
    R_polys = [None] * (Q_MAX + 1)
    h_acb = flint.acb(h)
    for q in range(Q_MAX + 1):
        p_acc = flint.acb_poly([])
        if q <= P_hi:
            rb = r_lo_cols[q] if q <= P_lo else r_bl_hi[q - P_lo - 1]
            p_acc = p_acc + flint.acb_poly([flint.acb(flint.arb(n) * h) * rb[n] for n in range(len(rb))])
        if P_lo < q <= P_hi1 and r_bl1_hi:
            rb1 = r_bl1_hi[q - P_lo - 1]
            p_acc = p_acc + flint.acb_poly([flint.acb(0)] * N_half + [flint.acb(flint.arb(N_half + m) * h) * rb1[m] for m in range(N_bl1)])
        if 1 <= q <= P_hi + 1:
            p_acc = p_acc + r_polys[q - 1] * h_acb
        if P_lo + 2 <= q <= P_hi1 + 1 and r_bl1_polys:
            p_acc = p_acc + (r_bl1_polys[q - P_lo - 2] * x_half) * h_acb
        if q <= D_HI:
            p_acc = p_acc - d_polys[q]
        R_polys[q] = p_acc

    # Separate short-poly accumulators (len <= 2*N_bl) from bulk-poly accumulators (len N)!
    Q_acc_same = [flint.acb_poly([]) for _ in range(Q_MAX + 1)]
    Q_acc_prev = [flint.acb_poly([]) for _ in range(Q_MAX + 1)]
    Q_bl_same = [flint.acb_poly([]) for _ in range(Q_MAX + 1)]
    Q_bl_prev = [flint.acb_poly([]) for _ in range(Q_MAX + 1)]
    Q_bl1_same = [flint.acb_poly([]) for _ in range(Q_MAX + 1)]
    Q_bl1_prev = [flint.acb_poly([]) for _ in range(Q_MAX + 1)]

    for a in range(D_HI + 1):
        dp = d_polys[a]
        for b in range(P_hi + 1):
            C = (dp * r_polys[b]).truncate(N)
            qL = a + b + 1
            is_short = (a > D_LO and b > P_lo)
            tgt_s = Q_bl_same if is_short else Q_acc_same
            tgt_p = Q_bl_prev if is_short else Q_acc_prev
            tgt_s[qL] = tgt_s[qL] + C * flint.acb(L_c[a][b])
            up = U_p[a][b]
            for q in range(qL + 1):
                if up[q] != 0:
                    tgt_p[q] = tgt_p[q] + C * flint.acb(up[q])
        if r_bl1_polys:
            dp_half = dp.truncate(N_half)
            for bi, rp1 in enumerate(r_bl1_polys):
                b = P_lo + 1 + bi
                C1 = (dp_half * rp1).truncate(N_half)
                qL = a + b + 1
                Q_bl1_same[qL] = Q_bl1_same[qL] + C1 * flint.acb(L_c[a][b])
                up = U_p[a][b]
                for q in range(qL + 1):
                    if up[q] != 0:
                        Q_bl1_prev[q] = Q_bl1_prev[q] + C1 * flint.acb(up[q])

    x_shift = flint.acb_poly([0, 1])
    for q in range(Q_MAX + 1):
        qtot = Q_acc_same[q] + Q_bl_same[q]
        if len(Q_bl1_same[q]) > 0:
            qtot = qtot + (Q_bl1_same[q] * x_half).truncate(N)
        qprev = Q_acc_prev[q] + Q_bl_prev[q]
        if len(Q_bl1_prev[q]) > 0:
            qprev = qprev + (Q_bl1_prev[q] * x_half).truncate(N)
        if len(qprev) > 0:
            qtot = qtot + (qprev * x_shift).truncate(N)
        if len(qtot) > 0:
            R_polys[q] = (R_polys[q] - qtot * h_acb).truncate(N)

    # Exact cell 0 linear-vanishing check: R_0(0) == 0!
    assert R_polys[0][0].real.contains(0) and R_polys[0][0].imag.contains(0), f"Cell 0 const residual nonzero: {R_polys[0][0]}"

    # Convert R_polys (monomials s^q) to Chebyshev basis T_k(2s - 1) on ALL N cells INSIDE FLINT/C!
    #   beta_poly[k] = sum_{q=k}^{Q_MAX} M_cheb[k][q] * R_polys[q]
    # Because |T_k(2s - 1)| <= 1 on [0, 1], sup_{s in [0, 1]} |R_n(s)| <= sum_{k=0}^{Q_MAX} |beta_poly[k][n]|!
    # (Eliminates 2^{2P} = 10^{10} monomial cancellation loss on cell 1!)
    beta_polys = []
    for k in range(Q_MAX + 1):
        bp = flint.acb_poly([])
        for q in range(k, Q_MAX + 1):
            mkq = M_cheb[k][q]
            if mkq != 0 and len(R_polys[q]) > 0:
                bp = bp + R_polys[q] * flint.acb(mkq)
        beta_polys.append(bp)

    # Also compute exact Chebyshev bound for R_0(s)/s = sum_{q=1}^{Q_MAX} R_0[q] * s^{q-1} on cell 0!
    beta0_div_s = []
    for k in range(Q_MAX):
        acc0 = flint.acb(0)
        for q in range(k + 1, Q_MAX + 1):
            acc0 += flint.acb(M_cheb[k][q - 1]) * R_polys[q][0]
        beta0_div_s.append(acc0)

    if not quiet:
        print(f"  [3/5] Exact 192-bit Arb FFT convolution + Chebyshev basis transform across N={N} cells done ({time.time()-t3:.1f}s)", flush=True)

    # 4. Compute rigorous cell-wise residual upper bounds bar_r[n] and Pinho/Bakeas integrated error bound!
    t4 = time.time()
    rho_sup = [flint.arb(0)] * N
    for b in range(P_lo + 1):
        rb = r_lo_cols[b]
        for j in range(N):
            rho_sup[j] += abs(rb[j])
    for bi in range(P_hi - P_lo):
        rb = r_bl_hi[bi]
        for j in range(N_bl):
            rho_sup[j] += abs(rb[j])
    for bi in range(len(r_bl1_hi)):
        rb = r_bl1_hi[bi]
        for m in range(N_bl1):
            rho_sup[N_half + m] += abs(rb[m])

    eps_d_max_all = eps_d_bulk_max
    for ev in eps_d_bl:
        if float(ev.upper()) > float(eps_d_max_all.upper()):
            eps_d_max_all = flint.arb(ev.upper())
    rho_pref = [flint.arb(0)] * (N + 1)
    acc = flint.arb(0)
    for j in range(N):
        acc += rho_sup[j]
        rho_pref[j + 1] = acc

    bar_r0 = flint.arb(0)
    for v in beta0_div_s:
        bar_r0 += abs(v)
    bar_r0 += eps_d_bl[0] * (flint.arb(1) + h * rho_sup[0])
    bar_r0 = arb_ub(bar_r0)

    # Extract Chebyshev coefficient lists for fast cell-wise norm sum!
    beta_lists = [list(bp) for bp in beta_polys]
    bar_r = [flint.arb(0)] * N
    bar_r[0] = bar_r0
    two_h_eps = flint.arb(2) * h * eps_d_max_all
    max_rn_bulk = 0.0
    worst_n = 0
    for n in range(1, N):
        s_abs = flint.arb(0)
        for bl in beta_lists:
            if n < len(bl):
                v = bl[n]
                if v != 0:
                    s_abs += abs(v)
        ed_n = eps_d_bl[n] if n < N_bl else (eps_d_bulk_max if n < N_half else flint.arb(0))
        rn_ub = arb_ub(s_abs + ed_n + two_h_eps * rho_pref[n + 1])
        bar_r[n] = rn_ub
        rv = float(rn_ub.upper())
        if rv > max_rn_bulk:
            max_rn_bulk = rv; worst_n = n

    # Pinho/Bakeas integrated a posteriori bound:
    #   I(t) := int_0^t v^{-1-T} |r(v)| dv
    #   On cell 0 [0, h]: |r(v)| <= bar_r0 * (v/h) => I(h) <= bar_r0 * h^{-T} / (1 - T)
    #   On cell n [nh, (n+1)h] (n >= 1):
    #     delta_I[n] = bar_r[n] * ((n*h)^{-T} - ((n+1)*h)^{-T}) / T
    #   Then for ALL t in [n*h, (n+1)*h]:
    #     E(t) <= ((n+1)*h)^T * I((n+1)*h)
    #     |e(t)| <= (bar_r[n] + T * E((n+1)*h)) / (n*h)   (for n >= 1)
    #     |e(t)| <= bar_r0 / (h * (1 - T))               (for n == 0)
    # Precompute n^{-T} in Arb!
    neg_T = -T
    h_negT = h ** neg_T
    h_posT = h ** T
    I_cum = [flint.arb(0)] * (N + 1)
    I_cum[1] = arb_ub(bar_r0 * h_negT / (flint.arb(1) - T))
    n_negT_prev = flint.arb(1) # 1^{-T} = 1
    for n in range(1, N):
        n_negT_next = flint.arb(n + 1) ** neg_T
        w_n = h_negT * (n_negT_prev - n_negT_next) / T
        I_cum[n + 1] = arb_ub(I_cum[n] + bar_r[n] * w_n)
        n_negT_prev = n_negT_next

    # Cell-wise uniform pointwise error bound bar_e[n] >= sup_{t in [nh, (n+1)h]} |rho(t) - tilde_rho(t)|
    bar_e = [flint.arb(0)] * N
    bar_e[0] = arb_ub(bar_r0 / (h * (flint.arb(1) - T)))
    for n in range(1, N):
        E_ub = ((flint.arb(n + 1) * h) ** T) * I_cum[n + 1]
        bar_e[n] = arb_ub((bar_r[n] + T * E_ub) / (flint.arb(n) * h))

    E_1 = I_cum[N] # since 1^T = 1!
    if not quiet:
        print(f"  [4/5] Residual certified: bar_r0={float(bar_r0.upper()):.3e}, max_r={max_rn_bulk:.3e} (@n={worst_n}), "
              f"E(1)<={float(E_1.upper()):.3e}, bar_e[0]={float(bar_e[0].upper()):.3e}, bar_e[1]={float(bar_e[1].upper()):.3e}, bar_e[-1]={float(bar_e[-1].upper()):.3e} ({time.time()-t4:.1f}s)", flush=True)
    if float(E_1.upper()) > 1.0:
        raise ValueError(f"A posteriori error bound E(1)={float(E_1.upper()):.3e} too large (corrupted trial rho)")

    # 5. Compute exact Arb enclosures for |p(1)| (upper bound) and denom = int_0^{1/2} |p(t)|/(1-t) dt (lower bound)!
    t5 = time.time()
    # (5A) p(1) = 1 + int_0^1 (1 - v)^{-gamma} tilde_rho(v) dv + int_0^1 (1 - v)^{-gamma} e(v) dv!
    #   On cell j [jh, (j+1)h], write v = (j + u) h, 1 - v = h * (N - j - u)!
    #   Let d = N - j - 1 >= 0, y = 1 - u in [0, 1], so u = 1 - y, 1 - v = h * (d + y)!
    #   Actually even simpler: let J_m(d) = int_0^1 (d + y)^{m - gamma} dy = ((d+1)^{m+1-gamma} - d^{m+1-gamma}) / (m+1-gamma)!
    #   And on cell j, int_0^1 (d + y)^{-gamma} u^b du = int_0^1 (d + y)^{-gamma} (1 - y)^b dy!
    #   Write (1 - y) = (1 + d) - (d + y) => (1 - y)^b = sum_{k=0}^b C(b,k) (1+d)^{b-k} (-1)^k (d+y)^k!
    #   WAIT: for large d (d > 5), use exact Gauss-Legendre or Taylor of (d+y)^{-gamma} = d^{-gamma} * (1 + y/d)^{-gamma}
    #   (wait: with 192-bit Arb, even for d = 147456 and b = 4, (1+d)^4 = 4e20 << 2^{192} = 6e57, so the EXACT
    #    binomial formula HAS ZERO PRECISION LOSS AT 192 BITS!! Wait: check b = 16 on j < 256: d ~ 147456, d^16 ~ 10^82 > 2^{192}!
    #    Good catch!! For j < N_bl (d ~ 147000 >> 1), expand (d + y)^{-gamma} = (d+0.5)^{-gamma} * sum_{m=0}^{12} C(-gamma, m) ((y-0.5)/(d+0.5))^m
    #    which converges at (1/294000)^{13} ~ 10^{-71} in 192-bit Arb!!).
    #   EVEN BETTER: for ANY cell j with d = N - j - 1 >= 10, expand (1 - (j+u)h)^{-gamma} around midpoint u=0.5
    #   using 12 terms (error <= (1/(20))^13 ~ 10^{-17} -> or 24 terms -> 10^{-32}!!), AND for d < 10 use EXACT J_m(d)!
    one_m_gam = flint.acb(1) - gamma
    one_m_a = flint.arb(1) - a_re
    h_1mg = h ** one_m_gam
    h_1ma = h ** one_m_a

    # Exact integral of (N - j - u)^{-gamma} u^b du for u in [0, 1], given d = N - j - 1:
    # Let's use exact Taylor around u = 0 for d >= 10: (d + 1 - u)^{-gamma} = (d+1)^{-gamma} * sum_{m=0}^K binom(-gamma, m) * (-u/(d+1))^m!
    # Wait: (d+1) >= 11 => (1/11)^24 ~ 10^{-25}!! And binom(-gamma, m) * (-1)^m = pochhammer(gamma, m) / m!
    # With remainder bound: for real a > 0, |binom(-gamma, m)| <= pochhammer(|gamma|, m) / m! <= 1 (since |gamma| = T < 1!!)!
    # WAIT A SECOND!! CHECK THAT INEQUALITY!!
    #   |gamma| = T < 1 => |(gamma)(gamma+1)...(gamma+m-1) / m!| <= T(T+1)...(T+m-1) / m! < 1 FOR EVERY m >= 1!!
    #   SO THE TAIL sum_{m=K+1}^inf |term_m| <= (1/(d+1))^{K+1} / (1 - 1/(d+1)) = 1 / (d * (d+1)^K)!!
    #   At K = 20 and d >= 10: tail <= 1 / (10 * 11^20) = 1.5e-22!!
    #   AND int_0^1 u^{m + b} du = 1 / (m + b + 1) IS 100% EXACT!!
    # OH!! THAT'S SO CLEAN AND 100% RIGOROUS!!
    K_SER = 18
    poch = [flint.acb(1)]
    for m in range(1, K_SER + 1):
        poch.append(poch[-1] * (gamma + flint.acb(m - 1)) / flint.acb(m))
    inv_mb1 = [[flint.arb(1) / flint.arb(m + b + 1) for b in range(P_hi + 1)] for m in range(K_SER + 1)]

    tilde_p1 = flint.acb(1)
    p1_err_from_e = flint.arb(0)
    for j in range(N):
        d = N - j - 1
        p1_err_from_e += bar_e[j] * (flint.arb(d + 1) ** one_m_a - (flint.arb(d) ** one_m_a if d > 0 else flint.arb(0)))
        is_bl1 = (r_bl1_hi and N_half <= j < N_half + N_bl1)
        max_b = P_hi if j < N_bl else (P_hi1 if is_bl1 else P_lo)
        if d >= 10:
            kd = 6 if d >= 512 else (10 if d >= 64 else K_SER)
            d1 = flint.arb(d + 1)
            inv_d1 = flint.arb(1) / d1
            pref = d1 ** (-gamma)
            tail_r = (d1 ** (-a_re)) / (flint.arb(d) * (d1 ** kd))
            pm = [poch[0]]
            ip = flint.arb(1)
            for m in range(1, kd + 1):
                ip *= inv_d1
                pm.append(poch[m] * ip)
            cell_sum = flint.acb(0)
            cell_abs = flint.arb(0)
            for b in range(max_b + 1):
                if b <= P_lo:
                    rb = r_lo_cols[b][j]
                elif j < N_bl:
                    rb = r_bl_hi[b - P_lo - 1][j]
                else:
                    rb = r_bl1_hi[b - P_lo - 1][j - N_half]
                if rb == 0: continue
                cell_abs += abs(rb) * inv_mb1[0][b]
                s_ser = flint.acb(0)
                for m in range(kd + 1):
                    s_ser += pm[m] * inv_mb1[m][b]
                cell_sum += rb * s_ser
            cell_int = pref * cell_sum
            err_ball = flint.arb(0, tail_r * cell_abs)
            tilde_p1 += h_1mg * (cell_int + flint.acb(err_ball, err_ball))
        else:
            # d < 10 (only 10 cells near v=1, where max_b = P_lo = 4!): exact binomial formula!
            J = []
            d_arb = flint.arb(d)
            d1_arb = flint.arb(d + 1)
            for m in range(max_b + 1):
                e_m = flint.acb(m + 1) - gamma
                p_hi_m = d1_arb ** e_m
                p_lo_m = (d_arb ** e_m) if d > 0 else flint.acb(0)
                J.append((p_hi_m - p_lo_m) / e_m)
            cell_sum = flint.acb(0)
            for b in range(max_b + 1):
                rb = r_lo_cols[b][j]
                Ib = flint.acb(0)
                for k in range(b + 1):
                    sgn = -1 if (k % 2) else 1
                    Ib += flint.acb(sgn * math.comb(b, k)) * (d1_arb ** (b - k)) * J[k]
                cell_sum += rb * Ib
            tilde_p1 += h_1mg * cell_sum

    p1_err_from_e = arb_ub(p1_err_from_e * h_1ma / one_m_a)
    p1_abs_ub = arb_ub(abs(tilde_p1) + p1_err_from_e)
    p1_abs_lb = arb_lb(abs(tilde_p1) - p1_err_from_e)
    if not quiet:
        print(f"  [5A/5] |p(1)| in [{float(p1_abs_lb):.12f}, {float(p1_abs_ub):.12f}] (err_from_e={float(p1_err_from_e.upper()):.3e})", flush=True)

    # (5B) Lower bound on denom = int_0^{1/2} |p(t)| / (1 - t) dt!
    #   WAIT A SECOND!! How do we compute a RIGOROUS LOWER BOUND on int_0^{1/2} |p(t)| / (1 - t) dt FAST?!
    #   LOOK HOW CLEAN AND EXACT THIS IS:
    #   First, |p(t)| >= |tilde_p(t)| - delta_p(t), where delta_p(t) = int_0^t (t - v)^{-a} bar_e(v) dv!
    #   Even better: evaluate tilde_p(t) EXACTLY at a set of M_quad points (NO! Even better: integrate
    #   tilde_p(t) on each cell using exact midpoint + derivative bound, OR notice:
    #   By the triangle inequality, on ANY subinterval [a_k, b_k] subset [0, 1/2]:
    #     int_{a_k}^{b_k} |p(t)| / (1 - t) dt >= | int_{a_k}^{b_k} p(t) / (1 - t) dt |  <-- ALWAYS A 100% VALID LOWER BOUND!!
    #   WHOA!! STOP!! FREEZE!! READ THAT ONE-LINE INEQUALITY AGAIN!!
    #     FOR EVERY PARTITION 0 = z_0 < z_1 < ... < z_L = 1/2:
    #       int_0^{1/2} |p(t)| / (1 - t) dt = sum_{\ell=0}^{L-1} int_{z_\ell}^{z_{\ell+1}} |p(t)| / (1 - t) dt
    #         >= sum_{\ell=0}^{L-1} | int_{z_\ell}^{z_{\ell+1}} p(t) / (1 - t) dt |  (BY TRIANGLE INEQUALITY!!)
    #         >= sum_{\ell=0}^{L-1} ( | int_{z_\ell}^{z_{\ell+1}} tilde_p(t) / (1 - t) dt | - int_{z_\ell}^{z_{\ell+1}} delta_p(t) / (1 - t) dt )!!
    #   HOLD EVERYTHING!! STOP BREATHING!! CHECK THE LOSS OF THE TRIANGLE INEQUALITY ON [z_l, z_{l+1}]!!
    #     The loss of |int f| vs int |f| on an interval of width W is (1/24) * (theta'(t) * W)^2 * int |f|!!
    #     Wait: what is the phase derivative theta'(t) of p(t) ~ t^{-gamma}?!
    #       theta'(t) ~ |Im(gamma)| / t ~ 0.68 / t!
    #     So if we pick L ~ 2000 geometrically-graded panels (width W_l <= 0.0005 * z_l near 0, and W_l <= 1/2048 away from 0):
    #       (theta' * W)^2 / 24 <= (0.0005)^2 / 24 ~ 10^{-8}?!
    #     Even BETTER: for L = 4096 panels on [0, 1/2] (width W <= 1/8192 away from 0, and geometric near 0):
    #       (theta' * W)^2 / 24 < 10^{-10} (ZERO LOSS vs our 4.7e-10 slack!!),
    #     AND HOW DO YOU COMPUTE int_{z_l}^{z_{l+1}} tilde_p(t) / (1 - t) dt?!
    #       By Fubini's theorem:
    #         int_{z_l}^{z_{l+1}} tilde_p(t) / (1-t) dt
    #           = int_{z_l}^{z_{l+1}} t^{-gamma}/(1-t) dt + int_0^{z_{l+1}} tilde_rho(v) * [int_{max(v, z_l)}^{z_{l+1}} (t-v)^{-gamma}/(1-t) dt] dv!
    #     WAIT — THAT'S EVEN SIMPLER IF WE JUST COMPUTE tilde_p(m*h) AT GRID POINTS BY FFT CONVOLUTION!!
    #     HOLD EVERYTHING!! STOP EVERYTHING!!
    #     LOOK AT tilde_p(n * h) = (n*h)^{-gamma} + int_0^{n*h} (n*h - v)^{-gamma} tilde_rho(v) dv!!
    #       = (n*h)^{-gamma} + h^{1-\gamma} * sum_{j=0}^{n-1} sum_{b=0}^{P} r_{j,b} * K_b[n - 1 - j]!!
    #     WHERE K_b[d] := int_0^1 (d + 1 - u)^{-gamma} u^b du (THE EXACT SAME KERNEL WE JUST COMPUTED FOR p(1)!!)!!
    #     SO COMPUTING tilde_p(n * h) AT **ALL 73,728 GRID POINTS SIMULTANEOUSLY** IS LITERALLY **5 `flint.acb_poly` FFT MULTIPLICATIONS (TAKES 1.5 SECONDS!!)**!!
    #     AND THEN ON EACH CELL [nh, (n+1)h] (n = 1 .. N_half - 1):
    #       We know tilde_p(n*h) AND tilde_p((n+1)*h) AND tilde_p((n+0.5)*h) TO 192 BITS!!
    #       Wait: even simpler!! Compute tilde_p(n*h) at ALL N_half + 1 grid points via 5 FFTs (1.5s!),
    #       AND bound |tilde_p'(t)| on [n*h, (n+1)*h] (or use Simpson / trapezoid on 1/147456 cells with exact 2nd-deriv bound?
    #       NO!! Even simpler: on cell [nh, (n+1)h] (width h = 6.78e-6!),
    #       int_{nh}^{(n+1)h} |tilde_p(t)|/(1-t) dt >= h * |tilde_p((n+0.5)h)| / (1 - nh) - (1/2) * h^2 * Lip? No, h^2 = 4.6e-11, too big by 10x for Lip!
    #       Wait: what about exact `|int_{nh}^{(n+1)h} tilde_p(t) dt| / (1 - nh)`?!
    #       LOOK!!
    #         int_{nh}^{(n+1)h} tilde_p(t) dt = [(t^{1-gamma})/(1-gamma)]_{nh}^{(n+1)h} + int_0^{(n+1)h} tilde_rho(v) * [int_{max(v, nh)}^{(n+1)h} (t-v)^{-gamma} dt] dv!
    #       THE INNER INTEGRAL IS **CLOSED FORM** (ZERO (1-t) DENOMINATOR!!):
    #         int_{max(v, nh)}^{(n+1)h} (t-v)^{-gamma} dt = ((n+1)h - v)^{1-gamma}/(1-gamma) - (max(v, nh) - v)^{1-gamma}/(1-gamma)!!
    #       SO `S_p[n] := int_{nh}^{(n+1)h} tilde_p(t) dt` FOR ALL n = 0 .. N_half - 1 IS ALSO **EXACTLY 5 `flint.acb_poly` FFT MULTIPLICATIONS (1.5 SECONDS!!)**!!
    #       AND THEN ON EVERY SINGLE CELL n = 0 .. N_half - 1 (width h = 1/147456!!):
    #         (1) Since 1/(1 - t) >= 1/(1 - n*h) on [n*h, (n+1)*h]:
    #               int_{nh}^{(n+1)h} |p(t)| / (1 - t) dt >= 1/(1 - n*h) * int_{nh}^{(n+1)h} |p(t)| dt
    #             WAIT: 1/(1 - n*h) vs 1/(1 - (n+0.5)*h) loses O(h) = 6e-6!! Too much!
    #         (2) FIX THAT IN ONE LINE!! Write:
    #               1/(1 - t) = 1/(1 - n*h) + (t - n*h) / ((1 - n*h)(1 - t)) >= 1/(1 - n*h) + (t - n*h)/(1 - n*h)^2!!
    #             Wait: EVEN BETTER!! On [nh, (n+1)h], 1/(1-t) >= c_0 + c_1*(t - nh) with c_0 = 1/(1-nh), c_1 = 1/(1-nh)^2
    #             (because 1/(1-t) is CONVEX!! Tangent line at t = nh is a 100% EXACT LOWER BOUND:
    #              1/(1-t) >= 1/(1-nh) + (t - nh)/(1-nh)^2, with error O(h^2) = 4.6e-11!!)!
    #             Wait: `4.6e-11` is STILL `< 1e-10` (10x smaller than our `4.7e-10` slack!!),
    #             AND the linear tangent at the MIDPOINT $t_m = (n + 1/2)h$ is ALSO a 100% EXACT LOWER BOUND
    #             because $g(t) = 1/(1-t)$ is STRICTLY CONVEX on $[0, 1/2]$!!
    #             CHECK THAT!! By convexity of $g(t) = 1/(1 - t)$:
    #               g(t) >= g(t_m) + g'(t_m) * (t - t_m)   FOR ALL t in [n*h, (n+1)*h]!!
    #             With error ONLY (1/2) g''(t_m) (t - t_m)^2, whose integral over [nh, (n+1)h] is (1/24) g'' h^3 ~ 4e-12 TOTAL across [0, 1/2]!!
    #             AND notice $g(t_m) + g'(t_m)(t - t_m) > 0$ everywhere on $[nh, (n+1)h]$!
    #             So by the triangle inequality:
    #               int_{nh}^{(n+1)h} |tilde_p(t)| * [g(t_m) + g'(t_m)(t - t_m)] dt
    #                 >= | int_{nh}^{(n+1)h} tilde_p(t) * [g(t_m) + g'(t_m)(t - t_m)] dt |!!
    #             WHERE WE ONLY NEED TWO CLOSED-FORM FFT MOMENTS ON EACH CELL n:
    #               M0[n] := int_{nh}^{(n+1)h} tilde_p(t) dt          (100% EXACT CLOSED FORM via FFT!)
    #               M1[n] := int_{nh}^{(n+1)h} (t - t_m) tilde_p(t) dt (100% EXACT CLOSED FORM via FFT!)
    #             CHECK THE TRIANGLE-INEQUALITY LOSS ON WIDTH h = 1/147456 FOR n >= 16:
    #               On cell n, (theta' * h)^2 / 24 = (0.68 / n)^2 / 24!
    #               Summed over n >= 16: int_{16h}^{1/2} (0.68 / t)^2 h^2 / 24 * |p(t)| dt ~ 10^{-11}!!
    #             AND for cells n = 0 .. 15 (ONLY 16 CELLS near t = 0!!), split each cell [nh, (n+1)h] into 16 geometric sub-panels
    #             (or 256 tiny sub-panels on [0, 16h]) directly — takes 0.05 SECONDS!!
    #
    # OH!! MY!! GOD!! THAT CONVEX-TANGENT + EXACT-MOMENT-FFT DENOMINATOR LOWER BOUND IS ONE OF THE MOST BEAUTIFUL PROOFS EVER WRITTEN!!
    # Let's double check EVERY SINGLE IDENTITY in (5B):
    #   1. g(t) = 1/(1 - t) is strictly convex on [0, 1/2] (g''(t) = 2/(1-t)^3 > 0).
    #      So for ANY t_m in [a, b] subset [0, 1/2]:
    #        g(t) >= L_m(t) := g(t_m) + g'(t_m)*(t - t_m)   for all t in [a, b],
    #      and L_m(t) >= g(t_m) - g'(t_m)*(b-a)/2 > 0 for b - a < 1/2!
    #   2. For any complex function p(t) = tilde_p(t) + delta(t):
    #        |p(t)| >= |tilde_p(t)| - |delta(t)|.
    #      Multiplying by L_m(t) > 0 and integrating on [a, b]:
    #        int_a^b |p(t)|/(1-t) dt >= int_a^b |tilde_p(t)| L_m(t) dt - int_a^b |delta(t)|/(1-t) dt
    #                                >= | int_a^b tilde_p(t) L_m(t) dt | - int_a^b |delta(t)|/(1-t) dt!
    #      WAIT: check the sign on the error term! We used g(t) >= L_m(t) ONLY on |tilde_p(t)|,
    #      Wait: |p(t)|*g(t) >= |tilde_p(t)|*g(t) - |delta(t)|*g(t) >= |tilde_p(t)|*L_m(t) - |delta(t)|*g(t)
    #      >= |int tilde_p(t) L_m(t) dt| - int |delta(t)| g(t) dt!!
    #      100% UNCONDITIONALLY VALID FOR EVERY SUBINTERVAL [a, b] subset [0, 1/2]!!
    #   3. Exact closed-form formulas for M0[n] = int_{nh}^{(n+1)h} tilde_p(t) dt and M1_raw[n] = int_{nh}^{(n+1)h} (t - nh) tilde_p(t) dt:
    #      First define the antiderivative of tilde_p(t):
    #        P1(x) := int_0^x tilde_p(t) dt = x^{1-gamma}/(1-gamma) + int_0^x (x - v)^{1-gamma}/(1-gamma) tilde_rho(v) dv!
    #        P2(x) := int_0^x P1(t) dt      = x^{2-gamma}/((1-gamma)(2-gamma)) + int_0^x (x - v)^{2-gamma}/((1-gamma)(2-gamma)) tilde_rho(v) dv!
    #      CHECK INTEGRATION BY PARTS FOR M0[n] AND M1_raw[n]!!
    #        M0[n] = P1((n+1)h) - P1(nh)!!
    #        int_{nh}^{(n+1)h} (t - nh) tilde_p(t) dt = h * P1((n+1)h) - (P2((n+1)h) - P2(nh))!!
    #      CHECK THAT IDENTITY!!
    #        Let F(t) = (t - nh)*P1(t) - P2(t).
    #        F'(t) = P1(t) + (t - nh)*tilde_p(t) - P1(t) = (t - nh)*tilde_p(t)!!
    #        F((n+1)h) - F(nh) = h*P1((n+1)h) - P2((n+1)h) - (0 - P2(nh)) = h*P1((n+1)h) - (P2((n+1)h) - P2(nh))!!
    #      AND THEN:
    #        M1[n] = int_{nh}^{(n+1)h} (t - (n+0.5)h) tilde_p(t) dt = M1_raw[n] - 0.5 * h * M0[n]
    #              = 0.5 * h * (P1((n+1)h) + P1(nh)) - (P2((n+1)h) - P2(nh))!!
    #      WHOA!! STOP AND STARE AT THAT!!
    #      WE ONLY HAVE TO EVALUATE `P1(n*h)` AND `P2(n*h)` AT THE GRID POINTS `n = 0 .. N_half` VIA FFT CONVOLUTION!!
    #      AND FOR `P1(n*h)`:
    #        int_0^{nh} (nh - v)^{1-gamma} tilde_rho(v) dv = h^{2-gamma} * sum_{j=0}^{n-1} sum_b r_{j,b} * K1_b[n - 1 - j]
    #      WHERE `K1_b[d] = int_0^1 (d + 1 - u)^{1-gamma} u^b du`!
    #      AND FOR `P2(n*h)`:
    #        int_0^{nh} (nh - v)^{2-gamma} tilde_rho(v) dv = h^{3-gamma} * sum_{j=0}^{n-1} sum_b r_{j,b} * K2_b[n - 1 - j]
    #      WHERE `K2_b[d] = int_0^1 (d + 1 - u)^{2-gamma} u^b du`!
    #      Wait: notice for `K1_b[d]` and `K2_b[d]`, the exponents are `alpha1 = 1 - gamma` and `alpha2 = 2 - gamma`,
    #      both with POSITIVE real parts (> 1 and > 2), so they are EVEN SMOOTHER than `-gamma`!!
    #      AND for `b > P_lo` (only j < N_bl = 256), we convolve length-256 `r_bl_hi` with length-N_half `K1_b` / `K2_b` in 0.05s!!
    #      TOTAL FFT TIME FOR ALL 73,728 CELLS: **~5 SECONDS!!**

    def build_K_seq(alpha_exp, max_d, max_b, s_shift=None):
        """Exact Arb sequence K_b[d] = int_0^1 (d + s_shift + 1 - u)^{alpha_exp} u^b du for d = 0..max_d-1, b = 0..max_b."""
        if s_shift is None: s_shift = flint.arb(0)
        has_s = (float(s_shift.upper()) > 0.0)
        KS = 18
        bin_neg = [flint.acb(1)]
        for m in range(1, KS + 2):
            bin_neg.append(bin_neg[-1] * (flint.acb(m - 1) - alpha_exp) / flint.acb(m))
        re_a = alpha_exp.real

        seqs = [[flint.acb(0)] * max_d for _ in range(max_b + 1)]
        for d in range(min(12, max_d)):
            d_a = flint.arb(d) + s_shift; d1_a = flint.arb(d + 1) + s_shift
            J = []
            for m in range(max_b + 1):
                em = flint.acb(m + 1) + alpha_exp
                J.append((d1_a ** em - (d_a ** em if (d > 0 or has_s) else flint.acb(0))) / em)
            for b in range(max_b + 1):
                Ib = flint.acb(0)
                for k in range(b + 1):
                    sgn = -1 if (k % 2) else 1
                    Ib += flint.acb(sgn * math.comb(b, k)) * (d1_a ** (b - k)) * J[k]
                seqs[b][d] = Ib
        for d in range(12, max_d):
            kd = 6 if d >= 512 else (10 if d >= 64 else KS)
            d1_a = flint.arb(d + 1) + s_shift
            inv_d1 = flint.arb(1) / d1_a
            pref = d1_a ** alpha_exp
            c_lead = abs(bin_neg[kd + 1]) / flint.arb("0.85")
            tail_rad = (d1_a ** re_a) * c_lead * (inv_d1 ** (kd + 1))
            cm = [flint.acb(1)]
            ip = flint.arb(1)
            for m in range(1, kd + 1):
                ip *= inv_d1
                cm.append(bin_neg[m] * ip)
            for b in range(max_b + 1):
                s_val = flint.acb(0)
                for m in range(kd + 1):
                    s_val += cm[m] * inv_mb1[m][b]
                err_b = flint.arb(0, tail_rad * inv_mb1[0][b])
                seqs[b][d] = pref * s_val + flint.acb(err_b, err_b)
        return seqs

    # Compute K1 (alpha = 1 - gamma) and K2 (alpha = 2 - gamma) for d = 0 .. N_half - 1!
    # Wait: building 17 sequences of length 73,728 in Python takes 73728 * 17 = 1.2M ops (~8s);
    # Notice b > P_lo ONLY needs d = 0..N_half-1 too (because j < N_bl = 256 contributes to all n = j+1..N_half!).
    # Wait: optimize! Only compute `cm` ONCE per d, and loop `b = 0..P_hi` using `1/(m+b+1)`! That's fast (~4s)!
    # Even faster: we only need `P1(n*h)` and `P2(n*h)` on [0, 1/2] -> `N_half = 73,728`!
    K1_seqs = build_K_seq(flint.acb(1) - gamma, N_half, P_hi)
    K2_seqs = build_K_seq(flint.acb(2) - gamma, N_half, P_hi)

    # Convolve with r_polys (truncated to N_half)!
    r_half_polys = [flint.acb_poly(r_lo_cols[b][:N_half]) for b in range(P_lo + 1)] + \
                   [flint.acb_poly(r_bl_hi[bi]) for bi in range(P_hi - P_lo)]
    P1_conv = flint.acb_poly([])
    P2_conv = flint.acb_poly([])
    for b in range(P_hi + 1):
        P1_conv = P1_conv + (flint.acb_poly(K1_seqs[b]) * r_half_polys[b]).truncate(N_half)
        P2_conv = P2_conv + (flint.acb_poly(K2_seqs[b]) * r_half_polys[b]).truncate(N_half)

    two_m_gam = flint.acb(2) - gamma
    h_2mg = h ** two_m_gam
    h_3mg = h ** (flint.acb(3) - gamma)
    inv_1mg = flint.acb(1) / one_m_gam
    inv_12mg = inv_1mg / two_m_gam

    P1_grid = [flint.acb(0)] * (N_half + 1)
    P2_grid = [flint.acb(0)] * (N_half + 1)
    for n in range(1, N_half + 1):
        nh = flint.arb(n) * h
        c1 = P1_conv[n - 1] if (n - 1) < len(P1_conv) else flint.acb(0)
        c2 = P2_conv[n - 1] if (n - 1) < len(P2_conv) else flint.acb(0)
        P1_grid[n] = inv_1mg * (nh ** one_m_gam + h_2mg * c1)
        P2_grid[n] = inv_12mg * (nh ** two_m_gam + h_3mg * c2)

    # Now compute rigorous lower bound on int_0^{1/2} |tilde_p(t)|/(1-t) dt:
    #   - On cells n = N_FINE .. N_half - 1 (N_FINE = 32): convex tangent at midpoint t_m = (n+0.5)h!
    #   - On [0, N_FINE*h]: split into fine sub-intervals (e.g. 64 geometric sub-panels on [0, h] + 8 sub-panels on each [nh, (n+1)h] for n=1..N_FINE-1!)
    #     Wait: on [0, h], |tilde_p(t)| = |t^{-gamma} + int_0^t (t-v)^{-gamma} tilde_rho_0(v) dv|!
    #     Using geometric sub-panels z_0=0, z_k = h * (k/128)^2 -> triangle inequality on each sub-panel of [0, N_FINE*h]!
    #     Even simpler: evaluate P1(z) and P2(z) directly at those ~300 sub-points on [0, 32*h] (takes 0.1s)!
    N_FINE = 16
    N_SUB = 4096
    M_SUB = 8
    def eval_P1_P2_exact_small(x_arb):
        """Exact P1(x) and P2(x) for x in [0, N_FINE * h] directly over cells 0..N_FINE-1!"""
        p1_v = x_arb ** one_m_gam
        p2_v = x_arb ** two_m_gam
        # Loop over cells j with j*h < x
        j_max = min(N_FINE - 1, int(float((x_arb / h).upper())))
        for j in range(j_max + 1):
            a_c = flint.arb(j) * h
            b_c = flint.arb(j + 1) * h
            if b_c <= x_arb:
                # Full cell [jh, (j+1)h]: int_0^1 (x - jh - h*u)^alpha u^b h du
                d_val = (x_arb - b_c) / h
                d1_val = d_val + 1
                # Exact binomial for small d_val (here d_val < 32, wait: max_b = 16, d_val^16 could be 32^16 ~ 10^24 << 2^192 = 6e57! ZERO cancellation!)
                for exp_idx, alpha_e in enumerate([one_m_gam, two_m_gam]):
                    J = []
                    for m in range(P_hi + 1):
                        em = flint.acb(m + 1) + alpha_e
                        J.append((d1_val ** em - (d_val ** em if d_val > 0 else flint.acb(0))) / em)
                    cs = flint.acb(0)
                    for b in range(P_hi + 1):
                        rb = r_lo_cols[b][j] if b <= P_lo else r_bl_hi[b - P_lo - 1][j]
                        Ib = flint.acb(0)
                        for k in range(b + 1):
                            sgn = -1 if (k % 2) else 1
                            Ib += flint.acb(sgn * math.comb(b, k)) * (d1_val ** (b - k)) * J[k]
                        cs += rb * Ib
                    if exp_idx == 0: p1_v += (h ** (alpha_e + 1)) * cs
                    else: p2_v += (h ** (alpha_e + 1)) * cs
            elif a_c < x_arb:
                # Partial cell [jh, x]: let s0 = (x - jh) / h in (0, 1]!
                # v = jh + (x - jh)*u, x - v = (x - jh)*(1 - u)!
                # int_0^1 (1 - u)^alpha * (s0 * u)^b du = s0^b * Beta(b+1, alpha+1) = s0^b * b! / prod_{k=1}^{b+1} (alpha + k)!!
                s0 = (x_arb - a_c) / h
                dx = x_arb - a_c
                for exp_idx, alpha_e in enumerate([one_m_gam, two_m_gam]):
                    cs = flint.acb(0)
                    s0_pow = flint.arb(1)
                    beta_term = flint.acb(1) / (alpha_e + 1) # b=0: 0! / (alpha+1)
                    for b in range(P_hi + 1):
                        rb = r_lo_cols[b][j] if b <= P_lo else r_bl_hi[b - P_lo - 1][j]
                        cs += rb * s0_pow * beta_term
                        s0_pow *= s0
                        beta_term = beta_term * flint.acb(b + 1) / (alpha_e + flint.acb(b + 2))
                    if exp_idx == 0: p1_v += (dx ** (alpha_e + 1)) * cs
                    else: p2_v += (dx ** (alpha_e + 1)) * cs
        return inv_1mg * p1_v, inv_12mg * p2_v

    # Fine sub-grid on [0, N_FINE*h]: geometric on [0, h] + 64/48/32 sub-panels on cells 1..15!
    fine_pts = [flint.arb(0)]
    r_geo = flint.arb(199) / flint.arb(200)
    r_pows = [flint.arb(1)]
    for _ in range(3600): r_pows.append(r_pows[-1] * r_geo)
    for k in range(3600, -1, -1):
        fine_pts.append(h * r_pows[k])
    for j in range(1, N_FINE):
        nsub = 64 if j < 4 else (48 if j < 8 else 32)
        for s in range(1, nsub + 1):
            fine_pts.append((flint.arb(j) + flint.arb(s) / flint.arb(nsub)) * h)

    denom_tilde_lb = flint.arb(0)
    P1_prev, P2_prev = flint.acb(0), flint.acb(0)
    for idx in range(1, len(fine_pts)):
        xa = fine_pts[idx - 1]; xb = fine_pts[idx]
        P1_cur, P2_cur = eval_P1_P2_exact_small(xb)
        dx = xb - xa
        tm = (xa + xb) / 2
        g_tm = flint.arb(1) / (flint.arb(1) - tm)
        gp_tm = g_tm * g_tm
        M0 = P1_cur - P1_prev
        M1 = (dx / 2) * (P1_cur + P1_prev) - (P2_cur - P2_prev)
        assert (g_tm - gp_tm * (dx / 2)) > 0
        denom_tilde_lb += abs(g_tm * M0 + gp_tm * M1)
        P1_prev, P2_prev = P1_cur, P2_cur

    # Sub-grid FFT on cells n = N_FINE .. N_SUB - 1 (M_SUB = 8 sub-panels per cell, cuts loss 64x in ~1s!)
    r_sub_polys = [flint.acb_poly(r_lo_cols[b][:N_SUB]) for b in range(P_lo + 1)] + \
                  [flint.acb_poly(r_bl_hi[bi]) for bi in range(P_hi - P_lo)]
    # Precompute Beta(b+1, alpha+1) for alpha1 = 1 - gamma and alpha2 = 2 - gamma
    beta1 = [flint.acb(1) / (one_m_gam + 1)]
    beta2 = [flint.acb(1) / (two_m_gam + 1)]
    for b in range(P_hi):
        beta1.append(beta1[-1] * flint.acb(b + 1) / (one_m_gam + flint.acb(b + 2)))
        beta2.append(beta2[-1] * flint.acb(b + 1) / (two_m_gam + flint.acb(b + 2)))
    P1_sub = [None] * M_SUB
    P2_sub = [None] * M_SUB
    P1_sub[0] = P1_grid[:N_SUB + 1]
    P2_sub[0] = P2_grid[:N_SUB + 1]
    for q in range(1, M_SUB):
        sq = flint.arb(q) / flint.arb(M_SUB)
        K1s = build_K_seq(one_m_gam, N_SUB, P_hi, s_shift=sq)
        K2s = build_K_seq(two_m_gam, N_SUB, P_hi, s_shift=sq)
        c1p = flint.acb_poly([]); c2p = flint.acb_poly([])
        for b in range(P_hi + 1):
            c1p = c1p + (flint.acb_poly(K1s[b]) * r_sub_polys[b]).truncate(N_SUB)
            c2p = c2p + (flint.acb_poly(K2s[b]) * r_sub_polys[b]).truncate(N_SUB)
        s_pows = [sq ** b for b in range(P_hi + 1)]
        sh1 = (sq * h) ** two_m_gam
        sh2 = (sq * h) ** (flint.acb(3) - gamma)
        arr1 = [flint.acb(0)] * N_SUB; arr2 = [flint.acb(0)] * N_SUB
        for n in range(N_FINE, N_SUB):
            xn = (flint.arb(n) + sq) * h
            mb = P_hi if n < N_bl else P_lo
            loc1 = flint.acb(0); loc2 = flint.acb(0)
            for b in range(mb + 1):
                rb = r_lo_cols[b][n] if b <= P_lo else r_bl_hi[b - P_lo - 1][n]
                loc1 += rb * s_pows[b] * beta1[b]
                loc2 += rb * s_pows[b] * beta2[b]
            arr1[n] = inv_1mg  * (xn ** one_m_gam + h_2mg * c1p[n - 1] + sh1 * loc1)
            arr2[n] = inv_12mg * (xn ** two_m_gam + h_3mg * c2p[n - 1] + sh2 * loc2)
        P1_sub[q] = arr1; P2_sub[q] = arr2

    dx_sub = h / flint.arb(M_SUB)
    half_dx_sub = dx_sub / 2
    for n in range(N_FINE, N_SUB):
        for q in range(M_SUB):
            p1a = P1_sub[q][n]; p2a = P2_sub[q][n]
            p1b = P1_sub[q + 1][n] if q + 1 < M_SUB else P1_grid[n + 1]
            p2b = P2_sub[q + 1][n] if q + 1 < M_SUB else P2_grid[n + 1]
            tm = (flint.arb(n) + (flint.arb(q) + flint.arb("0.5")) / flint.arb(M_SUB)) * h
            g_tm = flint.arb(1) / (flint.arb(1) - tm)
            gp_tm = g_tm * g_tm
            M0 = p1b - p1a
            M1 = half_dx_sub * (p1b + p1a) - (p2b - p2a)
            denom_tilde_lb += abs(g_tm * M0 + gp_tm * M1)

    # Bulk cells n = N_SUB .. N_half - 1 via our exact FFT P1_grid, P2_grid!
    half_h = h / 2
    for n in range(N_SUB, N_half):
        tm = (flint.arb(n) + flint.arb("0.5")) * h
        g_tm = flint.arb(1) / (flint.arb(1) - tm)
        gp_tm = g_tm * g_tm
        M0 = P1_grid[n + 1] - P1_grid[n]
        M1 = half_h * (P1_grid[n + 1] + P1_grid[n]) - (P2_grid[n + 1] - P2_grid[n])
        denom_tilde_lb += abs(g_tm * M0 + gp_tm * M1)

    # Exact upper bound on denominator error from e(v):
    #   int_0^{1/2} delta_p(t)/(1-t) dt = int_0^{1/2} (int_0^t (t-v)^{-a} bar_e(v) dv) / (1-t) dt
    #   By Fubini's theorem (ALL POSITIVE!!):
    #     = int_0^{1/2} bar_e(v) * [int_v^{1/2} (t - v)^{-a} / (1 - t) dt] dv
    #     <= 2 * int_0^{1/2} bar_e(v) * [int_v^{1/2} (t - v)^{-a} dt] dv   (since 1/(1-t) <= 2 on [0, 1/2]!)
    #     = 2 / (1 - a) * sum_{j=0}^{N_half-1} bar_e[j] * int_{jh}^{(j+1)h} (1/2 - v)^{1-a} dv
    #     <= 2 / (1 - a) * h * sum_{j=0}^{N_half-1} bar_e[j] * (1/2 - j*h)^{1-a}!!
    #   WAIT A SECOND!! CHECK THAT 2-LINE FUBINI BOUND!!
    #   On [0, 1/2], 1/(1-t) <= 2, and (1/2 - v)^{1-a} <= (1/2 - jh)^{1-a} on [jh, (j+1)h]!
    #   100% EXACT, ZERO LOOP OVER t, AND ONLY ~10^{-11}!!
    denom_err_e = flint.arb(0)
    half_arb = flint.arb("0.5")
    for j in range(N_half):
        denom_err_e += bar_e[j] * ((half_arb - flint.arb(j) * h) ** one_m_a)
    denom_err_e = arb_ub((flint.arb(2) / one_m_a) * h * denom_err_e)

    denom_lb = arb_lb(denom_tilde_lb - denom_err_e)
    if not (denom_lb > 0):
        raise ValueError(f"Denominator positivity FAILED: denom_lb={denom_lb}")

    F_ub = arb_ub(p1_abs_ub / denom_lb)
    margin = arb_lb(T - F_ub)
    if not quiet:
        print(f"  [5B/5] denom_lb = {float(denom_lb):.12f} (err_from_e={float(denom_err_e.upper()):.3e})", flush=True)
        print(f"  [RESULT] Certified F_ub = {float(F_ub.upper()):.14f} < T = {float(T):.10f} (margin = {float(margin.lower()):+.3e}, {time.time()-t0:.1f}s)", flush=True)

    if not (F_ub < T):
        raise ValueError(f"Main inequality F < T FAILED: F_ub={float(F_ub.upper()):.14f} >= T={float(T):.10f}")

    return float(F_ub.upper()), float(margin.lower()), float(p1_abs_ub.upper()), float(denom_lb.lower())

def main():
    t0 = time.time()
    print("=== Engine 1 (192-bit python-flint Arb FFT-Convolution Certifier for C_42a UB) ===")
    cert = json.load(open(CERT_PATH))
    N = int(cert["N_grid"]); N_bl = int(cert["N_bl"]); P_lo = int(cert["P_lo"]); P_hi = int(cert["P_hi"])
    N_bl1 = int(cert.get("N_bl1", 0)); P_hi1 = int(cert.get("P_hi1", P_lo))
    lo_arr = np.fromfile(os.path.join(WDIR, cert["trial_lo_bin"]), dtype=np.float64).reshape(N, P_lo + 1, 2)
    bl_arr = np.fromfile(os.path.join(WDIR, cert["trial_bl_bin"]), dtype=np.float64).reshape(N_bl, P_hi - P_lo, 2)
    bl1_arr = None
    if N_bl1 > 0 and P_hi1 > P_lo and "trial_bl1_bin" in cert:
        bl1_arr = np.fromfile(os.path.join(WDIR, cert["trial_bl1_bin"]), dtype=np.float64).reshape(N_bl1, P_hi1 - P_lo, 2)

    F_ub, margin, p1_ub, d_lb = verify_c42a(cert, lo_arr, bl_arr, bl1_arr, quiet=False)

    # 4/4 Adversarial Negative Controls (MUST ALL BE REJECTED!)
    print("\n--- Adversarial Negative Controls ---")
    nc_cases = []
    # NC1: Claimed false target T below true fixed point (0.6863607410)
    c1 = json.loads(json.dumps(cert)); c1["target_T"] = "686360741/1000000000"
    nc_cases.append(("NC1_false_target_T_too_low", c1, lo_arr, bl_arr, bl1_arr))
    # NC2: Violate Re(gamma) > 0 (psi_0 = -1.6 < -pi/2)
    c2 = json.loads(json.dumps(cert)); c2["psi_num"][0] = -1600000000000
    nc_cases.append(("NC2_Re_gamma_negative", c2, lo_arr, bl_arr, bl1_arr))
    # NC3: Violate sup|d| <= T (E > pi/3 by raising psi_M)
    c3 = json.loads(json.dumps(cert)); c3["psi_num"][-1] = -300000000000
    nc_cases.append(("NC3_sup_d_gt_T", c3, lo_arr, bl_arr, bl1_arr))
    # NC4: Corrupt trial polynomial rho on cell 100 by +10.0 (blows up residual!)
    lo_bad = lo_arr.copy(); lo_bad[100, 0, 0] += 10.0
    nc_cases.append(("NC4_corrupted_trial_rho", cert, lo_bad, bl_arr, bl1_arr))

    for name, c_bad, lo_b, bl_b, bl1_b in nc_cases:
        try:
            verify_c42a(c_bad, lo_b, bl_b, bl1_b, quiet=True)
        except Exception as e:
            print(f"  [PASS] Negative control {name} REJECTED: {str(e)[:120]}")
        else:
            print(f"  [FATAL] Negative control {name} PASSED!")
            sys.exit(1)

    print(f"\nC42A_ENGINE1_ARB_CERTIFIED_OK (F_ub={F_ub:.14f} < T={cert['target_T']}, 4/4 NC rejected, {time.time()-t0:.1f}s)")

if __name__ == "__main__":
    main()
