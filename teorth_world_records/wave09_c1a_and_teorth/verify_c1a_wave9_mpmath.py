import json, time, math, hashlib, argparse
from fractions import Fraction
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import mpmath as mp
from mpmath import iv

mp.mp.dps = 60
iv.dps = 60

OUT_DIR = Path(__file__).resolve().parent

def frac_to_iv(q: Fraction):
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)

def poly_add(p, q):
    n = max(len(p), len(q))
    res = [Fraction(0)] * n
    for i in range(len(p)): res[i] += p[i]
    for i in range(len(q)): res[i] += q[i]
    return res

def build_exact_legendre_monomials(deg):
    P = [[Fraction(1)]]
    if deg >= 1: P.append([Fraction(0), Fraction(1)])
    for k in range(1, deg):
        t1 = [Fraction(0)] + [Fraction(2 * k + 1, k + 1) * c for c in P[k]]
        t2 = [Fraction(-k, k + 1) * c for c in P[k - 1]]
        P.append(poly_add(t1, t2))
    return P

def build_exact_chebyshev_monomials(deg):
    T = [[Fraction(1)]]
    if deg >= 1: T.append([Fraction(0), Fraction(1)])
    for k in range(1, deg):
        t1 = [Fraction(0)] + [Fraction(2) * c for c in T[k]]
        t2 = [-c for c in T[k - 1]]
        T.append(poly_add(t1, t2))
    return T

def invert_exact_lower_tri(L2m):
    n = len(L2m)
    inv = [[Fraction(0)] * n for _ in range(n)]
    for j in range(n):
        inv[j][j] = Fraction(1) / L2m[j][j]
        for i in range(j + 1, n):
            s = sum(L2m[i][k] * inv[k][j] for k in range(j, i))
            inv[i][j] = -s / L2m[i][i]
    return inv

def certified_iv_inverse(A_frac):
    n = len(A_frac)
    A_mp = mp.matrix([[mp.mpf(A_frac[i][j].numerator) / mp.mpf(A_frac[i][j].denominator) for j in range(n)] for i in range(n)])
    R_mp = A_mp ** (-1)
    A_iv = [[frac_to_iv(A_frac[i][j]) for j in range(n)] for i in range(n)]
    R_iv = [[iv.mpf(R_mp[i, j]) for j in range(n)] for i in range(n)]
    rho = mp.mpf(0)
    for i in range(n):
        rs = mp.mpf(0)
        for j in range(n):
            s = iv.mpf(1 if i == j else 0)
            for k in range(n): s -= A_iv[i][k] * R_iv[k][j]
            rs += max(abs(mp.mpf(s.a)), abs(mp.mpf(s.b)))
        if rs > rho: rho = rs
    assert rho < mp.mpf("1e-20"), f"Krawczyk rho={rho}"
    norm_R = max(sum(abs(R_mp[i, j]) for j in range(n)) for i in range(n))
    rad = norm_R * rho / (mp.mpf(1) - rho) * mp.mpf("1.01")
    err_box = iv.mpf([-rad, rad])
    inv_iv = [[R_iv[i][j] + err_box for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            lo = max(mp.mpf(inv_iv[i][j].a), mp.mpf(inv_iv[j][i].a))
            hi = min(mp.mpf(inv_iv[i][j].b), mp.mpf(inv_iv[j][i].b))
            assert lo <= hi
            inv_iv[i][j] = inv_iv[j][i] = iv.mpf([lo, hi])
    return inv_iv

def iv_ldlt_strict_pd(S_iv):
    n = len(S_iv)
    L = [[iv.mpf(0)] * n for _ in range(n)]
    D = [iv.mpf(0)] * n
    min_piv_lo = None
    for j in range(n):
        s = S_iv[j][j]
        for k in range(j):
            Ljk = L[j][k]
            s = s - (Ljk * Ljk) * D[k]
        if s.a <= 0: return False, float(s.a)
        D[j] = s
        sa = mp.mpf(s.a)
        if min_piv_lo is None or sa < min_piv_lo: min_piv_lo = sa
        L[j][j] = iv.mpf(1)
        inv_s = iv.mpf(1) / s
        for i in range(j + 1, n):
            t = S_iv[i][j]
            for k in range(j): t = t - L[i][k] * L[j][k] * D[k]
            L[i][j] = t * inv_s
    return True, float(min_piv_lo)

def precompute_certified_basis_iv(deg, alphas_rat):
    P_mono = build_exact_legendre_monomials(deg)
    T_mono = build_exact_chebyshev_monomials(deg)
    # Independently verify exact Legendre expansions of T_3 and T_5!
    # T_3(u) = (8/5) P_3(u) - (3/5) P_1(u)
    t3_chk = poly_add([Fraction(8, 5) * c for c in P_mono[3]], [Fraction(-3, 5) * c for c in P_mono[1]])
    assert t3_chk == T_mono[3], f"T3 identity mismatch: {t3_chk} vs {T_mono[3]}"
    # T_5(u) = (128/63) P_5(u) - (8/9) P_3(u) - (1/7) P_1(u)
    t5_chk = poly_add(
        poly_add([Fraction(128, 63) * c for c in P_mono[5]], [Fraction(-8, 9) * c for c in P_mono[3]]),
        [Fraction(-1, 7) * c for c in P_mono[1]]
    )
    assert t5_chk == T_mono[5], f"T5 identity mismatch: {t5_chk} vs {T_mono[5]}"

    L2m = [[P_mono[j][m] if m < len(P_mono[j]) else Fraction(0) for m in range(deg + 1)] for j in range(deg + 1)]
    m2L = invert_exact_lower_tri(L2m)
    M_phi_iv = []
    for k in range(deg + 1):
        C_mono = [[Fraction(0)] * (deg + 1) for _ in range(deg + 1)]
        for r, coeff in enumerate(T_mono[k]):
            if coeff == 0: continue
            inv2r = Fraction(1, 1 << r)
            for p in range(r + 1): C_mono[p][r - p] += coeff * math.comb(r, p) * inv2r
        tmp = [[sum(C_mono[p][q] * m2L[q][j] for q in range(deg + 1) if C_mono[p][q] != 0) for j in range(deg + 1)] for p in range(deg + 1)]
        M_phi_iv.append([[frac_to_iv(sum(m2L[p][i] * tmp[p][j] for p in range(deg + 1) if tmp[p][j] != 0)) for j in range(deg + 1)] for i in range(deg + 1)])
    M_psi_iv = []
    for k in range(deg // 2 + 1):
        C_mono = [[Fraction(0)] * (deg + 1) for _ in range(deg + 1)]
        for r, coeff in enumerate(T_mono[2 * k]):
            if coeff == 0: continue
            inv2r = Fraction(1, 1 << r)
            for p in range(r + 1):
                q = r - p; sgn = -1 if (q % 2 == 1) else 1
                C_mono[p][q] += coeff * math.comb(r, p) * sgn * inv2r
        tmp = [[sum(C_mono[p][q] * m2L[q][j] for q in range(deg + 1) if C_mono[p][q] != 0) for j in range(deg + 1)] for p in range(deg + 1)]
        M_psi_iv.append([[frac_to_iv(sum(m2L[p][i] * tmp[p][j] for p in range(deg + 1) if tmp[p][j] != 0)) for j in range(deg + 1)] for i in range(deg + 1)])
    even_idx = list(range(0, deg + 1, 2))
    M_w1_iv, M_w0_iv = [], []
    for al in alphas_rat:
        H = [[Fraction(0)] * (deg + 1) for _ in range(deg + 1)]
        for j in range(deg + 1):
            for k in range(deg + 1):
                if (j + k) % 2 == 0:
                    m = min(j, k)
                    val = Fraction(2 * m * (m + 1), 1) / al + Fraction(1)
                    if j == k: val += al / Fraction(4 * (2 * j + 1))
                    H[j][k] = val
        M_w0_iv.append(certified_iv_inverse(H))
        He = [[H[i][j] for j in even_idx] for i in even_idx]
        He_inv_iv = certified_iv_inverse(He)
        Mw1 = [[iv.mpf(0)] * (deg + 1) for _ in range(deg + 1)]
        for ii, i in enumerate(even_idx):
            for jj, j in enumerate(even_idx): Mw1[i][j] = iv.mpf(2) * He_inv_iv[ii][jj]
        M_w1_iv.append(Mw1)
    return M_phi_iv, M_psi_iv, M_w1_iv, M_w0_iv, P_mono, T_mono

def eval_legendre_and_deriv_iv(coeffs_iv, u_iv):
    n = len(coeffs_iv)
    p0, dp0 = iv.mpf(1), iv.mpf(0)
    res = coeffs_iv[0] * p0; dres = iv.mpf(0)
    if n == 1: return res, dres
    p1, dp1 = u_iv, iv.mpf(1)
    res += coeffs_iv[1] * p1; dres += coeffs_iv[1] * dp1
    for k in range(1, n - 1):
        c1 = iv.mpf(2 * k + 1) / iv.mpf(k + 1)
        c2 = iv.mpf(k) / iv.mpf(k + 1)
        pk1 = c1 * u_iv * p1 - c2 * p0
        dpk1 = c1 * (p1 + u_iv * dp1) - c2 * dp0
        res += coeffs_iv[k + 1] * pk1; dres += coeffs_iv[k + 1] * dpk1
        p0, p1 = p1, pk1; dp0, dp1 = dp1, dpk1
    return res, dres

def rigorous_max_abs_legendre_2nd_order(coeffs_rat):
    if all(c == 0 for c in coeffs_rat):
        return mp.mpf(0)
    c_iv = [frac_to_iv(c) for c in coeffs_rat]
    M2 = mp.mpf(0)
    for r, c in enumerate(coeffs_rat):
        if r >= 2 and c != 0:
            M2 += abs(mp.mpf(c.numerator) / mp.mpf(c.denominator)) * mp.mpf((r - 1) * r * (r + 1) * (r + 2) // 8)
    M2 *= mp.mpf("1.000001")

    N0 = 128
    best_lb = mp.mpf(0)
    for ep in (iv.mpf(-1), iv.mpf(1)):
        v, _ = eval_legendre_and_deriv_iv(c_iv, ep)
        if mp.mpf(abs(v).a) > best_lb: best_lb = mp.mpf(abs(v).a)
    cand = []
    for i in range(N0):
        a = mp.mpf(-1) + mp.mpf(2 * i) / N0
        b = mp.mpf(-1) + mp.mpf(2 * (i + 1)) / N0
        m = (a + b) / 2; hw = (b - a) / 2
        vm, dvm = eval_legendre_and_deriv_iv(c_iv, iv.mpf(m))
        lb = mp.mpf(abs(vm).a)
        if lb > best_lb: best_lb = lb
        ub = max(abs(mp.mpf(vm.a)), abs(mp.mpf(vm.b))) + max(abs(mp.mpf(dvm.a)), abs(mp.mpf(dvm.b))) * hw + mp.mpf("0.5") * M2 * hw * hw
        cand.append((a, b, ub))
    stack = [(a, b) for a, b, ub in cand if ub > best_lb]
    best_ub = best_lb
    iters = 0
    while stack:
        a, b = stack.pop()
        m = (a + b) / 2; hw = (b - a) / 2
        vm, dvm = eval_legendre_and_deriv_iv(c_iv, iv.mpf(m))
        lb = mp.mpf(abs(vm).a)
        if lb > best_lb: best_lb = lb
        ub = max(abs(mp.mpf(vm.a)), abs(mp.mpf(vm.b))) + max(abs(mp.mpf(dvm.a)), abs(mp.mpf(dvm.b))) * hw + mp.mpf("0.5") * M2 * hw * hw
        if ub <= best_lb: continue
        if (ub - best_lb) <= mp.mpf("1e-7") or hw < mp.mpf("1e-8") or iters > 400:
            if ub > best_ub: best_ub = ub
            continue
        stack.append((a, m)); stack.append((m, b))
        iters += 1
    return max(best_ub, best_lb)

def eval_cheb_plus_exp_val_deriv_iv(t_iv, cheb_iv, c0_iv, c1_iv, w_iv, al_iv, neg_odd=False):
    sgn = iv.mpf(-2) if neg_odd else iv.mpf(2)
    s = sgn * t_iv
    n = len(cheb_iv)
    t0, dt0 = iv.mpf(1), iv.mpf(0)
    res = cheb_iv[0] * t0 + c0_iv + c1_iv * t_iv
    dres = c1_iv
    if n > 1:
        t1, dt1 = s, sgn
        res += cheb_iv[1] * t1; dres += cheb_iv[1] * dt1
        for k in range(1, n - 1):
            tk1 = iv.mpf(2) * s * t1 - t0
            dtk1 = iv.mpf(2) * (sgn * t1 + s * dt1) - dt0
            res += cheb_iv[k + 1] * tk1; dres += cheb_iv[k + 1] * dtk1
            t0, t1 = t1, tk1; dt0, dt1 = dt1, dtk1
    for w, al in zip(w_iv, al_iv):
        ex = w * iv.exp(-al * t_iv)
        res += ex; dres -= al * ex
    return res, dres

def antideriv_poly_plus_exp_iv(t_iv, poly_iv, w_iv, al_iv):
    res = iv.mpf(0)
    for k in range(len(poly_iv) - 1, -1, -1):
        res = res * t_iv + poly_iv[k] / iv.mpf(k + 1)
    res = res * t_iv
    for w, al in zip(w_iv, al_iv):
        res -= w * iv.exp(-al * t_iv) / al
    return res

def antideriv_sq_poly_plus_exp_iv(t_iv, poly_iv, w_iv, al_iv):
    n = len(poly_iv)
    p2 = [iv.mpf(0)] * (2 * n - 1)
    for i in range(n):
        if poly_iv[i] == 0: continue
        for j in range(n):
            if poly_iv[j] != 0: p2[i + j] += poly_iv[i] * poly_iv[j]
    res = iv.mpf(0)
    for k in range(len(p2) - 1, -1, -1):
        res = res * t_iv + p2[k] / iv.mpf(k + 1)
    res = res * t_iv
    for w, al in zip(w_iv, al_iv):
        exp_at = iv.exp(-al * t_iv)
        inv_al = iv.mpf(1) / al
        Ik = -exp_at * inv_al
        cross = poly_iv[0] * Ik
        tk = iv.mpf(1)
        for k in range(1, n):
            tk = tk * t_iv
            Ik = (-tk * exp_at + iv.mpf(k) * Ik) * inv_al
            if poly_iv[k] != 0: cross += poly_iv[k] * Ik
        res += iv.mpf(2) * w * cross
    M = len(w_iv)
    for m in range(M):
        for r in range(M):
            s_al = al_iv[m] + al_iv[r]
            res -= (w_iv[m] * w_iv[r]) * iv.exp(-s_al * t_iv) / s_al
    return res

def rigorous_int_pos_taylor2_iv(cheb_rat, c0_rat, c1_rat, mono_rat, w_rat, al_rat, neg_odd=False, power=1):
    act = [(w, al) for w, al in zip(w_rat, al_rat) if w > 0]
    w_a = [frac_to_iv(x[0]) for x in act]
    al_a = [frac_to_iv(x[1]) for x in act]
    w_mp = [mp.mpf(x[0].numerator) / mp.mpf(x[0].denominator) for x in act]
    al_mp = [mp.mpf(x[1].numerator) / mp.mpf(x[1].denominator) for x in act]

    cheb_iv = [frac_to_iv(c) for c in cheb_rat]
    c0_iv = frac_to_iv(c0_rat); c1_iv = frac_to_iv(c1_rat)
    poly_iv = [frac_to_iv(c) for c in mono_rat]

    M2_poly = mp.mpf(0)
    for k, c in enumerate(cheb_rat):
        if k >= 2 and c != 0:
            M2_poly += mp.mpf(4 * k * k * (k * k - 1)) / mp.mpf(3) * abs(mp.mpf(c.numerator) / mp.mpf(c.denominator))
    M2_poly *= mp.mpf("1.000001")

    edges = []
    for i in range(32): edges.append(mp.mpf(i) / 4096)          # [0, 1/128] ultra fine for exp(-950t)
    for i in range(16, 64): edges.append(mp.mpf(i) / 2048)      # [1/128, 1/32]
    for i in range(16, 257): edges.append(mp.mpf(i) / 512)      # [1/32, 1/2]

    stack = [(edges[i], edges[i + 1]) for i in range(len(edges) - 1)]
    pos_segs = []
    straddle_ub = iv.mpf(0)
    area_tol = mp.mpf("2e-8") if power == 1 else mp.mpf("2e-9")
    splits = 0

    while stack:
        a, b = stack.pop()
        m = (a + b) / 2; hw = (b - a) / 2
        M2_exp = mp.mpf(0)
        for wm, alm in zip(w_mp, al_mp):
            M2_exp += wm * alm * alm * mp.exp(-alm * a)
        M2_box = M2_poly + M2_exp * mp.mpf("1.000001")
        fm, dfm = eval_cheb_plus_exp_val_deriv_iv(iv.mpf(m), cheb_iv, c0_iv, c1_iv, w_a, al_a, neg_odd=neg_odd)
        d_abs = max(abs(mp.mpf(dfm.a)), abs(mp.mpf(dfm.b)))
        rad = d_abs * hw + mp.mpf("0.5") * M2_box * hw * hw
        f_lo = mp.mpf(fm.a) - rad; f_hi = mp.mpf(fm.b) + rad
        if f_hi <= 0: continue
        if f_lo >= 0:
            pos_segs.append((a, b))
            continue
        ub = f_hi * f_hi if power == 2 else f_hi
        contrib = (b - a) * ub
        if contrib <= area_tol or hw <= mp.mpf("1e-8") or splits > 1500:
            straddle_ub += iv.mpf([0, contrib])
            continue
        stack.append((a, m)); stack.append((m, b))
        splits += 1

    pos_segs.sort(key=lambda ab: ab[0])
    merged = []
    for a, b in pos_segs:
        if merged and merged[-1][1] == a: merged[-1] = (merged[-1][0], b)
        else: merged.append((a, b))

    total = straddle_ub
    for a, b in merged:
        a_iv, b_iv = iv.mpf(a), iv.mpf(b)
        if power == 1:
            seg = antideriv_poly_plus_exp_iv(b_iv, poly_iv, w_a, al_a) - antideriv_poly_plus_exp_iv(a_iv, poly_iv, w_a, al_a)
        else:
            seg = antideriv_sq_poly_plus_exp_iv(b_iv, poly_iv, w_a, al_a) - antideriv_sq_poly_plus_exp_iv(a_iv, poly_iv, w_a, al_a)
        total += seg
    return total

_GLOBAL_BASIS = None

def _init_worker(deg, alphas_str):
    global _GLOBAL_BASIS
    mp.mp.dps = 60; iv.dps = 60
    _GLOBAL_BASIS = precompute_certified_basis_iv(deg, [Fraction(s) for s in alphas_str])

def add_rank2_iv(Q, z_rat, v_rat):
    n = len(z_rat)
    nz_z = [(i, frac_to_iv(z)) for i, z in enumerate(z_rat) if z != 0]
    for r, vr in enumerate(v_rat):
        if vr == 0: continue
        vr_iv = frac_to_iv(vr)
        for i, zi_iv in nz_z:
            # Adds z[i]*v[r] to (i, r) and (r, i) -> upper triangle only!
            prod = zi_iv * vr_iv
            if i == r:
                Q[i][i] += iv.mpf(2) * prod
            elif i < r:
                Q[i][r] += prod
            else:
                Q[r][i] += prod

def verify_single_cert(cert):
    t0 = time.time()
    M_phi_iv, M_psi_iv, M_w1_iv, M_w0_iv, P_mono, T_mono = _GLOBAL_BASIS
    deg = cert["deg"]; n = deg + 1
    muL = Fraction(cert["muL"]); muU = Fraction(cert["muU"])
    t3L = Fraction(cert["t3L"]); t3U = Fraction(cert["t3U"])
    t5L = Fraction(cert["t5L"]); t5U = Fraction(cert["t5U"])
    mu_m = (muL + muU) / 2; d_mu = (muU - muL) / 2
    t3_m = (t3L + t3U) / 2; d_t3 = (t3U - t3L) / 2
    t5_m = (t5L + t5U) / 2; d_t5 = (t5U - t5L) / 2

    alphas_rat = [Fraction(s) for s in cert["alphas"]]
    a_rat = [Fraction(s) for s in cert["a"]]
    b_rat = [Fraction(s) for s in cert["b"]]
    w1_rat = [Fraction(s) for s in cert["w1"]]
    w0_rat = [Fraction(s) for s in cert["w0"]]
    alp_rat = [Fraction(s) for s in cert["alp"]]
    use_t3 = bool(cert["use_t3"])
    use_t5 = bool(cert["use_t5"])
    eta3_rat = [Fraction(s) for s in cert["eta3"]] if use_t3 else [Fraction(0)] * n
    eta5_rat = [Fraction(s) for s in cert["eta5"]] if use_t5 else [Fraction(0)] * n
    lam1_rat = Fraction(cert["lam1"]); mu0_rat = Fraction(cert["mu0"])
    gamma_rat = Fraction(cert["gamma"]); L_rat = Fraction(cert["L"])
    assert all(w >= 0 for w in w1_rat) and all(w >= 0 for w in w0_rat) and all(al > 0 for al in alphas_rat)

    Q = [[iv.mpf(0)] * n for _ in range(n)]
    for k, ak in enumerate(a_rat):
        if ak == 0: continue
        ak_iv = frac_to_iv(ak); Mk = M_phi_iv[k]
        for i in range(n):
            for j in range(i, n): Q[i][j] += ak_iv * Mk[i][j]
    for k, bk in enumerate(b_rat):
        if bk == 0: continue
        bk_iv = frac_to_iv(bk); Mk = M_psi_iv[k]
        for i in range(n):
            for j in range(i, n): Q[i][j] += bk_iv * Mk[i][j]
    for m, wm in enumerate(w1_rat):
        if wm == 0: continue
        wm_iv = frac_to_iv(wm); Mk = M_w1_iv[m]
        for i in range(n):
            for j in range(i, n): Q[i][j] += wm_iv * Mk[i][j]
    for m, wm in enumerate(w0_rat):
        if wm == 0: continue
        wm_iv = frac_to_iv(wm); Mk = M_w0_iv[m]
        for i in range(n):
            for j in range(i, n): Q[i][j] += wm_iv * Mk[i][j]

    z1_rat = [Fraction(0)] * n; z1_rat[0] = -mu_m; z1_rat[1] = Fraction(1, 4)
    add_rank2_iv(Q, z1_rat, alp_rat)
    if use_t3:
        z3_rat = [Fraction(0)] * n; z3_rat[0] = -t3_m; z3_rat[1] = Fraction(-3, 5); z3_rat[3] = Fraction(8, 5)
        add_rank2_iv(Q, z3_rat, eta3_rat)
    if use_t5:
        z5_rat = [Fraction(0)] * n; z5_rat[0] = -t5_m; z5_rat[1] = Fraction(-1, 7); z5_rat[3] = Fraction(-8, 9); z5_rat[5] = Fraction(128, 63)
        add_rank2_iv(Q, z5_rat, eta5_rat)

    Q[0][0] -= frac_to_iv(L_rat)
    for i in range(n):
        for j in range(i): Q[i][j] = Q[j][i]

    is_pd, min_piv = iv_ldlt_strict_pd(Q)
    assert is_pd, f"Cell {cert['idx']} FAILED 60-digit outward LDL^T! min_piv={min_piv}"

    # Rigorous coupled infinity norm R_max >= max_{u in [-1,1]} (d_mu |alp| + d_t3 |eta3| + d_t5 |eta5|)
    # = max_{s3, s5 in {+-1}} max_u |d_mu*alp + s3*d_t3*eta3 + s5*d_t5*eta5|
    p1 = [d_mu * c for c in alp_rat]
    if not use_t3 and not use_t5:
        combos = [p1]
    elif use_t3 and not use_t5:
        p2 = [d_t3 * c for c in eta3_rat]
        combos = [[p1[r] + s2 * p2[r] for r in range(n)] for s2 in (1, -1)]
    elif not use_t3 and use_t5:
        p3 = [d_t5 * c for c in eta5_rat]
        combos = [[p1[r] + s3 * p3[r] for r in range(n)] for s3 in (1, -1)]
    else:
        p2 = [d_t3 * c for c in eta3_rat]
        p3 = [d_t5 * c for c in eta5_rat]
        combos = [[p1[r] + s2 * p2[r] + s3 * p3[r] for r in range(n)] for s2 in (1, -1) for s3 in (1, -1)]

    R_max_hi = max(rigorous_max_abs_legendre_2nd_order(cmb) for cmb in combos)

    p_pos_mono = [Fraction(0)] * n; p_neg_mono = [Fraction(0)] * n
    for k, ak in enumerate(a_rat):
        for r, c in enumerate(T_mono[k]):
            if c != 0:
                term = ak * c * (1 << r)
                p_pos_mono[r] += term
                p_neg_mono[r] += (-term if (r % 2 == 1) else term)
    p_pos_mono[0] -= lam1_rat; p_pos_mono[1] -= gamma_rat
    p_neg_mono[0] -= lam1_rat; p_neg_mono[1] += gamma_rat

    b_cheb_full = [Fraction(0)] * n; q_mono = [Fraction(0)] * n
    for k, bk in enumerate(b_rat):
        b_cheb_full[2 * k] = bk
        for r, c in enumerate(T_mono[2 * k]):
            if c != 0: q_mono[r] += bk * c * (1 << r)
    q_mono[0] -= mu0_rat

    w_psi_rat = [w1 + w0 for w1, w0 in zip(w1_rat, w0_rat)]

    A_iv = rigorous_int_pos_taylor2_iv(a_rat, -lam1_rat, -gamma_rat, p_pos_mono, w1_rat, alphas_rat, neg_odd=False, power=1) + \
           rigorous_int_pos_taylor2_iv(a_rat, -lam1_rat, gamma_rat, p_neg_mono, w1_rat, alphas_rat, neg_odd=True, power=1)
    B_sq_iv = iv.mpf(2) * rigorous_int_pos_taylor2_iv(b_cheb_full, -mu0_rat, Fraction(0), q_mono, w_psi_rat, alphas_rat, neg_odd=False, power=2)
    B_iv = iv.sqrt(B_sq_iv)

    G_max_rat = max(2 * gamma_rat * muL, 2 * gamma_rat * muU)
    rhs_iv = frac_to_iv(L_rat - lam1_rat - mu0_rat - G_max_rat) - iv.mpf(2) * iv.mpf([R_max_hi, R_max_hi])
    assert rhs_iv.a > 0, f"Cell {cert['idx']} rhs_iv <= 0: {rhs_iv}"

    sqrt_M_iv = (iv.mpf(2) * rhs_iv) / (B_iv + iv.sqrt(B_iv * B_iv + iv.mpf(4) * A_iv * rhs_iv))
    M_lb_iv = sqrt_M_iv * sqrt_M_iv
    return {
        "idx": cert["idx"], "dim": cert["dim"],
        "muL": cert["muL"], "muU": cert["muU"],
        "t3L": cert["t3L"], "t3U": cert["t3U"],
        "t5L": cert["t5L"], "t5U": cert["t5U"],
        "strict_pd_60dps_iv_ldlt": is_pd, "min_pivot_lo_float": min_piv,
        "R_max_rigorous_ub": float(R_max_hi),
        "M_lb_lo": mp.nstr(mp.mpf(M_lb_iv.a), 25),
        "M_lb_hi": mp.nstr(mp.mpf(M_lb_iv.b), 25),
        "M_lb_lo_float": float(M_lb_iv.a),
        "verify_sec": round(time.time() - t0, 3)
    }

def verify_exact_3d_cover(certs):
    boxes = []
    vol = Fraction(0)
    for c in certs:
        b = (Fraction(c["muL"]), Fraction(c["muU"]), Fraction(c["t3L"]), Fraction(c["t3U"]), Fraction(c["t5L"]), Fraction(c["t5U"]))
        assert Fraction(0) <= b[0] < b[1] <= Fraction(1, 4)
        assert Fraction(-1) <= b[2] < b[3] <= Fraction(1)
        assert Fraction(-1) <= b[4] < b[5] <= Fraction(1)
        vol += (b[1] - b[0]) * (b[3] - b[2]) * (b[5] - b[4])
        boxes.append(b)
    assert vol == Fraction(1, 1), f"3D box cover volume {vol} != 1!"
    for i in range(len(boxes)):
        aL, aU, bL, bU, cL, cU = boxes[i]
        for j in range(i + 1, len(boxes)):
            xL, xU, yL, yU, zL, zU = boxes[j]
            if aL < xU and xL < aU and bL < yU and yL < bU and cL < zU and zL < cU:
                raise AssertionError(f"Overlapping boxes {i} and {j}!")
    return True

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert", default=str(OUT_DIR / "c1a_wave9_certs.json"))
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--shard", default=None, help="k/N (0-indexed shard k of N)")
    ap.add_argument("--out", default=str(OUT_DIR / "c1a_wave9_mpmath_verified.json"))
    args = ap.parse_args()

    t_all = time.time()
    raw_bytes = Path(args.cert).read_bytes()
    sha = hashlib.sha256(raw_bytes).hexdigest()
    data = json.loads(raw_bytes)
    certs = data["certificates"]

    # Always verify full exact 3D cover!
    assert verify_exact_3d_cover(certs)
    print(f"Exact 3D cover of [0,1/4] x [-1,1] x [-1,1] verified: {len(certs)} boxes, vol=1, pairwise disjoint!", flush=True)

    if args.shard:
        k_sh, n_sh = map(int, args.shard.split("/"))
        sub_certs = [c for i, c in enumerate(certs) if i % n_sh == k_sh]
    else:
        sub_certs = certs

    with ProcessPoolExecutor(max_workers=args.workers, initializer=_init_worker, initargs=(data["deg"], certs[0]["alphas"])) as ex:
        receipts = list(ex.map(verify_single_cert, sub_certs))
    receipts.sort(key=lambda r: r["idx"])

    if args.shard:
        Path(args.out).write_text(json.dumps({"certs_sha256": sha, "shard": args.shard, "verify_sec": round(time.time() - t_all, 3), "interval_receipts": receipts}, indent=2))
        min_r = min(receipts, key=lambda r: mp.mpf(r["M_lb_lo"]))
        print(f"Shard {args.shard} verified {len(receipts)} cells in {time.time()-t_all:.1f}s | shard min={min_r['M_lb_lo']} (idx={min_r['idx']})", flush=True)
    else:
        min_r = min(receipts, key=lambda r: mp.mpf(r["M_lb_lo"]))
        min_lo_mp = mp.mpf(min_r["M_lb_lo"])
        floor_rat = Fraction(int(mp.floor(min_lo_mp * 10**9)), 10**9)

        print("==================================================================")
        print("INDEPENDENT 60-DIGIT OUTWARD mpmath.iv + 2ND-ORDER TAYLOR VERIFIER")
        print("==================================================================")
        print(f"Verified ALL {len(receipts)} exact 3D cover cells in {time.time()-t_all:.2f}s")
        print(f"ALL 60-digit outward LDL^T PD checks passed: {all(r['strict_pd_60dps_iv_ldlt'] for r in receipts)}")
        print(f"Binding cell: idx={min_r['idx']} dim={min_r['dim']} mu=[{min_r['muL']},{min_r['muU']}] t3=[{min_r['t3L']},{min_r['t3U']}] t5=[{min_r['t5L']},{min_r['t5U']}]")
        print(f"CERTIFIED RIGOROUS CONTINUOUS LOWER BOUND: C1a >= {min_r['M_lb_lo']}")
        print(f"CERTIFIED RATIONAL FLOOR: C1a >= {floor_rat} = {float(floor_rat):.9f}")

        # Adversarial check on AE witness!
        import numpy as np
        ae_path = OUT_DIR.parent.parent / "quick_wins_20261212" / "colab_alphaevolve" / "c1a_ub_best.npy"
        ae_a = np.load(ae_path)
        n_ae = len(ae_a); dx_ae = 0.5 / n_ae; xc_ae = -0.25 + (np.arange(n_ae) + 0.5) * dx_ae
        w_ae = ae_a / np.sum(ae_a)
        mu_ae = float(np.dot(xc_ae, w_ae))
        if mu_ae < 0: w_ae = w_ae[::-1]; mu_ae = -mu_ae
        u_ae = 4.0 * xc_ae
        t3_ae = float(np.dot(4*u_ae**3 - 3*u_ae, w_ae))
        t5_ae = float(np.dot(16*u_ae**5 - 20*u_ae**3 + 5*u_ae, w_ae))
        M_ae = float(np.max(np.convolve(w_ae, w_ae) / dx_ae))
        match_c = next(c for c in certs if float(Fraction(c["muL"])) <= mu_ae <= float(Fraction(c["muU"]))
                       and float(Fraction(c["t3L"])) <= t3_ae <= float(Fraction(c["t3U"]))
                       and float(Fraction(c["t5L"])) <= t5_ae <= float(Fraction(c["t5U"])))
        match_r = next(r for r in receipts if r["idx"] == match_c["idx"])
        print(f"ADVERSARIAL AE WITNESS: mu={mu_ae:.5f}, t3={t3_ae:+.5f}, t5={t5_ae:+.5f} (idx={match_c['idx']}, dim={match_c['dim']}) | true M={M_ae:.8f} >= cert LB={match_r['M_lb_lo_float']:.8f} -> PASS!")
        assert M_ae > match_r["M_lb_lo_float"]

        out_rec = {
            "verifier": "Independent 60-digit outward mpmath.iv + Krawczyk H_alpha^-1 + outward LDL^T + coupled-norm 2nd-order Taylor + exact elementary antiderivatives (ZERO quadrature error)",
            "certs_sha256": sha, "n_cells": len(receipts),
            "coverage": "[0, 1/4] x [-1, 1] x [-1, 1] exact gapless 3D box partition (vol=1, pairwise disjoint interiors)",
            "all_strict_pd_passed": all(r["strict_pd_60dps_iv_ldlt"] for r in receipts),
            "binding_cell_idx": min_r["idx"], "binding_cell_dim": min_r["dim"],
            "binding_box": {"mu": [min_r["muL"], min_r["muU"]], "t3": [min_r["t3L"], min_r["t3U"]], "t5": [min_r["t5L"], min_r["t5U"]]},
            "binding_min_pivot_lo": min_r["min_pivot_lo_float"],
            "binding_R_max_rigorous_ub": min_r["R_max_rigorous_ub"],
            "C1a_certified_lower_bound_lo": min_r["M_lb_lo"], "C1a_certified_lower_bound_hi": min_r["M_lb_hi"],
            "C1a_certified_rational_floor": str(floor_rat), "C1a_certified_decimal_floor": f"{float(floor_rat):.9f}",
            "beats_wave7_1_327245610": bool(min_lo_mp > mp.mpf("1.327245610")),
            "beats_aetheio_pr463_1_3113": bool(min_lo_mp > mp.mpf("1.3113")),
            "adversarial_ae_witness": {"mu": mu_ae, "t3": t3_ae, "t5": t5_ae, "true_M": M_ae, "cell_idx": match_c["idx"], "cert_lb": match_r["M_lb_lo_float"], "passed": True},
            "verify_sec": round(time.time() - t_all, 3), "interval_receipts": receipts,
        }
        Path(args.out).write_text(json.dumps(out_rec, indent=2))
        print(f"Saved {args.out}!")
