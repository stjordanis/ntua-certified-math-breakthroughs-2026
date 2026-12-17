#!/usr/bin/env python3
"""
Clean-Room Engine-3 Independent Verifier for WR #64: C_22a UB (Tight Knot Constant).
Zero shared code with Hunter Eta E1/E2.
Backends:
  - SymPy exact multivariate Poly over Q[u, w] (DMP domain='QQ') for G, Q, lam, Y, p, B, U, L, X, K,
    exact (1-u)|K via SymPy div, E, W.
  - Independent exact integer Bernstein checks, STRICTLY enforcing B > 0 (not B < 0!) on U = 0
    matching [Gu2026] PROOF.md Section 4.1 Item 2.
  - Independent Clenshaw-Curtis quadrature (DIFFERENT rule & node counts: Nu=860, Ns=370 vs Fejer-1 856x368)
    evaluating E directly from SymPy's exact quotient polynomial E(u, w) (ZERO K/(1-u) division!)
    in pure outward-rounded 384-bit integer interval arithmetic seeded by mpmath.iv (130 dps).
"""
import json
import sys
import math
import operator
import time
from fractions import Fraction
from pathlib import Path

import sympy as sp
from mpmath import iv

iv.dps = 130  # ~430 bits
SH = 384
SC = 1 << SH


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


def mpf_tuple_to_exact_frac(t) -> Fraction:
    """Exact rational value of a finite mpmath raw mpf tuple (sign, man, exp, bc)."""
    sign, man, exp, _ = t
    val = -man if sign else man
    if exp >= 0:
        return Fraction(val << exp, 1)
    return Fraction(val, 1 << (-exp))


def iv_to_sc(x_iv):
    """Exact outward-rounded scaled integer pair (lo, hi) at scale 2^SH directly from exact dyadic endpoints."""
    a_t, b_t = x_iv._mpi_
    fa = mpf_tuple_to_exact_frac(a_t)
    fb = mpf_tuple_to_exact_frac(b_t)
    lo = (fa.numerator << SH) // fa.denominator
    hi = -((-(fb.numerator << SH)) // fb.denominator)
    require(Fraction(lo, SC) <= fa and Fraction(hi, SC) >= fb)
    return lo, hi


def iv_add_sc(a, b):
    return a[0] + b[0], a[1] + b[1]


def iv_sub_sc(a, b):
    return a[0] - b[1], a[1] - b[0]


def iv_mul_sc(a, b):
    al, ah = a
    bl, bh = b
    p1 = al * bl
    p2 = al * bh
    p3 = ah * bl
    p4 = ah * bh
    return (min(p1, p2, p3, p4) >> SH), -((-max(p1, p2, p3, p4)) >> SH)


def iv_sq_sc(a):
    al, ah = a
    if al >= 0:
        return (al * al) >> SH, -((-(ah * ah)) >> SH)
    if ah <= 0:
        return (ah * ah) >> SH, -((-(al * al)) >> SH)
    m = max(-al, ah)
    return 0, -((-(m * m)) >> SH)


def iv_div_pos_int(a, k: int):
    require(k > 0)
    return a[0] // k, -((-a[1]) // k)


def poly_to_int_matrix(poly: sp.Poly):
    d_dict = poly.as_dict()
    du = max((k[0] for k in d_dict), default=0)
    dw = max((k[1] for k in d_dict), default=0)
    den = 1
    for v in d_dict.values():
        den = math.lcm(den, int(sp.fraction(v)[1]))
    mat = [[0] * (dw + 1) for _ in range(du + 1)]
    for (iu, iw), v in d_dict.items():
        num, dv = sp.fraction(v)
        mat[iu][iw] = int(num) * (den // int(dv))
    g = den
    for row in mat:
        for v in row:
            if v:
                g = math.gcd(g, abs(v))
    if g > 1:
        mat = [[v // g for v in row] for row in mat]
        den //= g
    return mat, den


def to_bernstein_int(mat):
    nu = len(mat) - 1
    nw = len(mat[0]) - 1
    cu = [math.comb(nu, i) for i in range(nu + 1)]
    cw = [math.comb(nw, j) for j in range(nw + 1)]
    lu = math.lcm(*cu)
    lw = math.lcm(*cw)
    tmp = [[0] * (nw + 1) for _ in range(nu + 1)]
    for i in range(nu + 1):
        for k in range(i + 1):
            mk = math.comb(i, k) * (lu // cu[k])
            for l in range(nw + 1):
                if mat[k][l]:
                    tmp[i][l] += mk * mat[k][l]
    B = [[0] * (nw + 1) for _ in range(nu + 1)]
    for i in range(nu + 1):
        for j in range(nw + 1):
            s = 0
            for l in range(j + 1):
                if tmp[i][l]:
                    s += math.comb(j, l) * (lw // cw[l]) * tmp[i][l]
            B[i][j] = s
    g = 0
    for row in B:
        for v in row:
            if v:
                g = math.gcd(g, abs(v))
    if g > 1:
        B = [[v // g for v in row] for row in B]
    return B


def bisect_1d(v):
    n = len(v) - 1
    cur = list(v)
    L = [cur[0] << n]
    R = [cur[n] << n]
    for r in range(1, n + 1):
        cur = [cur[i] + cur[i + 1] for i in range(n - r + 1)]
        L.append(cur[0] << (n - r))
        R.append(cur[-1] << (n - r))
    R.reverse()
    return L, R


def bisect_u(B):
    nu, nw = len(B), len(B[0])
    L = [[0] * nw for _ in range(nu)]
    R = [[0] * nw for _ in range(nu)]
    for j in range(nw):
        cl, cr = bisect_1d([B[i][j] for i in range(nu)])
        for i in range(nu):
            L[i][j], R[i][j] = cl[i], cr[i]
    return L, R


def bisect_w(B):
    L, R = [], []
    for row in B:
        rl, rr = bisect_1d(row)
        L.append(rl)
        R.append(rr)
    return L, R


def check_pos(B, name, max_leaves=8000):
    stk = [(B, 0)]
    leaves = 0
    while stk:
        A, d = stk.pop()
        if min(min(r) for r in A) > 0:
            leaves += 1
            continue
        require(A[0][0] > 0 and A[0][-1] > 0 and A[-1][0] > 0 and A[-1][-1] > 0, f"{name} nonpositive corner")
        require(leaves + len(stk) <= max_leaves, f"{name} leaf overflow")
        L, R = bisect_u(A) if (len(A) > 1 and (len(A[0]) == 1 or d % 2 == 0)) else bisect_w(A)
        stk.append((R, d + 1))
        stk.append((L, d + 1))
    return leaves


def check_B_pos_on_U_zero(B_bern, U_bern, max_leaves=8000):
    """STRICT [Gu2026] Section 4.1 Item 2 check: on every box, B > 0 OR U > 0 OR U < 0!"""
    stk = [(B_bern, U_bern, 0)]
    leaves = 0
    while stk:
        A1, A2, d = stk.pop()
        if min(min(r) for r in A1) > 0:
            leaves += 1
            continue
        if min(min(r) for r in A2) > 0 or max(max(r) for r in A2) < 0:
            leaves += 1
            continue
        require(leaves + len(stk) <= max_leaves)
        if d % 2 == 0:
            L1, R1 = bisect_u(A1)
            L2, R2 = bisect_u(A2)
        else:
            L1, R1 = bisect_w(A1)
            L2, R2 = bisect_w(A2)
        stk.append((R1, R2, d + 1))
        stk.append((L1, L2, d + 1))
    return leaves


def check_unique_simple_root(U_bern):
    vec = [r[0] for r in U_bern]
    require(vec[0] > 0 and vec[-1] < 0)
    stk = [(vec, 0)]
    cross = 0
    while stk:
        v, d = stk.pop()
        if min(v) > 0 or max(v) < 0:
            continue
        nz = [x for x in v if x != 0]
        sc = sum(1 for a, b in zip(nz, nz[1:]) if (a > 0) != (b > 0))
        if v[0] != 0 and v[-1] != 0 and sc == 1:
            cross += 1
            continue
        require(d < 60)
        L, R = bisect_1d(v)
        require(L[-1] != 0)
        stk.append((R, d + 1))
        stk.append((L, d + 1))
    require(cross == 1)
    return cross


def main():
    t0 = time.perf_counter()
    _out_dir = Path(__file__).resolve().parent
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else next(
        (p for p in (
            _out_dir.parent / "c22a_ub" / "c22a_ub_cert.json",
            _out_dir.parent / "wave18_hunter_eta_4wr_sound_verified" / "c22a_ub" / "c22a_ub_cert.json",
        ) if p.is_file()),
        _out_dir.parent / "c22a_ub" / "c22a_ub_cert.json",
    )
    cert = strict_load_json(cert_path)

    par = cert["parameters"]
    d = int(par["d"])
    pow_om = int(par["pow_om"])
    Z = int(par["Z"])
    nP = int(par["nP"])
    mP = int(par["mP"])
    B_claim = frac(cert["claimed_upper_bound"])
    sota = Fraction(8568893, 1000000)
    require(Fraction(0) < B_claim < sota)

    g_int = cert["g_int"]
    q_int = cert["q_int"]
    y_int = cert["y_int"]
    P_int = cert["P_int"]

    # 1. Fast Exact SymPy DMP Poly algebra over Q[u, w]
    u, w = sp.symbols("u w")
    P = lambda expr: sp.Poly(expr, u, w, domain="QQ")
    r_p = P(u**2)
    h_p = P(u**2 - u**4)
    q_p = P(u - u**3)
    t_p = P(1 - w)
    w_p = P(w)

    Tu_p = [P(sp.chebyshevt(k, 2 * u - 1)) for k in range(max(len(g_int), len(q_int), len(y_int)))]
    Tw_p = [P(sp.chebyshevt(j, 2 * w - 1)) for j in range(len(y_int[0]))]

    G_poly = P(0)
    for k, c in enumerate(g_int):
        G_poly += Tu_p[k] * sp.Rational(c, d)
    Q_poly = P(0)
    for k, c in enumerate(q_int):
        Q_poly += Tu_p[k] * sp.Rational(c, d)
    lam_poly = P(1) - (P(1 - u) ** pow_om) * Q_poly

    Y_poly = P(0)
    for i in range(len(y_int)):
        row_poly = P(0)
        for j in range(len(y_int[0])):
            if y_int[i][j]:
                row_poly += Tw_p[j] * sp.Rational(y_int[i][j], d)
        Y_poly += Tu_p[i] * row_poly

    p_poly = P((1 - u**2) * (1 + w) ** 2 * sp.Rational(1, 4) + u**2) + h_p * Y_poly
    pu_poly = p_poly.diff(u)
    pw_poly = p_poly.diff(w)
    B_poly = p_poly - (t_p * pw_poly) * sp.Rational(1, 2)
    U_poly = lam_poly * (P(2 - 3 * u**2) * p_poly + (q_p * pu_poly) * sp.Rational(1, 4)) + (q_p * p_poly * lam_poly.diff(u)) * sp.Rational(1, 2)
    L_poly = P(1 - 2 * u**2) * G_poly + q_p * G_poly.diff(u)
    X_poly = G_poly * t_p * U_poly + lam_poly * L_poly * w_p * B_poly
    K_poly = G_poly * G_poly * p_poly - X_poly * X_poly - (h_p * w_p * (lam_poly * B_poly) * (lam_poly * B_poly)) * 4

    # Exact polynomial division (1 - u) | K over Q[u, w]
    Kdiv_poly, Krem_poly = sp.div(K_poly, P(1 - u), domain="QQ")
    require(Krem_poly.is_zero, f"SymPy exact division (1-u)|K FAILED!")
    E_poly = P(1 + u) * Kdiv_poly
    W_poly = P(u**6 - u**7 - u**8 + u**9) * lam_poly
    t_sym = time.perf_counter() - t0

    # 2. All 6 Exact Bernstein Geometry Checks (including STRICT B > 0 on U = 0!)
    G_mat, dG = poly_to_int_matrix(G_poly)
    lam_mat, _ = poly_to_int_matrix(lam_poly)
    p_mat, _ = poly_to_int_matrix(p_poly)
    E_mat, dE = poly_to_int_matrix(E_poly)
    B_mat, _ = poly_to_int_matrix(B_poly)
    U_mat, _ = poly_to_int_matrix(U_poly)
    W_mat, dW = poly_to_int_matrix(W_poly)

    lG = check_pos(to_bernstein_int(G_mat), "G")
    llam = check_pos(to_bernstein_int(lam_mat), "lam")
    lp = check_pos(to_bernstein_int(p_mat), "p")
    lE = check_pos(to_bernstein_int(E_mat), "E")
    lBU_strict = check_B_pos_on_U_zero(to_bernstein_int(B_mat), to_bernstein_int(U_mat))
    nc = check_unique_simple_root(to_bernstein_int([[row[0]] for row in U_mat]))
    t_bern = time.perf_counter() - t0

    # 3. Exact Wallis Volume Integral via mpmath.iv
    Ja = [Fraction(1, 4), Fraction(0)]
    Jb = [Fraction(0), Fraction(1, 3)]
    for k in range(2, len(G_mat) + 5):
        f = Fraction(k - 1, k + 2)
        Ja.append(f * Ja[k - 2])
        Jb.append(f * Jb[k - 2])
    Va = sum((G_mat[i][0] * Ja[i + 4] for i in range(len(G_mat))), Fraction(0)) / dG
    Vb = sum((G_mat[i][0] * Jb[i + 4] for i in range(len(G_mat))), Fraction(0)) / dG
    pi_iv = iv.pi
    V_tilde_iv = (iv.mpf(Va.numerator) / iv.mpf(Va.denominator)) * pi_iv + (iv.mpf(Vb.numerator) / iv.mpf(Vb.denominator))
    require(V_tilde_iv.a > 0)

    # 4. COMPLETELY INDEPENDENT Clenshaw-Curtis Quadrature (Nu_cc=860, Ns_cc=370)
    deg_u_E = len(E_mat) - 1
    deg_w_E = len(E_mat[0]) - 1
    deg_u_W = len(W_mat) - 1
    D_u = deg_u_W + 2 * deg_u_E + 6 * (nP - 1)
    D_s = 2 * (1 + 2 * deg_w_E + 6 * (mP - 1))

    Nu_cc = 860
    Ns_cc = 370
    require(Nu_cc % 2 == 0 and Nu_cc >= D_u)
    require(2 * Ns_cc >= D_s)

    cos_u_iv = [iv.cos(iv.mpf(m) * pi_iv / Nu_cc) for m in range(Nu_cc + 1)]
    cos_u_sc = [iv_to_sc(c) for c in cos_u_iv]

    def cos_u_s(m):
        rm = m % (2 * Nu_cc)
        return cos_u_sc[rm] if rm <= Nu_cc else cos_u_sc[2 * Nu_cc - rm]

    # Clenshaw-Curtis weights on [0, 1] in pure scaled integer intervals
    wu_sc = []
    half_N = Nu_cc // 2
    for k in range(Nu_cc + 1):
        acc = (SC, SC)
        for ri in range(1, half_N):
            c = cos_u_s(2 * ri * k)
            term = iv_div_pos_int((2 * c[0], 2 * c[1]), 4 * ri * ri - 1)
            acc = iv_sub_sc(acc, term)
        c_end = cos_u_s(2 * half_N * k)
        acc = iv_sub_sc(acc, iv_div_pos_int(c_end, 4 * half_N * half_N - 1))
        w_sc_k = iv_div_pos_int(acc, 2 * Nu_cc if (k == 0 or k == Nu_cc) else Nu_cc)
        require(w_sc_k[0] > 0)
        wu_sc.append(w_sc_k)

    cos_s_iv = [iv.cos(iv.mpf(m) * pi_iv / Ns_cc) for m in range(Ns_cc + 1)]
    cos_s_sc = [iv_to_sc(c) for c in cos_s_iv]

    def cos_s_s(m):
        rm = m % (2 * Ns_cc)
        return cos_s_sc[rm] if rm <= Ns_cc else cos_s_sc[2 * Ns_cc - rm]

    ws_1mw_sc = []
    wpow_sc = []
    for j in range(Ns_cc + 1):
        acc = (SC, SC)
        for ri in range(1, Ns_cc):
            c = cos_s_s(ri * j)
            term = iv_div_pos_int((2 * c[0], 2 * c[1]), 4 * ri * ri - 1)
            acc = iv_sub_sc(acc, term)
        c_end = cos_s_s(Ns_cc * j)
        acc = iv_sub_sc(acc, iv_div_pos_int(c_end, 4 * Ns_cc * Ns_cc - 1))
        ws_j = iv_div_pos_int(acc, 2 * Ns_cc if (j == 0 or j == Ns_cc) else Ns_cc)
        require(ws_j[0] > 0)
        w_j_iv = (1 + cos_s_iv[j]) / 2
        omw_sc = iv_to_sc(1 - w_j_iv)
        ws_1mw_sc.append(iv_mul_sc(ws_j, omw_sc))
        row = [(SC, SC)]
        cur = iv.mpf(1)
        for _ in range(deg_w_E):
            cur = cur * w_j_iv
            row.append(iv_to_sc(cur))
        wpow_sc.append(row)

    Tu_sc = [[cos_u_s(a * k) for a in range(nP)] for k in range(Nu_cc + 1)]
    Tw_sc = [[cos_s_s(b * j) for b in range(mP)] for j in range(Ns_cc + 1)]

    # Pre-contract P along u
    P_T = [[P_int[a][b] for a in range(nP)] for b in range(mP)]
    M_uP_lo = [[0] * mP for _ in range(Nu_cc + 1)]
    M_uP_hi = [[0] * mP for _ in range(Nu_cc + 1)]
    for k in range(Nu_cc + 1):
        tu_k = Tu_sc[k]
        for b in range(mP):
            pb = P_T[b]
            slo = 0
            shi = 0
            for a in range(nP):
                c = pb[a]
                tl, th = tu_k[a]
                if c >= 0:
                    slo += c * tl
                    shi += c * th
                else:
                    slo += c * th
                    shi += c * tl
            M_uP_lo[k][b] = slo // Z
            M_uP_hi[k][b] = -((-shi) // Z)

    # Pre-contract SymPy's exact E_mat and W_mat along u via 130-dps mpmath.iv Horner!
    E_u_lo = [[0] * (deg_w_E + 1) for _ in range(Nu_cc + 1)]
    E_u_hi = [[0] * (deg_w_E + 1) for _ in range(Nu_cc + 1)]
    wu_W_sc = [None] * (Nu_cc + 1)
    dE_iv = iv.mpf(dE)
    dW_iv = iv.mpf(dW)
    for k in range(Nu_cc + 1):
        u_iv = (1 + cos_u_iv[k]) / 2
        wval = iv.mpf(0)
        for iu in range(deg_u_W, -1, -1):
            wval = wval * u_iv + W_mat[iu][0]
        wu_W_sc[k] = iv_mul_sc(wu_sc[k], iv_to_sc(wval / dW_iv))
        for bw in range(deg_w_E + 1):
            ev = iv.mpf(0)
            for iu in range(deg_u_E, -1, -1):
                ev = ev * u_iv + E_mat[iu][bw]
            el, eh = iv_to_sc(ev / dE_iv)
            E_u_lo[k][bw] = el
            E_u_hi[k][bw] = eh

    _mul = operator.mul
    Tw_mid = [[(l + h) >> 1 for (l, h) in row] for row in Tw_sc]
    Tw_rad = [[((h - l) + 1) >> 1 for (l, h) in row] for row in Tw_sc]
    Tw_abs = [[abs(m) + r for m, r in zip(mr, rr)] for mr, rr in zip(Tw_mid, Tw_rad)]

    Wp_mid = [[(l + h) >> 1 for (l, h) in row] for row in wpow_sc]
    Wp_rad = [[((h - l) + 1) >> 1 for (l, h) in row] for row in wpow_sc]
    Wp_abs = [[abs(m) + r for m, r in zip(mr, rr)] for mr, rr in zip(Wp_mid, Wp_rad)]

    I_lo = 0
    I_hi = 0
    for k in range(Nu_cc + 1):
        pm = [(M_uP_lo[k][b] + M_uP_hi[k][b]) >> 1 for b in range(mP)]
        pr = [((M_uP_hi[k][b] - M_uP_lo[k][b]) + 1) >> 1 for b in range(mP)]
        pabs = [abs(m) for m in pm]

        em = [(E_u_lo[k][bw] + E_u_hi[k][bw]) >> 1 for bw in range(deg_w_E + 1)]
        er = [((E_u_hi[k][bw] - E_u_lo[k][bw]) + 1) >> 1 for bw in range(deg_w_E + 1)]
        eabs = [abs(m) for m in em]

        row_lo = 0
        row_hi = 0
        for j in range(Ns_cc + 1):
            p_dot = sum(map(_mul, pm, Tw_mid[j]))
            p_err = sum(map(_mul, pabs, Tw_rad[j])) + sum(map(_mul, pr, Tw_abs[j]))
            P_iv = ((p_dot - p_err) >> SH, -((-(p_dot + p_err)) >> SH))

            e_dot = sum(map(_mul, em, Wp_mid[j]))
            e_err = sum(map(_mul, eabs, Wp_rad[j])) + sum(map(_mul, er, Wp_abs[j]))
            E_iv = ((e_dot - e_err) >> SH, -((-(e_dot + e_err)) >> SH))
            require(E_iv[0] > 0, f"E <= 0 at CC node ({k}, {j})")

            P2 = iv_sq_sc(P_iv)
            EP2 = iv_mul_sc(E_iv, P2)
            EP3 = iv_mul_sc(EP2, P_iv)
            EP6 = iv_sq_sc(EP3)
            f_iv = (3 * EP2[0] - EP6[1], 3 * EP2[1] - EP6[0])
            term = iv_mul_sc(ws_1mw_sc[j], f_iv)
            row_lo += term[0]
            row_hi += term[1]

        outer = iv_mul_sc(wu_W_sc[k], (row_lo, row_hi))
        I_lo += outer[0]
        I_hi += outer[1]

    I_lo_f = Fraction(I_lo, SC)
    require(I_lo_f > 0)
    I_iv = iv.mpf([I_lo, I_hi]) / iv.mpf(SC)
    ratio4_iv = (96 * pi_iv * (V_tilde_iv**4)) / (I_iv**3)
    ratio_iv = ratio4_iv ** (iv.mpf(1) / 4)
    B_claim_iv = iv.mpf(B_claim.numerator) / iv.mpf(B_claim.denominator)
    require(ratio_iv.b < B_claim_iv.a, f"Bound failed: {ratio_iv} vs {B_claim}")

    elapsed = time.perf_counter() - t0
    width_bits = -int(math.floor(math.log2(max(1, I_hi - I_lo)) - SH))
    print(f"CLEANROOM_E3_C22A_UB: PASS (elapsed={elapsed:.2f}s, sym={t_sym:.2f}s, bern={t_bern:.2f}s)")
    print(f"  SymPy exact (1-u)|K: PASS, deg_E=({deg_u_E},{deg_w_E}), deg_W={deg_u_W}")
    print(f"  Bernstein leaves: G={lG}, lam={llam}, p={lp}, E={lE}, STRICT_B>0_sep={lBU_strict}, cross_U0={nc}")
    print(f"  Clenshaw-Curtis ({Nu_cc}x{Ns_cc}) I enclosure width ~ 2^-{width_bits}")
    print(f"  I in [{str(I_iv.a)[:22]}, {str(I_iv.b)[:22]}]")
    print(f"  V_tilde in [{str(V_tilde_iv.a)[:22]}, {str(V_tilde_iv.b)[:22]}]")
    print(f"  Certified C_22a UB in [{str(ratio_iv.a)[:16]}, {str(ratio_iv.b)[:16]}] < {B_claim} < SOTA {sota}")


if __name__ == "__main__":
    main()
