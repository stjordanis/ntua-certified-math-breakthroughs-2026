"""
INDEPENDENT EXACT INTERVAL VERIFIER (ENGINE 1 — Python Fraction + 28-dps outward mpmath.iv)
for World Record #4: C_{82a} LOWER BOUND (Essential minimum of the Zhang-Zagier height).

Zero-trust, self-contained certification from certificates/c82a_lb_cert.json:
  1. Exact rational verification (fractions.Fraction):
       - t > 0, c_j >= 0
       - Q_j in Z[w] nonzero, primitive (gcd = 1), deg_z = 2 * deg_w
       - All Poisson poles p_m = x_m + i*y_m strictly inside unit disk: x_m^2 + y_m^2 < 1
       - Exact budget B = (t + sum c_j * deg_z(Q_j)) / 2 < 1
  2. Rigorous outward-rounded 28-dps mpmath.iv enclosure of I(nu) = 2*I00 + 2*I01:
       - I00: exact closed-form formula (finite rational sum + 81 log terms)
       - I01 = (1/pi) * int_0^pi U_{nu_0}(1 - e^{i*th}) * f_0(th) dth:
         rigorous panel-wise Clenshaw-Curtis quadrature with Cauchy/Bernstein-ellipse
         analyticity & supremum bound certified on sub-rectangles covering each ellipse!
         EVERY bound operation uses 100% outward-rounded iv.mpf (zero round-to-nearest)!
  3. Rigorous outward-rounded 28-dps mpmath.iv global lower bound min_{th in [0, pi]} G(e^{i*th}):
       - Exact rational-bracketed caps around the 4 roots of Q_1..Q_3 on T (0, pi/5, pi/3, 3pi/5)
       - Adaptive Taylor-2 + monotonicity bisection on the remaining 4 compact arcs covering [0, pi]
         with zero gaps, using exact analytical 2nd-derivative bounds for the 1200-term sums and
         exact complex jet arithmetic for the 4 polynomials and 9 Poisson poles!
  4. Benchmark sanity check (2-polynomial zero-trig baseline) + 4/4 adversarial negative controls.
"""
import json
import math
import time
import hashlib
from pathlib import Path
from fractions import Fraction
from mpmath import iv

iv.dps = 28

BASE = Path(__file__).resolve().parent
CERT_PATH = BASE / "certificates" / "c82a_lb_cert.json"


def frac_to_iv(f: Fraction):
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def iv_lo(x):
    """Exact singleton lower endpoint as iv.mpf."""
    return iv.mpf(x.a)


def iv_hi(x):
    """Exact singleton upper endpoint as iv.mpf."""
    return iv.mpf(x.b)


def iv_abs_ub(x):
    """Outward-rounded upper bound on |x| as iv.mpf."""
    return iv.mpf(max(abs(x.a), abs(x.b)))


def iv_cosh(x):
    return (iv.exp(x) + iv.exp(-x)) / iv.mpf(2)


def iv_sinh(x):
    return (iv.exp(x) - iv.exp(-x)) / iv.mpf(2)


def iv_cabs2(re, im):
    return (re ** 2) + (im ** 2)


def iv_cabs_ub(re, im):
    r2 = iv_cabs2(re, im)
    return iv_hi(iv.sqrt(iv_hi(r2)))


def iv_cabs_lb(re, im):
    r2 = iv_cabs2(re, im)
    if r2.a <= 0:
        return iv.mpf(0)
    return iv_lo(iv.sqrt(iv_lo(r2)))


def iv_max(a, b):
    return a if a.b >= b.b else b


def iv_min(a, b):
    return a if a.a <= b.a else b


def clenshaw_curtis_weights_iv(n: int):
    """Exact Clenshaw-Curtis nodes x_j = cos(pi*j/n) and weights w_j in outward iv using O(n) trig calls."""
    assert n % 2 == 0 and n >= 2
    half = n // 2
    pi = iv.pi
    # Precompute cos(pi * k / n) for k = 0 .. 2*n - 1 (exact periodic table!)
    cos_tab = [iv.cos(pi * iv.mpf(k) / iv.mpf(n)) for k in range(2 * n)]
    xs = [cos_tab[j] for j in range(n + 1)]
    coeffs = []
    for m in range(1, half + 1):
        bm = iv.mpf(1) if m == half else iv.mpf(2)
        coeffs.append(bm / iv.mpf(4 * m * m - 1))
    two_n = 2 * n
    ws = []
    W1 = iv.mpf(0)
    for j in range(n + 1):
        cj = iv.mpf(1) if (j == 0 or j == n) else iv.mpf(2)
        s = iv.mpf(0)
        step = (2 * j) % two_n
        idx = 0
        for m in range(1, half + 1):
            idx += step
            if idx >= two_n:
                idx -= two_n
            s += coeffs[m - 1] * cos_tab[idx]
        wj = (cj / iv.mpf(n)) * (iv.mpf(1) - s)
        ws.append(wj)
        W1 += iv_abs_ub(wj)
    return xs, ws, iv_hi(W1)


def eval_f0_and_U1_real_pt(th, branch: str, t_iv, a_iv, p_re_iv, p_im_iv, p_r2_iv, b_iv):
    """Evaluate f0(th) and U1(th) = U_{nu_0}(1 - e^{i*th}) at a real point/tiny interval th."""
    c1 = iv.cos(th)
    s1 = iv.sin(th)
    z1_re = iv.mpf(1) - c1
    z1_im = -s1
    r1_sq = (z1_re ** 2) + (z1_im ** 2)
    if branch == "inner":
        u_re, u_im = z1_re, z1_im
        g0 = iv.mpf(0)
    else:
        u_re = z1_re / r1_sq
        u_im = -z1_im / r1_sq
        g0 = iv.log(r1_sq) / iv.mpf(2)

    f0 = t_iv / iv.mpf(2)
    U1 = (t_iv / iv.mpf(2)) * g0

    zk_re, zk_im = iv.mpf(1), iv.mpf(0)
    uk_re, uk_im = iv.mpf(1), iv.mpf(0)
    for k, ak in enumerate(a_iv, start=1):
        n_zr = zk_re * c1 - zk_im * s1
        n_zi = zk_re * s1 + zk_im * c1
        zk_re, zk_im = n_zr, n_zi

        n_ur = uk_re * u_re - uk_im * u_im
        n_ui = uk_re * u_im + uk_im * u_re
        uk_re, uk_im = n_ur, n_ui

        f0 += ak * zk_re
        U1 -= (ak / iv.mpf(2 * k)) * uk_re

    for m in range(len(b_iv)):
        bm = b_iv[m]
        xr, yi, r2 = p_re_iv[m], p_im_iv[m], p_r2_iv[m]
        one_m_r2 = iv.mpf(1) - r2
        d1 = ((c1 - xr) ** 2) + ((s1 - yi) ** 2)
        d2 = ((c1 - xr) ** 2) + ((s1 + yi) ** 2)
        pm_val = (one_m_r2 / d1 + one_m_r2 / d2 - iv.mpf(2)) / iv.mpf(2)
        f0 += bm * pm_val

        a1r = iv.mpf(1) - xr * u_re + yi * u_im
        a1i = -(xr * u_im + yi * u_re)
        a2r = iv.mpf(1) - xr * u_re - yi * u_im
        a2i = -(xr * u_im - yi * u_re)
        upm = (iv.log((a1r ** 2) + (a1i ** 2)) + iv.log((a2r ** 2) + (a2i ** 2))) / iv.mpf(4)
        U1 += bm * upm

    return f0, U1


def bound_F_on_complex_rect(x_lo_iv, x_hi_iv, y_max_iv, branch: str, t_iv, a_abs_iv, p_re_iv, p_im_iv, p_r_iv, p_r2_iv, b_abs_iv, n_sub_x=4):
    """
    Certify holomorphicity of F(zeta) = U1^{branch}(zeta) * f0(zeta) on the closed rectangle
    R = [x_lo, x_hi] x [-y_max, y_max] and return a 100% outward-rounded upper bound M >= sup_R |F(zeta)|.
    """
    y_iv = iv.mpf([-y_max_iv.b, y_max_iv.b])
    e_my = iv.exp(-y_iv)
    e_py = iv.exp(y_iv)

    # Cosine sum upper bound for f0 on |Im(zeta)| <= y_max: |cos(k*(x+iy))| <= cosh(k*y_max)
    f0_trig_ub = iv_hi(t_iv / iv.mpf(2))
    if a_abs_iv:
        ch_y = iv_cosh(y_max_iv)
        sh_y = iv_sinh(y_max_iv)
        chk, shk = iv.mpf(1), iv.mpf(0)
        for ak_abs in a_abs_iv:
            n_ch = chk * ch_y + shk * sh_y
            n_sh = shk * ch_y + chk * sh_y
            chk, shk = n_ch, n_sh
            f0_trig_ub = iv_hi(f0_trig_ub + ak_abs * chk)

    M_max = iv.mpf(0)
    dx = (x_hi_iv - x_lo_iv) / iv.mpf(n_sub_x)
    for idx in range(n_sub_x):
        xa = x_lo_iv + iv.mpf(idx) * dx
        xb = x_hi_iv if idx == n_sub_x - 1 else (x_lo_iv + iv.mpf(idx + 1) * dx)
        x_iv = iv.mpf([xa.a, xb.b])
        cx = iv.cos(x_iv)
        sx = iv.sin(x_iv)

        ep_re = e_my * cx
        ep_im = e_my * sx
        em_re = e_py * cx
        em_im = -e_py * sx

        # 1) f0(zeta) holomorphicity + upper bound
        f0_ub = f0_trig_ub
        for m in range(len(b_abs_iv)):
            xr, yi, r2 = p_re_iv[m], p_im_iv[m], p_r2_iv[m]
            one_m_r2 = iv_hi(iv.mpf(1) - r2)
            d1a = iv_cabs_lb(ep_re - xr, ep_im - yi)
            d1b = iv_cabs_lb(em_re - xr, em_im + yi)
            d2a = iv_cabs_lb(ep_re - xr, ep_im + yi)
            d2b = iv_cabs_lb(em_re - xr, em_im - yi)
            if not (d1a.a > 0 and d1b.a > 0 and d2a.a > 0 and d2b.a > 0):
                raise RuntimeError(f"Holomorphicity check failed for f0 pole {m} on [{float(xa.a)},{float(xb.b)}]")
            pm_ub = iv_hi((one_m_r2 / (d1a * d1b) + one_m_r2 / (d2a * d2b) + iv.mpf(2)) / iv.mpf(2))
            f0_ub = iv_hi(f0_ub + b_abs_iv[m] * pm_ub)

        # 2) U1^{branch}(zeta) holomorphicity + upper bound
        z1p_re, z1p_im = iv.mpf(1) - ep_re, -ep_im
        z1m_re, z1m_im = iv.mpf(1) - em_re, -em_im

        if branch == "inner":
            Ru = iv_max(iv_cabs_ub(z1p_re, z1p_im), iv_cabs_ub(z1m_re, z1m_im))
            g0_ub = iv.mpf(0)
        else:
            d_z1p = iv_cabs_lb(z1p_re, z1p_im)
            d_z1m = iv_cabs_lb(z1m_re, z1m_im)
            if not (d_z1p.a > 0 and d_z1m.a > 0):
                raise RuntimeError(f"Holomorphicity check failed for 1-e^{{+-i*zeta}}")
            Ru = iv_hi(iv_max(iv.mpf(1) / d_z1p, iv.mpf(1) / d_z1m))
            half_x = x_iv / iv.mpf(2)
            half_y = y_iv / iv.mpf(2)
            s_re = iv.sin(half_x) * iv_cosh(half_y)
            s_im = iv.cos(half_x) * iv_sinh(half_y)
            if not (s_re.a > 0):
                raise RuntimeError(f"Holomorphicity check failed for log(2*sin(zeta/2))")
            r_lo = iv_lo(iv.mpf(2) * iv_cabs_lb(s_re, s_im))
            r_hi = iv_hi(iv.mpf(2) * iv_cabs_ub(s_re, s_im))
            g0_ub = iv_hi(iv_max(iv_abs_ub(iv.log(r_lo)), iv_abs_ub(iv.log(r_hi))) + iv.pi / iv.mpf(2))

        U1_ub = iv_hi((t_iv / iv.mpf(2)) * g0_ub)
        if a_abs_iv:
            Ruk = iv.mpf(1)
            s_trig = iv.mpf(0)
            for k, ak_abs in enumerate(a_abs_iv, start=1):
                Ruk = iv_hi(Ruk * Ru)
                s_trig = iv_hi(s_trig + (ak_abs / iv.mpf(2 * k)) * Ruk)
            U1_ub = iv_hi(U1_ub + s_trig)

        for m in range(len(b_abs_iv)):
            prod_ub = iv_hi(p_r_iv[m] * Ru)
            if not (prod_ub.b < 1):
                raise RuntimeError(f"Holomorphicity check failed for U_{{p_{m}}}: |p_m|*Ru = {float(prod_ub.b)} >= 1")
            log_ub = iv_hi(-iv.log(iv.mpf(1) - prod_ub))
            U1_ub = iv_hi(U1_ub + b_abs_iv[m] * log_ub)

        M_box = iv_hi(f0_ub * U1_ub)
        if M_box.b > M_max.b:
            M_max = M_box

    return M_max


def certify_I01_bernstein_cc(t_iv, a_iv, p_re_iv, p_im_iv, p_r_iv, p_r2_iv, b_iv):
    """
    Rigorous 100%-outward-rounded enclosure of I01 = (1/pi) * int_0^pi U_{nu_0}(1 - e^{i*th}) * f0(th) dth
    via panel-wise Clenshaw-Curtis + Bernstein-ellipse analyticity certification!
    """
    a_abs_iv = [iv_abs_ub(x) for x in a_iv]
    b_abs_iv = [iv_abs_ub(x) for x in b_iv]

    pi_iv = iv.pi
    pi3_iv = pi_iv / iv.mpf(3)
    pi_f = float(pi_iv.a)
    pi3_f = float(pi3_iv.a)

    pole_angles = [math.atan2(float(p_im_iv[m].a), float(p_re_iv[m].a)) for m in range(len(b_iv))]
    pole_dists = [1.0 - float(p_r_iv[m].b) for m in range(len(b_iv))]

    def build_knots(lo_f, hi_f):
        pts = set()
        step_c = 0.05 if len(a_iv) > 0 else 0.25
        n_coarse = max(2, int(math.ceil((hi_f - lo_f) / step_c)))
        for i in range(1, n_coarse):
            q = Fraction(round((lo_f + (hi_f - lo_f) * i / n_coarse) * 10**6), 10**6)
            if lo_f + 1e-6 < float(q) < hi_f - 1e-6:
                pts.add(q)
        sing_pts = list(pole_angles) + ([pi3_f] if len(b_iv) > 0 else [])
        for sp in sing_pts:
            for d in [0.02, 0.008, 0.003, 0.0012, 0.0005, 0.0002]:
                for sgn in (-1, 0, 1):
                    val = sp + sgn * d
                    q = Fraction(round(val * 10**6), 10**6)
                    if lo_f + 1e-7 < float(q) < hi_f - 1e-7:
                        pts.add(q)
        return sorted(pts)

    allowed_n = [16, 32, 48, 64, 96, 128, 160, 192, 256, 320]
    cc_cache = {}
    def get_cc(n_req):
        for n_c in allowed_n:
            if n_c >= n_req:
                n_use = n_c
                break
        else:
            n_use = allowed_n[-1]
        if n_use not in cc_cache:
            cc_cache[n_use] = (n_use, *clenshaw_curtis_weights_iv(n_use))
        return cc_cache[n_use]

    total_int = iv.mpf(0)
    total_err = iv.mpf(0)
    total_evals = 0
    total_panels = 0

    for branch, lo_iv, hi_iv, lo_f, hi_f in [
        ("inner", iv.mpf(0), pi3_iv, 0.0, pi3_f),
        ("outer", pi3_iv, pi_iv, pi3_f, pi_f),
    ]:
        knots = build_knots(lo_f, hi_f)
        endpoints = [lo_iv] + [frac_to_iv(q) for q in knots] + [hi_iv]
        for idx in range(len(endpoints) - 1):
            a_pt = endpoints[idx]
            b_pt = endpoints[idx + 1]
            mid = (a_pt + b_pt) / iv.mpf(2)
            h_iv = (b_pt - a_pt) / iv.mpf(2)
            h_f = float(h_iv.b)
            mid_f = float(mid.a)
            if h_f < 1e-12:
                continue

            min_pole_d = 1.0
            for ang, d_r in zip(pole_angles, pole_dists):
                dx_p = max(0.0, abs(mid_f - ang) - h_f)
                dist_p = math.hypot(dx_p, d_r)
                if dist_p < min_pole_d:
                    min_pole_d = dist_p
            dist_pi3 = max(0.0, abs(mid_f - pi3_f) - h_f)
            safe_pi3 = (0.00018 + 0.35 * dist_pi3) if len(b_iv) > 0 else (0.1 + 0.35 * dist_pi3)
            cap_y = 0.0085 if len(a_iv) > 0 else 0.15
            y_max_f = min(cap_y, 0.35 * min_pole_d, safe_pi3, 0.8 * h_f)
            s = y_max_f / h_f
            rho_f = s + math.sqrt(1.0 + s * s)
            # Estimate log(M) ~ 1200 * y_max_f + 6
            est_logM = (1200.0 * y_max_f if len(a_iv) > 0 else 2.0) + 6.0
            n_req = int(math.ceil((34.0 + est_logM) / math.log(rho_f)))
            n_cc, xs, ws, W1 = get_cc(n_req)

            rho_iv = iv.mpf(rho_f)
            half_sum = (rho_iv + iv.mpf(1) / rho_iv) / iv.mpf(2)
            half_diff = (rho_iv - iv.mpf(1) / rho_iv) / iv.mpf(2)
            x_rad = iv_hi(h_iv * half_sum)
            y_rad = iv_hi(h_iv * half_diff)
            x_lo_iv = iv_lo(mid - x_rad)
            x_hi_iv = iv_hi(mid + x_rad)

            M_ub = bound_F_on_complex_rect(
                x_lo_iv, x_hi_iv, y_rad, branch, t_iv, a_abs_iv,
                p_re_iv, p_im_iv, p_r_iv, p_r2_iv, b_abs_iv, n_sub_x=4
            )

            err_panel = iv_hi(
                (b_pt - a_pt) * M_ub * (iv.mpf(2) + W1)
                / ((rho_iv ** (n_cc + 1)) * (iv.mpf(1) - iv.mpf(1) / rho_iv))
            )
            if float(err_panel.b) > 1e-13 and n_cc < allowed_n[-1]:
                n_req2 = int(math.ceil((math.log(max(float(M_ub.b), 1.0)) + 36.0) / math.log(rho_f)))
                n_cc, xs, ws, W1 = get_cc(max(n_cc + 32, n_req2))
                err_panel = iv_hi(
                    (b_pt - a_pt) * M_ub * (iv.mpf(2) + W1)
                    / ((rho_iv ** (n_cc + 1)) * (iv.mpf(1) - iv.mpf(1) / rho_iv))
                )

            q_sum = iv.mpf(0)
            for xj, wj in zip(xs, ws):
                th = mid + h_iv * xj
                f0_v, U1_v = eval_f0_and_U1_real_pt(th, branch, t_iv, a_iv, p_re_iv, p_im_iv, p_r2_iv, b_iv)
                q_sum += wj * f0_v * U1_v
            panel_val = h_iv * q_sum + iv.mpf([-err_panel.b, err_panel.b])
            total_int += panel_val
            total_err = iv_hi(total_err + err_panel)
            total_evals += (n_cc + 1)
            total_panels += 1

    I01_iv = total_int / pi_iv
    return I01_iv, total_panels, total_evals, float((total_err / pi_iv).b)


# --- Complex jet arithmetic (val, d1, d2) for G, G', G'' ---
def jet_add(A, B):
    return ((A[0][0] + B[0][0], A[0][1] + B[0][1]),
            (A[1][0] + B[1][0], A[1][1] + B[1][1]),
            (A[2][0] + B[2][0], A[2][1] + B[2][1]))

def jet_sub(A, B):
    return ((A[0][0] - B[0][0], A[0][1] - B[0][1]),
            (A[1][0] - B[1][0], A[1][1] - B[1][1]),
            (A[2][0] - B[2][0], A[2][1] - B[2][1]))

def c_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

def c_div(a, b):
    den = (b[0] ** 2) + (b[1] ** 2)
    return ((a[0] * b[0] + a[1] * b[1]) / den, (a[1] * b[0] - a[0] * b[1]) / den)

def jet_mul(A, B):
    v0 = c_mul(A[0], B[0])
    v1a = c_mul(A[1], B[0]); v1b = c_mul(A[0], B[1])
    v1 = (v1a[0] + v1b[0], v1a[1] + v1b[1])
    v2a = c_mul(A[2], B[0]); v2b = c_mul(A[1], B[1]); v2c = c_mul(A[0], B[2])
    v2 = (v2a[0] + iv.mpf(2) * v2b[0] + v2c[0], v2a[1] + iv.mpf(2) * v2b[1] + v2c[1])
    return (v0, v1, v2)

def jet_inv(A):
    inv0 = c_div((iv.mpf(1), iv.mpf(0)), A[0])
    inv0_sq = c_mul(inv0, inv0)
    t1 = c_mul(A[1], inv0_sq)
    inv1 = (-t1[0], -t1[1])
    inv0_cu = c_mul(inv0_sq, inv0)
    a1_sq = c_mul(A[1], A[1])
    p1 = c_mul(A[2], inv0_sq)
    p2 = c_mul(a1_sq, inv0_cu)
    inv2 = (-p1[0] + iv.mpf(2) * p2[0], -p1[1] + iv.mpf(2) * p2[1])
    return (inv0, inv1, inv2)

def jet_log_abs(A):
    r2 = (A[0][0] ** 2) + (A[0][1] ** 2)
    if not (r2.a > 0):
        raise ZeroDivisionError("Complex jet passed through zero!")
    val = iv.log(r2) / iv.mpf(2)
    q = c_div(A[1], A[0])
    d1 = q[0]
    q2 = c_div(A[2], A[0])
    q_sq = c_mul(q, q)
    d2 = q2[0] - q_sq[0]
    return val, d1, d2

def jet_exp_ith(th):
    c = iv.cos(th); s = iv.sin(th)
    return ((c, s), (-s, c), (-c, -s))

def jet_const(re, im=None):
    if im is None:
        im = iv.mpf(0)
    z = (iv.mpf(0), iv.mpf(0))
    return ((re, im), z, z)

def eval_poly_jet(coeffs_low_to_high, w_jet):
    res = jet_const(iv.mpf(coeffs_low_to_high[-1]))
    for coeff in reversed(coeffs_low_to_high[:-1]):
        res = jet_add(jet_mul(res, w_jet), jet_const(iv.mpf(coeff)))
    return res

def eval_G_and_d1_point(th, branch: str, t_iv, c_iv, polys, a_iv, p_re_iv, p_im_iv, b_iv):
    z_jet = jet_exp_ith(th)
    one_jet = jet_const(iv.mpf(1))
    z1_jet = jet_sub(one_jet, z_jet)
    w_jet = jet_mul(z_jet, z1_jet)

    if branch == "inner":
        u_jet = z1_jet
        G_val = iv.mpf(0)
        G_d1 = iv.mpf(0)
    else:
        u_jet = jet_inv(z1_jet)
        l_val, l_d1, _ = jet_log_abs(z1_jet)
        fac = iv.mpf(1) - t_iv / iv.mpf(2)
        G_val = fac * l_val
        G_d1 = fac * l_d1

    for j, wc in enumerate(polys):
        q_jet = eval_poly_jet(wc, w_jet)
        lv, ld1, _ = jet_log_abs(q_jet)
        G_val -= c_iv[j] * lv
        G_d1 -= c_iv[j] * ld1

    c1, s1 = z_jet[0][0], z_jet[0][1]
    u_re, u_im = u_jet[0][0], u_jet[0][1]
    up_re, up_im = u_jet[1][0], u_jet[1][1]
    zk_re, zk_im = iv.mpf(1), iv.mpf(0)
    uk_re, uk_im = iv.mpf(1), iv.mpf(0)
    for k, ak in enumerate(a_iv, start=1):
        du_re = uk_re * up_re - uk_im * up_im
        n_zr = zk_re * c1 - zk_im * s1
        n_zi = zk_re * s1 + zk_im * c1
        zk_re, zk_im = n_zr, n_zi

        n_ur = uk_re * u_re - uk_im * u_im
        n_ui = uk_re * u_im + uk_im * u_re
        uk_re, uk_im = n_ur, n_ui

        G_val += (ak / iv.mpf(2 * k)) * (zk_re + uk_re)
        G_d1 += (ak / iv.mpf(2)) * (-zk_im + du_re)

    for m in range(len(b_iv)):
        bm = b_iv[m]
        p_j = jet_const(p_re_iv[m], p_im_iv[m])
        pc_j = jet_const(p_re_iv[m], -p_im_iv[m])
        for arg_j in (z_jet, u_jet):
            v1, d1_1, _ = jet_log_abs(jet_sub(one_jet, jet_mul(p_j, arg_j)))
            v2, d1_2, _ = jet_log_abs(jet_sub(one_jet, jet_mul(pc_j, arg_j)))
            G_val -= bm * (v1 + v2) / iv.mpf(2)
            G_d1 -= bm * (d1_1 + d1_2) / iv.mpf(2)

    return G_val, G_d1


def bound_G_d2_on_interval(th_iv, branch: str, t_iv, c_iv, polys, M2_trig_ub, p_re_iv, p_im_iv, b_iv):
    z_jet = jet_exp_ith(th_iv)
    one_jet = jet_const(iv.mpf(1))
    z1_jet = jet_sub(one_jet, z_jet)
    w_jet = jet_mul(z_jet, z1_jet)

    if branch == "inner":
        u_jet = z1_jet
        d2_smooth = iv.mpf(0)
    else:
        u_jet = jet_inv(z1_jet)
        _, _, l_d2 = jet_log_abs(z1_jet)
        d2_smooth = (iv.mpf(1) - t_iv / iv.mpf(2)) * l_d2

    for j, wc in enumerate(polys):
        q_jet = eval_poly_jet(wc, w_jet)
        _, _, ld2 = jet_log_abs(q_jet)
        d2_smooth -= c_iv[j] * ld2

    for m in range(len(b_iv)):
        bm = b_iv[m]
        p_j = jet_const(p_re_iv[m], p_im_iv[m])
        pc_j = jet_const(p_re_iv[m], -p_im_iv[m])
        for arg_j in (z_jet, u_jet):
            _, _, d2_1 = jet_log_abs(jet_sub(one_jet, jet_mul(p_j, arg_j)))
            _, _, d2_2 = jet_log_abs(jet_sub(one_jet, jet_mul(pc_j, arg_j)))
            d2_smooth -= bm * (d2_1 + d2_2) / iv.mpf(2)

    return iv_hi(iv_abs_ub(d2_smooth) + M2_trig_ub)


def certify_cap_around_root(a_iv, b_iv_pt, root_poly_idx: int, branch_mode: str,
                            t_iv, c_iv, polys, a_iv_cos, M1_trig_ub, p_re_iv, p_im_iv, b_iv_poles, req_G_iv):
    th_iv = iv.mpf([a_iv.a, b_iv_pt.b])
    mid = (a_iv + b_iv_pt) / iv.mpf(2)
    h_ub = iv_hi((b_iv_pt - a_iv) / iv.mpf(2))

    c1, s1 = iv.cos(mid), iv.sin(mid)
    z1_re, z1_im = iv.mpf(1) - c1, -s1
    r1_sq = (z1_re ** 2) + (z1_im ** 2)
    if branch_mode == "inner" or r1_sq.b <= 1:
        u_re, u_im = z1_re, z1_im
    else:
        u_re, u_im = z1_re / r1_sq, -z1_im / r1_sq
    zk_re, zk_im = iv.mpf(1), iv.mpf(0)
    uk_re, uk_im = iv.mpf(1), iv.mpf(0)
    trig_mid = iv.mpf(0)
    for k, ak in enumerate(a_iv_cos, start=1):
        n_zr = zk_re * c1 - zk_im * s1
        n_zi = zk_re * s1 + zk_im * c1
        zk_re, zk_im = n_zr, n_zi
        n_ur = uk_re * u_re - uk_im * u_im
        n_ui = uk_re * u_im + uk_im * u_re
        uk_re, uk_im = n_ur, n_ui
        trig_mid += (ak / iv.mpf(2 * k)) * (zk_re + uk_re)

    G_lb = iv_lo(trig_mid - M1_trig_ub * h_ub)
    assert (iv.mpf(1) - t_iv / iv.mpf(2)).a > 0

    c_i, s_i = iv.cos(th_iv), iv.sin(th_iv)
    z_i = (c_i, s_i)
    z1_i = (iv.mpf(1) - c_i, -s_i)
    w_i = c_mul(z_i, z1_i)
    for j, wc in enumerate(polys):
        qr, qi = iv.mpf(wc[-1]), iv.mpf(0)
        for coeff in reversed(wc[:-1]):
            nr = qr * w_i[0] - qi * w_i[1] + iv.mpf(coeff)
            ni = qr * w_i[1] + qi * w_i[0]
            qr, qi = nr, ni
        r2_q = (qr ** 2) + (qi ** 2)
        if j != root_poly_idx:
            assert r2_q.a > 0
        assert r2_q.b > 0
        G_lb = iv_lo(G_lb - c_iv[j] * iv.log(iv_hi(r2_q)) / iv.mpf(2))

    r1_sq_i = (z1_i[0] ** 2) + (z1_i[1] ** 2)
    if branch_mode == "inner":
        u_i = z1_i
    elif branch_mode == "outer":
        u_i = (z1_i[0] / r1_sq_i, -z1_i[1] / r1_sq_i)
    else:
        inv_re = z1_i[0] / r1_sq_i
        inv_im = -z1_i[1] / r1_sq_i
        u_i = (iv.mpf([min(z1_i[0].a, inv_re.a), max(z1_i[0].b, inv_re.b)]),
               iv.mpf([min(z1_i[1].a, inv_im.a), max(z1_i[1].b, inv_im.b)]))

    for m in range(len(b_iv_poles)):
        bm = b_iv_poles[m]
        xr, yi = p_re_iv[m], p_im_iv[m]
        for ar, ai in (z_i, u_i):
            a1r = iv.mpf(1) - xr * ar + yi * ai
            a1i = -(xr * ai + yi * ar)
            a2r = iv.mpf(1) - xr * ar - yi * ai
            a2i = -(xr * ai - yi * ar)
            d1 = (a1r ** 2) + (a1i ** 2)
            d2 = (a2r ** 2) + (a2i ** 2)
            assert d1.a > 0 and d2.a > 0
            upm = (iv.log(d1) + iv.log(d2)) / iv.mpf(4)
            G_lb = iv_lo(G_lb - bm * upm)

    if not (G_lb.a > req_G_iv.b):
        raise RuntimeError(f"Cap certification failed around poly {root_poly_idx}: G_lb={float(G_lb.a)} <= req={float(req_G_iv.b)}")
    return G_lb


def iv_str_lo(x, digits=18):
    return iv.nstr(x, digits).strip("[]").split(",")[0].strip()

def iv_str_hi(x, digits=18):
    return iv.nstr(x, digits).strip("[]").split(",")[1].strip()


def certify_certificate(cert: dict, target_rational: Fraction, verbose: bool = True):
    t0 = time.time()
    # --- STEP 1: EXACT RATIONAL HYPOTHESIS CHECKS ---
    t_fr = Fraction(cert["t_mass"])
    if not (t_fr > 0):
        return False, "t_mass <= 0", {}

    polys = []
    degs = []
    for p in cert["polynomials_in_w_z_1_minus_z"]:
        wc = [int(x) for x in p["coeffs_low_to_high"]]
        if len(wc) < 2 or wc[-1] == 0:
            return False, f"Invalid polynomial {p['name']}", {}
        g = 0
        for coeff in wc:
            g = math.gcd(g, abs(coeff))
        if g != 1:
            return False, f"Polynomial {p['name']} is not primitive (gcd={g})", {}
        deg_z = 2 * (len(wc) - 1)
        if deg_z != int(p["deg_z"]):
            return False, f"deg_z mismatch for {p['name']}", {}
        polys.append(wc)
        degs.append(deg_z)

    c_frs = [Fraction(s) for s in cert["c_weights"]]
    if len(c_frs) != len(polys):
        return False, "c_weights length mismatch", {}
    if any(c < 0 for c in c_frs):
        return False, "Negative c_weight", {}

    B_fr = (t_fr + sum(c_frs[j] * degs[j] for j in range(len(polys)))) / 2
    if not (B_fr < 1):
        return False, f"Budget B = {float(B_fr):.12f} >= 1 (violates B < 1)", {"B_exact": str(B_fr)}

    p_re_frs, p_im_frs = [], []
    for pole in cert["poisson_poles_xy"]:
        xr = Fraction(pole["re"])
        yr = Fraction(pole["im"])
        if not (xr * xr + yr * yr < 1):
            return False, f"Pole ({xr}, {yr}) not strictly inside unit disk!", {}
        p_re_frs.append(xr)
        p_im_frs.append(yr)

    b_frs = [Fraction(s) for s in cert["b_pole_weights"]]
    a_frs = [Fraction(s) for s in cert["a_cos_weights"]]
    if len(b_frs) != len(p_re_frs):
        return False, "b_pole_weights length mismatch", {}

    t_iv = frac_to_iv(t_fr)
    c_iv = [frac_to_iv(x) for x in c_frs]
    a_iv = [frac_to_iv(x) for x in a_frs]
    b_iv = [frac_to_iv(x) for x in b_frs]
    p_re_iv = [frac_to_iv(x) for x in p_re_frs]
    p_im_iv = [frac_to_iv(x) for x in p_im_frs]
    p_r2_iv = [(p_re_iv[m] ** 2) + (p_im_iv[m] ** 2) for m in range(len(b_iv))]
    p_r_iv = [iv.sqrt(r2) for r2 in p_r2_iv]

    if verbose:
        print(f"  [1/4] Exact rational hypotheses PASS: B = {float(B_fr):.15f} < 1, {len(polys)} primitive polys, {len(b_iv)} poles in D, K={len(a_iv)}", flush=True)

    # --- STEP 2: EXACT CLOSED-FORM I00 ---
    I00 = iv.mpf(0)
    for k, ak in enumerate(a_iv, start=1):
        I00 -= (ak ** 2) / iv.mpf(4 * k)

    for m in range(len(b_iv)):
        bm = b_iv[m]
        xr, yi = p_re_iv[m], p_im_iv[m]
        pr, pi_c = iv.mpf(1), iv.mpf(0)
        s_cross = iv.mpf(0)
        for k, ak in enumerate(a_iv, start=1):
            nr = pr * xr - pi_c * yi
            ni = pr * yi + pi_c * xr
            pr, pi_c = nr, ni
            s_cross += ak * pr / iv.mpf(k)
        I00 -= bm * s_cross

    for m1 in range(len(b_iv)):
        for m2 in range(len(b_iv)):
            x1, y1 = p_re_iv[m1], p_im_iv[m1]
            x2, y2 = p_re_iv[m2], p_im_iv[m2]
            a1r = iv.mpf(1) - x1 * x2 + y1 * y2
            a1i = -(x1 * y2 + y1 * x2)
            a2r = iv.mpf(1) - x1 * x2 - y1 * y2
            a2i = -(-x1 * y2 + y1 * x2)
            d1 = (a1r ** 2) + (a1i ** 2)
            d2 = (a2r ** 2) + (a2i ** 2)
            I00 += (b_iv[m1] * b_iv[m2] / iv.mpf(4)) * (iv.log(d1) + iv.log(d2))

    # --- STEP 3: RIGOROUS BERNSTEIN-ELLIPSE CLENSHAW-CURTIS ENCLOSURE OF I01 ---
    t_q0 = time.time()
    I01_iv, n_qpanels, n_qevals, q_err = certify_I01_bernstein_cc(t_iv, a_iv, p_re_iv, p_im_iv, p_r_iv, p_r2_iv, b_iv)
    I_nu_iv = iv.mpf(2) * (I00 + I01_iv)
    en_iv = I_nu_iv / (iv.mpf(2) * t_iv)
    t_q1 = time.time()
    if verbose:
        print(f"  [2/4] Energy certified ({t_q1 - t_q0:.2f}s, {n_qpanels} CC panels, {n_qevals} pts, bound err <= {q_err:.3e}):", flush=True)
        print(f"        I00     in [{iv_str_lo(I00)}, {iv_str_hi(I00)}]", flush=True)
        print(f"        I01     in [{iv_str_lo(I01_iv)}, {iv_str_hi(I01_iv)}]", flush=True)
        print(f"        I/(2t)  in [{iv_str_lo(en_iv, 16)}, {iv_str_hi(en_iv, 16)}]", flush=True)

    target_iv = frac_to_iv(target_rational)
    req_G_iv = iv_hi(target_iv - en_iv)

    M1_cos = iv.mpf(0)
    M2_cos = iv.mpf(0)
    for k, ak in enumerate(a_iv, start=1):
        ak_ub = iv_abs_ub(ak)
        M1_cos = iv_hi(M1_cos + ak_ub / iv.mpf(2))
        M2_cos = iv_hi(M2_cos + iv.mpf(k) * ak_ub / iv.mpf(2))
    M1_trig_ub = iv_hi(iv.mpf(2) * M1_cos)
    M2_trig_inner = iv_hi(iv.mpf(2) * M2_cos)
    M2_trig_outer = iv_hi(iv.mpf(2) * M2_cos + iv.mpf(2) * M1_cos)

    # --- STEP 4: RIGOROUS GLOBAL LOWER BOUND ON min_{th in [0, pi]} G(e^{i*th}) ---
    t_g0 = time.time()
    pi_iv = iv.pi
    q_0_hi = Fraction(1, 100000)
    q_pi3_lo = Fraction(1047190, 1000000)
    q_pi3_hi = Fraction(1047205, 1000000)
    assert frac_to_iv(q_pi3_lo).b < (pi_iv / iv.mpf(3)).a and (pi_iv / iv.mpf(3)).b < frac_to_iv(q_pi3_hi).a

    caps_checked = []
    lb_c0 = certify_cap_around_root(iv.mpf(0), frac_to_iv(q_0_hi), 0, "inner",
                                    t_iv, c_iv, polys, a_iv, M1_trig_ub, p_re_iv, p_im_iv, b_iv, req_G_iv)
    caps_checked.append(("theta=0 (Q1)", float(lb_c0.a)))

    lb_cpi3 = certify_cap_around_root(frac_to_iv(q_pi3_lo), frac_to_iv(q_pi3_hi), 1, "straddle",
                                      t_iv, c_iv, polys, a_iv, M1_trig_ub, p_re_iv, p_im_iv, b_iv, req_G_iv)
    caps_checked.append(("theta=pi/3 (Q2)", float(lb_cpi3.a)))

    min_G_cert_iv = iv_min(lb_c0, lb_cpi3)

    if len(polys) >= 3:
        q_p5_lo = Fraction(6283184, 10000000)
        q_p5_hi = Fraction(6283187, 10000000)
        assert frac_to_iv(q_p5_lo).b < (pi_iv / iv.mpf(5)).a and (pi_iv / iv.mpf(5)).b < frac_to_iv(q_p5_hi).a
        lb_cp5 = certify_cap_around_root(frac_to_iv(q_p5_lo), frac_to_iv(q_p5_hi), 2, "inner",
                                         t_iv, c_iv, polys, a_iv, M1_trig_ub, p_re_iv, p_im_iv, b_iv, req_G_iv)
        caps_checked.append(("theta=pi/5 (Q3)", float(lb_cp5.a)))
        min_G_cert_iv = iv_min(min_G_cert_iv, lb_cp5)

        q_3p5_lo = Fraction(18849554, 10000000)
        q_3p5_hi = Fraction(18849558, 10000000)
        assert frac_to_iv(q_3p5_lo).b < (iv.mpf(3) * pi_iv / iv.mpf(5)).a and (iv.mpf(3) * pi_iv / iv.mpf(5)).b < frac_to_iv(q_3p5_hi).a
        lb_c3p5 = certify_cap_around_root(frac_to_iv(q_3p5_lo), frac_to_iv(q_3p5_hi), 2, "outer",
                                          t_iv, c_iv, polys, a_iv, M1_trig_ub, p_re_iv, p_im_iv, b_iv, req_G_iv)
        caps_checked.append(("theta=3pi/5 (Q3)", float(lb_c3p5.a)))
        min_G_cert_iv = iv_min(min_G_cert_iv, lb_c3p5)

        arcs = [
            ("inner", frac_to_iv(q_0_hi), frac_to_iv(q_p5_lo)),
            ("inner", frac_to_iv(q_p5_hi), frac_to_iv(q_pi3_lo)),
            ("outer", frac_to_iv(q_pi3_hi), frac_to_iv(q_3p5_lo)),
            ("outer", frac_to_iv(q_3p5_hi), pi_iv),
        ]
    else:
        arcs = [
            ("inner", frac_to_iv(q_0_hi), frac_to_iv(q_pi3_lo)),
            ("outer", frac_to_iv(q_pi3_hi), pi_iv),
        ]

    total_G_panels = 0
    max_depth = 0
    half_iv = iv.mpf(1) / iv.mpf(2)

    for branch, arc_lo, arc_hi in arcs:
        M2_trig_ub = M2_trig_inner if branch == "inner" else M2_trig_outer
        n_init = max(8, int(math.ceil(float((arc_hi - arc_lo).b) / 0.015)))
        stack = []
        for i in range(n_init - 1, -1, -1):
            a_i = arc_lo + (arc_hi - arc_lo) * iv.mpf(i) / iv.mpf(n_init)
            b_i = arc_lo + (arc_hi - arc_lo) * iv.mpf(i + 1) / iv.mpf(n_init)
            stack.append((a_i, b_i, 0))

        while stack:
            a_pt, b_pt, depth = stack.pop()
            if depth > max_depth:
                max_depth = depth
            mid = (a_pt + b_pt) * half_iv
            h_ub = iv_hi((b_pt - a_pt) * half_iv)
            th_iv = iv.mpf([a_pt.a, b_pt.b])

            Gm, G1m = eval_G_and_d1_point(mid, branch, t_iv, c_iv, polys, a_iv, p_re_iv, p_im_iv, b_iv)
            if Gm.b < req_G_iv.a:
                return False, f"Counterexample at th={float(mid.a):.12f}: G(th) <= {iv_str_hi(Gm, 15)} < req_G={iv_str_lo(req_G_iv, 15)}", {
                    "counterexample_theta": float(mid.a),
                    "G_upper": float(Gm.b),
                    "req_G": float(req_G_iv.b),
                }

            try:
                M2 = bound_G_d2_on_interval(th_iv, branch, t_iv, c_iv, polys, M2_trig_ub, p_re_iv, p_im_iv, b_iv)
            except ZeroDivisionError:
                M2 = None

            passed_lb = None
            if M2 is not None:
                lb_t2 = iv_lo(Gm - iv_abs_ub(G1m) * h_ub - half_iv * M2 * (h_ub ** 2))
                if lb_t2.a > req_G_iv.b:
                    passed_lb = lb_t2
                elif G1m.a > (M2 * h_ub).b:
                    Ga, _ = eval_G_and_d1_point(a_pt, branch, t_iv, c_iv, polys, a_iv, p_re_iv, p_im_iv, b_iv)
                    if Ga.b < req_G_iv.a:
                        return False, f"Counterexample at endpoint th={float(a_pt.a):.12f}: G <= {iv_str_hi(Ga, 15)}", {}
                    if Ga.a > req_G_iv.b:
                        passed_lb = iv_lo(Ga)
                elif G1m.b < -(M2 * h_ub).b:
                    Gb, _ = eval_G_and_d1_point(b_pt, branch, t_iv, c_iv, polys, a_iv, p_re_iv, p_im_iv, b_iv)
                    if Gb.b < req_G_iv.a:
                        return False, f"Counterexample at endpoint th={float(b_pt.a):.12f}: G <= {iv_str_hi(Gb, 15)}", {}
                    if Gb.a > req_G_iv.b:
                        passed_lb = iv_lo(Gb)

            if passed_lb is not None:
                total_G_panels += 1
                if passed_lb.a < min_G_cert_iv.a:
                    min_G_cert_iv = passed_lb
            else:
                if depth >= 36:
                    return False, f"Max bisection depth reached at [{float(a_pt.a):.12f}, {float(b_pt.b):.12f}]", {}
                stack.append((mid, b_pt, depth + 1))
                stack.append((a_pt, mid, depth + 1))

    t_g1 = time.time()
    total_lb_iv = iv_lo(min_G_cert_iv + en_iv)
    passed = bool(total_lb_iv.a > target_iv.b)
    if verbose:
        print(f"  [3/4] Global min G certified ({t_g1 - t_g0:.2f}s, {total_G_panels} panels + {len(caps_checked)} caps, max_depth={max_depth}):", flush=True)
        print(f"        Caps: {[(k, round(v, 6)) for k, v in caps_checked]}", flush=True)
        print(f"        Certified min_G >= {iv_str_lo(min_G_cert_iv, 16)}", flush=True)
        print(f"  [4/4] FINAL OUTWARD-ROUNDED TOTAL LOWER BOUND:", flush=True)
        print(f"        C_{{82a}} >= {iv_str_lo(total_lb_iv, 16)} > {target_rational} = {float(target_rational):.12f}  [PASS={passed}]", flush=True)
        print(f"        Elapsed: {time.time() - t0:.2f}s", flush=True)

    receipt = {
        "engine": "Python 3 fractions.Fraction + 28-dps 100%-outward mpmath.iv (Bernstein-CC + Taylor-2 bisection)",
        "passed": passed,
        "target_rational": f"{target_rational.numerator}/{target_rational.denominator}",
        "target_decimal": str(float(target_rational)),
        "B_exact": f"{B_fr.numerator}/{B_fr.denominator}",
        "B_float": float(B_fr),
        "I00_interval": [iv_str_lo(I00, 18), iv_str_hi(I00, 18)],
        "I01_interval": [iv_str_lo(I01_iv, 18), iv_str_hi(I01_iv, 18)],
        "energy_term_interval": [iv_str_lo(en_iv, 18), iv_str_hi(en_iv, 18)],
        "I01_cc_panels": n_qpanels,
        "I01_cc_evals": n_qevals,
        "I01_analytic_err_bound": q_err,
        "G_certified_panels": total_G_panels,
        "G_max_depth": max_depth,
        "caps_lb": caps_checked,
        "certified_min_G_lb": iv_str_lo(min_G_cert_iv, 18),
        "certified_total_lb": iv_str_lo(total_lb_iv, 18),
        "margin_above_target": float((total_lb_iv - target_iv).a),
        "elapsed_seconds": time.time() - t0,
    }
    return passed, "CERTIFIED_PASS" if passed else "FAILED_BOUND", receipt


def main():
    print("=" * 88)
    print("ENGINE 1 (PYTHON Fraction + 28-dps outward mpmath.iv) — C_{82a} LOWER BOUND VERIFIER")
    print("=" * 88)
    cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    sha = hashlib.sha256(CERT_PATH.read_bytes()).hexdigest()
    print(f"Certificate: {CERT_PATH} (SHA-256: {sha})")

    # 1. Benchmark check: Zagier 2-polynomial baseline (Q1=w, Q2=w-1, c1=1/4, c2=1/4, t=1/1000 -> C_82a >= 0.2380)
    print("\n--- BENCHMARK SANITY CHECK (Zagier 2-poly baseline -> C_82a >= 0.2380) ---")
    bench_cert = {
        "polynomials_in_w_z_1_minus_z": cert["polynomials_in_w_z_1_minus_z"][:2],
        "t_mass": "1/1000",
        "c_weights": ["1/4", "1/4"],
        "poisson_poles_xy": [],
        "b_pole_weights": [],
        "a_cos_weights": [],
    }
    b_ok, b_msg, b_rec = certify_certificate(bench_cert, Fraction(238, 1000), verbose=True)
    assert b_ok, f"Benchmark failed: {b_msg}"
    print(f"  BENCHMARK PASS! (2-poly zero-trig certified >= {b_rec['certified_total_lb']})")

    # 2. MAIN WORLD RECORD CERTIFICATION: 24983253/100000000 = 0.24983253
    print("\n--- MAIN WORLD RECORD #4 CERTIFICATION: C_{82a} >= 24983253/100000000 = 0.24983253 ---")
    target = Fraction(cert["claimed_certified_bound_rational"])
    ok, msg, rec = certify_certificate(cert, target, verbose=True)
    assert ok, f"MAIN CERTIFICATION FAILED: {msg}"

    # Also test tighter 9-digit rational bound 249832539/1000000000 = 0.249832539!
    print("\n--- BONUS TIGHT CHECK: C_{82a} >= 249832539/1000000000 = 0.249832539 ---")
    ok9, msg9, rec9 = certify_certificate(cert, Fraction(249832539, 1000000000), verbose=True)
    print(f"  9-digit bound 0.249832539 result: ok={ok9} ({msg9}), floor={rec9.get('certified_total_lb')}")

    # 3. ADVERSARIAL NEGATIVE CONTROLS (4/4 MUST REJECT!)
    print("\n--- ADVERSARIAL NEGATIVE CONTROLS (4/4 MUST REJECT) ---")
    nc_results = {}

    ok_nc1, msg_nc1, _ = certify_certificate(cert, Fraction(24983255, 100000000), verbose=False)
    print(f"  NC1 (overclaimed target 0.24983255): rejected={not ok_nc1} | {msg_nc1}")
    assert not ok_nc1
    nc_results["NC1_overclaim"] = {"rejected": True, "reason": msg_nc1}

    c_nc2 = json.loads(json.dumps(cert))
    c_nc2["poisson_poles_xy"][0]["re"] = "9/10"
    c_nc2["poisson_poles_xy"][0]["im"] = "6/10"
    ok_nc2, msg_nc2, _ = certify_certificate(c_nc2, target, verbose=False)
    print(f"  NC2 (pole outside unit disk):       rejected={not ok_nc2} | {msg_nc2}")
    assert not ok_nc2
    nc_results["NC2_pole_outside_D"] = {"rejected": True, "reason": msg_nc2}

    c_nc3 = json.loads(json.dumps(cert))
    c_nc3["c_weights"][0] = "9/10"
    ok_nc3, msg_nc3, _ = certify_certificate(c_nc3, target, verbose=False)
    print(f"  NC3 (budget B >= 1):                rejected={not ok_nc3} | {msg_nc3}")
    assert not ok_nc3
    nc_results["NC3_budget_ge_1"] = {"rejected": True, "reason": msg_nc3}

    c_nc4 = json.loads(json.dumps(cert))
    f_a1 = Fraction(c_nc4["a_cos_weights"][0]) + Fraction(1, 100)
    c_nc4["a_cos_weights"][0] = f"{f_a1.numerator}/{f_a1.denominator}"
    ok_nc4, msg_nc4, _ = certify_certificate(c_nc4, target, verbose=False)
    print(f"  NC4 (corrupted a_1 by +0.01):       rejected={not ok_nc4} | {msg_nc4}")
    assert not ok_nc4
    nc_results["NC4_corrupted_a1"] = {"rejected": True, "reason": msg_nc4}

    rec["certificate_sha256"] = sha
    rec["benchmark_2poly_lb"] = b_rec["certified_total_lb"]
    rec["tight_9digit_0_249832539_passed"] = ok9
    if ok9:
        rec["tight_9digit_certified_floor"] = rec9["certified_total_lb"]
    rec["negative_controls"] = nc_results

    out_path = BASE / "certificates" / "c82a_py_receipt.json"
    out_path.write_text(json.dumps(rec, indent=2), encoding="utf-8")
    print(f"\nALL CHECKS PASSED! Saved receipt to {out_path}")


if __name__ == "__main__":
    main()
