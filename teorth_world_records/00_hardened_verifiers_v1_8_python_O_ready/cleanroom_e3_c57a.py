#!/usr/bin/env python3
"""
Clean-Room Engine 3 Verifier for WR #60 (C_57a UB — Classical Bloch Constant).
Zero shared code with Hunter Zeta E1/E2.
Uses strict JSON loading (rejects floats & duplicate keys) and `mpmath.iv` outward-rounded interval
arithmetic (160-bit precision) WITH TWO CRITICAL MATHEMATICAL FIXES vs Hunter Zeta E1/E2:
  1. FIXED 2D Gauss-Legendre Bernstein-ellipse error prefactor (Trefethen 2008 Thm 4.5):
       (256/15) * rho^{-2n} / (1 - rho^{-2}) = (256/15) * rho^2 * rho^{-2n} / (rho^2 - 1)
     (4x larger than Hunter Zeta's unsound formula `(256/15) * rho^{-2n} / (rho^2 - 1)` at rho=2!)
  2. Symmetric two-sided strip tail `[-2*tail, +2*tail]` on W so W is a true two-sided enclosure.
Checks whether the underlying certificate `c57a_ub_cert.json` STILL proves
  log k < -11076 / 10^9   and   C_57a < 471856428 / 10^9
under the 100% mathematically sound Trefethen 4x error bound!
"""
from __future__ import annotations

import json
import time
from fractions import Fraction
from pathlib import Path

from mpmath import iv

OUT_DIR = Path(__file__).resolve().parent
CERT_PATH = next((p for p in (OUT_DIR.parent / "c57a_ub" / "c57a_ub_cert.json", OUT_DIR.parent / "wave18_hunter_zeta_4wr_sound_verified" / "c57a_ub" / "c57a_ub_cert.json") if p.is_file()), OUT_DIR.parent / "c57a_ub" / "c57a_ub_cert.json")

iv.prec = 160


def load_strict_json(path: Path) -> object:
    def reject_float(s: str) -> None:
        raise ValueError(f"JSON float forbidden: {s}")

    def no_dups(pairs: list[tuple[str, object]]) -> dict[str, object]:
        d: dict[str, object] = {}
        for k, v in pairs:
            if k in d:
                raise ValueError(f"Duplicate JSON key: {k}")
            d[k] = v
        return d

    return json.loads(
        path.read_text(encoding="utf-8"),
        parse_float=reject_float,
        object_pairs_hook=no_dups,
    )


def frac(s: str) -> Fraction:
    parts = s.split("/")
    return Fraction(int(parts[0]), 1 if len(parts) == 1 else int(parts[1]))


def iv_fr(f: Fraction) -> iv.mpf:
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def cconj(z: iv.mpc) -> iv.mpc:
    return iv.mpc(z.real, -z.imag)


def iv_cexp(z: iv.mpc) -> iv.mpc:
    ex = iv.exp(z.real)
    return iv.mpc(ex * iv.cos(z.imag), ex * iv.sin(z.imag))


def iv_ccos(z: iv.mpc) -> iv.mpc:
    ep = iv.exp(z.imag)
    em = 1 / ep
    shy = (ep - em) / 2
    chy = (ep + em) / 2
    return iv.mpc(iv.cos(z.real) * chy, -iv.sin(z.real) * shy)


def iv_csqrt(z: iv.mpc) -> iv.mpc:
    r = iv.sqrt(z.real * z.real + z.imag * z.imag)
    if z.real.a > 0:
        u = iv.sqrt((r + z.real) / 2)
        return iv.mpc(u, z.imag / (2 * u))
    if z.imag.a > 0:
        v = iv.sqrt((r - z.real) / 2)
        return iv.mpc(z.imag / (2 * v), v)
    if z.imag.b < 0:
        v = -iv.sqrt((r - z.real) / 2)
        return iv.mpc(z.imag / (2 * v), v)
    raise ValueError("iv_csqrt straddles non-positive real axis")


def iv_atan(x: iv.mpf) -> iv.mpf:
    return iv.atan2(x, iv.mpf(1))


def iv_asin(x: iv.mpf) -> iv.mpf:
    return iv.atan2(x, iv.sqrt(1 - x * x))


def iv_acos(x: iv.mpf) -> iv.mpf:
    return iv.atan2(iv.sqrt(1 - x * x), x)


def iv_sinh(x: iv.mpf) -> iv.mpf:
    ep = iv.exp(x)
    return (ep - 1 / ep) / 2


def iv_cosh(x: iv.mpf) -> iv.mpf:
    ep = iv.exp(x)
    return (ep + 1 / ep) / 2


def iv_tanh(x: iv.mpf) -> iv.mpf:
    e2 = iv.exp(2 * x)
    return 1 - 2 / (e2 + 1)


def iv_carg(z: iv.mpc) -> iv.mpf:
    if not (z.real.a > 0 or z.imag.a > 0 or z.imag.b < 0):
        raise ValueError("iv_carg straddles negative real axis")
    cs = [(iv.mpf(z.imag.a), iv.mpf(z.real.a)), (iv.mpf(z.imag.a), iv.mpf(z.real.b)),
          (iv.mpf(z.imag.b), iv.mpf(z.real.a)), (iv.mpf(z.imag.b), iv.mpf(z.real.b))]
    angs = [iv.atan2(cy, cx) for cy, cx in cs]
    return iv.mpf([min(a.a for a in angs), max(a.b for a in angs)])


def legendre_p_dp(n: int, x: iv.mpf) -> tuple[iv.mpf, iv.mpf]:
    p0 = iv.mpf(1)
    p1 = x
    for k in range(2, n + 1):
        p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
    dp = n * (p0 - x * p1) / (1 - x * x)
    return p1, dp


def iv_gamma_stirling(x_fr: Fraction) -> iv.mpf:
    # Independent elementary Gamma via recurrence M=25 + mpmath.iv.log/exp + Stirling K=10
    import math
    K = 10
    NB = 2 * (K + 1)
    B = [Fraction(0)] * (NB + 1)
    B[0] = Fraction(1)
    for m in range(1, NB + 1):
        B[m] = -sum(Fraction(math.comb(m + 1, j)) * B[j] for j in range(m)) / (m + 1)
    M = 25
    z = iv_fr(x_fr + M)
    lg = (z - iv.mpf("0.5")) * iv.log(z) - z + iv.log(2 * iv.pi) / 2
    for k in range(1, K + 1):
        lg += iv_fr(B[2 * k] / Fraction(2 * k * (2 * k - 1))) / (z ** (2 * k - 1))
    om = iv_fr(B[2 * (K + 1)] / Fraction(2 * (K + 1) * (2 * K + 1))) / (z ** (2 * K + 1))
    rem = iv.mpf([min(iv.mpf(0).a, om.a), max(iv.mpf(0).b, om.b)])
    lg += rem
    prod = Fraction(1)
    for j in range(M):
        prod *= (x_fr + j)
    return iv.exp(lg) / iv_fr(prod)


def main() -> None:
    t0 = time.perf_counter()
    cert = load_strict_json(CERT_PATH)

    t_iv = iv_fr(frac(cert["t"]))
    radius = iv_fr(frac(cert["radius"]))
    strip_N = cert["strip_N"]
    side_terms = cert["side_terms"]
    q_modes = cert["q_modes"]
    p0_ang = iv_fr(frac(cert["fourier_p0_angle"]))
    f_order = cert["fourier_series_order"]
    gl_n = cert["kite_gl_n"]
    rho_e = iv_fr(frac(cert["kite_rho_e"]))
    box_k = cert["kite_box_k"]
    target_logk = frac(cert["target_logk"])
    target_B = frac(cert["target_B"])

    # 1. Self-certify GL nodes & weights via IVT
    delta = Fraction(1, 10 ** 28)
    gl_pairs = []
    for k in range(gl_n):
        xk = frac(cert["kite_gl_nodes"][k])
        wk = frac(cert["kite_gl_weights"][k])
        p_lo, _ = legendre_p_dp(gl_n, iv_fr(xk - delta))
        p_hi, _ = legendre_p_dp(gl_n, iv_fr(xk + delta))
        if not ((p_lo.b < 0 and p_hi.a > 0) or (p_lo.a > 0 and p_hi.b < 0)):
            raise ValueError(f"GL node {k} IVT failed")
        x_iv = iv.mpf([iv_fr(xk - delta).a, iv_fr(xk + delta).b])
        _, dp = legendre_p_dp(gl_n, x_iv)
        w_iv = iv.mpf(2) / ((1 - x_iv * x_iv) * dp * dp)
        if abs(iv_fr(wk) - w_iv).b >= iv.mpf("1e-22"):
            raise ValueError(f"GL weight {k} mismatch")
        gl_pairs.append((x_iv, w_iv))

    # 2. Fundamental AG constants
    s3 = iv.sqrt(3)
    sigma = 1 / iv.sqrt(1 + s3)
    C_val = 3 + 2 * s3
    b_val = (1 + s3) / 2
    ell = 2 * iv.log(b_val + iv.sqrt(b_val * b_val - 1))  # 2*acosh(b)
    kappa = (2 * iv.pi) / ell
    alpha = iv_acos(iv.sqrt((1 + b_val) / (1 + C_val)))
    sin_alpha = iv.sin(alpha)
    u12 = iv.pi / 12
    asinh_arg = (2 * sigma / (1 - sigma * sigma)) * iv.sin(u12)
    de = iv.log(asinh_arg + iv.sqrt(asinh_arg * asinh_arg + 1))
    atanh_sig = iv.log((1 + sigma) / (1 - sigma)) / 2
    gamma = iv_asin(iv_tanh(atanh_sig - de))
    acosh_C = iv.log(C_val + iv.sqrt(C_val * C_val - 1))
    rm = iv_tanh(acosh_C / 4)
    mu = 2 * rm / (1 + rm * rm)
    if not (radius.b < rm.a):
        raise ValueError("radius >= rm")

    A_AG = iv_gamma_stirling(Fraction(1, 3)) * iv_gamma_stirling(Fraction(11, 12)) * sigma / iv_gamma_stirling(Fraction(1, 4))

    t2 = t_iv * t_iv
    d_iv = (1 + 2 * iv.sqrt(1 - (iv.mpf(9) / 4) * t2)) / 3
    dt2 = d_iv * t2
    aa = (1 - d_iv) / dt2
    bb = (1 - d_iv * d_iv - t2) / dt2
    norm_L = 1 + t_iv / d_iv + aa * t2

    roots24 = [iv.mpc(iv.cos(k * u12), iv.sin(k * u12)) for k in range(24)]

    # 3. Strip area W with symmetric two-sided tail
    def reflect(w: iv.mpc) -> iv.mpc:
        return iv.mpc(0, -1 / sigma) + (1 / (sigma * sigma) - 1) / (cconj(w) - iv.mpc(0, 1 / sigma))

    poles = [
        reflect(iv_cexp(iv.mpc(ell / 2, gamma))) * iv.exp(ell / 2),
        reflect(iv_cexp(iv.mpc(ell, -gamma))) * iv.exp(ell / 2),
    ]
    us = [iv.log(abs(w)) for w in poles]
    vs = [-iv_carg(w) for w in poles]

    delta_s = rm / 8
    side_tail_rad = iv.mpf(40) / (1 << side_terms)
    side_tail = iv.mpf([-side_tail_rad.b, side_tail_rad.b])

    def side(a: iv.mpc, b: iv.mpc, p: iv.mpc) -> iv.mpf:
        ac = cconj(a)
        phi = lambda w: (w - a) / (w + ac)
        u = phi(b)
        w = phi(p) * cconj(u) / abs(u)
        q = (w - rm) / (1 - rm * w)
        qc = cconj(q)
        val = iv.mpf(0)
        for j in range(8):
            x = (2 * j - 7) * delta_s
            a1s = delta_s / (x - q)
            a2s = (-delta_s * qc) / (1 - x * qc)
            if not (abs(a1s).b < iv.mpf("0.5") and abs(a2s).b < iv.mpf("0.5")):
                raise ValueError("side radius >= 1/2")
            c_v = iv.log(abs((x - q) / (1 - x * qc)))
            rs = [c_v]
            ds = []
            x1, x2 = a1s, a2s
            for n in range(1, side_terms + 1):
                df = x1 - x2
                rs.append(df.real / n)
                ds.append(df.imag)
                x1 *= -a1s
                x2 *= -a2s
            # integrate sum_{i,j: i+j even} rs[i]*ds[j] * 2/(i+j+1) via fast exact 128-bit integer convolution!
            B_s = 128
            S_s = 1 << B_s
            def _ti(x):
                l = int(x.a * S_s); h = int(x.b * S_s)
                if iv.mpf(l) > x.a * S_s: l -= 1
                if iv.mpf(h) < x.b * S_s: h += 1
                return l, h
            rsi = [_ti(v) for v in rs]
            dsi = [_ti(v) for v in ds]
            sl, sh = 0, 0
            for i, (r0, r1) in enumerate(rsi):
                for jj in range(i & 1, len(dsi), 2):
                    d0, d1 = dsi[jj]
                    p1, p2, p3, p4 = r0 * d0, r0 * d1, r1 * d0, r1 * d1
                    pl = min(p1, p2, p3, p4) >> B_s
                    ph = -((-max(p1, p2, p3, p4)) >> B_s)
                    den = i + jj + 1
                    sl += (2 * pl) // den
                    sh += -((-(2 * ph)) // den)
            sub = iv.mpf([sl, sh]) / S_s
            val += sub + side_tail
        return val / (2 * iv.pi)

    bot = lambda n: iv_cexp(iv.mpc(n * ell, -alpha))
    top = lambda n: iv_cexp(iv.mpc((2 * n + 1) * ell / 2, alpha))

    def sarea(p: iv.mpc) -> iv.mpf:
        acc = iv.mpf(0)
        for n in range(-strip_N, strip_N + 1):
            acc += side(bot(n), bot(n + 1), p) + side(top(n), top(n - 1), p)
        return acc

    L0 = (2 * strip_N + 1) * ell / 2 - us[1]
    e_mL0 = iv.exp(-L0)
    e_m2L0 = e_mL0 * e_mL0
    cf1 = 2 * iv.cos(vs[0]) / (1 - 2 * e_mL0)
    cf2 = (2 * iv.cos(vs[0]) / iv.cos(alpha)) / (1 - e_m2L0)
    tail = (4 * cf1 * cf2 * acosh_C / (2 * iv.pi)) * e_m2L0 / (1 - iv.exp(-2 * ell))
    rh = [bot(0), bot(1), top(1), top(0)]
    WD = sum((side(rh[j - 1], rh[j], poles[1]) for j in range(4)), iv.mpf(0))
    W_sym_tail = iv.mpf([-2 * tail.b, 2 * tail.b])
    W = 6 * (sarea(poles[0]) + sarea(poles[1]) - WD + W_sym_tail)

    # 4. Developing map bounds
    ee = iv.exp(1)
    q_sig = sigma ** 12
    om_qs = 1 - q_sig
    high = ee * (6 * q_sig / (om_qs ** 2) + 3 * q_sig / (2 * om_qs))
    c_dev = 2 / (3 * s3 - 2 * high)
    q_rm = rm ** 12
    om_qrm = 1 - q_rm
    T0 = c_dev * ee * (q_rm ** 2) * (6 * (2 - q_rm) / (om_qrm ** 2) + iv.mpf("1.5") / om_qrm)
    T1 = c_dev * ee * (q_rm ** 2) * (6 * (4 - 3 * q_rm + q_rm ** 2) / (om_qrm ** 3) + iv.mpf("1.5") * (2 - q_rm) / (om_qrm ** 2))
    rm2 = rm * rm
    den13 = 13 - 15 * rm2
    a1 = -(1 - 3 * rm2) / den13
    err1 = (-a1) * T0 + 12 * (1 - rm2) * T1 / den13
    rho_s = abs(a1) + T0 + err1
    es = 2 * (T0 + err1) + 2 * (rho_s ** 2) / (1 - rho_s)

    # 5. 4-mode Fourier qlow
    p0_iv = iv.exp(-kappa * p0_ang)
    Cf_iv = 1 / (2 * iv_tanh(de / 2) * iv.cos(p0_ang))
    m0 = iv.tan(iv_atan(sin_alpha / iv_sinh(ell / 4)) - iv.pi / 3)
    a_par = kappa * gamma
    fc = 1 / (s3 * A_AG * 2 * iv.cos(gamma))
    r0 = p0_iv * iv.exp(a_par)
    rem1 = Cf_iv * (p0_iv ** 3) / (1 - p0_iv)
    rem2 = Cf_iv * (r0 ** 3) / (1 - r0)
    rhs1 = -m0 / (2 * ell) + iv.mpf([-rem1.b, rem1.b])
    rhs2 = (fc - 1 / ell) / 2 + iv.mpf([-rem2.b, rem2.b])
    d2 = (rhs2 + rhs1 * iv_sinh(a_par)) / (iv_cosh(2 * a_par) - m0 * iv_sinh(a_par))
    d1 = rhs1 + m0 * d2

    Y_poly = [d2 * ell, -d1 * ell, iv.mpf(0), d1 * ell, d2 * ell]
    Ynorm = 2 * ell * (abs(d1) + abs(d2))
    Znorm = 2 * Cf_iv * ell * (p0_iv ** 3) / (1 - p0_iv)
    YZ = Ynorm + Znorm
    errorN = ell * (Znorm / ((1 - YZ) ** 2) + (Ynorm ** (f_order + 1)) / (1 - Ynorm))

    def pmul(a, b):
        out = [iv.mpf(0)] * (len(a) + len(b) - 1)
        for i, ai in enumerate(a):
            for j, bj in enumerate(b):
                out[i + j] += ai * bj
        return out

    negY = [-c for c in Y_poly]
    Yp = [[iv.mpf(1)]]
    for _ in range(f_order):
        Yp.append(pmul(Yp[-1], negY))

    def fc_n(n: int) -> iv.mpf:
        acc = iv.mpf(0)
        for k in range(f_order + 1):
            idx = n + 2 * k
            if 0 <= idx < len(Yp[k]):
                acc += Yp[k][idx]
        return ell * acc + iv.mpf([-errorN.b, errorN.b])

    cs = [fc_n(n) for n in range(1, q_modes + 1)]
    M_tail = q_modes + 1
    c_tail = ell * (Znorm * (1 + 2 * Ynorm + Znorm) + (YZ ** 3) / (1 - YZ)) if q_modes == 4 else ell * (Znorm + (YZ ** 2) / (1 - YZ))

    qlow = iv.mpf(0)
    for u, v in zip(us, vs):
        r = iv.exp(-kappa * v)
        e_mp = iv.exp(-M_tail * kappa * iv.pi)
        k_fac = 2 * (1 + e_mp) / (1 - e_mp * e_mp)
        tailL = k_fac * kappa * (r ** M_tail) * (M_tail - (M_tail - 1) * r) / ((1 - r) ** 2)
        qs = iv.mpf(0)
        for n in range(1, q_modes + 1):
            x = n * kappa
            tv = iv.tan(v)
            kern = ((x - tv) * iv.exp(-x * v) + (x + tv) * iv.exp(-x * (iv.pi - v))) / (1 - iv.exp(-2 * iv.pi * x))
            fac = (iv.mpf(1) if n % 2 == 0 else iv.mpf(-1)) - iv.exp(-x * iv.pi)
            qs += cs[n - 1] * fac * kern * iv.sin(x * u)
        qlow += (s3 / 2) * (qs - c_tail * tailL)

    print(f"  [E3 C_57a] W={float(W.b):.9f}, qlow={float(qlow.a):.9f}, A_AG={float(A_AG.mid):.12f}")

    # 6. X0, E0, and Kite XK with FIXED Trefethen 4x error bound!
    def chart_step(p: iv.mpc, j: int) -> iv.mpc:
        z = p * roots24[(-j) % 24]
        return (mu - z) / (1 - mu * z)

    def mean_arc(n: int, lo: int, hi: int) -> iv.mpc:
        if n == 0:
            return iv.mpc(iv.mpf(hi - lo) / 24, 0)
        num = roots24[(hi * n) % 24] - roots24[(lo * n) % 24]
        den = 2 * iv.pi * n
        return iv.mpc(num.imag / den, -num.real / den)

    B128 = 128
    S128 = 1 << B128

    def to_i128(x: iv.mpf) -> tuple[int, int]:
        # Rigorous outward conversion of mpmath.iv interval to 128-bit fixed-point integer pair
        lo = int(x.a * S128)
        hi = int(x.b * S128)
        # Ensure floor/ceil regardless of sign (int truncates toward 0)
        if iv.mpf(lo) > x.a * S128:
            lo -= 1
        if iv.mpf(hi) < x.b * S128:
            hi += 1
        return lo, hi

    def hilbert_quad_iv(vec_re: list[iv.mpf], vec_im: list[iv.mpf] | None = None) -> iv.mpf:
        # Exact outward-rounded sum_{j,k} (re_j*re_k + im_j*im_k) / (j + k + 2) in 128-bit integer math!
        n = len(vec_re)
        re_i = [to_i128(v) for v in vec_re]
        im_i = [to_i128(v) for v in vec_im] if vec_im is not None else None
        acc_lo = 0
        acc_hi = 0
        for j in range(n):
            r0, r1 = re_i[j]
            if r0 >= 0:
                d_lo, d_hi = (r0 * r0) >> B128, -((-(r1 * r1)) >> B128)
            elif r1 <= 0:
                d_lo, d_hi = (r1 * r1) >> B128, -((-(r0 * r0)) >> B128)
            else:
                m = -r0 if -r0 > r1 else r1
                d_lo, d_hi = 0, -((-(m * m)) >> B128)
            if im_i is not None:
                i0, i1 = im_i[j]
                if i0 >= 0:
                    d_lo += (i0 * i0) >> B128
                    d_hi += -((-(i1 * i1)) >> B128)
                elif i1 <= 0:
                    d_lo += (i1 * i1) >> B128
                    d_hi += -((-(i0 * i0)) >> B128)
                else:
                    m = -i0 if -i0 > i1 else i1
                    d_hi += -((-(m * m)) >> B128)
            den = 2 * j + 2
            acc_lo += d_lo // den
            acc_hi += -((-d_hi) // den)
            for k in range(j + 1, n):
                kr0, kr1 = re_i[k]
                p1, p2, p3, p4 = r0 * kr0, r0 * kr1, r1 * kr0, r1 * kr1
                lo = min(p1, p2, p3, p4) >> B128
                hi = -((-max(p1, p2, p3, p4)) >> B128)
                if im_i is not None:
                    i0, i1 = im_i[j]
                    ki0, ki1 = im_i[k]
                    q1, q2, q3, q4 = i0 * ki0, i0 * ki1, i1 * ki0, i1 * ki1
                    lo += min(q1, q2, q3, q4) >> B128
                    hi += -((-max(q1, q2, q3, q4)) >> B128)
                den2 = j + k + 2
                acc_lo += (2 * lo) // den2
                acc_hi += -((-(2 * hi)) // den2)
        return iv.mpf([acc_lo, acc_hi]) / S128

    def mode_energy(m: int, plus: list[iv.mpc], minus: list[iv.mpc]) -> iv.mpf:
        nlen = len(plus)
        if m == 0:
            return hilbert_quad_iv([z.real for z in plus])
        L = (2 * m) * plus[m - 1] if m <= nlen else iv.mpc(0, 0)
        H = [iv.mpc(0, 0) if n == m - 1 else (iv.mpf(n + m + 1) / (n - m + 1)) * plus[n] + cconj(minus[n])
             for n in range(nlen)]
        i1 = sum((H[n] / (m + 1 + n) for n in range(nlen)), iv.mpc(0, 0)) - L / (4 * m * m)
        i2_sq = hilbert_quad_iv([z.real for z in H], [z.imag for z in H])
        s2 = sum((H[n] / ((n + m + 1) ** 2) for n in range(nlen)), iv.mpc(0, 0))
        cross = (cconj(L) * s2).real
        L2 = L.real ** 2 + L.imag ** 2
        i1_2 = i1.real ** 2 + i1.imag ** 2
        i2 = i2_sq - 2 * cross + L2 / (4 * m * m * m)
        return (i2 - 2 * m * i1_2) / 2

    rad2 = radius * radius
    rad_rm_12 = (radius / rm) ** 12
    t_aa_m_bb2 = t_iv * (aa - bb / 2)
    t_bb_half = t_iv * bb / 2
    inv_d = 1 / d_iv

    # Kite constants
    x0_k = sigma ** 12
    Kt = iv.mpf("13.5") / (1 - x0_k) + 6 * x0_k / ((1 - x0_k) ** 2)
    cA2 = c_dev * ee * Kt
    sig_rm_12 = (sigma / rm) ** 12
    dA_max = err1 * sig_rm_12 + cA2 * (x0_k ** 2)
    Bmax = abs(a1) * sig_rm_12
    den_k = (1 - Bmax - dA_max) * (1 - Bmax)
    ce1 = 2 * err1 * (1 + Bmax) / den_k
    ce2 = 2 * cA2 * (1 + Bmax) / den_k

    # FIXED Trefethen 2008 Thm 4.5 2D prefactor: (256/15) * rho^{-2n} / (1 - rho^{-2})!
    inv_re = 1 / rho_e
    gl_err_prefac_FIXED = (iv.mpf(256) / 15) * (inv_re ** (2 * gl_n)) / (1 - inv_re * inv_re)
    gl_err_prefac_BUGGY = (iv.mpf(256) / 15) * (inv_re ** (2 * gl_n)) / (rho_e * rho_e - 1)
    print(f"  [E3 C_57a] GL prefactor FIXED={float(gl_err_prefac_FIXED.b):.3e} vs BUGGY={float(gl_err_prefac_BUGGY.b):.3e} (ratio={float((gl_err_prefac_FIXED/gl_err_prefac_BUGGY).mid):.2f}x)")

    Ae = (rho_e + inv_re) / 2
    Be = (rho_e - inv_re) / 2
    e_boxes = []
    for i in range(box_k):
        xr = iv.mpf([(-Ae + (2 * i * Ae) / box_k).a, (-Ae + (2 * (i + 1) * Ae) / box_k).b])
        for j in range(box_k):
            yr = iv.mpf([(-Be + (2 * j * Be) / box_k).a, (-Be + (2 * (j + 1) * Be) / box_k).b])
            e_boxes.append(iv.mpc(xr, yr))

    def r_b_c(phi: iv.mpc) -> iv.mpc:
        cp = iv_ccos(phi)
        return mu / (cp + iv_csqrt(cp * cp - mu * mu))

    hth = u12 / 2
    X0_tot = iv.mpf(0)
    E0_tot = iv.mpf(0)
    XK_tot_FIXED = iv.mpf(0)
    XK_err_FIXED_tot = iv.mpf(0)
    eps_g_max = iv.mpf(0)
    ndisk = 0

    for v in cert["vertices"]:
        mult = v["mult"]
        ndisk += mult
        m_max = v["m_max"]
        nmax = v["nmax"]
        j_orig = v["j"]
        path = v["path"]
        data = v["data"]
        p = iv.mpc(sigma if v["parent"] == "sigma" else sin_alpha, 0)
        if j_orig:
            p = chart_step(p, j_orig)
        for jj in path:
            p = chart_step(p, jj)
        j_eff = 0 if path else j_orig
        s_sgn = 1 if (j_orig or path) else -1
        e1 = a1 * rad_rm_12 * s_sgn

        ap = abs(p)
        tail_g = ((radius / ap) ** (nmax + 1)) / (ap - radius) + (radius ** (nmax + 1)) / (1 - radius)
        if tail_g.b > eps_g_max.b:
            eps_g_max = tail_g

        p_inv = 1 / p
        pc = cconj(p)
        G = []
        ta, tb = p_inv, pc
        rop, rpc = p_inv * radius, pc * radius
        for _ in range(nmax + 1):
            G.append(ta - tb)
            ta *= rop
            tb *= rpc

        ccache = {}
        def gc(n: int):
            if n in ccache:
                return ccache[n]
            ch = Hc = Dc = iv.mpc(0, 0)
            for lo, hi, k, eps in data:
                arc = mean_arc(n, lo, hi)
                h = roots24[(4 * (k - j_eff)) % 24] * arc
                ch += arc
                Hc += h
                Dc = Dc + h if eps > 0 else Dc - h
            third = iv.mpc(-Dc.imag * inv_d, Dc.real * inv_d) - Hc * t_bb_half
            ccache[n] = (ch, Hc, third)
            return ccache[n]

        c0r = gc(0)[0].real
        i0 = iv.mpf(0)
        for n in range(nmax + 1):
            Gn = G[n]
            i0 += (Gn.real * Gn.real + Gn.imag * Gn.imag) * c0r / (2 * n + 2)
            for k in range(n + 1, nmax + 1):
                i0 += 2 * (Gn * cconj(G[k]) * gc(n - k)[0]).real / (n + k + 2)

        # g2 = G^2
        g2 = [iv.mpc(0, 0)] * (2 * nmax + 1)
        for i in range(nmax + 1):
            g2[2 * i] += G[i] * G[i]
            for j in range(i + 1, nmax + 1):
                g2[i + j] += 2 * G[i] * G[j]
        i1 = iv.mpf(0)
        for n, c in enumerate(g2):
            tm = gc(n - 2)[1] / (n + 2)
            te = e1 * (gc(n - 14)[1] - gc(n + 10)[1]) / (n + 14)
            i1 += (c * (tm + te)).real
        X0_tot += mult * rad2 * (i0 + i1) / 2

        Gc = [cconj(g) for g in G]
        def polar(m: int):
            F = [iv.mpc(0, 0)] * (nmax + 13)
            for n in range(nmax + 1):
                g = G[n]
                u = n - 3 - m
                F[n] += g * gc(u)[2] + t_aa_m_bb2 * Gc[n] * gc(-n - 1 - m)[0]
                F[n + 12] += e1 * g * (gc(u - 12)[2] - gc(u + 12)[2])
            return F

        E0_s = iv.mpf(0)
        for m in range(m_max + 1):
            E0_s += mode_energy(m, polar(m), polar(-m))
        E0_tot += mult * rad2 * E0_s

        # Kite quadrature with FIXED error bound!
        pb = cconj(p)
        sa1 = a1 * s_sgn
        sub_xk = iv.mpf(0)
        sub_err = iv.mpf(0)
        for lo, hi, k, eps in data:
            Hc = roots24[(4 * (k - j_eff)) % 24]
            Hbc = cconj(Hc)
            for a_sec in range(lo, hi, 2):
                for half in (0, 1):
                    th0 = (a_sec + iv.mpf("0.5") + half) * u12
                    a_u = a_sec * u12
                    ap2_u = (a_sec + 2) * u12

                    def prep_x(zx: iv.mpc):
                        th = th0 + hth * zx
                        phi = (th - a_u) if half == 0 else (ap2_u - th)
                        rb = r_b_c(phi)
                        dr = (rb - radius) / 2
                        e = iv_cexp(iv.mpc(-th.imag, th.real))
                        eb = iv_cexp(iv.mpc(th.imag, -th.real))
                        return dr, e, eb, Hc * eb * eb, Hbc * e * e, hth * dr / (2 * iv.pi), iv.exp(-th.imag), iv.exp(th.imag)

                    def eval_xy(px, zy: iv.mpc) -> iv.mpc:
                        dr, e, eb, Heb2, Hbe2, jac, _, _ = px
                        r = radius + dr * (1 + zy)
                        xi, ze = r * e, r * eb
                        Gv = 1 / (p - xi) - pb / (1 - pb * xi)
                        Gbv = 1 / (pb - ze) - p / (1 - p * ze)
                        Bx = sa1 * ((xi / rm) ** 12)
                        Bz = sa1 * ((ze / rm) ** 12)
                        r2 = xi * ze
                        eta = ce1 * ((r2 / rm2) ** 6) + ce2 * (r2 ** 12)
                        t1 = Gv * Gbv * (1 - eta)
                        t2a = Heb2 * ((1 + Bz) / (1 + Bx)) * Gv * Gv
                        t2b = Hbe2 * ((1 + Bx) / (1 + Bz)) * Gbv * Gbv
                        return ((t1 + (t2a + t2b) / 2) / 2) * jac * r

                    def eval_ub(px, zy: iv.mpc):
                        dr, e, eb, Heb2, Hbe2, jac, ea, eba = px
                        r = radius + dr * (1 + zy)
                        xi, ze = r * e, r * eb
                        Gv = 1 / (p - xi) - pb / (1 - pb * xi)
                        Gbv = 1 / (pb - ze) - p / (1 - p * ze)
                        ar = abs(r)
                        axi, aze = ar * ea, ar * eba
                        aG, aGb = abs(Gv), abs(Gbv)
                        Bxu = abs(a1) * ((axi / rm) ** 12)
                        Bzu = abs(a1) * ((aze / rm) ** 12)
                        if not (Bxu.b < 1 and Bzu.b < 1):
                            raise ValueError("|Bx| or |Bz| >= 1")
                        r2u = ar * ar
                        etau = ce1 * ((r2u / rm2) ** 6) + ce2 * (r2u ** 12)
                        t1 = aG * aGb * (1 + etau)
                        t2a = abs(Heb2) * ((1 + Bzu) / (1 - Bxu)) * aG * aG
                        t2b = abs(Hbe2) * ((1 + Bxu) / (1 - Bzu)) * aGb * aGb
                        return (((t1 + (t2a + t2b) / 2) / 2) * abs(jac) * ar).b

                    qval = iv.mpc(0, 0)
                    for xk, wk in gl_pairs:
                        px = prep_x(iv.mpc(xk, 0))
                        row = iv.mpc(0, 0)
                        for yk, wl in gl_pairs:
                            row += eval_xy(px, iv.mpc(yk, 0)) * wl
                        qval += row * wk

                    M_hi = iv.mpf(0).b
                    for zx in e_boxes:
                        px = prep_x(zx)
                        for zy in e_boxes:
                            ab = eval_ub(px, zy)
                            if ab > M_hi:
                                M_hi = ab
                    err_q = (gl_err_prefac_FIXED * iv.mpf(M_hi)).b
                    sub_xk += qval.real + iv.mpf([-err_q, err_q])
                    sub_err += err_q
        XK_tot_FIXED += mult * sub_xk
        XK_err_FIXED_tot += mult * sub_err

    eg = eps_g_max * radius * iv.sqrt(iv.mpf(ndisk) / 2)
    sW = iv.sqrt(W)
    sW_eg = sW + eg
    err_x = (2 * sW + eg) * eg + (es / 2) * (sW_eg * sW_eg)
    err_b = (inv_d + t_bb_half) * (es * sW_eg + eg) + t_aa_m_bb2 * eg

    Xlower = X0_tot - err_x + XK_tot_FIXED
    Eterm = (E0_tot - 2 * err_b * iv.sqrt(E0_tot)) / norm_L
    coef = aa * W - bb * Xlower - Eterm
    logk = -(6 * t_iv * qlow) / d_iv + t2 * coef
    B_iv = A_AG * iv.exp(logk)

    dt = time.perf_counter() - t0
    ok_logk = logk.b < iv_fr(target_logk).a
    ok_B = B_iv.b < iv_fr(target_B).a
    print(f"CLEAN-ROOM ENGINE 3 (WITH FIXED 4x TREFETHEN GL BOUND): C_57a UB (WR #60) in {dt:.2f}s")
    print(f"  X0_lo={float(X0_tot.a):.12f}, XK_lo_FIXED={float(XK_tot_FIXED.a):.12f} (total FIXED GL err={float(XK_err_FIXED_tot.b):.3e})")
    print(f"  E0_lo={float(E0_tot.a):.12f}")
    print(f"  logk_hi={float(logk.b):.12e} vs target_logk={float(target_logk):.12e} -> {'PASS' if ok_logk else 'FAIL'}")
    print(f"  B_hi   ={float(B_iv.b):.12f} vs target_B={float(target_B):.12f} -> {'PASS' if ok_B else 'FAIL'}")
    if not (ok_logk and ok_B):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
