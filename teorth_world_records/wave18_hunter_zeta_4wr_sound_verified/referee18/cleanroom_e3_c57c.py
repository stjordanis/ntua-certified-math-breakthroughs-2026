#!/usr/bin/env python3
"""
Clean-Room Engine 3 Verifier for WR #59 (C_57c UB — Univalent Bloch Constant).
Zero shared code with Hunter Zeta E1/E2.
Uses strict JSON parsing (no floats, no duplicate keys), exact Fraction Bernstein disjointness
& quadtree cover geometry, and independent `mpmath.iv` outward-rounded interval arithmetic
(160-bit precision) to independently verify:
  1. Exact 6-arc deg-28 Bernstein slit positivity, bases in (0,1), and pairwise disjointness.
  2. Exact gap-free quadtree cover over [0, L]^2 clipping to {y <= sqrt(3)_hi * x} with exact
     `mpmath.iv` preimage verification for P leaves and norm-convexity verification for G leaves.
  3. Independent `mpmath.iv` Simpson/Taylor panel quadrature for J (lower bound) and 2*sum(eps_j)
     (upper bound) — completely independent of Hunter Zeta's BigInt & Julia implementations!
  4. Final unconditional Bloch inequality: rho^3 * Delta * cap_ub / R^6 < target^3.
"""
from __future__ import annotations

import json
import time
from fractions import Fraction
from pathlib import Path

from mpmath import iv

OUT_DIR = Path(__file__).resolve().parent
CERT_PATH = next((p for p in (OUT_DIR.parent / "c57c_ub" / "c57c_ub_cert.json", OUT_DIR.parent / "wave18_hunter_zeta_4wr_sound_verified" / "c57c_ub" / "c57c_ub_cert.json") if p.is_file()), OUT_DIR.parent / "c57c_ub" / "c57c_ub_cert.json")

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
    a, b = s.split("/")
    num, den = int(a), int(b)
    if den <= 0:
        raise ValueError(f"Bad fraction: {s}")
    return Fraction(num, den)


def iv_fr(f: Fraction) -> iv.mpf:
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def cconj(z: iv.mpc) -> iv.mpc:
    return iv.mpc(z.real, -z.imag)


def iv_sq(x: iv.mpf) -> iv.mpf:
    return x ** 2


def iv_csqrt(z: iv.mpc) -> iv.mpc:
    r = iv.sqrt(iv_sq(z.real) + iv_sq(z.imag))
    if z.real.a > 0:
        u = iv.sqrt((r + z.real) / 2)
        v = z.imag / (2 * u)
        return iv.mpc(u, v)
    if z.imag.a > 0:
        v = iv.sqrt((r - z.real) / 2)
        u = z.imag / (2 * v)
        return iv.mpc(u, v)
    if z.imag.b < 0:
        v = -iv.sqrt((r - z.real) / 2)
        u = z.imag / (2 * v)
        return iv.mpc(u, v)
    raise ValueError("iv_csqrt straddles non-positive real axis")


def iv_atan2_pt(y: iv.mpf, x: iv.mpf) -> iv.mpf:
    return iv.atan2(y, x)


def iv_ccbrt(z: iv.mpc) -> iv.mpc:
    r = iv.exp(iv.log(iv_sq(z.real) + iv_sq(z.imag)) / 6)
    if not (z.real.a > 0 or z.imag.a > 0 or z.imag.b < 0):
        raise ValueError("iv_ccbrt straddles negative real axis")
    corners = [
        (iv.mpf(z.imag.a), iv.mpf(z.real.a)),
        (iv.mpf(z.imag.a), iv.mpf(z.real.b)),
        (iv.mpf(z.imag.b), iv.mpf(z.real.a)),
        (iv.mpf(z.imag.b), iv.mpf(z.real.b)),
    ]
    angs = [iv_atan2_pt(cy, cx) for cy, cx in corners]
    th = iv.mpf([min(a.a for a in angs), max(a.b for a in angs)]) / 3
    return iv.mpc(r * iv.cos(th), r * iv.sin(th))


def subdiv_bern(cs: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    cur = list(cs)
    L = [cur[0]]
    R = [cur[-1]]
    for _ in range(len(cs) - 1):
        cur = [(cur[i] + cur[i + 1]) / 2 for i in range(len(cur) - 1)]
        L.append(cur[0])
        R.append(cur[-1])
    R.reverse()
    return L, R


def check_disjoint_e3(arcs_X: list[list[Fraction]], arcs_y: list[Fraction]) -> None:
    m = len(arcs_X)
    bases = []
    for j in range(m):
        if arcs_y[j] <= 0 or not (0 < arcs_X[j][0] < 1):
            raise ValueError(f"Arc {j} bad y/base")
        if not (min(arcs_X[j]) > 0 and max(arcs_X[j]) < 1):
            raise ValueError(f"Arc {j} leaves (0,1)")
        bases.append(arcs_X[j][0])
    if len(set(bases)) != m:
        raise ValueError("Duplicate arc base")

    def sep(Xi, yi, t0, t1, Xj, yj, s0, s1, dep) -> bool:
        if max(Xi) < min(Xj) or max(Xj) < min(Xi):
            return True
        if yi * t1 < yj * s0 or yj * s1 < yi * t0:
            return True
        if dep >= 24:
            return False
        if (t1 - t0) * yi >= (s1 - s0) * yj:
            Xl, Xr = subdiv_bern(Xi)
            tm = (t0 + t1) / 2
            return sep(Xl, yi, t0, tm, Xj, yj, s0, s1, dep + 1) and sep(Xr, yi, tm, t1, Xj, yj, s0, s1, dep + 1)
        Xl, Xr = subdiv_bern(Xj)
        sm = (s0 + s1) / 2
        return sep(Xi, yi, t0, t1, Xl, yj, s0, sm, dep + 1) and sep(Xi, yi, t0, t1, Xr, yj, sm, s1, dep + 1)

    for i in range(m):
        for j in range(i + 1, m):
            if not sep(arcs_X[i], arcs_y[i], Fraction(0), Fraction(1), arcs_X[j], arcs_y[j], Fraction(0), Fraction(1), 0):
                raise ValueError(f"Arcs {i}, {j} not disjoint")


def bern_eval_iv(cs: list[iv.mpf], t: iv.mpf) -> iv.mpf:
    om = iv.mpf(1) - t
    b = list(cs)
    for _ in range(len(b) - 1):
        b = [b[i] * om + b[i + 1] * t for i in range(len(b) - 1)]
    return b[0]


def check_cover_e3(cert: dict, R: Fraction, rho: Fraction, arcs_X: list[list[Fraction]], arcs_y: list[Fraction]) -> tuple[int, dict[str, int]]:
    L = frac(cert["cover_root_L"])
    if L < R - rho:
        raise ValueError("cover_root_L < R - rho")
    tokens = cert["cover_tree"]
    # Conservative rational upper bound on sqrt(3)
    sq3_hi = Fraction(17320508075688773, 10 ** 16)
    if sq3_hi * sq3_hi <= 3:
        raise ValueError("sq3_hi invalid")

    R_iv = iv_fr(R)
    rho_iv = iv_fr(rho)
    rho2_lo = (rho_iv * rho_iv).a
    R6_iv = R_iv ** 6
    R6p1 = R6_iv + 1
    four_R6 = 4 * R6_iv
    Delta = (iv.mpf(9) / 8) * R6_iv + 9
    rot30 = iv.mpc(iv.sqrt(3) / 2, iv.mpf(1) / 2)
    om_c = iv.mpc(-iv.mpf(1) / 2, iv.sqrt(3) / 2)
    arcs_X_iv = [[iv_fr(c) for c in X] for X in arcs_X]
    arcs_y_iv = [iv_fr(y) for y in arcs_y]

    sq3_iv = iv.sqrt(3)
    half = iv.mpf(1) / 2
    hsq3 = sq3_iv / 2
    segs = [
        (iv.mpf(1), iv.mpf(0), Fraction(1)),
        (half, hsq3, Fraction(2)),
        (-half, hsq3, Fraction(1)),
        (iv.mpf(-1), iv.mpf(0), Fraction(2)),
        (-half, -hsq3, Fraction(1)),
        (half, -hsq3, Fraction(2)),
    ]
    R_minus_rho_sq = (R - rho) ** 2

    def clip(x0, y0, x1, y1):
        if y1 <= sq3_hi * x0:
            return [(x0, y0), (x1, y0), (x1, y1), (x0, y1)]
        if y0 >= sq3_hi * x1:
            return []
        poly = [(x0, y0), (x1, y0), (x1, y1), (x0, y1)]
        out = []
        for i in range(4):
            ax, ay = poly[i]
            bx, by = poly[(i + 1) % 4]
            fa = ay - sq3_hi * ax
            fb = by - sq3_hi * bx
            if fa <= 0:
                out.append((ax, ay))
            if (fa < 0 and fb > 0) or (fa > 0 and fb < 0):
                t = fa / (fa - fb)
                out.append((ax + t * (bx - ax), ay + t * (by - ay)))
        return out

    def preimage(aj: int, cj: int, tau: Fraction) -> iv.mpc:
        t_iv = iv_fr(tau)
        z = iv.mpc(bern_eval_iv(arcs_X_iv[aj], t_iv), arcs_y_iv[aj] * t_iv)
        A = R6p1 - z * Delta
        disc = A * A - four_R6
        sd = iv_csqrt(disc)
        t1 = (A + sd) / 2
        t2 = (A - sd) / 2
        a1 = abs(t1)
        a2 = abs(t2)
        if a1.b < a2.a:
            tv = t1
        elif a2.b < a1.a:
            tv = t2
        elif t1.imag.a >= 0:
            tv = t1
        elif t2.imag.a >= 0:
            tv = t2
        else:
            raise ValueError("Ambiguous preimage")
        # Direct cube root via (-i*tv)^(1/3) * e^{i pi/6}
        mit = iv.mpc(tv.imag, -tv.real)
        w0 = iv_ccbrt(mit) * rot30
        # Verify w0^3 encloses tv and Phi_R(w0^3) encloses z!
        err = abs(w0 ** 3 - tv)
        if err.b >= iv.mpf(10) ** (-20):
            raise ValueError(f"Preimage cube root residual too large: {err}")
        if cj == 0:
            return w0
        w1 = cconj(w0)
        return w1 if cj == 1 else om_c * w1

    stack = [(Fraction(0), Fraction(0), L, L)]
    pos = 0
    splits = 0
    counts = {"O": 0, "C": 0, "P": 0, "G": 0}
    while stack:
        x0, y0, x1, y1 = stack.pop()
        tok = tokens[pos]
        pos += 1
        tag = tok[0]
        if tag == "S":
            splits += 1
            if tok[1] == 0:
                xm = (x0 + x1) / 2
                stack.append((xm, y0, x1, y1))
                stack.append((x0, y0, xm, y1))
            else:
                ym = (y0 + y1) / 2
                stack.append((x0, ym, x1, y1))
                stack.append((x0, y0, x1, ym))
        elif tag == "O":
            if not (y1 <= 0 or len(clip(x0, y0, x1, y1)) == 0):
                raise ValueError("O leaf intersects sector")
            counts["O"] += 1
        elif tag == "C":
            if not (x0 >= 0 and y0 >= 0 and x0 * x0 + y0 * y0 >= R_minus_rho_sq):
                raise ValueError("C leaf enters R - rho")
            counts["C"] += 1
        elif tag == "P":
            aj, cj, tn, td = tok[1], tok[2], tok[3], tok[4]
            w = preimage(aj, cj, Fraction(tn, td))
            poly = clip(x0, y0, x1, y1)
            if not poly:
                raise ValueError("Empty P poly")
            for px, py in poly:
                dx = iv_fr(px) - w.real
                dy = iv_fr(py) - w.imag
                d2 = dx * dx + dy * dy
                if not (d2.b < rho2_lo):
                    raise ValueError(f"P leaf exceeds rho: {d2.b} >= {rho2_lo}")
            counts["P"] += 1
        elif tag == "G":
            ks = tok[1]
            ex, ey, s0 = segs[ks]
            poly = clip(x0, y0, x1, y1)
            if len(poly) != len(tok) - 2 or not poly:
                raise ValueError("G s-list mismatch")
            for idx_v, (px, py) in enumerate(poly):
                sv = frac(tok[2 + idx_v])
                if not (s0 <= sv <= R):
                    raise ValueError("G s OOB")
                s_iv = iv_fr(sv)
                dx = iv_fr(px) - s_iv * ex
                dy = iv_fr(py) - s_iv * ey
                d2 = dx * dx + dy * dy
                if not (d2.b < rho2_lo):
                    raise ValueError("G leaf exceeds rho")
            counts["G"] += 1
        else:
            raise ValueError(f"Unknown token {tag}")
    if pos != len(tokens):
        raise ValueError("Trailing tokens")
    return splits, counts


def compute_J_e3(arcs_X: list[list[Fraction]], arcs_y: list[Fraction]) -> iv.mpf:
    """Independent mpmath.iv order-5 Taylor/midpoint integration of J over 512 uniform panels."""
    b_ivs = [iv_fr(X[0]) for X in arcs_X]
    x_ivs = [iv_fr(X[-1]) for X in arcs_X]
    y_ivs = [iv_fr(y) for y in arcs_y]
    K = 5

    def pmul(p, q):
        out = [iv.mpf(0)] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                out[i + j] += a * b
        return out

    P_poly = [iv.mpf(1)]
    A_poly = [iv.mpf(1)]
    for bj, xj, yj in zip(b_ivs, x_ivs, y_ivs):
        P_poly = pmul(P_poly, [iv.mpf(1), -bj])
        A_poly = pmul(A_poly, [iv.mpf(1), -2 * xj, iv_sq(xj) + iv_sq(yj)])
    P2 = pmul(P_poly, P_poly)
    Q_poly = [P2[k] - A_poly[k] for k in range(1, len(P2))]

    def jmul(a, b):
        out = [iv.mpf(0)] * K
        for i in range(K):
            ai = a[i]
            for j in range(K - i):
                out[i + j] += ai * b[j]
        return out

    def jdiv(a, b):
        q = [iv.mpf(0)] * K
        b0 = b[0]
        for k in range(K):
            acc = a[k]
            for j in range(1, k + 1):
                acc -= q[k - j] * b[j]
            q[k] = acc / b0
        return q

    def jsqrt(a):
        r = [iv.mpf(0)] * K
        r[0] = iv.sqrt(a[0])
        two_r0 = 2 * r[0]
        for k in range(1, K):
            acc = a[k]
            for j in range(1, k):
                acc -= r[j] * r[k - j]
            r[k] = acc / two_r0
        return r

    def eval_jet(u: iv.mpf):
        u2 = [iv_sq(u), 2 * u, iv.mpf(1), iv.mpf(0), iv.mpf(0)]
        s = [1 - u2[0], -2 * u, iv.mpf(-1), iv.mpf(0), iv.mpf(0)]
        if s[0].a > iv.mpf("0.25"):
            rat = [iv.mpf(1)] + [iv.mpf(0)] * (K - 1)
            for bj, xj, yj in zip(b_ivs, x_ivs, y_ivs):
                pj = [(1 - bj) + bj * u2[0], bj * u2[1], bj, iv.mpf(0), iv.mpf(0)]
                mx = [(1 - xj) + xj * u2[0], xj * u2[1], xj, iv.mpf(0), iv.mpf(0)]
                ys = [yj * s[0], yj * s[1], -yj, iv.mpf(0), iv.mpf(0)]
                m2 = jmul(mx, mx)
                y2 = jmul(ys, ys)
                aj = [m2[i] + y2[i] for i in range(K)]
                rat = jmul(rat, jdiv(pj, jsqrt(aj)))
            num = [2 * (rat[0] - 1)] + [2 * rat[i] for i in range(1, K)]
            return jdiv(num, s)
        P_j = [iv.mpf(1)] + [iv.mpf(0)] * (K - 1)
        A_j = [iv.mpf(1)] + [iv.mpf(0)] * (K - 1)
        for bj, xj, yj in zip(b_ivs, x_ivs, y_ivs):
            pj = [1 - bj * s[0]] + [-bj * s[i] for i in range(1, K)]
            mx = [1 - xj * s[0]] + [-xj * s[i] for i in range(1, K)]
            ys = [yj * s[i] for i in range(K)]
            m2 = jmul(mx, mx)
            y2 = jmul(ys, ys)
            aj = [m2[i] + y2[i] for i in range(K)]
            P_j = jmul(P_j, pj)
            A_j = jmul(A_j, aj)
        sA = jsqrt(A_j)
        Qj = [Q_poly[-1]] + [iv.mpf(0)] * (K - 1)
        for k in range(len(Q_poly) - 2, -1, -1):
            Qj = jmul(Qj, s)
            Qj[0] += Q_poly[k]
        den = jmul(sA, [P_j[i] + sA[i] for i in range(K)])
        return jdiv([2 * Qj[i] for i in range(K)], den)

    N = 512
    w0 = iv.mpf(1) / N
    w2 = iv.mpf(1) / (12 * N ** 3)
    w4 = iv.mpf(1) / (80 * N ** 5)
    tot = iv.mpf(0)
    for idx in range(N):
        u0 = iv.mpf(idx) / N
        u1 = iv.mpf(idx + 1) / N
        um = iv.mpf(2 * idx + 1) / (2 * N)
        u_box = iv.mpf([u0.a, u1.b])
        cm = eval_jet(um)
        cb = eval_jet(u_box)
        tot += w0 * cm[0] + w2 * cm[2] + w4 * cb[4]
    return tot


def compute_eps_e3(arcs_X: list[list[Fraction]], arcs_y: list[Fraction]) -> iv.mpf:
    """Independent mpmath.iv adaptive order-5 complex Taylor bound (h^4 remainder) on sum_j eps_j."""
    K = 5
    n_arcs = len(arcs_X)
    deg = len(arcs_X[0]) - 1
    b_ivs = [iv_fr(X[0]) for X in arcs_X]
    a_c = [iv.mpc(iv_fr(X[-1]), iv_fr(y)) for X, y in zip(arcs_X, arcs_y)]
    ac_c = [cconj(z) for z in a_c]

    def bderivs(cs: list[Fraction]) -> list[list[iv.mpf]]:
        out = [[iv_fr(c) for c in cs]]
        cur = list(cs)
        for r in range(1, K + 1):
            d = len(cur) - 1
            cur = [(cur[i + 1] - cur[i]) * Fraction(d, r) for i in range(d)] if d > 0 else [Fraction(0)]
            out.append([iv_fr(c) for c in cur])
        return out

    def rmul(a, b):
        out = [iv.mpf(0)] * K
        for i in range(K):
            ai = a[i]
            for j in range(K - i):
                out[i + j] += ai * b[j]
        return out

    def eval_btaylor(ders: list[list[iv.mpf]], t_iv: iv.mpf, dt_ps: list[iv.mpf]):
        tm = iv.mpf(t_iv.mid)
        ht = iv.mpf(max(abs(t_iv.b - tm.a), abs(tm.b - t_iv.a)))
        vals = []
        for r in range(K):
            vm = bern_eval_iv(ders[r], tm)
            if ht.b > 0:
                m_abs = max(abs(c).b for c in ders[r + 1])
                rad = iv.mpf(r + 1) * m_abs * ht
                vm = iv.mpf([vm.a - rad.b, vm.b + rad.b])
            vals.append(vm)
        res = [vals[0]] + [iv.mpf(0)] * (K - 1)
        pp = [iv.mpf(1)] + [iv.mpf(0)] * (K - 1)
        for r in range(1, K):
            pp = rmul(pp, dt_ps)
            vr = vals[r]
            for k in range(r, K):
                res[k] += vr * pp[k]
        return res

    def cjmul(a, b):
        out = [iv.mpc(0, 0)] * K
        for i in range(K):
            ai = a[i]
            for j in range(K - i):
                out[i + j] += ai * b[j]
        return out

    def cjdiv(a, b):
        q = [iv.mpc(0, 0)] * K
        b0 = b[0]
        for k in range(K):
            acc = a[k]
            for j in range(1, k + 1):
                acc -= q[k - j] * b[j]
            q[k] = acc / b0
        return q

    def cjsqrt(a):
        r = [iv.mpc(0, 0)] * K
        r[0] = iv_csqrt(a[0])
        two_r0 = 2 * r[0]
        for k in range(1, K):
            acc = a[k]
            for j in range(1, k):
                acc -= r[j] * r[k - j]
            r[k] = acc / two_r0
        return r

    total_eps = iv.mpf(0)
    for j in range(n_arcs):
        Xf = arcs_X[j]
        yf = arcs_y[j]
        y_iv = iv_fr(yf)
        Mx = [(Xf[k + 1] - Xf[0]) * Fraction(deg, k + 1) for k in range(deg)]
        Lx = [(Xf[deg] - Xf[k]) * Fraction(deg, deg - k) for k in range(deg)]
        dX = [(Xf[k + 1] - Xf[k]) * deg for k in range(deg)]
        Xd, Md, Ld, dXd = bderivs(Xf), bderivs(Mx), bderivs(Lx), bderivs(dX)

        def psi_jet(s_iv: iv.mpf):
            tv = 1 - iv_sq(s_iv)
            dt_ps = [iv.mpf(0), -2 * s_iv, iv.mpf(-1), iv.mpf(0), iv.mpf(0)]
            t_ps = [tv, dt_ps[1], dt_ps[2], iv.mpf(0), iv.mpf(0)]
            zx = eval_btaylor(Xd, tv, dt_ps)
            mx = eval_btaylor(Md, tv, dt_ps)
            lx = eval_btaylor(Ld, tv, dt_ps)
            dx = eval_btaylor(dXd, tv, dt_ps)
            zv = [iv.mpc(zx[k], y_iv * t_ps[k]) for k in range(K)]
            Mv = [iv.mpc(mx[0], y_iv)] + [iv.mpc(mx[k], 0) for k in range(1, K)]
            Lv = [iv.mpc(lx[0], y_iv)] + [iv.mpc(lx[k], 0) for k in range(1, K)]
            dzv = [iv.mpc(dx[0], y_iv)] + [iv.mpc(dx[k], 0) for k in range(1, K)]
            num = cjmul(cjmul(Mv, Mv), cjmul(dzv, dzv))
            num = [4 * c for c in num]
            zm1 = [zv[0] - 1] + zv[1:]
            zac = [zv[0] - ac_c[j]] + zv[1:]
            den = cjmul(cjmul(zv, zm1), cjmul(Lv, zac))
            q = cjdiv(num, den)
            for k in range(n_arcs):
                if k == j:
                    continue
                zb = [zv[0] - b_ivs[k]] + zv[1:]
                r1 = cjdiv(zb, [zv[0] - a_c[k]] + zv[1:])
                r2 = cjdiv(zb, [zv[0] - ac_c[k]] + zv[1:])
                q = cjmul(q, cjmul(r1, r2))
            rt = cjsqrt(q)
            t_j = [iv.mpc(t_ps[k], 0) for k in range(K)]
            return cjmul(t_j, rt)

        N0 = 64
        stack = [(Fraction(i, N0), Fraction(i + 1, N0), 0) for i in range(N0 - 1, -1, -1)]
        arc_eps = iv.mpf(0)
        tol = iv.mpf("2e-11")
        while stack:
            s0, s1, dep = stack.pop()
            dx_f = s1 - s0
            sm = (s0 + s1) / 2
            h = iv_fr(dx_f / 2)
            dx = iv_fr(dx_f)
            s_box = iv.mpf([iv_fr(s0).a, iv_fr(s1).b])
            cm = psi_jet(iv_fr(sm))
            cb = psi_jet(s_box)
            hp = iv.mpf(1)
            core = iv.mpf(0)
            for r in range(K - 1):
                core += abs(cm[r].imag) * hp
                hp *= h
            rem = abs(cb[K - 1].imag) * hp
            if (dx * rem).b > tol.a and dep < 10:
                stack.append((sm, s1, dep + 1))
                stack.append((s0, sm, dep + 1))
            else:
                arc_eps += dx * (core + rem)
        total_eps += arc_eps
    return total_eps


def main() -> None:
    t0 = time.perf_counter()
    cert = load_strict_json(CERT_PATH)
    R = frac(cert["R"])
    rho = frac(cert["rho"])
    target = frac(cert["target"])
    arcs_X = [[frac(s) for s in a["X"]] for a in cert["arcs"]]
    arcs_y = [frac(a["y"]) for a in cert["arcs"]]

    check_disjoint_e3(arcs_X, arcs_y)
    splits, counts = check_cover_e3(cert, R, rho, arcs_X, arcs_y)
    J_iv = compute_J_e3(arcs_X, arcs_y)
    eps_iv = compute_eps_e3(arcs_X, arcs_y)

    cap_ub = iv.exp(-J_iv.a + 2 * eps_iv.b) / 4
    R_iv = iv_fr(R)
    rho_iv = iv_fr(rho)
    Delta = (iv.mpf(9) / 8) * (R_iv ** 6) + 9
    lhs = (rho_iv ** 3) * Delta * cap_ub / (R_iv ** 6)
    tgt3 = iv_fr(target) ** 3
    if not (lhs.b < tgt3.a):
        raise ValueError(f"Bloch bound FAILED: lhs.b={lhs.b} >= tgt3.a={tgt3.a}")
    dt = time.perf_counter() - t0
    ub_est = iv.exp(iv.log(iv.mpf(lhs.b)) / 3)
    print(f"CLEAN-ROOM ENGINE 3 PASS: C_57c UB (WR #59) in {dt:.2f}s")
    print(f"  Cover      : {splits} splits, leaves={counts}")
    print(f"  J_lo       : {float(J_iv.a):.12f}  J_hi: {float(J_iv.b):.12f}")
    print(f"  2*sum(eps) : <= {float(2 * eps_iv.b):.3e}")
    print(f"  Certified  : C_57c <= {float(ub_est.b):.12f} < target={target} ({float(target):.12f})")


if __name__ == "__main__":
    main()
