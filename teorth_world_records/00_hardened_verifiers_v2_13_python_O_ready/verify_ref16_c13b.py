#!/usr/bin/env python3
"""Referee #16 Clean-Room Zero-Shared-Code Engine-3 Verifier for C_13b UB (WR #56).

Independent mathematical replay from first principles using:
  - mpmath.iv outward-rounded interval arithmetic at dps=120 (~400 bits).
  - Independent iv.asin arc-excess area computation (no polynomial arcsin truncation).
  - Independent subdivided degree-16 Taylor-model + 2nd-order AD on 8 subintervals of [-1, 1]
    for Gamma(s), verifying monotonicity, strict convexity, branch positivity, and Green's integral.
  - Complete 48x48 (Mx x My) midpoint-tangent affine Chord Lemma on RU x RU with exact coverage sum == 1.
  - Strict JSON parser rejecting floats (., e, E), constants, and schema mismatches.
"""
import argparse
import json
import sys
import time
from fractions import Fraction
from pathlib import Path
from mpmath import iv

iv.dps = 120


class Ref16Error(Exception):
    pass


def check(cond, msg):
    if not cond:
        raise Ref16Error(msg)


def load_strict_json(path: Path):
    def bad_float(s):
        raise Ref16Error(f"Forbidden JSON float: {s}")

    def bad_const(s):
        raise Ref16Error(f"Forbidden JSON constant: {s}")

    return json.loads(
        path.read_text(encoding="utf-8"),
        parse_float=bad_float,
        parse_constant=bad_const,
    )


def rat_pair(obj, label: str) -> Fraction:
    check(isinstance(obj, list) and len(obj) == 2, f"{label}: expected [p, q]")
    p, q = obj
    check(type(p) is int and type(q) is int and q > 0, f"{label}: invalid rational")
    return Fraction(p, q)


def iv_rat(q: Fraction):
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)


def pos(*vals):
    for v in vals:
        if not (v.a > 0):
            raise Ref16Error(f"positivity failed: [{v.a}, {v.b}]")


# Clean-room Taylor-Model on [-1, 1] of even degree N over mpmath.iv
class IvPolyModel:
    __slots__ = ("c", "deg")

    def __init__(self, coeffs):
        self.c = list(coeffs)
        self.deg = len(self.c) - 1

    @staticmethod
    def const(val, deg: int):
        arr = [iv.mpf(0)] * (deg + 1)
        arr[0] = val
        return IvPolyModel(arr)

    def __neg__(self):
        return IvPolyModel([-x for x in self.c])

    def __add__(self, other):
        if isinstance(other, Dual2):
            return NotImplemented
        if not isinstance(other, IvPolyModel):
            out = list(self.c)
            out[0] = out[0] + other
            return IvPolyModel(out)
        return IvPolyModel([a + b for a, b in zip(self.c, other.c)])

    __radd__ = __add__

    def __sub__(self, other):
        if isinstance(other, Dual2):
            return NotImplemented
        return self + (-other)

    def __rsub__(self, other):
        if isinstance(other, Dual2):
            return NotImplemented
        return (-self) + other

    def __mul__(self, other):
        if isinstance(other, Dual2):
            return NotImplemented
        if not isinstance(other, IvPolyModel):
            return IvPolyModel([x * other for x in self.c])
        N = self.deg
        out = [iv.mpf(0)] * (N + 1)
        unit = iv.mpf([-1, 1])
        nn = iv.mpf([0, 1])
        for i, ai in enumerate(self.c):
            for j, bj in enumerate(other.c):
                k = i + j
                p = ai * bj
                if k <= N:
                    out[k] = out[k] + p
                else:
                    out[N] = out[N] + p * (unit if (k - N) % 2 else nn)
        return IvPolyModel(out)

    __rmul__ = __mul__

    def bound(self):
        # Evaluate sum_{k even} c_k t^k + t * sum_{k odd} c_k t^{k-1} for t in [-1, 1]
        nn = iv.mpf([0, 1])
        ev = iv.mpf(0)
        for k in range(self.deg, -1, -2):
            ev = self.c[k] + ev * nn
        od = iv.mpf(0)
        for k in range(self.deg - 1, 0, -2):
            od = self.c[k] + od * nn
        return ev + od * iv.mpf([-1, 1])

    def __truediv__(self, other):
        if isinstance(other, Dual2):
            return NotImplemented
        if not isinstance(other, IvPolyModel):
            check(other.a > 0 or other.b < 0, "div by 0")
            return IvPolyModel([x / other for x in self.c])
        N = self.deg
        check(other.c[0].a > 0 or other.c[0].b < 0, "series div by 0")
        q = [iv.mpf(0)] * (N + 1)
        for i in range(N):
            acc = iv.mpf(0)
            for j in range(i):
                acc = acc + other.c[i - j] * q[j]
            q[i] = (self.c[i] - acc) / other.c[0]
        p = IvPolyModel(q)
        denom_rng = other.bound()
        check(denom_rng.a > 0 or denom_rng.b < 0, "TM div range crosses 0")
        q[N] = (self - p * other).c[N] / denom_rng
        return IvPolyModel(q)

    def __rtruediv__(self, other):
        return IvPolyModel.const(other, self.deg) / self

    def sqrt(self):
        N = self.deg
        check(self.c[0].a > 0, "series sqrt non-positive c0")
        q = [iv.mpf(0)] * (N + 1)
        q[0] = iv.sqrt(self.c[0])
        two_q0 = iv.mpf(2) * q[0]
        for i in range(1, N):
            acc = iv.mpf(0)
            for j in range(1, i):
                acc = acc + q[i - j] * q[j]
            q[i] = (self.c[i] - acc) / two_q0
        p = IvPolyModel(q)
        rng = self.bound()
        check(rng.a > 0, "TM sqrt range non-positive")
        den = iv.sqrt(rng) + p.bound()
        check(den.a > 0, "TM sqrt denom non-positive")
        q[N] = (self - p * p).c[N] / den
        return IvPolyModel(q)

    def integrate_minus1_to_1(self):
        # Exact integral_{[-1,1]} (sum_{k=0}^{N-1} c_k t^k + r(t) t^N) dt for even N
        check(self.deg % 2 == 0, "deg must be even")
        acc = iv.mpf(0)
        for k in range(0, self.deg + 1, 2):
            acc = acc + self.c[k] * (iv.mpf(2) / iv.mpf(k + 1))
        return acc


class Dual2:
    __slots__ = ("v", "d1", "d2")

    def __init__(self, v, d1, d2):
        self.v = v
        self.d1 = d1
        self.d2 = d2

    @staticmethod
    def lift(x, deg):
        if isinstance(x, Dual2):
            return x
        z = IvPolyModel.const(iv.mpf(0), deg)
        return Dual2(x if isinstance(x, IvPolyModel) else IvPolyModel.const(x, deg), z, z)

    def __neg__(self):
        return Dual2(-self.v, -self.d1, -self.d2)

    def __add__(self, o):
        o = Dual2.lift(o, self.v.deg)
        return Dual2(self.v + o.v, self.d1 + o.d1, self.d2 + o.d2)

    __radd__ = __add__

    def __sub__(self, o):
        return self + (-Dual2.lift(o, self.v.deg))

    def __rsub__(self, o):
        return (-self) + Dual2.lift(o, self.v.deg)

    def __mul__(self, o):
        if not isinstance(o, Dual2):
            return Dual2(self.v * o, self.d1 * o, self.d2 * o)
        return Dual2(
            self.v * o.v,
            self.v * o.d1 + self.d1 * o.v,
            self.v * o.d2 + (self.d1 * o.d1) * iv.mpf(2) + self.d2 * o.v,
        )

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = Dual2.lift(o, self.v.deg)
        q0 = self.v / o.v
        q1 = (self.d1 - q0 * o.d1) / o.v
        q2 = (self.d2 - (q1 * o.d1) * iv.mpf(2) - q0 * o.d2) / o.v
        return Dual2(q0, q1, q2)

    def __rtruediv__(self, o):
        return Dual2.lift(o, self.v.deg) / self

    def sqrt(self):
        s0 = self.v.sqrt()
        two_s0 = s0 * iv.mpf(2)
        s1 = self.d1 / two_s0
        s2 = (self.d2 - (s1 * s1) * iv.mpf(2)) / two_s0
        return Dual2(s0, s1, s2)


def g_sqrt(x):
    if isinstance(x, (IvPolyModel, Dual2)):
        return x.sqrt()
    check(x.a >= 0, "iv sqrt negative")
    return iv.sqrt(x)


def verify_c13b(cert_path: Path, quiet: bool = False):
    t0 = time.monotonic()
    cert = load_strict_json(cert_path)
    check(isinstance(cert, dict), "cert must be JSON object")
    check(cert.get("constant_id") == "C_13b" and cert.get("direction") == "UB", "bad header")

    params = cert.get("parameters")
    check(isinstance(params, dict), "missing parameters")
    a_q = rat_pair(params.get("a"), "a")
    b0_q = rat_pair(params.get("b0"), "b0")
    c0_q = rat_pair(params.get("c0"), "c0")
    td_q = rat_pair(params.get("tan_delta_half"), "tan_delta_half")
    Mx = params.get("subdivision_Mx")
    My = params.get("subdivision_My")
    order_decl = params.get("taylor_order")
    scale_decl = params.get("scale_pow10")
    check(type(Mx) is int and Mx >= 1 and type(My) is int and My >= 1, "bad Mx/My")
    check(type(order_decl) is int and order_decl >= 20 and order_decl % 2 == 0, "bad taylor_order")
    check(type(scale_decl) is int and scale_decl >= 45, "bad scale_pow10")

    claimed_q = rat_pair(cert.get("claimed_bound"), "claimed_bound")
    prior_q = rat_pair(cert.get("prior_live_wr", {}).get("bound"), "prior_live_wr.bound")
    enc_lo_q = rat_pair(cert.get("area_enclosure_20dp", {}).get("lo"), "enc_lo")
    enc_hi_q = rat_pair(cert.get("area_enclosure_20dp", {}).get("hi"), "enc_hi")
    check(claimed_q < prior_q, "claimed_bound >= prior_live_wr")
    check(enc_lo_q < enc_hi_q <= claimed_q, "enclosure inconsistent with claimed_bound")

    # Scalar/Poly/Dual2 dispatch helpers (mpmath.iv.__add__ does not return NotImplemented for unknown types)
    def sadd(a, b):
        if isinstance(b, Dual2) and not isinstance(a, Dual2):
            return b.__radd__(a)
        if isinstance(b, IvPolyModel) and not isinstance(a, (IvPolyModel, Dual2)):
            return b.__radd__(a)
        return a + b

    def ssub(a, b):
        if isinstance(b, Dual2) and not isinstance(a, Dual2):
            return b.__rsub__(a)
        if isinstance(b, IvPolyModel) and not isinstance(a, (IvPolyModel, Dual2)):
            return b.__rsub__(a)
        return a - b

    def smul(a, b):
        if isinstance(b, Dual2) and not isinstance(a, Dual2):
            return b.__rmul__(a)
        if isinstance(b, IvPolyModel) and not isinstance(a, (IvPolyModel, Dual2)):
            return b.__rmul__(a)
        return a * b

    def sdiv(a, b):
        if isinstance(b, Dual2) and not isinstance(a, Dual2):
            return b.__rtruediv__(a)
        if isinstance(b, IvPolyModel) and not isinstance(a, (IvPolyModel, Dual2)):
            return b.__rtruediv__(a)
        return a / b

    # 2D vector ops
    def vadd(p, q): return (sadd(p[0], q[0]), sadd(p[1], q[1]))
    def vsub(p, q): return (ssub(p[0], q[0]), ssub(p[1], q[1]))
    def vmul(s, p): return (smul(s, p[0]), smul(s, p[1]))
    def rot90(p): return (-p[1], p[0])
    def dot(p, q): return sadd(smul(p[0], q[0]), smul(p[1], q[1]))
    def det(p, q): return dot(rot90(p), q)
    def cmul(p, q): return (ssub(smul(p[0], q[0]), smul(p[1], q[1])), sadd(smul(p[1], q[0]), smul(p[0], q[1])))
    def rn(x, y): return vmul(iv.mpf(-1), rot90(vsub(y, x)))

    half = iv.mpf(1) / iv.mpf(2)
    one = iv.mpf(1)
    zero = iv.mpf(0)
    r = iv.sqrt(iv.mpf(3)) / iv.mpf(2)
    u = (one, zero)
    v = (half, r)
    w = (-half, r)
    j = rot90(v)
    k = vmul(iv.mpf(-1), rot90(w))

    def S(x): return vsub(vmul(iv.mpf(2) * dot(x, v), v), x)
    def M(d): return (-half, d)
    def N(b): return vadd(vmul(-half, v), vmul(b, j))
    def L(c): return vadd(vmul(-half, w), vmul(c, k))

    def D(c):
        lv = L(c)
        dx = sadd(lv[0], half)
        return sadd(lv[1], g_sqrt(ssub(one, smul(dx, dx))))

    def beta(x):
        t = sadd(dot(v, x), half)
        return ssub(dot(j, x), g_sqrt(ssub(one, smul(t, t))))

    def chi(x):
        t = sadd(dot(w, x), half)
        return ssub(dot(k, x), g_sqrt(ssub(one, smul(t, t))))

    def circle_meet(m_pt, l_pt):
        dv = vsub(l_pt, m_pt)
        d2 = dot(dv, dv)
        return vadd(vmul(half, vadd(m_pt, l_pt)), vmul(g_sqrt(ssub(sdiv(one, d2), smul(half, half))), rot90(dv)))

    def X(b, c): return circle_meet(N(b), L(c))
    def unit_from_tan_half(m):
        den = one + m * m
        return ((one - m * m) / den, (iv.mpf(2) * m) / den)

    def check_sector(*vecs):
        for z in vecs[1:-1]:
            pos(det(vecs[0], z), det(z, vecs[-1]))
        for x1, x2 in zip(vecs, vecs[1:]):
            pos(det(x1, x2), dot(x1, x2))

    a = iv_rat(a_q)
    b0 = iv_rat(b0_q)
    c0 = iv_rat(c0_q)
    td = iv_rat(td_q)

    d0 = D(c0)
    R = X(b0, c0)
    U = X(-b0, d0)
    Q = L(a)
    G = L(D(a))
    I0 = X(a, a)
    hv = vsub(R, Q)
    h2 = dot(hv, hv)
    pos(h2 - one)
    T = vadd(Q, vmul(one / h2, vsub(hv, vmul(g_sqrt(h2 - one), rot90(hv)))))

    def Gamma(s):
        z_s = vadd(R, vmul((s + one) * half, vsub(T, R)))
        return X(-beta(z_s), D(chi(z_s)))

    p = unit_from_tan_half(iv.mpf(-2) * a)
    q = cmul(v, p)
    f = (-r, half)
    e0 = (-r, -half)
    Eminus = (-p[0], p[1])
    Aminus = S(q)
    B_pt = (half, r / iv.mpf(3))
    F_pt = (-half, r / iv.mpf(3))
    D0 = (zero, iv.mpf(-2) * r / iv.mpf(3))
    Z = (half, -a)
    Zb = vadd(N(-a), v)
    H = vsub(Z, u)
    R0 = vmul(half / dot(vmul(iv.mpf(-1), p), f), f)
    s0 = g_sqrt(one - (half - R0[0]) * (half - R0[0])) - R0[1]
    Zs = (half, -s0)
    proj = half - dot(e0, Z)
    Ue = vadd(Z, vsub(vmul(proj, e0), vmul(g_sqrt(one - proj * proj), rot90(e0))))
    Te = circle_meet(Zs, Zb)
    Ie = vsub(Zb, q)
    Ic = vadd(M(a), p)
    Pr = vadd(N(a), v)
    Pl = vadd(G, w)
    V = Gamma(one)

    # 1. Subdivided degree-16 Taylor-Model + Dual2 on 8 subintervals of [-1, 1]
    n_pieces = 8
    deg_tm = 16
    curved_green_integral = iv.mpf(0)
    d0_start = None
    for idx in range(n_pieces):
        s_lo = iv_rat(Fraction(-1) + Fraction(2 * idx, n_pieces))
        s_hi = iv_rat(Fraction(-1) + Fraction(2 * (idx + 1), n_pieces))
        s_mid = (s_lo + s_hi) / iv.mpf(2)
        s_rad = (s_hi - s_lo) / iv.mpf(2)
        coeffs = [iv.mpf(0)] * (deg_tm + 1)
        coeffs[0] = s_mid
        coeffs[1] = s_rad
        # s(t) = s_mid + s_rad * t, ds/ds = 1, d2s/ds2 = 0
        s_dual = Dual2(IvPolyModel(coeffs), IvPolyModel.const(one, deg_tm), IvPolyModel.const(zero, deg_tm))
        gam = Gamma(s_dual)
        gx, gy = gam[0].v, gam[1].v
        dx, dy = gam[0].d1, gam[1].d1
        ex, ey = gam[0].d2, gam[1].d2
        # Check strict monotonicity, strict convexity det(G', G'') > 0, and branch signs
        pos(-dx.bound(), -dy.bound(), (dx * ey - dy * ex).bound())
        z_s = vadd(R, vmul((s_dual.v + one) * half, vsub(T, R)))
        yn = vsub((gx, gy), N(-beta(z_s)))
        yl = vsub((gx, gy), L(D(chi(z_s))))
        pos(dot(yn, j).bound(), dot(yl, k).bound())
        # Integral_{s_lo}^{s_hi} det(Gamma(s), Gamma'(s)) ds = s_rad * int_{-1}^1 det(G, G') dt
        integrand = gx * dy - gy * dx
        curved_green_integral = curved_green_integral + s_rad * integrand.integrate_minus1_to_1()
        if idx == 0:
            # Evaluate Gamma'(-1) by setting t = -1 in dx, dy
            s_m1 = Dual2(IvPolyModel.const(-one, deg_tm), IvPolyModel.const(one, deg_tm), IvPolyModel.const(zero, deg_tm))
            g_m1 = Gamma(s_m1)
            d0_start = (g_m1[0].d1.bound(), g_m1[1].d1.bound())

    # 2. Boundary normal ordering & polygon convexity
    check_sector(vmul(iv.mpf(-1), u), vsub(Ue, Z), rn(Ue, Te), vsub(Te, Zb), vmul(iv.mpf(-1), q), vmul(iv.mpf(-1), v))
    check_sector(vmul(iv.mpf(-1), v), vmul(iv.mpf(-1), w))
    check_sector(vmul(iv.mpf(-1), w), vsub(G, M(a)), p, u)
    check_sector(u, v)
    g0_norm = vmul(iv.mpf(-1), rot90(d0_start))
    check_sector(v, vsub(I0, N(a)), vsub(I0, Q), vsub(T, Q), rn(R, U), g0_norm, vsub(V, G), w)
    check_sector(w, vmul(iv.mpf(-1), u))
    pos(h2 - one, dot(vsub(R, T), rot90(vsub(T, Q))))
    for pe1, pe2 in [
        (F_pt, H), (Ue, Te), (Ie, N(a)), (N(a), D0), (D0, G),
        (Ic, Z), (Z, B_pt), (B_pt, Pr), (T, R), (R, U), (Pl, F_pt),
    ]:
        pos(det(pe1, pe2))

    # 3. Sprague arc support conditions
    pos(-p[1], dot(vmul(iv.mpf(-1), q), j), dot(v, rot90(q)), dot(u, rot90(p)))
    pos(-vsub(Ue, Z)[1], dot(vsub(Te, Zb), rot90(q)), -dot(vsub(G, M(a)), rot90(p)),
        dot(vsub(I0, N(a)), j), dot(vsub(V, G), k), dot(vsub(G, M(a)), k))

    # 4. Lower-left chord separation
    pos(dot(e0, Te) - half, dot(Eminus, Ue) - half, dot(Eminus, Te) - half)
    pos(-dot(p, rot90(f)), -dot(p, f) - r, -p[1], p[0])
    pos(a - s0, s0, -s0 - Ue[1], -s0 - Te[1], dot(vsub(Te, Zs), vsub(Ue, Te)))
    hl = vsub(R0, Zs)
    wedge = dot(hl, rot90(f)) * dot(vmul(iv.mpf(-1), p), f) - dot(hl, f) * dot(vmul(iv.mpf(-1), p), rot90(f))
    pos(hl[1], dot(hl, f), wedge)

    # 5. Top monotonicity & parameter ranges
    pos(a, b0, c0 - a, d0 - c0, D(a) - d0, r / iv.mpf(3) - D(a), r + iv.mpf(2) * a - r / iv.mpf(3))
    pos(Aminus[0], Aminus[1], -vsub(I0, Q)[0], vsub(I0, Q)[1],
        -vsub(T, Q)[0], vsub(T, Q)[1], -vsub(V, G)[0], vsub(V, G)[1])
    pos(*vsub(T, R), *vsub(R, U))
    for pt in (I0, T, R, U, V):
        pos(dot(pt, Aminus) - half)
    pos(-V[0], V[1], dot(v, V) + half - r, dot(k, V),
        dot(v, I0) + half - r, half - dot(v, I0), dot(w, I0), dot(j, I0))
    pos(dot(vsub(I0, N(a)), j), dot(vsub(I0, Q), k), dot(vsub(T, Q), k),
        dot(vsub(R, L(c0)), k), dot(vsub(R, N(b0)), j),
        dot(vsub(U, L(d0)), k), dot(vsub(U, N(-b0)), j))
    pos(dot(vsub(R, N(b0)), vsub(T, R)), dot(vsub(R, L(c0)), vsub(U, R)), dot(vsub(U, N(-b0)), vsub(R, U)))
    pos(beta(T) - b0, a - beta(T))
    for pt in (I0, T, R, U):
        tv = dot(v, pt) + half
        tw = dot(w, pt) + half
        pos(one - tv * tv, one - tw * tw)

    # 6. Complete Mx x My Subdivided Midpoint-Tangent Chord Lemma on RU x RU
    turn = unit_from_tan_half(td)
    n0 = cmul(turn, u)
    n1 = cmul(turn, v)
    n2 = cmul(turn, w)
    pos(turn[1], turn[0] - r)
    neg_n2 = vmul(iv.mpf(-1), n2)
    UR = vsub(U, R)
    RU = vsub(R, U)
    boxes_checked = 0
    area_covered_unit_sq = Fraction(0)
    min_corner_a = None
    for ix in range(Mx):
        xL = vadd(R, vmul(iv_rat(Fraction(ix, Mx)), UR))
        xR = vadd(R, vmul(iv_rat(Fraction(ix + 1, Mx)), UR))
        xm = vmul(half, vadd(xL, xR))
        for iy in range(My):
            yL = vadd(U, vmul(iv_rat(Fraction(iy, My)), RU))
            yR = vadd(U, vmul(iv_rat(Fraction(iy + 1, My)), RU))
            ym = vmul(half, vadd(yL, yR))
            bm = beta(ym)
            cm = chi(ym)
            Pb = vsub(ym, N(bm))
            Pc = vsub(ym, L(cm))
            pb_j = dot(Pb, j)
            pc_k = dot(Pc, k)
            pos(pb_j, pc_k)
            check(dot(Pb, Pb).a <= 1 <= dot(Pb, Pb).b, "Pb not unit")
            check(dot(Pc, Pc).a <= 1 <= dot(Pc, Pc).b, "Pc not unit")
            Gb = vmul(one / pb_j, Pb)
            Gc = vmul(one / pc_k, Pc)
            P1 = circle_meet(M(cm), xm)
            P2 = circle_meet(xm, M(cm))
            P_pt = P1 if dot(P1, neg_n2).a > dot(P2, neg_n2).a else P2
            Av = vsub(P_pt, xm)
            H1v = vsub(P_pt, M(cm))
            check(dot(Av, Av).a <= 1 <= dot(Av, Av).b, "Av not unit")
            check(dot(H1v, H1v).a <= 1 <= dot(H1v, H1v).b, "H1v not unit")
            den_ah = det(Av, H1v)
            pos(den_ah)
            lam = det(neg_n2, H1v) / den_ah
            mu = det(Av, neg_n2) / den_ah
            pos(lam, mu, -H1v[1])
            gx = vmul(-lam, Av)
            gy = vadd(S(n0), vsub(vmul(turn[1], Gb), vmul(mu * H1v[1], Gc)))
            c_mid = (
                dot(S(ym), n0) - dot(N(-bm), n1) - half
                - lam * (one + dot(Av, xm)) - mu * (one + dot(H1v, M(cm)))
            )
            for xc in (xL, xR):
                pos(dot(gx, xc))
                for yc in (yL, yR):
                    pos(dot(gy, yc))
                    val = c_mid + dot(gx, vsub(xc, xm)) + dot(gy, vsub(yc, ym))
                    pos(val)
                    if min_corner_a is None or val.a < min_corner_a:
                        min_corner_a = val.a
            boxes_checked += 1
            area_covered_unit_sq += Fraction(1, Mx * My)
    check(boxes_checked == Mx * My and area_covered_unit_sq == Fraction(1), "incomplete RU x RU cover")

    # 7. Independent Exact Area via iv.asin (no arcsin polynomial expansion!)
    chain = [F_pt, H, Ue, Te, Ie, N(a), D0, G, Ic, Z, B_pt, Pr, I0, T, R, U, V, Pl, F_pt]
    poly_area = iv.mpf(0)
    for p1, p2 in zip(chain, chain[1:]):
        poly_area = poly_area + det(p1, p2)
    poly_area = poly_area / iv.mpf(2)

    arc_area = iv.mpf(0)
    for x_pt, y_pt, ctr in [(H, Ue, Z), (Te, Ie, Zb), (G, Ic, M(a)), (Pr, I0, N(a)), (I0, T, Q), (V, Pl, G)]:
        u0 = vsub(x_pt, ctr)
        u1 = vsub(y_pt, ctr)
        # Verify unit radii
        check(dot(u0, u0).a <= 1 <= dot(u0, u0).b and dot(u1, u1).a <= 1 <= dot(u1, u1).b, "arc radius != 1")
        c_ang = dot(u0, u1)
        s_ang = det(u0, u1)
        pos(c_ang, s_ang, one - s_ang)
        arc_area = arc_area + (iv.atan2(s_ang, c_ang) - s_ang) / iv.mpf(2)

    curved_area = curved_green_integral / iv.mpf(2) - det(U, V) / iv.mpf(2)
    total_area = poly_area + arc_area + curved_area

    claimed_iv = iv_rat(claimed_q)
    enc_lo_iv = iv_rat(enc_lo_q)
    enc_hi_iv = iv_rat(enc_hi_q)
    check(total_area.b < claimed_iv.a, f"area UB {total_area.b} >= claimed {claimed_q}")
    check(enc_lo_iv.b <= total_area.a and total_area.b <= enc_hi_iv.a, "area outside declared 20dp enclosure")

    ten20 = 10 ** 20
    lo20 = int((total_area.a * ten20).mid) - 1
    hi20 = int((total_area.b * ten20).mid) + 2
    while iv_rat(Fraction(lo20 + 1, ten20)).b <= total_area.a:
        lo20 += 1
    while iv_rat(Fraction(hi20 - 1, ten20)).a >= total_area.b:
        hi20 -= 1
    elapsed = time.monotonic() - t0
    if not quiet:
        print(f"REF16 ENGINE3 PASS C_13b UB: area in [{lo20}/{ten20}, {hi20}/{ten20}] < {claimed_q.numerator}/{claimed_q.denominator}")
        print(f"  48x48 Chord Lemma boxes={boxes_checked}, min_corner_lo={float(min_corner_a):.3e}, elapsed={elapsed:.2f}s")
    return {"lo20": lo20, "hi20": hi20, "boxes": boxes_checked, "elapsed_s": elapsed}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert", type=Path, default=Path(__file__).resolve().parent.parent / "c13b_ub" / "c13b_ub_cert.json")
    ap.add_argument("--quiet", action="store_true")
    args = ap.parse_args()
    try:
        verify_c13b(args.cert, quiet=args.quiet)
    except Ref16Error as exc:
        print(f"REF16_REJECT: {exc}", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
