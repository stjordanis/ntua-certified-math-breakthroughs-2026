#!/usr/bin/env python3
"""Engine 1 Independent Zero-Float Pure-Stdlib Verifier for C_13b UB (WR #56).
Lebesgue Universal Covering Constant: C_13b < 844082253048 / 10^12 = 0.844082253048.

Zero-trust design invariants:
  - Pure Python stdlib only (no external libraries).
  - ZERO `assert` statements (runs identically under `python` and `python -O`).
  - ZERO float literals, ZERO `float()` calls, ZERO `eval`/`exec`/`pickle`/`shell=True`.
  - ZERO hardcoded OS paths (resolves certificate relative to Path(__file__).resolve().parent).
  - Fixed-point integer outward-rounded interval arithmetic at SCALE = 10^55 + Degree-24 Taylor-Jets.
  - Verifies all 8 geometric & analytic lemmas + 48x48 Subdivided Chord Lemma (2,304 sub-boxes).
  - Runs 8 built-in forged negative controls and confirms 8/8 reject cleanly.
"""
import copy
import json
import sys
import time
from fractions import Fraction
from math import comb, isqrt
from pathlib import Path


class VerificationError(Exception):
    """Raised when any mathematical inequality or schema invariant fails."""


def require(cond, msg):
    if not cond:
        raise VerificationError(msg)


def ceildiv(a, b):
    return -((-a) // b)


def parse_rat(pair, name):
    require(isinstance(pair, list) and len(pair) == 2, f"{name}: expected [num, den]")
    num, den = pair
    require(type(num) is int and type(den) is int and den > 0, f"{name}: non-integer or non-positive den")
    return Fraction(num, den)


def make_interval_env(scale_pow10, order):
    scale = 10 ** scale_pow10
    require(order >= 20 and order % 2 == 0, "taylor_order must be even and >= 20")

    class Iv:
        __slots__ = ("lo", "hi")

        def __init__(self, lo, hi):
            require(type(lo) is int and type(hi) is int and lo <= hi, "invalid interval bounds")
            self.lo = lo
            self.hi = hi

        def __neg__(self):
            return Iv(-self.hi, -self.lo)

        def __add__(self, y):
            if not isinstance(y, (int, Fraction, Iv)):
                return NotImplemented
            y = to_iv(y)
            return Iv(self.lo + y.lo, self.hi + y.hi)

        __radd__ = __add__

        def __sub__(self, y):
            if not isinstance(y, (int, Fraction, Iv)):
                return NotImplemented
            return self + (-to_iv(y))

        def __rsub__(self, y):
            if not isinstance(y, (int, Fraction, Iv)):
                return NotImplemented
            return (-self) + to_iv(y)

        def __mul__(self, y):
            if not isinstance(y, (int, Fraction, Iv)):
                return NotImplemented
            y = to_iv(y)
            p0 = self.lo * y.lo
            p1 = self.lo * y.hi
            p2 = self.hi * y.lo
            p3 = self.hi * y.hi
            return Iv(min(p0, p1, p2, p3) // scale, ceildiv(max(p0, p1, p2, p3), scale))

        __rmul__ = __mul__

        def __truediv__(self, y):
            if not isinstance(y, (int, Fraction, Iv)):
                return NotImplemented
            y = to_iv(y)
            require(y.lo > 0, "division by non-positive interval")
            inv = Iv((scale * scale) // y.hi, ceildiv(scale * scale, y.lo))
            return self * inv

        def __rtruediv__(self, y):
            if not isinstance(y, (int, Fraction, Iv)):
                return NotImplemented
            return to_iv(y) / self

        def sqrt(self):
            require(self.lo >= 0, "sqrt of negative interval")
            lo_r = isqrt(self.lo * scale)
            hi_prod = self.hi * scale
            hi_r = isqrt(hi_prod)
            if hi_r * hi_r < hi_prod:
                hi_r += 1
            return Iv(lo_r, hi_r)

    def to_iv(x):
        if isinstance(x, Iv):
            return x
        if type(x) is int:
            v = x * scale
            return Iv(v, v)
        if isinstance(x, Fraction):
            q = x * scale
            return Iv(q.numerator // q.denominator, ceildiv(q.numerator, q.denominator))
        raise VerificationError(f"unsupported scalar type: {type(x).__name__}")

    zero = to_iv(0)
    one = to_iv(1)
    half = to_iv(Fraction(1, 2))
    unit = Iv(-scale, scale)
    nonneg = Iv(0, scale)

    def pos(*xs):
        for x in xs:
            xv = to_iv(x)
            if xv.lo <= 0:
                raise VerificationError("positivity check failed")

    class Taylor:
        __slots__ = ("a",)

        def __init__(self, coeffs):
            require(len(coeffs) == order + 1, "bad taylor length")
            self.a = coeffs

        def __neg__(self):
            return Taylor([-c for c in self.a])

        def __add__(self, y):
            if not isinstance(y, (int, Fraction, Iv, Taylor)):
                return NotImplemented
            y = to_series(y)
            return Taylor([c1 + c2 for c1, c2 in zip(self.a, y.a)])

        __radd__ = __add__

        def __sub__(self, y):
            if not isinstance(y, (int, Fraction, Iv, Taylor)):
                return NotImplemented
            return self + (-to_series(y))

        def __rsub__(self, y):
            if not isinstance(y, (int, Fraction, Iv, Taylor)):
                return NotImplemented
            return (-self) + to_series(y)

        def __mul__(self, y):
            if isinstance(y, (int, Fraction, Iv)):
                yi = to_iv(y)
                return Taylor([c * yi for c in self.a])
            if not isinstance(y, Taylor):
                return NotImplemented
            y = to_series(y)
            c = [zero] * (order + 1)
            for i, ai in enumerate(self.a):
                for j, bj in enumerate(y.a):
                    k = i + j
                    if k <= order:
                        c[k] = c[k] + ai * bj
                    else:
                        c[order] = c[order] + ai * bj * (unit if (k - order) % 2 else nonneg)
            return Taylor(c)

        __rmul__ = __mul__

        def value(self):
            def horner(cs):
                acc = zero
                for x in reversed(cs):
                    acc = x + acc * nonneg
                return acc
            return horner(self.a[::2]) + unit * horner(self.a[1::2])

        def __truediv__(self, y):
            if not isinstance(y, (int, Fraction, Iv, Taylor)):
                return NotImplemented
            y = to_series(y)
            q = [zero] * (order + 1)
            for i in range(order):
                s = zero
                for j in range(i):
                    s = s + y.a[i - j] * q[j]
                q[i] = (self.a[i] - s) / y.a[0]
            p = Taylor(q)
            rem = (self - p * y).a[order] / y.value()
            return Taylor(q[:-1] + [rem])

        def __rtruediv__(self, y):
            if not isinstance(y, (int, Fraction, Iv, Taylor)):
                return NotImplemented
            return to_series(y) / self

        def sqrt(self):
            q = [zero] * (order + 1)
            q[0] = self.a[0].sqrt()
            two_q0 = to_iv(2) * q[0]
            for i in range(1, order):
                s = zero
                for j in range(1, i):
                    s = s + q[i - j] * q[j]
                q[i] = (self.a[i] - s) / two_q0
            p = Taylor(q)
            rem = (self - p * p).a[order] / (self.value().sqrt() + p.value())
            return Taylor(q[:-1] + [rem])

        def mean(self):
            acc = zero
            for k in range(0, order + 1, 2):
                acc = acc + self.a[k] / to_iv(k + 1)
            return acc

    def to_series(x):
        if isinstance(x, Taylor):
            return x
        return Taylor([to_iv(x)] + [zero] * order)

    class Jet:
        __slots__ = ("x", "d", "e")

        def __init__(self, x, d=0, e=0):
            self.x = to_series(x)
            self.d = to_series(d)
            self.e = to_series(e)

        def __neg__(self):
            return Jet(-self.x, -self.d, -self.e)

        def __add__(self, v):
            v = to_jet(v)
            return Jet(self.x + v.x, self.d + v.d, self.e + v.e)

        __radd__ = __add__

        def __sub__(self, v):
            return self + (-to_jet(v))

        def __rsub__(self, v):
            return (-self) + to_jet(v)

        def __mul__(self, v):
            if not isinstance(v, Jet):
                return Jet(self.x * v, self.d * v, self.e * v)
            return Jet(
                self.x * v.x,
                self.x * v.d + self.d * v.x,
                self.x * v.e + to_iv(2) * self.d * v.d + self.e * v.x,
            )

        __rmul__ = __mul__

        def __truediv__(self, v):
            v = to_jet(v)
            a = self.x / v.x
            b = (self.d - a * v.d) / v.x
            return Jet(a, b, (self.e - to_iv(2) * b * v.d - a * v.e) / v.x)

        def __rtruediv__(self, v):
            return to_jet(v) / self

        def sqrt(self):
            a = self.x.sqrt()
            two_a = to_iv(2) * a
            b = self.d / two_a
            return Jet(a, b, (self.e - to_iv(2) * b * b) / two_a)

    def to_jet(x):
        return x if isinstance(x, Jet) else Jet(x)

    return scale, Iv, to_iv, zero, one, half, unit, nonneg, pos, Taylor, Jet


def verify_certificate(cert, quiet=False):
    # 0. Schema & exact rational parsing (reject any float anywhere!)
    params = cert["parameters"]
    a_q = parse_rat(params["a"], "a")
    b0_q = parse_rat(params["b0"], "b0")
    c0_q = parse_rat(params["c0"], "c0")
    td_q = parse_rat(params["tan_delta_half"], "tan_delta_half")
    Mx = params["subdivision_Mx"]
    My = params["subdivision_My"]
    order = params["taylor_order"]
    scale_pow10 = params["scale_pow10"]
    require(type(Mx) is int and Mx >= 1 and type(My) is int and My >= 1, "bad subdivision")
    require(type(scale_pow10) is int and scale_pow10 >= 45, "scale_pow10 too small")

    claimed_q = parse_rat(cert["claimed_bound"], "claimed_bound")
    prior_q = parse_rat(cert["prior_live_wr"]["bound"], "prior_live_wr.bound")
    enc_lo_q = parse_rat(cert["area_enclosure_20dp"]["lo"], "area_enclosure_20dp.lo")
    enc_hi_q = parse_rat(cert["area_enclosure_20dp"]["hi"], "area_enclosure_20dp.hi")
    require(claimed_q < prior_q, "claimed_bound does not strictly beat prior_live_wr")
    require(enc_lo_q < enc_hi_q and enc_hi_q <= claimed_q, "enclosure inconsistent with claimed_bound")

    scale, Iv, to_iv, zero, one, half, unit, nonneg, pos, Taylor, Jet = make_interval_env(scale_pow10, order)

    def add(p1, p2):
        return (p1[0] + p2[0], p1[1] + p2[1])

    def sub(p1, p2):
        return (p1[0] - p2[0], p1[1] - p2[1])

    def mul(t, p1):
        return (t * p1[0], t * p1[1])

    def J(p1):
        return (-p1[1], p1[0])

    def dot(p1, p2):
        return p1[0] * p2[0] + p1[1] * p2[1]

    def det(p1, p2):
        return dot(J(p1), p2)

    def sq(x):
        return x * x

    def rot(p1, p2):
        return (p1[0] * p2[0] - p1[1] * p2[1], p1[1] * p2[0] + p1[0] * p2[1])

    r = to_iv(3).sqrt() / to_iv(2)
    u = (one, zero)
    v = (half, r)
    w = (-half, r)
    j = J(v)
    k = mul(-1, J(w))

    def S(x):
        return sub(mul(to_iv(2) * dot(x, v), v), x)

    def M(d):
        return (-half, d)

    def N(b):
        return add(mul(-half, v), mul(b, j))

    def L(c):
        return add(mul(-half, w), mul(c, k))

    def D(c):
        lv = L(c)
        return lv[1] + (one - sq(lv[0] + half)).sqrt()

    def Bfun(x):
        return dot(j, x) - (one - sq(dot(v, x) + half)).sqrt()

    def Cfun(x):
        return dot(k, x) - (one - sq(dot(w, x) + half)).sqrt()

    def meet(m_pt, l_pt):
        hv = sub(l_pt, m_pt)
        return add(mul(half, add(m_pt, l_pt)), mul((one / dot(hv, hv) - half * half).sqrt(), J(hv)))

    def X(b, c):
        return meet(N(b), L(c))

    def half_angle(m):
        den = one + m * m
        return ((one - m * m) / den, (to_iv(2) * m) / den)

    def rightturn_normal(x, y):
        return mul(-1, J(sub(y, x)))

    def ordered(*vecs):
        for nv in vecs[1:-1]:
            pos(det(vecs[0], nv), det(nv, vecs[-1]))
        for x1, x2 in zip(vecs, vecs[1:]):
            pos(det(x1, x2), dot(x1, x2))

    # Construct primary geometric points
    a = to_iv(a_q)
    b0 = to_iv(b0_q)
    c0 = to_iv(c0_q)
    td = to_iv(td_q)

    d0 = D(c0)
    R = X(b0, c0)
    U = X(-b0, d0)
    Q = L(a)
    G = L(D(a))
    I0 = X(a, a)
    hv = sub(R, Q)
    h2 = dot(hv, hv)
    pos(h2 - one)
    T = add(Q, mul(one / h2, sub(hv, mul((h2 - one).sqrt(), J(hv)))))

    def reflected_curve(s):
        x = add(R, mul((s + one) * half, sub(T, R)))
        return X(-Bfun(x), D(Cfun(x)))

    def components(pt, attr):
        return (getattr(pt[0], attr), getattr(pt[1], attr))

    p = half_angle(to_iv(-2) * a)
    q = rot(v, p)
    f = (-r, half)
    e0 = (-r, -half)
    Eminus = (-p[0], p[1])
    Aminus = S(q)
    B_pt = (half, r / to_iv(3))
    F_pt = (-half, r / to_iv(3))
    D0 = (zero, to_iv(-2) * r / to_iv(3))
    Z = (half, -a)
    Zb = add(N(-a), v)
    H = sub(Z, u)
    R0 = mul(half / dot(mul(-1, p), f), f)
    s0 = (one - sq(half - R0[0])).sqrt() - R0[1]
    Zs = (half, -s0)
    proj = half - dot(e0, Z)
    Ue = add(Z, sub(mul(proj, e0), mul((one - proj * proj).sqrt(), J(e0))))
    Te = meet(Zs, Zb)
    Ie = sub(Zb, q)
    Ic = add(M(a), p)
    Pr = add(N(a), v)
    Pl = add(G, w)
    V = reflected_curve(one)

    # Check 1: Curve monotonicity, strict convexity (det(d, e) > 0), and branch signs via Taylor-Jet
    s_jet = Jet(Taylor([zero, one] + [zero] * (order - 1)), one)
    y_c = reflected_curve(s_jet)
    z_c = components(y_c, "x")
    d_c = components(y_c, "d")
    e_c = components(y_c, "e")
    cross = det(d_c, e_c).value()
    x_c = add(R, mul((s_jet.x + one) * half, sub(T, R)))
    yn = sub(z_c, N(-Bfun(x_c)))
    yl = sub(z_c, L(D(Cfun(x_c))))
    pos(-d_c[0].value(), -d_c[1].value(), cross, dot(yn, j).value(), dot(yl, k).value())
    curved_int = det(z_c, d_c).mean()

    # Check 2: Boundary support-normal ordering & polygon convexity
    ordered(mul(-1, u), sub(Ue, Z), rightturn_normal(Ue, Te), sub(Te, Zb), mul(-1, q), mul(-1, v))
    ordered(mul(-1, v), mul(-1, w))
    ordered(mul(-1, w), sub(G, M(a)), p, u)
    ordered(u, v)
    d0_c = tuple(t.value() for t in components(reflected_curve(Jet(-one, one)), "d"))
    g0 = mul(-1, J(d0_c))
    ordered(v, sub(I0, N(a)), sub(I0, Q), sub(T, Q), rightturn_normal(R, U), g0, sub(V, G), w)
    ordered(w, mul(-1, u))
    pos(h2 - one, dot(sub(R, T), J(sub(T, Q))))
    for x_e, y_e in [
        (F_pt, H), (Ue, Te), (Ie, N(a)), (N(a), D0), (D0, G),
        (Ic, Z), (Z, B_pt), (B_pt, Pr), (T, R), (R, U), (Pl, F_pt),
    ]:
        pos(det(x_e, y_e))

    # Check 3: Sprague arc support conditions
    pos(-p[1], dot(mul(-1, q), j), dot(v, J(q)), dot(u, J(p)))
    pos(
        -sub(Ue, Z)[1], dot(sub(Te, Zb), J(q)),
        -dot(sub(G, M(a)), J(p)), dot(sub(I0, N(a)), j), dot(sub(V, G), k),
    )
    pos(dot(sub(G, M(a)), k))

    # Check 4: Lower-left chord separation inequalities
    pos(dot(e0, Te) - half, dot(Eminus, Ue) - half, dot(Eminus, Te) - half)
    pos(-dot(p, J(f)), -dot(p, f) - r, -p[1], p[0])
    pos(a - s0, s0, -s0 - Ue[1], -s0 - Te[1], dot(sub(Te, Zs), sub(Ue, Te)))
    hl = sub(R0, Zs)
    wedge = dot(hl, J(f)) * dot(mul(-1, p), f) - dot(hl, f) * dot(mul(-1, p), J(f))
    pos(hl[1], dot(hl, f), wedge)

    # Check 5: Top monotonicity, square-root branch positivity & parameter ranges
    pos(a, b0, c0 - a, d0 - c0, D(a) - d0, r / to_iv(3) - D(a), r + to_iv(2) * a - r / to_iv(3))
    pos(
        Aminus[0], Aminus[1], -sub(I0, Q)[0], sub(I0, Q)[1],
        -sub(T, Q)[0], sub(T, Q)[1], -sub(V, G)[0], sub(V, G)[1],
    )
    pos(*sub(T, R), *sub(R, U))
    for pt in (I0, T, R, U, V):
        pos(dot(pt, Aminus) - half)
    pos(
        -V[0], V[1], dot(v, V) + half - r, dot(k, V),
        dot(v, I0) + half - r, half - dot(v, I0), dot(w, I0), dot(j, I0),
    )
    pos(
        dot(sub(I0, N(a)), j), dot(sub(I0, Q), k), dot(sub(T, Q), k),
        dot(sub(R, L(c0)), k), dot(sub(R, N(b0)), j),
        dot(sub(U, L(d0)), k), dot(sub(U, N(-b0)), j),
    )
    pos(
        dot(sub(R, N(b0)), sub(T, R)),
        dot(sub(R, L(c0)), sub(U, R)),
        dot(sub(U, N(-b0)), sub(R, U)),
    )
    pos(Bfun(T) - b0, a - Bfun(T))
    for pt in (I0, T, R, U):
        pos(one - sq(dot(v, pt) + half), one - sq(dot(w, pt) + half))

    # Check 6: Discrete dihedral normal-preimage symmetry table
    angle = {"A": 90, "B": 30, "C": 330, "D": 270, "E": 210, "F": 150}
    smap = {"+": 1, "0": 0, "-": -1}

    def sym_check(theta, sgn, pairs):
        require(theta % 60 == 0 and sgn in (1, -1), "bad dihedral op")
        for new_lbl, old_lbl in pairs:
            nx, ns = angle[new_lbl[0]], smap[new_lbl[1]]
            ox, os_ = angle[old_lbl[0]], smap[old_lbl[1]]
            require(((sgn * (nx - theta)) % 360, sgn * ns) == (ox, os_), "symmetry mismatch")

    sym_check(300, -1, (("C+", "C-"), ("E+", "A-"), ("F+", "F-"), ("C-", "C+")))
    sym_check(120, 1, (("C+", "E+"), ("E+", "A+"), ("C-", "E-"), ("A-", "C-")))
    sym_check(240, -1, (("C+", "D-"), ("E+", "B-"), ("E0", "B0"), ("C-", "D+")))
    sym_check(120, -1, (("C+", "F-"), ("E+", "D-"), ("C-", "F+"), ("B+", "A-")))

    # Check 7: Exact Mx x My Subdivided Midpoint-Tangent Chord Lemma on RU x RU
    turn = half_angle(td)
    n0 = rot(turn, u)
    n1 = rot(turn, v)
    n2 = rot(turn, w)
    pos(turn[1], turn[0] - r)

    min_corner_lo = None
    min_rx_lo = None
    min_ry_lo = None
    neg_n2 = mul(-1, n2)
    UR = sub(U, R)
    RU = sub(R, U)
    for ix in range(Mx):
        xL = add(R, mul(to_iv(Fraction(ix, Mx)), UR))
        xR = add(R, mul(to_iv(Fraction(ix + 1, Mx)), UR))
        xm = mul(half, add(xL, xR))
        for iy in range(My):
            yL = add(U, mul(to_iv(Fraction(iy, My)), RU))
            yR = add(U, mul(to_iv(Fraction(iy + 1, My)), RU))
            ym = mul(half, add(yL, yR))
            bm = Bfun(ym)
            cm = Cfun(ym)
            Pb = sub(ym, N(bm))
            Pc = sub(ym, L(cm))
            pb_j = dot(Pb, j)
            pc_k = dot(Pc, k)
            pos(pb_j, pc_k)
            # Verify unit norms contain 1 (exact geometric identity check)
            pb_n2 = dot(Pb, Pb)
            pc_n2 = dot(Pc, Pc)
            require(pb_n2.lo <= scale <= pb_n2.hi, "Pb not unit")
            require(pc_n2.lo <= scale <= pc_n2.hi, "Pc not unit")
            Gb = mul(one / pb_j, Pb)
            Gc = mul(one / pc_k, Pc)
            P1 = meet(M(cm), xm)
            P2 = meet(xm, M(cm))
            P_pt = P1 if dot(P1, neg_n2).lo > dot(P2, neg_n2).lo else P2
            A_vec = sub(P_pt, xm)
            H1_vec = sub(P_pt, M(cm))
            a_n2 = dot(A_vec, A_vec)
            h1_n2 = dot(H1_vec, H1_vec)
            require(a_n2.lo <= scale <= a_n2.hi, "A_vec not unit")
            require(h1_n2.lo <= scale <= h1_n2.hi, "H1_vec not unit")
            den_ah = det(A_vec, H1_vec)
            pos(den_ah)
            lam = det(neg_n2, H1_vec) / den_ah
            mu = det(A_vec, neg_n2) / den_ah
            pos(lam, mu, -H1_vec[1])
            gx = mul(-lam, A_vec)
            gy = add(S(n0), sub(mul(turn[1], Gb), mul(mu * H1_vec[1], Gc)))
            c_mid = (
                dot(S(ym), n0) - dot(N(-bm), n1) - half
                - lam * (one + dot(A_vec, xm)) - mu * (one + dot(H1_vec, M(cm)))
            )
            for xc in (xL, xR):
                rx = dot(gx, xc)
                pos(rx)
                if min_rx_lo is None or rx.lo < min_rx_lo:
                    min_rx_lo = rx.lo
                for yc in (yL, yR):
                    ry = dot(gy, yc)
                    pos(ry)
                    if min_ry_lo is None or ry.lo < min_ry_lo:
                        min_ry_lo = ry.lo
                    val = c_mid + dot(gx, sub(xc, xm)) + dot(gy, sub(yc, ym))
                    pos(val)
                    if min_corner_lo is None or val.lo < min_corner_lo:
                        min_corner_lo = val.lo

    # Check 8: Exact Area Calculation
    def arc_excess(x_pt, y_pt, center):
        u0 = sub(x_pt, center)
        u1 = sub(y_pt, center)
        si = det(u0, u1)
        pos(dot(u0, u1), si, one - si)
        t_pow = si
        si2 = si * si
        excess = zero
        for m in range(1, 13):
            t_pow = t_pow * si2
            excess = excess + t_pow * to_iv(Fraction(comb(2 * m, m), (4 ** m) * (2 * m + 1)))
        return excess + nonneg * t_pow * si2 / (one - si2)

    chain = [F_pt, H, Ue, Te, Ie, N(a), D0, G, Ic, Z, B_pt, Pr, I0, T, R, U, V, Pl, F_pt]
    poly_sum = zero
    for p1, p2 in zip(chain, chain[1:]):
        poly_sum = poly_sum + det(p1, p2)
    polygon = poly_sum / to_iv(2)
    arcs_sum = zero
    for arc in [(H, Ue, Z), (Te, Ie, Zb), (G, Ic, M(a)), (Pr, I0, N(a)), (I0, T, Q), (V, Pl, G)]:
        arcs_sum = arcs_sum + arc_excess(*arc)
    circles = arcs_sum / to_iv(2)
    curved = curved_int - det(U, V) / to_iv(2)
    area = polygon + circles + curved

    # Strict rational bound comparisons
    area_lo_q = Fraction(area.lo, scale)
    area_hi_q = Fraction(area.hi, scale)
    require(area_hi_q < claimed_q, "area upper bound fails claimed_bound")
    require(enc_lo_q <= area_lo_q and area_hi_q <= enc_hi_q, "area outside declared 20dp enclosure")

    if not quiet:
        ten20 = 10 ** 20
        m_div = scale // ten20
        lo20 = area.lo // m_div
        hi20 = ceildiv(area.hi, m_div)
        print(f"PASS C_13b UB (WR #56): area in [{lo20}/{ten20}, {hi20}/{ten20}] < {claimed_q.numerator}/{claimed_q.denominator}")
        print(f"  subdivided Chord Lemma ({Mx}x{My}={Mx*My} boxes): min_corner_lo={min_corner_lo}/{scale}, min_rx_lo={min_rx_lo}/{scale}, min_ry_lo={min_ry_lo}/{scale}")
        print(f"  strict gain below prior live WR ({prior_q.numerator}/{prior_q.denominator}): {(prior_q - claimed_q).numerator}/{(prior_q - claimed_q).denominator}")
    return area_lo_q, area_hi_q


def run_negative_controls(base_cert):
    controls = []

    c1 = copy.deepcopy(base_cert)
    c1["claimed_bound"] = [844082253047, 1000000000000]
    controls.append(("NC1_overclaimed_bound", c1))

    c2 = copy.deepcopy(base_cert)
    c2["parameters"]["b0"] = [1802823, 50000000]
    controls.append(("NC2_tampered_b0_plus", c2))

    c3 = copy.deepcopy(base_cert)
    c3["parameters"]["c0"] = [12000000, 100000000]
    controls.append(("NC3_c0_below_a", c3))

    c4 = copy.deepcopy(base_cert)
    c4["parameters"]["tan_delta_half"] = [0, 1]
    controls.append(("NC4_zero_delta", c4))

    c5 = copy.deepcopy(base_cert)
    c5["parameters"]["subdivision_Mx"] = 16
    c5["parameters"]["subdivision_My"] = 16
    controls.append(("NC5_coarse_16x16_grid", c5))

    c6 = copy.deepcopy(base_cert)
    c6["parameters"]["a"] = [1, 5]
    controls.append(("NC6_bad_a_one_fifth", c6))

    c7 = copy.deepcopy(base_cert)
    c7["parameters"]["tan_delta_half"] = [-5804101, 100000000]
    controls.append(("NC7_negative_delta", c7))

    c8 = copy.deepcopy(base_cert)
    c8["prior_live_wr"]["bound"] = [844082000000, 1000000000000]
    controls.append(("NC8_forged_prior_wr", c8))

    passed_nc = 0
    for name, forged in controls:
        try:
            verify_certificate(forged, quiet=True)
            raise SystemExit(f"CRITICAL FAILURE: negative control {name} was accepted!")
        except VerificationError as exc:
            passed_nc += 1
            print(f"  [NC PASS] {name}: rejected ({exc})")
    return passed_nc, len(controls)


def main():
    t0 = time.monotonic_ns()
    cert_path = Path(__file__).resolve().parent / "c13b_ub_cert.json"

    def reject_float(s):
        raise VerificationError(f"JSON float literal forbidden: {s}")

    raw_text = cert_path.read_text(encoding="utf-8")
    cert = json.loads(raw_text, parse_float=reject_float)
    verify_certificate(cert, quiet=False)
    nc_ok, nc_tot = run_negative_controls(cert)
    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"ENGINE1_SUMMARY: PASS=True, negative_controls={nc_ok}/{nc_tot}, elapsed_ms={elapsed_ms}")


if __name__ == "__main__":
    main()
