#!/usr/bin/env python3
"""
Clean-Room Engine-3 Independent Verifier for WR #70: C_10a LB (Real Grothendieck K_G^R).
Zero shared code with Hunter Theta E1/E2. 100% pure-stdlib, offline, zero AST asserts.
Verifies:
  - Strict zero-float / no-dup-key JSON loading + claimed K_G^R > LIVE_SOTA ([Kaw2026-10a])
  - 70-digit outward-directed Decimal interval arithmetic (DInterval)
  - Brute-force exact maximization over ALL 2^(N-1) sign vectors for every angular cap
  - Exact symmetry + LDL^T PD certification of all 16 * 48 = 768 Gram blocks
  - Neumann-series matrix-inverse enclosure (zero Gauss-Jordan interval code)
  - Direct algebraic monomial expansion -> cubic Bernstein conversion across all 120 panels covering [0, 1]
"""
import json
import sys
import time
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, getcontext, localcontext
from fractions import Fraction
from itertools import product
from pathlib import Path

PREC = 70
getcontext().prec = PREC
LIVE_SOTA = Fraction(250000000000, 140983471389)  # [Kaw2026-10a]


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

    return json.loads(
        path.read_text(encoding="utf-8"),
        parse_float=bad_float,
        parse_constant=bad_const,
        object_pairs_hook=no_dups,
    )


def add_hi(a: Decimal, b: Decimal) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_CEILING
        return a + b


def sub_lo(a: Decimal, b: Decimal) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        return a - b


class DInterval:
    __slots__ = ("lo", "hi")

    def __init__(self, lo: Decimal, hi: Decimal):
        require(lo <= hi, f"Invalid interval [{lo}, {hi}]")
        self.lo = lo
        self.hi = hi

    @staticmethod
    def from_frac(f: Fraction) -> "DInterval":
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_FLOOR
            lo = Decimal(f.numerator) / Decimal(f.denominator)
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_CEILING
            hi = Decimal(f.numerator) / Decimal(f.denominator)
        return DInterval(lo, hi)

    @staticmethod
    def from_int(n: int) -> "DInterval":
        d = Decimal(n)
        return DInterval(d, d)

    def __add__(self, o: "DInterval") -> "DInterval":
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_FLOOR
            lo = self.lo + o.lo
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_CEILING
            hi = self.hi + o.hi
        return DInterval(lo, hi)

    def __sub__(self, o: "DInterval") -> "DInterval":
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_FLOOR
            lo = self.lo - o.hi
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_CEILING
            hi = self.hi - o.lo
        return DInterval(lo, hi)

    def __neg__(self) -> "DInterval":
        return DInterval(-self.hi, -self.lo)

    def __mul__(self, o: "DInterval") -> "DInterval":
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_FLOOR
            lo = min(self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_CEILING
            hi = max(self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return DInterval(lo, hi)

    def __truediv__(self, o: "DInterval") -> "DInterval":
        require(o.lo > 0 or o.hi < 0, "Division by zero-containing interval")
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_FLOOR
            inv_lo = Decimal(1) / o.hi
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_CEILING
            inv_hi = Decimal(1) / o.lo
        return self * DInterval(inv_lo, inv_hi)

    def sqrt(self) -> "DInterval":
        require(self.lo >= 0, "sqrt of negative interval")
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_FLOOR
            lo = self.lo.sqrt()
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_CEILING
            hi = self.hi.sqrt()
        return DInterval(lo, hi)

    def mid(self) -> Decimal:
        with localcontext() as ctx:
            ctx.prec = PREC
            return (self.lo + self.hi) / Decimal(2)


def compute_pi_d() -> DInterval:
    def atan_inv(m: int) -> DInterval:
        lo = Decimal(0)
        hi = Decimal(0)
        m2 = m * m
        pm = m
        for k in range(80):
            term = DInterval.from_frac(Fraction(1, (2 * k + 1) * pm))
            if k % 2 == 0:
                with localcontext() as ctx:
                    ctx.prec = PREC
                    ctx.rounding = ROUND_FLOOR
                    lo = lo + term.lo
                with localcontext() as ctx:
                    ctx.prec = PREC
                    ctx.rounding = ROUND_CEILING
                    hi = hi + term.hi
            else:
                with localcontext() as ctx:
                    ctx.prec = PREC
                    ctx.rounding = ROUND_FLOOR
                    lo = lo - term.hi
                with localcontext() as ctx:
                    ctx.prec = PREC
                    ctx.rounding = ROUND_CEILING
                    hi = hi - term.lo
            pm *= m2
        rem = DInterval.from_frac(Fraction(1, 161 * pm))
        with localcontext() as ctx:
            ctx.prec = PREC
            ctx.rounding = ROUND_CEILING
            hi = hi + rem.hi
        return DInterval(lo, hi)
    return DInterval.from_int(16) * atan_inv(5) - DInterval.from_int(4) * atan_inv(239)


def cos_d(x: DInterval) -> DInterval:
    x2 = x * x
    acc = DInterval.from_int(1)
    term = DInterval.from_int(1)
    for k in range(1, 55):
        term = (term * x2) / DInterval.from_int((2 * k - 1) * (2 * k))
        acc = (acc - term) if (k % 2 == 1) else (acc + term)
    nxt = (term * x2) / DInterval.from_int(109 * 110)
    return DInterval(sub_lo(acc.lo, nxt.hi), add_hi(acc.hi, nxt.hi))


def ln_frac_d(f: Fraction) -> DInterval:
    require(f > 0, "ln of non-positive fraction")
    a, b = f.numerator, f.denominator
    k = a.bit_length() - b.bit_length()
    if k < 0:
        a <<= -k
    else:
        b <<= k
    if a < b:
        a <<= 1
        k -= 1

    def ln_unit(u: int, v: int) -> DInterval:
        if u == v:
            return DInterval.from_int(0)
        z = DInterval.from_frac(Fraction(u - v, u + v))
        z2 = z * z
        zp = z
        acc = DInterval.from_int(0)
        for j in range(95):
            acc = acc + zp / DInterval.from_int(2 * j + 1)
            zp = zp * z2
        tail = (zp / DInterval.from_int(191)) / (DInterval.from_int(1) - z2)
        return DInterval.from_int(2) * DInterval(acc.lo, add_hi(acc.hi, tail.hi))

    ln2 = ln_unit(2, 1)
    return ln_unit(a, b) + DInterval.from_int(k) * ln2


def erf_d(z: DInterval, two_over_sqrt_pi: DInterval) -> DInterval:
    z2 = z * z
    zp = z
    acc = z
    for k in range(1, 130):
        zp = (zp * z2) / DInterval.from_int(k)
        term = zp / DInterval.from_int(2 * k + 1)
        acc = (acc - term) if (k % 2 == 1) else (acc + term)
    nxt = (zp * z2) / DInterval.from_int(130 * 261)
    return two_over_sqrt_pi * DInterval(sub_lo(acc.lo, nxt.hi), add_hi(acc.hi, nxt.hi))


def brute_angular_cost(N: int, w_list):
    vals = []
    for signs in product((-1, 1), repeat=N - 1):
        word = (1,) + signs
        ext = word + tuple(-v for v in word)
        vals.append(sum(w * sum(word[u] * ext[u + j] for u in range(N)) for j, w in enumerate(w_list, 1)) / Fraction(N))
    return max(vals)


def ldlt_pd_d(M):
    n = len(M)
    A = [[M[i][j] for j in range(n)] for i in range(n)]
    min_piv = None
    for j in range(n):
        piv = A[j][j]
        require(piv.lo > 0, f"Non-positive pivot {piv.lo}")
        if min_piv is None or piv.lo < min_piv:
            min_piv = piv.lo
        for i in range(j + 1, n):
            z = A[i][j] / piv
            for k in range(j + 1, i + 1):
                A[i][k] = A[i][k] - z * A[k][j]
    return min_piv


def certify_inv_neumann(M):
    n = len(M)
    with localcontext() as ctx:
        ctx.prec = PREC
        aug = [[M[i][j].mid() for j in range(n)] + [Decimal(1 if i == j else 0) for j in range(n)] for i in range(n)]
        for col in range(n):
            piv_r = max(range(col, n), key=lambda r: abs(aug[r][col]))
            aug[col], aug[piv_r] = aug[piv_r], aug[col]
            pv = aug[col][col]
            for j in range(col, 2 * n):
                aug[col][j] /= pv
            for r in range(n):
                if r != col:
                    f = aug[r][col]
                    for j in range(col, 2 * n):
                        aug[r][j] -= f * aug[col][j]
        R0 = [[DInterval(aug[i][n + j], aug[i][n + j]) for j in range(n)] for i in range(n)]

    eps = Decimal(0)
    for i in range(n):
        row_s = Decimal(0)
        for j in range(n):
            acc = DInterval.from_int(0)
            for k in range(n):
                acc = acc + M[i][k] * R0[k][j]
            diff = (DInterval.from_int(1) - acc) if i == j else (-acc)
            mag = max(abs(diff.lo), abs(diff.hi))
            with localcontext() as ctx:
                ctx.prec = PREC
                ctx.rounding = ROUND_CEILING
                row_s = row_s + mag
        if row_s > eps:
            eps = row_s
    require(eps < Decimal("1e-30"), f"Neumann residual too large: {eps}")

    r0_norm = Decimal(0)
    for i in range(n):
        rs = Decimal(0)
        for j in range(n):
            with localcontext() as ctx:
                ctx.prec = PREC
                ctx.rounding = ROUND_CEILING
                rs = rs + abs(R0[i][j].lo)
        if rs > r0_norm:
            r0_norm = rs

    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_FLOOR
        om_eps = Decimal(1) - eps
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_CEILING
        rad = (r0_norm * eps) / om_eps

    return [[DInterval(sub_lo(R0[i][j].lo, rad), add_hi(R0[i][j].hi, rad)) for j in range(n)] for i in range(n)]


def matvec(M, v):
    return [sum((M[i][j] * v[j] for j in range(len(v))), DInterval.from_int(0)) for i in range(len(M))]


def dot(u, v):
    return sum((a * b for a, b in zip(u, v)), DInterval.from_int(0))


def verify_c10a(cert) -> None:
    t0 = time.perf_counter()
    b_claim = Fraction(cert["claimed_b_upper"])
    kg_claim = Fraction(cert["claimed_bound_exact"])
    require(kg_claim == Fraction(1) / b_claim, "kg_claim != 1/b_claim")
    require(kg_claim > LIVE_SOTA, f"kg_claim {kg_claim} does not beat SOTA {LIVE_SOTA}")

    q_fr = [Fraction(x) for x in cert["q_odd_hermite"]]
    q1 = q_fr[0]
    require(q1 > 0 and all(-q1 <= x <= q1 for x in q_fr[1:]), "Invalid q_odd_hermite")
    q_iv = [DInterval.from_frac(x) for x in q_fr]
    ceil_iv = DInterval.from_frac(b_claim * q1)

    pi_iv = compute_pi_d()
    sig2 = DInterval.from_int(2) / pi_iv
    sig = sig2.sqrt()
    two_over_spi = DInterval.from_int(2) / pi_iv.sqrt()
    sq1335 = DInterval.from_frac(Fraction(13, 35)).sqrt()
    cos_t = {}
    for N in (7, 9):
        for j in range(1, (N - 1) // 2 + 1):
            cos_t[(N, j)] = cos_d((DInterval.from_int(j) * pi_iv) / DInterval.from_int(N))

    rows = []
    min_piv_all = None
    blocks_checked = 0
    for r in cert["rows"]:
        cen = Fraction(r["centre"])
        sc = Fraction(r["scale"])
        sc_iv = DInterval.from_frac(sc)
        ev = [Fraction(x) for x in r["repair"]]
        ev_iv = [DInterval.from_frac(x) for x in ev]
        gam = Fraction(r["gamma"])
        gam_iv = DInterval.from_frac(gam)
        gam3_iv = DInterval.from_frac(gam / 3)
        d_rep = max(Fraction(0), max(ev) - ev[1], Fraction(1, 2) * sum(ev) - 2 * ev[1])
        d_rep_iv = DInterval.from_frac(d_rep)

        fr = r["fibre_receipt"]
        fb, fi, fe = Fraction(fr["base"]), Fraction(fr["interior"]), Fraction(fr["exterior"])
        require(fi >= fe, "Invalid fibre_receipt interior < exterior")
        C_unit = DInterval.from_frac(fb + fe) + sq1335 * DInterval.from_frac(fi - fe)

        B_unit = Fraction(0)
        G_unit = [DInterval.from_int(0)] * 11
        for cap in r["angular"]:
            N = cap["N"]
            ws = [Fraction(z) for z in cap["weights"]]
            require(ws[0] >= sum(-z for z in ws[1:] if z < 0), "Angular cap weight check failed")
            B_unit += brute_angular_cost(N, ws)
            for j, w in enumerate(ws, 1):
                w_iv = DInterval.from_frac(w)
                c_iv = cos_t[(N, j)]
                c2 = c_iv * c_iv
                cp = c_iv
                for km in range(11):
                    G_unit[km] = G_unit[km] + w_iv * cp
                    cp = cp * c2
        G_iv = [sc_iv * gv for gv in G_unit]
        require(all(g.lo >= 0 for g in G_iv), "Negative G_iv")

        mats = []
        for mn in ("H0", "H1", "K0", "K1"):
            mf = [[Fraction(x) for x in row] for row in r[mn]]
            for i in range(11):
                for j in range(i + 1, 11):
                    require(mf[i][j] == mf[j][i], f"Asymmetric {mn}")
            mats.append([[DInterval.from_frac(sc * mf[i][j]) for j in range(11)] for i in range(11)])

        for slot in range(4):
            Mt = [[mats[slot][i][j] for j in range(11)] for i in range(11)]
            for j in range(11):
                Mt[j][j] = Mt[j][j] + ev_iv[slot]
            pv = ldlt_pd_d(Mt)
            blocks_checked += 1
            if min_piv_all is None or pv < min_piv_all:
                min_piv_all = pv

        M0h = M0k = None
        for side in (0, 1):
            for rd in range(22):
                par = 1 - (rd % 2)
                slot = 2 * side + par
                M = [[mats[slot][i][j] for j in range(11)] for i in range(11)]
                for j in range(11):
                    mm = 2 * j + par + rd
                    M[j][j] = M[j][j] + ev_iv[slot]
                    if mm <= 21 and not (side == 0 and mm == 1):
                        km = mm // 2
                        M[j][j] = M[j][j] + ((G_iv[km] - q_iv[km]) if side == 0 else (G_iv[km] + q_iv[km]))
                if side == 0 and rd >= 2 and rd % 2 == 0:
                    M[0][0] = M[0][0] + gam3_iv
                if side == 1 and rd % 2 == 1:
                    M[0][0] = M[0][0] + gam_iv
                if side == 0 and rd == 0:
                    M0h = M
                    Mchk = [[M[i][j] for j in range(1, 11)] for i in range(1, 11)]
                elif side == 0 and rd == 1:
                    Mchk = [[M[i][j] for j in range(1, 11)] for i in range(1, 11)]
                elif side == 1 and rd == 0:
                    M0k = M
                    Mchk = M
                else:
                    Mchk = M
                pv = ldlt_pd_d(Mchk)
                blocks_checked += 1
                if pv < min_piv_all:
                    min_piv_all = pv

        lh = [DInterval.from_frac(sc * Fraction(x)) for x in r["ell_h"]]
        lk = [DInterval.from_frac(sc * Fraction(x)) for x in r["ell_k"]]
        t0_iv = DInterval.from_frac(sc * Fraction(r["t"]))

        Dh = [[M0h[i][j] for j in range(1, 11)] for i in range(1, 11)]
        Rh = certify_inv_neumann(Dh)
        Rk = certify_inv_neumann(M0k)

        gv = [M0h[i][0] for i in range(1, 11)]
        lh_sub = lh[1:]
        q0h = matvec(Rh, lh_sub)
        Rhg = matvec(Rh, gv)
        q1h = [-(sig * v) for v in Rhg]
        zk = matvec(Rk, lk)

        a0 = (sc_iv * C_unit) + DInterval.from_frac(sc * B_unit) + ev_iv[1] + dot(lk, zk) + dot(lh_sub, q0h)
        b0 = sig * (DInterval.from_int(2) * lh[0] - t0_iv - DInterval.from_int(2) * dot(lh_sub, Rhg))
        c0 = sig2 * (q_iv[0] - G_iv[0] - M0h[0][0] + dot(gv, Rhg))
        require(c0.lo > 0, "c0 <= 0")
        rows.append({"idx": r["index"], "cen": cen, "a0": a0, "b0": b0, "c0": c0,
                     "D": d_rep_iv, "gam": gam_iv, "Rh": Rh, "q0": q0h, "q1": q1h, "Rk": Rk, "zk": zk})

    pcache = {}

    def tang_quad(rs, xt: Fraction):
        if xt not in pcache:
            ln_inv = -ln_frac_d(xt)
            pv = erf_d(ln_inv.sqrt(), two_over_spi)
            dpv = -(sig / (DInterval.from_int(2) * ln_inv).sqrt())
            pcache[xt] = (pv, dpv)
        pv, dpv = pcache[xt]
        xt_iv = DInterval.from_frac(xt)
        p2 = pv * pv
        twopdp = DInterval.from_int(2) * pv * dpv
        aq = rs["a0"] + rs["D"] * (pv - xt_iv * dpv) + rs["gam"] * (p2 - xt_iv * twopdp)
        bq = rs["b0"] + rs["D"] * dpv + rs["gam"] * twopdp
        return aq, bq, rs["c0"]

    max_hi = None

    def chk(v: DInterval, lbl: str):
        nonlocal max_hi
        require(v.hi < ceil_iv.lo, f"Exceeded ceiling at {lbl}: {v.hi} >= {ceil_iv.lo}")
        if max_hi is None or v.hi > max_hi:
            max_hi = v.hi

    ql = tang_quad(rows[0], rows[0]["cen"])
    chk(ql[0], "left_0")
    x0_iv = DInterval.from_frac(rows[0]["cen"])
    chk(ql[0] + x0_iv * (ql[1] + x0_iv * ql[2]), "left_x0")

    qr = tang_quad(rows[-1], rows[-1]["cen"])
    xL_iv = DInterval.from_frac(rows[-1]["cen"])
    chk(qr[0] + xL_iv * (qr[1] + xL_iv * qr[2]), "right_xL")
    chk(qr[0] + qr[1] + qr[2], "right_1")

    def poly_add(p, q):
        n = max(len(p), len(q))
        z = DInterval.from_int(0)
        return [(p[i] if i < len(p) else z) + (q[i] if i < len(q) else z) for i in range(n)]

    def poly_sub(p, q):
        n = max(len(p), len(q))
        z = DInterval.from_int(0)
        return [(p[i] if i < len(p) else z) - (q[i] if i < len(q) else z) for i in range(n)]

    def poly_mul(p, q):
        out = [DInterval.from_int(0)] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                out[i + j] = out[i + j] + a * b
        return out

    exp_u = rows[0]["cen"]
    for pidx, pan in enumerate(cert["panels"]):
        pi = pan["pair_index"]
        ri, rj = rows[pi], rows[pi + 1]
        ua, ub, xt = Fraction(pan["ua"]), Fraction(pan["ub"]), Fraction(pan["x_tangent"])
        require(ua == exp_u and ua < ub and ri["cen"] <= ua and ub <= rj["cen"], f"Panel {pidx} gap/order error")
        exp_u = ub

        vh = [DInterval.from_frac(Fraction(x)) for x in pan["vh"]]
        vk = [DInterval.from_frac(Fraction(x)) for x in pan["vk"]]
        qi = tang_quad(ri, xt)
        qj = tang_quad(rj, xt)

        dq0 = [ri["q0"][k] - rj["q0"][k] for k in range(10)]
        dq1 = [ri["q1"][k] - rj["q1"][k] for k in range(10)]
        dzk = [ri["zk"][k] - rj["zk"][k] for k in range(11)]
        c_lin0 = DInterval.from_int(2) * dot(vh, dq0) + DInterval.from_int(2) * dot(vk, dzk)
        c_lin1 = DInterval.from_int(2) * dot(vh, dq1)
        vRi = dot(vh, matvec(ri["Rh"], vh)) + dot(vk, matvec(ri["Rk"], vk))
        vRj = dot(vh, matvec(rj["Rh"], vh)) + dot(vk, matvec(rj["Rk"], vk))

        w_pair = rj["cen"] - ri["cen"]
        dx_sub = ub - ua
        x_poly = [DInterval.from_frac(ua), DInterval.from_frac(dx_sub)]
        x2_poly = poly_mul(x_poly, x_poly)
        t0_f = (ua - ri["cen"]) / w_pair
        t1_f = dx_sub / w_pair
        t_poly = [DInterval.from_frac(t0_f), DInterval.from_frac(t1_f)]
        omt_poly = [DInterval.from_frac(1 - t0_f), DInterval.from_frac(-t1_f)]
        t1t_poly = poly_mul(t_poly, omt_poly)

        vi_p = poly_add(poly_add([qi[0]], poly_mul([qi[1]], x_poly)), poly_mul([qi[2]], x2_poly))
        vj_p = poly_add(poly_add([qj[0]], poly_mul([qj[1]], x_poly)), poly_mul([qj[2]], x2_poly))
        base_p = poly_add(poly_mul(omt_poly, vi_p), poly_mul(t_poly, vj_p))
        lin_p = poly_add([c_lin0], poly_mul([c_lin1], x_poly))
        quad_p = poly_add(poly_mul(t_poly, [vRi]), poly_mul(omt_poly, [vRj]))
        F_p = poly_sub(base_p, poly_mul(t1t_poly, poly_sub(lin_p, quad_p)))
        require(len(F_p) == 4, "Non-cubic bridge polynomial")
        c0, c1, c2, c3 = F_p
        B0 = c0
        B1 = c0 + c1 / DInterval.from_int(3)
        B2 = c0 + (DInterval.from_int(2) * c1 + c2) / DInterval.from_int(3)
        B3 = c0 + c1 + c2 + c3
        for bi, bv in enumerate((B0, B1, B2, B3)):
            chk(bv, f"panel_{pidx}_B{bi}")

    require(exp_u == rows[-1]["cen"], "Panel coverage did not reach x_15")
    with localcontext() as ctx:
        ctx.prec = PREC
        ctx.rounding = ROUND_CEILING
        b_max_hi = max_hi / (Decimal(q1.numerator) / Decimal(q1.denominator))

    elapsed = time.perf_counter() - t0
    print(f"CLEANROOM_E3_C10A_LB: PASS (elapsed={elapsed:.2f}s)")
    print(f"  rows/blocks  = {len(rows)} rows, {blocks_checked} LDL^T PD blocks (min_piv_lo={float(min_piv_all):.3e})")
    print(f"  b_max_hi     = {b_max_hi:.15f} < claimed {b_claim} ({float(b_claim):.15f})")
    print(f"  K_G^R_lb     = {kg_claim} ({float(kg_claim):.15f}) > SOTA {float(LIVE_SOTA):.15f}")


if __name__ == "__main__":
    _out_dir = Path(__file__).resolve().parent
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else next(
        (p for p in (
            _out_dir.parent / "c10a_lb" / "c10a_lb_cert.json",
            _out_dir.parent / "wave18_hunter_theta_4wr_sound_verified" / "c10a_lb" / "c10a_lb_cert.json",
        ) if p.is_file()),
        _out_dir.parent / "c10a_lb" / "c10a_lb_cert.json",
    )
    verify_c10a(strict_load_json(cert_path))
