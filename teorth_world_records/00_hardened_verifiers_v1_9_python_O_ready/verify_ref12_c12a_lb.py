#!/usr/bin/env python3
"""Referee #12 COMPLETELY INDEPENDENT verifier for WR-48 (C_12a LB > 0.665767).

Independent design:
- 100-bit outward-rounded dyadic fixed-point arithmetic (2^100, zero floats, zero assert).
- Størmer pi formula (24*atan(1/8) + 8*atan(1/57) + 4*atan(1/239)) vs Machin / decimal.
- Independent degree-25/26 exp(-x), degree-32 sin/cos, independent GammaTable,
  full conservative (kappa, a) uncertainty box check covering IEEE-754 double(0.54, 0.08).
"""
from __future__ import annotations

import json
import sys
import math
from fractions import Fraction
from pathlib import Path

P = 100
ONE = 1 << P
MASK = ONE - 1


def fail(msg: str) -> None:
    raise ValueError(f"[REF12-C12A-LB REJECT] {msg}")


def reject_float(s: str):
    fail(f"JSON float forbidden: {s}")


def parse_frac(v: object) -> Fraction:
    if isinstance(v, int) and not isinstance(v, bool):
        return Fraction(v, 1)
    if not isinstance(v, str):
        fail(f"expected rational string or int, got {type(v).__name__}")
    return Fraction(v)


def flo(q: Fraction) -> int:
    return (q.numerator << P) // q.denominator


def fhi(q: Fraction) -> int:
    return ((q.numerator << P) + q.denominator - 1) // q.denominator


def mdn(a: int, b: int) -> int:
    return (a * b) >> P


def mup(a: int, b: int) -> int:
    return (a * b + MASK) >> P


def ddn(a: int, b: int) -> int:
    if b <= 0:
        fail("ddn denom <= 0")
    return (a << P) // b


def dup(a: int, b: int) -> int:
    if b <= 0:
        fail("dup denom <= 0")
    return ((a << P) + b - 1) // b


def idup(a: int, b: int) -> int:
    if b <= 0:
        fail("idup denom <= 0")
    return (a + b - 1) // b


def sqdn(x: int) -> int:
    if x < 0:
        fail("sqdn neg")
    return math.isqrt(x << P)


def squp(x: int) -> int:
    if x < 0:
        fail("squp neg")
    n = x << P
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def fmt(v: int, digits: int = 12) -> str:
    neg = v < 0
    av = -v if neg else v
    sc = 10 ** digits
    ip = av >> P
    fp = ((av & MASK) * sc) >> P
    return f"{'-' if neg else ''}{ip}.{fp:0{digits}d}"


def stormer_pi() -> tuple[int, int]:
    def atan_inv(m: int, pairs: int) -> tuple[Fraction, Fraction]:
        m2 = m * m
        pw = m
        s = Fraction(0, 1)
        for k in range(2 * pairs):
            t = Fraction(1, (2 * k + 1) * pw)
            s = s + t if k % 2 == 0 else s - t
            pw *= m2
        return s, s + Fraction(1, (4 * pairs + 1) * pw)

    a8 = atan_inv(8, 22)
    a57 = atan_inv(57, 12)
    a239 = atan_inv(239, 9)
    pl = 24 * a8[0] + 8 * a57[0] + 4 * a239[0]
    ph = 24 * a8[1] + 8 * a57[1] + 4 * a239[1]
    return flo(pl), fhi(ph)


PI_LO, PI_HI = stormer_pi()
SQPI_LO, SQPI_HI = sqdn(PI_LO), squp(PI_HI)


def sin_cos_pt(x: int) -> tuple[int, int, int, int]:
    ex = P + 28
    Se = 1 << ex
    xe = x << 28
    x2_l = (xe * xe) >> ex
    x2_h = ((xe * xe) + Se - 1) >> ex
    c_l = c_h = t_l = t_h = Se
    for k in range(1, 34):
        d = (2 * k - 1) * (2 * k)
        t_l = ((t_l * x2_l) >> ex) // d
        t_h = (((t_h * x2_h + Se - 1) >> ex) + d - 1) // d
        if k % 2 == 1:
            c_l -= t_h
            c_h -= t_l
        else:
            c_l += t_l
            c_h += t_h
    c_h += (((t_h * x2_h + Se - 1) >> ex) + 67 * 68 - 1) // (67 * 68)

    s_l = s_h = t_l = t_h = xe
    for k in range(1, 34):
        d = (2 * k) * (2 * k + 1)
        t_l = ((t_l * x2_l) >> ex) // d
        t_h = (((t_h * x2_h + Se - 1) >> ex) + d - 1) // d
        if k % 2 == 1:
            s_l -= t_h
            s_h -= t_l
        else:
            s_l += t_l
            s_h += t_h
    s_h += (((t_h * x2_h + Se - 1) >> ex) + 68 * 69 - 1) // (68 * 69)
    m28 = (1 << 28) - 1
    return max(-ONE, s_l >> 28), min(ONE, (s_h + m28) >> 28), max(-ONE, c_l >> 28), min(ONE, (c_h + m28) >> 28)


def sin_cos_iv(xl: int, xh: int) -> tuple[int, int, int, int]:
    if xl == xh:
        return sin_cos_pt(xl)
    s1l, s1h, c1l, c1h = sin_cos_pt(xl)
    s2l, s2h, c2l, c2h = sin_cos_pt(xh)
    sl, sh = min(s1l, s2l), max(s1h, s2h)
    cl, ch = min(c1l, c2l), max(c1h, c2h)
    if xl <= ((PI_HI + 1) >> 1) and xh >= (PI_LO >> 1):
        sh = ONE
    if xl <= ((3 * PI_HI + 1) >> 1) and xh >= ((3 * PI_LO) >> 1):
        sl = -ONE
    if xl <= PI_HI and xh >= PI_LO:
        cl = -ONE
    if xl <= 2 * PI_HI and xh >= 2 * PI_LO:
        ch = ONE
    return sl, sh, cl, ch


def acos_lo(y_hi: int) -> int:
    if y_hi >= ONE:
        return 0
    if y_hi <= 0:
        return PI_LO >> 1
    lo, hi = 0, PI_LO >> 1
    for _ in range(90):
        mid = (lo + hi) >> 1
        if sin_cos_pt(mid)[2] >= y_hi:
            lo = mid
        else:
            hi = mid
    return lo


def exp_neg_pt(x: int) -> tuple[int, int]:
    if x <= 0:
        return ONE, ONE
    m = 0
    while (x >> m) > (ONE >> 3):
        m += 1
    ex = P + 28
    Se = 1 << ex
    u_lo = (x << 28) >> m
    u_hi = ((x << 28) + (1 << m) - 1) >> m
    s_lo = s_hi = t_lo = t_hi = Se
    for k in range(1, 26):
        t_lo = ((t_lo * u_lo) >> ex) // k
        t_hi = (((t_hi * u_hi + Se - 1) >> ex) + k - 1) // k
        if k % 2 == 1:
            s_lo -= t_hi
            s_hi -= t_lo
        else:
            s_lo += t_lo
            s_hi += t_hi
    s_hi += (((t_hi * u_hi + Se - 1) >> ex) + 25) // 26
    s_lo = max(0, s_lo)
    for _ in range(m):
        s_lo = (s_lo * s_lo) >> ex
        s_hi = (s_hi * s_hi + Se - 1) >> ex
    m28 = (1 << 28) - 1
    return s_lo >> 28, (s_hi + m28) >> 28


def eval_I_half(x: int, two_nu: int, K: int) -> tuple[int, int]:
    if x <= 0:
        return 0, 0
    el, eh = exp_neg_pt(x)
    sxl, sxh = sqdn(x), squp(x)
    pint = (two_nu - 1) >> 1
    xpl = xph = ONE
    for _ in range(pint):
        xpl = mdn(xpl, x)
        xph = mup(xph, x)
    xnul, xnuh = mdn(xpl, sxl), mup(xph, sxh)
    ex = P + 28
    Se = 1 << ex
    xe = x << 28
    tl = (2 * Se) // two_nu
    th = idup(2 * Se, two_nu)
    sl, sh = tl, th
    for k in range(1, K + 1):
        d = two_nu + 2 * k
        tl = ((tl * 2 * xe) >> ex) // d
        th = idup((th * 2 * xe + Se - 1) >> ex, d)
        sl += tl
        sh += th
    dn = two_nu + 2 * (K + 1)
    if 2 * xe >= dn * Se:
        fail("gamma K too small")
    sh += idup(th * 2 * xe, dn * Se - 2 * xe)
    m28 = (1 << 28) - 1
    Il = mdn(mdn(el, xnul), sl >> 28)
    Ih = mup(mup(eh, xnuh), (sh + m28) >> 28)
    if two_nu == 7:
        gl, gh = (15 * SQPI_LO) >> 3, (15 * SQPI_HI + 7) >> 3
    else:
        gl, gh = (105 * SQPI_LO) >> 4, (105 * SQPI_HI + 15) >> 4
    Ih = min(Ih, gh)
    nm1 = ((two_nu - 2) * ONE) >> 1
    if x > nm1:
        tail = dup(mup(xnuh, eh), x - nm1)
        if gl > tail:
            Il = max(Il, gl - tail)
    return Il, Ih


class GammaTab:
    def __init__(self, xmax: int, si: int, K: int):
        if si % 2 != 0:
            fail("step_inv must be even")
        self.si = si
        self.n = xmax * si
        self.g7h = (15 * SQPI_HI + 7) >> 3
        self.g9h = (105 * SQPI_HI + 15) >> 4
        self.I7l = [0] * (self.n + 1)
        self.I7h = [0] * (self.n + 1)
        self.I9l = [0] * (self.n + 1)
        self.I9h = [0] * (self.n + 1)
        self.f7l = [0] * (self.n + 1)
        self.f7h = [0] * (self.n + 1)
        self.f9l = [0] * (self.n + 1)
        self.f9h = [0] * (self.n + 1)
        for m in range(self.n + 1):
            xl = (m * ONE) // si
            xh = idup(m * ONE, si)
            self.I7l[m] = eval_I_half(xl, 7, K)[0]
            self.I7h[m] = eval_I_half(xh, 7, K)[1]
            self.I9l[m] = eval_I_half(xl, 9, K)[0]
            self.I9h[m] = eval_I_half(xh, 9, K)[1]
            el = exp_neg_pt(xh)[0]
            eh = exp_neg_pt(xl)[1]
            x52l = mdn(mdn(xl, xl), sqdn(xl))
            x52h = mup(mup(xh, xh), squp(xh))
            self.f7l[m] = mdn(x52l, el)
            self.f7h[m] = mup(x52h, eh)
            self.f9l[m] = mdn(mdn(x52l, xl), el)
            self.f9h[m] = mup(mup(x52h, xh), eh)

    def lo7_lo9(self, x: int) -> tuple[int, int]:
        if x <= 0:
            return 0, 0
        idx = (x * self.si) >> P
        if idx >= self.n:
            return self.I7l[self.n], self.I9l[self.n]
        xh = idup(idx * ONE, self.si)
        dx = max(0, x - xh)
        return (
            self.I7l[idx] + mdn(dx, min(self.f7l[idx], self.f7l[idx + 1])),
            self.I9l[idx] + mdn(dx, min(self.f9l[idx], self.f9l[idx + 1])),
        )

    def hi7_hi9(self, x: int) -> tuple[int, int]:
        if x <= 0:
            return 0, 0
        idx = (x * self.si) >> P
        if idx >= self.n:
            return self.g7h, self.g9h
        xl = (idx * ONE) // self.si
        dx = max(0, x - xl)
        return (
            min(self.g7h, self.I7h[idx] + mup(dx, max(self.f7h[idx], self.f7h[idx + 1]))),
            min(self.g9h, self.I9h[idx] + mup(dx, max(self.f9h[idx], self.f9h[idx + 1]))),
        )


def build_M_c2(K: int) -> list[Fraction]:
    c = Fraction(1, 1)
    out = [Fraction(1, 1)]
    for k in range(1, K + 2):
        c = c * Fraction(2 * k - 3, 2 * k) if k > 1 else Fraction(1, 2)
        out.append(c * c)
    return out


def M_bounds(rl: int, rh: int, c2: list[Fraction], K: int) -> tuple[int, int]:
    r2l, r2h = mdn(rl, rl), min(ONE, mup(rh, rh))
    sl = ONE
    rpl = ONE
    for k in range(1, K + 1):
        rpl = mdn(rpl, r2l)
        sl += (c2[k].numerator * rpl) // c2[k].denominator
    sh = ONE
    sd = 0
    rph = ONE
    for k in range(1, K + 1):
        rph = mup(rph, r2h)
        sh += idup(c2[k].numerator * rph, c2[k].denominator)
        if rph < ONE:
            sd += (c2[k].numerator * (ONE - rph)) // c2[k].denominator
    ub2 = dup(4 * ONE, PI_LO) - sd
    if r2h < ONE:
        cnext = c2[K + 1]
        tail = idup((cnext.numerator * mup(rph, r2h)) << P, cnext.denominator * (ONE - r2h))
        return sl, min(sh + tail, ub2)
    return sl, ub2


def int_sin_tri_lo(an: int, bn: int, cn: int, den: int) -> int:
    def spi(n: int) -> tuple[int, int]:
        if n == 0:
            return 0, 0
        if n > 0:
            return (n * PI_LO) // den, idup(n * PI_HI, den)
        m = -n
        return -idup(m * PI_HI, den), -((m * PI_LO) // den)

    def scs(n: int) -> tuple[int, int, int, int]:
        if n >= 0:
            return sin_cos_iv(*spi(n))
        sl, sh, cl, ch = sin_cos_iv(*spi(-n))
        return -sh, -sl, cl, ch

    def div_lo(nl: int, nh: int, dl: int, dh: int) -> int:
        if dl > 0:
            return ddn(nl, dh) if nl >= 0 else -dup(-nl, dl)
        if dh < 0:
            return ddn(-nh, -dl) if -nh >= 0 else -dup(nh, -dh)
        fail("zero-straddling denom")

    def mul_iv(xl: int, xh: int, yl: int, yh: int) -> tuple[int, int]:
        return (
            min(mdn(xl, yl), mdn(xl, yh), mdn(xh, yl), mdn(xh, yh)),
            max(mup(xl, yl), mup(xl, yh), mup(xh, yl), mup(xh, yh)),
        )

    if an == 0 and bn == 0:
        return scs(cn)[0] >> 1
    if bn == 0:
        al, ah = spi(an)
        scl, sch, ccl, cch = scs(cn)
        sacl, sach, _, _ = scs(an + cn)
        a2l, a2h = mul_iv(al, ah, al, ah)
        return div_lo(ccl, cch, al, ah) + div_lo(scl - sach, sch - sacl, a2l, a2h)
    if an == 0:
        bl, bh = spi(bn)
        scl, sch, ccl, cch = scs(cn)
        sbcl, sbch, _, _ = scs(bn + cn)
        b2l, b2h = mul_iv(bl, bh, bl, bh)
        return div_lo(ccl, cch, bl, bh) + div_lo(scl - sbch, sch - sbcl, b2l, b2h)
    if an == bn:
        al, ah = spi(an)
        scl, sch, _, _ = scs(cn)
        sacl, sach, cacl, cach = scs(an + cn)
        a2l, a2h = mul_iv(al, ah, al, ah)
        return div_lo(sacl - sch, sach - scl, a2l, a2h) + div_lo(-cach, -cacl, al, ah)
    al, ah = spi(an)
    bl, bh = spi(bn)
    abl, abh = mul_iv(al, ah, bl, bh)
    d2l, d2h = mul_iv(*spi(an - bn), bl, bh)
    scl, sch, _, _ = scs(cn)
    sacl, sach, _, _ = scs(an + cn)
    sbcl, sbch, _, _ = scs(bn + cn)
    return div_lo(sacl - sch, sach - scl, abl, abh) + div_lo(sbcl - sach, sbch - sacl, d2l, d2h)


def E_seg_lo(tlo: int, thi: int, den: int, rl: int, rh: int) -> int:
    _, hh, _, _ = sin_cos_iv((thi * PI_LO) // (2 * den), idup(thi * PI_HI, 2 * den))
    if rl <= hh:
        return 0
    phi_l = acos_lo(dup(hh, rl))
    r2l, h2l = mdn(rl, rl), mdn(hh, hh)
    diff_h = max(0, mup(rl, rl) - h2l)
    num_l = mdn((r2l >> 1) + h2l, phi_l) - ((3 * mup(hh, squp(diff_h)) + 1) >> 1)
    if num_l <= 0:
        return 0
    hll, _, _, clu = sin_cos_iv((tlo * PI_LO) // (2 * den), idup(tlo * PI_HI, 2 * den))
    D_h = squp(mup(rh, rh) + ONE - 2 * mdn(rl, hll)) + clu
    return ddn(2 * ddn(num_l, D_h), PI_HI)


def cls2_C0_ub(rmh: int, nsec: int) -> int:
    Rh = ONE + 2 * rmh
    s = 0
    for k in range(nsec):
        th = (k * PI_LO) // (2 * nsec)
        sl, _, _, ch = sin_cos_pt(th)
        fh = ch + squp(4 * ONE - mdn(sl, sl))
        r = max(fh, Rh)
        s += mup(r, r)
    c1 = idup(s, nsec)
    c2 = dup(2 * rmh + 8 * squp(ONE + mup(rmh, rmh)), PI_LO) + 4 * ONE
    return min(c1, c2)


def cls3_C0_ub(t1c: int, t2c: int, denc: int, dt1: int, ds: int, m1h: int, m2h: int, m3h: int, r4h: int, secs: list, nsec: int, C0g: int) -> int:
    dth = idup(PI_HI, nsec)
    e2 = idup(dt1 * PI_HI, denc)
    e3 = idup(ds * PI_HI, denc)
    R4 = ONE + 2 * r4h
    y2l, y2h, x2l, x2h = sin_cos_iv(((denc - t1c) * PI_LO) // denc, idup((denc - t1c) * PI_HI, denc))
    y3l, y3h, x3l, x3h = sin_cos_iv(((2 * denc - t1c - t2c) * PI_LO) // denc, idup((2 * denc - t1c - t2c) * PI_HI, denc))
    r1s = mup(m1h + dth, m1h + dth)
    r2s = mup(m2h + e2 + dth, m2h + e2 + dth)
    r3s = mup(m3h + e3 + dth, m3h + e3 + dth)

    def dhi(cxl, cxh, cyl, cyh, exl, exh, eyl, eyh):
        p1 = max(mup(cxl, exl), mup(cxl, exh), mup(cxh, exl), mup(cxh, exh))
        p2 = max(mup(cyl, eyl), mup(cyl, eyh), mup(cyh, eyl), mup(cyh, eyh))
        return min(ONE, p1 + p2)

    s = 0
    for (exl, exh, eyl, eyh) in secs:
        rm = R4
        for ce, rsq in (
            (exh, r1s),
            (dhi(x2l, x2h, y2l, y2h, exl, exh, eyl, eyh), r2s),
            (dhi(x3l, x3h, y3l, y3h, exl, exh, eyl, eyh), r3s),
        ):
            sq = mup(ce, ce) + rsq - ONE
            rr = ce + (squp(sq) if sq > 0 else 0)
            if rr > rm:
                rm = rr
        s += mup(rm, rm)
    return min(C0g, idup(s, nsec))


def J_bin(r0: int, r1: int, uh: int, C0h: int, laml: int, gtab: GammaTab) -> int:
    x0h = mup(mup(PI_HI, mup(r0, r0)), uh)
    x1l = mdn(mdn(PI_LO, mdn(r1, r1)), uh)
    if x1l <= x0h:
        return 0
    i71, i91 = gtab.lo7_lo9(x1l)
    i70, i90 = gtab.hi7_hi9(x0h)
    d7 = max(0, i71 - i70)
    d9 = max(0, i91 - i90)
    if uh > C0h:
        fac = max(0, (ONE - dup(C0h, uh)) >> 1)
        inn = d7 + mdn(fac, d9)
    else:
        inn = d7
    if inn <= 0:
        return 0
    u72 = mup(mup(mup(uh, uh), uh), squp(uh))
    return ddn(2 * mdn(laml, inn), mup(SQPI_HI, u72))


def eval_stratum(Ehh: int, Eh2h: int, C0h: int, mmh: int, nmh: int, kl: int, kh: int, al: int, laml: int, kll: int, redges, vmids, vhis, dvs, gtab: GammaTab) -> int:
    mp1 = mmh + ONE
    rad = mdn(mp1, mp1) - kll
    if rad < 0:
        fail("bad C-containment rad")
    scap = max(0, mp1 - squp(rad))
    Mfl = mmh - scap
    kol = dup(kh, laml)
    Ehl = dup(Ehh, laml)
    Eh2l = dup(Eh2h, mdn(laml, laml))
    tot = 0
    merged = []
    for ir in range(len(redges) - 1):
        r0, r1 = redges[ir], redges[ir + 1]
        km = mup(kh, mmh)
        ar = ddn(al, r1)
        tr = dup(km - ar, laml) if km > ar else 0
        Mreq = max(tr, nmh)
        if Mreq <= Mfl:
            Meff, dext = Mfl, Mfl - Mreq
        else:
            Meff, dext = Mreq, 0
        bh = Meff + Ehl
        ch = mup(Meff, Meff) + 2 * mup(Meff, Ehl) + Eh2l + kol
        if dext > 0:
            tot += mdn(dext, J_bin(r0, r1, ch, C0h, laml, gtab))
        al0 = mdn(PI_LO, mdn(r0, r0))
        conv = False
        if al0 > 0 and ch > C0h:
            tin = 2 * mdn(al0, mdn(bh, bh)) - ONE
            if tin > 0 and mdn(mdn(al0, ch - C0h), tin) >= ONE:
                conv = True
        if merged and merged[-1][2] == Meff and merged[-1][3] == conv:
            p = merged[-1]
            merged[-1] = (p[0], r1, Meff, conv, bh, ch)
        else:
            merged.append((r0, r1, Meff, conv, bh, ch))
    for (r0, r1, Meff, conv, bh, ch) in merged:
        vs = vmids if conv else vhis
        for iv in range(len(dvs)):
            v = vs[iv]
            uh = mup(v, v) + 2 * mup(bh, v) + ch
            tot += mdn(J_bin(r0, r1, uh, C0h, laml, gtab), dvs[iv])
    return tot


def verify_c12a_lb_independent(cert: dict) -> dict:
    if cert.get("schema_version") != "c12a_lb_cert_v1":
        fail("bad schema")
    pr = cert["parameters"]
    kl_f, kh_f = parse_frac(pr["kappa_lo"]), parse_frac(pr["kappa_hi"])
    al_f, ah_f = parse_frac(pr["a_lo"]), parse_frac(pr["a_hi"])
    B5_f = parse_frac(pr["B5_kc2026"])
    if not (kl_f <= Fraction(54, 100) <= kh_f and kh_f - kl_f >= Fraction(1, 10**14)):
        fail("kappa box invalid")
    if not (al_f <= Fraction(8, 100) <= ah_f and ah_f - al_f >= Fraction(1, 10**14)):
        fail("a box invalid")
    if B5_f > Fraction(66562728386664149, 10**17):
        fail("B5 exceeds KC2026")
    if not (Fraction(1, 2) < kl_f and kh_f < Fraction(2, 3)):
        fail("kappa out of (1/2, 2/3)")

    kl, kh = flo(kl_f), fhi(kh_f)
    al = flo(al_f)
    laml = ONE - kh
    kll = ddn(kl, ONE - kl)
    B5l = flo(B5_f)

    gr = cert["grid"]
    nr2, nsub, nr3 = int(gr["nr2"]), int(gr["nsub"]), int(gr["nr3"])
    ns2, ns3, MK, GK, Gx, Gs = int(gr["N_sec2"]), int(gr["N_sec3"]), int(gr["M_series_K"]), int(gr["gamma_series_K"]), int(gr["gamma_table_xmax"]), int(gr["gamma_table_step_inv"])
    rf = [parse_frac(s) for s in gr["r_edges"]]
    vf = [parse_frac(s) for s in gr["v_edges"]]
    if rf[0] != 0 or vf[0] != 0 or any(rf[i] >= rf[i+1] for i in range(len(rf)-1)) or any(vf[i] >= vf[i+1] for i in range(len(vf)-1)):
        fail("bad r/v edges")
    redges = [flo(x) for x in rf]
    vedges = [flo(x) for x in vf]
    vmids = [(vedges[i] + vedges[i+1] + 1) >> 1 for i in range(len(vedges) - 1)]
    vhis = vedges[1:]
    dvs = [vedges[i+1] - vedges[i] for i in range(len(vedges) - 1)]

    gtab = GammaTab(Gx, Gs, GK)
    c2 = build_M_c2(MK)

    # Class 2
    r2l = [sqdn(ddn(k * ONE, nr2 * ONE)) for k in range(nr2 + 1)]
    r2h = [squp(dup(k * ONE, nr2 * ONE)) for k in range(nr2 + 1)]
    r2h[nr2] = ONE
    M2l = [M_bounds(r2l[k], r2l[k], c2, MK)[0] for k in range(nr2 + 1)]
    M2h = [M_bounds(r2h[k], r2h[k], c2, MK)[1] for k in range(nr2 + 1)]
    C0_2 = [cls2_C0_ub(r2h[k], ns2) for k in range(nr2 + 1)]

    s2 = 0
    for i3 in range(nr2):
        for i4 in range(i3, nr2):
            mult = 1 if i3 == i4 else 2
            r3h, r4h = r2h[i3 + 1], r2h[i4 + 1]
            rat = min(ONE, dup(r3h, r4h))
            N34 = mup(r4h, M_bounds(rat, rat, c2, MK)[1])
            Pl = ONE + M2l[i3] + M2l[i4] + max(M2l[i3], M2l[i4])
            Sh = 2 * ONE + 2 * M2h[i3 + 1] + 2 * M2h[i4 + 1] + N34
            Ehh = dup(mup(kh, Sh) - (mdn(3 * kl - ONE, Pl) >> 1), PI_LO)
            gp = mdn(kl + 3 * ONE, Pl) >> 1
            Egl = ddn(gp - Sh, PI_HI) if gp > Sh else 0
            Eh2h = max(0, idup(mup(ONE + mup(kh, kh), 2 * ONE + mup(r3h, r3h) + mup(r4h, r4h)), 4) - mdn(Egl, Egl))
            s2 += mult * eval_stratum(Ehh, Eh2h, C0_2[i4 + 1], 2 * ONE, ONE + r4h, kl, kh, al, laml, kll, redges, vmids, vhis, dvs, gtab)
    cls2_lo = s2 // (nr2 * nr2)

    # Class 3
    dent = 6 * nsub
    jac_lo = (12 * PI_LO) // (dent * dent)
    r3l = [sqdn(ddn(k * ONE, nr3 * ONE)) for k in range(nr3 + 1)]
    r3h = [squp(dup(k * ONE, nr3 * ONE)) for k in range(nr3 + 1)]
    r3h[nr3] = ONE
    M3h = [M_bounds(r3h[k], r3h[k], c2, MK)[1] for k in range(nr3 + 1)]
    secs3 = []
    for k in range(ns3):
        syl, syh, cxl, cxh = sin_cos_iv(((2 * k + 1) * PI_LO) // ns3, idup((2 * k + 1) * PI_HI, ns3))
        secs3.append((cxl, cxh, syl, syh))
    C0g = dup(2 * ONE + 8 * squp(2 * ONE), PI_LO) + 4 * ONE
    ts3 = 3 * squp(3 * ONE)

    tris = []
    for i in range(nsub):
        for j in range(nsub - i):
            p00 = (2 * j, 3 * i + 2 * j)
            p10 = (2 * j, 3 * (i + 1) + 2 * j)
            p01 = (2 * (j + 1), 3 * i + 2 * (j + 1))
            tris.append((p00, p10, p01))
            if i + j + 1 < nsub:
                tris.append((p10, (2 * (j + 1), 3 * (i + 1) + 2 * (j + 1)), p01))

    cls3_lo = 0
    wt_sum = 0
    for (v0, v1, v2) in tris:
        sl = sum(
            int_sin_tri_lo(
                c1 * (v1[0] - v0[0]) + c2c * (v1[1] - v0[1]),
                c1 * (v2[0] - v0[0]) + c2c * (v2[1] - v0[1]),
                c1 * v0[0] + c2c * v0[1],
                dent,
            )
            for (c1, c2c) in ((1, 0), (0, 1), (1, 1))
        )
        if sl <= 0:
            fail("nonpositive tri wt")
        wt = mdn(jac_lo, sl)
        wt_sum += wt
        t1l, t1h = min(v0[0], v1[0], v2[0]), max(v0[0], v1[0], v2[0])
        t2l, t2h = min(v0[1], v1[1], v2[1]), max(v0[1], v1[1], v2[1])
        t3v = [dent - v[0] - v[1] for v in (v0, v1, v2)]
        t3l, t3h = min(t3v), max(t3v)
        denc = 3 * dent
        t1c, t2c = v0[0] + v1[0] + v2[0], v0[1] + v1[1] + v2[1]
        dt1 = max(abs(3 * v[0] - t1c) for v in (v0, v1, v2))
        ds = max(abs(3 * (v[0] + v[1]) - (t1c + t2c)) for v in (v0, v1, v2))

        def ch_ub(tn: int) -> int:
            return sin_cos_iv((tn * PI_LO) // (2 * dent), idup(tn * PI_HI, 2 * dent))[3]

        def p3v_lo(v: tuple[int, int]) -> int:
            c1 = sin_cos_iv((v[0] * PI_LO) // (2 * dent), idup(v[0] * PI_HI, 2 * dent))[2]
            c2v = sin_cos_iv((v[1] * PI_LO) // (2 * dent), idup(v[1] * PI_HI, 2 * dent))[2]
            ss = sin_cos_iv(((v[0] + v[1]) * PI_LO) // (2 * dent), idup((v[0] + v[1]) * PI_HI, 2 * dent))[0]
            return 2 * (c1 + c2v + ss)

        L1h, L2h, L3h = 2 * ch_ub(t1l), 2 * ch_ub(t2l), 2 * ch_ub(t3l)
        P3l = min(p3v_lo(v0), p3v_lo(v1), p3v_lo(v2))
        P3h = min(ts3, L1h + L2h + L3h)
        ts = 0
        for i4 in range(nr3):
            r4l, r4h, M4h = r3l[i4], r3h[i4 + 1], M3h[i4 + 1]
            dPl = E_seg_lo(t1l, t1h, dent, r4l, r4h) + E_seg_lo(t2l, t2h, dent, r4l, r4h) + E_seg_lo(t3l, t3h, dent, r4l, r4h)
            Ehh = dup(((mup(ONE - kl, P3h) + 1) >> 1) - (mdn(3 * kl - ONE, dPl) >> 1) + 3 * mup(kh, M4h), PI_LO)
            gp = (mdn(kl + ONE, P3l) >> 1) + (mdn(kl + 3 * ONE, dPl) >> 1)
            Egl = ddn(gp - 3 * M4h, PI_HI) if gp > 3 * M4h else 0
            Eh2h = max(0, idup(mup(ONE + mup(kh, kh), 3 * ONE + mup(r4h, r4h)), 4) - mdn(Egl, Egl))
            opr = ONE + r4h
            m1h, m2h, m3h = max(L1h, L3h, opr), max(L1h, L2h, opr), max(L2h, L3h, opr)
            mmh = max(m1h, m2h, m3h, opr)
            nmh = max(L2h, opr)
            C0h = cls3_C0_ub(t1c, t2c, denc, dt1, ds, m1h, m2h, m3h, r4h, secs3, ns3, C0g)
            ts += eval_stratum(Ehh, Eh2h, C0h, mmh, nmh, kl, kh, al, laml, kll, redges, vmids, vhis, dvs, gtab)
        cls3_lo += mdn(wt, ts // nr3)

    if wt_sum > ONE:
        fail("wt_sum > 1")
    added = (cls2_lo + cls3_lo) >> 1
    tot = B5l + added
    cl = cert["claimed_bounds"]
    if cls2_lo < fhi(parse_frac(cl["class2_lb"])) or cls3_lo < fhi(parse_frac(cl["class3_lb"])):
        fail("class2/class3 lb failed")
    if added < fhi(parse_frac(cl["added_lb"])) or tot < fhi(parse_frac(cl["total_lb"])) or tot <= fhi(parse_frac(cl["headline_lb"])):
        fail("total/headline lb failed")

    return {
        "status": "PASS",
        "class2_lb": fmt(cls2_lo, 12),
        "class3_lb": fmt(cls3_lo, 12),
        "wt3_sum_lo": fmt(wt_sum, 12),
        "added_lb": fmt(added, 12),
        "total_lb": fmt(tot, 12),
    }


def main() -> None:
    cert_path = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else (Path(__file__).resolve().parent.parent / "c12a_lb" / "c12a_lb_cert.json")
    cert = json.loads(cert_path.read_text(encoding="utf-8"), parse_float=reject_float)
    print(json.dumps(verify_c12a_lb_independent(cert), indent=2))


if __name__ == "__main__":
    main()
