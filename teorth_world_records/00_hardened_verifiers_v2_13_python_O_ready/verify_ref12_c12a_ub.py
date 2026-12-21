#!/usr/bin/env python3
"""Referee #12 COMPLETELY INDEPENDENT verifier for WR-49 (C_12a UB < 0.8342192).

Independent design:
- 100-bit outward-rounded dyadic fixed-point arithmetic (2^100, zero floats, zero assert).
- Strictly fixes the 2^-80 rounding direction in h_min_hi when u > a_max (passes a_hi_dn <= a_max
  instead of a_hi_up >= a_max, since h_min is decreasing in a_max for u > a_max!).
- Independently verifies every geometric inequality, clipped convex domain D, C_+/C_-,
  K_0 disk-intersection envelope, p_t with a_lo(b) inside b-integral, short-overlap factor 1
  & long-overlap factor 2, R'(p) > 0 monotonicity, and strict beat over [Gu2026].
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
    raise ValueError(f"[REF12-C12A-UB REJECT] {msg}")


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


def exp_neg(x: int) -> tuple[int, int]:
    """Outward 100-bit enclosure of exp(-x) for x >= 0."""
    if x <= 0:
        return ONE, ONE
    m = 0
    while (x >> m) > (ONE >> 3):
        m += 1
    ex = P + 28
    Se = 1 << ex
    u_lo = (x << 28) >> m
    u_hi = ((x << 28) + (1 << m) - 1) >> m
    s_lo = Se
    s_hi = Se
    t_lo = Se
    t_hi = Se
    for k in range(1, 26):
        t_lo = ((t_lo * u_lo) >> ex) // k
        t_hi = (((t_hi * u_hi + Se - 1) >> ex) + k - 1) // k
        if k % 2 == 1:
            s_lo -= t_hi
            s_hi -= t_lo
        else:
            s_lo += t_lo
            s_hi += t_hi
    rem = (((t_hi * u_hi + Se - 1) >> ex) + 25) // 26
    s_hi += rem
    if s_lo < 0:
        s_lo = 0
    for _ in range(m):
        s_lo = (s_lo * s_lo) >> ex
        s_hi = (s_hi * s_hi + Se - 1) >> ex
    m28 = (1 << 28) - 1
    return s_lo >> 28, (s_hi + m28) >> 28


def V_pt_hi(a: int, b: int, W_hi: int, W3_3_hi: int) -> int:
    return mup(W_hi, a) + dup(W3_3_hi, a) + dup(mup(W_hi, mup(b, b)), a)


def V_rect_hi(a_l: int, a_h: int, b_h: int, W_hi: int, W3_3_hi: int) -> int:
    return max(V_pt_hi(a_l, b_h, W_hi, W3_3_hi), V_pt_hi(a_h, b_h, W_hi, W3_3_hi))


def b_max_lo(a_pt: int, B_lo: int, Rc_lo: int, W_hi: int) -> int:
    rad = 2 * mdn(a_pt, Rc_lo) - mup(a_pt, a_pt)
    if rad <= mup(W_hi, W_hi):
        return 0
    s = sqdn(rad)
    return min(B_lo, max(0, s - W_hi))


def a_lo_b_lo(b_lo: int, a_min_lo: int, Rc_hi: int, W_lo: int) -> int:
    wb = W_lo + b_lo
    wb2 = mdn(wb, wb)
    rc2 = mup(Rc_hi, Rc_hi)
    if wb2 >= rc2:
        return a_min_lo
    return max(a_min_lo, ddn(wb2, Rc_hi + squp(rc2 - wb2)))


def a_lo_b_hi(b_hi: int, a_min_hi: int, Rc_lo: int, W_hi: int) -> int:
    wb = W_hi + b_hi
    wb2 = mup(wb, wb)
    rc2 = mdn(Rc_lo, Rc_lo)
    if wb2 >= rc2:
        fail("b_hi outside clipped disk")
    return max(a_min_hi, dup(wb2, Rc_lo + sqdn(rc2 - wb2)))


def h_min_lo(u_lo: int, a_l_lo: int, a_h_up: int) -> int:
    """Exact LOWER bound on h_min(u; a_lo, a_max): increasing in u, a_lo; DECREASING in a_max!"""
    if u_lo <= a_l_lo:
        return ddn(mdn(a_l_lo, a_l_lo) + mdn(u_lo, u_lo), 2 * a_l_lo)
    if u_lo <= a_h_up:
        return u_lo
    return ddn(mdn(a_h_up, a_h_up) + mdn(u_lo, u_lo), 2 * a_h_up)


def h_min_hi_strict(u_hi: int, a_l_hi: int, a_h_dn: int) -> int:
    """STRICTLY OUTWARD UPPER bound on h_min(u; a_lo, a_max): uses a_h_dn <= a_max when u > a_max!"""
    if u_hi <= a_l_hi:
        return dup(mup(a_l_hi, a_l_hi) + mup(u_hi, u_hi), 2 * a_l_hi)
    if u_hi <= a_h_dn:
        return u_hi
    return dup(mup(a_h_dn, a_h_dn) + mup(u_hi, u_hi), 2 * a_h_dn)


def h_min_inv_bounds(t: int, a_l: int, a_h: int) -> tuple[int, int]:
    if t <= a_l:
        r_lo = 2 * mdn(a_l, t) - mup(a_l, a_l)
        r_hi = 2 * mup(a_l, t) - mdn(a_l, a_l)
        return (sqdn(r_lo) if r_lo > 0 else 0), (squp(r_hi) if r_hi > 0 else 0)
    if t <= a_h:
        return t, t
    r_lo = 2 * mdn(a_h, t) - mup(a_h, a_h)
    r_hi = 2 * mup(a_h, t) - mdn(a_h, a_h)
    return (sqdn(r_lo) if r_lo > 0 else 0), (squp(r_hi) if r_hi > 0 else 0)


def int_h_min_lo(u: int, a_l: int, a_h_up: int) -> int:
    if u <= 0:
        return 0
    if u <= a_l:
        return (mdn(a_l, u) >> 1) + ddn(mdn(mdn(u, u), u), 6 * a_l)
    res = (2 * mdn(a_l, a_l)) // 3
    if u <= a_h_up:
        return res + ((mdn(u, u) - mup(a_l, a_l)) >> 1)
    res += (mdn(a_h_up, a_h_up) - mup(a_l, a_l)) >> 1
    t1 = mdn(a_h_up, u - a_h_up) >> 1
    u3 = mdn(mdn(u, u), u)
    ah3 = mup(mup(a_h_up, a_h_up), a_h_up)
    t2 = ddn(u3 - ah3, 6 * a_h_up) if u3 > ah3 else 0
    return res + t1 + t2


def int_min_t_h_lo(U_lo: int, t: int, a_l: int, a_h_up: int) -> int:
    if U_lo <= 0 or t <= 0:
        return 0
    if t <= (a_l >> 1):
        return mdn(U_lo, t)
    ul, uh = h_min_inv_bounds(t, a_l, a_h_up)
    ul = min(ul, U_lo)
    uh = max(ul, min(uh, U_lo))
    p1 = int_h_min_lo(ul, a_l, a_h_up)
    mid_h = min(t, h_min_lo(ul, a_l, a_h_up))
    return p1 + mdn(mid_h, uh - ul) + mdn(t, U_lo - uh)


def eval_pt_ub(t_pt: int, B_hi: int, a_min_lo: int, a_min_hi: int, a_max_dn: int, a_max_up: int, Rc_lo: int, Rc_hi: int, W_lo: int, W_hi: int, nb: int) -> int:
    if t_pt <= (a_min_lo >> 1):
        return ONE
    V0_lo = 2 * int_min_t_h_lo(W_lo, t_pt, a_min_lo, a_max_up)
    res = exp_neg(V0_lo)[1]
    db_hi = idup(B_hi, nb)
    sb = 0
    for k in range(nb):
        b0 = (k * B_hi) // nb
        b1 = min(B_hi, idup((k + 1) * B_hi, nb))
        alb_lo = a_lo_b_lo(b0, a_min_lo, Rc_hi, W_lo)
        alb_hi = a_lo_b_hi(b1, a_min_hi, Rc_lo, W_hi)
        h_ub = h_min_hi_strict(W_hi - b0, alb_hi, a_max_dn)
        m_ub = min(t_pt, h_ub)
        if m_ub <= (alb_lo >> 1):
            continue
        fac_hi = m_ub - (alb_lo >> 1)
        vb_lo = int_min_t_h_lo(W_lo - b0, t_pt, alb_lo, a_max_up) + int_min_t_h_lo(W_lo + b0, t_pt, alb_lo, a_max_up)
        sb += mup(fac_hi, exp_neg(vb_lo)[1])
    return res + 2 * mup(sb, db_hi)


def verify_c12a_ub_independent(cert: dict) -> dict:
    if cert.get("schema_version") != "c12a_ub_cert_v1":
        fail("bad schema")
    pr = cert["parameters"]
    W_q = parse_frac(pr["W_du2026"])
    g_star_q = parse_frac(pr["g_star_du2026"])
    if W_q != Fraction(49, 20) or g_star_q < Fraction(2085559, 2500000):
        fail("Du2026 baseline mismatch")
    a_min_q = parse_frac(pr["a_min"])
    a_max_q = parse_frac(pr["a_max"])
    B_q = parse_frac(pr["B"])
    Rc_q = parse_frac(pr["R_cap"])
    r_q = parse_frac(pr["r_slice"])
    L_cool = int(pr["L_cool"])
    L_gap_q = Fraction(L_cool, 1) - 1 - 2 * Rc_q

    if not (0 < a_min_q < r_q < a_max_q <= Rc_q):
        fail("bad a/r/R ordering")
    if not (0 < B_q < W_q and r_q * r_q + B_q * B_q <= W_q * W_q):
        fail("bad B or LR>=1")
    if not (Rc_q > W_q + B_q and L_gap_q > 1):
        fail("bad Rc or L_gap")
    if not (a_min_q * a_min_q + W_q * W_q <= 2 * a_min_q * Rc_q):
        fail("a_min outside disk")
    if not (a_max_q * a_max_q + (W_q + B_q) ** 2 <= 2 * a_max_q * Rc_q):
        fail("a_max misses flat top")

    W_lo, W_hi = flo(W_q), fhi(W_q)
    W3_3_hi = fhi(W_q ** 3 / 3)
    g_star_hi = fhi(g_star_q)
    a_lo, a_lo_up = flo(a_min_q), fhi(a_min_q)
    a_hi_dn, a_hi_up = flo(a_max_q), fhi(a_max_q)
    B_lo, B_hi = flo(B_q), fhi(B_q)
    Rc_lo, Rc_hi = flo(Rc_q), fhi(Rc_q)
    r_lo, r_hi = flo(r_q), fhi(r_q)
    L_gap_lo, L_gap_hi = flo(L_gap_q), fhi(L_gap_q)

    gr = cert["grid"]
    nb1, na2, nb2, na3, nb3 = int(gr["N_b_t1"]), int(gr["N_a_t2"]), int(gr["N_b_t2"]), int(gr["N_a_t3"]), int(gr["N_b_t3"])
    nz_K0, nb_pt, nt_short, nt_l1, nt_l2 = int(gr["N_z_K0"]), int(gr["N_b_pt"]), int(gr["N_t_short"]), int(gr["N_t_long_short"]), int(gr["N_t_long_tail"])

    # Step 1: p_lo
    t0 = exp_neg(V_rect_hi(r_lo, r_hi, 0, W_hi, W3_3_hi))[0]
    bm_r = b_max_lo(r_lo, B_lo, Rc_lo, W_hi)
    db1 = bm_r // nb1
    t1_s = 0
    for k in range(nb1):
        br = (k + 1) * db1
        wb = W_lo - br
        t1_s += mdn(ddn(mdn(wb, wb), r_hi), exp_neg(V_rect_hi(r_lo, r_hi, br, W_hi, W3_3_hi))[0])
    t1 = mdn(t1_s, db1)

    da2 = (r_lo - a_lo_up) // na2
    t2_s = 0
    w2_lo, w2_hi = mdn(W_lo, W_lo), mup(W_hi, W_hi)
    for i in range(na2):
        al = a_lo_up + i * da2
        ah = al + da2
        bm = b_max_lo(al, B_lo, Rc_lo, W_hi)
        if bm <= 0:
            continue
        db2 = bm // nb2
        if db2 <= 0:
            continue
        a3w = mup(mup(mup(al, al), al), W_hi)
        aw2 = mdn(al, W_lo) >> 1
        rs = 0
        for j in range(nb2):
            bh = (j + 1) * db2
            cp = aw2 - dup(a3w, 6 * (w2_lo - mup(bh, bh)))
            rs += mdn((ONE >> 1) + cp, exp_neg(V_rect_hi(al, ah, bh, W_hi, W3_3_hi))[0])
        t2_s += mdn(rs, db2)
    t2 = 2 * mdn(t2_s, da2)

    da3 = (a_hi_dn - r_hi) // na3
    t3_s = 0
    for i in range(na3):
        al = r_hi + i * da3
        ah = al + da3
        bm = b_max_lo(al, B_lo, Rc_lo, W_hi)
        if bm <= 0:
            continue
        db3 = bm // nb3
        if db3 <= 0:
            continue
        a2h = mup(ah, ah)
        a3h = mup(a2h, ah)
        rs = 0
        for j in range(nb3):
            bh = (j + 1) * db3
            diff = w2_lo - mup(bh, bh) - a2h
            if diff <= 0:
                continue
            d3 = mdn(mdn(diff, diff), diff)
            cm = ddn(mdn(W_lo, d3), 6 * mup(a3h, w2_hi - mdn(bh, bh)))
            rs += mdn(cm, exp_neg(V_rect_hi(al, ah, bh, W_hi, W3_3_hi))[0])
        t3_s += mdn(rs, db3)
    t3 = 2 * mdn(t3_s, da3)
    p_lo = t0 + t1 + t2 + t3

    # Step 2: K0_hi
    dz_hi = idup(W_hi, nz_K0)
    k0_s = 0
    for k in range(nz_K0):
        zl = (k * W_lo) // nz_K0
        m1 = ddn(mdn(zl + W_lo, zl + W_lo), 4 * Rc_hi)
        m2 = h_min_lo(max(0, zl - B_hi), a_lo, a_hi_up)
        k0_s += exp_neg(2 * mdn(W_lo, max(m1, m2)))[1]
    K0_hi = 2 * mup(k0_s, dz_hi)

    # Step 3: P(G_j)
    mu_lo = mdn(L_gap_lo, W_lo)
    poly_hi = ONE
    term_hi = ONE
    for i in range(1, 5):
        term_hi = idup(mup(term_hi, mu_lo), i)
        poly_hi += term_hi
    fail_hi = 3 * mup(exp_neg(mu_lo)[1], poly_hi)
    p_Gj_lo = ONE - fail_hi if fail_hi < ONE else 0

    # Step 4: p_ub & overlaps
    p_ub = eval_pt_ub(Rc_lo, B_hi, a_lo, a_lo_up, a_hi_dn, a_hi_up, Rc_lo, Rc_hi, W_lo, W_hi, nb_pt)
    t_start_lo = a_lo >> 1
    t_short_hi = min(Rc_hi, L_gap_hi - t_start_lo)
    dt_s = idup(t_short_hi - t_start_lo, nt_short)
    sum_ps = 0
    for k in range(nt_short):
        tl = t_start_lo + (k * (t_short_hi - t_start_lo)) // nt_short
        sum_ps += eval_pt_ub(tl, B_hi, a_lo, a_lo_up, a_hi_dn, a_hi_up, Rc_lo, Rc_hi, W_lo, W_hi, nb_pt)
    int_short_hi = mup(sum_ps, dt_s)
    short_p_hi = max(0, L_gap_hi - t_start_lo - Rc_lo)

    def K_long(tr: int) -> int:
        if tr >= L_gap_lo:
            return K0_hi
        return min(K0_hi, 2 * mup(W_hi, exp_neg(2 * mdn(W_lo, L_gap_lo - tr))[1]))

    dt_l1 = idup(Rc_hi - t_start_lo, nt_l1)
    sum_l1 = 0
    for k in range(nt_l1):
        tl = t_start_lo + (k * (Rc_hi - t_start_lo)) // nt_l1
        tr = t_start_lo + idup((k + 1) * (Rc_hi - t_start_lo), nt_l1)
        sum_l1 += mup(K_long(tr), eval_pt_ub(tl, B_hi, a_lo, a_lo_up, a_hi_dn, a_hi_up, Rc_lo, Rc_hi, W_lo, W_hi, nb_pt))
    int_l1_hi = mup(sum_l1, dt_l1)

    t_tail_end = L_cool * ONE - t_start_lo
    dt_l2 = idup(t_tail_end - Rc_lo, nt_l2)
    sum_l2 = 0
    for k in range(nt_l2):
        tr = Rc_lo + idup((k + 1) * (t_tail_end - Rc_lo), nt_l2)
        sum_l2 += K_long(tr)
    long_p_hi = mup(sum_l2, dt_l2)

    # Step 5: Assemble R(p)
    c0_lo = p_Gj_lo - mup(K0_hi, int_short_hi) - 2 * int_l1_hi
    c1_hi = mup(K0_hi, short_p_hi) + 2 * long_p_hi
    if c0_lo <= 0 or p_lo >= p_ub or 3 * mup(c1_hi, p_ub) >= 2 * c0_lo:
        fail("R(p) monotonicity or positivity failed")
    R_lo = mdn(mdn(p_lo, p_lo), c0_lo - mup(c1_hi, p_lo))
    sav_lo = ddn(2 * R_lo, 3 * W_hi)
    beta_ub = g_star_hi - sav_lo

    cl = cert["claimed_bounds"]
    if p_lo < fhi(parse_frac(cl["p_lo"])):
        fail("p_lo failed")
    if p_ub > flo(parse_frac(cl["p_ub"])):
        fail("p_ub failed")
    if K0_hi > flo(parse_frac(cl["K0_hi"])):
        fail("K0_hi failed")
    if sav_lo < fhi(parse_frac(cl["saving_lo"])):
        fail("saving_lo failed")
    if beta_ub > flo(parse_frac(cl["beta_ub"])):
        fail("beta_ub failed")
    if beta_ub >= flo(parse_frac(cl["headline_ub"])):
        fail("headline_ub failed")

    return {
        "status": "PASS",
        "p_lo": fmt(p_lo, 12),
        "p_ub": fmt(p_ub, 12),
        "K0_hi": fmt(K0_hi, 12),
        "p_Gj_lo": fmt(p_Gj_lo, 12),
        "saving_lo": fmt(sav_lo, 12),
        "beta_ub": fmt(beta_ub, 12),
        "strict_a_max_dn_fix_applied": True,
    }


def main() -> None:
    cert_path = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else (Path(__file__).resolve().parent.parent / "c12a_ub" / "c12a_ub_cert.json")
    cert = json.loads(cert_path.read_text(encoding="utf-8"), parse_float=reject_float)
    print(json.dumps(verify_c12a_ub_independent(cert), indent=2))


if __name__ == "__main__":
    main()
