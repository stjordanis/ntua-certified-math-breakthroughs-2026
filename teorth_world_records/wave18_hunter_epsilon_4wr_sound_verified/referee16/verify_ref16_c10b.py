#!/usr/bin/env python3
"""Referee #16 Clean-Room Zero-Shared-Code Engine-3 Verifier for C_10b UB (WR #55).

Independent mathematical replay from first principles using:
  - Exact fractions.Fraction for rational weights, polynomials, domain partitions.
  - mpmath.iv outward-rounded interval arithmetic at dps=110 (~365 bits).
  - Hardened guards closing E1/E2 defects (strict 0 <= K <= N_max, distinct poly degrees,
    exact array lengths, exact complete partition coverage of [0, pi] and [0, t_cut]).
"""
import argparse
import json
import sys
import time
from fractions import Fraction
from pathlib import Path
from mpmath import iv

iv.dps = 110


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
    check(isinstance(obj, list) and len(obj) == 2, f"{label}: must be [p, q]")
    p, q = obj
    check(type(p) is int and type(q) is int and q > 0, f"{label}: invalid rational")
    return Fraction(p, q)


def iv_of_rat(q: Fraction):
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)


def iv_abs_hi(x):
    return max(abs(x.a), abs(x.b))


def build_haagerup_tables(n_max: int):
    # From Euler/Laguerre derivation:
    # psi_const(n) = (sqrt(pi)/2) * (1/2)_n / (n+1)!
    # alpha_n = (pi/4) * ((1/2)_n)^2 / (n! * (n+1)!) = pi * (n+1) * (psi_const(n)/sqrt(pi))^2
    pi_iv = iv.pi
    sq_pi = iv.sqrt(pi_iv)
    psi_rats = [Fraction(1, 2)]
    for k in range(n_max + 2):
        # (1/2)_{k+1} / (k+2)! = ((1/2)_k / (k+1)!) * (k + 1/2) / (k + 2)
        psi_rats.append(psi_rats[-1] * Fraction(2 * k + 1, 2 * (k + 2)))
    psi_iv = [sq_pi * iv_of_rat(r) for r in psi_rats]
    alpha_iv = [pi_iv * iv_of_rat(Fraction(n + 1) * r * r) for n, r in enumerate(psi_rats)]
    return psi_iv, alpha_iv


def audit_real_rho(br, alpha_iv, n_max: int):
    check(isinstance(br, dict), "RealRho branch must be dict")
    name = br.get("name", "<unnamed>")
    K = br.get("K")
    check(type(K) is int and 1 <= K <= n_max, f"{name}: K={K} violates 1 <= K <= N_max={n_max}")
    R = rat_pair(br.get("R"), f"{name}.R")
    B = rat_pair(br.get("B_target"), f"{name}.B_target")
    check(R > 1, f"{name}: R <= 1")
    check(Fraction(0) < B < Fraction(1), f"{name}: B_target not in (0, 1)")

    raw_terms = br.get("poly_terms")
    check(isinstance(raw_terms, list) and len(raw_terms) >= 1, f"{name}: empty poly_terms")
    poly = {}
    l1 = Fraction(0)
    for idx, entry in enumerate(raw_terms):
        check(isinstance(entry, list) and len(entry) == 3, f"{name}.poly_terms[{idx}]: bad len")
        deg, num, den = entry
        check(type(deg) is int and deg >= 0 and type(num) is int and type(den) is int and den > 0,
              f"{name}.poly_terms[{idx}]: bad types")
        check(deg not in poly, f"{name}: duplicate polynomial degree {deg}")
        coeff = Fraction(num, den)
        poly[deg] = coeff
        l1 += abs(coeff)
    check(l1 <= Fraction(1), f"{name}: L1 norm {l1} > 1")

    # Compute U(z) = z * P(z)^2 = sum_m u_m z^m exactly in Fraction
    u_exact = {}
    for d1, c1 in poly.items():
        for d2, c2 in poly.items():
            m = d1 + d2 + 1
            u_exact[m] = u_exact.get(m, Fraction(0)) + c1 * c2
    u_nonzero = [(m, c) for m, c in sorted(u_exact.items()) if c != 0]

    # Harmonic circle cover: on |z| = R, Re(z P(z)^2) = sum_m (u_m R^m) cos(m*theta) < B
    # Even function => covering [0, pi_hi] with pi_hi >= pi suffices.
    trig = [(m, iv_of_rat(c * (R ** m))) for m, c in u_nonzero]
    lip_hi = iv.mpf(0)
    for m, amp in trig:
        lip_hi = lip_hi + iv.mpf(m) * iv.mpf(iv_abs_hi(amp))
    lip_ub = lip_hi.b

    # Construct rational upper bound pi_hi_q >= iv.pi.b
    pi_hi_num = int((iv.pi.b * (10 ** 30)).mid) + 2
    pi_hi_q = Fraction(pi_hi_num, 10 ** 30)
    check(iv_of_rat(pi_hi_q).a > iv.pi.b, "pi_hi_q failed to exceed pi")

    B_iv = iv_of_rat(B)
    n_seed = 64
    work = [(pi_hi_q * Fraction(i, n_seed), pi_hi_q * Fraction(i + 1, n_seed), 0)
            for i in range(n_seed - 1, -1, -1)]
    covered_width = Fraction(0)
    n_sub = 0
    while work:
        lo_q, hi_q, depth = work.pop()
        mid_iv = iv_of_rat((lo_q + hi_q) / 2)
        rad_iv = iv_of_rat((hi_q - lo_q) / 2)
        s_val = iv.mpf(0)
        for m, amp in trig:
            s_val = s_val + amp * iv.cos(iv.mpf(m) * mid_iv)
        err_iv = iv.mpf(lip_ub) * rad_iv
        if (s_val + err_iv).b < B_iv.a:
            covered_width += (hi_q - lo_q)
            n_sub += 1
        else:
            if s_val.a >= B_iv.b:
                raise Ref16Error(f"{name}: Re(z P(z)^2) >= B_target at midpoint")
            check(depth < 24, f"{name}: circle cover depth exceeded")
            mid_q = (lo_q + hi_q) / 2
            work.append((mid_q, hi_q, depth + 1))
            work.append((lo_q, mid_q, depth + 1))
    check(covered_width == pi_hi_q and n_sub > 0, f"{name}: incomplete circle cover")

    # Cauchy remainder on |z| = R for f(z) = P(z) * (pi/4) * 2F1(1/2, 1/2; 2; z P(z)^2):
    # |2F1(1/2,1/2;2;u)| <= 1/sqrt(1-B) when Re(u) <= B < 1; sum_{r=K+1}^inf |q_r| <= M_f(R) * R^{-K}/(R-1)
    mp_exact = sum(abs(c) * (R ** d) for d, c in poly.items())
    R_iv = iv_of_rat(R)
    tail_iv = (iv.pi / iv.mpf(4)) * iv_of_rat(mp_exact) / iv.sqrt(iv.mpf(1) - B_iv) * (R_iv ** (-K)) / (R_iv - iv.mpf(1))

    # Exact truncated power series Q(x) = P(x) * sum_{j=0}^K alpha_j * U(x)^j mod x^{K+1}
    u_trunc = [(m, iv_of_rat(c)) for m, c in u_nonzero if m <= K]
    S = [iv.mpf(0)] * (K + 1)
    u_pow = [iv.mpf(0)] * (K + 1)
    u_pow[0] = iv.mpf(1)
    lo_idx = 0
    for j in range(K + 1):
        aj = alpha_iv[j]
        for idx in range(lo_idx, K + 1):
            c_cur = u_pow[idx]
            if c_cur.a != 0 or c_cur.b != 0:
                S[idx] = S[idx] + aj * c_cur
        if j < K:
            nxt = [iv.mpf(0)] * (K + 1)
            nxt_lo = K + 1
            for idx in range(lo_idx, K + 1):
                c_cur = u_pow[idx]
                if c_cur.a == 0 and c_cur.b == 0:
                    continue
                for m, um in u_trunc:
                    dst = idx + m
                    if dst <= K:
                        nxt[dst] = nxt[dst] + c_cur * um
                        if dst < nxt_lo:
                            nxt_lo = dst
            if nxt_lo > K:
                break
            u_pow = nxt
            lo_idx = nxt_lo

    Q = [iv.mpf(0)] * (K + 1)
    for d, c in poly.items():
        if d <= K:
            c_iv = iv_of_rat(c)
            for idx in range(K + 1 - d):
                Q[idx + d] = Q[idx + d] + c_iv * S[idx]
    return Q, tail_iv, n_sub


def audit_zq_radial(name: str, tag: str, re_q, im_q, t_cut: int):
    check(type(t_cut) is int and t_cut >= 24, f"{name}.{tag}: t_cut < 24")
    lams = [Fraction(1 << k, 16) for k in range(9)]
    lams_iv = [iv_of_rat(l) for l in lams]
    cr = [iv_of_rat(q) for q in re_q]
    ci = [iv_of_rat(q) for q in im_q]
    c_mod = [iv.sqrt(cr[i] * cr[i] + ci[i] * ci[i]) for i in range(28)]

    # Tail on [t_cut, inf): d/dt (t^p exp(-lam t^2)) < 0 for t > sqrt(p/(2*lam)).
    # Worst case p=5, lam=1/16 => sqrt(40) < 7 < 24 <= t_cut.
    tc = iv.mpf(t_cut)
    tc2 = tc * tc
    tc3 = tc2 * tc
    tc5 = tc3 * tc2
    tail_abs = c_mod[0]
    for k in range(9):
        ek = iv.exp(-lams_iv[k] * tc2)
        tail_abs = tail_abs + (c_mod[1 + k] * tc + c_mod[10 + k] * tc3 + c_mod[19 + k] * tc5) * ek
    check(tail_abs.b < 1, f"{name}.{tag}: radial tail >= 1 on [{t_cut}, inf)")

    def eval_pt_sq(t_q: Fraction):
        T = iv_of_rat(t_q)
        T2 = T * T
        T3 = T2 * T
        T5 = T3 * T2
        u = cr[0]
        v = ci[0]
        for k in range(9):
            ek = iv.exp(-lams_iv[k] * T2)
            b1 = T * ek
            b3 = T3 * ek
            b5 = T5 * ek
            u = u + cr[1 + k] * b1 + cr[10 + k] * b3 + cr[19 + k] * b5
            v = v + ci[1 + k] * b1 + ci[10 + k] * b3 + ci[19 + k] * b5
        return u * u + v * v

    def eval_iv_jets(T_iv):
        T2 = T_iv * T_iv
        T3 = T2 * T_iv
        T4 = T2 * T2
        T5 = T3 * T2
        T6 = T4 * T2
        T7 = T5 * T2
        u, v = cr[0], ci[0]
        u1 = v1 = u2 = v2 = iv.mpf(0)
        for k in range(9):
            lam = lams_iv[k]
            ek = iv.exp(-lam * T2)
            b0_1, b0_3, b0_5 = T_iv * ek, T3 * ek, T5 * ek
            b1_1 = (iv.mpf(1) - iv.mpf(2) * lam * T2) * ek
            b1_3 = (iv.mpf(3) * T2 - iv.mpf(2) * lam * T4) * ek
            b1_5 = (iv.mpf(5) * T4 - iv.mpf(2) * lam * T6) * ek
            fl2 = iv.mpf(4) * lam * lam
            b2_1 = (fl2 * T3 - iv.mpf(6) * lam * T_iv) * ek
            b2_3 = (iv.mpf(6) * T_iv - iv.mpf(14) * lam * T3 + fl2 * T5) * ek
            b2_5 = (iv.mpf(20) * T3 - iv.mpf(22) * lam * T5 + fl2 * T7) * ek
            i1, i2, i3 = 1 + k, 10 + k, 19 + k
            u = u + cr[i1] * b0_1 + cr[i2] * b0_3 + cr[i3] * b0_5
            v = v + ci[i1] * b0_1 + ci[i2] * b0_3 + ci[i3] * b0_5
            u1 = u1 + cr[i1] * b1_1 + cr[i2] * b1_3 + cr[i3] * b1_5
            v1 = v1 + ci[i1] * b1_1 + ci[i2] * b1_3 + ci[i3] * b1_5
            u2 = u2 + cr[i1] * b2_1 + cr[i2] * b2_3 + cr[i3] * b2_5
            v2 = v2 + ci[i1] * b2_1 + ci[i2] * b2_3 + ci[i3] * b2_5
        return u, v, u1, v1, u2, v2

    cache = {}
    def pt_sq(q: Fraction):
        if q not in cache:
            val = eval_pt_sq(q)
            if val.a >= 1:
                raise Ref16Error(f"{name}.{tag}: |radial({q})|^2 >= 1")
            cache[q] = val
        return cache[q]

    knots = (
        [Fraction(i, 8) for i in range(32)]
        + [Fraction(4) + Fraction(i, 4) for i in range(32)]
        + [Fraction(12) + Fraction(i, 2) for i in range(2 * (t_cut - 12))]
        + [Fraction(t_cut)]
    )
    work = [(knots[i], knots[i + 1], 0) for i in range(len(knots) - 2, -1, -1)]
    covered = Fraction(0)
    n_iv = 0
    while work:
        a_q, b_q, dep = work.pop()
        ha = pt_sq(a_q)
        hb = pt_sq(b_q)
        T_iv = iv.mpf([iv_of_rat(a_q).a, iv_of_rat(b_q).b])
        u, v, u1, v1, u2, v2 = eval_iv_jets(T_iv)
        if (u * u + v * v).b < 1:
            covered += (b_q - a_q)
            n_iv += 1
            continue
        # For h(t) = u^2 + v^2: h'' = 2*(u'^2 + v'^2 + u*u'' + v*v'')
        # Chord error: h(t) <= max(h(a), h(b)) + ((b-a)^2/8) * max(0, sup(-h''))
        h2 = iv.mpf(2) * (u1 * u1 + v1 * v1 + u * u2 + v * v2)
        neg_h2 = -h2
        neg_h2_ub = neg_h2.b if neg_h2.b > 0 else iv.mpf(0).b
        w_iv = iv_of_rat(((b_q - a_q) ** 2) * Fraction(1, 8))
        end_hi = ha.b if ha.b >= hb.b else hb.b
        if (iv.mpf(end_hi) + w_iv * iv.mpf(neg_h2_ub)).b < 1:
            covered += (b_q - a_q)
            n_iv += 1
        else:
            check(dep < 18, f"{name}.{tag}: radial enclosure failed on [{a_q}, {b_q}]")
            mid_q = (a_q + b_q) / 2
            work.append((mid_q, b_q, dep + 1))
            work.append((a_q, mid_q, dep + 1))
    check(covered == Fraction(t_cut) and n_iv > 0, f"{name}.{tag}: incomplete radial cover")
    return n_iv


def audit_zero_quad(br, psi_iv, n_max: int):
    check(isinstance(br, dict), "ZeroQuad branch must be dict")
    name = br.get("name", "<unnamed>")
    K = br.get("K")
    t_cut = br.get("t_cut")
    check(type(K) is int and 2 <= K <= n_max, f"{name}: K={K} violates 2 <= K <= N_max={n_max}")
    check(type(t_cut) is int and t_cut >= 24, f"{name}: t_cut < 24")
    for fld in ("cf_re", "cf_im", "cg_re", "cg_im"):
        check(isinstance(br.get(fld), list) and len(br[fld]) == 28, f"{name}.{fld}: must have len 28")
    cf_re = [rat_pair(x, f"{name}.cf_re") for x in br["cf_re"]]
    cf_im = [rat_pair(x, f"{name}.cf_im") for x in br["cf_im"]]
    cg_re = [rat_pair(x, f"{name}.cg_re") for x in br["cg_re"]]
    cg_im = [rat_pair(x, f"{name}.cg_im") for x in br["cg_im"]]

    # Exact cancellation of constant-constant term Re(cf[0]*conj(cg[0])) = 0
    check(cf_re[0] * cg_re[0] + cf_im[0] * cg_im[0] == 0, f"{name}: Re(cf0*conj(cg0)) != 0")

    nf = audit_zq_radial(name, "f", cf_re, cf_im, t_cut)
    ng = audit_zq_radial(name, "g", cg_re, cg_im, t_cut)

    lams = [Fraction(1 << k, 16) for k in range(9)]
    r_q = [l / (1 + l) for l in lams]
    r_iv = [iv_of_rat(r) for r in r_q]
    lams_iv = [iv_of_rat(l) for l in lams]
    invp = {p: [iv_of_rat(Fraction(1) / ((1 + l) ** p)) for l in lams] for p in (2, 3, 4, 5, 6)}

    fr = [iv_of_rat(q) for q in cf_re]
    fi = [iv_of_rat(q) for q in cf_im]
    gr = [iv_of_rat(q) for q in cg_re]
    gi = [iv_of_rat(q) for q in cg_im]

    Q = [iv.mpf(0)] * (K + 1)
    r_m2 = [iv.mpf(1)] * 9
    r_m1 = [iv.mpf(1)] * 9
    r_0 = [iv.mpf(1)] * 9
    for n in range(K + 1):
        pc = psi_iv[n]
        fre, fim = fr[0] * pc, fi[0] * pc
        gre, gim = gr[0] * pc, gi[0] * pc
        for k in range(9):
            p0 = r_0[k] * invp[2][k]
            if n == 0:
                p1 = iv.mpf(2) * invp[3][k]
                p2 = iv.mpf(6) * invp[4][k]
            elif n == 1:
                p1 = (iv.mpf(2) * lams_iv[k] - iv.mpf(1)) * invp[4][k]
                p2 = (iv.mpf(6) * lams_iv[k] - iv.mpf(6)) * invp[5][k]
            else:
                p1 = (iv.mpf(2) * lams_iv[k] - iv.mpf(n)) * r_m1[k] * invp[4][k]
                q2 = iv.mpf(6) * lams_iv[k] * lams_iv[k] - iv.mpf(6 * n) * lams_iv[k] + iv.mpf(n * (n - 1))
                p2 = q2 * r_m2[k] * invp[6][k]
            i1, i2, i3 = 1 + k, 10 + k, 19 + k
            fre = fre + fr[i1] * p0 + fr[i2] * p1 + fr[i3] * p2
            fim = fim + fi[i1] * p0 + fi[i2] * p1 + fi[i3] * p2
            gre = gre + gr[i1] * p0 + gr[i2] * p1 + gr[i3] * p2
            gim = gim + gi[i1] * p0 + gi[i2] * p1 + gi[i3] * p2
        Q[n] = iv.mpf(n + 1) * (fre * gre + fim * gim)
        r_m2, r_m1, r_0 = r_m1, r_0, [r_0[k] * r_iv[k] for k in range(9)]

    # Ratio-decay tail for n >= n0 = K + 1 (valid because Re(cf0 * conj(cg0)) = 0)
    n0 = K + 1
    rho_q = Fraction(n0 + 2, n0 + 1) * (Fraction(n0 + 1, n0 - 1) ** 2) * Fraction(16, 17)
    check(rho_q < Fraction(1), f"{name}: tail ratio {rho_q} >= 1")
    f_mod = [iv.sqrt(fr[i] * fr[i] + fi[i] * fi[i]) for i in range(28)]
    g_mod = [iv.sqrt(gr[i] * gr[i] + gi[i] * gi[i]) for i in range(28)]

    def major_rest(c_mod):
        s = iv.mpf(0)
        for k in range(9):
            s = s + c_mod[1 + k] * r_0[k] * invp[2][k]
            s = s + c_mod[10 + k] * (iv.mpf(n0) + iv.mpf(2) * lams_iv[k]) * r_m1[k] * invp[4][k]
            q2_ub = iv.mpf(6) * lams_iv[k] * lams_iv[k] + iv.mpf(6 * n0) * lams_iv[k] + iv.mpf(n0 * (n0 - 1))
            s = s + c_mod[19 + k] * q2_ub * r_m2[k] * invp[6][k]
        return s

    F0 = major_rest(f_mod)
    G0 = major_rest(g_mod)
    pc0 = psi_iv[n0]
    U0 = iv.mpf(n0 + 1) * (f_mod[0] * pc0 * G0 + g_mod[0] * pc0 * F0 + F0 * G0)
    tail_iv = U0 / (iv.mpf(1) - iv_of_rat(rho_q))
    return Q, tail_iv, (nf, ng)


def verify_c10b(cert_path: Path, quiet: bool = False):
    t0 = time.monotonic()
    cert = load_strict_json(cert_path)
    check(isinstance(cert, dict), "cert must be JSON object")
    check(cert.get("constant_id") == "C_10b" and cert.get("direction") == "UB", "bad header")
    N_max = cert.get("N_max")
    check(type(N_max) is int and N_max >= 1, "bad N_max")
    claimed = rat_pair(cert.get("claimed_bound"), "claimed_bound")
    prior = rat_pair(cert.get("prior_live_wr", {}).get("bound"), "prior_live_wr.bound")
    check(claimed < prior, f"claimed {claimed} >= prior {prior}")

    rr_list = cert.get("real_rho_branches")
    zq_list = cert.get("zero_quad_branches")
    check(isinstance(rr_list, list) and len(rr_list) >= 1, "missing real_rho_branches")
    check(isinstance(zq_list, list) and len(zq_list) >= 1, "missing zero_quad_branches")

    w_sum = Fraction(0)
    rr_w = []
    for br in rr_list:
        w = rat_pair(br.get("weight"), "rr.weight")
        check(w >= 0, "negative weight")
        w_sum += w
        rr_w.append(w)
    zq_w = []
    for br in zq_list:
        w = rat_pair(br.get("weight"), "zq.weight")
        check(w >= 0, "negative weight")
        w_sum += w
        zq_w.append(w)
    check(Fraction(0) < w_sum <= Fraction(1), f"weight sum {w_sum} outside (0, 1]")

    psi_iv, alpha_iv = build_haagerup_tables(N_max)

    q_mix = [iv.mpf(0)] * (N_max + 1)
    tail_tot = iv.mpf(0)
    rr_cov = 0
    zq_cov = []

    for br, w in zip(zq_list, zq_w):
        Qb, tb, nb = audit_zero_quad(br, psi_iv, N_max)
        zq_cov.append(nb)
        w_iv = iv_of_rat(w)
        check(len(Qb) <= N_max + 1, "ZeroQuad Q exceeds N_max")
        for r in range(len(Qb)):
            q_mix[r] = q_mix[r] + w_iv * Qb[r]
        tail_tot = tail_tot + w_iv * tb

    for br, w in zip(rr_list, rr_w):
        Qb, tb, nc = audit_real_rho(br, alpha_iv, N_max)
        rr_cov += nc
        w_iv = iv_of_rat(w)
        check(len(Qb) <= N_max + 1, "RealRho Q exceeds N_max")
        for r in range(len(Qb)):
            q_mix[r] = q_mix[r] + w_iv * Qb[r]
        tail_tot = tail_tot + w_iv * tb

    head_abs = iv.mpf(0)
    for r in range(1, N_max + 1):
        head_abs = head_abs + iv.mpf(iv_abs_hi(q_mix[r]))
    denom = iv.mpf(q_mix[0].a) - head_abs - iv.mpf(tail_tot.b)
    check(denom.a > 0, "Haagerup denominator <= 0")
    inv_ub = (iv.mpf(1) / iv.mpf(denom.a)).b
    claimed_iv = iv_of_rat(claimed)
    check(inv_ub < claimed_iv.a, f"certified UB {inv_ub} >= claimed {claimed}")

    ten12 = 10 ** 12
    ub12 = int((inv_ub * ten12).mid) + 2
    # Verify exact outward rounding: ub12/10^12 >= inv_ub
    while iv_of_rat(Fraction(ub12 - 1, ten12)).a >= inv_ub:
        ub12 -= 1
    while iv_of_rat(Fraction(ub12, ten12)).a < inv_ub:
        ub12 += 1
    elapsed = time.monotonic() - t0
    if not quiet:
        print(f"REF16 ENGINE3 PASS C_10b UB: 1/denom <= {ub12}/{ten12} < {claimed.numerator}/{claimed.denominator}")
        print(f"  w_sum={w_sum}, rr_covers={rr_cov}, zq_covers={zq_cov}, elapsed={elapsed:.2f}s")
    return {"ub12": ub12, "rr_covers": rr_cov, "zq_covers": zq_cov, "w_sum": str(w_sum), "elapsed_s": elapsed}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert", type=Path, default=Path(__file__).resolve().parent.parent / "c10b_ub" / "c10b_ub_cert.json")
    ap.add_argument("--quiet", action="store_true")
    args = ap.parse_args()
    try:
        verify_c10b(args.cert, quiet=args.quiet)
    except Ref16Error as exc:
        print(f"REF16_REJECT: {exc}", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
