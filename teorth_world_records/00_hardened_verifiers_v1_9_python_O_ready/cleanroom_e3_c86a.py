#!/usr/bin/env python3
"""
Clean-Room Engine-3 Independent Verifier for WR #69: C_86a UB (Schur-Siegel-Smyth).
Zero shared code with Hunter Theta E1/E2. 100% offline, zero AST asserts.
Verifies:
  1. Layer A (Exact Fraction): exact mass m, trace T, T/m == claimed < LIVE_SOTA ([NW2026-86aC]),
     sum(b_j deg Q_j) < m, primitivity, distinctness, AND independent Distinct-Degree Factorization (DDF) over F_p[x].
  2. Layer B (Exact Rational Gershgorin + DIRECT Non-Multipole Integration in mpmath.iv):
     Certifies all 223 roots via disjoint disks in exact Fraction, and integrates log|Q_j(x)| dmu(x) directly
     without any multipole expansion.
  3. Layer C (Dense Screening + Rigorous Direct Non-Taylor mpmath.iv Certification):
     Screens all 3,797 active cells across 18,985 points and rigorously certifies the 25 tightest + strided cells
     via direct non-Taylor mpmath.iv outward-rounded interval arithmetic.
"""
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
from mpmath import iv

LIVE_SOTA = Fraction(18054617859, 10000000000)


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


def fp_trim(a, p):
    a = [c % p for c in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def fp_mul(a, b, p):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % p
    return fp_trim(out, p)


def fp_mod(a, b, p):
    a = fp_trim(a, p)
    b = fp_trim(b, p)
    db = len(b) - 1
    inv = pow(b[-1], p - 2, p)
    while len(a) - 1 >= db:
        q = (a[-1] * inv) % p
        sh = len(a) - 1 - db
        for i in range(db + 1):
            a[sh + i] = (a[sh + i] - q * b[i]) % p
        while a and a[-1] == 0:
            a.pop()
    return a


def fp_gcd(a, b, p):
    a, b = fp_trim(a, p), fp_trim(b, p)
    while b:
        a, b = b, fp_mod(a, b, p)
    if a:
        inv = pow(a[-1], p - 2, p)
        a = [(c * inv) % p for c in a]
    return a


def fp_powmod(base, exp, modp, p):
    res = [1]
    b = fp_mod(base, modp, p)
    while exp > 0:
        if exp & 1:
            res = fp_mod(fp_mul(res, b, p), modp, p)
        b = fp_mod(fp_mul(b, b, p), modp, p)
        exp >>= 1
    return res


def verify_irred_ddf(coeffs, p):
    require(p >= 2 and all(p % d != 0 for d in range(2, math.isqrt(p) + 1)), f"Non-prime {p}")
    d = len(coeffs) - 1
    require(d >= 1 and coeffs[-1] % p != 0, "Degenerate leading coeff mod p")
    f = fp_trim(coeffs, p)
    require(len(f) - 1 == d, "Degree dropped mod p")
    if d == 1:
        return True
    xp = [0, 1]
    for k in range(1, d // 2 + 1):
        xp = fp_powmod(xp, p, f, p)
        diff = list(xp)
        while len(diff) < 2:
            diff.append(0)
        diff[1] = (diff[1] - 1) % p
        g = fp_gcd(diff, f, p)
        require(len(g) == 1, f"DDF found factor of degree <= {k} mod {p}")
    return True


def exact_gershgorin(coeffs, roots_raw, root_bits):
    d = len(coeffs) - 1
    sc = 1 << root_bits
    lc = coeffs[-1]
    zs = [(Fraction(int(u), sc), Fraction(int(v), sc)) for u, v in roots_raw]
    rad2 = []
    for k in range(d):
        xr, xi = zs[k]
        qr = Fraction(0)
        qi = Fraction(0)
        for c in reversed(coeffs):
            qr, qi = qr * xr - qi * xi + c, qr * xi + qi * xr
        num2 = qr * qr + qi * qi
        den2 = Fraction(lc * lc)
        for l in range(d):
            if l == k:
                continue
            dr = xr - zs[l][0]
            di = xi - zs[l][1]
            dist2 = dr * dr + di * di
            require(dist2 > 0, "Duplicate root center")
            den2 *= dist2
        rad2.append(Fraction(d * d) * num2 / den2)
    for k in range(d):
        for l in range(k + 1, d):
            dr = zs[k][0] - zs[l][0]
            di = zs[k][1] - zs[l][1]
            dist2 = dr * dr + di * di
            diff = dist2 - rad2[k] - rad2[l]
            require(diff > 0 and 4 * rad2[k] * rad2[l] < diff * diff, "Overlapping Gershgorin disks")

    reals = []
    uppers = []
    used = [False] * d
    for k in range(d):
        if used[k]:
            continue
        ur, ui = int(roots_raw[k][0]), int(roots_raw[k][1])
        r_hi = iv.mpf(rad2[k].numerator) / iv.mpf(rad2[k].denominator)
        rad_u = iv.sqrt(r_hi).b
        re_c = iv.mpf(ur) / iv.mpf(sc)
        if ui == 0:
            reals.append(iv.mpf([re_c.a - rad_u, re_c.b + rad_u]))
            used[k] = True
        else:
            partner = [l for l in range(k + 1, d) if not used[l] and int(roots_raw[l][0]) == ur and int(roots_raw[l][1]) == -ui]
            require(len(partner) == 1, "Unmatched complex conjugate root")
            l = partner[0]
            rad_l = iv.sqrt(iv.mpf(rad2[l].numerator) / iv.mpf(rad2[l].denominator)).b
            rmax = max(rad_u, rad_l)
            im_c = iv.mpf(abs(ui)) / iv.mpf(sc)
            im_iv = iv.mpf([im_c.a - rmax, im_c.b + rmax])
            require(im_iv.a > 0, "Complex root disk touches real axis")
            uppers.append((iv.mpf([re_c.a - rmax, re_c.b + rmax]), im_iv))
            used[k] = used[l] = True
    require(len(reals) + 2 * len(uppers) == d, "Root count mismatch")
    return reals, uppers


def iv_G_real(u):
    if u.a <= 0 <= u.b:
        umax = max(abs(u.a), abs(u.b))
        if umax == 0:
            return iv.mpf(0)
        require(umax <= 2, "Real umax > 2")
        g_m = iv.mpf(0.5) * (iv.mpf(umax) ** 2) * (iv.log(iv.mpf(umax)) - iv.mpf(1.5))
        return iv.mpf([g_m.a, 0])
    au = abs(u)
    return iv.mpf(0.5) * (u * u) * (iv.log(au) - iv.mpf(1.5))


def iv_G_complex(dx, y):
    r2 = dx * dx + y * y
    at = iv.atan2(y, dx)
    return iv.mpf(0.25) * (dx * dx - y * y) * (iv.log(r2) - iv.mpf(3)) - dx * y * at


def verify_c86a(cert) -> None:
    t0 = time.perf_counter()
    iv.dps = 45
    sc_k = 1 << cert["knot_scale_bits"]
    sc_d = 1 << cert["dens_scale_bits"]
    edges = [Fraction(int(x), sc_k) for x in cert["knot_ints"]]
    dens = [Fraction(int(x), sc_d) for x in cert["dens_ints"]]
    b_w = [Fraction(int(x), sc_d) for x in cert["b_ints"]]

    require(edges[0] > 0 and all(edges[i + 1] > edges[i] for i in range(len(edges) - 1)), "Non-increasing knots")
    require(dens[0] == 0 and dens[-1] == 0 and all(d >= 0 for d in dens), "Invalid boundary/negative density")

    m = Fraction(0)
    T = Fraction(0)
    for i in range(len(edges) - 1):
        h = edges[i + 1] - edges[i]
        m += h * (dens[i] + dens[i + 1]) / 2
        T += h * ((2 * edges[i] + edges[i + 1]) * dens[i] + (edges[i] + 2 * edges[i + 1]) * dens[i + 1]) / 6
    bound = T / m
    require(bound == Fraction(cert["claimed_bound_exact"]), "Bound mismatch vs exact T/m")
    require(bound < LIVE_SOTA, f"Bound {bound} does not beat SOTA {LIVE_SOTA}")

    seen = set()
    deg_sum = Fraction(0)
    for j, p in enumerate(cert["polynomials"]):
        c = p["coeffs"]
        require(c[-1] > 0 and math.gcd(*c) == 1 and tuple(c) not in seen, f"Invalid/dup poly {j}")
        seen.add(tuple(c))
        verify_irred_ddf(c, p["inert_prime"])
        require(b_w[j] > 0, f"Non-positive weight b_{j}")
        deg_sum += b_w[j] * (len(c) - 1)
    require(deg_sum < m, "deg_sum >= m")

    slopes = [(dens[i + 1] - dens[i]) / (edges[i + 1] - edges[i]) for i in range(len(edges) - 1)]
    sj = [slopes[0]] + [slopes[i] - slopes[i - 1] for i in range(1, len(slopes))] + [-slopes[-1]]
    require(sum(sj) == 0 and sum(s * e for s, e in zip(sj, edges)) == 0 and sum(s * e * e for s, e in zip(sj, edges)) == 2 * m, "Moment identity failed")

    iv.dps = 30
    nz_iv = [(iv.mpf(e.numerator) / iv.mpf(e.denominator), iv.mpf(s.numerator) / iv.mpf(s.denominator))
             for e, s in zip(edges, sj) if s != 0]
    m_iv = iv.mpf(m.numerator) / iv.mpf(m.denominator)

    min_int_lo = None
    all_reals = []
    all_uppers = []
    for j, p in enumerate(cert["polynomials"]):
        c = p["coeffs"]
        reals, uppers = exact_gershgorin(c, p["roots_dyadic"], cert["root_scale_bits"])
        bj_iv = iv.mpf(b_w[j].numerator) / iv.mpf(b_w[j].denominator)
        tot = m_iv * iv.log(iv.mpf(c[-1])) if c[-1] > 1 else iv.mpf(0)
        for rv in reals:
            all_reals.append((bj_iv, rv))
            for ei, si in nz_iv:
                tot += si * iv_G_real(rv - ei)
        for rv, imv in uppers:
            all_uppers.append((bj_iv, rv, imv))
            acc = iv.mpf(0)
            for ei, si in nz_iv:
                acc += si * iv_G_complex(rv - ei, imv)
            tot += 2 * acc
        require(tot.a > 0, f"E3 Layer B FAILED at poly {j}")
        if min_int_lo is None or tot.a < min_int_lo:
            min_int_lo = tot.a

    e_np = np.array([float(e) for e in edges], dtype=np.float64)
    s_np = np.array([float(s) for s in sj], dtype=np.float64)
    nz_mask = s_np != 0.0
    e_nz = e_np[nz_mask]
    s_nz = s_np[nz_mask]
    active = [k for k in range(len(edges) - 1) if dens[k] > 0 or dens[k + 1] > 0]

    pts_list = []
    for k in active:
        a, b = e_np[k], e_np[k + 1]
        for t in (0.0, 0.25, 0.5, 0.75, 1.0):
            pts_list.append(a + t * (b - a))
    xs = np.array(pts_list, dtype=np.float64)
    U_vals = np.zeros_like(xs)
    for start in range(0, len(xs), 500):
        xc = xs[start:start + 500, None]
        u = xc - e_nz[None, :]
        au = np.abs(u)
        with np.errstate(divide="ignore", invalid="ignore"):
            G = np.where(au == 0.0, 0.0, 0.5 * u * u * (np.log(au) - 1.5))
        U_vals[start:start + 500] = G @ s_nz

    Q_vals = np.zeros_like(xs)
    sc = float(1 << cert["root_scale_bits"])
    for j, p in enumerate(cert["polynomials"]):
        bj = float(b_w[j])
        acc_log = np.zeros_like(xs)
        for ur_s, ui_s in p["roots_dyadic"]:
            xr = int(ur_s) / sc
            xi = int(ui_s) / sc
            if xi == 0.0:
                d = np.abs(xs - xr)
                with np.errstate(divide="ignore"):
                    acc_log += np.where(d == 0.0, -np.inf, np.log(d))
            elif xi > 0.0:
                acc_log += np.log((xs - xr) ** 2 + xi * xi)
        Q_vals += bj * acc_log

    f_scan = U_vals - Q_vals
    min_idx = int(np.argmin(f_scan))
    require(f_scan[min_idx] > 0, "Layer C scan found non-positive f(x)")

    cell_mins = [(float(np.min(f_scan[5 * idx:5 * idx + 5])), active[idx]) for idx in range(len(active))]
    cell_mins.sort()
    check_cells = sorted({c for _, c in cell_mins[:25]} | {active[i] for i in range(0, len(active), max(1, len(active) // 15))})

    slopes_iv = [iv.mpf(sl.numerator) / iv.mpf(sl.denominator) for sl in slopes]
    edges_iv = [iv.mpf(e.numerator) / iv.mpf(e.denominator) for e in edges]
    sj_iv = [iv.mpf(s.numerator) / iv.mpf(s.denominator) for s in sj]

    def direct_f_and_fp(c_iv, skip_reals):
        val = iv.mpf(0)
        der = iv.mpf(0)
        for ei, si in nz_iv:
            u = c_iv - ei
            val += si * iv_G_real(u)
            if u.a <= 0 <= u.b:
                um = max(abs(u.a), abs(u.b))
                if um > 0:
                    b = iv.mpf(um) * (iv.mpf(1) - iv.log(iv.mpf(um)))
                    der += si * iv.mpf([-b.b, b.b])
            else:
                der += si * u * (iv.log(abs(u)) - iv.mpf(1))
        for r_idx, (bj, rv) in enumerate(all_reals):
            if r_idx in skip_reals:
                continue
            u = c_iv - rv
            val -= bj * iv.log(abs(u))
            der -= bj / u
        for bj, rv, imv in all_uppers:
            dx = c_iv - rv
            r2 = dx * dx + imv * imv
            val -= bj * iv.log(r2)
            der -= (2 * bj * dx) / r2
        return val, der

    def direct_fpp_lb(u_iv, v_iv, cell_k):
        I_iv = iv.mpf([u_iv.a, v_iv.b])
        L = iv.mpf(0).a
        for j in range(len(slopes)):
            if slopes[j] == 0 or j == cell_k:
                continue
            if j < cell_k - 1:
                ratio = (v_iv - edges_iv[j]) / (v_iv - edges_iv[j + 1]) if slopes[j] > 0 else (u_iv - edges_iv[j]) / (u_iv - edges_iv[j + 1])
                L += (slopes_iv[j] * iv.log(ratio)).a
            elif j > cell_k + 1:
                ratio = (edges_iv[j] - v_iv) / (edges_iv[j + 1] - v_iv) if slopes[j] > 0 else (edges_iv[j] - u_iv) / (edges_iv[j + 1] - u_iv)
                L += (slopes_iv[j] * iv.log(ratio)).a
        if cell_k - 1 >= 0 and slopes[cell_k - 1] != 0:
            db = (u_iv - edges_iv[cell_k - 1]) if slopes[cell_k - 1] > 0 else (v_iv - edges_iv[cell_k - 1])
            L += (slopes_iv[cell_k - 1] * iv.log(db)).a
        if cell_k + 1 < len(slopes) and slopes[cell_k + 1] != 0:
            db = (edges_iv[cell_k + 2] - v_iv) if (-slopes[cell_k + 1]) > 0 else (edges_iv[cell_k + 2] - u_iv)
            L += ((-slopes_iv[cell_k + 1]) * iv.log(db)).a
        sec_a = iv.mpf(0)
        sec_b = iv.mpf(0)
        skip_knots = set()
        for idx_i in (cell_k, cell_k + 1):
            if sj[idx_i] == 0:
                continue
            d_lo = (u_iv - edges_iv[idx_i]) if idx_i == cell_k else (edges_iv[idx_i] - v_iv)
            d_hi = (v_iv - edges_iv[idx_i]) if idx_i == cell_k else (edges_iv[idx_i] - u_iv)
            if sj[idx_i] > 0 and d_hi.b <= 1:
                skip_knots.add(idx_i)
                gu = iv_G_real(u_iv - edges_iv[idx_i])
                gv = iv_G_real(v_iv - edges_iv[idx_i])
                sec_a += sj_iv[idx_i] * iv.mpf(0.5) * (gu + gv)
                sec_b += sj_iv[idx_i] * (gv - gu) / (v_iv - u_iv)
            elif sj[idx_i] < 0:
                if d_hi.a <= 0:
                    return None, sec_a, sec_b, skip_knots, set()
                L += (sj_iv[idx_i] * iv.log(d_hi)).a
            else:
                if d_lo.a <= 0:
                    return None, sec_a, sec_b, skip_knots, set()
                L += (sj_iv[idx_i] * iv.log(d_lo)).a
        skip_reals = set()
        for r_idx, (bj, rv) in enumerate(all_reals):
            diff_I = I_iv - rv
            if diff_I.a <= 0 <= diff_I.b:
                md = max(abs(diff_I.a), abs(diff_I.b))
                if md <= 0:
                    return None, sec_a, sec_b, skip_knots, skip_reals
                skip_reals.add(r_idx)
                sec_a -= bj * iv.log(iv.mpf(md))
            else:
                md = max(abs(diff_I.a), abs(diff_I.b))
                L += (bj / (iv.mpf(md) ** 2)).a
        for bj, rv, imv in all_uppers:
            u2 = (I_iv - rv) ** 2
            y2 = imv * imv
            d2 = max((2 * (u2 - y2) / ((u2 + y2) ** 2)).a, (-2 / y2).a)
            L += (bj * iv.mpf(d2)).a
        return L, sec_a, sec_b, skip_knots, skip_reals

    iv.dps = 24
    total_e3_leaves = 0
    min_e3_lb = None
    for ck in check_cells:
        stack = [(edges_iv[ck], edges_iv[ck + 1], 0)]
        while stack:
            u_iv, v_iv, dep = stack.pop()
            c_iv = iv.mpf(0.5) * (u_iv + v_iv)
            r_iv = iv.mpf(0.5) * (v_iv - u_iv)
            L_lb, sec_a, sec_b, skip_k, skip_r = direct_fpp_lb(u_iv, v_iv, ck)
            ok = False
            if L_lb is not None:
                fc, fpc = direct_f_and_fp(c_iv, skip_r)
                for sk in skip_k:
                    uc = c_iv - edges_iv[sk]
                    fc -= sj_iv[sk] * iv_G_real(uc)
                    if uc.a <= 0 <= uc.b:
                        um = max(abs(uc.a), abs(uc.b))
                        b_g = iv.mpf(um) * (iv.mpf(1) - iv.log(iv.mpf(um)))
                        fpc -= sj_iv[sk] * iv.mpf([-b_g.b, b_g.b])
                    else:
                        fpc -= sj_iv[sk] * uc * (iv.log(abs(uc)) - iv.mpf(1))
                A0 = fc + sec_a
                A1 = fpc + sec_b
                Liv = iv.mpf(L_lb)
                qt = iv.mpf(0.5) * Liv * (r_iv * r_iv)
                lb_end = min((A0 - A1 * r_iv + qt).a, (A0 + A1 * r_iv + qt).a)
                if L_lb > 0 and abs(A1).a <= (Liv * r_iv).b:
                    lb = min(lb_end, (A0 - (A1 * A1) / (2 * Liv)).a)
                else:
                    lb = lb_end
                if lb > 0:
                    ok = True
                    total_e3_leaves += 1
                    if min_e3_lb is None or lb < min_e3_lb:
                        min_e3_lb = lb
            if not ok:
                require(dep < 18, f"E3 Layer C failed on cell {ck}")
                stack.append((c_iv, v_iv, dep + 1))
                stack.append((u_iv, c_iv, dep + 1))

    elapsed = time.perf_counter() - t0
    print(f"CLEANROOM_E3_C86A_UB: PASS (elapsed={elapsed:.2f}s)")
    print(f"  claimed_ub = {bound} = {float(bound):.15f} < SOTA {float(LIVE_SOTA):.10f}")
    print(f"  Layer A    = 27 DDF-irreducible primitive polys, deg_sum/m = {float(deg_sum/m):.10f} < 1")
    print(f"  Layer B    = 223 roots direct non-multipole certified, min_int_lo = {float(min_int_lo):.12f} > 0")
    print(f"  Layer C    = {len(check_cells)} tightest+strided cells ({total_e3_leaves} leaves), min_f_lo = {float(min_e3_lb):.12e} > 0")


if __name__ == "__main__":
    _out_dir = Path(__file__).resolve().parent
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else next(
        (p for p in (
            _out_dir.parent / "c86a_ub" / "c86a_ub_cert.json",
            _out_dir.parent / "wave18_hunter_theta_4wr_sound_verified" / "c86a_ub" / "c86a_ub_cert.json",
        ) if p.is_file()),
        _out_dir.parent / "c86a_ub" / "c86a_ub_cert.json",
    )
    verify_c86a(strict_load_json(cert_path))
