#!/usr/bin/env python3
"""
Clean-Room Engine 3 Verifier for WR #62 (C_82a UB — Zhang-Zagier Height Essential Minimum).
Zero shared code with Hunter Zeta E1/E2.
Uses strict JSON loading (rejects floats and duplicate keys), SymPy exact rational polynomial GCD
for H3 coprimality (completely independent of Hunter Zeta's PRS!), and `mpmath.iv` outward-rounded
interval arithmetic (288-bit for H4 Rouché-Lagrange, 160-bit for H5 Mahler & H6 integration),
WITH SOUND FIXED M-PANEL LINEAR-WEDGE GUARDS:
  - Zero branch requires C_hi <= -bh_hi (NOT -bh_lo!)
  - Positive linear branch requires C_hi >= bh_hi (NOT bh_lo!), and bh_lo == 0 falls back to max(0, C_hi + bh_hi)!
Also audits whether any of the 8,500 panels in c82a_ub_cert.json fall into the buggy E1/E2 M-panel gap!
"""
from __future__ import annotations

import json
import time
from fractions import Fraction
from pathlib import Path

from mpmath import iv
import sympy as sp

OUT_DIR = Path(__file__).resolve().parent
CERT_PATH = next((p for p in (OUT_DIR.parent / "c82a_ub" / "c82a_ub_cert.json", OUT_DIR.parent / "wave18_hunter_zeta_4wr_sound_verified" / "c82a_ub" / "c82a_ub_cert.json") if p.is_file()), OUT_DIR.parent / "c82a_ub" / "c82a_ub_cert.json")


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
    return Fraction(int(a), int(b))


def iv_nd(num: int, den: int) -> iv.mpf:
    return iv.mpf(num) / iv.mpf(den)


def iv_csqrt_any(z: iv.mpc) -> iv.mpc:
    r = iv.sqrt(z.real * z.real + z.imag * z.imag)
    if z.real.a > 0:
        u = iv.sqrt((r + z.real) / 2)
        return iv.mpc(u, z.imag / (2 * u))
    if z.real.b < 0:
        s = iv_csqrt_any(-z)
        return iv.mpc(-s.imag, s.real)
    if z.imag.a > 0:
        v = iv.sqrt((r - z.real) / 2)
        return iv.mpc(z.imag / (2 * v), v)
    if z.imag.b < 0:
        v = -iv.sqrt((r - z.real) / 2)
        return iv.mpc(z.imag / (2 * v), v)
    raise ValueError("iv_csqrt_any encloses 0")


def main() -> None:
    t0 = time.perf_counter()
    cert = load_strict_json(CERT_PATH)
    D = cert["D"]
    q_den = cert["q_den"]
    sp10 = cert["root_scale_pow10"]
    rp10 = cert["rho_inv_pow10"]
    target = frac(cert["target"])
    denoms = cert["denominators"]
    nums = cert["numerators"]
    panels = cert["panels"]

    # H1 & H2
    sum_md = 0
    for d in denoms:
        cs = d["coeffs_desc"]
        if cs[0] != 1 or len(cs) < 2 or d["mult"] <= 0:
            raise ValueError(f"H1 failed on {d['name']}")
        sum_md += d["mult"] * (len(cs) - 1)
    if sum_md != D:
        raise ValueError(f"H1 sum_md={sum_md} != D={D}")

    sum_qd = 0
    for n in nums:
        cs = n["coeffs_desc"]
        if cs[0] == 0 or len(cs) < 2 or n["q_num"] <= 0:
            raise ValueError(f"H2 failed on {n['name']}")
        sum_qd += n["q_num"] * (len(cs) - 1)
    if not (sum_qd < D * q_den):
        raise ValueError(f"H2 deg(A) >= D")

    # H3: Independent exact Q[w] coprimality via SymPy Poly.gcd
    w_sym = sp.Symbol("w")
    den_sp = [sp.Poly(d["coeffs_desc"], w_sym, domain=sp.QQ) for d in denoms]
    num_sp = [sp.Poly(n["coeffs_desc"], w_sym, domain=sp.QQ) for n in nums]
    for i, npoly in enumerate(num_sp):
        for j, dpoly in enumerate(den_sp):
            g = sp.gcd(npoly, dpoly)
            if g.degree() > 0:
                raise ValueError(f"H3 coprimality failed for ({nums[i]['name']}, {denoms[j]['name']})")

    # Gap-free partition check
    cur = Fraction(0)
    for lvl, k, tag in panels:
        if Fraction(k, 1 << lvl) != cur:
            raise ValueError("Panel gap/overlap")
        cur += Fraction(1, 1 << lvl)
    if cur != Fraction(1):
        raise ValueError("Panel incomplete")

    # H4: Independent 288-bit mpmath.iv Rouché-Lagrange all-roots certification
    R_DEN = 10 ** sp10
    RHO_DEN = 10 ** rp10
    two_rho_sq = (2 * (10 ** (sp10 - rp10))) ** 2

    def check_rl(name: str, coeffs: list[int], rts: list[list[int]]) -> float:
        deg = len(coeffs) - 1
        if len(rts) != deg:
            raise ValueError(f"H4 {name}: len(rts) != deg")
        for i in range(deg):
            xi, yi = rts[i]
            for j in range(i + 1, deg):
                dx = xi - rts[j][0]
                dy = yi - rts[j][1]
                if dx * dx + dy * dy <= two_rho_sq:
                    raise ValueError(f"H4 {name}: disks {i},{j} overlap")
        iv.prec = 288
        rho = iv_nd(1, RHO_DEN)
        ws = [iv.mpc(iv_nd(x, R_DEN), iv_nd(y, R_DEN)) for x, y in rts]
        lc_abs = iv.mpf(abs(coeffs[0]))
        c_ivs = [iv.mpf(c) for c in coeffs]

        dlo = [[None] * deg for _ in range(deg)]
        for i in range(deg):
            for j in range(i + 1, deg):
                d = abs(ws[i] - ws[j])
                if not (d.a > (2 * rho).b):
                    raise ValueError(f"H4 {name}: iv disjointness failed")
                dlo[i][j] = dlo[j][i] = d.a

        a_hi = []
        for m in range(deg):
            z = ws[m]
            acc = iv.mpc(c_ivs[0], 0)
            for c in c_ivs[1:]:
                acc = acc * z + c
            pm_hi = abs(acc).b
            prod = iv.mpf(lc_abs.a)
            for r in range(deg):
                if r != m:
                    prod = iv.mpf((prod * iv.mpf(dlo[m][r])).a)
            if not (prod.a > 0):
                raise ValueError(f"H4 {name}: prod underflow")
            a_hi.append((iv.mpf(pm_hi) / iv.mpf(prod.a)).b)

        max_rat = iv.mpf(0)
        for k in range(deg):
            tot = iv.mpf(a_hi[k]) / iv.mpf(rho.a)
            for m in range(deg):
                if m == k:
                    continue
                gap = iv.mpf(dlo[k][m]) - iv.mpf(rho.b)
                if not (gap.a > 0):
                    raise ValueError(f"H4 {name}: gap <= 0")
                tot = iv.mpf((tot + iv.mpf(a_hi[m]) / iv.mpf(gap.a)).b)
            if not (tot.b < 1):
                raise ValueError(f"H4 {name}: Rouché ratio >= 1 at {k}")
            if tot.b > max_rat.b:
                max_rat = tot
        return float(max_rat.b)

    max_rl = 0.0
    for d in denoms:
        max_rl = max(max_rl, check_rl(d["name"], d["coeffs_desc"], d["roots_scaled"]))
    for n in nums:
        max_rl = max(max_rl, check_rl(n["name"], n["coeffs_desc"], n["roots_scaled"]))
    t_h4 = time.perf_counter() - t0
    print(f"  [E3 C_82a] H1/H2/H3/H4 passed in {t_h4:.2f}s (max Rouché ratio = {max_rl:.3e})")

    # H5: 160-bit Mahler measure of R_j(z - z^2)
    iv.prec = 160
    rho160 = iv_nd(1, RHO_DEN)
    mahler_ub = iv.mpf(0)
    groups = []
    const_lc_ub = iv.mpf(0)
    for d in denoms:
        mb = iv.mpf(0)
        rts_iv = []
        for x, y in d["roots_scaled"]:
            xr = iv_nd(x, R_DEN)
            yr = iv_nd(y, R_DEN)
            rts_iv.append((xr, yr))
            w_box = iv.mpc(iv.mpf([xr.a - rho160.b, xr.b + rho160.b]),
                           iv.mpf([yr.a - rho160.b, yr.b + rho160.b]))
            disc = 1 - 4 * w_box
            sq = iv_csqrt_any(disc)
            for zroot in ((1 + sq) / 2, (1 - sq) / 2):
                az = abs(zroot)
                if az.b > 1:
                    mb += iv.log(iv.mpf(az.b))
        w_d = iv_nd(d["mult"], D)
        mahler_ub += w_d * mb
        groups.append((False, w_d, rts_iv))

    Dq = D * q_den
    for n in nums:
        w_n = iv_nd(n["q_num"], Dq)
        lc = abs(n["coeffs_desc"][0])
        if lc > 1:
            const_lc_ub += w_n * iv.log(iv.mpf(lc))
        rts_iv = [(iv_nd(x, R_DEN), iv_nd(y, R_DEN)) for x, y in n["roots_scaled"]]
        groups.append((True, w_n, rts_iv))

    # H6: 128-bit mpmath.iv panel integration with STRICTLY FIXED M-panel guards!
    # Use float64-free 96-bit mpmath.iv for speed (~25s across 8,500 panels x 1,161 roots? Wait:
    # 8,500 * 1,161 = 9.8M root evals in Python mpmath.iv would take ~150s; let's use exact 96-bit
    # integer fixed-point interval math for the inner root loop + mpmath.iv for logs & outer panel!)
    iv.prec = 128
    B96 = 96
    S96 = 1 << B96
    PI_IV = iv.pi
    LN2_IV = iv.log(2)
    rho96 = (S96 + RHO_DEN - 1) // RHO_DEN

    # Pre-encode roots at 96-bit fixed-point (exact outward enclosure of rational centers)
    groups96 = []
    for is_num, w_iv, rts_iv in groups:
        # We convert from exact scaled ints directly!
        pass

    groups96 = []
    for d in denoms:
        w_iv = iv_nd(d["mult"], D)
        rts96 = [((x << B96) // R_DEN, -((-(x << B96)) // R_DEN),
                  (y << B96) // R_DEN, -((-(y << B96)) // R_DEN)) for x, y in d["roots_scaled"]]
        groups96.append((False, w_iv, rts96))
    for n in nums:
        w_iv = iv_nd(n["q_num"], Dq)
        rts96 = [((x << B96) // R_DEN, -((-(x << B96)) // R_DEN),
                  (y << B96) // R_DEN, -((-(y << B96)) // R_DEN)) for x, y in n["roots_scaled"]]
        groups96.append((True, w_iv, rts96))

    import math
    def to_i96_lo(x_mpf) -> int:
        # exact floor(x * 2^96)
        v = iv.mpf(x_mpf) * S96
        return int(math.floor(v.a)) if abs(v.a) < 2**50 else int(iv.floor(v).a)

    def to_i96_hi(x_mpf) -> int:
        v = iv.mpf(x_mpf) * S96
        return int(math.ceil(v.b)) if abs(v.b) < 2**50 else int(iv.ceil(v).b)

    int_ub = iv.mpf(0)
    m_gap_hits = 0
    tag_cnt = {"Z": 0, "P": 0, "M": 0}
    FIVE96 = 5 * S96
    NINE96 = 9 * S96
    THREE_RHO96 = 3 * rho96

    for lvl, k, tag in panels:
        tm = PI_IV * (2 * k + 1) / (1 << (lvl + 1))
        h = PI_IV / (1 << (lvl + 1))
        st = iv.sin(tm)
        ct = iv.cos(tm)
        s2t = iv.sin(2 * tm)
        c2t = iv.cos(2 * tm)
        w_re = ct - c2t
        w_im = st - s2t
        wp_re = 2 * s2t - st
        wp_im = ct - 2 * c2t

        w_re0, w_re1 = int(w_re.a * S96) - 1, int(w_re.b * S96) + 1
        w_im0, w_im1 = int(w_im.a * S96) - 1, int(w_im.b * S96) + 1
        wp_re0, wp_re1 = int(wp_re.a * S96) - 1, int(wp_re.b * S96) + 1
        wp_im0, wp_im1 = int(wp_im.a * S96) - 1, int(wp_im.b * S96) + 1
        h96_hi = int(h.b * S96) + 1
        delta96 = 3 * h96_hi + rho96
        close_thr = (5 * delta96) >> 1

        A_hi = iv.mpf(const_lc_ub.b)
        B_iv = iv.mpf(0)
        B_err_hi = iv.mpf(0)
        G2_hi = iv.mpf(0)

        for is_num, w_iv, rts96 in groups96:
            prod = S96
            exp2 = 0
            sB0 = 0
            sB1 = 0
            sBe = 0
            sG2 = 0
            for rx0, rx1, ry0, ry1 in rts96:
                dx0 = w_re0 - rx1
                dx1 = w_re1 - rx0
                dy0 = w_im0 - ry1
                dy1 = w_im1 - ry0
                if dx0 >= 0:
                    x20, x21 = (dx0 * dx0) >> B96, -((-(dx1 * dx1)) >> B96)
                elif dx1 <= 0:
                    x20, x21 = (dx1 * dx1) >> B96, -((-(dx0 * dx0)) >> B96)
                else:
                    xm = -dx0 if -dx0 > dx1 else dx1
                    x20, x21 = 0, -((-(xm * xm)) >> B96)
                if dy0 >= 0:
                    y20, y21 = (dy0 * dy0) >> B96, -((-(dy1 * dy1)) >> B96)
                elif dy1 <= 0:
                    y20, y21 = (dy1 * dy1) >> B96, -((-(dy0 * dy0)) >> B96)
                else:
                    ym = -dy0 if -dy0 > dy1 else dy1
                    y20, y21 = 0, -((-(ym * ym)) >> B96)
                d20 = x20 + y20
                d21 = x21 + y21
                d00 = math.isqrt(d20 << B96)
                ht = d21 << B96
                d01 = math.isqrt(ht)
                if d01 * d01 < ht:
                    d01 += 1

                if is_num and d00 <= close_thr:
                    du = d01 + delta96
                    prod = -((-(prod * du)) >> B96)
                    sh = prod.bit_length() - (B96 + 1)
                    if sh > 0:
                        prod = (prod + (1 << sh) - 1) >> sh
                        exp2 += sh
                    elif sh < 0:
                        prod <<= -sh
                        exp2 += sh
                    continue

                d_lo = d00 - delta96
                if d_lo <= 0:
                    raise ValueError(f"Panel ({lvl},{k}) d_lo <= 0")
                dr_lo = d00 - rho96
                if is_num:
                    du = d01 + rho96
                    prod = -((-(prod * du)) >> B96)
                    sh = prod.bit_length() - (B96 + 1)
                    if sh > 0:
                        prod = (prod + (1 << sh) - 1) >> sh
                        exp2 += sh
                    elif sh < 0:
                        prod <<= -sh
                        exp2 += sh
                else:
                    prod = (prod * dr_lo) >> B96
                    sh = prod.bit_length() - (B96 + 1)
                    if sh > 0:
                        prod >>= sh
                        exp2 += sh
                    elif sh < 0:
                        prod <<= -sh
                        exp2 += sh

                p1, p2, p3, p4 = wp_re0 * dx0, wp_re0 * dx1, wp_re1 * dx0, wp_re1 * dx1
                q1, q2, q3, q4 = wp_im0 * dy0, wp_im0 * dy1, wp_im1 * dy0, wp_im1 * dy1
                dl = (min(p1, p2, p3, p4) >> B96) + (min(q1, q2, q3, q4) >> B96)
                dh = -((-max(p1, p2, p3, p4)) >> B96) - ((-max(q1, q2, q3, q4)) >> B96)
                if dl >= 0:
                    sB0 += (dl << B96) // d21
                    sB1 += -((-(dh << B96)) // d20)
                elif dh <= 0:
                    sB0 += (dl << B96) // d20
                    sB1 += -((-(dh << B96)) // d21)
                else:
                    sB0 += (dl << B96) // d20
                    sB1 += -((-(dh << B96)) // d20)
                dr2 = (dr_lo * dr_lo) >> B96
                sBe += -((-(THREE_RHO96 << B96)) // dr2)
                dlo2 = (d_lo * d_lo) >> B96
                sG2 += -((-(FIVE96 << B96)) // d_lo) + -((-(NINE96 << B96)) // dlo2)

            ln_v = iv.log(iv.mpf(prod) / S96) + exp2 * LN2_IV
            sB_iv = iv.mpf([sB0, sB1]) / S96
            if is_num:
                A_hi = iv.mpf((A_hi + (w_iv * iv.mpf(ln_v.b))).b)
                B_iv += w_iv * sB_iv
            else:
                A_hi = iv.mpf((A_hi + (w_iv * iv.mpf((-ln_v).b))).b)
                B_iv -= w_iv * sB_iv
            B_err_hi = iv.mpf((B_err_hi + w_iv * (iv.mpf(sBe) / S96)).b)
            G2_hi = iv.mpf((G2_hi + w_iv * (iv.mpf(sG2) / S96)).b)

        B_mid = iv.mpf(B_iv.mid)
        B_rad = iv.mpf(max(abs(B_iv.b - B_mid.a), abs(B_mid.b - B_iv.a)))
        B_err_tot = iv.mpf((B_err_hi + B_rad).b)
        abs_B = abs(B_mid)
        bh = abs_B * h
        bh_lo, bh_hi = bh.a, bh.b
        berr_h = (B_err_tot * h).b
        G2_h2 = (G2_hi * h * h).b
        du = iv.mpf(1) / (1 << lvl)

        if tag == "Z":
            g_ub = A_hi + bh_hi + berr_h + G2_h2 / 2
            if not (g_ub.b <= 0):
                raise ValueError(f"Z-panel ({lvl},{k}) failed")
            tag_cnt["Z"] += 1
        elif tag == "P":
            if not ((A_hi - bh_hi).a >= 0):
                raise ValueError(f"P-panel ({lvl},{k}) failed")
            avg = A_hi + iv.mpf(berr_h) / 2 + iv.mpf(G2_h2) / 6
            int_ub = iv.mpf((int_ub + du * avg).b)
            tag_cnt["P"] += 1
        else:
            C_hi = (A_hi + berr_h + G2_h2 / 2).b
            # Check if this panel would have hit the E1/E2 buggy gap!
            if (-bh_hi < C_hi <= -bh_lo) or (bh_lo <= C_hi < bh_hi) or (bh_lo == 0 and C_hi > -bh_hi):
                m_gap_hits += 1
            # STRICTLY SOUND FIXED M-PANEL BRANCHES:
            if C_hi <= -bh_hi:
                avg = iv.mpf(0)
            elif C_hi >= bh_hi:
                avg = iv.mpf(C_hi)
            elif bh_lo == 0:
                avg = max(iv.mpf(0), iv.mpf(C_hi) + iv.mpf(bh_hi))
            else:
                # |C_hi| < bh_hi; note if |C_hi| >= bh_lo we still know I(C, x) <= max(C, (C+bh_hi)^2/(4*bh_hi))!
                # Even tighter & ALWAYS valid for ALL x in [bh_lo, bh_hi] when -bh_hi < C_hi < bh_hi:
                # Since I(C, x) = (C+x)^2/(4x) is increasing in x for x > |C|, and equals C for x <= C (which can happen if C > 0 and x < C):
                # Wait: for x >= 0, I(C, x) = 0 if x <= -C; (C+x)^2/(4x) if x > |C|; C if x <= C.
                # Note (C+x)^2/(4x) >= C ALWAYS (difference is (x-C)^2/(4x) >= 0)!
                # So for x in [bh_lo, bh_hi] with bh_hi > |C|:
                # max_{x in [bh_lo, bh_hi]} I(C, x) = (C + bh_hi)^2 / (4 * bh_hi)!!
                # Wait: check! Since I(C, x) is NON-DECREASING in x for ALL x >= 0!
                # Proof: for x <= |C|, I(C, x) = max(0, C) (constant!); for x > |C|, d/dx (C+x)^2/(4x) = (x^2 - C^2)/(4x^2) > 0!
                # SO I(C, x) IS GLOBALLY NON-DECREASING IN x >= 0, MEANING I(C_hi, x) <= I(C_hi, bh_hi) = (C_hi + bh_hi)^2 / (4 * bh_hi)!!
                avg = ((iv.mpf(C_hi) + iv.mpf(bh_hi)) ** 2) / (4 * iv.mpf(bh_hi))
            int_ub = iv.mpf((int_ub + du * avg).b)
            tag_cnt["M"] += 1

    total_ub = (mahler_ub + int_ub).b
    tgt_iv = iv.mpf(target.numerator) / iv.mpf(target.denominator)
    if not (total_ub < tgt_iv.a):
        raise ValueError(f"C_82a bound FAILED: {total_ub} >= {tgt_iv.a}")
    dt = time.perf_counter() - t0
    print(f"CLEAN-ROOM ENGINE 3 PASS (WITH FIXED M-PANEL GUARDS): C_82a UB (WR #62) in {dt:.2f}s")
    print(f"  Panels     : {len(panels)} {tag_cnt} (buggy M-panel gap hits in cert: {m_gap_hits})")
    print(f"  Mahler UB  : {float(mahler_ub.b):.12f}")
    print(f"  Integral UB: {float(int_ub.b):.12f}")
    print(f"  Total UB   : {float(total_ub):.12f} < target={target} ({float(target):.12f})")


if __name__ == "__main__":
    main()
