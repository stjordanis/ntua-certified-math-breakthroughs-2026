#!/usr/bin/env python3
"""Referee #16 Clean-Room Zero-Shared-Code Engine-3 Verifier for C_98a LB (WR #57).

Independent mathematical replay from first principles using:
  - PINNED authentic upstream SHA-256 hashes (Kawane v96 + Alswek123 reconstructed) AND
    PINNED authentic upstream early/tail angular transcripts hardcoded inside the verifier!
    (Closes Hunter Epsilon E1/E2 self-hashing / unpinned-transcript vulnerabilities.)
  - Exact fractions.Fraction for rational parameters, line capacities, mass, strip inequalities.
  - Independent mpmath.iv (dps=100) outward-rounded log evaluation for integral_{l}^{r} (a + b/m)^2 dm
    (NO atanh series copied from Hunter Epsilon or Prellberg!).
  - Independent verification of Machin pi_lower < iv.pi.a directly via mpmath.iv.pi.
"""
import argparse
import hashlib
import json
import os
import sys
import time
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from math import gcd
from pathlib import Path
from mpmath import iv

iv.dps = 100

# PINNED AUTHENTIC UPSTREAM ARTIFACT HASHES & TRANSCRIPTS ([Als2026], [Kaw2026-98a], [Pre2026c])
PINNED_KAWANE_V96_SHA256 = "f1a6d53554df77e30b2fc91056174dcd0058b105259b0fb18fa77b19f2109a8c"
PINNED_ALSWEK_RECON_SHA256 = "ef71152a939fad489ba86d605464966d45562c4fd32259003a35aa72ca5f962f"
PINNED_EARLY_TRANSCRIPT = [
    [2560, 8422049967282687],
    [5120, 16844099800291015],
    [10240, 33688198666096682],
    [16384, 53901104058291237],
    [16384, 53901094566748863],
    [16384, 53881984410588252],
]
PINNED_TAIL_TRANSCRIPT = [
    [2560, 8422049506752382],
    [5120, 16844099228711172],
    [10240, 33688197573709737],
    [16384, 53900938126127996],
    [16384, 53872652149808660],
]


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


def iv_rat(q: Fraction):
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)


def signed_corners(rects):
    acc = defaultdict(int)
    for x0, y0, x1, y1, hval in rects:
        if hval == 0:
            continue
        acc[(x0, y0)] -= hval
        acc[(x0, y1)] += hval
        acc[(x1, y0)] += hval
        acc[(x1, y1)] -= hval
    return [(x, y, c) for (x, y), c in acc.items() if c != 0]


def eval_chart_iv(corners, pt, ctr):
    px, py = pt
    cx, cy = ctr
    events = defaultdict(lambda: [0, 0])
    a = 0
    b = 0
    for x, y, c in corners:
        # Convex majorant: positive corners keep exact hinge at pt; negative corners fix active branch at ctr
        sx, sy = (px, py) if c > 0 else (cx, cy)
        dx = x - sx
        dy = sy - y
        check(dy != 0, "horizontal grid collision dy == 0")
        da = c * (x - px)
        db = c * (py - y)
        if dy > 0:
            a += da
            b += db
        if dy * (dx + dy) < 0:
            m = Fraction(-dy, dx)
            sgn = 1 if dx > 0 else -1
            events[m][0] += sgn * da
            events[m][1] += sgn * db
    check(b == 0, "nonzero b at m = 0+")
    # Accumulate exact rational a^2*(r-l) + b^2*(1/l - 1/r) and outward mpmath.iv (dps=100) 2*a*b*log(r/l)
    left = Fraction(0)
    rat_tot = iv.mpf(0)
    log_tot = iv.mpf(0)
    sorted_ev = sorted(events.items())
    sorted_ev.append((Fraction(1), (0, 0)))
    for right, (da, db) in sorted_ev:
        p, q = left.numerator, left.denominator
        r, s = right.numerator, right.denominator
        w = r * q - p * s
        check(w > 0, "non-increasing slope interval")
        if a != 0:
            rat_tot = rat_tot + iv.mpf(a * a * w) / iv.mpf(q * s)
        if b != 0:
            check(p > 0, "pole at m=0 with nonzero b")
            rat_tot = rat_tot + iv.mpf(b * b * w) / iv.mpf(p * r)
            if a != 0:
                log_tot = log_tot + iv.mpf(2 * a * b) * iv.log(iv.mpf(r * q) / iv.mpf(p * s))
        a += da
        b += db
        left = right
    return rat_tot + log_tot


_G_TABLES = None
_G_ND = None
_G_SCALE = None


def _worker_init(tables, nd, den2, pi_lo_q):
    global _G_TABLES, _G_ND, _G_SCALE
    iv.dps = 100
    _G_TABLES = tables
    _G_ND = nd
    _G_SCALE = iv.mpf(3) / (iv.mpf(den2) * iv_rat(pi_lo_q * pi_lo_q))


def _four_charts(p, nd):
    x, y = p
    return ((x, y), (y, x), (x, nd - y), (y, nd - x))


def _p2_strip_job(args):
    iv.dps = 100
    x_base, a2, b2, d_mul, c91, b_lim_int = args
    lim_iv = iv_rat(Fraction(b_lim_int, 10 ** 6))
    step = 2 * d_mul
    half = d_mul
    n_boxes = 0
    for y_base in range(a2, b2, 2):
        ctr = (c91 + d_mul * x_base + half, c91 + d_mul * y_base + half)
        for ix in (0, step):
            for iy in (0, step):
                pt = (c91 + d_mul * x_base + ix, c91 + d_mul * y_base + iy)
                tot = iv.mpf(0)
                for tbl, q_pt, q_ctr in zip(_G_TABLES, _four_charts(pt, _G_ND), _four_charts(ctr, _G_ND)):
                    tot = tot + eval_chart_iv(tbl, q_pt, q_ctr)
                if not ((tot * _G_SCALE).b <= lim_iv.a):
                    return (False, n_boxes)
        n_boxes += 1
    return (True, n_boxes)


def _p1_strip_job(args):
    iv.dps = 100
    u_base, v_slices, d_mul, c91, b_lim_int = args
    lim_iv = iv_rat(Fraction(b_lim_int, 10 ** 6))
    u_sc = d_mul * u_base
    du = 2 * d_mul
    uc = u_sc + d_mul
    n_boxes = 0
    for vL, vR in v_slices:
        vL_sc = d_mul * vL
        vR_sc = d_mul * vR
        vc = (vL_sc + vR_sc) // 2
        ctr = (c91 - uc - vc, c91 - uc + vc)
        for uu in (u_sc, u_sc + du):
            for vv in (vL_sc, vR_sc):
                pt = (c91 - uu - vv, c91 - uu + vv)
                tot = iv.mpf(0)
                for tbl, q_pt, q_ctr in zip(_G_TABLES, _four_charts(pt, _G_ND), _four_charts(ctr, _G_ND)):
                    tot = tot + eval_chart_iv(tbl, q_pt, q_ctr)
                if not ((tot * _G_SCALE).b <= lim_iv.a):
                    return (False, n_boxes)
        n_boxes += 1
    return (True, n_boxes)


def verify_c98a(cert_path: Path, use_pool: bool = True, quiet: bool = False):
    t0 = time.monotonic()
    cert = load_strict_json(cert_path)
    check(isinstance(cert, dict), "cert must be JSON object")
    check(cert.get("constant_id") == "C_98a" and cert.get("direction") == "LB", "bad header")

    gp = cert.get("grid_params")
    check(isinstance(gp, dict), "missing grid_params")
    N, D_base, D_mul, U = gp.get("N"), gp.get("D_base"), gp.get("D_mul"), gp.get("U")
    check((N, D_base, D_mul, U) == (96, 256, 2, 100000), "unexpected grid_params")
    D = D_base * D_mul
    ND = N * D

    lam = rat_pair(cert.get("lam"), "lam")
    pi_lo = rat_pair(cert.get("pi_lower"), "pi_lower")
    check(lam > 1, "lam <= 1")
    check(iv_rat(pi_lo).b < iv.pi.a, "pi_lower is not a strict lower bound for pi")

    claimed = rat_pair(cert.get("claimed_bound"), "claimed_bound")
    prior = rat_pair(cert.get("prior_live_wr", {}).get("bound"), "prior_live_wr.bound")
    exact_mass = rat_pair(cert.get("exact_mass"), "exact_mass")
    check(claimed > prior, "claimed_bound does not strictly beat prior_live_wr")

    # 1. Authenticate tables against HARDCODED PINNED upstream SHA-256 hashes & transcripts!
    h = cert.get("table_h")
    t = cert.get("table_t")
    check(isinstance(h, list) and len(h) == N and all(isinstance(r, list) and len(r) == N for r in h), "bad table_h shape")
    check(isinstance(t, list) and len(t) == N + 1 and all(isinstance(r, list) and len(r) == N + 1 for r in t), "bad table_t shape")
    for row in h:
        check(all(type(x) is int for x in row), "non-int in table_h")
    for row in t:
        check(all(type(x) is int for x in row), "non-int in table_t")

    raw_bytes = ("\n".join([str(N)] + [" ".join(str(x) for x in r) for r in h + t]) + "\n").encode("ascii")
    actual_kaw_sha = hashlib.sha256(raw_bytes).hexdigest()
    trans = cert.get("inherited_sweep_transcripts")
    check(isinstance(trans, dict), "missing inherited_sweep_transcripts")
    check(actual_kaw_sha == PINNED_KAWANE_V96_SHA256,
          f"table_h/table_t SHA-256 {actual_kaw_sha} != PINNED Kawane v96 {PINNED_KAWANE_V96_SHA256}")
    check(trans.get("kawane_v96_sha256") == PINNED_KAWANE_V96_SHA256, "cert kawane_v96_sha256 tampered")

    # Reconstruct Alswek123 table and check against PINNED Alswek SHA-256
    prev = [row[:] for row in h]
    bc = cert.get("before_changes")
    check(isinstance(bc, list), "missing before_changes")
    for tr in bc:
        check(isinstance(tr, list) and len(tr) == 3, "bad before_changes entry")
        ii, jj, vv = tr
        check(type(ii) is int and type(jj) is int and type(vv) is int and 0 <= ii <= jj < N, "bad before_changes coords")
        prev[ii][jj] = prev[jj][ii] = vv
    prev_bytes = ("\n".join([str(N)] + [" ".join(str(x) for x in r) for r in prev + t]) + "\n").encode("ascii")
    actual_als_sha = hashlib.sha256(prev_bytes).hexdigest()
    check(actual_als_sha == PINNED_ALSWEK_RECON_SHA256,
          f"Alswek SHA-256 {actual_als_sha} != PINNED {PINNED_ALSWEK_RECON_SHA256}")
    check(trans.get("alswek_reconstructed_sha256") == PINNED_ALSWEK_RECON_SHA256, "cert alswek_reconstructed_sha256 tampered")

    # Verify transcripts match PINNED upstream [Als2026]/[Kaw2026-98a]/[Pre2026c] transcripts verbatim!
    check(trans.get("early") == PINNED_EARLY_TRANSCRIPT, "early transcript tampered vs pinned upstream")
    check(trans.get("tail") == PINNED_TAIL_TRANSCRIPT, "tail transcript tampered vs pinned upstream")

    # Symmetry, non-negativity, mass, clock triangulation
    check(all(h[i][j] == h[j][i] and h[i][j] >= 0 for i in range(N) for j in range(N)), "table_h asymmetric or negative")
    check(all(t[i][j] == t[j][i] for i in range(N + 1) for j in range(N + 1)), "table_t asymmetric")
    for i in range(N):
        for j in range(N):
            if t[i][j] == t[i + 1][j + 1]:
                check(t[i][j] not in (t[i + 1][j], t[i][j + 1]), "flat clock triangle")
    h_max = max(max(row) for row in h)
    h_sum = sum(sum(row) for row in h)
    check(h_max == 795012 and h_sum == 1445165795, "table_h max/sum mismatch")
    check(h[90][90] == 6065 and h[91][91] == 67247, "patch cell heights mismatch")

    diffs = [(i, j) for i in range(N) for j in range(N) if h[i][j] != prev[i][j]]
    min_vt = min(t[i + a][j + b] for i, j in diffs for a in (0, 1) for b in (0, 1))
    check(len(diffs) == 299 and min_vt == 1901028 and min_vt > 1900000, "early region invariant failed")

    # 2. Exterior sweep check using PINNED transcripts
    k_max = max(Fraction(v, b * (10 ** 12)) for b, v in PINNED_EARLY_TRANSCRIPT + PINNED_TAIL_TRANSCRIPT)
    check(3 * lam * lam * k_max < (1 - Fraction(1, 10 ** 8)) * pi_lo * pi_lo, "exterior old_sweep bound failed")

    # 3. Geometry & Mass checks
    p2 = cert.get("p2_square")
    p1 = cert.get("p1_rotated_rect")
    check(isinstance(p2, dict) and isinstance(p1, dict), "missing patch specs")
    check(p2.get("cell") == [91, 91], "P2 cell must be [91, 91]")
    check(p1.get("cell") == [90, 90], "P1 cell must be [90, 90]")

    a2, b2, dh91 = p2.get("a2"), p2.get("b2"), p2.get("dh91_int")
    check(all(type(x) is int for x in (a2, b2, dh91)), "bad P2 ints")
    check(0 < a2 < b2 < D_base and (b2 - a2) % 2 == 0, "bad P2 bounds")
    thresh2 = rat_pair(p2.get("risk_threshold"), "p2.risk_threshold")
    check(Fraction(0) < thresh2 < Fraction(1), "bad thresh2")
    B2 = p2.get("strip_ceilings_1e6")
    check(isinstance(B2, list) and len(B2) == (b2 - a2) // 2 and all(type(x) is int and x > 0 for x in B2), "bad B2")

    u0, u1, v0 = p1.get("u0"), p1.get("u1"), p1.get("v0")
    check(all(type(x) is int for x in (u0, u1, v0)), "bad P1 ints")
    check(0 < u0 < u1 < D_base and (u1 - u0) % 2 == 0 and v0 > 0, "bad P1 bounds")
    check(u0 - v0 > 0 and u1 + v0 < D_base, "P1 escapes cell (90, 90)")
    thresh1 = rat_pair(p1.get("risk_threshold"), "p1.risk_threshold")
    check(Fraction(0) < thresh1 < Fraction(1), "bad thresh1")
    B1 = p1.get("strip_ceilings_1e6")
    check(isinstance(B1, list) and len(B1) == (u1 - u0) // 2 and all(type(x) is int and x > 0 for x in B1), "bad B1")
    v_slices = p1.get("v_slices")
    check(isinstance(v_slices, list) and len(v_slices) >= 1, "empty v_slices")
    cur_v = 0
    for sl in v_slices:
        check(isinstance(sl, list) and len(sl) == 2 and type(sl[0]) is int and type(sl[1]) is int, "bad v_slice")
        check(sl[0] == cur_v and sl[1] > sl[0], "v_slices gap/overlap")
        cur_v = sl[1]
    check(cur_v == v0, "v_slices incomplete coverage of [0, v0]")

    h90 = Fraction(h[90][90], U)
    h91 = Fraction(h[91][91], U)
    d90 = Fraction(1) - lam * h90
    d91 = Fraction(1) - lam * h91
    check(d90 > 0 and d91 > 0, "non-positive excess density")
    check(lam * Fraction(h[91][91] + dh91, U) >= Fraction(1), "dh91_int fails to majorize unit density on P2")

    area2 = Fraction((b2 - a2) * (b2 - a2), (N * D_base) ** 2)
    area1 = Fraction(2 * (u1 - u0) * (2 * v0), (N * D_base) ** 2)
    mass = lam * Fraction(h_sum, N * N * U) + d91 * area2 + d90 * area1
    check(mass == exact_mass, f"mass mismatch: {mass} != {exact_mass}")
    check(mass > claimed > prior, "mass does not clear claimed > prior")

    # 4. Line capacity across all primitive slopes meeting P1 u P2
    def line_load(a, b, c):
        w = abs(a)
        tot = 0
        for i in range(N * w):
            j = (a * (2 * i + 1) + 2 * w * c) // (2 * w * b)
            if 0 <= j < N:
                tot += h[i // w][j]
        return Fraction(tot, N * U * w * b)

    caps = {}
    for b in range(1, 5):
        caps[b] = max(
            line_load(a, b, c)
            for a in range(-b, b + 1)
            if a != 0 and gcd(abs(a), b) == 1
            for c in range(-N * max(0, a), N * (b - min(0, a)) + 1)
        )
    caps[1] = max(caps[1], Fraction(max(sum(r) for r in h), N * U))
    caps[5] = Fraction(h_max, 5 * U)
    near = max(
        [Fraction(sum(h[90]), N * U), Fraction(sum(h[91]), N * U)]
        + [line_load(1, 1, c) for c in (-1, 0, 1)]
        + [line_load(-1, 1, c) for c in (180, 181, 182, 183, 184)]
    )
    extra = d90 * Fraction((u1 - u0) + 2 * v0, N * D_base) + d91 * Fraction(b2 - a2, N * D_base)
    check(lam * caps[1] < 2, "height-1 line load >= 2")
    check(lam * near + extra < 2, "near-patch line load >= 2")
    check(lam * max(caps[b] for b in range(2, 6)) + extra < 2, "high-slope line load >= 2")

    # 5. Strip terminal risk inequalities
    pi2 = pi_lo * pi_lo
    for j, bj in enumerate(B2):
        x_pos = a2 + 2 * j
        xv = lam * lam * Fraction(bj, 10 ** 6)
        yv = d91 * d91 * 6 * area2 * Fraction(b2 - x_pos, b2 - a2) / pi2
        g = thresh2 - xv - yv
        check(g > 0 and g * g > 4 * xv * yv, f"P2 strip {j} terminal risk failed")
    for j, bj in enumerate(B1):
        u_pos = u0 + 2 * j
        xv = lam * lam * Fraction(bj, 10 ** 6)
        yv = d90 * d90 * 6 * area1 * Fraction(u1 - u_pos, u1 - u0) / pi2
        g = thresh1 - xv - yv
        check(g > 0 and g * g > 4 * xv * yv, f"P1 strip {j} terminal risk failed")

    # 6. Independent mpmath.iv exact box covers for P2 (against h) and P1 (against h + dh91 * 1_{P2})
    base_rects = [(x * D, y * D, (x + 1) * D, (y + 1) * D, h[x][y]) for x in range(N) for y in range(N) if h[x][y]]
    rev_rects = [(x * D, (N - 1 - y) * D, (x + 1) * D, (N - y) * D, h[x][y]) for x in range(N) for y in range(N) if h[x][y]]
    c0, r0 = signed_corners(base_rects), signed_corners(rev_rects)
    t0_tbl = (c0, c0, r0, r0)

    c91 = 91 * D
    p2_rects = base_rects + [(c91 + D_mul * a2, c91 + D_mul * a2, c91 + D_mul * b2, c91 + D_mul * b2, dh91)]
    p2_rev = rev_rects + [(c91 + D_mul * a2, ND - (c91 + D_mul * b2), c91 + D_mul * b2, ND - (c91 + D_mul * a2), dh91)]
    c1, r1 = signed_corners(p2_rects), signed_corners(p2_rev)
    t1_tbl = (c1, c1, r1, r1)

    den2 = (ND * U) ** 2
    workers = min(8, os.cpu_count() or 1) if use_pool else 1

    p2_jobs = [(a2 + 2 * j, a2, b2, D_mul, c91, B2[j]) for j in range(len(B2))]
    if workers > 1:
        with ProcessPoolExecutor(max_workers=workers, initializer=_worker_init, initargs=(t0_tbl, ND, den2, pi_lo)) as pool:
            p2_out = list(pool.map(_p2_strip_job, p2_jobs))
    else:
        _worker_init(t0_tbl, ND, den2, pi_lo)
        p2_out = [_p2_strip_job(jb) for jb in p2_jobs]

    tot_p2_boxes = 0
    for j, (ok, nb) in enumerate(p2_out):
        check(ok, f"P2 strip {j} mpmath.iv UB exceeded B2[{j}]/1e6")
        tot_p2_boxes += nb
    check(tot_p2_boxes == ((b2 - a2) // 2) ** 2, "P2 box count mismatch")

    p1_jobs = [(u0 + 2 * j, v_slices, D_mul, c91, B1[j]) for j in range(len(B1))]
    if workers > 1:
        with ProcessPoolExecutor(max_workers=workers, initializer=_worker_init, initargs=(t1_tbl, ND, den2, pi_lo)) as pool:
            p1_out = list(pool.map(_p1_strip_job, p1_jobs))
    else:
        _worker_init(t1_tbl, ND, den2, pi_lo)
        p1_out = [_p1_strip_job(jb) for jb in p1_jobs]

    tot_p1_boxes = 0
    for j, (ok, nb) in enumerate(p1_out):
        check(ok, f"P1 strip {j} mpmath.iv UB exceeded B1[{j}]/1e6")
        tot_p1_boxes += nb
    check(tot_p1_boxes == ((u1 - u0) // 2) * len(v_slices), "P1 box count mismatch")

    elapsed = time.monotonic() - t0
    if not quiet:
        print(f"REF16 ENGINE3 PASS C_98a LB: exact mass = {mass.numerator}/{mass.denominator} > {claimed.numerator}/{claimed.denominator} > {prior.numerator}/{prior.denominator}")
        print(f"  PINNED upstream SHA-256 & transcripts authenticated; P2={tot_p2_boxes} boxes, P1={tot_p1_boxes} boxes (mpmath.iv log dps=100), elapsed={elapsed:.2f}s")
    return {"mass": f"{mass.numerator}/{mass.denominator}", "p2_boxes": tot_p2_boxes, "p1_boxes": tot_p1_boxes, "elapsed_s": elapsed}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cert", type=Path, default=Path(__file__).resolve().parent.parent / "c98a_lb" / "c98a_lb_cert.json")
    ap.add_argument("--no-pool", action="store_true")
    ap.add_argument("--quiet", action="store_true")
    args = ap.parse_args()
    try:
        verify_c98a(args.cert, use_pool=not args.no_pool, quiet=args.quiet)
    except Ref16Error as exc:
        print(f"REF16_REJECT: {exc}", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
