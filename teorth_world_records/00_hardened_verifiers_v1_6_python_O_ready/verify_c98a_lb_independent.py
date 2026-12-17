#!/usr/bin/env python3
"""Engine 1 Independent Zero-Float Pure-Stdlib Verifier for C_98a LB (WR #57).
No-Three-in-Line Constant via Two-Patch One-Pass Sweep (cell (91,91) square P2 + cell (90,90) rect P1).

Zero-trust design invariants:
  - Pure Python stdlib only (no external libraries).
  - ZERO `assert` statements (runs identically under `python` and `python -O`).
  - ZERO float literals, ZERO `float()` calls, ZERO `eval`/`exec`/`pickle`/`shell=True`.
  - ZERO hardcoded OS paths (resolves certificate relative to Path(__file__).resolve().parent).
  - Exact rational `fractions.Fraction` & `int` arithmetic throughout (0 floats!).
  - Authenticates Kawane v96 SHA-256 and Alswek123 reconstructed SHA-256 directly from embedded tables.
  - Verifies Machin pi bound, old_sweep, full capacity(h) for P1 u P2, exact P2 box cover against h,
    exact P1 box cover against integer majorant h + dh91_int * 1_{P2}, and exact rational mass > Pre2026c.
  - Runs 8 built-in forged negative controls and confirms 8/8 reject cleanly.
"""
import copy
import json
import os
import sys
import time
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from math import gcd
from pathlib import Path

# Pinned immutable upstream hashes & angular sweep transcripts ([Als2026] / [Kaw2026-98a] / [Pre2026a])
PINNED_KAWANE_V96_SHA256 = "f1a6d53554df77e30b2fc91056174dcd0058b105259b0fb18fa77b19f2109a8c"
PINNED_ALSWEK_RECON_SHA256 = "ef71152a939fad489ba86d605464966d45562c4fd32259003a35aa72ca5f962f"
PINNED_EARLY = [
    [2560, 8422049967282687],
    [5120, 16844099800291015],
    [10240, 33688198666096682],
    [16384, 53901104058291237],
    [16384, 53901094566748863],
    [16384, 53881984410588252],
]
PINNED_TAIL = [
    [2560, 8422049506752382],
    [5120, 16844099228711172],
    [10240, 33688197573709737],
    [16384, 53900938126127996],
    [16384, 53872652149808660],
]


class VerificationError(Exception):
    """Raised when any mathematical inequality or schema invariant fails."""


def require(cond, msg):
    if not cond:
        raise VerificationError(msg)


def ceil_div(p, q):
    return -((-p) // q)


def parse_rat(pair, name):
    require(isinstance(pair, list) and len(pair) == 2, f"{name}: expected [num, den]")
    num, den = pair
    require(type(num) is int and type(den) is int and den > 0, f"{name}: bad rational")
    return Q(num, den)


def atan_series(q_int, terms):
    acc = Q(0)
    for i in range(terms):
        acc += Q((-1) ** i, (2 * i + 1) * (q_int ** (2 * i + 1)))
    return acc


def square_integral(a, b, left, right):
    """Exact upper bound for integral_{left}^{right} (a + b/m)^2 dm rounded up to integer."""
    p, q = left.numerator, left.denominator
    r, s = right.numerator, right.denominator
    w, e = r * q - p * s, r * q + p * s
    require(w > 0, "slope order violated")
    total = ceil_div(a * a * w, q * s)
    if b:
        require(p > 0, "singular first interval")
        total += ceil_div(b * b * w, p * r)
        cross = 4 * a * b
        for j in range(1, 12, 2):
            total += ceil_div(cross * (w ** j), j * (e ** j))
        if cross > 0:
            total += ceil_div(cross * (w ** 13), 13 * (e ** 11) * (e * e - w * w))
    return total


def corners_from_rects(rects):
    out = defaultdict(int)
    for x0, y0, x1, y1, val in rects:
        if not val:
            continue
        out[(x0, y0)] -= val
        out[(x0, y1)] += val
        out[(x1, y0)] += val
        out[(x1, y1)] -= val
    return [(x, y, c) for (x, y), c in out.items() if c]


def chart(table, point, centre):
    changes = defaultdict(lambda: [0, 0])
    a = 0
    b = 0
    px, py = point
    cx, cy = centre
    for x, y, c in table:
        X, Y = (px, py) if c > 0 else (cx, cy)
        dx = x - X
        dy = Y - y
        require(dy != 0, "horizontal grid line collision")
        da = c * (x - px)
        db = c * (py - y)
        if dy > 0:
            a += da
            b += db
        if dy * (dx + dy) < 0:
            m = Q(-dy, dx)
            sgn = 1 if dx > 0 else -1
            changes[m][0] += sgn * da
            changes[m][1] += sgn * db
    require(b == 0, "nonzero pole at zero")
    left = Q(0)
    total = 0
    for right, (da, db) in sorted(changes.items()):
        total += square_integral(a, b, left, right)
        a += da
        b += db
        left = right
    return total + square_integral(a, b, left, Q(1))


def charts(p, nd):
    x, y = p
    return [(x, y), (y, x), (x, nd - y), (y, nd - x)]


_W_TABLES = None
_W_ND = None
_W_DEN2 = None
_W_PI2 = None


def _init_worker(tables, nd, den2, pi2):
    global _W_TABLES, _W_ND, _W_DEN2, _W_PI2
    _W_TABLES = tables
    _W_ND = nd
    _W_DEN2 = den2
    _W_PI2 = pi2


def _eval_p2_strip_worker(args):
    x_base, a2, b2, d_mul, cell_d = args
    step = 2 * d_mul
    half_s = d_mul
    largest = Q(0)
    for y_base in range(a2, b2, 2):
        cx = cell_d + d_mul * x_base + half_s
        cy = cell_d + d_mul * y_base + half_s
        for ix in (0, step):
            for iy in (0, step):
                px = cell_d + d_mul * x_base + ix
                py = cell_d + d_mul * y_base + iy
                tot = 0
                for tbl, q, mid in zip(_W_TABLES, charts((px, py), _W_ND), charts((cx, cy), _W_ND)):
                    tot += chart(tbl, q, mid)
                val = Q(3 * tot, _W_DEN2) / _W_PI2
                if val > largest:
                    largest = val
    return largest


def _eval_p1_strip_worker(args):
    u_base, v_slices, d_mul, cell91_d = args
    u_sc = d_mul * u_base
    du = 2 * d_mul
    uc = u_sc + d_mul
    largest = Q(0)
    for vL, vR in v_slices:
        vL_sc = d_mul * vL
        vR_sc = d_mul * vR
        vc = (vL_sc + vR_sc) // 2
        ctr = (cell91_d - uc - vc, cell91_d - uc + vc)
        for uu in (u_sc, u_sc + du):
            for vv in (vL_sc, vR_sc):
                p = (cell91_d - uu - vv, cell91_d - uu + vv)
                tot = 0
                for tbl, q, mid in zip(_W_TABLES, charts(p, _W_ND), charts(ctr, _W_ND)):
                    tot += chart(tbl, q, mid)
                val = Q(3 * tot, _W_DEN2) / _W_PI2
                if val > largest:
                    largest = val
    return largest


def verify_certificate(cert, use_pool=True, quiet=False):
    gp = cert["grid_params"]
    N = gp["N"]
    D_base = gp["D_base"]
    D_mul = gp["D_mul"]
    U = gp["U"]
    require(N == 96 and D_base == 256 and D_mul == 2 and U == 100000, "unexpected grid_params")
    D = D_base * D_mul
    ND = N * D

    lam = parse_rat(cert["lam"], "lam")
    pi_lo = parse_rat(cert["pi_lower"], "pi_lower")
    require(lam > Q(1), "lam must exceed 1")
    require(16 * atan_series(5, 8) - 4 * atan_series(239, 3) > pi_lo, "Machin pi lower bound failed")

    claimed_q = parse_rat(cert["claimed_bound"], "claimed_bound")
    prior_q = parse_rat(cert["prior_live_wr"]["bound"], "prior_live_wr.bound")
    exact_mass_q = parse_rat(cert["exact_mass"], "exact_mass")
    require(claimed_q > prior_q, "claimed_bound does not strictly beat prior_live_wr")

    # 1. Authenticate Kawane v96 table & clock + Alswek123 reconstruction
    h = cert["table_h"]
    t = cert["table_t"]
    require(len(h) == N and all(len(row) == N for row in h), "bad table_h shape")
    require(len(t) == N + 1 and all(len(row) == N + 1 for row in t), "bad table_t shape")
    for row in h:
        require(all(type(x) is int for x in row), "non-int in table_h")
    for row in t:
        require(all(type(x) is int for x in row), "non-int in table_t")

    raw_lines = [str(N)] + [" ".join(str(x) for x in row) for row in h] + [" ".join(str(x) for x in row) for row in t]
    raw_bytes = ("\n".join(raw_lines) + "\n").encode("ascii")
    trans = cert["inherited_sweep_transcripts"]
    require(trans.get("kawane_v96_sha256") == PINNED_KAWANE_V96_SHA256, "Kawane v96 SHA-256 metadata does not match pinned upstream")
    require(sha256(raw_bytes).hexdigest() == PINNED_KAWANE_V96_SHA256, "Kawane v96 table SHA-256 mismatch vs pinned upstream")

    require(h == [list(col) for col in zip(*h)], "table_h asymmetric")
    require(t == [list(col) for col in zip(*t)], "table_t asymmetric")
    h_min = min(min(row) for row in h)
    h_max = max(max(row) for row in h)
    h_sum = sum(sum(row) for row in h)
    require(h_min >= 0 and h_max == 795012 and h_sum == 1445165795, "table_h range or mass mismatch")
    require(h[90][90] == 6065 and h[91][91] == 67247, "patch cell heights mismatch")

    for i in range(N):
        for j in range(N):
            if t[i][j] == t[i + 1][j + 1]:
                require(t[i][j] not in (t[i + 1][j], t[i][j + 1]), "flat clock triangle")

    prev = [row[:] for row in h]
    for triple in cert["before_changes"]:
        require(isinstance(triple, list) and len(triple) == 3, "bad before_changes entry")
        ii, jj, vv = triple
        require(type(ii) is int and type(jj) is int and type(vv) is int and 0 <= ii <= jj < N, "bad before_changes coords")
        prev[ii][jj] = vv
        prev[jj][ii] = vv
    prev_lines = [str(N)] + [" ".join(str(x) for x in row) for row in prev] + [" ".join(str(x) for x in row) for row in t]
    prev_bytes = ("\n".join(prev_lines) + "\n").encode("ascii")
    require(trans.get("alswek_reconstructed_sha256") == PINNED_ALSWEK_RECON_SHA256, "Alswek SHA-256 metadata does not match pinned upstream")
    require(sha256(prev_bytes).hexdigest() == PINNED_ALSWEK_RECON_SHA256, "Alswek reconstructed table SHA-256 mismatch vs pinned upstream")

    changes = [(i, j) for i in range(N) for j in range(N) if h[i][j] != prev[i][j]]
    min_vt = min(t[i + a][j + b] for i, j in changes for a in (0, 1) for b in (0, 1))
    require(len(changes) == 299 and min_vt == 1901028 and min_vt > 1900000, "early region clock invariant failed")

    # 2. Pinned upstream old_sweep angular bound check (never trust unpinned JSON transcripts!)
    early = trans["early"]
    tail = trans["tail"]
    require(early == PINNED_EARLY, "early transcript tampered vs pinned upstream")
    require(tail == PINNED_TAIL, "tail transcript tampered vs pinned upstream")
    k_max = max(Q(v, b * (10 ** 12)) for b, v in PINNED_EARLY + PINNED_TAIL)
    require(3 * lam * lam * k_max < (1 - Q(1, 10 ** 8)) * pi_lo * pi_lo, "old_sweep exterior coefficient exceeded")

    # 3. Parse P2 and P1 geometry & exact rational mass check
    p2 = cert["p2_square"]
    a2, b2, dh91_int = p2["a2"], p2["b2"], p2["dh91_int"]
    thresh2 = parse_rat(p2["risk_threshold"], "p2.risk_threshold")
    B2 = p2["strip_ceilings_1e6"]
    require(p2["cell"] == [91, 91] and 0 < a2 < b2 < D_base and (b2 - a2) % 2 == 0, "bad P2 geometry")
    require(thresh2 < Q(1), "P2 risk_threshold must be < 1")
    require(len(B2) == (b2 - a2) // 2 and all(type(x) is int for x in B2), "bad B2 length")

    p1 = cert["p1_rotated_rect"]
    u0, u1, v0 = p1["u0"], p1["u1"], p1["v0"]
    v_slices = p1["v_slices"]
    thresh1 = parse_rat(p1["risk_threshold"], "p1.risk_threshold")
    B1 = p1["strip_ceilings_1e6"]
    require(p1["cell"] == [90, 90] and 0 < u0 < u1 < D_base and (u1 - u0) % 2 == 0 and v0 > 0, "bad P1 geometry")
    # Verify P1 lies strictly inside cell (90, 90): 0 < D_base - u - v < D_base and 0 < D_base - u + v < D_base
    require(u0 - v0 > 0 and u1 + v0 < D_base, "P1 escapes cell (90,90)")
    require(thresh1 < Q(1), "P1 risk_threshold must be < 1")
    require(len(B1) == (u1 - u0) // 2 and all(type(x) is int for x in B1), "bad B1 length")
    # Verify v_slices partition [0, v0] cleanly with integer scaled midpoints
    cur_v = 0
    for sl in v_slices:
        require(isinstance(sl, list) and len(sl) == 2 and type(sl[0]) is int and type(sl[1]) is int, "bad v_slice")
        require(sl[0] == cur_v and sl[1] > sl[0], "v_slices gap or disorder")
        cur_v = sl[1]
    require(cur_v == v0, "v_slices do not cover [0, v0]")

    h90 = Q(h[90][90], U)
    h91 = Q(h[91][91], U)
    d90 = Q(1) - lam * h90
    d91 = Q(1) - lam * h91
    require(d90 > 0 and d91 > 0, "negative excess density")
    # Majorant check: lam * (h[91][91] + dh91_int) / U >= 1  <=>  dh91_int >= d91 * U / lam
    require(type(dh91_int) is int and Q(dh91_int) >= d91 * U / lam, "dh91_int does not majorize excess on P2")

    au2 = (b2 - a2) * (b2 - a2)
    au1 = 2 * (u1 - u0) * (2 * v0)
    area2 = Q(au2, (N * D_base) ** 2)
    area1 = Q(au1, (N * D_base) ** 2)
    base_mass = Q(h_sum, N * N * U)
    mass = lam * base_mass + d91 * area2 + d90 * area1
    require(mass == exact_mass_q, "exact_mass mismatch")
    require(claimed_q < mass and claimed_q > prior_q, "mass does not clear claimed_bound > prior_live_wr")

    # 4. Exact line capacity check across all lines meeting P1 u P2
    def line_load(a, b, c):
        w = abs(a)
        v = 0
        for i in range(N * w):
            j = (a * (2 * i + 1) + 2 * w * c) // (2 * w * b)
            if 0 <= j < N:
                v += h[i // w][j]
        return Q(v, N * U * w * b)

    caps = {}
    for b in range(1, 5):
        caps[b] = max(
            line_load(a, b, c)
            for a in range(-b, b + 1)
            if a and gcd(a, b) == 1
            for c in range(-N * max(0, a), N * (b - min(0, a)) + 1)
        )
    caps[1] = max(caps[1], Q(max(sum(row) for row in h), N * U))
    caps[5] = Q(h_max, 5 * U)
    near = max(
        [Q(sum(h[90]), N * U), Q(sum(h[91]), N * U)]
        + [line_load(1, 1, c) for c in (-1, 0, 1)]
        + [line_load(-1, 1, c) for c in (180, 181, 182, 183, 184)]
    )
    proj1 = (u1 - u0) + 2 * v0
    proj2 = b2 - a2
    extra_chord = d90 * Q(proj1, N * D_base) + d91 * Q(proj2, N * D_base)
    require(lam * caps[1] < Q(2), "height-1 line load >= 2")
    require(lam * near + extra_chord < Q(2), "near-patch line load >= 2")
    require(lam * max(caps[b] for b in range(2, 6)) + extra_chord < Q(2), "high-slope line load >= 2")

    # 5. Fast strip inequality check on declared B2 and B1 BEFORE box evaluations
    pi2 = pi_lo * pi_lo
    for j, bj in enumerate(B2):
        x_pos = a2 + 2 * j
        xv = lam * lam * Q(bj, 10 ** 6)
        yv = d91 * d91 * 6 * area2 * Q(b2 - x_pos, b2 - a2) / pi2
        gap = thresh2 - xv - yv
        require(gap > 0 and gap * gap > 4 * xv * yv, f"P2 strip {j} terminal risk inequality failed")
    for j, bj in enumerate(B1):
        u_pos = u0 + 2 * j
        xv = lam * lam * Q(bj, 10 ** 6)
        yv = d90 * d90 * 6 * area1 * Q(u1 - u_pos, u1 - u0) / pi2
        gap = thresh1 - xv - yv
        require(gap > 0 and gap * gap > 4 * xv * yv, f"P1 strip {j} terminal risk inequality failed")

    # 6. Exact box covers for P2 (against base h) and P1 (against h + dh91_int * 1_{P2})
    base_rects = [(x * D, y * D, (x + 1) * D, (y + 1) * D, h[x][y]) for x in range(N) for y in range(N) if h[x][y]]
    rev_rects = [(x * D, (N - 1 - y) * D, (x + 1) * D, (N - y) * D, h[x][y]) for x in range(N) for y in range(N) if h[x][y]]
    c0 = corners_from_rects(base_rects)
    r0 = corners_from_rects(rev_rects)
    t0_tbl = (c0, c0, r0, r0)

    p2_base = base_rects + [(91 * D + D_mul * a2, 91 * D + D_mul * a2, 91 * D + D_mul * b2, 91 * D + D_mul * b2, dh91_int)]
    p2_rev = rev_rects + [(91 * D + D_mul * a2, ND - (91 * D + D_mul * b2), 91 * D + D_mul * b2, ND - (91 * D + D_mul * a2), dh91_int)]
    c1 = corners_from_rects(p2_base)
    r1 = corners_from_rects(p2_rev)
    t1_tbl = (c1, c1, r1, r1)

    den2 = (ND * U) ** 2
    workers = min(8, os.cpu_count() or 1) if use_pool else 1

    # Verify P2 strips
    p2_tasks = [(a2 + 2 * j, a2, b2, D_mul, 91 * D) for j in range(len(B2))]
    if workers > 1:
        with ProcessPoolExecutor(max_workers=workers, initializer=_init_worker, initargs=(t0_tbl, ND, den2, pi2)) as pool:
            p2_vals = list(pool.map(_eval_p2_strip_worker, p2_tasks))
    else:
        _init_worker(t0_tbl, ND, den2, pi2)
        p2_vals = []
        for j, task in enumerate(p2_tasks):
            val = _eval_p2_strip_worker(task)
            require(val <= Q(B2[j], 10 ** 6), f"P2 strip {j} box cover exceeded B2[{j}]")
            p2_vals.append(val)
    for j, val in enumerate(p2_vals):
        require(val <= Q(B2[j], 10 ** 6), f"P2 strip {j} box cover exceeded B2[{j}]")

    # Verify P1 strips
    p1_tasks = [(u0 + 2 * j, v_slices, D_mul, 91 * D) for j in range(len(B1))]
    if workers > 1:
        with ProcessPoolExecutor(max_workers=workers, initializer=_init_worker, initargs=(t1_tbl, ND, den2, pi2)) as pool:
            p1_vals = list(pool.map(_eval_p1_strip_worker, p1_tasks))
    else:
        _init_worker(t1_tbl, ND, den2, pi2)
        p1_vals = []
        for j, task in enumerate(p1_tasks):
            val = _eval_p1_strip_worker(task)
            require(val <= Q(B1[j], 10 ** 6), f"P1 strip {j} box cover exceeded B1[{j}]")
            p1_vals.append(val)
    for j, val in enumerate(p1_vals):
        require(val <= Q(B1[j], 10 ** 6), f"P1 strip {j} box cover exceeded B1[{j}]")

    if not quiet:
        n_p2_boxes = len(B2) * ((b2 - a2) // 2)
        n_p1_boxes = len(B1) * len(v_slices)
        print(f"PASS C_98a LB (WR #57): exact mass = {mass.numerator}/{mass.denominator} > {claimed_q.numerator}/{claimed_q.denominator} > {prior_q.numerator}/{prior_q.denominator}")
        print(f"  verified P2=[{a2},{b2}]^2 ({n_p2_boxes} boxes) + P1=[{u0},{u1}] |v|<{v0} ({n_p1_boxes} boxes) against exact integer majorant")
        print(f"  strict gain above [Pre2026c]: {(mass - prior_q).numerator}/{(mass - prior_q).denominator}")
    return mass


def run_negative_controls(base_cert):
    controls = []

    c1 = copy.deepcopy(base_cert)
    c1["claimed_bound"][0] += 10 ** 7
    controls.append(("NC1_overclaimed_bound", c1))

    c2 = copy.deepcopy(base_cert)
    c2["lam"] = [1000000740, 1000000000]
    controls.append(("NC2_excessive_lam", c2))

    c3 = copy.deepcopy(base_cert)
    c3["table_h"][0][0] += 1
    controls.append(("NC3_tampered_h_sha256", c3))

    c4 = copy.deepcopy(base_cert)
    c4["p2_square"]["dh91_int"] -= 10
    controls.append(("NC4_underweighted_dh91", c4))

    c5 = copy.deepcopy(base_cert)
    c5["p2_square"]["strip_ceilings_1e6"][0] -= 200
    controls.append(("NC5_forged_B2_strip0", c5))

    c6 = copy.deepcopy(base_cert)
    c6["p1_rotated_rect"]["strip_ceilings_1e6"][0] -= 200
    controls.append(("NC6_forged_B1_strip0", c6))

    c7 = copy.deepcopy(base_cert)
    c7["p1_rotated_rect"]["risk_threshold"] = [1, 1]
    controls.append(("NC7_threshold_ge_one", c7))

    c8 = copy.deepcopy(base_cert)
    c8["prior_live_wr"]["bound"] = [16, 10]
    controls.append(("NC8_forged_prior_wr", c8))

    c9 = copy.deepcopy(base_cert)
    c9["inherited_sweep_transcripts"]["early"] = [[b, v // 2] for b, v in c9["inherited_sweep_transcripts"]["early"]]
    c9["inherited_sweep_transcripts"]["tail"] = [[b, v // 2] for b, v in c9["inherited_sweep_transcripts"]["tail"]]
    c9["lam"] = [1000010000, 1000000000]
    controls.append(("NC9_unpinned_transcript_tamper", c9))

    c10 = copy.deepcopy(base_cert)
    c10["table_h"][10][10] += 1
    c10["table_h"][11][11] += 1
    c10["table_h"][10][11] -= 1
    c10["table_h"][11][10] -= 1
    N_c10 = c10["grid_params"]["N"]
    h10 = c10["table_h"]
    t10 = c10["table_t"]
    forged_raw = ("\n".join([str(N_c10)] + [" ".join(str(x) for x in r) for r in h10] + [" ".join(str(x) for x in r) for r in t10]) + "\n").encode("ascii")
    c10["inherited_sweep_transcripts"]["kawane_v96_sha256"] = sha256(forged_raw).hexdigest()
    controls.append(("NC10_self_hash_table_h", c10))

    ok = 0
    for nm, forged in controls:
        try:
            verify_certificate(forged, use_pool=False, quiet=True)
            raise SystemExit(f"CRITICAL FAILURE: negative control {nm} was accepted!")
        except VerificationError as exc:
            ok += 1
            print(f"  [NC PASS] {nm}: rejected ({exc})")
    return ok, len(controls)


def main():
    t0 = time.monotonic_ns()
    cert_path = Path(__file__).resolve().parent / "c98a_lb_cert.json"

    def reject_float(s):
        raise VerificationError(f"JSON float literal forbidden: {s}")

    def reject_dup_keys(pairs):
        out = {}
        for k, v in pairs:
            require(k not in out, f"duplicate JSON key forbidden: {k}")
            out[k] = v
        return out

    cert = json.loads(cert_path.read_text(encoding="utf-8"), parse_float=reject_float, object_pairs_hook=reject_dup_keys)
    verify_certificate(cert, use_pool=True, quiet=False)
    nc_ok, nc_tot = run_negative_controls(cert)
    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"ENGINE1_SUMMARY: PASS=True, negative_controls={nc_ok}/{nc_tot}, elapsed_ms={elapsed_ms}")


if __name__ == "__main__":
    main()
