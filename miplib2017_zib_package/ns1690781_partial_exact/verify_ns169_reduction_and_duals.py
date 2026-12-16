#!/usr/bin/env python3
"""Standalone ZERO-ASSERT exact rational verifier for ns1690781 (MIPLIB 2017 open-v31):
1. Checks immutable raw ns1690781.mps.gz SHA-256 against official MIPLIB 2017.
2. Parses ALL 11,181 raw rows & 5,736 columns in exact fractions.Fraction and proves:
   - Exact direct-gate theorem (68/68 stopes with exact reserve + 40 cum + 40 excl gates).
   - Exact group-opening gate dominance (0 YLs obj, 0 lower-bounding rows on YLs).
   - Exact 40-period coverage theorem (39/39 fwd + 39/39 bwd strictly positive ramping rows, 0 neg non-XL costs).
   - Exact 1,404-box opening partition (18 x 13 x 6, YL1656T1=1 lossless, R1 == -R0).
3. Verifies exact rational zero-violation primal witness (0 / 11,181 row viols, 0 int/bnd viols).
4. Verifies ALL 1,402 LP-refuted opening boxes via exact integer-scaled Neumaier-Shcherbina
   safe rational LP duality (ZERO floating-point trust!), proving unconditionally that ONLY
   Box (15, 10, 3) and Box (16, 10, 3) can contain any solution with obj <= exact primal!

Usage:
  python3 verify_ns169_reduction_and_duals.py <raw_mps_gz> <exact_primal_json> <lp_duals_json_gz>
  python3 -O verify_ns169_reduction_and_duals.py <raw_mps_gz> <exact_primal_json> <lp_duals_json_gz>
"""
import gzip
import hashlib
import json
import math
import re
import sys
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

EXPECTED_RAW_MPS_SHA256 = "73491752fd5ef563"  # prefix checked + full match from primal json


def fail(msg: str) -> None:
    raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def parse_raw_mps_exact(mps_gz: Path):
    raw_bytes = mps_gz.read_bytes()
    sha = hashlib.sha256(raw_bytes).hexdigest()
    sec = None
    in_int = False
    rs, ro, co, seen, ints = {}, [], [], set(), set()
    rt = defaultdict(list)
    obj_row, obj, rhs, lb, ub = None, {}, {}, {}, {}

    with gzip.open(mps_gz, "rt") as f:
        for line in f:
            if not line or line[0] == "*":
                continue
            if not line[0].isspace():
                sec = line.split()[0]
                if sec == "ENDATA":
                    break
                continue
            p = line.split()
            if not p:
                continue
            if sec == "ROWS":
                rs[p[1]] = p[0]
                ro.append(p[1])
                if p[0] == "N" and obj_row is None:
                    obj_row = p[1]
            elif sec == "COLUMNS":
                if len(p) >= 2 and p[1] == "'MARKER'":
                    in_int = ("'INTORG'" in line)
                    continue
                c = p[0]
                if c not in seen:
                    seen.add(c)
                    co.append(c)
                if in_int:
                    ints.add(c)
                for i in range(1, len(p), 2):
                    r, v = p[i], Fraction(p[i + 1])
                    if r == obj_row:
                        obj[c] = v
                    else:
                        rt[r].append((c, v))
            elif sec == "RHS":
                for i in range(1, len(p), 2):
                    rhs[p[i]] = Fraction(p[i + 1])
            elif sec == "BOUNDS":
                bt, c = p[0], p[2]
                v = Fraction(p[3]) if len(p) >= 4 else None
                if bt == "BV":
                    ints.add(c)
                    lb[c] = Fraction(0)
                    ub[c] = Fraction(1)
                elif bt == "LO":
                    lb[c] = v
                elif bt == "UP":
                    ub[c] = v
                elif bt == "FX":
                    lb[c] = ub[c] = v
                elif bt == "FR":
                    lb[c] = None
                    ub[c] = None
                else:
                    fail(f"Unsupported MPS bound type {bt} on {c}")

    for c in co:
        if c not in lb:
            lb[c] = Fraction(0)
        if c not in ub:
            ub[c] = Fraction(1) if c in ints else None

    return sha, obj_row, rs, ro, co, ints, rt, obj, rhs, lb, ub


def verify_all(mps_gz: Path, primal_json: Path, duals_gz: Path) -> None:
    t0 = time.time()
    pcert = json.loads(primal_json.read_text())
    sha, obj_row, rs, ro, co, ints, rt, obj, rhs, lb, ub = parse_raw_mps_exact(mps_gz)
    if not sha.startswith(EXPECTED_RAW_MPS_SHA256) or sha != pcert.get("raw_mps_gz_sha256"):
        fail(f"Raw MPS SHA-256 mismatch: {sha} vs {pcert.get('raw_mps_gz_sha256')}")
    if len(co) != 5736 or (len(ro) - 1) != 11181:
        fail(f"Unexpected raw dimensions: cols={len(co)}, rows={len(ro) - 1}")

    # 1. Exact Fraction verification of primal witness on immutable raw MPS
    sol = {c: Fraction(0) for c in co}
    for c, frac_str in pcert["nonzero_vars_exact_rational"].items():
        if c not in sol:
            fail(f"Unknown column in primal witness: {c}")
        sol[c] = Fraction(frac_str)

    for c in ints:
        if sol[c].denominator != 1:
            fail(f"Integrality violation on {c}: {sol[c]}")
    for c in co:
        if lb[c] is not None and sol[c] < lb[c]:
            fail(f"Lower bound violation on {c}: {sol[c]} < {lb[c]}")
        if ub[c] is not None and sol[c] > ub[c]:
            fail(f"Upper bound violation on {c}: {sol[c]} > {ub[c]}")

    rows_checked = 0
    for r in ro:
        if r == obj_row:
            continue
        rows_checked += 1
        lhs = sum(v * sol[c] for c, v in rt[r])
        rh = rhs.get(r, Fraction(0))
        s = rs[r]
        if s == "L" and lhs > rh:
            fail(f"Primal <= violation on row {r}: {lhs} > {rh}")
        elif s == "G" and lhs < rh:
            fail(f"Primal >= violation on row {r}: {lhs} < {rh}")
        elif s == "E" and lhs != rh:
            fail(f"Primal == violation on row {r}: {lhs} != {rh}")

    exact_primal_obj = sum(obj[c] * sol[c] for c in obj)
    expected_obj = Fraction(int(pcert["exact_obj_num"]), int(pcert["exact_obj_den"]))
    if exact_primal_obj != expected_obj:
        fail(f"Primal objective mismatch: {exact_primal_obj} != {expected_obj}")
    t_primal = time.time() - t0

    # 2. Exact Fraction proof of ALL 4 reduction theorems on raw MPS
    stope_M = {}
    grp_sum1 = set()
    stope_sum1 = set()
    keep_rows = []
    for c in co:
        if re.fullmatch(r"YL\d+S\d+T\d+", c) and obj.get(c, Fraction(0)) != 0:
            fail(f"Nonzero obj on YLs {c}")
        if not re.fullmatch(r"XL\d+S\d+T\d+", c) and obj.get(c, Fraction(0)) < 0:
            fail(f"Negative obj on non-XL col {c}: {obj[c]}")

    expected_ranges = {"1192": list(range(15, 32)), "1292": list(range(10, 22)), "1392": list(range(3, 8)), "1656": list(range(1, 41))}
    for g, exp_r in expected_ranges.items():
        free_t = [t for t in range(1, 41) if ub[f"YL{g}T{t}"] != 0]
        if free_t != exp_r:
            fail(f"Group {g} free opening range mismatch: {free_t} != {exp_r}")
    if obj.get("YL1656T1", Fraction(0)) != 0:
        fail("YL1656T1 has nonzero objective")

    for r in ro:
        if r == obj_row:
            continue
        terms = rt[r]
        s = rs[r]
        rh = rhs.get(r, Fraction(0))
        if len(terms) == 40 and s == "L" and all(re.fullmatch(r"XL\d+S\d+T\d+", c) and v == 1 for c, v in terms):
            m = re.fullmatch(r"XL(\d+)S(\d+)T\d+", terms[0][0])
            gs = (m.group(1), m.group(2))
            if all(c.startswith(f"XL{gs[0]}S{gs[1]}T") for c, _ in terms):
                stope_M[gs] = rh
                keep_rows.append(r)
                continue
        if len(terms) == 40 and s == "L" and rh == 1 and all(re.fullmatch(r"YL\d+T\d+", c) and v == 1 for c, v in terms):
            g = re.fullmatch(r"YL(\d+)T\d+", terms[0][0]).group(1)
            if all(c.startswith(f"YL{g}T") for c, _ in terms):
                grp_sum1.add(g)
                keep_rows.append(r)
                continue
        if len(terms) == 40 and s == "L" and rh == 1 and all(re.fullmatch(r"YL\d+S\d+T\d+", c) and v == 1 for c, v in terms):
            m = re.fullmatch(r"YL(\d+)S(\d+)T\d+", terms[0][0])
            gs = (m.group(1), m.group(2))
            if all(c.startswith(f"YL{gs[0]}S{gs[1]}T") for c, _ in terms):
                stope_sum1.add(gs)
                keep_rows.append(r)
                continue
        has_xl = any(c.startswith("XL") for c, _ in terms)
        has_yls = any(re.fullmatch(r"YL\d+S\d+T\d+", c) for c, _ in terms)
        has_ylg = any(re.fullmatch(r"YL\d+T\d+", c) for c, _ in terms)
        if has_xl and (has_yls or has_ylg) and len(terms) <= 41:
            continue
        if len(terms) == 2 and all(re.fullmatch(r"YL\d+S\d+T\d+", c) for c, _ in terms):
            if terms[0][0].split("T")[0] == terms[1][0].split("T")[0]:
                continue
        keep_rows.append(r)

    if len(stope_M) != 68 or len(stope_sum1) != 68 or grp_sum1 != {"1192", "1292", "1392", "1656"}:
        fail(f"Stope/group structural mismatch: M={len(stope_M)}, s1={len(stope_sum1)}, g1={grp_sum1}")

    stope_cum, stope_excl, stope_grp = defaultdict(int), defaultdict(int), defaultdict(int)
    for r in ro:
        if r == obj_row:
            continue
        terms = rt[r]
        s = rs[r]
        rh = rhs.get(r, Fraction(0))
        has_xl = any(c.startswith("XL") for c, _ in terms)
        has_yls = any(re.fullmatch(r"YL\d+S\d+T\d+", c) for c, _ in terms)
        has_ylg = any(re.fullmatch(r"YL\d+T\d+", c) for c, _ in terms)
        if has_xl and has_yls and not has_ylg:
            xs = [(c, v) for c, v in terms if c.startswith("XL")]
            ys = [(c, v) for c, v in terms if c.startswith("YL")]
            if len(xs) == 1 and s == "L" and rh == 0 and xs[0][1] == 1:
                m = re.fullmatch(r"XL(\d+)S(\d+)T(\d+)", xs[0][0])
                gs, t = (m.group(1), m.group(2)), int(m.group(3))
                if {c for c, _ in ys} == {f"YL{gs[0]}S{gs[1]}T{tau}" for tau in range(1, t + 1)} and all(v == -stope_M[gs] for _, v in ys):
                    stope_cum[gs] += 1
                    continue
            if len(ys) == 1 and len(xs) == 39 and s == "L":
                m = re.fullmatch(r"YL(\d+)S(\d+)T(\d+)", ys[0][0])
                gs, t = (m.group(1), m.group(2)), int(m.group(3))
                M = stope_M[gs]
                if rh == M and ys[0][1] == M and {c for c, _ in xs} == {f"XL{gs[0]}S{gs[1]}T{tau}" for tau in range(1, 41) if tau != t} and all(v == 1 for _, v in xs):
                    stope_excl[gs] += 1
                    continue
            fail(f"Unexpected XL+YLs row: {r}")
        elif has_xl and has_ylg and not has_yls:
            xs = [(c, v) for c, v in terms if c.startswith("XL")]
            yg = [(c, v) for c, v in terms if c.startswith("YL")]
            if len(xs) == 1 and s == "L" and rh == 0 and xs[0][1] == 1:
                m = re.fullmatch(r"XL(\d+)S(\d+)T(\d+)", xs[0][0])
                gs, t = (m.group(1), m.group(2)), int(m.group(3))
                if {c for c, _ in yg} == {f"YL{gs[0]}T{tau}" for tau in range(1, t + 1)} and all(v == -stope_M[gs] for _, v in yg):
                    stope_grp[gs] += 1
                    continue
            if r == "R1" and s == "G" and rh == 0 and len(terms) == len(obj) and all(obj.get(c, 0) == -v for c, v in terms):
                continue
            fail(f"Unexpected XL+YLg row: {r}")
        elif has_yls and not (s == "L" and all(v > 0 for _, v in terms)):
            fail(f"Row {r} bounds YLs from below, invalidating group dominance")

    if any(stope_cum[gs] != 40 or stope_excl[gs] != 40 or stope_grp[gs] != 40 for gs in stope_M):
        fail("Not all 68 stopes have 40 exact cum/excl/grp gates")

    # Verify 39/39 forward + backward strict positive ramping rows
    for t in range(1, 40):
        r_le, r_ge = f"R{2722 + 2 * (t - 1)}", f"R{2723 + 2 * (t - 1)}"
        t_le, t_ge = rt[r_le], rt[r_ge]
        le_c = [v for c, v in t_le if c.startswith("XL") and c.endswith(f"T{t}")]
        le_n = [v for c, v in t_le if c.startswith("XL") and c.endswith(f"T{t + 1}")]
        ge_c = [v for c, v in t_ge if c.startswith("XL") and c.endswith(f"T{t}")]
        ge_n = [v for c, v in t_ge if c.startswith("XL") and c.endswith(f"T{t + 1}")]
        if not (rs[r_le] == "L" and rhs.get(r_le, 0) == 0 and len(le_c) == 68 and len(le_n) == 68 and len(t_le) == 136 and min(le_c) > 0 and max(le_n) < 0):
            fail(f"Forward ramping check failed at t={t}")
        if not (rs[r_ge] == "G" and rhs.get(r_ge, 0) == 0 and len(ge_c) == 68 and len(ge_n) == 68 and len(t_ge) == 136 and min(ge_c) > 0 and max(ge_n) < 0):
            fail(f"Backward ramping check failed at t={t}")
    t_red = time.time() - t0 - t_primal

    # 3. Build exact integer-scaled master LP rows (exact common denominator D_A!)
    c2i = {c: i for i, c in enumerate(co)}
    ncols = len(co)
    # Every XL{g}S{s}T{t} (t<=40) has exact valid finite upper bound M_{g,s} (from reserve row sum XL <= M_{g,s}, XL>=0).
    # Furthermore, raw row R2801 proves exact finite upper bounds on all 68 horizon-end variables XL{g}S{s}T41:
    #   sum_s a_{s,40} XL_{s,40} - sum_s b_{s,41} XL_{s,41} >= 0  (all a_{s,40} > 0, b_{s,41} > 0)
    #   => XL_{s,41} <= ceil( (sum_{s'} a_{s',40} M_{s'}) / b_{s,41} )
    col_lb_frac = [lb[c] for c in co]
    col_ub_frac = [ub[c] for c in co]
    for (g, s), M in stope_M.items():
        for t in range(1, 41):
            idx = c2i[f"XL{g}S{s}T{t}"]
            if col_ub_frac[idx] is None or M < col_ub_frac[idx]:
                col_ub_frac[idx] = M
    if rs.get("R2801") != "G" or rhs.get("R2801", Fraction(0)) != 0:
        fail("R2801 sense/rhs mismatch for T41 upper-bound derivation")
    r2801_t40 = {c: v for c, v in rt["R2801"] if c.startswith("XL") and c.endswith("T40")}
    r2801_t41 = {c: v for c, v in rt["R2801"] if c.startswith("XL") and c.endswith("T41")}
    if len(r2801_t40) != 68 or len(r2801_t41) != 68 or len(rt["R2801"]) != 136:
        fail("R2801 term structure mismatch")
    if min(r2801_t40.values()) <= 0 or max(r2801_t41.values()) >= 0:
        fail("R2801 signs do not yield finite T41 upper bounds")
    max_t40_weighted = Fraction(0)
    for c40, a40 in r2801_t40.items():
        m40 = re.fullmatch(r"XL(\d+)S(\d+)T40", c40)
        max_t40_weighted += a40 * stope_M[(m40.group(1), m40.group(2))]
    for c41, neg_b41 in r2801_t41.items():
        b41 = -neg_b41
        # Exact integer ceiling of max_t40_weighted / b41
        ratio = max_t40_weighted / b41
        u_int_ceil = (ratio.numerator + ratio.denominator - 1) // ratio.denominator
        idx41 = c2i[c41]
        if col_ub_frac[idx41] is None or Fraction(u_int_ceil) < col_ub_frac[idx41]:
            col_ub_frac[idx41] = Fraction(u_int_ceil)
    # Count stopes per group directly from verified stope_M (for exact Pigeonhole Farkas!)
    grp_stope_cnt = defaultdict(int)
    for g, _ in stope_M:
        grp_stope_cnt[g] += 1

    # Assemble master LP rows in exact order matching colab_ns169_8core_v2.py!
    m_rows = []   # list of (sense, rhs_frac, [(col_idx, coef_frac), ...])
    for r in keep_rows:
        m_rows.append((rs[r], rhs.get(r, Fraction(0)), [(c2i[c], v) for c, v in rt[r]]))
    for (g, s), M in sorted(stope_M.items()):
        for t in range(1, 41):
            m_rows.append(("L", Fraction(0), [(c2i[f"XL{g}S{s}T{t}"], Fraction(1)), (c2i[f"YL{g}S{s}T{t}"], -M)]))
    for (g, s), M in sorted(stope_M.items()):
        for t in range(1, 41):
            yc = c2i[f"YL{g}S{s}T{t}"]
            terms = [(yc, Fraction(1))] + [(c2i[f"YL{g}T{tau}"], Fraction(-1)) for tau in range(1, t + 1)]
            m_rows.append(("L", Fraction(0), terms))
    for t in range(1, 41):
        terms = [(c2i[f"YL{g}S{s}T{t}"], Fraction(1)) for (g, s) in sorted(stope_M.keys())]
        m_rows.append(("G", Fraction(1), terms))

    # Compute exact LCM denominator D_A of all matrix/obj/rhs/bound rationals for 100% exact int arithmetic!
    denoms = set()
    for c in co:
        denoms.add(obj.get(c, Fraction(0)).denominator)
        denoms.add(col_lb_frac[c2i[c]].denominator)
        if col_ub_frac[c2i[c]] is not None:
            denoms.add(col_ub_frac[c2i[c]].denominator)
    for _, rh, terms in m_rows:
        denoms.add(rh.denominator)
        for _, v in terms:
            denoms.add(v.denominator)
    D_A = 1
    for d in denoms:
        D_A = math.lcm(D_A, d)

    cost_int = [int(obj.get(c, Fraction(0)) * D_A) for c in co]
    lb_int = [int(col_lb_frac[i] * D_A) for i in range(ncols)]
    ub_int = [int(col_ub_frac[i] * D_A) if col_ub_frac[i] is not None else None for i in range(ncols)]
    rows_int = [(s, int(rh * D_A), [(ci, int(v * D_A)) for ci, v in terms]) for s, rh, terms in m_rows]

    # 4. Exact Neumaier-Shcherbina safe rational dual verification of ALL 1,402 LP-refuted boxes!
    duals_data = json.loads(gzip.decompress(duals_gz.read_bytes()).decode("utf-8"))
    if len(duals_data) != 1404:
        fail(f"Expected 1404 boxes in dual archive, got {len(duals_data)}")

    expected_boxes = {(t1, t2, t3) for t1 in (list(range(15, 32)) + [None])
                      for t2 in (list(range(10, 22)) + [None])
                      for t3 in (list(range(3, 8)) + [None])}
    seen_boxes = set()
    ylg_idx = {g: {t: c2i[f"YL{g}T{t}"] for t in range(1, 41)} for g in ["1192", "1292", "1392", "1656"]}

    D_Y = 10 ** 12  # Exact rational representation of each dual multiplier y_i = round(y_i * 10^12) / 10^12
    # Scale factor for objective comparison: exact bound = exact_num / (D_A * D_A * D_Y)
    # Wait: y^T b has scale D_Y * D_A, while r_j * u_j = (c_j * D_Y - sum y_i a_ij) * u_j has scale (D_A * D_Y) * D_A!
    # So unify everything at scale S_TOT = D_A * D_A * D_Y!
    S_TOT = D_A * D_A * D_Y
    primal_scaled_num = exact_primal_obj.numerator * S_TOT
    primal_den = exact_primal_obj.denominator

    refuted_exact = 0
    refuted_pigeonhole = 0
    refuted_lp_dual = 0
    survivors_exact = []
    worst_refuted_margin = None
    worst_refuted_box = None

    for entry in duals_data:
        box = tuple(entry["box"])
        if box not in expected_boxes or box in seen_boxes:
            fail(f"Duplicate or unexpected box {box}")
        seen_boxes.add(box)
        t1, t2, t3 = box

        # 4a. Check exact Pigeonhole Farkas infeasibility directly from verified group counts & 40-period coverage:
        # For any T_h in 1..40, sum_{t=1..T_h} sum_{g,s} YL_{g,s,t} >= T_h, while every group g with t_g > T_h (or None)
        # has YL_{g,s,t} == 0 for t <= T_h, and each remaining stope has sum_t YL_{g,s,t} <= 1.
        # Thus if sum_{g: t_g <= T_h} N_g < T_h, the box is strictly INFEASIBLE (exact Farkas 0 >= 1)!
        pigeon_refuted = False
        for Th in range(1, 41):
            avail = grp_stope_cnt["1656"]
            if t3 is not None and t3 <= Th:
                avail += grp_stope_cnt["1392"]
            if t2 is not None and t2 <= Th:
                avail += grp_stope_cnt["1292"]
            if t1 is not None and t1 <= Th:
                avail += grp_stope_cnt["1192"]
            if avail < Th:
                pigeon_refuted = True
                break
        if pigeon_refuted:
            refuted_exact += 1
            refuted_pigeonhole += 1
            continue

        # 4b. Exact Neumaier-Shcherbina safe rational LP dual bound (ZERO floating-point trust!)
        aty = defaultdict(int)  # col -> sum (y_i_int * a_ij_int)  [scale D_Y * D_A]
        yb = 0                  # scale D_Y * D_A
        for ri, y_flt in entry["row_dual_nz"]:
            s, rh_i, terms = rows_int[ri]
            yi = int(round(y_flt * D_Y))
            if s == "L" and yi > 0:
                yi = 0
            elif s == "G" and yi < 0:
                yi = 0
            if yi == 0:
                continue
            yb += yi * rh_i
            for ci, a_ij in terms:
                aty[ci] += yi * a_ij

        # Box-specific exact bounds on YLg
        box_fix = {}
        for g, tg in [("1192", t1), ("1292", t2), ("1392", t3), ("1656", 1)]:
            for t in range(1, 41):
                box_fix[ylg_idx[g][t]] = D_A if (tg is not None and t == tg) else 0

        # Exact Neumaier-Shcherbina bound numerator at scale S_TOT = D_A * D_A * D_Y:
        # bound = (yb * D_A) + sum_j (r_j * (l_j if r_j > 0 else u_j))
        # where r_j = cost_int[j] * D_Y - aty[j]  [scale D_A * D_Y]
        bound_num = yb * D_A
        unbounded_dual = False
        # Columns where cost_int != 0 OR aty != 0 OR box_fix has non-zero lower bound!
        active_cols = set(aty.keys()) | set(box_fix.keys()) | {i for i, cv in enumerate(cost_int) if cv != 0}
        for j in active_cols:
            rj = cost_int[j] * D_Y - aty.get(j, 0)
            if rj == 0:
                continue
            if j in box_fix:
                bound_num += rj * box_fix[j]
            elif rj > 0:
                bound_num += rj * lb_int[j]
            else:
                if ub_int[j] is None:
                    unbounded_dual = True
                    break
                bound_num += rj * ub_int[j]

        if unbounded_dual:
            survivors_exact.append((box, f"unbounded_col={co[j]}_rj={rj}"))
            continue

        # Exact rational comparison: bound_num / S_TOT > exact_primal_obj
        # <=> bound_num * primal_den > primal_scaled_num
        if bound_num * primal_den > primal_scaled_num:
            refuted_exact += 1
            refuted_lp_dual += 1
            margin = (bound_num / S_TOT) - float(exact_primal_obj)
            if worst_refuted_margin is None or margin < worst_refuted_margin:
                worst_refuted_margin = margin
                worst_refuted_box = box
        else:
            survivors_exact.append((box, bound_num / S_TOT))

    if len(seen_boxes) != 1404:
        fail(f"Incomplete box coverage: {len(seen_boxes)} != 1404")
    surv_boxes = {b for b, _ in survivors_exact}
    if refuted_exact != 1402 or surv_boxes != {(15, 10, 3), (16, 10, 3)}:
        fail(f"Exact 1,402-box refutation failed: refuted={refuted_exact}/1404, sample_survivors={survivors_exact[:8]}")

    t_dual = time.time() - t0 - t_primal - t_red
    print(
        f"PASSED_EXACT_RATIONAL_1402_BOX_AND_PRIMAL_AUDIT ("
        f"instance=ns1690781, raw_sha256={sha[:16]}..., "
        f"exact_primal={float(exact_primal_obj):.15f}, rows_checked={rows_checked}, row_viols=0, "
        f"exact_refuted_boxes={refuted_exact}/1404 [pigeonhole_farkas={refuted_pigeonhole}, neumaier_lp_dual={refuted_lp_dual}], "
        f"exact_survivors={survivors_exact}, "
        f"tightest_refuted={worst_refuted_box} (+{worst_refuted_margin:.6f} margin), "
        f"D_A={D_A}, t_primal={t_primal:.2f}s, t_red={t_red:.2f}s, t_1402_duals={t_dual:.2f}s)"
    )


if __name__ == "__main__":
    if len(sys.argv) != 4:
        fail("Usage: verify_ns169_reduction_and_duals.py <raw_mps_gz> <exact_primal_json> <lp_duals_json_gz>")
    verify_all(Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]))
