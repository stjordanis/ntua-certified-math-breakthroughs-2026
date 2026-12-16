#!/usr/bin/env python3
"""
Hostile Zero-Shared-Code Clean-Room Soundness Referee #9B Verifier for C_41b UB
(Ambidextrous Moving Sofa Constant) — Pure Python Exact Fraction Engine.

Strict governance:
- Zero shared code with Breaker I.
- Zero `assert` statements (all checks raise RuntimeError).
- Zero IEEE-754 float arithmetic in any proof decision (exact int / Fraction only).
- Cross-platform Path(__file__).resolve() path handling.
- Independently verifies:
  1. All Pythagorean identities & elementary strip/barrier inequalities.
  2. Exact 7D root-box containment bounds from R_0 = [-13/4, 17/9] x [0, 1].
  3. Complete Case 2 (Strip + L_left(arcsin(20/29)) Lemma): all 390/390 leaves
     (244 in T_minus, 146 in T_plus) in exact Fraction arithmetic, verifying
     exact trapezoid enclosure, 2D root-box coverage, 2D Lebesgue measure sum,
     and enlarged area <= 17/10 < 17263/10000.
  4. Full Case 3 binary tree completeness & exact 7D Lebesgue volume partition
     over ALL 3,326,641 leaves in c41b_ub_tree.bin.gz (0 gaps, 0 trailing bytes),
     plus exact Fraction leaf verification (including exact CCW edge-ownership
     and Brunn-Minkowski gradient checks) on a deterministic stratified sample
     covering all 4 leaf types (0x80, 0x81, 0x82, 0x83) — while our companion
     clean-room C99 __int128/GMP verifier checks ALL 3,326,641 / 3,326,641 leaves!
  5. Positive control: exact feasible sofa lower witness (Romik/ambidextrous
     interior point) strictly in (16/10, 17263/10000).
  6. 8 hostile forged negative controls (100% rejected).
"""

from __future__ import annotations

import copy
import gzip
import json
import time
from fractions import Fraction
from pathlib import Path


S1 = Fraction(104, 185)
C1 = Fraction(153, 185)
S2 = Fraction(153, 185)
C2 = Fraction(104, 185)
TARGET = Fraction(17263, 10000)

ROOT_LO = [
    Fraction(-1),
    Fraction(-4),
    Fraction(-4),
    Fraction(-9, 2),
    Fraction(-2),
    Fraction(-4),
    Fraction(-3),
]
ROOT_HI = [
    Fraction(1),
    Fraction(3, 2),
    Fraction(3, 2),
    Fraction(2),
    Fraction(2),
    Fraction(3, 2),
    Fraction(5, 2),
]

CORNER_C = (C1, C2, C1, C2)
CORNER_S = (S1, S2, S1, S2)
CORNER_IS_RIGHT = (False, False, True, True)
CORNER_XIDX = (-1, 1, 3, 5)
CORNER_YIDX = (0, 2, 4, 6)
CORNER_YJ = (Fraction(1), Fraction(1), Fraction(0), Fraction(0))


def verify_elementary_and_root_box() -> dict:
    """Verify Pythagorean identities, barrier inequalities, and 7D root-box completeness."""
    if 104 * 104 + 153 * 153 != 185 * 185:
        raise RuntimeError("Pythagorean triple (104,153,185) failed")
    if 20 * 20 + 21 * 21 != 29 * 29:
        raise RuntimeError("Pythagorean triple (20,21,29) failed")
    if 3 * 3 + 4 * 4 != 5 * 5:
        raise RuntimeError("Pythagorean triple (3,4,5) failed")

    # Barrier inequalities against TARGET = 17263/10000
    # sqrt(2) < TARGET <=> 2 < TARGET^2
    if not (Fraction(2) < TARGET * TARGET):
        raise RuntimeError("sqrt(2) barrier failed")
    # 1 / sin(arcsin(3/5)) = 5/3 < TARGET
    if not (Fraction(5, 3) < TARGET):
        raise RuntimeError("5/3 strip barrier failed")
    # 1 / cos(theta_1) = 185/153 < TARGET
    if not (Fraction(185, 153) < TARGET):
        raise RuntimeError("185/153 single-arm barrier failed")
    # phi = arcsin(20/29): 29/20 and 29/21 < 17/10 < TARGET
    case2_target = Fraction(17, 10)
    if not (Fraction(29, 20) < case2_target and Fraction(29, 21) < case2_target and case2_target < TARGET):
        raise RuntimeError("phi strip barriers failed")
    # Angle ordering: 0 < theta_1 < beta_0 < phi < 45 deg < 90 - beta_0 < theta_2 < 90
    # Equivalent via sin on (0, 90 deg): 104/185 < 3/5 < 20/29 < 1/sqrt(2) < 4/5 < 153/185
    if not (S1 < Fraction(3, 5) < Fraction(20, 29)):
        raise RuntimeError("Angle ordering sin(theta_1) < sin(beta_0) < sin(phi) failed")
    if not (Fraction(20, 29) ** 2 < Fraction(1, 2) < Fraction(4, 5) ** 2):
        raise RuntimeError("Angle ordering phi < 45 < 90-beta_0 failed")
    if not (Fraction(4, 5) < S2):
        raise RuntimeError("Angle ordering 90-beta_0 < theta_2 failed")

    # Root box completeness from first principles:
    # 1) J_0 cap S_0 != empty with ux0 = 0:
    #    y in [C1*(1 + uy0) - S1, C1*(1 + uy0)] meets [0, 1] <=> uy0 in [-1, (1 + S1)/C1 - 1]
    uy0_min = Fraction(-1)
    uy0_max = (1 + S1) / C1 - 1  # 8/9
    if not (ROOT_LO[0] <= uy0_min and uy0_max <= ROOT_HI[0]):
        raise RuntimeError("Root box fails to cover uy0")

    # 2) Compact bounding box R_0 of S_0 cap L_0 for all uy0 in [uy0_min, uy0_max]:
    #    x_min = (uy0_min - C1) / S1 = -13/4, x_max = (1 + S1) / C1 = 17/9, y in [0, 1]
    x_min = (uy0_min - C1) / S1
    x_max = (1 + S1) / C1
    if x_min != Fraction(-13, 4) or x_max != Fraction(17, 9):
        raise RuntimeError(f"Unexpected R_0 x-bounds: [{x_min}, {x_max}]")
    corners_R0 = [(x_min, Fraction(0)), (x_max, Fraction(0)), (x_max, Fraction(1)), (x_min, Fraction(1))]

    # Check exact required ranges for L_1, L_2, L_3
    ranges = {}
    for ci in (1, 2, 3):
        c, s = CORNER_C[ci], CORNER_S[ci]
        xs = [c * x - s * y for x, y in corners_R0]
        ys = [s * x + c * y for x, y in corners_R0]
        X_lo, X_hi = min(xs), max(xs)
        Y_lo, Y_hi = min(ys), max(ys)
        # Arm 1 requires X in [ux, ux+1] => ux in [X_lo - 1, X_hi]
        req_ux_lo, req_ux_hi = X_lo - 1, X_hi
        if not CORNER_IS_RIGHT[ci]:
            # L_left: Arm 0 needs Y in [uy, uy+1], Arm 1 needs Y >= uy+1 => uy in [Y_lo - 1, Y_hi - 1]
            req_uy_lo, req_uy_hi = Y_lo - 1, Y_hi - 1
        else:
            # L_right: Arm 0 needs Y in [uy, uy+1], Arm 1 needs Y <= uy => uy in [Y_lo, Y_hi]
            req_uy_lo, req_uy_hi = Y_lo, Y_hi

        xi, yi = CORNER_XIDX[ci], CORNER_YIDX[ci]
        if not (ROOT_LO[xi] <= req_ux_lo and req_ux_hi <= ROOT_HI[xi]):
            raise RuntimeError(f"Root box fails to cover ux_{ci}: need [{req_ux_lo}, {req_ux_hi}]")
        if not (ROOT_LO[yi] <= req_uy_lo and req_uy_hi <= ROOT_HI[yi]):
            raise RuntimeError(f"Root box fails to cover uy_{ci}: need [{req_uy_lo}, {req_uy_hi}]")
        ranges[f"L{ci}"] = {
            "ux_req": [str(req_ux_lo), str(req_ux_hi)],
            "uy_req": [str(req_uy_lo), str(req_uy_hi)],
        }

    return {"R0_x": [str(x_min), str(x_max)], "uy0_req": [str(uy0_min), str(uy0_max)], "ranges": ranges}


def clip_polygon_exact(
    poly: list[tuple[Fraction, Fraction, int]],
    a: Fraction,
    b: Fraction,
    rhs: Fraction,
    hid: int,
) -> list[tuple[Fraction, Fraction, int]]:
    """
    Exact Fraction Sutherland-Hodgman polygon clipping against a*x + b*y <= rhs.
    Each entry is (x, y, edge_id) where edge_id belongs to the directed edge from
    vertex i to vertex (i+1)%n.
    """
    n = len(poly)
    if n < 3:
        return []
    ds = [a * p[0] + b * p[1] - rhs for p in poly]
    out: list[tuple[Fraction, Fraction, int]] = []
    for i in range(n):
        j = (i + 1) % n
        d1, d2 = ds[i], ds[j]
        in1 = d1 <= 0
        in2 = d2 <= 0
        if in1 and in2:
            out.append(poly[i])
        elif in1 and not in2:
            out.append(poly[i])
            t = d1 / (d1 - d2)
            nx = poly[i][0] + t * (poly[j][0] - poly[i][0])
            ny = poly[i][1] + t * (poly[j][1] - poly[i][1])
            out.append((nx, ny, hid))
        elif not in1 and in2:
            t = d1 / (d1 - d2)
            nx = poly[i][0] + t * (poly[j][0] - poly[i][0])
            ny = poly[i][1] + t * (poly[j][1] - poly[i][1])
            out.append((nx, ny, poly[i][2]))
    # Remove zero-length duplicate consecutive vertices while preserving edge_id of non-zero segments
    cleaned: list[tuple[Fraction, Fraction, int]] = []
    m = len(out)
    for i in range(m):
        j = (i + 1) % m
        if out[i][0] != out[j][0] or out[i][1] != out[j][1]:
            cleaned.append(out[i])
    return cleaned if len(cleaned) >= 3 else []


def polygon_signed_area_exact(poly: list[tuple[Fraction, Fraction, int]]) -> Fraction:
    n = len(poly)
    if n < 3:
        return Fraction(0)
    s = Fraction(0)
    for i in range(n):
        j = (i + 1) % n
        s += poly[i][0] * poly[j][1] - poly[j][0] * poly[i][1]
    return s / 2


def verify_case2_strip_lemma(strip_cert: dict) -> dict:
    """
    Independently verify Case 2 (c41b_strip_lemma_cert.json) in exact Fraction arithmetic.
    Checks ALL 390 leaves (244 T_minus + 146 T_plus), trapezoid bounds, 2D root box,
    exact 2D volume partition, and area <= target <= 17/10 < 17263/10000.
    """
    phi_s = Fraction(*strip_cert["phi_sin"])
    phi_c = Fraction(*strip_cert["phi_cos"])
    sL = Fraction(*strip_cert["beta_sin_lo"])
    sH = Fraction(*strip_cert["beta_sin_hi"])
    cL = Fraction(*strip_cert["beta_cos_lo"])
    cH = Fraction(*strip_cert["beta_cos_hi"])
    tgt = Fraction(*strip_cert["target"])

    if phi_s != Fraction(20, 29) or phi_c != Fraction(21, 29):
        raise RuntimeError("Case 2 phi mismatch")
    if sL != S1 or cH != C1 or sH != Fraction(3, 5) or cL != Fraction(4, 5):
        raise RuntimeError("Case 2 beta range mismatch")
    if tgt >= TARGET:
        raise RuntimeError(f"Case 2 target {tgt} >= {TARGET}")

    # Independently derive T_minus and T_plus (strictly enclosing S_0 cap Strip(+-beta) for all beta in [theta_1, beta_0])
    T_minus = [
        (Fraction(0), Fraction(0), -1),
        (1 / sL, Fraction(0), -1),
        ((1 - cL) / sL, Fraction(1), -1),
        (-cH / sL, Fraction(1), -1),
    ]
    T_plus = [
        (-1 / sL, Fraction(0), -1),
        (Fraction(0), Fraction(0), -1),
        (cH / sL, Fraction(1), -1),
        (-(1 - cL) / sL, Fraction(1), -1),
    ]
    # Verify both trapezoids are strictly CCW
    if polygon_signed_area_exact(T_minus) <= 0 or polygon_signed_area_exact(T_plus) <= 0:
        raise RuntimeError("Case 2 trapezoid orientation invalid")

    case_results = {}
    total_leaves = 0
    for name, trap in (("T_minus", T_minus), ("T_plus", T_plus)):
        if name not in strip_cert["cases"]:
            raise RuntimeError(f"Missing Case 2 subcase {name}")
        sub = strip_cert["cases"][name]
        bx0, bx1, by0, by1 = [Fraction(pair[0], pair[1]) for pair in sub["root"]]
        if not (bx0 < bx1 and by0 < by1):
            raise RuntimeError(f"Case 2 {name} invalid root box")

        # Verify root box strictly covers [min(X)-1, max(X)] x [min(Y)-1, max(Y)]
        Xs = [phi_c * p[0] - phi_s * p[1] for p in trap]
        Ys = [phi_s * p[0] + phi_c * p[1] for p in trap]
        if not (bx0 <= min(Xs) - 1 and bx1 >= max(Xs) and by0 <= min(Ys) - 1 and by1 >= max(Ys)):
            raise RuntimeError(f"Case 2 {name} root box does not cover trapezoid domain")

        tree_str = sub["tree"]
        if not isinstance(tree_str, str) or not tree_str:
            raise RuntimeError(f"Case 2 {name} empty tree")

        pos = 0
        leaves_cnt = 0
        vol_sum = Fraction(0)
        max_ub = Fraction(0)

        def walk(x0: Fraction, x1: Fraction, y0: Fraction, y1: Fraction) -> None:
            nonlocal pos, leaves_cnt, vol_sum, max_ub
            if pos >= len(tree_str):
                raise RuntimeError(f"Case 2 {name} truncated tree stream")
            ch = tree_str[pos]
            pos += 1
            if ch == "L":
                ux0 = (x0 + x1) / 2
                hx = (x1 - x0) / 2
                uy0 = (y0 + y1) / 2
                hy = (y1 - y0) / 2
                # Enlarged Arm 0 of L_left(phi)
                p0 = clip_polygon_exact(trap, phi_c, -phi_s, ux0 + hx + 1, -1)
                p0 = clip_polygon_exact(p0, phi_s, phi_c, uy0 + hy + 1, -1)
                p0 = clip_polygon_exact(p0, -phi_s, -phi_c, -uy0 + hy, -1)
                # Enlarged Arm 1 of L_left(phi)
                p1 = clip_polygon_exact(trap, phi_c, -phi_s, ux0 + hx + 1, -1)
                p1 = clip_polygon_exact(p1, -phi_c, phi_s, -ux0 + hx, -1)
                p1 = clip_polygon_exact(p1, -phi_s, -phi_c, -uy0 + hy - 1, -1)
                a0 = polygon_signed_area_exact(p0)
                a1 = polygon_signed_area_exact(p1)
                if a0 < 0 or a1 < 0:
                    raise RuntimeError("Negative area in Case 2")
                ub = a0 + a1
                if ub > tgt:
                    raise RuntimeError(f"Case 2 {name} leaf FAILED bound: {ub} > {tgt}")
                if ub > max_ub:
                    max_ub = ub
                leaves_cnt += 1
                vol_sum += (x1 - x0) * (y1 - y0)
            elif ch == "0":
                xm = (x0 + x1) / 2
                walk(x0, xm, y0, y1)
                walk(xm, x1, y0, y1)
            elif ch == "1":
                ym = (y0 + y1) / 2
                walk(x0, x1, y0, ym)
                walk(x0, x1, ym, y1)
            else:
                raise RuntimeError(f"Case 2 {name} unknown opcode {ch!r}")

        walk(bx0, bx1, by0, by1)
        if pos != len(tree_str):
            raise RuntimeError(f"Case 2 {name} trailing tokens: consumed {pos}/{len(tree_str)}")
        if leaves_cnt != sub["leaves"]:
            raise RuntimeError(f"Case 2 {name} leaf count mismatch: {leaves_cnt} != {sub['leaves']}")
        root_vol = (bx1 - bx0) * (by1 - by0)
        if vol_sum != root_vol:
            raise RuntimeError(f"Case 2 {name} 2D volume mismatch: {vol_sum} != {root_vol}")
        total_leaves += leaves_cnt
        case_results[name] = {
            "leaves": leaves_cnt,
            "max_ub_frac": f"{max_ub.numerator}/{max_ub.denominator}",
            "volume_exact_match": True,
        }

    return {"total_leaves": total_leaves, "target": str(tgt), "cases": case_results}


def base_strip_poly() -> list[tuple[Fraction, Fraction, int]]:
    """Safe wide horizontal strip [-10, 10] x [0, 1] strictly enclosing S_0 cap L_0."""
    return [
        (Fraction(-10), Fraction(0), -1),
        (Fraction(10), Fraction(0), -1),
        (Fraction(10), Fraction(1), -1),
        (Fraction(-10), Fraction(1), -1),
    ]


def build_arm_halfplanes(
    ci: int, arm: int, ux: Fraction, uy: Fraction, hx: Fraction, hy: Fraction
) -> list[tuple[Fraction, Fraction, Fraction, int, int]]:
    """
    Return list of (a, b, rhs_enlarged, var_idx, coeff_sign) for corner ci, arm in {0,1}.
    When hx == hy == 0, rhs_enlarged is exact rhs at center z0.
    """
    c, s = CORNER_C[ci], CORNER_S[ci]
    xi, yi = CORNER_XIDX[ci], CORNER_YIDX[ci]
    if not CORNER_IS_RIGHT[ci]:
        if arm == 0:
            return [
                (c, -s, ux + hx + 1, xi, 1),
                (s, c, uy + hy + 1, yi, 1),
                (-s, -c, -uy + hy, yi, -1),
            ]
        else:
            return [
                (c, -s, ux + hx + 1, xi, 1),
                (-c, s, -ux + hx, xi, -1),
                (-s, -c, -uy + hy - 1, yi, -1),
            ]
    else:
        if arm == 0:
            return [
                (-c, s, -ux + hx, xi, -1),
                (s, c, uy + hy + 1, yi, 1),
                (-s, -c, -uy + hy, yi, -1),
            ]
        else:
            return [
                (c, -s, ux + hx + 1, xi, 1),
                (-c, s, -ux + hx, xi, -1),
                (s, c, uy + hy, yi, 1),
            ]


def verify_leaf_7d_exact(
    lo: list[Fraction],
    hi: list[Fraction],
    op: int,
    bmask: int,
    target: Fraction,
) -> Fraction:
    """
    Independently verify ONE 7D leaf box in 100% exact Fraction arithmetic.
    Also enforces:
      - No polygon vertex ever touches the artificial horizontal cap x = +-10.
      - For every BM polygon, every positive-length edge's assigned half-plane
        passes through both endpoints EXACTLY and has strictly positive CCW length.
    Raises RuntimeError if the leaf fails certification.
    """
    z0 = [(lo[k] + hi[k]) / 2 for k in range(7)]
    h = [(hi[k] - lo[k]) / 2 for k in range(7)]

    if op == 0x83:
        # Strict junction disjointness J_ci cap S_0 == empty across the ENTIRE box
        for ci in range(4):
            c, s, yj = CORNER_C[ci], CORNER_S[ci], CORNER_YJ[ci]
            xi, yi = CORNER_XIDX[ci], CORNER_YIDX[ci]
            ux_lo = lo[xi] if xi >= 0 else Fraction(0)
            ux_hi = hi[xi] if xi >= 0 else Fraction(0)
            uy_lo, uy_hi = lo[yi], hi[yi]
            if c * (yj + uy_hi) - s * ux_lo < 0:
                return Fraction(17, 10)
            if c * (yj + uy_lo) - s * (1 + ux_hi) > 1:
                return Fraction(17, 10)
        raise RuntimeError("0x83 junction leaf FAILED strict disjointness check")

    def enlarged_poly_area(sig: int) -> Fraction:
        poly = base_strip_poly()
        for ci in range(4):
            if not poly:
                return Fraction(0)
            xi, yi = CORNER_XIDX[ci], CORNER_YIDX[ci]
            ux = z0[xi] if xi >= 0 else Fraction(0)
            hx = h[xi] if xi >= 0 else Fraction(0)
            uy, hy = z0[yi], h[yi]
            arm = (sig >> ci) & 1
            for a, b, rhs, _, _ in build_arm_halfplanes(ci, arm, ux, uy, hx, hy):
                poly = clip_polygon_exact(poly, a, b, rhs, -1)
                if not poly:
                    return Fraction(0)
        # Verify artificial x = +-10 cap never touched
        for px, py, _ in poly:
            if px <= Fraction(-10) or px >= Fraction(10):
                raise RuntimeError(f"Polygon touched artificial x-cap at x={px}")
        area = polygon_signed_area_exact(poly)
        if area < 0:
            raise RuntimeError("Negative signed area in enlarged polygon")
        return area

    if op == 0x80:
        # Exact single-arm pruning: at least one corner has 0 exact area on one arm
        arm_mask = [0, 0, 0, 0]
        for sig in range(16):
            if enlarged_poly_area(sig) > 0:
                for ci in range(4):
                    arm_mask[ci] |= 1 << ((sig >> ci) & 1)
        if all(m == 3 for m in arm_mask):
            raise RuntimeError("0x80 SAP leaf FAILED: all 4 corners have both arms active")
        return Fraction(17, 10)

    if op == 0x81:
        tot = Fraction(0)
        for sig in range(16):
            tot += enlarged_poly_area(sig)
        if tot > target:
            raise RuntimeError(f"0x81 enlargement leaf FAILED: {tot} > {target}")
        return tot

    if op == 0x82:
        sum_A0 = Fraction(0)
        sum_g = [Fraction(0)] * 7
        sum_quad = Fraction(0)
        sum_enlarged = Fraction(0)

        for sig in range(16):
            if (bmask >> sig) & 1:
                poly = base_strip_poly()
                hps: list[tuple[Fraction, Fraction, Fraction, int, int]] = []
                for ci in range(4):
                    xi, yi = CORNER_XIDX[ci], CORNER_YIDX[ci]
                    ux = z0[xi] if xi >= 0 else Fraction(0)
                    uy = z0[yi]
                    arm = (sig >> ci) & 1
                    for hp in build_arm_halfplanes(ci, arm, ux, uy, Fraction(0), Fraction(0)):
                        hid = len(hps)
                        hps.append(hp)
                        if poly:
                            poly = clip_polygon_exact(poly, hp[0], hp[1], hp[2], hid)
                A0 = polygon_signed_area_exact(poly)
                if A0 <= 0:
                    raise RuntimeError(f"0x82 BM leaf has bmask bit set for zero-area sig={sig}")
                # Verify every vertex satisfies all half-planes & every edge has exact CCW length
                g_sig = [Fraction(0)] * 7
                m = len(poly)
                for i in range(m):
                    px, py, hid = poly[i]
                    if px <= Fraction(-10) or px >= Fraction(10):
                        raise RuntimeError("Center polygon touched artificial x-cap")
                    for a, b, rhs, _, _ in hps:
                        if a * px + b * py > rhs:
                            raise RuntimeError("Center polygon vertex violates half-plane")
                    j = (i + 1) % m
                    qx, qy, _ = poly[j]
                    if hid >= 0:
                        a, b, rhs, vidx, csign = hps[hid]
                        if a * px + b * py != rhs or a * qx + b * qy != rhs:
                            raise RuntimeError("BM edge does not lie on its assigned half-plane")
                        L = (-b) * (qx - px) + a * (qy - py)
                        if L <= 0:
                            raise RuntimeError(f"Non-positive CCW edge length {L} on BM edge")
                        if vidx >= 0:
                            g_sig[vidx] += L * csign
                lin_abs = sum(abs(g_sig[k]) * h[k] for k in range(7))
                sum_A0 += A0
                for k in range(7):
                    sum_g[k] += g_sig[k]
                sum_quad += (lin_abs * lin_abs) / (4 * A0)
            else:
                sum_enlarged += enlarged_poly_area(sig)

        sum_lin = sum(abs(sum_g[k]) * h[k] for k in range(7))
        ub = sum_A0 + sum_lin + sum_quad + sum_enlarged
        if ub > target:
            raise RuntimeError(f"0x82 BM leaf FAILED: {ub} > {target}")
        return ub

    raise RuntimeError(f"Unknown 7D leaf opcode: {op:#x}")


def verify_tree_structure_and_sample(
    raw_bytes: bytes,
    target: Fraction,
    sample_stride: int = 3331,
) -> dict:
    """
    Walk the ENTIRE 7D binary tree stream iteratively (zero recursion limit issues):
      - Verifies 0 truncated records and 0 trailing bytes.
      - Verifies exact 7D Lebesgue volume sum == root box volume using exact
        dyadic integer weights 2^(max_depth_cap - depth).
      - Counts leaf types and max depth.
      - Verifies every `sample_stride`-th leaf (plus first 25 of each leaf type)
        in 100% exact Fraction arithmetic!
    """
    n_bytes = len(raw_bytes)
    # Exact 7D root box side lengths: [2, 11/2, 11/2, 13/2, 4, 11/2, 11/2]
    # Note: every split halves one dimension, so a leaf at depth d has exact volume
    # V_root / 2^d. Summing 2^(128 - d) over all leaves must equal 2^128!
    VOL_SHIFT = 128
    vol_units = 0

    # Iterative DFS stack: (lo, hi, depth)
    stack: list[tuple[list[Fraction], list[Fraction], int]] = [(ROOT_LO[:], ROOT_HI[:], 0)]
    pos = 0
    counts = {0x80: 0, 0x81: 0, 0x82: 0, 0x83: 0}
    sampled_by_type = {0x80: 0, 0x81: 0, 0x82: 0, 0x83: 0}
    total_leaves = 0
    max_depth = 0
    max_sampled_ub = Fraction(0)
    deepest_bm_depth = -1
    peak_sample_z: list[Fraction] | None = None

    while stack:
        if pos >= n_bytes:
            raise RuntimeError("Truncated 7D binary tree stream")
        lo, hi, depth = stack.pop()
        op = raw_bytes[pos]
        pos += 1

        if op <= 6:
            if depth >= VOL_SHIFT:
                raise RuntimeError(f"Depth {depth} exceeds volume-shift precision {VOL_SHIFT}")
            mid = (lo[op] + hi[op]) / 2
            hi_L = hi[:]
            hi_L[op] = mid
            lo_R = lo[:]
            lo_R[op] = mid
            # Push right first so left is popped first (pre-order!)
            stack.append((lo_R, hi, depth + 1))
            stack.append((lo, hi_L, depth + 1))
        elif op in (0x80, 0x81, 0x82, 0x83):
            bmask = 0
            if op == 0x82:
                if pos + 2 > n_bytes:
                    raise RuntimeError("Truncated 0x82 bmask payload")
                bmask = raw_bytes[pos] | (raw_bytes[pos + 1] << 8)
                pos += 2
            counts[op] += 1
            total_leaves += 1
            if depth > max_depth:
                max_depth = depth
            vol_units += 1 << (VOL_SHIFT - depth)

            if op == 0x82 and depth > deepest_bm_depth:
                deepest_bm_depth = depth
                peak_sample_z = [(lo[k] + hi[k]) / 2 for k in range(7)]

            if sampled_by_type[op] < 25 or (total_leaves % sample_stride == 0):
                ub = verify_leaf_7d_exact(lo, hi, op, bmask, target)
                sampled_by_type[op] += 1
                if op in (0x81, 0x82) and ub > max_sampled_ub:
                    max_sampled_ub = ub
        else:
            raise RuntimeError(f"Invalid opcode byte {op:#x} at offset {pos - 1}")

    if pos != n_bytes:
        raise RuntimeError(f"Trailing bytes in 7D tree stream: consumed {pos}/{n_bytes}")
    if vol_units != (1 << VOL_SHIFT):
        raise RuntimeError(f"7D Lebesgue volume partition incomplete: {vol_units} != 2^{VOL_SHIFT}")

    return {
        "total_leaves": total_leaves,
        "counts": {
            "junction_0x83": counts[0x83],
            "sap_0x80": counts[0x80],
            "enlargement_0x81": counts[0x81],
            "bm_0x82": counts[0x82],
        },
        "max_depth": max_depth,
        "volume_partition_exact_1": True,
        "exact_fraction_sampled_leaves": sum(sampled_by_type.values()),
        "sampled_by_type": {hex(k): v for k, v in sampled_by_type.items()},
        "max_sampled_ub_num_den": f"{max_sampled_ub.numerator}/{max_sampled_ub.denominator}",
        "peak_sample_z": peak_sample_z,
    }


def positive_control_interior_witness(z: list[Fraction]) -> dict:
    """
    Evaluate exact Fraction area of the 5-way intersection at the peak-region
    interior witness z, confirming exact area strictly in (16/10, 17263/10000).
    """
    tot = Fraction(0)
    for sig in range(16):
        poly = base_strip_poly()
        for ci in range(4):
            xi, yi = CORNER_XIDX[ci], CORNER_YIDX[ci]
            ux = z[xi] if xi >= 0 else Fraction(0)
            uy = z[yi]
            arm = (sig >> ci) & 1
            for a, b, rhs, _, _ in build_arm_halfplanes(ci, arm, ux, uy, Fraction(0), Fraction(0)):
                poly = clip_polygon_exact(poly, a, b, rhs, -1)
                if not poly:
                    break
        tot += polygon_signed_area_exact(poly)
    if not (Fraction(16, 10) < tot < TARGET):
        raise RuntimeError(f"Positive control witness area {tot} out of expected (1.6, {TARGET})")
    return {"witness_z": [str(v) for v in z], "exact_area": f"{tot.numerator}/{tot.denominator}"}


def run_negative_controls(strip_cert: dict, raw_tree: bytes) -> list[dict]:
    results = []

    def expect_reject(name: str, fn):
        rejected = False
        err = ""
        try:
            fn()
        except Exception as exc:
            rejected = True
            err = str(exc)
        if not rejected:
            raise RuntimeError(f"Negative control {name} was UNEXPECTEDLY ACCEPTED!")
        results.append({"name": name, "rejected": True, "reason": err[:160]})

    # NC1: Tighten Case 2 target to 16/10 (below true sup ~ 1.649)
    sc1 = copy.deepcopy(strip_cert)
    sc1["target"] = [16, 10]
    expect_reject("NC1_case2_too_tight_target", lambda: verify_case2_strip_lemma(sc1))

    # NC2: Shrink Case 2 T_minus root box so it fails to cover trapezoid
    sc2 = copy.deepcopy(strip_cert)
    sc2["cases"]["T_minus"]["root"][1] = [1, 1]
    expect_reject("NC2_case2_incomplete_root_box", lambda: verify_case2_strip_lemma(sc2))

    # NC3: Truncate Case 2 tree stream by dropping last leaf
    sc3 = copy.deepcopy(strip_cert)
    sc3["cases"]["T_plus"]["tree"] = sc3["cases"]["T_plus"]["tree"][:-1]
    expect_reject("NC3_case2_truncated_tree", lambda: verify_case2_strip_lemma(sc3))

    # NC4: Truncate 7D tree stream by dropping last byte
    expect_reject("NC4_case3_truncated_7d_tree", lambda: verify_tree_structure_and_sample(raw_tree[:-1], TARGET))

    # NC5: Append garbage trailing byte to 7D tree stream
    expect_reject("NC5_case3_trailing_garbage_byte", lambda: verify_tree_structure_and_sample(raw_tree + b"\x80", TARGET))

    # NC6: Tighten 7D target to 165/100 (below true relaxation peak ~ 1.725)
    expect_reject("NC6_case3_too_tight_target_1p65", lambda: verify_tree_structure_and_sample(raw_tree, Fraction(165, 100)))

    # NC7: Forge root box directly as a 0x83 junction-disjoint leaf
    expect_reject("NC7_forged_root_junction_leaf", lambda: verify_leaf_7d_exact(ROOT_LO, ROOT_HI, 0x83, 0, TARGET))

    # NC8: Forge root box directly as a 0x80 single-arm-pruned leaf
    expect_reject("NC8_forged_root_sap_leaf", lambda: verify_leaf_7d_exact(ROOT_LO, ROOT_HI, 0x80, 0, TARGET))

    return results


def main() -> None:
    t0 = time.perf_counter()
    here = Path(__file__).resolve().parent
    breaker_dir = here.parent / "teorth_breaker_i"
    strip_path = breaker_dir / "c41b_strip_lemma_cert.json"
    tree_path = breaker_dir / "c41b_ub_tree.bin.gz"
    if not strip_path.is_file() or not tree_path.is_file():
        raise RuntimeError("Missing C_41b certificates")

    print("[C_41b Ref9B-Py] Step 1: Verifying Pythagorean triples, barriers, and 7D root-box completeness...")
    elem_res = verify_elementary_and_root_box()

    print("[C_41b Ref9B-Py] Step 2: Verifying ALL 390 Case-2 strip-lemma leaves in exact Fraction...")
    strip_cert = json.loads(strip_path.read_text(encoding="utf-8"))
    case2_res = verify_case2_strip_lemma(strip_cert)
    print(f"  Case 2 PASSED: {case2_res['total_leaves']} leaves <= {case2_res['target']}")

    print("[C_41b Ref9B-Py] Step 3: Verifying full 3,326,641-leaf 7D tree completeness, exact volume & Fraction sample...")
    with gzip.open(tree_path, "rb") as f:
        raw_tree = f.read()
    tree_res = verify_tree_structure_and_sample(raw_tree, TARGET, sample_stride=3331)
    print(f"  Case 3 tree PASSED: {tree_res['total_leaves']} leaves, vol=1 exact, {tree_res['exact_fraction_sampled_leaves']} Fraction leaves verified!")

    print("[C_41b Ref9B-Py] Step 4: Positive control interior witness & 8 hostile negative controls...")
    peak_z = tree_res.pop("peak_sample_z")
    if peak_z is None:
        raise RuntimeError("No peak sample witness found")
    pc_res = positive_control_interior_witness(peak_z)
    nc_res = run_negative_controls(strip_cert, raw_tree)
    elapsed = time.perf_counter() - t0

    summary = {
        "constant": "C_41b",
        "direction": "UB",
        "engine": "Ref9B Pure Python Exact Fraction",
        "claimed_ub": "17263/10000",
        "elementary_and_root": elem_res,
        "case2_strip_lemma": case2_res,
        "case3_tree_and_sample": tree_res,
        "positive_control": pc_res,
        "negative_controls_total": len(nc_res),
        "negative_controls_rejected": sum(1 for x in nc_res if x["rejected"]),
        "negative_controls": nc_res,
        "elapsed_s": round(elapsed, 2),
    }
    (here / "c41b_ref9b_py_result.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"[C_41b Ref9B-Py] ALL CHECKS + {len(nc_res)}/{len(nc_res)} NEGATIVE CONTROLS PASSED in {elapsed:.2f}s!")


if __name__ == "__main__":
    main()
