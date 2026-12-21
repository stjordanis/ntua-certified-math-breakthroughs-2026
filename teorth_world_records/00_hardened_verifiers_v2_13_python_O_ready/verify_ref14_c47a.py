#!/usr/bin/env python3
"""
Hostile Referee #14 Clean-Room Engine-3 Verifier for C_47a LB (WR #54):
  Centered 2D Square Hardy-Littlewood Maximal Constant C_47a > 17074484668471/10^13.

ZERO shared code with Hunter Delta's Engine 1 or Engine 2:
  - Uses 2D spatial bucket grid over exact integer coordinates (NO Fenwick tree!) to compute
    exact periodic atom mass inside every closed witness box, plus direct O(N) brute-force
    cross-check on 500 witness boxes.
  - Uses clean-room interval-merging scanline in BOTH X and Y directions (NO segment tree!)
    to compute exact union area of all 27,740 witness rectangles.
  - Zero floats, zero ast.Assert, zero eval/exec/pickle/shell=True, zero hardcoded paths.
  - Verifies exact N x N finite smeared L^1(R^2) tiling & smearing inequalities from scratch.
"""
from __future__ import annotations

import hashlib
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path


class Ref14Error(ValueError):
    """Explicit clean-room verification failure (active under python -O)."""


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise Ref14Error(msg)


def reject_float(tok: str):
    raise Ref14Error(f"Forbidden JSON float token: {tok}")


def parse_q(val, name: str) -> Fraction:
    must(isinstance(val, str) and len(val) > 0, f"{name}: expected non-empty rational string")
    for ch in (".", "e", "E", " ", "\t", "\n", "\r", "+", "_"):
        must(ch not in val, f"{name}: forbidden char {ch!r} in {val!r}")
    if "/" in val:
        parts = val.split("/")
        must(len(parts) == 2 and parts[0] != "" and parts[1] != "", f"{name}: malformed fraction {val!r}")
        p = int(parts[0])
        q = int(parts[1])
        must(q > 0, f"{name}: non-positive denominator {q}")
        return Fraction(p, q)
    return Fraction(int(val), 1)


def parse_i(val, name: str) -> int:
    must(type(val) is int, f"{name}: expected int, got {type(val).__name__}")
    return val


def exact_keys(d: dict, keys: set[str], name: str) -> None:
    must(isinstance(d, dict), f"{name}: expected dict")
    got = set(d.keys())
    must(got == keys, f"{name}: key mismatch missing={sorted(keys - got)} extra={sorted(got - keys)}")


def dec_floor(f: Fraction, digits: int) -> str:
    sc = 10 ** digits
    v = (f.numerator * sc) // f.denominator
    return f"{v // sc}.{v % sc:0{digits}d}"


def periodic_box_masses_grid(
    boxes: list[tuple[int, int, int, int]],
    pts: list[tuple[int, int, int]],
    Px_i: int,
    Py_i: int,
) -> tuple[list[int], int]:
    """Completely independent 2D bucket-grid exact box mass evaluator (zero Fenwick trees)."""
    min_x = min(b[0] for b in boxes)
    max_x = max(b[1] for b in boxes)
    min_y = min(b[2] for b in boxes)
    max_y = max(b[3] for b in boxes)

    # Enumerate all periodic copies of atoms falling inside the bounding rectangle
    # Use conservative tile bounds [kx_lo..kx_hi], [ky_lo..ky_hi]
    kx_lo = (min_x // Px_i) - 1
    kx_hi = (max_x // Px_i) + 1
    ky_lo = (min_y // Py_i) - 1
    ky_hi = (max_y // Py_i) + 1

    # Bucket grid: divide bounding box into G x G uniform integer cells
    G = 128
    span_x = max(1, max_x - min_x + 1)
    span_y = max(1, max_y - min_y + 1)
    cell_x = (span_x + G - 1) // G
    cell_y = (span_y + G - 1) // G

    grid: list[list[list[tuple[int, int, int]]]] = [[[] for _ in range(G + 1)] for _ in range(G + 1)]
    cell_mass: list[list[int]] = [[0] * (G + 1) for _ in range(G + 1)]
    all_periodic: list[tuple[int, int, int]] = []

    for ax, ay, am in pts:
        for kx in range(kx_lo, kx_hi + 1):
            px = ax + kx * Px_i
            if px < min_x or px > max_x:
                continue
            gx = (px - min_x) // cell_x
            for ky in range(ky_lo, ky_hi + 1):
                py = ay + ky * Py_i
                if py < min_y or py > max_y:
                    continue
                gy = (py - min_y) // cell_y
                grid[gx][gy].append((px, py, am))
                cell_mass[gx][gy] += am
                all_periodic.append((px, py, am))

    masses = [0] * len(boxes)
    for idx, (x0, x1, y0, y1) in enumerate(boxes):
        gx0 = (x0 - min_x) // cell_x
        gx1 = (x1 - min_x) // cell_x
        gy0 = (y0 - min_y) // cell_y
        gy1 = (y1 - min_y) // cell_y
        tot = 0
        for gx in range(gx0, gx1 + 1):
            bx_in = (min_x + gx * cell_x >= x0) and (min_x + (gx + 1) * cell_x - 1 <= x1)
            row_cells = grid[gx]
            row_sums = cell_mass[gx]
            for gy in range(gy0, gy1 + 1):
                if bx_in and (min_y + gy * cell_y >= y0) and (min_y + (gy + 1) * cell_y - 1 <= y1):
                    tot += row_sums[gy]
                else:
                    for px, py, am in row_cells[gy]:
                        if x0 <= px <= x1 and y0 <= py <= y1:
                            tot += am
        masses[idx] = tot

    # Brute-force direct scan cross-check on 500 evenly strided boxes
    stride = max(1, len(boxes) // 500)
    checked_bf = 0
    for idx in range(0, len(boxes), stride):
        x0, x1, y0, y1 = boxes[idx]
        bf = 0
        for px, py, am in all_periodic:
            if x0 <= px <= x1 and y0 <= py <= y1:
                bf += am
        must(bf == masses[idx], f"Brute-force mass mismatch on witness {idx}: {bf} != {masses[idx]}")
        checked_bf += 1

    return masses, checked_bf


def union_area_interval_merge(rects: list[tuple[int, int, int, int]], axis: str) -> int:
    """Clean-room exact integer union area via active-interval merging (NO segment tree)."""
    if axis == "x":
        # Sweep vertical strips along x, merge active y-intervals
        events = []
        for u, v, s, t in rects:
            events.append((u, 1, s, t))
            events.append((v, -1, s, t))
    elif axis == "y":
        # Sweep horizontal strips along y, merge active x-intervals
        events = []
        for u, v, s, t in rects:
            events.append((s, 1, u, v))
            events.append((t, -1, u, v))
    else:
        raise Ref14Error("bad axis")

    events.sort(key=lambda e: e[0])
    active: dict[tuple[int, int], int] = {}
    area = 0
    i = 0
    n = len(events)
    while i < n:
        cur_coord = events[i][0]
        while i < n and events[i][0] == cur_coord:
            _, delta, a, b = events[i]
            key = (a, b)
            nv = active.get(key, 0) + delta
            must(nv >= 0, "negative interval multiplicity")
            if nv == 0:
                active.pop(key, None)
            else:
                active[key] = nv
            i += 1
        if i < n and active:
            next_coord = events[i][0]
            dx = next_coord - cur_coord
            if dx > 0:
                ivs = sorted(active.keys())
                covered = 0
                cur_l, cur_r = ivs[0]
                for l, r in ivs[1:]:
                    if l <= cur_r:
                        if r > cur_r:
                            cur_r = r
                    else:
                        covered += cur_r - cur_l
                        cur_l, cur_r = l, r
                covered += cur_r - cur_l
                area += dx * covered
    must(len(active) == 0, "unclosed active intervals at sweep end")
    return area


def verify_c47a_cleanroom(cert: dict, check_summary: bool = True) -> dict:
    exact_keys(
        cert,
        {
            "schema", "format", "constant", "world_record_slot",
            "claim_lower_bound", "claim_decimal_13",
            "finite_parameters", "summary", "measure", "witnesses",
        },
        "root",
    )
    must(cert["schema"] == "c47a_lb_exact_rational_witness_v1", "bad schema")
    must(cert["format"] == "c47-witness-rectangles-v1", "bad format")
    must(cert["constant"] == "C_47a", "bad constant")

    claim = parse_q(cert["claim_lower_bound"], "claim_lower_bound")
    must(claim > 0, "claim <= 0")

    fp = cert["finite_parameters"]
    exact_keys(fp, {"N", "h", "epsilon"}, "finite_parameters")
    N_tile = parse_i(fp["N"], "N")
    h_halo = parse_i(fp["h"], "h")
    eps = parse_q(fp["epsilon"], "epsilon")
    must(h_halo >= 1 and N_tile > 2 * h_halo and 0 < eps < 1, "bad finite parameters")

    meas = cert["measure"]
    exact_keys(meas, {"Px", "Py", "lam", "pts"}, "measure")
    Px = parse_q(meas["Px"], "Px")
    Py = parse_q(meas["Py"], "Py")
    lam = parse_q(meas["lam"], "lam")
    must(Px > 0 and Py > 0 and lam == 1, "bad measure header")

    raw_pts = meas["pts"]
    must(isinstance(raw_pts, list) and len(raw_pts) > 0, "empty pts")

    den_xy = math.lcm(Px.denominator, Py.denominator)
    den_m = 1
    seen = set()
    atoms_q = []
    total_mass = Fraction(0)
    for idx, row in enumerate(raw_pts):
        must(isinstance(row, list) and len(row) == 3, f"atom[{idx}] len != 3")
        ax = parse_q(row[0], f"atom[{idx}].x")
        ay = parse_q(row[1], f"atom[{idx}].y")
        am = parse_q(row[2], f"atom[{idx}].m")
        must(0 <= ax < Px and 0 <= ay < Py, f"atom[{idx}] outside [0,Px)x[0,Py)")
        must(am > 0, f"atom[{idx}] nonpositive mass")
        must((ax, ay) not in seen, f"duplicate atom at {idx}")
        seen.add((ax, ay))
        den_xy = math.lcm(den_xy, ax.denominator, ay.denominator)
        den_m = math.lcm(den_m, am.denominator)
        total_mass += am
        atoms_q.append((ax, ay, am))

    raw_wits = cert["witnesses"]
    must(isinstance(raw_wits, list) and len(raw_wits) > 0, "empty witnesses")
    boxes_q = []
    radii_q = []
    rects_q = []
    for idx, w in enumerate(raw_wits):
        exact_keys(w, {"box", "radius", "rectangle"}, f"witness[{idx}]")
        bx = w["box"]
        rc = w["rectangle"]
        must(isinstance(bx, list) and len(bx) == 4 and isinstance(rc, list) and len(rc) == 4, f"witness[{idx}] bad array")
        x0, x1, y0, y1 = (parse_q(bx[k], f"w[{idx}].box[{k}]") for k in range(4))
        r = parse_q(w["radius"], f"w[{idx}].r")
        u, v, s, t = (parse_q(rc[k], f"w[{idx}].rect[{k}]") for k in range(4))
        must(x0 <= x1 and y0 <= y1 and r > 0, f"w[{idx}] bad box/r")
        must(0 <= u < v <= Px and 0 <= s < t <= Py, f"w[{idx}] rect out of cell")
        # Containment check: every (x,y) in [u,v]x[s,t] has Q((x,y), r) superset [x0,x1]x[y0,y1]
        # Equivalently max(|x - x0|, |x1 - x|) <= r for all x in [u,v], i.e. v - x0 <= r and x1 - u <= r
        must(v - x0 <= r and x1 - u <= r, f"w[{idx}] x-containment violated")
        must(t - y0 <= r and y1 - s <= r, f"w[{idx}] y-containment violated")
        den_xy = math.lcm(den_xy, x0.denominator, x1.denominator, y0.denominator, y1.denominator,
                          r.denominator, u.denominator, v.denominator, s.denominator, t.denominator)
        boxes_q.append((x0, x1, y0, y1))
        radii_q.append(r)
        rects_q.append((u, v, s, t))

    Px_i = (Px * den_xy).numerator
    Py_i = (Py * den_xy).numerator
    pts_i = [((ax * den_xy).numerator, (ay * den_xy).numerator, (am * den_m).numerator) for ax, ay, am in atoms_q]
    boxes_i = [((a * den_xy).numerator, (b * den_xy).numerator, (c * den_xy).numerator, (d * den_xy).numerator)
               for a, b, c, d in boxes_q]
    rects_i = [((u * den_xy).numerator, (v * den_xy).numerator, (s * den_xy).numerator, (t * den_xy).numerator)
               for u, v, s, t in rects_q]

    masses_i, checked_bf = periodic_box_masses_grid(boxes_i, pts_i, Px_i, Py_i)

    Rmax = radii_q[0]
    delta_min = None
    for idx, (mi, r) in enumerate(zip(masses_i, radii_q)):
        mf = Fraction(mi, den_m)
        slack = mf - 4 * r * r
        must(slack > 0, f"w[{idx}]: mass {mf} <= 4*r^2 = {4*r*r}")
        if r > Rmax:
            Rmax = r
        if delta_min is None or slack < delta_min:
            delta_min = slack

    area_x = union_area_interval_merge(rects_i, "x")
    area_y = union_area_interval_merge(rects_i, "y")
    must(area_x == area_y, f"X-sweep ({area_x}) != Y-sweep ({area_y})")
    must(0 < area_x <= Px_i * Py_i, "union area out of (0, Px*Py]")

    union_area = Fraction(area_x, den_xy * den_xy)
    q_per = union_area / total_mass

    # Exact L^1(R^2) finite N x N tiling + smearing theorem check:
    # 1. Inner tiles {h..N-h-1}^2 have distance >= h*min(Px,Py) from boundary of [0,N*Px)x[0,N*Py).
    #    Strict h*min(Px,Py) > Rmax ensures every atom in B + (i*Px, j*Py) lies strictly inside (0,N*Px)x(0,N*Py).
    must(h_halo * min(Px, Py) > Rmax, "halo guard failed")
    # 2. Replacing each Dirac atom by uniform density on Q(p, eps) enlarges required square radius from r to r+eps.
    #    Area increases by 4*(r+eps)^2 - 4*r^2 = 8*r*eps + 4*eps^2 <= 4*(2*Rmax + eps)*eps < 4*(2*Rmax + 1)*eps < delta_min.
    must(4 * (2 * Rmax + eps) * eps < delta_min, "exact smearing guard failed")
    must(4 * (2 * Rmax + 1) * eps < delta_min, "stronger smearing guard failed")

    # 3. Finite N x N tiling ratio: ((N - 2h)^2 / N^2) * q_per > claim
    finite_ratio = q_per * Fraction((N_tile - 2 * h_halo) ** 2, N_tile ** 2)
    must(finite_ratio > claim, f"finite_ratio {finite_ratio} <= claim {claim}")

    if check_summary:
        sm = cert["summary"]
        exact_keys(
            sm,
            {
                "n_atoms", "n_witnesses", "total_mass", "union_area",
                "periodic_ratio_q", "periodic_ratio_decimal_18",
                "fixed_measure_area_ceiling", "Rmax", "delta_min",
                "finite_ratio", "finite_ratio_decimal_18",
            },
            "summary",
        )
        must(parse_i(sm["n_atoms"], "sm.n_atoms") == len(atoms_q), "sm.n_atoms mismatch")
        must(parse_i(sm["n_witnesses"], "sm.n_witnesses") == len(raw_wits), "sm.n_witnesses mismatch")
        must(parse_q(sm["total_mass"], "sm.total_mass") == total_mass, "sm.total_mass mismatch")
        must(parse_q(sm["union_area"], "sm.union_area") == union_area, "sm.union_area mismatch")
        must(parse_q(sm["periodic_ratio_q"], "sm.q") == q_per, "sm.q mismatch")
        must(parse_q(sm["fixed_measure_area_ceiling"], "sm.cap") == (Px * Py) / total_mass, "sm.cap mismatch")
        must(parse_q(sm["Rmax"], "sm.Rmax") == Rmax, "sm.Rmax mismatch")
        must(parse_q(sm["delta_min"], "sm.delta_min") == delta_min, "sm.delta_min mismatch")
        must(parse_q(sm["finite_ratio"], "sm.finite_ratio") == finite_ratio, "sm.finite_ratio mismatch")
        must(sm["periodic_ratio_decimal_18"] == dec_floor(q_per, 18), "sm.q_dec18 mismatch")
        must(sm["finite_ratio_decimal_18"] == dec_floor(finite_ratio, 18), "sm.fin_dec18 mismatch")
        must(cert["claim_decimal_13"] == dec_floor(claim, 13), "claim_decimal_13 mismatch")

    return {
        "engine": "Ref14_CleanRoom_Engine3_C47a",
        "status": "CERTIFIED_PASS",
        "n_atoms": len(atoms_q),
        "n_witnesses": len(raw_wits),
        "brute_force_crosschecked_boxes": checked_bf,
        "den_xy": str(den_xy),
        "den_m": str(den_m),
        "total_mass": f"{total_mass.numerator}/{total_mass.denominator}",
        "union_area": f"{union_area.numerator}/{union_area.denominator}",
        "periodic_ratio_q": f"{q_per.numerator}/{q_per.denominator}",
        "periodic_ratio_dec18": dec_floor(q_per, 18),
        "Rmax": f"{Rmax.numerator}/{Rmax.denominator}",
        "delta_min": f"{delta_min.numerator}/{delta_min.denominator}",
        "finite_ratio": f"{finite_ratio.numerator}/{finite_ratio.denominator}",
        "finite_ratio_dec18": dec_floor(finite_ratio, 18),
        "claim_lower_bound": f"{claim.numerator}/{claim.denominator}",
        "x_eq_y_sweep": True,
    }


def main() -> None:
    t0 = time.monotonic_ns()
    here = Path(__file__).resolve().parent
    cert_path = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else (here.parent / "c47a_lb" / "c47a_lb_cert.json")
    raw = cert_path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"), parse_float=reject_float)
    res = verify_c47a_cleanroom(cert, check_summary=True)
    res["cert_sha256"] = sha
    res["elapsed_ms"] = (time.monotonic_ns() - t0) // 1_000_000
    print(json.dumps(res, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
