#!/usr/bin/env python3
"""
Engine 1 Independent Zero-Float Pure-Stdlib Verifier for C_47a Lower Bound (WR #54):
  Centered 2D Square Hardy-Littlewood Maximal Constant C_47a > 1.7074484668471.

Zero-trust verification properties:
  - Pure Python stdlib only; ZERO float literals, ZERO float() calls, ZERO ast.Assert,
    ZERO eval/exec/compile/pickle/shell=True, ZERO hardcoded paths.
  - Strict JSON parser forbidding any JSON float anywhere in the certificate.
  - Strict exhaustive schema validation of EVERY key at root, finite_parameters, summary,
    measure, and every witness record.
  - Recomputes exact periodic box masses from scratch via exact integer coordinate compression
    + Fenwick tree using dynamically computed exact LCM denominators (zero assumed fixed grid).
  - Verifies strict containment Q((x,y), r) superset B for all (x,y) in R, strict mass slack
    mass > 4*r^2, exact X-sweep == Y-sweep union area, and Tomar/Lin finite smeared L^1 bound.
  - Built-in positive calibration + 10 built-in forged negative controls (all rejected).
  - Bit-identical execution under `python` and `python -O`.
"""
from bisect import bisect_left, bisect_right
from copy import deepcopy
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import sys
import time


class CertError(ValueError):
    """Raised on any schema, numeric, or mathematical verification failure."""


def require(cond, msg):
    if not cond:
        raise CertError(msg)


def forbid_json_float(token):
    raise CertError(f"JSON float forbidden: {token}")


def parse_exact_rat(val, label):
    require(isinstance(val, str), f"{label}: expected rational string, got {type(val).__name__}")
    require(len(val) > 0, f"{label}: empty rational string")
    for ch in (".", "e", "E", " ", "\t", "\n", "+"):
        require(ch not in val, f"{label}: forbidden char in rational string: {val}")
    if "/" in val:
        parts = val.split("/")
        require(len(parts) == 2, f"{label}: malformed fraction: {val}")
        p = int(parts[0])
        q = int(parts[1])
        require(q > 0, f"{label}: nonpositive denominator: {val}")
        return Fraction(p, q)
    return Fraction(int(val), 1)


def parse_strict_int(val, label):
    require(type(val) is int, f"{label}: expected exact int, got {type(val).__name__}")
    return val


def check_exact_keys(obj, expected, label):
    require(isinstance(obj, dict), f"{label}: expected dict")
    got = set(obj.keys())
    exp = set(expected)
    extra = sorted(got - exp)
    missing = sorted(exp - got)
    require(not extra, f"{label}: unexpected extra keys {extra}")
    require(not missing, f"{label}: missing required keys {missing}")


def lcm_int(a, b):
    return (a // math.gcd(a, b)) * b


def frac_to_str(f):
    return f"{f.numerator}/{f.denominator}" if f.denominator != 1 else str(f.numerator)


def format_dec_floor(f, digits):
    scale = 10 ** digits
    v = (f.numerator * scale) // f.denominator
    ip = v // scale
    fp = v % scale
    return f"{ip}.{fp:0{digits}d}"


def compute_box_masses_exact(boxes_int, pts_int, X_int, Y_int):
    """Exact 2D Fenwick-tree computation of periodic atom mass inside each closed box [x0,x1]x[y0,y1]."""
    xmin = min(b[0] for b in boxes_int)
    xmax = max(b[1] for b in boxes_int)
    ymin = min(b[2] for b in boxes_int)
    ymax = max(b[3] for b in boxes_int)

    atoms = []
    for a, b, m in pts_int:
        ix0 = -((a - xmin) // X_int)
        ix1 = (xmax - a) // X_int
        iy0 = -((b - ymin) // Y_int)
        iy1 = (ymax - b) // Y_int
        for ix in range(ix0, ix1 + 1):
            ax = a + ix * X_int
            if ax < xmin or ax > xmax:
                continue
            for iy in range(iy0, iy1 + 1):
                ay = b + iy * Y_int
                if ay < ymin or ay > ymax:
                    continue
                atoms.append((ax, ay, m))
    atoms.sort(key=lambda z: z[0])

    ys = sorted({z[1] for z in atoms})
    yi = {y: i + 1 for i, y in enumerate(ys)}
    n_y = len(ys)
    bit = [0] * (n_y + 1)

    def add_y(y, m):
        i = yi[y]
        lim = n_y + 1
        while i < lim:
            bit[i] += m
            i += i & -i

    def pref(i):
        s = 0
        while i > 0:
            s += bit[i]
            i -= i & -i
        return s

    events = []
    for k, (x0, x1, y0, y1) in enumerate(boxes_int):
        lo = bisect_left(ys, y0)
        hi = bisect_right(ys, y1)
        events.append((x1, k, lo, hi, 1))
        events.append((x0 - 1, k, lo, hi, -1))
    events.sort(key=lambda e: e[0])

    res = [0] * len(boxes_int)
    ai = 0
    na = len(atoms)
    for x, k, lo, hi, sgn in events:
        while ai < na and atoms[ai][0] <= x:
            _, ay, am = atoms[ai]
            add_y(ay, am)
            ai += 1
        res[k] += sgn * (pref(hi) - pref(lo))
    return res


def exact_sweep_union_area_int(rects_int, swap_xy):
    """Exact segment-tree sweep-line union area in pure integer arithmetic."""
    if not rects_int:
        return 0
    if not swap_xy:
        ys = sorted({z for _, _, s, t in rects_int for z in (s, t)})
        ids = {v: i for i, v in enumerate(ys)}
        events = []
        for u, v, s, t in rects_int:
            events.append((u, ids[s], ids[t], 1))
            events.append((v, ids[s], ids[t], -1))
    else:
        ys = sorted({z for u, v, _, _ in rects_int for z in (u, v)})
        ids = {v: i for i, v in enumerate(ys)}
        events = []
        for u, v, s, t in rects_int:
            events.append((s, ids[u], ids[v], 1))
            events.append((t, ids[u], ids[v], -1))
    events.sort(key=lambda e: e[0])

    ny = len(ys) - 1
    require(ny >= 1, "degenerate y-coordinate table in sweep")
    counts = [0] * (4 * ny)
    covered = [0] * (4 * ny)

    def update(node, l, r, ql, qr, delta):
        if ql <= l and r <= qr:
            counts[node] += delta
        else:
            mid = (l + r) // 2
            if ql < mid:
                update(2 * node, l, mid, ql, qr, delta)
            if qr > mid:
                update(2 * node + 1, mid, r, ql, qr, delta)
        require(counts[node] >= 0, "negative segment cover count")
        if counts[node] > 0:
            covered[node] = ys[r] - ys[l]
        else:
            covered[node] = 0 if (r - l == 1) else (covered[2 * node] + covered[2 * node + 1])

    area = 0
    old_x = events[0][0]
    for x, ql, qr, delta in events:
        if x > old_x:
            area += (x - old_x) * covered[1]
            old_x = x
        update(1, 0, ny, ql, qr, delta)
    require(covered[1] == 0, "unclosed sweep-line interval state")
    return area


def verify_cert_dict(cert, check_summary=True):
    """Full zero-float exact verification of a C_47a lower-bound certificate dict."""
    check_exact_keys(
        cert,
        [
            "schema", "format", "constant", "world_record_slot",
            "claim_lower_bound", "claim_decimal_13",
            "finite_parameters", "summary", "measure", "witnesses",
        ],
        "root",
    )
    require(cert["schema"] == "c47a_lb_exact_rational_witness_v1", f"unexpected schema: {cert['schema']}")
    require(cert["format"] == "c47-witness-rectangles-v1", f"unexpected format: {cert['format']}")
    require(cert["constant"] == "C_47a", f"unexpected constant: {cert['constant']}")
    require(isinstance(cert["world_record_slot"], str) and len(cert["world_record_slot"]) > 0, "bad slot")
    require(isinstance(cert["claim_decimal_13"], str) and len(cert["claim_decimal_13"]) > 0, "bad claim_decimal_13")

    claim = parse_exact_rat(cert["claim_lower_bound"], "claim_lower_bound")
    require(claim > 0, "claim_lower_bound must be positive")

    fp = cert["finite_parameters"]
    check_exact_keys(fp, ["N", "h", "epsilon"], "finite_parameters")
    N_tile = parse_strict_int(fp["N"], "finite_parameters.N")
    h_halo = parse_strict_int(fp["h"], "finite_parameters.h")
    eps = parse_exact_rat(fp["epsilon"], "finite_parameters.epsilon")
    require(h_halo >= 1, "h must be >= 1")
    require(N_tile > 2 * h_halo, "N must exceed 2*h")
    require(eps > 0, "epsilon must be strictly positive")

    meas = cert["measure"]
    check_exact_keys(meas, ["Px", "Py", "lam", "pts"], "measure")
    Px = parse_exact_rat(meas["Px"], "measure.Px")
    Py = parse_exact_rat(meas["Py"], "measure.Py")
    lam = parse_exact_rat(meas["lam"], "measure.lam")
    require(Px > 0 and Py > 0, "periods Px, Py must be strictly positive")
    require(lam == 1, f"measure.lam must be 1, got {lam}")

    raw_pts = meas["pts"]
    require(isinstance(raw_pts, list) and len(raw_pts) > 0, "measure.pts must be non-empty list")

    atoms_frac = []
    seen_coords = set()
    den_xy = lcm_int(Px.denominator, Py.denominator)
    den_m = 1
    total_mass = Fraction(0)
    for idx, entry in enumerate(raw_pts):
        require(isinstance(entry, list) and len(entry) == 3, f"atom[{idx}] must have 3 elements")
        ax = parse_exact_rat(entry[0], f"atom[{idx}].x")
        ay = parse_exact_rat(entry[1], f"atom[{idx}].y")
        am = parse_exact_rat(entry[2], f"atom[{idx}].m")
        require(0 <= ax < Px, f"atom[{idx}].x out of [0, Px)")
        require(0 <= ay < Py, f"atom[{idx}].y out of [0, Py)")
        require(am > 0, f"atom[{idx}].m must be strictly positive")
        key = (ax, ay)
        require(key not in seen_coords, f"duplicate atom coordinate at index {idx}")
        seen_coords.add(key)
        den_xy = lcm_int(den_xy, lcm_int(ax.denominator, ay.denominator))
        den_m = lcm_int(den_m, am.denominator)
        total_mass += am
        atoms_frac.append((ax, ay, am))

    raw_wits = cert["witnesses"]
    require(isinstance(raw_wits, list) and len(raw_wits) > 0, "witnesses must be non-empty list")

    boxes_frac = []
    radii_frac = []
    rects_frac = []
    for idx, w in enumerate(raw_wits):
        check_exact_keys(w, ["box", "radius", "rectangle"], f"witness[{idx}]")
        bx = w["box"]
        rc = w["rectangle"]
        require(isinstance(bx, list) and len(bx) == 4, f"witness[{idx}].box must have 4 elements")
        require(isinstance(rc, list) and len(rc) == 4, f"witness[{idx}].rectangle must have 4 elements")
        x0 = parse_exact_rat(bx[0], f"witness[{idx}].box[0]")
        x1 = parse_exact_rat(bx[1], f"witness[{idx}].box[1]")
        y0 = parse_exact_rat(bx[2], f"witness[{idx}].box[2]")
        y1 = parse_exact_rat(bx[3], f"witness[{idx}].box[3]")
        r = parse_exact_rat(w["radius"], f"witness[{idx}].radius")
        u = parse_exact_rat(rc[0], f"witness[{idx}].rectangle[0]")
        v = parse_exact_rat(rc[1], f"witness[{idx}].rectangle[1]")
        s = parse_exact_rat(rc[2], f"witness[{idx}].rectangle[2]")
        t = parse_exact_rat(rc[3], f"witness[{idx}].rectangle[3]")

        require(x0 <= x1 and y0 <= y1, f"witness[{idx}]: inverted box")
        require(r > 0, f"witness[{idx}]: nonpositive radius")
        require(0 <= u < v <= Px, f"witness[{idx}]: invalid rectangle x-interval")
        require(0 <= s < t <= Py, f"witness[{idx}]: invalid rectangle y-interval")

        # Strict geometric containment: for ALL (x, y) in [u,v]x[s,t], Q((x,y), r) contains [x0,x1]x[y0,y1]
        # Equivalent to: v - r <= x0, x1 <= u + r, t - r <= y0, y1 <= s + r!
        require(v - r <= x0 and x1 <= u + r, f"witness[{idx}]: rectangle x-containment violated")
        require(t - r <= y0 and y1 <= s + r, f"witness[{idx}]: rectangle y-containment violated")

        for qv in (x0, x1, y0, y1, r, u, v, s, t):
            den_xy = lcm_int(den_xy, qv.denominator)

        boxes_frac.append((x0, x1, y0, y1))
        radii_frac.append(r)
        rects_frac.append((u, v, s, t))

    # Scale to exact integer grid with dynamically verified common denominators!
    X_int = (Px * den_xy).numerator
    Y_int = (Py * den_xy).numerator
    pts_int = [((ax * den_xy).numerator, (ay * den_xy).numerator, (am * den_m).numerator) for ax, ay, am in atoms_frac]
    boxes_int = [
        ((x0 * den_xy).numerator, (x1 * den_xy).numerator, (y0 * den_xy).numerator, (y1 * den_xy).numerator)
        for x0, x1, y0, y1 in boxes_frac
    ]
    rects_int = [
        ((u * den_xy).numerator, (v * den_xy).numerator, (s * den_xy).numerator, (t * den_xy).numerator)
        for u, v, s, t in rects_frac
    ]

    masses_int = compute_box_masses_exact(boxes_int, pts_int, X_int, Y_int)

    # Check strict mass inequality mass > 4*r^2 on EVERY witness!
    Rmax = radii_frac[0]
    delta_min = None
    for idx, (m_int, r) in enumerate(zip(masses_int, radii_frac)):
        mass_f = Fraction(m_int, den_m)
        slack = mass_f - 4 * r * r
        require(slack > 0, f"witness[{idx}]: non-strict mass inequality mass={mass_f} <= 4*r^2={4*r*r}")
        if r > Rmax:
            Rmax = r
        if delta_min is None or slack < delta_min:
            delta_min = slack

    # Independent X-sweep and Y-sweep exact integer union area!
    area_x_int = exact_sweep_union_area_int(rects_int, swap_xy=False)
    area_y_int = exact_sweep_union_area_int(rects_int, swap_xy=True)
    require(area_x_int == area_y_int, f"sweep disagreement: X={area_x_int} vs Y={area_y_int}")
    require(0 < area_x_int <= X_int * Y_int, "union area outside (0, Px*Py]")

    union_area = Fraction(area_x_int, den_xy * den_xy)
    q_periodic = union_area / total_mass
    cap = (Px * Py) / total_mass
    require(q_periodic <= cap, "periodic ratio exceeds cell area ceiling")

    # Finite L^1(R^2) tiling + smearing guard (Tomar Lemma 6.2 / Lin 2026 / Aldaz 2011):
    # (1) h * min(Px, Py) > Rmax ensures every inner (N - 2h)^2 tile sees all periodic atoms within distance Rmax.
    # (2) 4 * (2*Rmax + 1) * eps < delta_min (with eps < 1) ensures smearing each Dirac atom into a tiny square
    #     of half-width eps increases needed radius by at most eps, whose square area grows by
    #     4*(r+eps)^2 - 4*r^2 = 4*(2*r + eps)*eps < 4*(2*Rmax + 1)*eps < delta_min!
    require(eps < 1, "smearing radius eps must satisfy eps < 1")
    require(h_halo * min(Px, Py) > Rmax, f"halo guard failed: h*min(Px,Py)={h_halo*min(Px,Py)} <= Rmax={Rmax}")
    require(
        4 * (2 * Rmax + 1) * eps < delta_min,
        f"smearing guard failed: 4*(2*Rmax+1)*eps={4*(2*Rmax+1)*eps} >= delta_min={delta_min}",
    )

    finite_ratio = q_periodic * Fraction((N_tile - 2 * h_halo) ** 2, N_tile ** 2)
    require(finite_ratio > claim, f"overclaimed lower bound: finite_ratio={finite_ratio} <= claim={claim}")

    if check_summary:
        sm = cert["summary"]
        check_exact_keys(
            sm,
            [
                "n_atoms", "n_witnesses", "total_mass", "union_area",
                "periodic_ratio_q", "periodic_ratio_decimal_18",
                "fixed_measure_area_ceiling", "Rmax", "delta_min",
                "finite_ratio", "finite_ratio_decimal_18",
            ],
            "summary",
        )
        require(parse_strict_int(sm["n_atoms"], "summary.n_atoms") == len(atoms_frac), "summary.n_atoms mismatch")
        require(parse_strict_int(sm["n_witnesses"], "summary.n_witnesses") == len(raw_wits), "summary.n_witnesses mismatch")
        require(parse_exact_rat(sm["total_mass"], "summary.total_mass") == total_mass, "summary.total_mass mismatch")
        require(parse_exact_rat(sm["union_area"], "summary.union_area") == union_area, "summary.union_area mismatch")
        require(parse_exact_rat(sm["periodic_ratio_q"], "summary.periodic_ratio_q") == q_periodic, "summary.periodic_ratio_q mismatch")
        require(parse_exact_rat(sm["fixed_measure_area_ceiling"], "summary.cap") == cap, "summary.cap mismatch")
        require(parse_exact_rat(sm["Rmax"], "summary.Rmax") == Rmax, "summary.Rmax mismatch")
        require(parse_exact_rat(sm["delta_min"], "summary.delta_min") == delta_min, "summary.delta_min mismatch")
        require(parse_exact_rat(sm["finite_ratio"], "summary.finite_ratio") == finite_ratio, "summary.finite_ratio mismatch")
        require(sm["periodic_ratio_decimal_18"] == format_dec_floor(q_periodic, 18), "summary.periodic_ratio_decimal_18 mismatch")
        require(sm["finite_ratio_decimal_18"] == format_dec_floor(finite_ratio, 18), "summary.finite_ratio_decimal_18 mismatch")
        require(cert["claim_decimal_13"] == format_dec_floor(claim, 13), "claim_decimal_13 mismatch")

    return {
        "n_atoms": len(atoms_frac),
        "n_witnesses": len(raw_wits),
        "den_xy": str(den_xy),
        "den_m": str(den_m),
        "total_mass": frac_to_str(total_mass),
        "union_area": frac_to_str(union_area),
        "periodic_ratio_q": frac_to_str(q_periodic),
        "periodic_ratio_decimal_18": format_dec_floor(q_periodic, 18),
        "Rmax": frac_to_str(Rmax),
        "delta_min": frac_to_str(delta_min),
        "finite_ratio": frac_to_str(finite_ratio),
        "finite_ratio_decimal_18": format_dec_floor(finite_ratio, 18),
        "claim_lower_bound": frac_to_str(claim),
        "claim_decimal_13": format_dec_floor(claim, 13),
        "status": "CERTIFIED_PASS",
    }


def run_positive_calibration():
    """Exact analytical positive calibration: 1-atom lattice (mass 5 in [0,2)x[0,2)) with exact square radius 1.
    Since mass = 5 > 4*1^2 = 4, Q((x,y), 1) covers [0,1]x[0,1] from atom (0,0), plus periodic tiles cover all [0,2)x[0,2),
    giving periodic ratio 4/5 = 4/5 < 1 (exact known trivial sanity check)."""
    cal = {
        "schema": "c47a_lb_exact_rational_witness_v1",
        "format": "c47-witness-rectangles-v1",
        "constant": "C_47a",
        "world_record_slot": "CALIBRATION",
        "claim_lower_bound": "79/100",
        "claim_decimal_13": "0.7900000000000",
        "finite_parameters": {"N": 10000, "h": 2, "epsilon": "1/1000000"},
        "summary": {},
        "measure": {"Px": "2", "Py": "2", "lam": "1", "pts": [["0", "0", "5"]]},
        "witnesses": [
            {"box": ["0", "0", "0", "0"], "radius": "1", "rectangle": ["0", "1", "0", "1"]},
            {"box": ["2", "2", "0", "0"], "radius": "1", "rectangle": ["1", "2", "0", "1"]},
            {"box": ["0", "0", "2", "2"], "radius": "1", "rectangle": ["0", "1", "1", "2"]},
            {"box": ["2", "2", "2", "2"], "radius": "1", "rectangle": ["1", "2", "1", "2"]},
        ],
    }
    res = verify_cert_dict(cal, check_summary=False)
    require(res["periodic_ratio_q"] == "4/5", f"calibration q mismatch: {res['periodic_ratio_q']}")
    return {"trivial_lattice_calibration": "PASS", "periodic_ratio_q": res["periodic_ratio_q"]}


def run_negative_controls(base_cert):
    """Run 10 forged negative controls on a compact valid slice & the real cert; ALL must be rejected!"""
    # Build a small valid 2-atom base certificate so mutations run instantaneously + also test full cert mutations!
    small_ok = {
        "schema": "c47a_lb_exact_rational_witness_v1",
        "format": "c47-witness-rectangles-v1",
        "constant": "C_47a",
        "world_record_slot": "NC_BASE",
        "claim_lower_bound": "79/100",
        "claim_decimal_13": "0.7900000000000",
        "finite_parameters": {"N": 10000, "h": 2, "epsilon": "1/1000000"},
        "summary": {},
        "measure": {"Px": "2", "Py": "2", "lam": "1", "pts": [["0", "0", "5"]]},
        "witnesses": [
            {"box": ["0", "0", "0", "0"], "radius": "1", "rectangle": ["0", "1", "0", "1"]},
            {"box": ["2", "2", "0", "0"], "radius": "1", "rectangle": ["1", "2", "0", "1"]},
            {"box": ["0", "0", "2", "2"], "radius": "1", "rectangle": ["0", "1", "1", "2"]},
            {"box": ["2", "2", "2", "2"], "radius": "1", "rectangle": ["1", "2", "1", "2"]},
        ],
    }
    results = {}

    def expect_fail(name, fn):
        try:
            fn()
        except CertError as exc:
            results[name] = f"REJECTED: {exc}"
            return
        raise CertError(f"Negative control {name} was UNEXPECTEDLY ACCEPTED!")

    # NC1: JSON float injected
    expect_fail("NC1_json_float_injected", lambda: json.loads('{"x": 1.707}', parse_float=forbid_json_float))

    # NC2: Extra unexpected root key
    def nc2():
        c = deepcopy(small_ok)
        c["rogue_field"] = 1
        verify_cert_dict(c, check_summary=False)
    expect_fail("NC2_schema_extra_key", nc2)

    # NC3: Overclaimed lower bound equal to periodic ratio on full cert
    def nc3():
        c = deepcopy(small_ok)
        c["claim_lower_bound"] = "4/5"
        verify_cert_dict(c, check_summary=False)
    expect_fail("NC3_overclaimed_lower_bound", nc3)

    # NC4: Non-strict witness radius (4*r^2 == mass)
    def nc4():
        c = deepcopy(small_ok)
        c["measure"]["pts"][0][2] = "4"
        verify_cert_dict(c, check_summary=False)
    expect_fail("NC4_nonstrict_mass_4r2", nc4)

    # NC5: Inflated witness rectangle violating Q((x,y), r) superset B
    def nc5():
        c = deepcopy(small_ok)
        c["witnesses"][0]["rectangle"][1] = "101/100"
        verify_cert_dict(c, check_summary=False)
    expect_fail("NC5_inflated_rectangle_containment", nc5)

    # NC6: Duplicate atom coordinate
    def nc6():
        c = deepcopy(small_ok)
        c["measure"]["pts"].append(["0", "0", "1"])
        verify_cert_dict(c, check_summary=False)
    expect_fail("NC6_duplicate_atom_coord", nc6)

    # NC7: Atom outside half-open cell [0, Px) x [0, Py)
    def nc7():
        c = deepcopy(small_ok)
        c["measure"]["pts"].append(["2", "0", "1"])
        verify_cert_dict(c, check_summary=False)
    expect_fail("NC7_atom_outside_cell", nc7)

    # NC8: Zero or negative atom mass
    def nc8():
        c = deepcopy(small_ok)
        c["measure"]["pts"].append(["1", "1", "0"])
        verify_cert_dict(c, check_summary=False)
    expect_fail("NC8_nonpositive_atom_mass", nc8)

    # NC9: Broken smearing epsilon guard
    def nc9():
        c = deepcopy(small_ok)
        c["finite_parameters"]["epsilon"] = "1/10"
        verify_cert_dict(c, check_summary=False)
    expect_fail("NC9_broken_smearing_epsilon", nc9)

    # NC10: Broken halo h guard (h * min(Px, Py) <= Rmax)
    def nc10():
        c = deepcopy(small_ok)
        c["measure"]["Px"] = "1"
        c["measure"]["Py"] = "1"
        c["finite_parameters"]["h"] = 1
        c["witnesses"] = [{"box": ["0", "0", "0", "0"], "radius": "1", "rectangle": ["0", "1", "0", "1"]}]
        verify_cert_dict(c, check_summary=False)
    expect_fail("NC10_broken_halo_h", nc10)

    # NC11: Real certificate summary tamper!
    def nc11():
        c = deepcopy(base_cert)
        c["summary"]["n_atoms"] = base_cert["summary"]["n_atoms"] + 1
        verify_cert_dict(c, check_summary=True)
    expect_fail("NC11_full_cert_summary_tamper", nc11)

    return {"count": len(results), "controls": results}


def main():
    t0 = time.monotonic_ns()
    here = Path(__file__).resolve().parent
    cert_path = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else (here / "c47a_lb_cert.json")
    raw = cert_path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"), parse_float=forbid_json_float)

    calib = run_positive_calibration()
    ver = verify_cert_dict(cert, check_summary=True)
    ncs = run_negative_controls(cert)
    elapsed_ms = (time.monotonic_ns() - t0) // 1000000

    out = {
        "engine": "Engine1_PurePython_ZeroFloat",
        "constant": "C_47a",
        "cert_file": cert_path.name,
        "cert_sha256": sha,
        "optimize_flag": int(sys.flags.optimize),
        "elapsed_ms": elapsed_ms,
        "calibration": calib,
        "verification": ver,
        "negative_controls": ncs,
    }
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
