#!/usr/bin/env python3
"""Shared ZERO-assert exact-rational utilities for Wave-18 MIPLIB 2017 `ns1690781` v1.4 verifiers.

Provides:
  - Portable, zero-hardcoded-path resolution of raw `ns1690781.mps.gz`, exact primal witness, and optional 1,404-box duals.
  - Strict exact `fractions.Fraction` MPS parser (rejects RANGES, non-MIN sense, nonzero objective offset, duplicate entries).
  - Exact integer scaling `exact_scale()` enforcing `.denominator == 1` (zero float truncation).
  - Full raw-MPS equivalence verifier `verify_exact_rcf_and_mps()` checking exact Neumaier-Shcherbina RCF AND
    100% column, row, objective, integrality, lower/upper bound (`UP`), and `R_CUTOFF` equivalence against raw `ns1690781.mps.gz`.

Zero `assert` statements; safe under `python3 -O`.
"""
import gzip
import hashlib
import os
import re
import sys
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

EXPECTED_RAW_SHA256 = "73491752fd5ef563322b8a26c4040b1925c80b56e8ef33f76c9c19e362b693e1"
EXPECTED_DUALS_1404_SHA256 = "877af32faadb7976f013111939e34ccf234134adb39128fd001d0ce6a47f75aa"
CUTOFF_EXACT = Fraction(-9297106224059, 10000000000)
LLM4MIP_FLOAT_DUAL = Fraction(-932721305, 1000000)


def fail(msg: str) -> None:
    print(f"VERIFICATION_FAILED: {msg}", file=sys.stderr)
    sys.exit(1)


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def exact_scale(fr: Fraction, scale: int, ctx: str) -> int:
    v = fr * scale
    if v.denominator != 1:
        fail(f"Non-integer exact scaling in {ctx}: {fr} * {scale} = {v}")
    return v.numerator


def resolve_raw_mps(work_dir: Path, cli_path: str = None) -> Path:
    candidates = []
    if cli_path:
        candidates.append(Path(cli_path))
    env_p = os.environ.get("NS169_RAW_MPS")
    if env_p:
        candidates.append(Path(env_p))
    candidates.extend([
        work_dir / "ns1690781.mps.gz",
        work_dir.parent / "ns1690781.mps.gz",
    ])
    for anc in work_dir.parents:
        candidates.append(anc / "outputs" / "wave13_20261213" / "miplib_open_closer" / "instances" / "ns1690781.mps.gz")
    for cand in candidates:
        if cand.is_file():
            return cand.resolve()
    fail("Could not locate official raw MIPLIB 2017 `ns1690781.mps.gz`. Pass `--raw-mps /path/to/ns1690781.mps.gz` or place it in the bundle root.")


def resolve_primal_json(work_dir: Path, cli_path: str = None) -> Path:
    candidates = []
    if cli_path:
        candidates.append(Path(cli_path))
    candidates.extend([
        work_dir / "certificates" / "ns1690781_exact_primal_sol6_repaired.json",
        work_dir / "ns1690781_exact_primal_sol6_repaired.json",
        work_dir.parent / "certificates" / "ns1690781_exact_primal_sol6_repaired.json",
    ])
    for cand in candidates:
        if cand.is_file():
            return cand.resolve()
    fail("Could not locate `ns1690781_exact_primal_sol6_repaired.json`.")


def resolve_duals_1404(work_dir: Path, cli_path: str = None):
    candidates = []
    if cli_path:
        p = Path(cli_path)
        if not p.is_file():
            fail(f"Specified --duals-1404 file not found: {p}")
        return p.resolve()
    candidates.extend([
        work_dir / "ns169_1404_lp_duals.json.gz",
        work_dir / "certificates" / "ns169_1404_lp_duals.json.gz",
        work_dir.parent / "ns169_1404_lp_duals.json.gz",
    ])
    for anc in work_dir.parents:
        candidates.append(anc / "outputs" / "wave18_20261216" / "miplib_closer_c" / "certificates" / "ns169_1404_lp_duals.json.gz")
    for cand in candidates:
        if cand.is_file():
            return cand.resolve()
    return None


def parse_mps_exact(mps_gz: Path) -> dict:
    """Strict exact-rational MPS parser returning full structured problem data."""
    objsense = "MIN"
    row_sense = {}
    row_order = []
    obj_row = None
    col_order = []
    col_seen = set()
    int_cols = set()
    row_coeffs = defaultdict(dict)
    obj_coeffs = {}
    rhs = {}
    obj_offset = Fraction(0)
    lb = {}
    ub = {}
    has_ranges = False
    section = None
    in_int = False

    with gzip.open(mps_gz, "rt", encoding="utf-8") as f:
        for raw in f:
            line = raw.rstrip("\r\n")
            if not line or line.startswith("*"):
                continue
            if not line[0].isspace():
                tok = line.split()[0]
                if tok == "OBJSENSE":
                    section = "OBJSENSE"
                    continue
                if tok == "RANGES":
                    has_ranges = True
                    fail(f"Unsupported RANGES section in {mps_gz.name}")
                if tok in ("NAME", "ROWS", "COLUMNS", "RHS", "BOUNDS", "ENDATA"):
                    section = tok
                    if tok == "ENDATA":
                        break
                    continue
                fail(f"Unexpected MPS section {tok!r} in {mps_gz.name}")

            parts = line.split()
            if not parts:
                continue
            if section == "OBJSENSE":
                s_tok = parts[0].upper()
                if s_tok.startswith("MAX"):
                    objsense = "MAX"
                elif s_tok.startswith("MIN"):
                    objsense = "MIN"
                else:
                    fail(f"Unexpected OBJSENSE token {parts[0]!r} in {mps_gz.name}")
            elif section == "ROWS":
                s, r = parts[0], parts[1]
                if s not in ("N", "L", "G", "E"):
                    fail(f"Unsupported row sense {s!r} on {r} in {mps_gz.name}")
                if r in row_sense:
                    fail(f"Duplicate row name {r!r} in {mps_gz.name}")
                row_sense[r] = s
                row_order.append(r)
                if s == "N" and obj_row is None:
                    obj_row = r
            elif section == "COLUMNS":
                if len(parts) >= 3 and parts[1] == "'MARKER'":
                    if parts[2] == "'INTORG'":
                        in_int = True
                    elif parts[2] == "'INTEND'":
                        in_int = False
                    else:
                        fail(f"Unknown marker {parts[2]!r} in {mps_gz.name}")
                    continue
                c = parts[0]
                if c not in col_seen:
                    col_seen.add(c)
                    col_order.append(c)
                    lb[c] = Fraction(0)
                    ub[c] = Fraction(1) if in_int else None
                if in_int:
                    int_cols.add(c)
                i = 1
                while i + 1 < len(parts):
                    r, v = parts[i], Fraction(parts[i + 1])
                    if r == obj_row:
                        if c in obj_coeffs:
                            fail(f"Duplicate objective entry on {c} in {mps_gz.name}")
                        obj_coeffs[c] = v
                    else:
                        if r not in row_sense:
                            fail(f"Column {c} references undeclared row {r!r} in {mps_gz.name}")
                        if c in row_coeffs[r]:
                            fail(f"Duplicate matrix entry ({r}, {c}) in {mps_gz.name}")
                        row_coeffs[r][c] = v
                    i += 2
            elif section == "RHS":
                i = 1
                while i + 1 < len(parts):
                    r, v = parts[i], Fraction(parts[i + 1])
                    if r == obj_row:
                        obj_offset = -v
                    else:
                        if r not in row_sense:
                            fail(f"RHS references undeclared row {r!r} in {mps_gz.name}")
                        rhs[r] = v
                    i += 2
            elif section == "BOUNDS":
                bt, _, c = parts[0], parts[1], parts[2]
                if c not in col_seen:
                    fail(f"BOUNDS references undeclared column {c!r} in {mps_gz.name}")
                if bt == "BV":
                    lb[c], ub[c] = Fraction(0), Fraction(1)
                    int_cols.add(c)
                elif bt == "UP":
                    ub[c] = Fraction(parts[3])
                elif bt == "LO":
                    lb[c] = Fraction(parts[3])
                elif bt == "FX":
                    val = Fraction(parts[3])
                    lb[c], ub[c] = val, val
                elif bt == "FR":
                    lb[c], ub[c] = None, None
                elif bt == "MI":
                    lb[c] = None
                elif bt == "PL":
                    ub[c] = None
                else:
                    fail(f"Unsupported bound type {bt!r} on {c} in {mps_gz.name}")

    if obj_row is None:
        fail(f"No objective (N) row found in {mps_gz.name}")
    return {
        "objsense": objsense,
        "obj_row": obj_row,
        "obj_offset": obj_offset,
        "has_ranges": has_ranges,
        "row_sense": row_sense,
        "row_order": row_order,
        "col_order": col_order,
        "int_cols": int_cols,
        "row_coeffs": row_coeffs,
        "obj_coeffs": obj_coeffs,
        "rhs": rhs,
        "lb": lb,
        "ub": ub,
    }


def build_raw_base_structures(raw_mps: dict):
    """Derive exact stope reserves M_{g,s}, preserved raw rows, and exact R2801 XL*T41 upper bounds."""
    if raw_mps["objsense"] != "MIN" or raw_mps["obj_offset"] != 0 or raw_mps["has_ranges"]:
        fail("Raw MPS failed MIN / zero-offset / no-RANGES precondition")

    stope_M = {}
    keep_rows = {}
    for r in raw_mps["row_order"]:
        if r == raw_mps["obj_row"]:
            continue
        rmap = raw_mps["row_coeffs"][r]
        s = raw_mps["row_sense"][r]
        rh = raw_mps["rhs"].get(r, Fraction(0))
        if len(rmap) == 40 and s == "L" and all(re.fullmatch(r"XL\d+S\d+T\d+", c) and v == 1 for c, v in rmap.items()):
            m = re.fullmatch(r"XL(\d+)S(\d+)T\d+", next(iter(rmap)))
            stope_M[(m.group(1), m.group(2))] = rh
            keep_rows[r] = (s, rh, rmap)
            continue
        has_xl = any(c.startswith("XL") for c in rmap)
        has_yls = any(re.fullmatch(r"YL\d+S\d+T\d+", c) for c in rmap)
        has_ylg = any(re.fullmatch(r"YL\d+T\d+", c) for c in rmap)
        if has_xl and (has_yls or has_ylg) and len(rmap) <= 41:
            continue
        if len(rmap) == 2 and all(re.fullmatch(r"YL\d+S\d+T\d+", c) for c in rmap):
            ks = list(rmap.keys())
            if ks[0].split("T")[0] == ks[1].split("T")[0]:
                continue
        keep_rows[r] = (s, rh, rmap)

    if raw_mps["row_sense"].get("R2801") != "G" or raw_mps["rhs"].get("R2801", Fraction(0)) != 0:
        fail("R2801 sense/RHS precondition failed")
    r2801 = raw_mps["row_coeffs"]["R2801"]
    r2801_t40 = {c: v for c, v in r2801.items() if c.startswith("XL") and c.endswith("T40")}
    r2801_t41 = {c: v for c, v in r2801.items() if c.startswith("XL") and c.endswith("T41")}
    if len(r2801_t40) + len(r2801_t41) != len(r2801):
        fail("R2801 contains unexpected non-T40/T41 variables")
    if any(a <= 0 for a in r2801_t40.values()):
        fail("R2801 T40 coefficient not strictly positive")
    max_t40 = sum(
        a * stope_M[(re.fullmatch(r"XL(\d+)S(\d+)T40", c).group(1), re.fullmatch(r"XL(\d+)S(\d+)T40", c).group(2))]
        for c, a in r2801_t40.items()
    )
    t41_ub = {}
    for c41, neg_b41 in r2801_t41.items():
        if neg_b41 >= 0:
            fail(f"Expected negative T41 coeff in R2801 for {c41}")
        ratio = max_t40 / (-neg_b41)
        t41_ub[c41] = Fraction((ratio.numerator + ratio.denominator - 1) // ratio.denominator)

    return stope_M, keep_rows, t41_ub


def build_valid_rows(box_open: dict, stope_M: dict, keep_rows: dict) -> dict:
    valid_rows = dict(keep_rows)
    for (g, s), M in stope_M.items():
        for t in range(box_open[g], 41):
            valid_rows[f"DG_{g}S{s}T{t}"] = (
                "L",
                Fraction(0),
                {f"XL{g}S{s}T{t}": Fraction(1), f"YL{g}S{s}T{t}": -M},
            )
    for t in range(1, 41):
        valid_rows[f"COV_T{t}"] = (
            "G",
            Fraction(1),
            {f"YL{g}S{s}T{t}": Fraction(1) for (g, s) in stope_M if t >= box_open[g]},
        )
    return valid_rows


def verify_exact_rcf_and_mps(
    tag: str,
    box_open: dict,
    bf0,
    bf1,
    rcf_fix0,
    duals_int,
    mps_path: Path,
    expected_sha: str,
    raw_mps: dict,
    stope_M: dict,
    t41_ub: dict,
    valid_rows: dict,
    cutoff: Fraction = CUTOFF_EXACT,
    require_cutoff: bool = True,
    require_explicit_up: bool = True,
    D_A: int = 10000,
    D_Y: int = 10 ** 12,
) -> dict:
    """Verify exact integer Neumaier-Shcherbina RCF AND 100% raw-MPS column/row/obj/bound/UP/R_CUTOFF equivalence."""
    S_TOT = D_A * D_A * D_Y
    cut_num = cutoff.numerator * S_TOT
    cut_den = cutoff.denominator

    bf0_set = set(bf0)
    bf1_set = set(bf1)
    if bf0_set & bf1_set:
        fail(f"{tag}: contradictory branch fixings {sorted(bf0_set & bf1_set)}")

    var_lb = {}
    var_ub = {}
    fixed_zero_pre = set()
    for c in raw_mps["col_order"]:
        lo = raw_mps["lb"][c]
        hi = raw_mps["ub"][c]
        m1 = re.fullmatch(r"[XY]L(\d+)S(\d+)T(\d+)", c)
        m2 = re.fullmatch(r"YL(\d+)T(\d+)", c)
        if m1:
            g, s, t = m1.group(1), m1.group(2), int(m1.group(3))
            if t <= 40:
                if t < box_open[g]:
                    lo, hi = Fraction(0), Fraction(0)
                    fixed_zero_pre.add(c)
                elif c.startswith("XL"):
                    M = stope_M[(g, s)]
                    if hi is None or M < hi:
                        hi = M
            elif c in t41_ub:
                if hi is None or t41_ub[c] < hi:
                    hi = t41_ub[c]
        elif m2:
            g, t = m2.group(1), int(m2.group(2))
            if t == box_open[g]:
                lo, hi = Fraction(1), Fraction(1)
            else:
                lo, hi = Fraction(0), Fraction(0)
                fixed_zero_pre.add(c)
        var_lb[c], var_ub[c] = lo, hi

    for c in bf0_set:
        if c not in raw_mps["int_cols"]:
            fail(f"{tag}: branch_fix_zero var {c} is not integer")
        var_lb[c], var_ub[c] = Fraction(0), Fraction(0)
        fixed_zero_pre.add(c)
        if c.startswith("YL") and "S" in c:
            xc = "X" + c[1:]
            var_lb[xc], var_ub[xc] = Fraction(0), Fraction(0)
            fixed_zero_pre.add(xc)
    for c in bf1_set:
        if c not in raw_mps["int_cols"]:
            fail(f"{tag}: branch_fix_one var {c} is not integer")
        if c in fixed_zero_pre:
            fail(f"{tag}: branch_fix_one var {c} already fixed zero")
        var_lb[c], var_ub[c] = Fraction(1), Fraction(1)

    rcf_verified = 0
    exact_lp_lb = None
    if rcf_fix0:
        if not duals_int:
            fail(f"{tag}: non-empty rcf_fix0 ({len(rcf_fix0)}) has empty duals_int")
        aty = defaultdict(int)
        yb = 0
        for rname, yi in duals_int:
            if not isinstance(yi, int):
                fail(f"{tag}: non-integer dual multiplier {yi!r} on {rname}")
            if rname not in valid_rows:
                fail(f"{tag}: dual references invalid row {rname!r}")
            s, rh, rmap = valid_rows[rname]
            if (s == "L" and yi > 0) or (s == "G" and yi < 0):
                fail(f"{tag}: invalid dual sign {yi} on {s}-row {rname}")
            yb += yi * exact_scale(rh, D_A, f"{tag}:{rname}:rhs")
            for c, coef in rmap.items():
                if c not in fixed_zero_pre:
                    aty[c] += yi * exact_scale(coef, D_A, f"{tag}:{rname}:{c}")

        bound_base = yb * D_A
        rj_map = {}
        for c in raw_mps["col_order"]:
            if c in fixed_zero_pre:
                continue
            ci_int = exact_scale(raw_mps["obj_coeffs"].get(c, Fraction(0)), D_A, f"{tag}:obj:{c}")
            rj = ci_int * D_Y - aty.get(c, 0)
            if rj == 0:
                continue
            rj_map[c] = rj
            bval = var_lb[c] if rj > 0 else var_ub[c]
            if bval is None:
                fail(f"{tag}: unbounded var {c} with rj={rj}")
            bound_base += rj * exact_scale(bval, D_A, f"{tag}:bnd:{c}")

        exact_lp_lb = Fraction(bound_base, S_TOT)
        for c in rcf_fix0:
            if c not in raw_mps["int_cols"]:
                fail(f"{tag}: RCF var {c} is not integer")
            if var_lb[c] != 0 or var_ub[c] != 1:
                fail(f"{tag}: RCF var {c} not [0,1] pre-RCF")
            rj = rj_map.get(c, 0)
            if rj <= 0 or not ((bound_base + rj * D_A) * cut_den > cut_num):
                fail(f"{tag}: exact integer RCF proof failed on {c}")
            rcf_verified += 1

    if not mps_path.is_file():
        fail(f"{tag}: missing MPS file {mps_path}")
    disk_sha = sha256_file(mps_path)
    if expected_sha is not None and disk_sha != expected_sha:
        fail(f"{tag}: SHA-256 mismatch on {mps_path.name}: {disk_sha} != {expected_sha}")

    lmps = parse_mps_exact(mps_path)
    if lmps["objsense"] != "MIN" or lmps["obj_offset"] != 0 or lmps["has_ranges"]:
        fail(f"{tag}: MPS sense/offset/ranges anomaly in {mps_path.name}")

    fixed_zero_post = set(fixed_zero_pre)
    for c in rcf_fix0:
        fixed_zero_post.add(c)
        if c.startswith("YL") and "S" in c:
            fixed_zero_post.add("X" + c[1:])

    expected_rows = {}
    tautological_empty_rows = set()
    used_cols_in_expected = set()
    for rname, (s, rh, rmap) in valid_rows.items():
        red = {c: v for c, v in rmap.items() if c not in fixed_zero_post and v != 0}
        if not red:
            if (s == "L" and Fraction(0) <= rh) or (s == "G" and Fraction(0) >= rh) or (s == "E" and Fraction(0) == rh):
                tautological_empty_rows.add(rname)
                continue
            expected_rows[rname] = (s, rh, {})
            continue
        expected_rows[rname] = (s, rh, red)
        used_cols_in_expected.update(red.keys())

    if require_cutoff:
        rcut_terms = {c: v for c, v in raw_mps["obj_coeffs"].items() if c not in fixed_zero_post and v != 0}
        expected_rows["R_CUTOFF"] = ("L", cutoff, rcut_terms)
        used_cols_in_expected.update(rcut_terms.keys())

    for c, v in raw_mps["obj_coeffs"].items():
        if c not in fixed_zero_post and v != 0:
            used_cols_in_expected.add(c)

    got_col_set = set(lmps["col_order"])
    leaked_zero = sorted(got_col_set & fixed_zero_post)
    if leaked_zero:
        fail(f"{tag}: fixed-zero columns still present in {mps_path.name}: {leaked_zero[:5]}")
    missing_active = sorted(used_cols_in_expected - got_col_set)
    if missing_active:
        fail(f"{tag}: active columns missing from {mps_path.name}: {missing_active[:5]}")
    unknown_cols = sorted(got_col_set - set(raw_mps["col_order"]))
    if unknown_cols:
        fail(f"{tag}: unknown columns in {mps_path.name}: {unknown_cols[:5]}")
    omitted_nonfixed = sorted((set(raw_mps["col_order"]) - fixed_zero_post) - got_col_set)
    for c in omitted_nonfixed:
        if raw_mps["obj_coeffs"].get(c, Fraction(0)) != 0 or var_lb[c] != 0:
            fail(f"{tag}: illegally omitted column {c} from {mps_path.name}")

    for c in lmps["col_order"]:
        if lmps["obj_coeffs"].get(c, Fraction(0)) != raw_mps["obj_coeffs"].get(c, Fraction(0)):
            fail(f"{tag}: objective coeff mismatch on {c} in {mps_path.name}")
        if (c in lmps["int_cols"]) != (c in raw_mps["int_cols"]):
            fail(f"{tag}: integrality mismatch on {c} in {mps_path.name}")
        if lmps["lb"][c] != var_lb[c]:
            fail(f"{tag}: LB mismatch on {c} in {mps_path.name}: {lmps['lb'][c]} != {var_lb[c]}")
        if require_explicit_up:
            if lmps["ub"][c] != var_ub[c]:
                fail(f"{tag}: UB mismatch on {c} in {mps_path.name}: {lmps['ub'][c]} != {var_ub[c]}")
        else:
            m_open = re.fullmatch(r"YL(\d+)T(\d+)", c)
            is_open_one = bool(m_open and box_open[m_open.group(1)] == int(m_open.group(2)))
            exp_raw_ub = Fraction(1) if (c in bf1_set or is_open_one) else raw_mps["ub"][c]
            if lmps["ub"][c] != exp_raw_ub:
                fail(f"{tag}: raw UB mismatch on {c} in {mps_path.name}: {lmps['ub'][c]} != {exp_raw_ub}")

    got_row_names = {r for r in lmps["row_order"] if r != lmps["obj_row"]}
    extra_r_all = got_row_names - set(expected_rows.keys())
    for er in list(extra_r_all):
        if er in tautological_empty_rows:
            es, erh, _ = valid_rows[er]
            if (
                lmps["row_sense"][er] == es
                and lmps["rhs"].get(er, Fraction(0)) == erh
                and not any(v != 0 for v in lmps["row_coeffs"][er].values())
            ):
                extra_r_all.remove(er)
    missing_r = sorted(set(expected_rows.keys()) - got_row_names)
    extra_r = sorted(extra_r_all)
    if missing_r or extra_r:
        fail(f"{tag}: row set mismatch in {mps_path.name}: missing={missing_r[:5]}, extra={extra_r[:5]}")

    for rname, (es, erh, ermap) in expected_rows.items():
        if lmps["row_sense"][rname] != es or lmps["rhs"].get(rname, Fraction(0)) != erh:
            fail(f"{tag}: row {rname} sense/RHS mismatch in {mps_path.name}")
        gmap = {c: v for c, v in lmps["row_coeffs"][rname].items() if v != 0}
        if gmap != ermap:
            fail(f"{tag}: row {rname} coefficients mismatch in {mps_path.name}")

    return {
        "rcf_verified": rcf_verified,
        "exact_lp_lb": float(exact_lp_lb) if exact_lp_lb is not None else None,
        "mps_sha256": disk_sha,
        "cols": len(lmps["col_order"]),
        "bins": len(lmps["int_cols"]),
        "conts": len(lmps["col_order"]) - len(lmps["int_cols"]),
        "rows": len(got_row_names),
    }
