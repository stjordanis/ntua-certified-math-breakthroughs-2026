"""Mission 1 Step 1: Independent clean-room exact-Fraction raw MPS parser,
structural reduction prover, exact primal verifier, and B&B partition completeness prover
for BOTH xmas10.mps.gz and xmas10-2.mps.gz.
ZERO asserts (safe under python3 -O). ZERO shared code with Wave-15 closer.
"""
from collections import Counter
from fractions import Fraction
import gzip
import hashlib
import itertools
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
OUT_DIR = HERE

MPS_XMAS10 = Path("xmas10.mps.gz")
MPS_XMAS10_2 = Path("xmas10-2.mps.gz")
SOL_XMAS10 = HERE / "xmas10_sol2_497.sol.gz"
SOL_XMAS10_2 = HERE / "xmas10-2_exact_497.sol.gz"
CERT_PATH = HERE / "xmas10_and_xmas10_2_opt497_bb_cert.json"


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILURE: {msg}")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> tuple[str, int]:
    h = hashlib.sha256()
    n = 0
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
            n += len(chunk)
    return h.hexdigest(), n


def parse_raw_mps_exact(path: Path) -> dict:
    gz_sha, gz_bytes = sha256_file(path)
    raw_bytes = gzip.decompress(path.read_bytes())
    raw_sha = sha256_bytes(raw_bytes)
    text = raw_bytes.decode("ascii")

    section = None
    sections_seen = []
    model_name = None
    rows = {}          # row_name -> sense ('N','E','L','G')
    row_coeffs = {}    # row_name -> dict[col_name, Fraction]
    cols_seen = set()
    int_cols = set()
    in_int = False
    rhs_names = set()
    rhs = {}           # row_name -> Fraction
    bnd_names = set()
    col_lb = {}        # col_name -> Fraction (None = -inf)
    col_ub = {}        # col_name -> Fraction (None = +inf)
    explicit_bounds = {}

    for lineno, line in enumerate(text.splitlines(), 1):
        if not line.strip() or line.startswith("*"):
            continue
        if not line[0].isspace():
            toks = line.strip().split()
            section = toks[0]
            sections_seen.append(section)
            if section == "NAME":
                model_name = toks[1] if len(toks) > 1 else ""
            elif section in ("ROWS", "COLUMNS", "RHS", "BOUNDS", "ENDATA"):
                pass
            else:
                raise RuntimeError(f"Unsupported MPS section {section!r} at line {lineno}")
            continue

        toks = line.strip().split()
        if section == "ROWS":
            must(len(toks) == 2, f"Bad ROWS line {lineno}: {line!r}")
            sense, rname = toks[0], toks[1]
            must(sense in ("N", "E", "L", "G"), f"Bad row sense {sense!r} at line {lineno}")
            must(rname not in rows, f"Duplicate row {rname!r} at line {lineno}")
            rows[rname] = sense
            row_coeffs[rname] = {}
        elif section == "COLUMNS":
            if len(toks) >= 3 and toks[1] == "'MARKER'":
                if toks[2] == "'INTORG'":
                    must(not in_int, f"Nested INTORG at line {lineno}")
                    in_int = True
                elif toks[2] == "'INTEND'":
                    must(in_int, f"Unmatched INTEND at line {lineno}")
                    in_int = False
                else:
                    raise RuntimeError(f"Unknown marker {toks} at line {lineno}")
                continue
            must(len(toks) >= 3 and (len(toks) - 1) % 2 == 0, f"Bad COLUMNS line {lineno}")
            cname = toks[0]
            cols_seen.add(cname)
            if in_int:
                int_cols.add(cname)
            for i in range(1, len(toks), 2):
                rname, sval = toks[i], toks[i + 1]
                must(rname in rows, f"Unknown row {rname!r} in COLUMNS line {lineno}")
                val = Fraction(sval)
                row_coeffs[rname][cname] = row_coeffs[rname].get(cname, Fraction(0)) + val
        elif section == "RHS":
            must(len(toks) >= 3 and (len(toks) - 1) % 2 == 0, f"Bad RHS line {lineno}")
            rhs_names.add(toks[0])
            for i in range(1, len(toks), 2):
                rname, sval = toks[i], toks[i + 1]
                must(rname in rows, f"Unknown row {rname!r} in RHS line {lineno}")
                must(rname not in rhs, f"Duplicate RHS for {rname!r} at line {lineno}")
                rhs[rname] = Fraction(sval)
        elif section == "BOUNDS":
            must(len(toks) in (3, 4), f"Bad BOUNDS line {lineno}: {line!r}")
            btype, bname, cname = toks[0], toks[1], toks[2]
            bnd_names.add(bname)
            must(cname in cols_seen, f"Unknown col {cname!r} in BOUNDS line {lineno}")
            val = Fraction(toks[3]) if len(toks) == 4 else None
            explicit_bounds.setdefault(cname, []).append((btype, val))
        else:
            raise RuntimeError(f"Unexpected content in section {section!r} line {lineno}")

    must(not in_int, "Unclosed INTORG marker")
    must(sections_seen == ["NAME", "ROWS", "COLUMNS", "RHS", "BOUNDS", "ENDATA"],
         f"Unexpected sections: {sections_seen}")
    must(len(rhs_names) == 1, f"Multiple RHS vectors: {rhs_names}")
    must(len(bnd_names) == 1, f"Multiple BOUNDS vectors: {bnd_names}")

    # Standard MPS default bounds: [0, +inf) for continuous, [0, 1] for integer if no explicit bound?
    # Actually MPS standard default is [0, +inf) unless UP/BV/FX/LI/UI specified. Check every col!
    for cname in cols_seen:
        lb = Fraction(0)
        ub = None  # +inf
        for btype, val in explicit_bounds.get(cname, []):
            if btype == "LO":
                must(val is not None, f"LO missing value on {cname}")
                lb = val
            elif btype == "UP":
                must(val is not None, f"UP missing value on {cname}")
                ub = val
            elif btype == "FX":
                must(val is not None, f"FX missing value on {cname}")
                lb = val
                ub = val
            elif btype == "BV":
                int_cols.add(cname)
                lb = Fraction(0)
                ub = Fraction(1)
            elif btype == "LI":
                must(val is not None, f"LI missing value on {cname}")
                int_cols.add(cname)
                lb = val
            elif btype == "UI":
                must(val is not None, f"UI missing value on {cname}")
                int_cols.add(cname)
                ub = val
            elif btype == "FR":
                lb = None
                ub = None
            elif btype == "MI":
                lb = None
            elif btype == "PL":
                ub = None
            else:
                raise RuntimeError(f"Unsupported bound type {btype!r} on {cname}")
        if lb is not None and ub is not None:
            must(lb <= ub, f"Inconsistent bounds on {cname}: {lb} > {ub}")
        col_lb[cname] = lb
        col_ub[cname] = ub

    obj_rows = [r for r, s in rows.items() if s == "N"]
    must(obj_rows == ["OBJ"], f"Expected single N row OBJ, got {obj_rows}")
    must(rhs.get("OBJ", Fraction(0)) == 0, f"Nonzero OBJ rhs: {rhs.get('OBJ')}")

    # Clean zero entries
    for r in row_coeffs:
        row_coeffs[r] = {c: v for c, v in row_coeffs[r].items() if v != 0}

    return {
        "name": model_name,
        "path": str(path),
        "gz_sha256": gz_sha,
        "gz_bytes": gz_bytes,
        "raw_sha256": raw_sha,
        "raw_bytes": len(raw_bytes),
        "rows": rows,
        "row_coeffs": row_coeffs,
        "rhs": rhs,
        "cols": cols_seen,
        "int_cols": int_cols,
        "col_lb": col_lb,
        "col_ub": col_ub,
    }


def verify_primal_solution_exact(mps: dict, sol_path: Path) -> dict:
    sol_sha, sol_bytes = sha256_file(sol_path)
    vals = {}
    claimed_obj = None
    with gzip.open(sol_path, "rt", encoding="ascii") as f:
        for lineno, line in enumerate(f, 1):
            s = line.strip()
            if not s or s.startswith("#") or s.startswith("*"):
                continue
            toks = s.split()
            must(len(toks) == 2, f"Bad sol line {lineno}: {line!r}")
            k, v = toks[0], toks[1]
            if k == "=obj=":
                claimed_obj = Fraction(v)
                continue
            must(k in mps["cols"], f"Unknown variable {k!r} in solution at line {lineno}")
            must(k not in vals, f"Duplicate variable {k!r} in solution at line {lineno}")
            vals[k] = Fraction(v)

    int_viols = 0
    bnd_viols = 0
    for c in mps["cols"]:
        x = vals.get(c, Fraction(0))
        if c in mps["int_cols"] and x.denominator != 1:
            int_viols += 1
        lb, ub = mps["col_lb"][c], mps["col_ub"][c]
        if lb is not None and x < lb:
            bnd_viols += 1
        if ub is not None and x > ub:
            bnd_viols += 1

    exact_obj = Fraction(0)
    for c, coef in mps["row_coeffs"]["OBJ"].items():
        exact_obj += coef * vals.get(c, Fraction(0))

    row_viols = 0
    max_viol = Fraction(0)
    rows_checked = 0
    for r, sense in mps["rows"].items():
        if sense == "N":
            continue
        rows_checked += 1
        lhs = Fraction(0)
        for c, coef in mps["row_coeffs"][r].items():
            lhs += coef * vals.get(c, Fraction(0))
        rv = mps["rhs"].get(r, Fraction(0))
        viol = Fraction(0)
        if sense == "E":
            viol = abs(lhs - rv)
        elif sense == "L":
            viol = max(Fraction(0), lhs - rv)
        elif sense == "G":
            viol = max(Fraction(0), rv - lhs)
        if viol > 0:
            row_viols += 1
            if viol > max_viol:
                max_viol = viol

    must(int_viols == 0, f"Integrality violations: {int_viols}")
    must(bnd_viols == 0, f"Bound violations: {bnd_viols}")
    must(row_viols == 0, f"Row violations: {row_viols} (max={max_viol})")
    must(exact_obj == Fraction(-497), f"Expected exact obj -497, got {exact_obj}")
    if claimed_obj is not None:
        must(claimed_obj == exact_obj, f"Claimed obj {claimed_obj} != exact {exact_obj}")

    # Also verify induced simple path geometry on the 30x30 grid!
    active = {(k // 30, k % 30) for k in range(900) if vals.get(f"C{k}", Fraction(0)) == 1}
    must(len(active) == 497, f"Active cell count {len(active)} != 497")
    must((0, 0) in active and (29, 29) in active, "Endpoints missing")
    for (r, c) in active:
        deg = sum(1 for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1)) if (r + dr, c + dc) in active)
        exp = 1 if (r, c) in ((0, 0), (29, 29)) else 2
        must(deg == exp, f"Cell {(r, c)} has deg {deg} != {exp}")
    # BFS connectivity check
    seen = {(0, 0)}
    stack = [(0, 0)]
    while stack:
        r, c = stack.pop()
        for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1)):
            nb = (r + dr, c + dc)
            if nb in active and nb not in seen:
                seen.add(nb)
                stack.append(nb)
    must(len(seen) == 497, f"Active subgraph not single connected path: reached {len(seen)}/497")

    return {
        "sol_path": str(sol_path),
        "sol_sha256": sol_sha,
        "sol_bytes": sol_bytes,
        "exact_obj": str(exact_obj),
        "int_violations": int_viols,
        "bound_violations": bnd_viols,
        "rows_checked": rows_checked,
        "row_violations": row_viols,
        "max_violation": str(max_viol),
        "induced_path_verified": True,
        "active_cells": len(active),
    }


def verify_mps_induced_path_reduction(mps: dict) -> dict:
    """Prove from raw MPS that every feasible integer solution induces a single
    chordless simple path from (0,0) to (29,29) on the 30x30 grid satisfying
    all fixed cells and R3742: x(10,14)+x(14,9)+x(16,12) == 2."""
    must(len(mps["cols"]) == 8100, f"Expected 8100 cols, got {len(mps['cols'])}")
    grid_cols = {f"C{k}" for k in range(900)}
    must(mps["int_cols"] == grid_cols, "Integer columns are not exactly C0..C899")
    must(mps["row_coeffs"]["OBJ"] == {f"C{k}": Fraction(-1) for k in range(900)},
         "OBJ is not exactly -sum(C0..C899)")

    grid = [[-1] * 30 for _ in range(30)]
    for k in range(900):
        c = f"C{k}"
        lb, ub = mps["col_lb"][c], mps["col_ub"][c]
        r, col = divmod(k, 30)
        if lb == 0 and ub == 0:
            grid[r][col] = 0
        elif lb == 1 and ub == 1:
            grid[r][col] = 1
        elif lb == 0 and ub == 1:
            grid[r][col] = -1
        else:
            raise RuntimeError(f"Non-binary bounds on {c}: [{lb}, {ub}]")

    must(grid[0][0] == 1 and grid[29][29] == 1, "Endpoints (0,0) and (29,29) not fixed to 1")

    # Verify all flow variables are nonnegative
    for k in range(900, 8100):
        c = f"C{k}"
        must(c in mps["cols"], f"Missing flow col {c}")
        must(mps["col_lb"][c] is not None and mps["col_lb"][c] >= 0,
             f"Flow col {c} has negative lower bound {mps['col_lb'][c]}")

    # Check degree constraints, 2x2 constraints, endpoint deg=1, and R3742 verbatim
    def neighbors(idx: int) -> set[int]:
        r, c = divmod(idx, 30)
        out = set()
        for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1)):
            nr, nc = r + dr, c + dc
            if 0 <= nr < 30 and 0 <= nc < 30:
                out.add(30 * nr + nc)
        return out

    deg_lb_ok = set()
    deg_ub_ok = set()
    sq2x2_ok = set()
    ep_deg1_ok = set()
    r3742_verified = False

    # Flow structures
    cap_zero_ok = set()        # cell idx where x_v = 0 forces all 8 incident flows = 0
    bal_lb_ok = set()          # cell idx where x_v = 1 forces sum(in) - sum(out) >= 1
    in_vars = {}               # cell idx -> frozenset of 4 in-flow cols
    out_vars = {}              # cell idx -> frozenset of 4 out-flow cols
    zero_fixed_flows = set()   # flow cols forced = 0 (by FX 0 or E row x == 0)
    flow_eq_pairs = []         # (c1, c2) where c1 == c2

    for k in range(900, 8100):
        c = f"C{k}"
        if mps["col_lb"][c] == 0 and mps["col_ub"][c] == 0:
            zero_fixed_flows.add(c)

    for rname, sense in mps["rows"].items():
        if sense == "N":
            continue
        ents = mps["row_coeffs"][rname]
        rv = mps["rhs"].get(rname, Fraction(0))
        if rname == "R3742":
            must(sense == "E" and rv == 2 and ents == {
                "C314": Fraction(1), "C429": Fraction(1), "C492": Fraction(1)
            }, f"R3742 mismatch: {sense} {ents} = {rv}")
            r3742_verified = True

        # Check pure grid rows
        if set(ents.keys()).issubset(grid_cols):
            idxs = {int(c[1:]): v for c, v in ents.items()}
            # Endpoint deg=1
            if sense == "E" and rv == 1 and idxs == {1: 1, 30: 1}:
                ep_deg1_ok.add(0)
            elif sense == "E" and rv == 1 and idxs == {869: 1, 898: 1}:
                ep_deg1_ok.add(899)
            # 2x2 block sum <= 3
            elif sense == "L" and rv == 3 and len(idxs) == 4 and set(idxs.values()) == {1}:
                ks = sorted(idxs.keys())
                r0, c0 = divmod(ks[0], 30)
                if ks == [30*r0+c0, 30*r0+c0+1, 30*(r0+1)+c0, 30*(r0+1)+c0+1]:
                    sq2x2_ok.add((r0, c0))
            # deg LB: sum_{u in N(v)} x_u - 2 x_v >= 0
            elif sense == "G" and rv == 0:
                neg2 = [k for k, v in idxs.items() if v == -2]
                pos1 = {k for k, v in idxs.items() if v == 1}
                if len(neg2) == 1 and len(pos1) + 1 == len(idxs) and pos1 == neighbors(neg2[0]):
                    deg_lb_ok.add(neg2[0])
            # deg UB: sum_{u in N(v)} x_u + 2 x_v <= 4
            elif sense == "L" and rv == 4:
                pos2 = [k for k, v in idxs.items() if v == 2]
                pos1 = {k for k, v in idxs.items() if v == 1}
                if len(pos2) == 1 and len(pos1) + 1 == len(idxs) and pos1 == neighbors(pos2[0]):
                    deg_ub_ok.add(pos2[0])
        else:
            # Flow rows
            g_ents = {c: v for c, v in ents.items() if c in grid_cols}
            f_ents = {c: v for c, v in ents.items() if c not in grid_cols}
            # Single flow == 0
            if sense == "E" and rv == 0 and len(g_ents) == 0 and len(f_ents) == 1:
                c_only = next(iter(f_ents.keys()))
                zero_fixed_flows.add(c_only)
            # Paired edge equality f1 - f2 == 0
            elif sense == "E" and rv == 0 and len(g_ents) == 0 and len(f_ents) == 2:
                vs = list(f_ents.values())
                if sorted(vs) == [Fraction(-1), Fraction(1)]:
                    ks = sorted(f_ents.keys())
                    flow_eq_pairs.append((ks[0], ks[1]))
            # Capacity row: sum_{8 flows} - M*x_v <= 0 (with M > 0)
            elif sense == "L" and rv == 0 and len(g_ents) == 1 and len(f_ents) == 8:
                gc, gv = next(iter(g_ents.items()))
                if gv < 0 and set(f_ents.values()) == {Fraction(1)}:
                    ci = int(gc[1:])
                    expected_f = {f"C{ci + 900 * t}" for t in range(1, 9)}
                    if set(f_ents.keys()) == expected_f:
                        cap_zero_ok.add(ci)
            # Flow balance when x_v = 1:
            # Case A (xmas10): sum(in) - sum(out) - M*x_v >= 1 - M (M = 513, rhs = -512)
            # Case B (xmas10-2): sum(in) - sum(out) - 1*x_v == 0
            elif len(g_ents) == 1 and len(f_ents) == 8 and sense in ("G", "E"):
                gc, gv = next(iter(g_ents.items()))
                ci = int(gc[1:])
                pos_f = {c for c, v in f_ents.items() if v == 1}
                neg_f = {c for c, v in f_ents.items() if v == -1}
                if len(pos_f) == 4 and len(neg_f) == 4:
                    # Check at x_v = 1: sum(pos_f) - sum(neg_f) >= rv - gv
                    if rv - gv >= 1:
                        in_vars[ci] = frozenset(pos_f)
                        out_vars[ci] = frozenset(neg_f)
                        bal_lb_ok.add(ci)

    must(r3742_verified, "R3742 verbatim equality NOT found!")
    must(ep_deg1_ok == {0, 899}, f"Endpoint deg=1 incomplete: {ep_deg1_ok}")
    must(deg_lb_ok == set(range(1, 899)), f"deg_lb missing: {set(range(1,899)) - deg_lb_ok}")
    must(deg_ub_ok == set(range(1, 899)), f"deg_ub missing: {set(range(1,899)) - deg_ub_ok}")
    must(len(sq2x2_ok) == 841, f"2x2 blocks count {len(sq2x2_ok)} != 841")
    must(cap_zero_ok == set(range(900)), f"cap_zero missing: {set(range(900)) - cap_zero_ok}")
    must(bal_lb_ok == set(range(1, 899)), f"bal_lb missing: {set(range(1,899)) - bal_lb_ok}")

    # Verify exact 1-to-1 pairing of flow variables across adjacent grid cells!
    # Every active-cell flow var must either be fixed to 0 (border) OR uniquely paired with
    # an opposite-direction flow var on an orthogonal neighbor cell.
    all_in = {v: ci for ci, s in in_vars.items() for v in s}
    all_out = {v: ci for ci, s in out_vars.items() for v in s}
    # Add endpoints 0 and 899 using the canonical slot convention (900..3600 in, 4500..7200 out)
    # and verify it matches all 898 interior cells!
    for ci in range(1, 899):
        must(in_vars[ci] == {f"C{ci + 900 * t}" for t in (1, 2, 3, 4)}, f"in_vars mismatch at {ci}")
        must(out_vars[ci] == {f"C{ci + 900 * t}" for t in (5, 6, 7, 8)}, f"out_vars mismatch at {ci}")
    for ci in (0, 899):
        for t in (1, 2, 3, 4):
            all_in[f"C{ci + 900 * t}"] = ci
        for t in (5, 6, 7, 8):
            all_out[f"C{ci + 900 * t}"] = ci

    paired_in = set()
    paired_out = set()
    for a, b in flow_eq_pairs:
        # Must pair one in-flow and one out-flow on orthogonally adjacent cells!
        if a in all_in and b in all_out:
            fi, fo = a, b
        elif b in all_in and a in all_out:
            fi, fo = b, a
        else:
            raise RuntimeError(f"Flow pair ({a}, {b}) is not (in, out)")
        ci_in, ci_out = all_in[fi], all_out[fo]
        must(ci_out in neighbors(ci_in), f"Flow pair ({fi}@{ci_in}, {fo}@{ci_out}) not adjacent!")
        must(fi not in paired_in and fo not in paired_out, f"Duplicate flow pairing ({fi}, {fo})")
        paired_in.add(fi)
        paired_out.add(fo)

    # Every in/out flow variable must be EITHER paired OR fixed to 0!
    unaccounted_in = set(all_in.keys()) - paired_in - zero_fixed_flows
    unaccounted_out = set(all_out.keys()) - paired_out - zero_fixed_flows
    must(not unaccounted_in, f"Unaccounted in-flows: {len(unaccounted_in)}")
    must(not unaccounted_out, f"Unaccounted out-flows: {len(unaccounted_out)}")
    # Confirm no cycle can exist: for any cycle C subseteq {1..898}, summing (in - out) >= |C| >= 4,
    # whereas every paired edge inside C cancels (in==out) and every boundary edge goes to an inactive
    # cell where capacity forces flow==0, or is a zero_fixed_flow, so sum(in - out) == 0. Contradiction!

    # Check raw-wall crossable columns on seam 15/16
    crossable_15_16 = [c for c in range(30) if grid[15][c] != 0 and grid[16][c] != 0]
    grid_hash = sha256_bytes(json.dumps(grid).encode("ascii"))

    return {
        "r3742_verified_verbatim": True,
        "fixed0": sum(1 for r in range(30) for c in range(30) if grid[r][c] == 0),
        "fixed1": sum(1 for r in range(30) for c in range(30) if grid[r][c] == 1),
        "free": sum(1 for r in range(30) for c in range(30) if grid[r][c] == -1),
        "deg_lb_count": len(deg_lb_ok),
        "deg_ub_count": len(deg_ub_ok),
        "sq2x2_count": len(sq2x2_ok),
        "cap_zero_count": len(cap_zero_ok),
        "bal_lb_count": len(bal_lb_ok),
        "paired_flow_edges": len(flow_eq_pairs),
        "zero_fixed_flows": len(zero_fixed_flows),
        "crossable_cols_15_16": crossable_15_16,
        "grid_sha256": grid_hash,
        "grid": grid,
    }


def verify_bb_partition_completeness(cert: dict, grid: list[list[int]]) -> dict:
    """Exhaustive exact Boolean truth-table completeness proof over ALL branching
    variables with raw MPS equality R3742 enforced."""
    must(cert["transpose"] == 0, f"Unexpected transpose={cert['transpose']}")
    must(cert["strips"] == [[0, 15], [16, 29]], f"Unexpected strips={cert['strips']}")
    must(cert["scale"] == 1000000, f"Unexpected scale={cert['scale']}")
    must(cert["target_strict_scaled"] == 498000000, "Unexpected target_strict_scaled")

    tree = cert["tree"]
    must(tree["type"] == "r3742_split", f"Unexpected root type: {tree['type']}")
    eq_cells = [tuple(x) for x in tree["equality_cells"]]
    must(eq_cells == [(10, 14), (14, 9), (16, 12)], f"Unexpected root eq_cells: {eq_cells}")
    must(tree["equality_rhs"] == 2, f"Unexpected root eq_rhs: {tree['equality_rhs']}")

    # Walk tree, verifying every internal split adds exact complementary constraints
    leaves = []

    def walk(node: dict, path_fixes: dict[tuple[int, int], int]) -> None:
        t = node["type"]
        if t == "r3742_split":
            must(len(node["children"]) == 3, f"r3742_split must have 3 children, got {len(node['children'])}")
            # Determine which of the 3 feasible R3742 assignments each child covers by inspecting its branch_fixes
            seen_triples = set()
            for ch in node["children"]:
                # Extract fixes on eq_cells from a leaf underneath
                sub_leaves = []
                def _get_leaves(u):
                    if u["type"] == "pruned_leaf":
                        sub_leaves.append(u)
                    elif u["type"] == "binary_cell_split":
                        _get_leaves(u["child_0"])
                        _get_leaves(u["child_1"])
                    else:
                        raise RuntimeError(f"Unexpected nested node type {u['type']}")
                _get_leaves(ch)
                must(len(sub_leaves) > 0, "Empty subtree")
                f0 = {(r, c): v for r, c, v in sub_leaves[0]["branch_fixes"]}
                triple = tuple(f0[cell] for cell in eq_cells)
                must(all(v in (0, 1) for v in triple) and sum(triple) == 2,
                     f"Invalid R3742 triple {triple}")
                must(triple not in seen_triples, f"Duplicate R3742 triple {triple}")
                seen_triples.add(triple)
                child_fixes = dict(path_fixes)
                for cell, val in zip(eq_cells, triple):
                    child_fixes[cell] = val
                walk(ch, child_fixes)
            must(seen_triples == {(0, 1, 1), (1, 0, 1), (1, 1, 0)},
                 f"Incomplete R3742 split: {seen_triples}")
        elif t == "binary_cell_split":
            cell = tuple(node["branch_cell"])
            r, c = cell
            must(0 <= r < 30 and 0 <= c < 30, f"Out-of-bounds branch cell {cell}")
            must(cell not in path_fixes, f"Re-branching already fixed cell {cell}")
            f0 = dict(path_fixes); f0[cell] = 0
            f1 = dict(path_fixes); f1[cell] = 1
            walk(node["child_0"], f0)
            walk(node["child_1"], f1)
        elif t == "pruned_leaf":
            lf_fixes = {}
            for item in node["branch_fixes"]:
                must(len(item) == 3, f"Bad fix entry {item}")
                r, c, v = item
                must(isinstance(r, int) and isinstance(c, int) and v in (0, 1), f"Bad fix {item}")
                must(0 <= r < 30 and 0 <= c < 30, f"Fix out of bounds {item}")
                must((r, c) not in lf_fixes, f"Duplicate fix {(r, c)} in {node['name']}")
                lf_fixes[(r, c)] = v
            # CRITICAL HOSTILE CHECK: Leaf fixes must be IDENTICAL to path_fixes (NO hidden extra fixings!)
            must(lf_fixes == path_fixes,
                 f"Leaf {node['name']} branch_fixes {lf_fixes} != tree path {path_fixes}!")
            # Also confirm no branch_fix contradicts raw MPS fixed cells
            for (r, c), v in lf_fixes.items():
                if grid[r][c] != -1:
                    must(grid[r][c] == v, f"Leaf {node['name']} contradicts raw MPS at {(r,c)}")
            leaves.append((node["name"], lf_fixes, node))
        else:
            raise RuntimeError(f"Unknown node type {t!r} (possible open/unpruned leaf!)")

    walk(tree, {})
    must(len(leaves) == cert["n_pruned_leaves"] == 10, f"Expected 10 leaves, got {len(leaves)}")
    must(cert["n_open_leaves"] == 0, f"Nonzero n_open_leaves: {cert['n_open_leaves']}")

    # Independent exhaustive truth-table check over ALL branching variables!
    all_vars = sorted({cell for _, fixes, _ in leaves for cell in fixes})
    total_valid_assignments = 0
    uncovered = 0
    multi_covered = 0
    leaf_hits = Counter()

    for bits in itertools.product((0, 1), repeat=len(all_vars)):
        asgn = dict(zip(all_vars, bits))
        # Enforce raw MPS equality R3742: x(10,14) + x(14,9) + x(16,12) == 2
        if asgn[(10, 14)] + asgn[(14, 9)] + asgn[(16, 12)] != 2:
            continue
        total_valid_assignments += 1
        matched = []
        for lname, fixes, _ in leaves:
            if all(asgn[cell] == val for cell, val in fixes.items()):
                matched.append(lname)
        if len(matched) == 0:
            uncovered += 1
        elif len(matched) > 1:
            multi_covered += 1
        else:
            leaf_hits[matched[0]] += 1

    must(uncovered == 0, f"INCOMPLETE B&B PARTITION: {uncovered} uncovered valid assignments!")
    must(multi_covered == 0, f"OVERLAPPING B&B LEAVES: {multi_covered} overlapping assignments!")
    expected_total = 3 * (2 ** (len(all_vars) - 3))
    must(total_valid_assignments == expected_total,
         f"Expected {expected_total} R3742-valid assignments, got {total_valid_assignments}")

    return {
        "n_leaves": len(leaves),
        "branch_vars": [list(v) for v in all_vars],
        "n_branch_vars": len(all_vars),
        "r3742_valid_truth_table_states": total_valid_assignments,
        "uncovered_states": uncovered,
        "overlapping_states": multi_covered,
        "exact_disjoint_partition": True,
        "leaf_state_counts": dict(leaf_hits),
    }


def main() -> None:
    cert_sha, cert_bytes = sha256_file(CERT_PATH)
    cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))

    mps1 = parse_raw_mps_exact(MPS_XMAS10)
    mps2 = parse_raw_mps_exact(MPS_XMAS10_2)

    struct1 = verify_mps_induced_path_reduction(mps1)
    struct2 = verify_mps_induced_path_reduction(mps2)
    must(struct1["grid"] == struct2["grid"], "Grid mismatch between xmas10 and xmas10-2!")

    primal1 = verify_primal_solution_exact(mps1, SOL_XMAS10)
    primal2 = verify_primal_solution_exact(mps2, SOL_XMAS10_2)

    bb_part = verify_bb_partition_completeness(cert, struct1["grid"])

    out = {
        "python_optimize_flag": sys.flags.optimize,
        "cert_sha256": cert_sha,
        "cert_bytes": cert_bytes,
        "xmas10": {
            "mps_gz_sha256": mps1["gz_sha256"],
            "mps_gz_bytes": mps1["gz_bytes"],
            "mps_raw_sha256": mps1["raw_sha256"],
            "mps_raw_bytes": mps1["raw_bytes"],
            "structure": {k: v for k, v in struct1.items() if k != "grid"},
            "primal": primal1,
        },
        "xmas10_2": {
            "mps_gz_sha256": mps2["gz_sha256"],
            "mps_gz_bytes": mps2["gz_bytes"],
            "mps_raw_sha256": mps2["raw_sha256"],
            "mps_raw_bytes": mps2["raw_bytes"],
            "structure": {k: v for k, v in struct2.items() if k != "grid"},
            "primal": primal2,
        },
        "grids_identical_between_xmas10_and_xmas10_2": True,
        "bb_partition": bb_part,
        "status": "PASS_MPS_PRIMAL_AND_BB_PARTITION",
    }
    print(json.dumps(out, indent=2))
    # Standalone invocation prints JSON to stdout without mutating checksummed bundle files.


if __name__ == "__main__":
    main()
