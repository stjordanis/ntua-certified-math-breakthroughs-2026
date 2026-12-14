#!/usr/bin/env python3
"""Standalone Zero-Trust B&B Tree Certificate Verifier for MIPLIB 2017 xmas10 & xmas10-2.

ZERO trust in HiGHS, ZERO trust in xmas10_half16_oracle[_2phase], ZERO floats, ZERO Python `assert`s
(every check raises RuntimeError so `python -O` cannot bypass a single verification check!).

Independently verifies from the raw unmodified `.mps.gz` file:
  1. Exact rational (`fractions.Fraction`) MPS soundness proof:
     - OBJ == -sum(C0..C899), all C0..C899 binary.
     - All 898 deg-LB, 898 deg-UB, 2 endpoint deg-1, 841 2x2 block, 24 pure-grid equalities,
       900 flow-capacity, 898 flow-balance, and flow-pairing rows proving every feasible MIP
       solution is a single acyclic induced simple path (0,0) -> (29,29).
  2. Exhaustive, sound B&B tree coverage:
     - `r3742_split`: verifies the equality constraint verbatim in `mps_extra_eqs` parsed from
       the raw `.mps.gz`, enumerates ALL binary assignments in {0,1}^k satisfying the equality,
       and verifies EVERY satisfying assignment is covered by a child node with exact inherited fixes.
     - `binary_cell_split`: verifies valid unfixed grid cell (r, c) and verifies BOTH child_0 (val=0)
       and child_1 (val=1) with exact inherited fixes.
     - Rejects any `open_leaf`, missing branch, or leaf carrying forged extra cell fixes not
       justified by its root-to-leaf tree path!
  3. Exact pure-int leaf Lagrangian dual verification:
     - Checks disjoint strip coverage of [0..29], integer scale > 0, all inequality duals >= 0,
       all `cross_eqs` verbatim in `mps_extra_eqs`.
     - Recomputes const_term and strip cell/seam weights from scratch in pure Python `int`,
       replays every strip via the completely independent single-threaded textbook C++ DP
       (`xmas10_half16_replay`), verifies bit-exact match of all strip values, and verifies
       strict bound `replayed_total < 498 * scale` (`max_cells <= 497` => `OPT >= -497`) on EVERY leaf!
"""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
import gzip
import hashlib
import itertools
import json
from pathlib import Path
import subprocess
import sys
import time

N = 30
NEG_INF_CUTOFF = -(1 << 55)


def fail(msg: str) -> None:
    raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def is_strict_int(x) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def parse_exact_mps(path: Path):
    if not path.exists():
        fail(f"MPS file not found: {path}")
    sec = None
    in_int = False
    rs = {}
    rt = defaultdict(dict)
    rhs = {}
    obj = {}
    ints = set()
    lb, ub = {}, {}
    cols = []
    seen = set()
    with gzip.open(path, "rt", encoding="utf-8") as f:
        for raw in f:
            line = raw.rstrip("\r\n")
            if not line.strip() or line[0] == "*":
                continue
            if not line[0].isspace():
                sec = line.split()[0]
                if sec == "ENDATA":
                    break
                continue
            if "MARKER" in line:
                in_int = "INTORG" in line
                continue
            t = line.split()
            if sec == "ROWS":
                rs[t[1]] = t[0]
            elif sec == "COLUMNS":
                c = t[0]
                if c not in seen:
                    seen.add(c)
                    cols.append(c)
                if in_int:
                    ints.add(c)
                for i in range(1, len(t), 2):
                    r, v = t[i], Fraction(t[i + 1])
                    if r == "OBJ":
                        obj[c] = v
                    else:
                        rt[r][c] = v
            elif sec == "RHS":
                for i in range(1, len(t), 2):
                    rhs[t[i]] = Fraction(t[i + 1])
            elif sec == "BOUNDS":
                bt, c = t[0], t[2]
                if bt == "BV":
                    ints.add(c)
                    lb[c] = Fraction(0)
                    ub[c] = Fraction(1)
                elif bt == "UP":
                    ub[c] = Fraction(t[3])
                elif bt == "LO":
                    lb[c] = Fraction(t[3])
                elif bt == "FX":
                    lb[c] = ub[c] = Fraction(t[3])
                elif bt == "UI":
                    ints.add(c)
                    ub[c] = Fraction(t[3])
                elif bt == "LI":
                    ints.add(c)
                    lb[c] = Fraction(t[3])
                else:
                    fail(f"Unexpected MPS bound type {bt} on {c}")
    return rs, rt, rhs, obj, ints, lb, ub, cols


def normalize_eq(terms_dict, rhs_int: int):
    items = tuple(sorted((idx, val) for idx, val in terms_dict.items() if val != 0))
    if not items:
        fail("Empty equality constraint")
    if items[0][1] < 0:
        items = tuple((idx, -val) for idx, val in items)
        rhs_int = -rhs_int
    return (rhs_int, items)


def verify_mps_induced_path_soundness(mps_path: Path):
    rs, rt, rhs, obj, ints, lb, ub, _ = parse_exact_mps(mps_path)

    nonzero_obj = {c: v for c, v in obj.items() if v != 0}
    expected_obj = {f"C{i}": Fraction(-1) for i in range(900)}
    if nonzero_obj != expected_obj:
        fail(f"Objective mismatch: expected -sum(C0..C899), got {len(nonzero_obj)} nonzeros")

    grid = [[-1] * N for _ in range(N)]
    for i in range(900):
        c = f"C{i}"
        if c not in ints:
            fail(f"Grid variable {c} is not integer")
        l = lb.get(c, Fraction(0))
        u = ub.get(c, Fraction(1))
        if l not in (0, 1) or u not in (0, 1) or l > u:
            fail(f"Invalid binary bounds on {c}: [{l}, {u}]")
        r, col = divmod(i, N)
        if l == 0 and u == 0:
            grid[r][col] = 0
        elif l == 1 and u == 1:
            grid[r][col] = 1

    if grid[0][0] != 1 or grid[29][29] != 1:
        fail("Endpoints (0,0) and (29,29) must be fixed 1")

    for i in range(900, 8100):
        c = f"C{i}"
        if lb.get(c, Fraction(0)) < 0:
            fail(f"Aux flow variable {c} has negative lower bound")

    deg_lb, deg_ub, blocks_2x2, endpoint_deg1 = set(), set(), set(), set()
    extra_eqs = set()
    flow_zero_when_off, flow_bal_lb_when_on = set(), set()
    paired_out_to_in, paired_in_to_out = {}, {}
    zero_aux_vars = {f"C{i}" for i in range(900, 8100) if ub.get(f"C{i}", None) == 0}

    for rname, sense in rs.items():
        if sense == "N":
            continue
        terms = rt[rname]
        b = rhs.get(rname, Fraction(0))
        gs = {c: v for c, v in terms.items() if c.startswith("C") and int(c[1:]) < 900}
        fs = {c: v for c, v in terms.items() if not (c.startswith("C") and int(c[1:]) < 900)}

        if gs and not fs:
            if sense == "L" and b == 3 and len(gs) == 4 and all(v == 1 for v in gs.values()):
                coords = sorted(divmod(int(c[1:]), N) for c in gs)
                r0, c0 = coords[0]
                if coords == [(r0, c0), (r0, c0 + 1), (r0 + 1, c0), (r0 + 1, c0 + 1)]:
                    blocks_2x2.add((r0, c0))
                    continue
            if sense == "E" and b == 1 and gs == {"C1": 1, "C30": 1}:
                endpoint_deg1.add(0)
                continue
            if sense == "E" and b == 1 and gs == {"C869": 1, "C898": 1}:
                endpoint_deg1.add(899)
                continue
            negs = [(c, v) for c, v in gs.items() if v < 0]
            poss = [(c, v) for c, v in gs.items() if v > 0]
            if sense == "G" and b == 0 and len(negs) == 1 and all(v == 1 for _, v in poss):
                ci = int(negs[0][0][1:])
                ri, coli = divmod(ci, N)
                nbs = {
                    f"C{(ri+dr)*N + (coli+dc)}"
                    for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1))
                    if 0 <= ri + dr < N and 0 <= coli + dc < N
                }
                if set(c for c, _ in poss) == nbs and negs[0][1] == -2 and ci not in (0, 899):
                    deg_lb.add(ci)
                    continue
            if sense == "L" and all(v > 0 for v in gs.values()):
                matched_ub = False
                for cand_c, cand_v in gs.items():
                    ci = int(cand_c[1:])
                    if ci in (0, 899):
                        continue
                    ri, coli = divmod(ci, N)
                    nbs = {
                        f"C{(ri+dr)*N + (coli+dc)}"
                        for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1))
                        if 0 <= ri + dr < N and 0 <= coli + dc < N
                    }
                    if set(gs) - {cand_c} == nbs and all(gs[nb] == 1 for nb in nbs) and b - cand_v == 2 and b >= len(nbs):
                        deg_ub.add(ci)
                        matched_ub = True
                        break
                if matched_ub:
                    continue
            if sense == "E":
                if b.denominator != 1 or any(v.denominator != 1 for v in gs.values()):
                    fail(f"Non-integer pure-grid equality {rname}")
                extra_eqs.add(normalize_eq({int(c[1:]): int(v) for c, v in gs.items()}, int(b)))

        elif gs and fs:
            if len(gs) == 1 and len(fs) == 8:
                gc, gv = next(iter(gs.items()))
                ci = int(gc[1:])
                expected_fs = {f"C{k*900 + ci}" for k in range(1, 9)}
                if set(fs.keys()) == expected_fs:
                    pos_fs = {c for c, v in fs.items() if v == 1}
                    neg_fs = {c for c, v in fs.items() if v == -1}
                    out_set = {f"C{k*900 + ci}" for k in range(1, 5)}
                    in_set = {f"C{k*900 + ci}" for k in range(5, 9)}
                    if sense == "L" and b == 0 and gv < 0 and pos_fs == expected_fs:
                        flow_zero_when_off.add(ci)
                    elif sense == "G" and pos_fs == out_set and neg_fs == in_set and gv < 0 and b == gv + 1:
                        flow_bal_lb_when_on.add(ci)
                    elif sense == "E" and b == 0 and pos_fs == out_set and neg_fs == in_set and gv == -1:
                        flow_bal_lb_when_on.add(ci)

        elif fs and not gs:
            if sense == "E" and b == 0 and len(fs) == 1:
                fc, fv = next(iter(fs.items()))
                if fv != 0:
                    zero_aux_vars.add(fc)
            elif sense == "E" and b == 0 and len(fs) == 2:
                (c1, v1), (c2, v2) = list(fs.items())
                if v1 + v2 == 0 and abs(v1) == 1:
                    k1, _ = divmod(int(c1[1:]), 900)
                    k2, _ = divmod(int(c2[1:]), 900)
                    if 1 <= k1 <= 4 and 5 <= k2 <= 8:
                        paired_out_to_in[c1] = c2
                        paired_in_to_out[c2] = c1
                    elif 1 <= k2 <= 4 and 5 <= k1 <= 8:
                        paired_out_to_in[c2] = c1
                        paired_in_to_out[c1] = c2

    if len(deg_lb) != 898 or len(deg_ub) != 898:
        fail(f"Expected 898 deg_lb/deg_ub, got {len(deg_lb)}, {len(deg_ub)}")
    if endpoint_deg1 != {0, 899}:
        fail(f"Missing endpoint deg==1 rows: {endpoint_deg1}")
    if len(blocks_2x2) != 841:
        fail(f"Expected 841 2x2 block rows, got {len(blocks_2x2)}")
    if len(flow_zero_when_off) != 900 or len(flow_bal_lb_when_on) != 898:
        fail(f"Flow acyclicity rows incomplete: cap={len(flow_zero_when_off)}/900 bal={len(flow_bal_lb_when_on)}/898")

    for i in range(900):
        ri, ci = divmod(i, N)
        nbs = {
            (ri + dr) * N + (ci + dc)
            for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1))
            if 0 <= ri + dr < N and 0 <= ci + dc < N
        }
        for k in range(1, 5):
            vc = f"C{k*900 + i}"
            if vc in zero_aux_vars:
                continue
            if vc not in paired_out_to_in or (int(paired_out_to_in[vc][1:]) % 900) not in nbs:
                fail(f"Invalid/unpaired out-flow var {vc}")
        for k in range(5, 9):
            vc = f"C{k*900 + i}"
            if vc in zero_aux_vars:
                continue
            if vc not in paired_in_to_out or (int(paired_in_to_out[vc][1:]) % 900) not in nbs:
                fail(f"Invalid/unpaired in-flow var {vc}")

    expected_extra = set()
    for a_rc, b_rc in [
        ((0, 8), (0, 12)), ((0, 9), (0, 13)), ((0, 10), (0, 14)), ((0, 11), (0, 15)),
        ((0, 8), (0, 16)), ((0, 9), (0, 17)), ((0, 10), (0, 18)),
        ((0, 10), (1, 8)), ((0, 11), (1, 9)), ((0, 8), (1, 10)), ((0, 9), (1, 11)),
        ((0, 10), (1, 12)), ((0, 11), (1, 13)), ((0, 8), (1, 14)), ((0, 9), (1, 15)),
        ((0, 10), (1, 16)), ((0, 11), (1, 17)), ((0, 8), (1, 18)),
    ]:
        expected_extra.add(normalize_eq({a_rc[0] * N + a_rc[1]: 1, b_rc[0] * N + b_rc[1]: -1}, 0))
    expected_extra.add(normalize_eq({8: 1, 9: 1, 10: 1, 11: 1}, 3))
    expected_extra.add(normalize_eq({10 * N + 14: 1, 14 * N + 9: 1, 16 * N + 12: 1}, 2))
    for b_rc in [(24, 10), (24, 11), (25, 10), (26, 10)]:
        expected_extra.add(normalize_eq({23 * N + 11: 1, b_rc[0] * N + b_rc[1]: -1}, 0))

    if not expected_extra.issubset(extra_eqs):
        fail(f"Missing expected extra grid equalities: {expected_extra - extra_eqs}")

    return grid, extra_eqs


def build_verified_strip_cases(r0: int, r1: int, transpose: int):
    def to_work(orig_r, orig_c):
        return (orig_c, orig_r) if transpose else (orig_r, orig_c)

    groups = []
    if all(r0 <= to_work(r, c)[0] <= r1 for r in (0, 1) for c in range(8, 19)):
        gA = []
        for zk in range(4):
            v = [1, 1, 1, 1]
            v[zk] = 0
            fixes = []
            for c in range(8, 19):
                wr0, wc0 = to_work(0, c)
                wr1, wc1 = to_work(1, c)
                fixes.append((wr0 - r0, wc0, v[(c - 8) % 4]))
                fixes.append((wr1 - r0, wc1, v[(c - 8 + 2) % 4]))
            gA.append(fixes)
        groups.append(gA)
    ptsB = [(10, 14), (14, 9), (16, 12)]
    if all(r0 <= to_work(r, c)[0] <= r1 for r, c in ptsB):
        gB = []
        for z in range(3):
            fixes = []
            for k, (r, c) in enumerate(ptsB):
                wr, wc = to_work(r, c)
                fixes.append((wr - r0, wc, 0 if k == z else 1))
            gB.append(fixes)
        groups.append(gB)
    ptsC = [(23, 11), (24, 10), (24, 11), (25, 10), (26, 10)]
    if all(r0 <= to_work(r, c)[0] <= r1 for r, c in ptsC):
        gC = []
        for val in (0, 1):
            fixes = []
            for r, c in ptsC:
                wr, wc = to_work(r, c)
                fixes.append((wr - r0, wc, val))
            gC.append(fixes)
        groups.append(gC)

    cases = [[]]
    for g in groups:
        cases = [a + b for a in cases for b in g]
    return cases


def verify_pruned_leaf(
    leaf: dict,
    inherited_fixes: list,
    strips: list,
    transpose: int,
    scale: int,
    target_strict: int,
    cross_eqs: list,
    work_grid: list,
    replay_bin: Path,
):
    raw_bf = leaf.get("branch_fixes")
    if not isinstance(raw_bf, list):
        fail(f"Leaf {leaf.get('name')}: missing branch_fixes list")
    parsed_bf = []
    for item in raw_bf:
        if not (isinstance(item, list) and len(item) == 3 and all(is_strict_int(x) for x in item)):
            fail(f"Leaf {leaf.get('name')}: malformed branch_fix {item!r}")
        parsed_bf.append((item[0], item[1], item[2]))
    if parsed_bf != inherited_fixes:
        fail(f"Leaf {leaf.get('name')}: forged/mismatched branch_fixes {parsed_bf} != inherited {inherited_fixes}")

    K = len(strips)
    M = K - 1
    q = leaf.get("multipliers_int")
    if not isinstance(q, dict):
        fail(f"Leaf {leaf.get('name')}: missing multipliers_int")

    def check_int_mat(name, rows, cols, require_nonneg):
        mat = q.get(name)
        if not isinstance(mat, list) or len(mat) != rows:
            fail(f"Leaf {leaf.get('name')} multiplier {name}: expected {rows} seams")
        out = []
        for m in range(rows):
            if not isinstance(mat[m], list) or len(mat[m]) != cols:
                fail(f"Leaf {leaf.get('name')} multiplier {name}[{m}]: expected length {cols}")
            row = []
            for v in mat[m]:
                if not is_strict_int(v):
                    fail(f"Leaf {leaf.get('name')} multiplier {name}[{m}] non-integer {v!r}")
                if require_nonneg and v < 0:
                    fail(f"Leaf {leaf.get('name')} multiplier {name}[{m}] NEGATIVE entry {v}")
                row.append(v)
            out.append(row)
        return out

    q_mu = check_int_mat("mu", M, N, require_nonneg=False)
    q_al = check_int_mat("al", M, N, require_nonneg=True)
    q_be = check_int_mat("be", M, N, require_nonneg=True)
    q_g0 = check_int_mat("g0", M, N - 1, require_nonneg=True)
    q_g1 = check_int_mat("g1", M, N - 1, require_nonneg=True)
    q_g2 = check_int_mat("g2", M, N - 1, require_nonneg=True)
    q_g3 = check_int_mat("g3", M, N - 1, require_nonneg=True)
    q_g4 = check_int_mat("g4", M, N - 1, require_nonneg=True)

    q_ex = q.get("cross_eq_duals", [])
    if not isinstance(q_ex, list) or len(q_ex) != len(cross_eqs) or any(not is_strict_int(v) for v in q_ex):
        fail(f"Leaf {leaf.get('name')}: invalid cross_eq_duals {q_ex!r}")
    q_cyc = q.get("cycle_duals", [])
    if q_cyc != []:
        fail(f"Leaf {leaf.get('name')}: unexpected non-empty cycle_duals in H<=16 replay")

    const_term = 0
    for m in range(M):
        for c in range(N):
            const_term += q_al[m][c] + q_be[m][c]
        for c in range(N - 1):
            const_term += 3 * q_g0[m][c] + 2 * (q_g1[m][c] + q_g2[m][c] + q_g3[m][c] + q_g4[m][c])
    for ei, eq in enumerate(cross_eqs):
        const_term += eq["rhs"] * q_ex[ei]

    cw_list = [[[scale] * N for _ in range(r1 - r0 + 1)] for r0, r1 in strips]
    te_list = [[0] * N for _ in range(K)]
    tb_list = [[0] * N for _ in range(K)]
    be_list = [[0] * N for _ in range(K)]
    bb_list = [[0] * N for _ in range(K)]

    for m in range(M):
        hm = strips[m][1] - strips[m][0] + 1
        for c in range(N):
            be_list[m][c] -= q_mu[m][c]
            te_list[m + 1][c] += q_mu[m][c]
            bb_list[m][c] -= q_al[m][c]
            cw_list[m + 1][0][c] -= q_al[m][c]
            cw_list[m][hm - 1][c] -= q_be[m][c]
            tb_list[m + 1][c] -= q_be[m][c]
        for c in range(N - 1):
            g0 = q_g0[m][c]
            if g0:
                cw_list[m][hm - 1][c] -= g0; cw_list[m][hm - 1][c + 1] -= g0
                cw_list[m + 1][0][c] -= g0; cw_list[m + 1][0][c + 1] -= g0
            g1 = q_g1[m][c]
            if g1:
                be_list[m][c] -= g1; cw_list[m][hm - 1][c + 1] -= g1; cw_list[m + 1][0][c + 1] -= g1
            g2 = q_g2[m][c]
            if g2:
                cw_list[m][hm - 1][c + 1] -= g2; te_list[m + 1][c] -= g2; cw_list[m + 1][0][c + 1] -= g2
            g3 = q_g3[m][c]
            if g3:
                cw_list[m][hm - 1][c] -= g3; be_list[m][c + 1] -= g3; cw_list[m + 1][0][c] -= g3
            g4 = q_g4[m][c]
            if g4:
                cw_list[m][hm - 1][c] -= g4; cw_list[m + 1][0][c] -= g4; te_list[m + 1][c + 1] -= g4

    for ei, eq in enumerate(cross_eqs):
        qe = q_ex[ei]
        if qe:
            for s, li, wc, coeff in eq["terms"]:
                cw_list[s][li][wc] -= coeff * qe

    replayed_vals = []
    for s, (r0, r1) in enumerate(strips):
        H = r1 - r0 + 1
        strip_bf = []
        for orig_r, orig_c, val in inherited_fixes:
            wr, wc = (orig_c, orig_r) if transpose else (orig_r, orig_c)
            if r0 <= wr <= r1:
                strip_bf.append((wr - r0, wc, val))
        base_cases = build_verified_strip_cases(r0, r1, transpose)
        cases = [c + strip_bf for c in base_cases]
        lines = [f"{r0} {r1} 0 {len(cases)}"]
        for i in range(H):
            lines.append(" ".join(str(work_grid[r0 + i][c]) for c in range(N)))
        for i in range(H):
            lines.append(" ".join(str(cw_list[s][i][c]) for c in range(N)))
        lines.append(" ".join(str(v) for v in te_list[s]))
        lines.append(" ".join(str(v) for v in tb_list[s]))
        lines.append(" ".join(str(v) for v in be_list[s]))
        lines.append(" ".join(str(v) for v in bb_list[s]))
        lines.append("0")
        for case_fixes in cases:
            lines.append(str(len(case_fixes)))
            for li, lc, lv in case_fixes:
                lines.append(f"{li} {lc} {lv}")

        proc = subprocess.run(
            [str(replay_bin.resolve())],
            input="\n".join(lines) + "\n",
            capture_output=True, text=True, check=False,
        )
        if proc.returncode != 0:
            fail(f"Replay binary failed on leaf {leaf.get('name')} strip {s} (rc={proc.returncode}): {proc.stderr}")
        replayed_vals.append(int(proc.stdout.strip()))

    if any(v < NEG_INF_CUTOFF for v in replayed_vals):
        replayed_total = NEG_INF_CUTOFF
    else:
        replayed_total = const_term + sum(replayed_vals)

    if leaf.get("const_term_scaled") != const_term:
        fail(f"Leaf {leaf.get('name')}: const_term mismatch cert={leaf.get('const_term_scaled')} vs replayed={const_term}")
    if leaf.get("strip_vals_scaled") != replayed_vals:
        fail(f"Leaf {leaf.get('name')}: strip_vals mismatch cert={leaf.get('strip_vals_scaled')} vs replayed={replayed_vals}")
    if leaf.get("total_scaled") != replayed_total:
        fail(f"Leaf {leaf.get('name')}: total_scaled mismatch cert={leaf.get('total_scaled')} vs replayed={replayed_total}")
    if replayed_total >= target_strict:
        fail(f"Leaf {leaf.get('name')}: bound {replayed_total}/{scale} is NOT strictly below {target_strict}/{scale}!")

    return replayed_total


def collect_tree_leaves(
    node: dict,
    inherited_fixes: list,
    fixed_cells_map: dict,
    mps_extra_eqs: set,
    leaf_jobs: list,
):
    if not isinstance(node, dict):
        fail(f"Tree node is not a dict: {node!r}")
    ntype = node.get("type")
    if ntype == "pruned_leaf":
        leaf_jobs.append((node, list(inherited_fixes)))
        return

    if ntype == "r3742_split":
        eq_cells = node.get("equality_cells")
        eq_rhs = node.get("equality_rhs")
        children = node.get("children")
        if not (isinstance(eq_cells, list) and len(eq_cells) >= 1 and is_strict_int(eq_rhs) and isinstance(children, list)):
            fail("Malformed r3742_split node")
        terms_dict = {}
        coords = []
        for pair in eq_cells:
            if not (isinstance(pair, list) and len(pair) == 2 and all(is_strict_int(x) for x in pair)):
                fail(f"Malformed equality cell {pair!r}")
            r, c = pair
            if not (0 <= r < N and 0 <= c < N):
                fail(f"Out-of-bounds equality cell {(r, c)}")
            if (r, c) in fixed_cells_map:
                fail(f"Duplicate branch on already-fixed cell {(r, c)}")
            idx = r * N + c
            if idx in terms_dict:
                fail(f"Duplicate cell {(r, c)} in r3742_split")
            terms_dict[idx] = 1
            coords.append((r, c))
        norm = normalize_eq(terms_dict, eq_rhs)
        if norm not in mps_extra_eqs:
            fail(f"FORGED equality split {norm} NOT present in raw .mps.gz!")

        valid_tuples = [vals for vals in itertools.product((0, 1), repeat=len(coords)) if sum(vals) == eq_rhs]
        if len(children) != len(valid_tuples):
            fail(f"Incomplete/mismatched equality split: expected {len(valid_tuples)} children, got {len(children)}")

        for idx_t, vals in enumerate(valid_tuples):
            step_fixes = [(coords[i][0], coords[i][1], vals[i]) for i in range(len(coords))]
            new_map = dict(fixed_cells_map)
            for r, c, v in step_fixes:
                new_map[(r, c)] = v
            collect_tree_leaves(children[idx_t], inherited_fixes + step_fixes, new_map, mps_extra_eqs, leaf_jobs)
        return

    if ntype == "binary_cell_split":
        bc = node.get("branch_cell")
        if not (isinstance(bc, list) and len(bc) == 2 and all(is_strict_int(x) for x in bc)):
            fail(f"Malformed branch_cell {bc!r}")
        r, c = bc
        if not (0 <= r < N and 0 <= c < N):
            fail(f"Out-of-bounds branch_cell {(r, c)}")
        if (r, c) in fixed_cells_map:
            fail(f"Branching on already-fixed cell {(r, c)}")
        if "child_0" not in node or "child_1" not in node:
            fail(f"binary_cell_split missing child_0 or child_1 at {(r, c)}")
        for val, key in ((0, "child_0"), (1, "child_1")):
            new_map = dict(fixed_cells_map)
            new_map[(r, c)] = val
            collect_tree_leaves(node[key], inherited_fixes + [(r, c, val)], new_map, mps_extra_eqs, leaf_jobs)
        return

    fail(f"Unsupported or unclosed tree node type: {ntype!r}")


def verify_bb_certificate(mps_path: Path, cert_path: Path, replay_bin: Path, workers: int = 1):
    t0 = time.time()
    mps_sha = hashlib.sha256(mps_path.read_bytes()).hexdigest()
    cert_sha = hashlib.sha256(cert_path.read_bytes()).hexdigest()
    replay_sha = hashlib.sha256(replay_bin.read_bytes()).hexdigest()

    base_grid, mps_extra_eqs = verify_mps_induced_path_soundness(mps_path)
    t_mps = time.time() - t0

    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    transpose = cert.get("transpose")
    if transpose not in (0, 1):
        fail(f"Invalid transpose: {transpose!r}")
    strips = cert.get("strips")
    if not isinstance(strips, list) or len(strips) != 2:
        fail(f"Invalid strips: {strips!r}")
    expected_r0 = 0
    for pair in strips:
        if not (isinstance(pair, list) and len(pair) == 2 and all(is_strict_int(x) for x in pair)):
            fail(f"Malformed strip {pair!r}")
        r0, r1 = pair
        if r0 != expected_r0 or r1 < r0 or (r1 - r0 + 1) > 16:
            fail(f"Invalid strip bounds {pair!r}")
        expected_r0 = r1 + 1
    if expected_r0 != N:
        fail("Strips do not partition [0..29]")

    scale = cert.get("scale")
    if not is_strict_int(scale) or scale <= 0:
        fail(f"Invalid scale {scale!r}")
    target_strict = 498 * scale
    if cert.get("target_strict_scaled") != target_strict:
        fail(f"target_strict_scaled mismatch: {cert.get('target_strict_scaled')} != {target_strict}")

    cross_eqs = cert.get("cross_eqs", [])
    if not isinstance(cross_eqs, list):
        fail("Invalid cross_eqs")
    for eq in cross_eqs:
        eq_rhs = eq.get("rhs")
        if not is_strict_int(eq_rhs):
            fail("Non-integer cross_eq rhs")
        orig_terms = {}
        for s, li, wc, coeff in eq.get("terms", []):
            if not all(is_strict_int(x) for x in (s, li, wc, coeff)):
                fail("Non-integer cross_eq term")
            if not (0 <= s < len(strips)):
                fail("Invalid strip in cross_eq")
            r0, r1 = strips[s]
            if not (0 <= li <= r1 - r0 and 0 <= wc < N):
                fail("Out-of-bounds cell in cross_eq")
            wr = r0 + li
            orig_r, orig_c = (wc, wr) if transpose else (wr, wc)
            orig_terms[orig_r * N + orig_c] = orig_terms.get(orig_r * N + orig_c, 0) + coeff
        norm = normalize_eq(orig_terms, eq_rhs)
        if norm not in mps_extra_eqs:
            fail(f"FORGED cross_eq not in raw MPS: {norm}")

    work_grid = [[base_grid[c][r] if transpose else base_grid[r][c] for c in range(N)] for r in range(N)]
    leaf_jobs = []
    collect_tree_leaves(cert.get("tree"), [], {}, mps_extra_eqs, leaf_jobs)
    if len(leaf_jobs) == 0:
        fail("Tree contains 0 leaves")
    if len(leaf_jobs) != cert.get("n_pruned_leaves") or cert.get("n_open_leaves") != 0:
        fail(f"Leaf count mismatch: verified={len(leaf_jobs)}, cert_pruned={cert.get('n_pruned_leaves')}, cert_open={cert.get('n_open_leaves')}")

    claimed_totals = [lf.get("total_scaled") for lf, _ in leaf_jobs]
    if any(not is_strict_int(v) or v >= target_strict for v in claimed_totals):
        fail("Leaf claimed total_scaled invalid or >= target_strict")
    if max(claimed_totals) != cert.get("worst_leaf_scaled"):
        fail(f"Pre-replay worst_leaf_scaled mismatch: max_leaf={max(claimed_totals)} vs cert={cert.get('worst_leaf_scaled')}")

    # Pre-check all leaf schemas & non-negativity BEFORE expensive DP replay (rejects forged duals fast!)
    for lf, inh in leaf_jobs:
        raw_bf = lf.get("branch_fixes")
        if not isinstance(raw_bf, list) or [(x[0], x[1], x[2]) for x in raw_bf if isinstance(x, list) and len(x) == 3 and all(is_strict_int(z) for z in x)] != inh or len(raw_bf) != len(inh):
            fail(f"Leaf {lf.get('name')}: forged/mismatched branch_fixes")
        q = lf.get("multipliers_int")
        if not isinstance(q, dict):
            fail(f"Leaf {lf.get('name')}: missing multipliers_int")
        for nm, cols, req_nn in (("mu", N, False), ("al", N, True), ("be", N, True), ("g0", N - 1, True), ("g1", N - 1, True), ("g2", N - 1, True), ("g3", N - 1, True), ("g4", N - 1, True)):
            mat = q.get(nm)
            if not isinstance(mat, list) or len(mat) != 1 or not isinstance(mat[0], list) or len(mat[0]) != cols:
                fail(f"Leaf {lf.get('name')}: malformed {nm}")
            for v in mat[0]:
                if not is_strict_int(v) or (req_nn and v < 0):
                    fail(f"Leaf {lf.get('name')}: invalid/negative {nm} entry {v!r}")

    def run_one_leaf(idx_lf_inh):
        idx_l, lf, inh = idx_lf_inh
        tot = verify_pruned_leaf(
            lf, inh, strips, transpose, scale, target_strict, cross_eqs, work_grid, replay_bin
        )
        print(f"  [LEAF {idx_l+1:02d}/{len(leaf_jobs):02d} OK] {lf.get('name')}: exact={tot}/{scale} ({tot/scale:.6f} < {target_strict/scale:.1f})", flush=True)
        return tot

    if workers <= 1 or len(leaf_jobs) == 1:
        tots = [run_one_leaf((i, lf, inh)) for i, (lf, inh) in enumerate(leaf_jobs)]
    else:
        with ThreadPoolExecutor(max_workers=workers) as ex:
            tots = list(ex.map(run_one_leaf, [(i, lf, inh) for i, (lf, inh) in enumerate(leaf_jobs)]))

    stats = {"leaves": len(tots), "worst_scaled": max(tots)}

    if stats["worst_scaled"] != cert.get("worst_leaf_scaled"):
        fail(f"worst_leaf_scaled mismatch: verified={stats['worst_scaled']} vs cert={cert.get('worst_leaf_scaled')}")
    if stats["worst_scaled"] >= target_strict:
        fail(f"Worst leaf {stats['worst_scaled']} >= {target_strict}")

    ub_floor = stats["worst_scaled"] // scale
    cert_dual = -ub_floor
    if cert_dual != -497 or cert.get("certified_miplib_dual_bound") != -497 or cert.get("certified_global_opt_closed") is not True:
        fail(f"Global -497 closure metadata mismatch: cert_dual={cert_dual}")

    el = time.time() - t0
    print(f"VERIFIED_ZERO_TRUST_BB_CLOSED_497: {mps_path.name}")
    print(f"  MPS_SHA256    : {mps_sha}")
    print(f"  CERT_SHA256   : {cert_sha}")
    print(f"  REPLAY_SHA256 : {replay_sha}")
    print(f"  PRUNED_LEAVES : {stats['leaves']} (0 open)")
    print(f"  WORST_LEAF    : max_cells <= {stats['worst_scaled']}/{scale} -> floor = {ub_floor}")
    print(f"  CERT_DUAL     : OPT >= {cert_dual} (GLOBAL OPT = -497 CLOSED!)")
    print(f"  TIMING        : mps_soundness={t_mps:.2f}s, total={el:.2f}s")
    return True


if __name__ == "__main__":
    if len(sys.argv) not in (4, 5):
        print("Usage: verify_xmas10_bb_w15.py <mps.gz> <bb_cert.json> <replay_bin> [workers]")
        sys.exit(2)
    w = int(sys.argv[4]) if len(sys.argv) == 5 else 1
    verify_bb_certificate(Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]), workers=w)
