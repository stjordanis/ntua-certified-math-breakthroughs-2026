#!/usr/bin/env python3
"""Standalone Zero-Trust Certificate Verifier (v1 + v2) for MIPLIB 2017 xmas10 & xmas10-2.

ZERO trust in HiGHS, ZERO trust in xmas10_strip_oracle[_v2], ZERO floats, ZERO Python `assert`s
(every check raises RuntimeError so `python -O` cannot bypass a single verification check!).

Verifies:
  1. Raw unmodified `.mps.gz` exact rational (`Fraction`) soundness proof:
     - OBJ == -sum(C0..C899), all C0..C899 binary.
     - All 898 deg-LB, 898 deg-UB, 2 endpoint deg-1, 841 2x2 block, 24 extra grid equalities,
       AND all 900 flow-capacity + 898 flow-balance + 3,480 pairing + 240 boundary rows
       proving every feasible MIP solution is a single acyclic induced simple path (0,0)->(29,29).
  2. Certificate integrity: disjoint strip partition of [0..29], positive integer scale,
     exact integer multipliers with ALL inequality multipliers (al, be, g0..g4, cycle_duals) >= 0.
  3. Any `cross_eqs` in v2 certs are verified verbatim against the exact pure-grid equalities parsed
     from the raw `.mps.gz` file!
  4. Any alternating seam-cycle inequalities in v2 certs are verified graph-theoretically:
     bot_edges and top_edges form two perfect matchings of size k on the same 2k seam vertices
     forming a connected alternating cycle, with rhs == 2k - 1 and dual multiplier >= 0!
  5. Recomputes const_term and exact integer strip weights from scratch in pure Python int arithmetic,
     replays every strip using the completely independent single-threaded textbook C++ DP
     (`xmas10_cert_replay_v2`), and certifies exact agreement to the last integer bit!
"""
from collections import defaultdict
from fractions import Fraction
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

N = 30


def fail(msg: str) -> None:
    raise RuntimeError(f"VERIFICATION FAILED: {msg}")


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
            l = raw.rstrip("\r\n")
            if not l.strip() or l[0] == "*":
                continue
            if not l[0].isspace():
                sec = l.split()[0]
                if sec == "ENDATA":
                    break
                continue
            if "MARKER" in l:
                in_int = "INTORG" in l
                continue
            t = l.split()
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
    rs, rt, rhs, obj, ints, lb, ub, cols = parse_exact_mps(mps_path)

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


def verify_alternating_cycle(cyc, M: int):
    m = cyc.get("seam")
    if not isinstance(m, int) or isinstance(m, bool) or not (0 <= m < M):
        fail(f"Invalid cycle seam: {m}")
    be = cyc.get("bot_edges")
    te = cyc.get("top_edges")
    rhs = cyc.get("rhs")
    if not isinstance(be, list) or not isinstance(te, list) or len(be) < 1 or len(be) != len(te):
        fail(f"Invalid cycle edge lists: be={be}, te={te}")
    k = len(be)
    if rhs != 2 * k - 1:
        fail(f"Cycle rhs={rhs} != 2*k-1={2*k-1} (UNSOUND!)")

    def parse_matching(edges):
        verts = set()
        adj = {}
        seen = set()
        for e in edges:
            if not (isinstance(e, list) and len(e) == 2 and all(isinstance(x, int) and not isinstance(x, bool) for x in e)):
                fail(f"Malformed cycle edge {e}")
            a, b = e
            if not (0 <= a < b < N):
                fail(f"Invalid cycle edge endpoints {e}")
            if (a, b) in seen:
                fail(f"Duplicate edge in cycle matching: {e}")
            if a in verts or b in verts:
                fail(f"Non-disjoint matching edge {e} in cycle")
            seen.add((a, b))
            verts.add(a)
            verts.add(b)
            adj[a] = b
            adj[b] = a
        return verts, adj

    vb, adj_b = parse_matching(be)
    vt, adj_t = parse_matching(te)
    if vb != vt or len(vb) != 2 * k:
        fail(f"Alternating cycle vertex sets mismatch: vb={vb} vs vt={vt}")

    # Verify connected single simple alternating cycle (traverse B -> T -> B -> T ...)
    start = next(iter(vb))
    cur = start
    visited = set()
    for _ in range(k):
        v1 = adj_b[cur]
        v2 = adj_t[v1]
        visited.add(cur)
        visited.add(v1)
        cur = v2
    if cur != start or len(visited) != 2 * k:
        fail(f"Edges do not form a single connected alternating 2k-cycle: be={be}, te={te}")


def verify_certificate(mps_path: Path, cert_path: Path, replay_bin: Path):
    t0 = time.time()
    mps_sha = hashlib.sha256(mps_path.read_bytes()).hexdigest()
    cert_sha = hashlib.sha256(cert_path.read_bytes()).hexdigest()

    base_grid, mps_extra_eqs = verify_mps_induced_path_soundness(mps_path)
    t_mps = time.time() - t0

    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    transpose = cert.get("transpose")
    if transpose not in (0, 1):
        fail(f"Invalid transpose flag: {transpose}")
    strips = cert.get("strips")
    if not isinstance(strips, list) or len(strips) < 1:
        fail("Invalid strips partition")
    K = len(strips)
    M = K - 1
    expected_r0 = 0
    for s, pair in enumerate(strips):
        if not (isinstance(pair, list) and len(pair) == 2 and all(isinstance(x, int) and not isinstance(x, bool) for x in pair)):
            fail(f"Malformed strip {s}: {pair}")
        r0, r1 = pair
        if r0 != expected_r0 or r1 < r0 or (r1 - r0 + 1) > 16:
            fail(f"Invalid strip range {pair}")
        expected_r0 = r1 + 1
    if expected_r0 != N:
        fail(f"Strips do not cover [0..29]")

    scale = cert.get("scale")
    if not isinstance(scale, int) or isinstance(scale, bool) or scale <= 0:
        fail(f"Invalid scale: {scale}")

    enforce_odd = bool(cert.get("enforce_odd_parity", True))
    use_gamma = bool(cert.get("use_gamma", True))

    q = cert.get("multipliers_int")
    if not isinstance(q, dict):
        fail("Missing multipliers_int")

    def check_int_mat(name, rows, cols, require_nonneg):
        mat = q.get(name)
        if not isinstance(mat, list) or len(mat) != rows:
            fail(f"Multiplier {name}: expected {rows} seams")
        out = []
        for m in range(rows):
            if not isinstance(mat[m], list) or len(mat[m]) != cols:
                fail(f"Multiplier {name}[{m}]: expected length {cols}")
            row = []
            for v in mat[m]:
                if not isinstance(v, int) or isinstance(v, bool):
                    fail(f"Multiplier {name}[{m}] has non-integer {v!r}")
                if require_nonneg and v < 0:
                    fail(f"Multiplier {name}[{m}] has NEGATIVE entry {v}")
                row.append(v)
            out.append(row)
        return out

    q_mu = check_int_mat("mu", M, N, require_nonneg=False)
    q_al = check_int_mat("al", M, N, require_nonneg=True)
    q_be = check_int_mat("be", M, N, require_nonneg=True)
    if use_gamma:
        q_g0 = check_int_mat("g0", M, N - 1, require_nonneg=True)
        q_g1 = check_int_mat("g1", M, N - 1, require_nonneg=True)
        q_g2 = check_int_mat("g2", M, N - 1, require_nonneg=True)
        q_g3 = check_int_mat("g3", M, N - 1, require_nonneg=True)
        q_g4 = check_int_mat("g4", M, N - 1, require_nonneg=True)
    else:
        q_g0 = q_g1 = q_g2 = q_g3 = q_g4 = [[0] * (N - 1) for _ in range(M)]

    # Verify v2 cross_eqs verbatim against raw MPS equalities!
    cross_eqs = cert.get("cross_eqs", [])
    q_ex = q.get("cross_eq_duals", [])
    if not isinstance(cross_eqs, list) or not isinstance(q_ex, list) or len(cross_eqs) != len(q_ex):
        fail(f"cross_eqs / cross_eq_duals mismatch: {len(cross_eqs)} vs {len(q_ex)}")
    for ei, eq in enumerate(cross_eqs):
        qe = q_ex[ei]
        if not isinstance(qe, int) or isinstance(qe, bool):
            fail(f"Non-integer cross_eq dual {qe!r}")
        eq_rhs = eq.get("rhs")
        if not isinstance(eq_rhs, int) or isinstance(eq_rhs, bool):
            fail(f"Non-integer cross_eq rhs {eq_rhs!r}")
        orig_terms = {}
        for s, li, wc, coeff in eq.get("terms", []):
            if not (isinstance(s, int) and isinstance(li, int) and isinstance(wc, int) and isinstance(coeff, int)):
                fail("Non-integer cross_eq term")
            if not (0 <= s < K):
                fail(f"Invalid strip index {s} in cross_eq")
            r0, r1 = strips[s]
            if not (0 <= li <= r1 - r0 and 0 <= wc < N):
                fail(f"Out-of-bounds cell ({li},{wc}) in cross_eq")
            wr = r0 + li
            orig_r, orig_c = (wc, wr) if transpose else (wr, wc)
            idx = orig_r * N + orig_c
            orig_terms[idx] = orig_terms.get(idx, 0) + coeff
        norm = normalize_eq(orig_terms, eq_rhs)
        if norm not in mps_extra_eqs:
            fail(f"FORGED cross_eq not present in raw MPS: {eq} -> {norm}")

    # Verify v2 alternating seam-cycle inequalities!
    cycles = cert.get("cycles", [])
    q_cyc = q.get("cycle_duals", [])
    if not isinstance(cycles, list) or not isinstance(q_cyc, list) or len(cycles) != len(q_cyc):
        fail(f"cycles / cycle_duals mismatch: {len(cycles)} vs {len(q_cyc)}")
    for ci, cyc in enumerate(cycles):
        qc = q_cyc[ci]
        if not isinstance(qc, int) or isinstance(qc, bool) or qc < 0:
            fail(f"Invalid/negative cycle dual {qc!r} at index {ci}")
        verify_alternating_cycle(cyc, M)

    # Pure-int recomputation of const_term, strip weights, and active U-turn penalties
    const_term = 0
    for m in range(M):
        for c in range(N):
            const_term += q_al[m][c] + q_be[m][c]
        if use_gamma:
            for c in range(N - 1):
                const_term += (
                    3 * q_g0[m][c]
                    + 2 * (q_g1[m][c] + q_g2[m][c] + q_g3[m][c] + q_g4[m][c])
                )
    for ei, eq in enumerate(cross_eqs):
        const_term += eq["rhs"] * q_ex[ei]
    for ci, cyc in enumerate(cycles):
        const_term += cyc["rhs"] * q_cyc[ci]

    cw_list = [[[scale] * N for _ in range(r1 - r0 + 1)] for r0, r1 in strips]
    te_list = [[0] * N for _ in range(K)]
    tb_list = [[0] * N for _ in range(K)]
    be_list = [[0] * N for _ in range(K)]
    bb_list = [[0] * N for _ in range(K)]
    uturn_map = [defaultdict(int) for _ in range(K)]

    for m in range(M):
        hm = strips[m][1] - strips[m][0] + 1
        for c in range(N):
            be_list[m][c] -= q_mu[m][c]
            te_list[m + 1][c] += q_mu[m][c]
            bb_list[m][c] -= q_al[m][c]
            cw_list[m + 1][0][c] -= q_al[m][c]
            cw_list[m][hm - 1][c] -= q_be[m][c]
            tb_list[m + 1][c] -= q_be[m][c]
        if use_gamma:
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

    for ci, cyc in enumerate(cycles):
        qc = q_cyc[ci]
        if qc > 0:
            m = cyc["seam"]
            for a, b in cyc["bot_edges"]:
                uturn_map[m][(1, a, b)] += qc
            for a, b in cyc["top_edges"]:
                uturn_map[m + 1][(0, a, b)] += qc

    work_grid = [[base_grid[c][r] if transpose else base_grid[r][c] for c in range(N)] for r in range(N)]

    replayed_vals = []
    for s, (r0, r1) in enumerate(strips):
        H = r1 - r0 + 1
        tp = 1 if (enforce_odd and r0 > 0 and r1 < N - 1) else 0
        cases = build_verified_strip_cases(r0, r1, transpose)
        up = [(side, a, b, pen) for (side, a, b), pen in sorted(uturn_map[s].items()) if pen > 0]
        lines = [f"{r0} {r1} {tp} {len(cases)}"]
        for i in range(H):
            lines.append(" ".join(str(work_grid[r0 + i][c]) for c in range(N)))
        for i in range(H):
            lines.append(" ".join(str(cw_list[s][i][c]) for c in range(N)))
        lines.append(" ".join(str(v) for v in te_list[s]))
        lines.append(" ".join(str(v) for v in tb_list[s]))
        lines.append(" ".join(str(v) for v in be_list[s]))
        lines.append(" ".join(str(v) for v in bb_list[s]))
        lines.append(str(len(up)))
        for side, a, b, pen in up:
            lines.append(f"{side} {a} {b} {pen}")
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
            fail(f"Independent replay binary failed on strip {s} (rc={proc.returncode}): {proc.stderr}")
        replayed_vals.append(int(proc.stdout.strip()))

    replayed_total = const_term + sum(replayed_vals)
    ub_floor = replayed_total // scale
    cert_dual_bound = -ub_floor

    if cert.get("const_term_scaled") != const_term:
        fail(f"const_term mismatch: cert={cert.get('const_term_scaled')} vs replayed={const_term}")
    if cert.get("strip_vals_scaled") != replayed_vals:
        fail(f"strip_vals mismatch: cert={cert.get('strip_vals_scaled')} vs replayed={replayed_vals}")
    if cert.get("total_scaled") != replayed_total:
        fail(f"total_scaled mismatch: cert={cert.get('total_scaled')} vs replayed={replayed_total}")
    if cert.get("certified_miplib_dual_bound") != cert_dual_bound:
        fail(f"certified_miplib_dual_bound mismatch: cert={cert.get('certified_miplib_dual_bound')} vs replayed={cert_dual_bound}")

    el = time.time() - t0
    print(f"VERIFIED_ZERO_TRUST_EXACT: {mps_path.name}")
    print(f"  MPS_SHA256  : {mps_sha}")
    print(f"  CERT_SHA256 : {cert_sha}")
    print(f"  PARTITION   : transpose={transpose}, strips={strips}, cross_eqs={len(cross_eqs)}, active_cycles={sum(1 for v in q_cyc if v>0)}/{len(cycles)}")
    print(f"  REPLAY_VALS : const={const_term}, strips={replayed_vals}")
    print(f"  EXACT_BOUND : max_cells <= {replayed_total}/{scale} -> floor = {ub_floor}")
    print(f"  CERT_DUAL   : OPT >= {cert_dual_bound}")
    print(f"  TIMING      : mps_soundness={t_mps:.2f}s, total={el:.2f}s")
    return True


if __name__ == "__main__":
    if len(sys.argv) != 4:
        print("Usage: verify_xmas10_certificate.py <mps.gz> <cert.json> <replay_bin>")
        sys.exit(2)
    verify_certificate(Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]))
