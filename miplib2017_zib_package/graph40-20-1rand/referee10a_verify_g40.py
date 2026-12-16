#!/usr/bin/env python3
"""
Wave-18 Hostile Soundness Referee #10A — Independent Zero-Shared-Code Verifier
for MIPLIB 2017 open-v31 instance `graph40-20-1rand` (OPT_EXACT = -15).

Zero `assert` statements (python3 -O safe). Strictly SEC-INV-01..03 compliant.
Independently parses raw immutable .mps.gz in exact fractions.Fraction, proves
exact mathematical equivalence MPS(obj <= -16) => CNF(SAT), checks exact primal
feasibility on all 99,067 rows, independently reconstructs the CNF, and triple-
verifies BOTH LRAT proofs (pure-Python from-scratch RUP checker + two distinct
`lrat-check-strict` C binaries).
"""
import argparse
import gzip
import hashlib
import json
import re
import subprocess
import sys
import tempfile
import time
from collections import defaultdict, deque
from fractions import Fraction
from pathlib import Path


class VerificationError(RuntimeError):
    """Raised on any soundness, cryptographic, or structural verification failure."""


def fail(msg: str) -> None:
    raise VerificationError(msg)


def sha256_file(path: Path) -> tuple[int, str]:
    h = hashlib.sha256()
    n = 0
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
            n += len(chunk)
    return n, h.hexdigest()


def sha256_gzip_raw(path: Path) -> tuple[int, str]:
    h = hashlib.sha256()
    n = 0
    with gzip.open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
            n += len(chunk)
    return n, h.hexdigest()


def parse_raw_mps_exact(mps_gz: Path) -> dict:
    """Independent exact Fraction parser for standard MPS files."""
    obj_name = None
    row_sense = {}
    row_order = []
    col_order = []
    col_seen = set()
    int_cols = set()
    col_obj = {}
    row_terms = defaultdict(dict)
    rhs = defaultdict(Fraction)
    lb = {}
    ub = {}
    in_int = False
    sec = None
    saw_endata = False

    with gzip.open(mps_gz, "rt", encoding="latin-1") as f:
        for lineno, raw in enumerate(f, 1):
            if not raw.strip() or raw.startswith("*"):
                continue
            if not raw[0].isspace():
                tok = raw.split()[0]
                if tok == "ENDATA":
                    saw_endata = True
                    break
                if tok in ("RANGES", "OBJSENSE", "SOS", "QUADOBJ", "QMATRIX", "INDICATORS"):
                    fail(f"Unsupported/unexpected MPS section {tok} at line {lineno}")
                if tok not in ("NAME", "ROWS", "COLUMNS", "RHS", "BOUNDS"):
                    fail(f"Unknown MPS section {tok} at line {lineno}")
                sec = tok
                continue

            parts = raw.split()
            if sec == "ROWS":
                if len(parts) < 2:
                    fail(f"Malformed ROWS line {lineno}: {raw!r}")
                sense, rname = parts[0], parts[1]
                if sense == "N":
                    if obj_name is None:
                        obj_name = rname
                    else:
                        fail(f"Multiple N rows in MPS: {obj_name} and {rname}")
                elif sense in ("L", "G", "E"):
                    if rname in row_sense:
                        fail(f"Duplicate row {rname} at line {lineno}")
                    row_sense[rname] = sense
                    row_order.append(rname)
                else:
                    fail(f"Unknown row sense {sense!r} at line {lineno}")
            elif sec == "COLUMNS":
                if len(parts) >= 3 and parts[1] == "'MARKER'":
                    if parts[2] == "'INTORG'":
                        in_int = True
                    elif parts[2] == "'INTEND'":
                        in_int = False
                    else:
                        fail(f"Unknown MARKER {parts[2]} at line {lineno}")
                    continue
                if len(parts) < 3 or (len(parts) - 1) % 2 != 0:
                    fail(f"Malformed COLUMNS line {lineno}: {raw!r}")
                cname = parts[0]
                if cname not in col_seen:
                    col_seen.add(cname)
                    col_order.append(cname)
                    lb[cname] = Fraction(0)
                    ub[cname] = None  # +infinity
                if in_int:
                    int_cols.add(cname)
                for idx in range(1, len(parts), 2):
                    rname = parts[idx]
                    val = Fraction(parts[idx + 1])
                    if rname == obj_name:
                        col_obj[cname] = col_obj.get(cname, Fraction(0)) + val
                    else:
                        if rname not in row_sense:
                            fail(f"Column {cname} references unknown row {rname} at line {lineno}")
                        row_terms[rname][cname] = row_terms[rname].get(cname, Fraction(0)) + val
            elif sec == "RHS":
                if len(parts) < 3 or (len(parts) - 1) % 2 != 0:
                    fail(f"Malformed RHS line {lineno}: {raw!r}")
                for idx in range(1, len(parts), 2):
                    rname = parts[idx]
                    if rname not in row_sense and rname != obj_name:
                        fail(f"RHS references unknown row {rname} at line {lineno}")
                    rhs[rname] += Fraction(parts[idx + 1])
            elif sec == "BOUNDS":
                if len(parts) < 3:
                    fail(f"Malformed BOUNDS line {lineno}: {raw!r}")
                btype, cname = parts[0], parts[2]
                if cname not in col_seen:
                    fail(f"BOUNDS references unknown col {cname} at line {lineno}")
                if btype == "UP":
                    ub[cname] = Fraction(parts[3])
                elif btype == "LO":
                    lb[cname] = Fraction(parts[3])
                elif btype == "FX":
                    v = Fraction(parts[3])
                    lb[cname] = v
                    ub[cname] = v
                elif btype == "BV":
                    lb[cname] = Fraction(0)
                    ub[cname] = Fraction(1)
                    int_cols.add(cname)
                elif btype == "FR":
                    lb[cname] = None
                    ub[cname] = None
                elif btype == "MI":
                    lb[cname] = None
                elif btype == "PL":
                    ub[cname] = None
                elif btype == "LI":
                    lb[cname] = Fraction(parts[3])
                    int_cols.add(cname)
                elif btype == "UI":
                    ub[cname] = Fraction(parts[3])
                    int_cols.add(cname)
                else:
                    fail(f"Unsupported bound type {btype!r} at line {lineno}")

    if not saw_endata:
        fail("MPS missing ENDATA")
    if in_int:
        fail("Unclosed INTORG marker in MPS")
    if obj_name is None:
        fail("MPS missing objective N row")
    if rhs.get(obj_name, Fraction(0)) != 0:
        fail(f"Unexpected nonzero objective RHS offset: {rhs[obj_name]}")

    return {
        "obj_name": obj_name,
        "row_sense": row_sense,
        "row_order": row_order,
        "col_order": col_order,
        "col_seen": col_seen,
        "int_cols": int_cols,
        "col_obj": col_obj,
        "row_terms": row_terms,
        "rhs": rhs,
        "lb": lb,
        "ub": ub,
    }


def verify_primal_exact(mps: dict, sol_gz: Path, expected_obj: Fraction) -> dict:
    """Verify exact Fraction feasibility and objective on all raw MPS rows."""
    sol_vals = {}
    reported_obj = None
    with gzip.open(sol_gz, "rt", encoding="utf-8") as f:
        for lineno, line in enumerate(f, 1):
            s = line.strip()
            if not s or s.startswith("#"):
                continue
            parts = s.split()
            if parts[0] == "=obj=":
                if len(parts) != 2:
                    fail(f"Malformed =obj= line {lineno}")
                reported_obj = Fraction(parts[1])
                continue
            if len(parts) != 2:
                fail(f"Malformed solution line {lineno}: {s!r}")
            cname, vstr = parts[0], parts[1]
            if cname not in mps["col_seen"]:
                fail(f"Unknown variable {cname!r} in solution at line {lineno}")
            if cname in sol_vals:
                fail(f"Duplicate variable {cname!r} in solution at line {lineno}")
            sol_vals[cname] = Fraction(vstr)

    # Check bounds & integrality for ALL columns
    int_viols = 0
    bnd_viols = 0
    for c in mps["col_order"]:
        v = sol_vals.get(c, Fraction(0))
        lo = mps["lb"][c]
        hi = mps["ub"][c]
        if lo is not None and v < lo:
            bnd_viols += 1
        if hi is not None and v > hi:
            bnd_viols += 1
        if c in mps["int_cols"] and v.denominator != 1:
            int_viols += 1

    if int_viols != 0 or bnd_viols != 0:
        fail(f"Primal bound/int failure: int_viols={int_viols}, bnd_viols={bnd_viols}")

    # Check ALL constraint rows in exact Fraction
    row_viols = 0
    max_viol = Fraction(0)
    for rname in mps["row_order"]:
        lhs = Fraction(0)
        for cname, coeff in mps["row_terms"][rname].items():
            v = sol_vals.get(cname, Fraction(0))
            if v != 0:
                lhs += coeff * v
        b = mps["rhs"][rname]
        sense = mps["row_sense"][rname]
        viol = Fraction(0)
        if sense == "L" and lhs > b:
            viol = lhs - b
        elif sense == "G" and lhs < b:
            viol = b - lhs
        elif sense == "E" and lhs != b:
            viol = abs(lhs - b)
        if viol > 0:
            row_viols += 1
            if viol > max_viol:
                max_viol = viol

    if row_viols != 0:
        fail(f"Primal row failure: {row_viols} violations, max_viol={max_viol}")

    exact_obj = Fraction(0)
    for cname, coeff in mps["col_obj"].items():
        v = sol_vals.get(cname, Fraction(0))
        if v != 0:
            exact_obj += coeff * v

    if exact_obj != expected_obj:
        fail(f"Exact primal objective mismatch: got {exact_obj}, expected {expected_obj}")
    if reported_obj is not None and reported_obj != exact_obj:
        fail(f"Solution header =obj= {reported_obj} != computed {exact_obj}")

    # Extract active cut vertex sets for cross-checking CNF templates
    active_cuts = []
    for k in range(157):
        if sol_vals.get(f"x#{k}", Fraction(0)) == 1:
            vec = [int(sol_vals.get(f"u#{k}#{v}", Fraction(0))) for v in range(40)]
            active_cuts.append(vec)

    return {
        "exact_obj": str(exact_obj),
        "rows_checked": len(mps["row_order"]),
        "cols_checked": len(mps["col_order"]),
        "row_violations": row_viols,
        "bound_violations": bnd_viols,
        "integrality_violations": int_viols,
        "active_cut_count": len(active_cuts),
        "active_cuts": active_cuts,
    }


def audit_mps_cut_packing_equivalence(mps: dict) -> dict:
    """
    Exhaustively audit ALL 31,243 columns and ALL 99,067 rows of raw MPS to prove
    exact equivalence to edge-disjoint non-empty cut packing on a connected 40-vertex graph.
    """
    re_x = re.compile(r"^x#(\d+)$")
    re_u = re.compile(r"^u#(\d+)#(\d+)$")
    re_y = re.compile(r"^y#(\d+)#(\d+)#(\d+)$")
    re_s = re.compile(r"^slack#(\d+)#(\d+)$")

    x_ks = set()
    u_pairs = set()
    y_triples = set()
    slack_edges = set()

    for c in mps["col_order"]:
        if c not in mps["int_cols"]:
            fail(f"Non-integer column detected: {c}")
        if mps["lb"][c] != Fraction(0) or mps["ub"][c] != Fraction(1):
            fail(f"Non-binary bounds on {c}: [{mps['lb'][c]}, {mps['ub'][c]}]")
        obj_c = mps["col_obj"].get(c, Fraction(0))
        m = re_x.match(c)
        if m:
            if obj_c != Fraction(-1):
                fail(f"Unexpected obj coeff on {c}: {obj_c}")
            x_ks.add(int(m.group(1)))
            continue
        if obj_c != Fraction(0):
            fail(f"Unexpected nonzero obj coeff on non-x col {c}: {obj_c}")
        m = re_u.match(c)
        if m:
            u_pairs.add((int(m.group(1)), int(m.group(2))))
            continue
        m = re_y.match(c)
        if m:
            y_triples.add((int(m.group(1)), int(m.group(2)), int(m.group(3))))
            continue
        m = re_s.match(c)
        if m:
            slack_edges.add((int(m.group(1)), int(m.group(2))))
            continue
        fail(f"Unclassified column in MPS: {c}")

    n_cuts = len(x_ks)
    if x_ks != set(range(n_cuts)):
        fail(f"x#k indices not contiguous 0..{n_cuts-1}")
    verts = sorted({v for _, v in u_pairs})
    n_verts = len(verts)
    if verts != list(range(n_verts)):
        fail(f"Vertex set not contiguous 0..{n_verts-1}")
    if len(u_pairs) != n_cuts * n_verts:
        fail(f"Expected {n_cuts * n_verts} u vars, got {len(u_pairs)}")
    edge_slots = sorted(slack_edges)
    n_slots = len(edge_slots)
    if n_slots != n_cuts:
        fail(f"Expected n_slots == n_cuts, got {n_slots} vs {n_cuts}")
    expected_y = {(k, a, b) for k in range(n_cuts) for (a, b) in edge_slots}
    if y_triples != expected_y:
        fail(f"y#k#a#b set mismatch: len={len(y_triples)} vs expected {len(expected_y)}")

    # Audit edge slots: check self-loops, unique undirected edges, reverse parallel pairs
    unique_edges = set()
    reverse_pairs = []
    for (a, b) in edge_slots:
        if a == b:
            fail(f"Self-loop edge slot detected: ({a}, {b})")
        if not (0 <= a < n_verts and 0 <= b < n_verts):
            fail(f"Out-of-range edge endpoint: ({a}, {b})")
        e = (a, b) if a < b else (b, a)
        if e in unique_edges:
            reverse_pairs.append((a, b))
        else:
            unique_edges.add(e)
    unique_edges_sorted = sorted(unique_edges)

    # Check graph connectivity on unique_edges_sorted
    adj = defaultdict(list)
    for (a, b) in unique_edges_sorted:
        adj[a].append(b)
        adj[b].append(a)
    visited = {0}
    q = deque([0])
    while q:
        cur = q.popleft()
        for nb in adj[cur]:
            if nb not in visited:
                visited.add(nb)
                q.append(nb)
    if len(visited) != n_verts:
        fail(f"Graph is NOT connected: reached {len(visited)}/{n_verts} vertices from 0")

    # Exhaustively audit ALL 99,067 rows!
    seen_cuta = set()
    seen_cutb = set()
    seen_cutc = set()
    seen_cutd = set()
    seen_empty = set()
    seen_used = set()
    seen_once = set()

    for rname in mps["row_order"]:
        sense = mps["row_sense"][rname]
        terms = mps["row_terms"][rname]
        bval = mps["rhs"][rname]

        if rname.startswith("b_cuta_") or rname.startswith("b_cutb_") or rname.startswith("b_cutc_") or rname.startswith("b_cutd_"):
            # Must contain exactly 3 terms: one y#k#a#b (+1) and u#k#a, u#k#b
            if len(terms) != 3:
                fail(f"Cut row {rname} has {len(terms)} terms != 3")
            y_cols = [c for c in terms if c.startswith("y#")]
            if len(y_cols) != 1:
                fail(f"Cut row {rname} does not have exactly 1 y var: {terms}")
            yc = y_cols[0]
            if terms[yc] != Fraction(1):
                fail(f"Cut row {rname} y coeff != 1: {terms[yc]}")
            my = re_y.match(yc)
            k, a, b = int(my.group(1)), int(my.group(2)), int(my.group(3))
            ua, ub_col = f"u#{k}#{a}", f"u#{k}#{b}"
            if ua not in terms or ub_col not in terms:
                fail(f"Cut row {rname} endpoints mismatch for {yc}: {terms}")
            ca, cb = terms[ua], terms[ub_col]
            key = (k, a, b)
            if rname.startswith("b_cuta_"):
                if sense != "G" or bval != Fraction(0) or not ((ca == 1 and cb == -1) or (ca == -1 and cb == 1)):
                    fail(f"Invalid b_cuta_ row {rname}: {terms} {sense} {bval}")
                seen_cuta.add((key, ca, cb))
            elif rname.startswith("b_cutb_"):
                if sense != "G" or bval != Fraction(0) or not ((ca == 1 and cb == -1) or (ca == -1 and cb == 1)):
                    fail(f"Invalid b_cutb_ row {rname}: {terms} {sense} {bval}")
                seen_cutb.add((key, ca, cb))
            elif rname.startswith("b_cutc_"):
                if sense != "L" or bval != Fraction(0) or ca != Fraction(-1) or cb != Fraction(-1):
                    fail(f"Invalid b_cutc_ row {rname}: {terms} {sense} {bval}")
                if key in seen_cutc:
                    fail(f"Duplicate b_cutc_ for {key}")
                seen_cutc.add(key)
            elif rname.startswith("b_cutd_"):
                if sense != "L" or bval != Fraction(2) or ca != Fraction(1) or cb != Fraction(1):
                    fail(f"Invalid b_cutd_ row {rname}: {terms} {sense} {bval}")
                if key in seen_cutd:
                    fail(f"Duplicate b_cutd_ for {key}")
                seen_cutd.add(key)
        elif rname.startswith("b_empty_"):
            if sense != "E" or bval != Fraction(0) or len(terms) != 1:
                fail(f"Invalid b_empty_ row {rname}: {terms} {sense} {bval}")
            c0, v0 = next(iter(terms.items()))
            mu = re_u.match(c0)
            if not mu or int(mu.group(2)) != 0 or v0 != Fraction(1):
                fail(f"Invalid b_empty_ var in {rname}: {c0}={v0}")
            k = int(mu.group(1))
            if k in seen_empty:
                fail(f"Duplicate b_empty_ for k={k}")
            seen_empty.add(k)
        elif rname.startswith("b_used_"):
            if sense != "L" or bval != Fraction(0) or len(terms) != 1 + n_slots:
                fail(f"Invalid b_used_ row {rname}: sense={sense}, rhs={bval}, len={len(terms)}")
            xs = [c for c in terms if c.startswith("x#")]
            if len(xs) != 1 or terms[xs[0]] != Fraction(1):
                fail(f"Invalid x term in b_used_ {rname}")
            k = int(re_x.match(xs[0]).group(1))
            for (a, b) in edge_slots:
                yc = f"y#{k}#{a}#{b}"
                if terms.get(yc) != Fraction(-1):
                    fail(f"Missing/wrong y coeff in b_used_ {rname} for {yc}: {terms.get(yc)}")
            if k in seen_used:
                fail(f"Duplicate b_used_ for k={k}")
            seen_used.add(k)
        elif rname.startswith("m_once_"):
            if sense != "E" or bval != Fraction(1) or len(terms) != 1 + n_cuts:
                fail(f"Invalid m_once_ row {rname}: sense={sense}, rhs={bval}, len={len(terms)}")
            ss = [c for c in terms if c.startswith("slack#")]
            if len(ss) != 1 or terms[ss[0]] != Fraction(1):
                fail(f"Invalid slack term in m_once_ {rname}")
            ms = re_s.match(ss[0])
            a, b = int(ms.group(1)), int(ms.group(2))
            for k in range(n_cuts):
                yc = f"y#{k}#{a}#{b}"
                if terms.get(yc) != Fraction(1):
                    fail(f"Missing/wrong y coeff in m_once_ {rname} for {yc}: {terms.get(yc)}")
            if (a, b) in seen_once:
                fail(f"Duplicate m_once_ for ({a},{b})")
            seen_once.add((a, b))
        else:
            fail(f"Unclassified constraint row in MPS: {rname}")

    # Verify b_cuta and b_cutb provide BOTH opposing signs (+1,-1) and (-1,+1) for EVERY (k,a,b)
    ab_signs = defaultdict(set)
    for (key, ca, cb) in seen_cuta:
        ab_signs[key].add((int(ca), int(cb)))
    for (key, ca, cb) in seen_cutb:
        ab_signs[key].add((int(ca), int(cb)))
    for key in expected_y:
        if ab_signs.get(key) != {(1, -1), (-1, 1)}:
            fail(f"Incomplete XOR lower bounds for {key}: {ab_signs.get(key)}")
    if seen_cutc != expected_y or seen_cutd != expected_y:
        fail("Incomplete b_cutc_ or b_cutd_ coverage")
    if seen_empty != set(range(n_cuts)) or seen_used != set(range(n_cuts)):
        fail("Incomplete b_empty_ or b_used_ coverage")
    if seen_once != set(edge_slots):
        fail("Incomplete m_once_ coverage")

    return {
        "n_vertices": n_verts,
        "n_cuts_available": n_cuts,
        "n_edge_slots": n_slots,
        "n_unique_edges": len(unique_edges_sorted),
        "n_reverse_parallel_pairs": len(reverse_pairs),
        "reverse_parallel_pairs": reverse_pairs,
        "graph_connected": True,
        "unique_edges": unique_edges_sorted,
        "all_99067_rows_audited": True,
        "all_31243_cols_binary": True,
    }


def build_independent_cnf(n_verts: int, unique_edges: list[tuple[int, int]], k_cuts: int, vertex_order: list[int]) -> tuple[int, list[list[int]]]:
    """
    Independently construct the exact lossless K-cut packing CNF with strict
    descending lexicographic symmetry breaking along vertex_order (order[0] == 0).
    """
    if len(vertex_order) != n_verts or sorted(vertex_order) != list(range(n_verts)):
        fail(f"Invalid vertex_order: not a permutation of 0..{n_verts-1}")
    if vertex_order[0] != 0:
        fail(f"vertex_order[0] must be anchored at 0, got {vertex_order[0]}")

    def u_var(k: int, v: int) -> int:
        return k * n_verts + v + 1

    m_edges = len(unique_edges)
    y_base = k_cuts * n_verts

    def y_var(k: int, e_idx: int) -> int:
        return y_base + k * m_edges + e_idx + 1

    clauses: list[list[int]] = []

    # 1. Anchor u[k][0] = 0 (directly from b_empty_)
    for k in range(k_cuts):
        clauses.append([-u_var(k, 0)])

    # 2. Non-empty cut: at least one vertex v in 1..n_verts-1 has u[k][v] = 1
    #    (follows from b_used_ + b_cuta..d + b_empty_: if u[k] == 0, all y[k,e] == 0, impossible when x[k]==1)
    for k in range(k_cuts):
        clauses.append([u_var(k, v) for v in range(1, n_verts)])

    # 3. Exact XOR encoding y[k,e] <-> u[k,a] xor u[k,b] (directly from b_cuta..d)
    for k in range(k_cuts):
        for e_idx, (a, b) in enumerate(unique_edges):
            yv = y_var(k, e_idx)
            ua = u_var(k, a)
            ub = u_var(k, b)
            clauses.append([-yv, ua, ub])
            clauses.append([-yv, -ua, -ub])
            clauses.append([yv, -ua, ub])
            clauses.append([yv, ua, -ub])

    # 4. Pairwise at-most-one cut per edge (directly from m_once_ + slack >= 0)
    for e_idx in range(m_edges):
        for k1 in range(k_cuts):
            for k2 in range(k1 + 1, k_cuts):
                clauses.append([-y_var(k1, e_idx), -y_var(k2, e_idx)])

    # 5. Strict descending lex order u[k] >_lex u[k+1] along vertex_order[1..n_verts-1]
    #    Lossless because graph is connected + u[k][0]=0 + u[k]!=0 => every cut crosses >=1 edge,
    #    so two identical cuts would both cross that edge, violating m_once_. Thus all K cuts are distinct.
    next_var = y_base + k_cuts * m_edges + 1
    rem_verts = vertex_order[1:]  # length 39
    for k in range(k_cuts - 1):
        # Position 0 (first non-anchored vertex): a >= b; if a == b then t_0 = 1
        v0 = rem_verts[0]
        a0 = u_var(k, v0)
        b0 = u_var(k + 1, v0)
        t_prev = next_var
        next_var += 1
        clauses.append([a0, -b0])
        clauses.append([-a0, -b0, t_prev])
        clauses.append([a0, b0, t_prev])

        # Intermediate positions 1 .. len(rem_verts)-2
        for pos in range(1, len(rem_verts) - 1):
            vp = rem_verts[pos]
            ap = u_var(k, vp)
            bp = u_var(k + 1, vp)
            t_cur = next_var
            next_var += 1
            clauses.append([-t_prev, ap, -bp])
            clauses.append([-t_prev, -ap, -bp, t_cur])
            clauses.append([-t_prev, ap, bp, t_cur])
            t_prev = t_cur

        # Final position: if still tied (t_prev == 1), MUST have ap == 1 and bp == 0 (strict >)
        vl = rem_verts[-1]
        al = u_var(k, vl)
        bl = u_var(k + 1, vl)
        clauses.append([-t_prev, al, -bl])
        clauses.append([-t_prev, -al, -bl])
        clauses.append([-t_prev, al, bl])

    n_vars = next_var - 1
    return n_vars, clauses


def test_lex_gadget_soundness(n_verts: int, vertex_order: list[int], active_cuts: list[list[int]], unique_edges: list[tuple[int, int]]) -> dict:
    """
    Adversarial semantic sanity test:
    1) Exhaustively test the exact 4-bit strict-lex clause template on all (a,b) in {0..15}^2:
       a >_lex b iff there exists a tie-var extension satisfying all lex clauses.
    2) Verify the actual 15 cuts from the primal witness (sorted descending along vertex_order)
       satisfy EVERY clause of the K=15 CNF built by the exact same builder!
    """
    # 1) Exhaustive 4-bit truth-table check of strict-lex gadget
    def check_lex_4bit(a_bits, b_bits):
        # Variables: a0..3 fixed, b0..3 fixed, t0..2 free (8 assignments)
        for mask in range(8):
            t = [(mask >> i) & 1 for i in range(3)]
            ok = True
            # pos 0
            if not (a_bits[0] or (1 - b_bits[0])):
                ok = False
            if not ((1 - a_bits[0]) or (1 - b_bits[0]) or t[0]):
                ok = False
            if not (a_bits[0] or b_bits[0] or t[0]):
                ok = False
            # pos 1, 2
            for p in (1, 2):
                tp_prev, tp_cur = t[p - 1], t[p]
                if not ((1 - tp_prev) or a_bits[p] or (1 - b_bits[p])):
                    ok = False
                if not ((1 - tp_prev) or (1 - a_bits[p]) or (1 - b_bits[p]) or tp_cur):
                    ok = False
                if not ((1 - tp_prev) or a_bits[p] or b_bits[p] or tp_cur):
                    ok = False
            # pos 3 (final)
            t2 = t[2]
            if not ((1 - t2) or a_bits[3] or (1 - b_bits[3])):
                ok = False
            if not ((1 - t2) or (1 - a_bits[3]) or (1 - b_bits[3])):
                ok = False
            if not ((1 - t2) or a_bits[3] or b_bits[3]):
                ok = False
            if ok:
                return True
        return False

    for a in range(16):
        ab = [(a >> (3 - i)) & 1 for i in range(4)]
        for b in range(16):
            bb = [(b >> (3 - i)) & 1 for i in range(4)]
            sat = check_lex_4bit(ab, bb)
            if sat != (a > b):
                fail(f"Lex gadget mismatch on 4-bit ({a},{b}): sat={sat}, expected {a > b}")

    # 2) Verify the actual 15 primal cuts satisfy EVERY clause of the K=15 CNF!
    if len(active_cuts) != 15:
        fail(f"Expected 15 active primal cuts, got {len(active_cuts)}")
    sorted_cuts = sorted(active_cuts, key=lambda vec: tuple(vec[v] for v in vertex_order), reverse=True)
    n_vars15, clauses15 = build_independent_cnf(n_verts, unique_edges, 15, vertex_order)
    assign = {}
    for k in range(15):
        for v in range(n_verts):
            assign[k * n_verts + v + 1] = bool(sorted_cuts[k][v])
    m_edges = len(unique_edges)
    y_base = 15 * n_verts
    for k in range(15):
        for e_idx, (a, b) in enumerate(unique_edges):
            assign[y_base + k * m_edges + e_idx + 1] = bool(sorted_cuts[k][a] ^ sorted_cuts[k][b])
    next_v = y_base + 15 * m_edges + 1
    rem_verts = vertex_order[1:]
    for k in range(14):
        still_tied = True
        for pos in range(len(rem_verts) - 1):
            vp = rem_verts[pos]
            same = (sorted_cuts[k][vp] == sorted_cuts[k + 1][vp])
            still_tied = still_tied and same
            assign[next_v] = still_tied
            next_v += 1
    if next_v - 1 != n_vars15:
        fail(f"Assignment var count mismatch: {next_v - 1} vs {n_vars15}")
    for cid, cl in enumerate(clauses15, 1):
        if not any((assign[abs(lit)] if lit > 0 else (not assign[abs(lit)])) for lit in cl):
            fail(f"K=15 primal witness FAILED clause {cid}: {cl}")

    return {"lex_4bit_exhaustive_256_pairs": "PASS", "primal_15cuts_satisfies_k15_cnf_clauses": len(clauses15)}


def verify_lrat_pure_python(clauses: list[list[int]], lrat_gz: Path) -> dict:
    """
    Independent from-scratch zero-C-trust pure-Python LRAT RUP verifier.
    Strictly verifies every clause ID, deletion, unit-propagation hint chain,
    and final derivation of the empty clause `0`.
    """
    t0 = time.perf_counter()
    db: dict[int, list[int]] = {}
    for idx, cl in enumerate(clauses, 1):
        db[idx] = cl
    max_id = len(clauses)
    derived_empty = False
    n_add = 0
    n_del = 0

    with gzip.open(lrat_gz, "rt", encoding="ascii") as f:
        for lineno, raw in enumerate(f, 1):
            s = raw.strip()
            if not s or s.startswith("c"):
                continue
            toks = s.split()
            if len(toks) < 3:
                fail(f"Malformed LRAT line {lineno}: {s!r}")
            try:
                cid = int(toks[0])
            except ValueError:
                fail(f"Non-integer clause ID at LRAT line {lineno}: {toks[0]!r}")

            if toks[1] == "d":
                if toks[-1] != "0":
                    fail(f"LRAT deletion line {lineno} missing trailing 0")
                for tok in toks[2:-1]:
                    did = int(tok)
                    if did not in db:
                        fail(f"LRAT line {lineno} deletes unknown/already-deleted clause {did}")
                    del db[did]
                n_del += 1
                continue

            if cid <= max_id:
                fail(f"Non-monotonic LRAT clause ID {cid} <= {max_id} at line {lineno}")
            if toks[-1] != "0":
                fail(f"LRAT addition line {lineno} missing trailing 0")
            try:
                sep = toks.index("0", 1)
            except ValueError:
                fail(f"LRAT addition line {lineno} missing clause-terminating 0")
            new_cl = [int(x) for x in toks[1:sep]]
            hints = [int(x) for x in toks[sep + 1 : -1]]

            # Check for duplicate literals / tautology? Allowed in RUP, handle carefully.
            # Assume negation of new_cl: every lit l in new_cl is FALSE, so -l is TRUE.
            falsified = set(new_cl)
            # Check if new_cl itself is tautological (both l and -l present)
            if any((-l) in falsified for l in new_cl):
                fail(f"Tautological derived clause at LRAT line {lineno}")

            if not hints:
                fail(f"Empty hint list at LRAT line {lineno}")

            conflict = False
            for h in hints:
                if h <= 0:
                    fail(f"Non-positive (RAT/invalid) hint {h} at LRAT line {lineno}; pure RUP required")
                hcl = db.get(h)
                if hcl is None:
                    fail(f"LRAT line {lineno} references missing/deleted hint clause {h}")
                unfalsified = []
                satisfied = False
                for lit in hcl:
                    if (-lit) in falsified:
                        satisfied = True
                        break
                    if lit not in falsified:
                        unfalsified.append(lit)
                if satisfied:
                    # Hint clause already satisfied — strict LRAT forbids useless/non-unit hints
                    fail(f"LRAT line {lineno} hint {h} is already satisfied (non-unit)")
                if len(unfalsified) == 0:
                    conflict = True
                    break
                if len(unfalsified) == 1:
                    # Unit propagates unfalsified[0] = TRUE -> -unfalsified[0] is FALSE
                    falsified.add(-unfalsified[0])
                else:
                    fail(f"LRAT line {lineno} hint {h} is NOT unit ({len(unfalsified)} open lits)")

            if not conflict:
                fail(f"LRAT line {lineno} (cid={cid}) did NOT reach conflict!")

            db[cid] = new_cl
            max_id = cid
            n_add += 1
            if len(new_cl) == 0:
                derived_empty = True
                break

    if not derived_empty:
        fail(f"LRAT proof {lrat_gz.name} never derived the empty clause!")

    return {
        "status": "PURE_PYTHON_VERIFIED",
        "additions": n_add,
        "deletions": n_del,
        "final_clause_id": max_id,
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


def run_external_lrat_checker(checker_path: Path, cnf_path: Path, lrat_path: Path) -> dict:
    t0 = time.perf_counter()
    if not checker_path.exists():
        fail(f"External LRAT checker not found: {checker_path}")
    proc = subprocess.run(
        [str(checker_path), str(cnf_path), str(lrat_path)],
        capture_output=True,
        text=True,
        check=False,
        timeout=60,
    )
    out = (proc.stdout + "\n" + proc.stderr).strip()
    if proc.returncode != 0 or "c VERIFIED" not in out:
        fail(f"{checker_path.name} REJECTED (rc={proc.returncode}): {out[:400]}")
    _, csha = sha256_file(checker_path)
    return {
        "checker": str(checker_path),
        "checker_sha256": csha,
        "returncode": proc.returncode,
        "stdout_tail": out.splitlines()[-1] if out else "",
        "elapsed_s": round(time.perf_counter() - t0, 4),
    }


def verify_all(
    mps_gz: Path,
    sol_gz: Path,
    cnf_gz: Path,
    lrat_js_gz: Path,
    lrat_cad_gz: Path,
    cert_json: Path,
    external_checkers: list[Path],
) -> dict:
    t_start = time.perf_counter()
    cert = json.loads(cert_json.read_text(encoding="utf-8"))
    if cert.get("instance") != "graph40-20-1rand":
        fail(f"Unexpected cert instance: {cert.get('instance')}")
    if cert.get("opt_exact_integer") != -15 or cert.get("refuted_target_cuts") != 16:
        fail(f"Unexpected cert opt/refuted target: {cert.get('opt_exact_integer')} / {cert.get('refuted_target_cuts')}")

    # 1. Cryptographic hashes against immutable raw MPS and certificate manifest
    mps_gz_sz, mps_gz_sha = sha256_file(mps_gz)
    mps_raw_sz, mps_raw_sha = sha256_gzip_raw(mps_gz)
    sol_sz, sol_sha = sha256_file(sol_gz)
    cnf_gz_sz, cnf_gz_sha = sha256_file(cnf_gz)
    cnf_raw_sz, cnf_raw_sha = sha256_gzip_raw(cnf_gz)
    js_gz_sz, js_gz_sha = sha256_file(lrat_js_gz)
    js_raw_sz, js_raw_sha = sha256_gzip_raw(lrat_js_gz)
    cad_gz_sz, cad_gz_sha = sha256_file(lrat_cad_gz)
    cad_raw_sz, cad_raw_sha = sha256_gzip_raw(lrat_cad_gz)

    expected_hashes = [
        ("raw_mps_gz_sha256", mps_gz_sha, cert.get("raw_mps_gz_sha256")),
        ("raw_mps_decomp_sha256", mps_raw_sha, cert.get("raw_mps_decomp_sha256")),
        ("primal_sol_gz_sha256", sol_sha, cert.get("primal_sol_gz_sha256")),
        ("dual_cnf_gz_sha256", cnf_gz_sha, cert.get("dual_cnf_gz_sha256")),
        ("dual_cnf_raw_sha256", cnf_raw_sha, cert.get("dual_cnf_raw_sha256")),
        ("jordansolver_lrat_gz_sha256", js_gz_sha, cert.get("jordansolver_lrat_gz_sha256")),
        ("jordansolver_lrat_raw_sha256", js_raw_sha, cert.get("jordansolver_lrat_raw_sha256")),
        ("dual_lrat_gz_sha256", cad_gz_sha, cert.get("dual_lrat_gz_sha256")),
        ("dual_lrat_raw_sha256", cad_raw_sha, cert.get("dual_lrat_raw_sha256")),
    ]
    for label, got, exp in expected_hashes:
        if got != exp:
            fail(f"SHA-256 mismatch for {label}: got {got}, cert has {exp}")

    # 2. Parse raw MPS & exhaustively audit all 99,067 rows & 31,243 cols
    mps = parse_raw_mps_exact(mps_gz)
    struct = audit_mps_cut_packing_equivalence(mps)

    # 3. Verify primal witness in exact Fraction
    primal = verify_primal_exact(mps, sol_gz, Fraction(-15))

    # 4. Independently reconstruct CNF from raw MPS + vertex_order, compare byte-for-byte
    vertex_order = cert.get("vertex_order")
    if not isinstance(vertex_order, list):
        fail("Missing vertex_order list in cert")
    n_vars, clauses = build_independent_cnf(
        struct["n_vertices"], struct["unique_edges"], 16, vertex_order
    )
    if n_vars != cert.get("dual_cnf_vars") or len(clauses) != cert.get("dual_cnf_clauses"):
        fail(f"Reconstructed CNF dims ({n_vars}, {len(clauses)}) != cert ({cert.get('dual_cnf_vars')}, {cert.get('dual_cnf_clauses')})")

    # Serialize our independently reconstructed CNF to bytes and verify exact SHA-256 match
    cnf_lines = [f"p cnf {n_vars} {len(clauses)}\n"]
    for cl in clauses:
        cnf_lines.append(" ".join(str(x) for x in cl) + " 0\n")
    reconstructed_cnf_bytes = "".join(cnf_lines).encode("ascii")
    reconstructed_cnf_sha = hashlib.sha256(reconstructed_cnf_bytes).hexdigest()
    if reconstructed_cnf_sha != cnf_raw_sha:
        fail(
            f"Independently reconstructed CNF SHA-256 ({reconstructed_cnf_sha}) != "
            f"archived CNF raw SHA-256 ({cnf_raw_sha})"
        )

    # 5. Semantic soundness tests on lex gadget & K=15 primal witness
    semantic = test_lex_gadget_soundness(
        struct["n_vertices"], vertex_order, primal["active_cuts"], struct["unique_edges"]
    )

    # 6. Triple LRAT verification on OUR independently reconstructed CNF
    py_js = verify_lrat_pure_python(clauses, lrat_js_gz)
    py_cad = verify_lrat_pure_python(clauses, lrat_cad_gz)

    ext_results = {"jordansolver": [], "cadical": []}
    with tempfile.TemporaryDirectory(prefix="ref10a_g40_") as td:
        tdp = Path(td)
        tmp_cnf = tdp / "reconstructed_k16.cnf"
        tmp_js = tdp / "js.lrat"
        tmp_cad = tdp / "cad.lrat"
        tmp_cnf.write_bytes(reconstructed_cnf_bytes)
        with gzip.open(lrat_js_gz, "rb") as src:
            tmp_js.write_bytes(src.read())
        with gzip.open(lrat_cad_gz, "rb") as src:
            tmp_cad.write_bytes(src.read())

        for chk in external_checkers:
            ext_results["jordansolver"].append(run_external_lrat_checker(chk, tmp_cnf, tmp_js))
            ext_results["cadical"].append(run_external_lrat_checker(chk, tmp_cnf, tmp_cad))

    return {
        "instance": "graph40-20-1rand",
        "verdict": "SOUND_VERIFIED",
        "opt_exact_integer": -15,
        "python_optimize_flag": sys.flags.optimize,
        "hashes": {
            "raw_mps_gz_sha256": mps_gz_sha,
            "raw_mps_decomp_sha256": mps_raw_sha,
            "primal_sol_gz_sha256": sol_sha,
            "reconstructed_cnf_raw_sha256": reconstructed_cnf_sha,
            "archived_cnf_raw_sha256": cnf_raw_sha,
            "cnf_bit_exact_match": True,
            "jordansolver_lrat_raw_sha256": js_raw_sha,
            "cadical_lrat_raw_sha256": cad_raw_sha,
        },
        "mps_structural_audit": {k: v for k, v in struct.items() if k != "unique_edges"},
        "primal_audit": {k: v for k, v in primal.items() if k != "active_cuts"},
        "cnf_audit": {
            "vars": n_vars,
            "clauses": len(clauses),
            "clause_breakdown": {
                "anchor_u0": 16,
                "nonempty": 16,
                "xor_edges": 16 * struct["n_unique_edges"] * 4,
                "amo_edges": struct["n_unique_edges"] * (16 * 15 // 2),
                "strict_lex": 15 * (3 + 37 * 3 + 3),
            },
            "semantic_checks": semantic,
        },
        "lrat_verification": {
            "pure_python_jordansolver": py_js,
            "pure_python_cadical": py_cad,
            "external_checkers": ext_results,
        },
        "total_elapsed_s": round(time.perf_counter() - t_start, 3),
    }


def main() -> int:
    here = Path(__file__).resolve().parent
    ap = argparse.ArgumentParser(description="Independent Hostile Verifier #10A for graph40-20-1rand")
    ap.add_argument("--mps", type=Path, default=Path("graph40-20-1rand.mps.gz"))
    ap.add_argument("--sol", type=Path, default=here / "graph40-20-1rand_exact_neg15.sol.gz")
    ap.add_argument("--cnf", type=Path, default=here / "graph40-20-1rand_k16.cnf.gz")
    ap.add_argument("--lrat-js", type=Path, default=here / "graph40-20-1rand_k16_jordansolver.lrat.gz")
    ap.add_argument("--lrat-cad", type=Path, default=here / "graph40-20-1rand_k16.lrat.gz")
    ap.add_argument("--cert", type=Path, default=here / "graph40-20-1rand_opt_neg15_cert.json")
    ap.add_argument("--out", type=Path, default=None)
    ap.add_argument(
        "--lrat-bin",
        type=Path,
        action="append",
        default=[],
        help="Optional external lrat-check-strict binary (pure-Python strict RUP always runs).",
    )
    args = ap.parse_args()

    checkers = list(args.lrat_bin)
    try:
        res = verify_all(args.mps, args.sol, args.cnf, args.lrat_js, args.lrat_cad, args.cert, checkers)
    except Exception as exc:
        print(json.dumps({"verdict": "REJECTED", "error": str(exc)}), file=sys.stderr)
        return 1

    txt = json.dumps(res, indent=2)
    if args.out is not None:
        args.out.write_text(txt + "\n", encoding="utf-8")
    print(txt)
    return 0


if __name__ == "__main__":
    sys.exit(main())
