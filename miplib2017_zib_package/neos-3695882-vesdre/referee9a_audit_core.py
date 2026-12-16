#!/usr/bin/env python3
"""
Wave-17 Hostile Zero-Shared-Code Soundness Referee #9A
Core Clean-Room Auditor:
  1. Immutable SHA-256 hashing of raw .mps.gz, .sol.gz, .cert.json.gz.
  2. Exhaustive raw MPS parsing in exact fractions.Fraction (all 191,504 rows, 6,135 cols).
  3. Exact 0.1-Lattice & Total Unimodularity (TU) Proof directly from raw MPS coefficients.
  4. Exact zero-violation primal verification of .sol.gz against ALL 191,504 rows & bounds.
  5. Exact B&B tree partition completeness & rank-1 3-customer SR cut soundness proof.
  6. Raw-MPS-to-VRPTW exact extraction (exported in-memory / scratch for independent C++20 DP).

Governance:
  - ZERO shared code with miplib_closer_b.
  - ZERO assert statements (safe under python3 -O).
  - ZERO eval/exec/compile/pickle/shell=True.
  - Cross-platform pathlib paths (AUD-INV-03).
"""

import gzip
import hashlib
import json
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"REFEREE9A_REJECT: {msg}")


def is_strict_int(x: Any) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def check_tenth_multiple(val: Fraction, context: str) -> int:
    scaled = val * 10
    require(
        scaled.denominator == 1,
        f"Non-0.1-lattice value {val} at {context} (10*val={scaled})",
    )
    return int(scaled.numerator)


def parse_raw_mps_exact(mps_path: Path) -> Dict[str, Any]:
    """Parse raw .mps.gz completely in exact fractions.Fraction."""
    t0 = time.perf_counter()
    raw_bytes = mps_path.read_bytes()
    comp_sha = sha256_bytes(raw_bytes)
    dec_bytes = gzip.decompress(raw_bytes)
    decomp_sha = sha256_bytes(dec_bytes)

    obj_name: Optional[str] = None
    row_sense: Dict[str, str] = {}
    col_order: List[str] = []
    col_seen: Set[str] = set()
    int_cols: Set[str] = set()
    in_int = False
    row_entries: Dict[str, List[Tuple[str, Fraction]]] = defaultdict(list)
    rhs: Dict[str, Fraction] = {}
    bounds_lo: Dict[str, Fraction] = {}
    bounds_up: Dict[str, Fraction] = {}
    bound_free: Set[str] = set()

    cur_sec: Optional[str] = None
    seen_endata = False
    for line_no, line in enumerate(dec_bytes.decode("utf-8").splitlines(), 1):
        if not line or line.startswith("*"):
            continue
        if not line[0].isspace():
            tok = line.split()[0]
            if tok == "NAME":
                cur_sec = "NAME"
            elif tok in ("ROWS", "COLUMNS", "RHS", "BOUNDS"):
                cur_sec = tok
            elif tok == "ENDATA":
                seen_endata = True
                cur_sec = "ENDATA"
                break
            else:
                raise RuntimeError(f"REFEREE9A_REJECT: Unsupported MPS section '{tok}' at line {line_no}")
            continue

        parts = line.split()
        if cur_sec == "ROWS":
            require(len(parts) == 2, f"Malformed ROWS line {line_no}: {line}")
            sense, rname = parts[0], parts[1]
            if sense == "N":
                require(obj_name is None, f"Multiple objective N rows: {obj_name}, {rname}")
                obj_name = rname
            elif sense in ("L", "G", "E"):
                require(rname not in row_sense, f"Duplicate row name {rname}")
                row_sense[rname] = sense
            else:
                raise RuntimeError(f"REFEREE9A_REJECT: Unknown row sense {sense} at line {line_no}")
        elif cur_sec == "COLUMNS":
            if len(parts) >= 3 and parts[1] == "'MARKER'":
                if parts[2] == "'INTORG'":
                    in_int = True
                elif parts[2] == "'INTEND'":
                    in_int = False
                else:
                    raise RuntimeError(f"REFEREE9A_REJECT: Unknown COLUMNS marker {parts[2]} at line {line_no}")
                continue
            require(len(parts) >= 3 and (len(parts) - 1) % 2 == 0, f"Malformed COLUMNS line {line_no}")
            cname = parts[0]
            if cname not in col_seen:
                col_seen.add(cname)
                col_order.append(cname)
            if in_int:
                int_cols.add(cname)
            idx = 1
            while idx < len(parts):
                rname = parts[idx]
                val = Fraction(parts[idx + 1])
                require(rname == obj_name or rname in row_sense, f"Unknown row {rname} in COLUMNS line {line_no}")
                row_entries[rname].append((cname, val))
                idx += 2
        elif cur_sec == "RHS":
            require(len(parts) >= 3 and (len(parts) - 1) % 2 == 0, f"Malformed RHS line {line_no}")
            idx = 1
            while idx < len(parts):
                rname = parts[idx]
                val = Fraction(parts[idx + 1])
                require(rname in row_sense, f"RHS references non-constraint row {rname}")
                require(rname not in rhs, f"Duplicate RHS entry for {rname}")
                rhs[rname] = val
                idx += 2
        elif cur_sec == "BOUNDS":
            btype = parts[0]
            require(len(parts) >= 3, f"Malformed BOUNDS line {line_no}")
            cname = parts[2]
            require(cname in col_seen, f"BOUNDS references unknown col {cname}")
            if btype == "UP":
                require(len(parts) == 4, f"Malformed UP bound at line {line_no}")
                bounds_up[cname] = Fraction(parts[3])
            elif btype == "LO":
                require(len(parts) == 4, f"Malformed LO bound at line {line_no}")
                bounds_lo[cname] = Fraction(parts[3])
            elif btype == "FX":
                require(len(parts) == 4, f"Malformed FX bound at line {line_no}")
                v = Fraction(parts[3])
                bounds_lo[cname] = v
                bounds_up[cname] = v
            elif btype == "BV":
                bounds_lo[cname] = Fraction(0)
                bounds_up[cname] = Fraction(1)
                int_cols.add(cname)
            elif btype == "FR":
                bound_free.add(cname)
            else:
                raise RuntimeError(f"REFEREE9A_REJECT: Unsupported bound type {btype} at line {line_no}")
        else:
            raise RuntimeError(f"REFEREE9A_REJECT: Unexpected data line {line_no} in section {cur_sec}")

    require(seen_endata, "MPS file missing ENDATA")
    require(obj_name is not None, "MPS file missing objective N row")
    require(not in_int, "Unclosed INTORG marker in COLUMNS")
    require(len(bound_free) == 0, f"Unexpected free variables: {bound_free}")

    # Standard MPS default bounds: [0, +inf) for continuous; [0, +inf) or UP bound for integer
    col_lo: Dict[str, Fraction] = {}
    col_up: Dict[str, Optional[Fraction]] = {}
    for c in col_order:
        lo = bounds_lo.get(c, Fraction(0))
        up = bounds_up.get(c, None)
        if up is not None:
            require(lo <= up, f"Inconsistent bounds on {c}: lo={lo} > up={up}")
        col_lo[c] = lo
        col_up[c] = up

    return {
        "compressed_size": len(raw_bytes),
        "compressed_sha256": comp_sha,
        "decompressed_size": len(dec_bytes),
        "decompressed_sha256": decomp_sha,
        "obj_name": obj_name,
        "row_sense": row_sense,
        "col_order": col_order,
        "int_cols": int_cols,
        "row_entries": row_entries,
        "rhs": rhs,
        "col_lo": col_lo,
        "col_up": col_up,
        "parse_seconds": time.perf_counter() - t0,
    }


def verify_01_lattice_and_extract_vrptw(mps: Dict[str, Any]) -> Dict[str, Any]:
    """
    Rigorous independent proof of:
      (A) Exact 0.1-Lattice & Total Unimodularity (TU) Theorem directly from raw MPS.
      (B) Exact 5-vehicle VRPTW equivalence directly from ALL 191,504 raw MPS rows.
    """
    t0 = time.perf_counter()
    obj_name = mps["obj_name"]
    row_sense = mps["row_sense"]
    col_order = mps["col_order"]
    int_cols = mps["int_cols"]
    row_entries = mps["row_entries"]
    rhs = mps["rhs"]
    col_lo = mps["col_lo"]
    col_up = mps["col_up"]

    # 1. Exact dimensions & binary variable domain check
    require(len(row_sense) == 191504, f"Expected 191,504 constraint rows, got {len(row_sense)}")
    require(len(col_order) == 6135, f"Expected 6,135 columns, got {len(col_order)}")
    require(len(int_cols) == 5955, f"Expected 5,955 integer cols, got {len(int_cols)}")

    cont_cols = [c for c in col_order if c not in int_cols]
    bin_cols = [c for c in col_order if c in int_cols]
    require(len(cont_cols) == 180, f"Expected 180 continuous cols, got {len(cont_cols)}")

    # Check ALL variable bounds are in (1/10)Z, all cont cols have [0, +inf), all int cols are binary {0,1}
    for c in cont_cols:
        check_tenth_multiple(col_lo[c], f"cont_lo[{c}]")
        require(col_lo[c] == 0, f"Continuous col {c} has non-zero lower bound {col_lo[c]}")
        require(col_up[c] is None, f"Continuous col {c} has unexpected upper bound {col_up[c]}")
    for c in bin_cols:
        check_tenth_multiple(col_lo[c], f"bin_lo[{c}]")
        require(col_lo[c] == 0 and col_up[c] == 1, f"Integer col {c} not binary [0,1]: [{col_lo[c]}, {col_up[c]}]")

    # 2. Check EVERY objective coefficient is integer (and thus 0.1-multiple) and check exact objective structure
    obj_ents = row_entries[obj_name]
    obj_map: Dict[str, Fraction] = {}
    for c, v in obj_ents:
        require(c not in obj_map, f"Duplicate col {c} in objective")
        require(v.denominator == 1, f"Non-integer objective coeff {v} on {c}")
        check_tenth_multiple(v, f"obj[{c}]")
        obj_map[c] = v

    # Map continuous cols to (k, node) and verify objective == sum_{k=0..4} (T_{k,35} - T_{k,0})
    cont_to_kn: Dict[str, Tuple[int, int]] = {}
    kn_to_cont: Dict[Tuple[int, int], str] = {}
    for idx, c in enumerate(cont_cols):
        k, node = divmod(idx, 36)
        cont_to_kn[c] = (k, node)
        kn_to_cont[(k, node)] = c

    expected_obj: Dict[str, Fraction] = {}
    for k in range(5):
        expected_obj[kn_to_cont[(k, 0)]] = Fraction(-1)
        expected_obj[kn_to_cont[(k, 35)]] = Fraction(1)
    require(obj_map == expected_obj, f"Objective mismatch! got={obj_map} expected={expected_obj}")

    # 3. Exhaustive scan of ALL 191,504 rows for:
    #    - 0.1-lattice check on EVERY single nonzero coefficient & RHS
    #    - TU check on continuous submatrix A_c (every row touching continuous vars MUST be either
    #      a pure difference row (+1, -1) or a pure unit row (+1 or -1)!)
    #    - Duplicate column check within every row
    tu_diff_rows = 0
    tu_unit_rows = 0
    zero_cont_rows = 0
    total_nnz_checked = len(obj_ents)

    big_m_rows = []
    tw_rows = []
    bin_only_rows = []

    for rname, sense in row_sense.items():
        ents = row_entries[rname]
        r_val = rhs.get(rname, Fraction(0))
        check_tenth_multiple(r_val, f"rhs[{rname}]")

        seen_in_row: Set[str] = set()
        c_ents: List[Tuple[str, Fraction]] = []
        b_ents: List[Tuple[str, Fraction]] = []
        for c, v in ents:
            require(c not in seen_in_row, f"Duplicate column {c} in row {rname}")
            seen_in_row.add(c)
            check_tenth_multiple(v, f"A[{rname},{c}]")
            total_nnz_checked += 1
            if c in int_cols:
                b_ents.append((c, v))
            else:
                c_ents.append((c, v))

        if len(c_ents) == 0:
            zero_cont_rows += 1
            bin_only_rows.append((rname, sense, b_ents, r_val))
        elif len(c_ents) == 1:
            coeff = c_ents[0][1]
            require(coeff in (Fraction(1), Fraction(-1)), f"Non-TU unit continuous coeff {coeff} in row {rname}")
            tu_unit_rows += 1
            tw_rows.append((rname, sense, c_ents, b_ents, r_val))
        elif len(c_ents) == 2:
            cvals = sorted(v for _, v in c_ents)
            require(cvals == [Fraction(-1), Fraction(1)], f"Non-TU 2-var continuous pattern {cvals} in row {rname}")
            tu_diff_rows += 1
            big_m_rows.append((rname, sense, c_ents, b_ents, r_val))
        else:
            raise RuntimeError(f"REFEREE9A_REJECT: Row {rname} has {len(c_ents)} continuous vars (violates TU difference proof)")

    # 4. Exact VRPTW extraction directly from raw MPS rows
    require(len(big_m_rows) == 5955, f"Expected 5,955 big-M rows, got {len(big_m_rows)}")
    arc_of_bin: Dict[str, Tuple[int, int, int]] = {}
    bin_of_arc: Dict[Tuple[int, int, int], str] = {}
    travel10_by_k: Dict[int, Dict[Tuple[int, int], int]] = defaultdict(dict)
    big_m_set: Set[Fraction] = set()

    for rname, sense, c_ents, b_ents, r_val in big_m_rows:
        require(sense == "G" and len(b_ents) == 1, f"Malformed big-M row {rname}")
        pos_c = [c for c, v in c_ents if v == 1][0]
        neg_c = [c for c, v in c_ents if v == -1][0]
        ku, u = cont_to_kn[neg_c]
        kv, v = cont_to_kn[pos_c]
        require(ku == kv, f"Cross-vehicle big-M row {rname}")
        bcol, bcoeff = b_ents[0]
        M = -bcoeff
        require(M == 30000, f"Unexpected big-M={M} in {rname}")
        big_m_set.add(M)
        t_uv = r_val + M
        t_uv10 = check_tenth_multiple(t_uv, f"travel[{u},{v}]")
        require(t_uv10 >= 0, f"Negative travel time {t_uv} on arc ({u},{v})")
        require(bcol not in arc_of_bin, f"Binary {bcol} mapped twice")
        require((ku, u, v) not in bin_of_arc, f"Arc ({ku},{u},{v}) mapped twice")
        arc_of_bin[bcol] = (ku, u, v)
        bin_of_arc[(ku, u, v)] = bcol
        travel10_by_k[ku][(u, v)] = t_uv10

    require(len(arc_of_bin) == 5955, f"Not all binaries mapped: {len(arc_of_bin)}/5955")
    for k in range(1, 5):
        require(travel10_by_k[k] == travel10_by_k[0], f"Vehicle {k} travel matrix differs from vehicle 0")

    travel10 = travel10_by_k[0]
    expected_arcs = {(0, v) for v in range(1, 36)} | {
        (u, v) for u in range(1, 35) for v in range(1, 36) if u != v
    }
    require(set(travel10.keys()) == expected_arcs, "Arc set mismatch vs expected 36-node complete routing graph")
    require(travel10[(0, 35)] == 0, f"Expected t(0,35)=0, got {travel10[(0,35)]}")
    # CRITICAL SUBTOUR-ELIMINATION PROOF: every customer-to-customer arc has strictly positive travel time!
    for u in range(1, 35):
        for v in range(1, 35):
            if u != v:
                require(
                    travel10[(u, v)] > 0,
                    f"Zero/negative customer-to-customer arc ({u},{v})={travel10[(u,v)]} could allow disconnected cycles!",
                )

    # 5. Extract & verify ALL 205 time-window rows
    require(len(tw_rows) == 205, f"Expected 205 TW rows, got {len(tw_rows)}")
    tw_e10_by_k: Dict[int, Dict[int, int]] = defaultdict(dict)
    tw_l10_by_k: Dict[int, Dict[int, int]] = defaultdict(dict)
    for rname, sense, c_ents, b_ents, r_val in tw_rows:
        require(sense == "L" and r_val == 0, f"Unexpected TW row {rname}: sense={sense} rhs={r_val}")
        ccol, ccoeff = c_ents[0]
        k, node = cont_to_kn[ccol]
        require(1 <= node <= 34, f"TW row on non-customer node {node}")
        expected_out = {(k, node, v) for v in range(1, 36) if v != node}
        b_arcs = {arc_of_bin[bc] for bc, _ in b_ents}
        b_vals = {bv for _, bv in b_ents}
        require(b_arcs == expected_out, f"TW row {rname} binary support != outgoing arcs of ({k},{node})")
        require(len(b_vals) == 1, f"Non-uniform TW coeff in {rname}")
        val = next(iter(b_vals))
        val10 = check_tenth_multiple(val, f"tw[{rname}]")
        if ccoeff == -1 and val10 > 0:
            require(node not in tw_e10_by_k[k], f"Duplicate lower TW for ({k},{node})")
            tw_e10_by_k[k][node] = val10
        elif ccoeff == 1 and val10 < 0:
            require(node not in tw_l10_by_k[k], f"Duplicate upper TW for ({k},{node})")
            tw_l10_by_k[k][node] = -val10
        else:
            raise RuntimeError(f"REFEREE9A_REJECT: Unexpected TW row pattern {rname}")

    for k in range(1, 5):
        require(tw_e10_by_k[k] == tw_e10_by_k[0], f"Vehicle {k} lower TW differs")
        require(tw_l10_by_k[k] == tw_l10_by_k[0], f"Vehicle {k} upper TW differs")

    e10 = [0] * 36
    l10 = [0] * 36
    for i in range(1, 35):
        require(i in tw_l10_by_k[0], f"Customer {i} missing upper TW row")
        e10[i] = tw_e10_by_k[0].get(i, 0)
        l10[i] = tw_l10_by_k[0][i]
        require(0 <= e10[i] <= l10[i], f"Invalid TW on customer {i}: [{e10[i]}, {l10[i]}]")

    # Verify Big-M non-interference safety bound:
    # For any active route, max arrival time at customer <= max(l_i), max arrival at 35 <= max(l_i) + max(t_{i,35})
    max_l10 = max(l10[1:35])
    max_t10 = max(travel10.values())
    require(max_l10 + max_t10 < 300000 - max_t10, "Big-M=30000 could interfere with valid routes!")

    # 6. Verify ALL 185,344 binary-only rows
    cat_counts: Counter = Counter()
    depot_out_seen: Set[int] = set()
    cust_in_seen: Set[int] = set()
    flow_cons_seen: Set[Tuple[int, int]] = set()
    cap10_by_k: Dict[int, int] = {}
    demands10_by_k: Dict[int, Dict[int, int]] = defaultdict(dict)

    for rname, sense, b_ents, r_val in bin_only_rows:
        nb = len(b_ents)
        if sense == "E" and nb == 35 and r_val == 1:
            ks = {arc_of_bin[bc][0] for bc, _ in b_ents}
            us = {arc_of_bin[bc][1] for bc, _ in b_ents}
            vs = {arc_of_bin[bc][2] for bc, _ in b_ents}
            vals = {bv for _, bv in b_ents}
            require(len(ks) == 1 and us == {0} and vs == set(range(1, 36)) and vals == {1}, f"Bad depot_out {rname}")
            k = next(iter(ks))
            require(k not in depot_out_seen, f"Duplicate depot_out for k={k}")
            depot_out_seen.add(k)
            cat_counts["depot_out_eq_1"] += 1
        elif sense == "E" and nb == 170 and r_val == 1:
            vs = {arc_of_bin[bc][2] for bc, _ in b_ents}
            vals = {bv for _, bv in b_ents}
            require(len(vs) == 1 and vals == {1}, f"Bad cust_in {rname}")
            cust = next(iter(vs))
            require(1 <= cust <= 34, f"cust_in on non-customer {cust}")
            expected_in = {(k, u, cust) for k in range(5) for u in range(0, 35) if u != cust}
            got_in = {arc_of_bin[bc] for bc, _ in b_ents}
            require(got_in == expected_in, f"cust_in support mismatch for {cust}")
            require(cust not in cust_in_seen, f"Duplicate cust_in for {cust}")
            cust_in_seen.add(cust)
            cat_counts["cust_in_eq_1"] += 1
        elif sense == "E" and nb == 68 and r_val == 0:
            ks = {arc_of_bin[bc][0] for bc, _ in b_ents}
            require(len(ks) == 1, f"Multi-vehicle flow_cons {rname}")
            k = next(iter(ks))
            pos_arcs = {arc_of_bin[bc] for bc, bv in b_ents if bv == 1}
            neg_arcs = {arc_of_bin[bc] for bc, bv in b_ents if bv == -1}
            require(len(pos_arcs) == 34 and len(neg_arcs) == 34, f"Bad flow_cons signs {rname}")
            vs = {v for _, _, v in pos_arcs}
            us = {u for _, u, _ in neg_arcs}
            require(len(vs) == 1 and vs == us, f"Bad flow_cons node {rname}")
            node = next(iter(vs))
            require(1 <= node <= 34, f"flow_cons on non-customer {node}")
            require(pos_arcs == {(k, u, node) for u in range(0, 35) if u != node}, f"flow_cons in mismatch {rname}")
            require(neg_arcs == {(k, node, v) for v in range(1, 36) if v != node}, f"flow_cons out mismatch {rname}")
            require((k, node) not in flow_cons_seen, f"Duplicate flow_cons ({k},{node})")
            flow_cons_seen.add((k, node))
            cat_counts["flow_cons_in_minus_out"] += 1
        elif sense == "L" and nb == 1156:
            ks = {arc_of_bin[bc][0] for bc, _ in b_ents}
            require(len(ks) == 1, f"Multi-vehicle cap {rname}")
            k = next(iter(ks))
            require(k not in cap10_by_k, f"Duplicate cap row for k={k}")
            cap10_by_k[k] = check_tenth_multiple(r_val, f"cap[{k}]")
            seen_pairs = set()
            for bc, bv in b_ents:
                _, u, v = arc_of_bin[bc]
                require(1 <= u <= 34 and 1 <= v <= 35 and u != v, f"Unexpected cap arc ({u},{v})")
                seen_pairs.add((u, v))
                d10 = check_tenth_multiple(bv, f"demand[{k},{u},{v}]")
                if u in demands10_by_k[k]:
                    require(demands10_by_k[k][u] == d10, f"Inconsistent demand at ({k},{u})")
                else:
                    demands10_by_k[k][u] = d10
            require(len(seen_pairs) == 1156, f"Incomplete cap support for k={k}")
            cat_counts["capacity_le_Q"] += 1
        elif sense == "L" and nb == 2 and r_val == 1:
            vals = {bv for _, bv in b_ents}
            (k1, u1, v1), (k2, u2, v2) = [arc_of_bin[bc] for bc, _ in b_ents]
            require(
                vals == {1} and k1 == k2 and u1 == v2 and v1 == u2 and 1 <= u1 <= 34 and 1 <= v1 <= 34,
                f"Invalid subtour_2 row {rname}",
            )
            cat_counts["subtour_2_cycle"] += 1
        elif sense == "L" and nb == 3 and r_val == 2:
            vals = {bv for _, bv in b_ents}
            (k1, u1, v1), (k2, u2, v2), (k3, u3, v3) = [arc_of_bin[bc] for bc, _ in b_ents]
            arcs3 = [(u1, v1), (u2, v2), (u3, v3)]
            nodes_u = {u1, u2, u3}
            nodes_v = {v1, v2, v3}
            # Must be a directed 3-cycle: u->v->w->u
            adj = dict(arcs3)
            ok3 = (
                vals == {1}
                and k1 == k2 == k3
                and len(nodes_u) == 3
                and nodes_u == nodes_v
                and all(1 <= x <= 34 for x in nodes_u)
                and len(adj) == 3
                and adj[adj[adj[u1]]] == u1
                and adj[u1] != u1
            )
            require(ok3, f"Invalid subtour_3 row {rname}")
            cat_counts["subtour_3_cycle"] += 1
        else:
            raise RuntimeError(f"REFEREE9A_REJECT: Unclassified binary row {rname}: sense={sense} nb={nb} rhs={r_val}")

    require(depot_out_seen == {0, 1, 2, 3, 4}, "Missing depot_out rows")
    require(cust_in_seen == set(range(1, 35)), "Missing cust_in rows")
    require(len(flow_cons_seen) == 170, "Missing flow_cons rows")
    require(len(cap10_by_k) == 5 and set(cap10_by_k.values()) == {250}, f"Unexpected capacities: {cap10_by_k}")
    for k in range(1, 5):
        require(demands10_by_k[k] == demands10_by_k[0], f"Vehicle {k} demands differ")

    q10 = [0] * 36
    for i in range(1, 35):
        q10[i] = demands10_by_k[0][i]
        require(q10[i] > 0, f"Non-positive demand for customer {i}")

    require(
        tu_diff_rows + tu_unit_rows + zero_cont_rows == 191504,
        "Row partition count mismatch",
    )

    return {
        "tu_proof": {
            "total_constraint_rows": len(row_sense),
            "tu_difference_rows_plus1_minus1": tu_diff_rows,
            "tu_unit_rows_plus1_or_minus1": tu_unit_rows,
            "zero_continuous_rows": zero_cont_rows,
            "total_nnz_verified_tenth_lattice": total_nnz_checked,
            "all_rhs_verified_tenth_lattice": True,
            "all_bounds_verified_tenth_lattice": True,
            "cont_vars_pointed_nonneg": True,
            "all_cust_cust_travel_strictly_positive": True,
            "big_m_non_interference_verified": True,
            "max_customer_upper_tw_tenths": max_l10,
            "max_customer_lower_tw_tenths": max(e10[1:35]),
            "max_travel_tenths": max_t10,
            "binary_row_breakdown": dict(cat_counts),
        },
        "vrptw": {
            "n_vehicles": 5,
            "n_customers": 34,
            "cap10": 250,
            "q10": q10,
            "e10": e10,
            "l10": l10,
            "travel10": travel10,
            "cont_to_kn": cont_to_kn,
            "kn_to_cont": kn_to_cont,
            "arc_of_bin": arc_of_bin,
            "bin_of_arc": bin_of_arc,
        },
        "audit_seconds": time.perf_counter() - t0,
    }


def verify_primal_sol_exact(mps: Dict[str, Any], sol_path: Path, expected_obj: Fraction) -> Dict[str, Any]:
    """Verify .sol.gz against ALL 191,504 raw MPS rows, ALL 6,135 bounds, ALL 5,955 binaries in exact Fraction."""
    t0 = time.perf_counter()
    raw_bytes = sol_path.read_bytes()
    comp_sha = sha256_bytes(raw_bytes)
    dec_bytes = gzip.decompress(raw_bytes)
    decomp_sha = sha256_bytes(dec_bytes)

    col_set = set(mps["col_order"])
    sol_vals: Dict[str, Fraction] = {}
    claimed_obj: Optional[Fraction] = None
    for line_no, line in enumerate(dec_bytes.decode("utf-8").splitlines(), 1):
        s = line.strip()
        if not s or s.startswith("#"):
            continue
        parts = s.split()
        require(len(parts) == 2, f"Malformed .sol line {line_no}: {s}")
        name, val_str = parts[0], parts[1]
        val = Fraction(val_str)
        if name == "=obj=":
            require(claimed_obj is None, "Duplicate =obj= in .sol")
            claimed_obj = val
        else:
            require(name in col_set, f"Unknown variable {name} in .sol")
            require(name not in sol_vals, f"Duplicate variable {name} in .sol")
            sol_vals[name] = val

    # 1. Bounds & integrality across ALL 6,135 columns (absent cols default to 0)
    bound_viols = 0
    int_viols = 0
    for c in mps["col_order"]:
        v = sol_vals.get(c, Fraction(0))
        lo = mps["col_lo"][c]
        up = mps["col_up"][c]
        if v < lo:
            bound_viols += 1
        if up is not None and v > up:
            bound_viols += 1
        if c in mps["int_cols"]:
            if v not in (Fraction(0), Fraction(1)):
                int_viols += 1

    require(bound_viols == 0, f"Primal bound violations: {bound_viols}")
    require(int_viols == 0, f"Primal integrality violations: {int_viols}")

    # 2. Exact objective
    exact_obj = Fraction(0)
    for c, coeff in mps["row_entries"][mps["obj_name"]]:
        exact_obj += coeff * sol_vals.get(c, Fraction(0))
    if claimed_obj is not None:
        require(exact_obj == claimed_obj, f"Primal =obj= header {claimed_obj} != evaluated {exact_obj}")
    require(exact_obj == expected_obj, f"Primal exact obj {exact_obj} != expected {expected_obj}")

    # 3. Exact row feasibility across ALL 191,504 rows
    row_viols = 0
    first_viol = None
    for rname, sense in mps["row_sense"].items():
        lhs = Fraction(0)
        for c, coeff in mps["row_entries"][rname]:
            v = sol_vals.get(c, Fraction(0))
            if v != 0:
                lhs += coeff * v
        r_val = mps["rhs"].get(rname, Fraction(0))
        ok = (lhs <= r_val) if sense == "L" else ((lhs >= r_val) if sense == "G" else (lhs == r_val))
        if not ok:
            row_viols += 1
            if first_viol is None:
                first_viol = (rname, sense, lhs, r_val)
    require(row_viols == 0, f"Primal row violations: {row_viols} (first: {first_viol})")

    return {
        "compressed_size": len(raw_bytes),
        "compressed_sha256": comp_sha,
        "decompressed_size": len(dec_bytes),
        "decompressed_sha256": decomp_sha,
        "exact_obj_fraction": f"{exact_obj.numerator}/{exact_obj.denominator}",
        "exact_obj_decimal": str(float(exact_obj)),
        "row_violations": row_viols,
        "bound_violations": bound_viols,
        "integrality_violations": int_viols,
        "nonzero_vars_in_sol": len(sol_vals),
        "sol_vals": sol_vals,
        "verify_seconds": time.perf_counter() - t0,
    }


def verify_tree_and_sr_cuts(cert: Dict[str, Any], vrptw: Dict[str, Any], sol_vals: Dict[str, Fraction]) -> Dict[str, Any]:
    """
    Independently verify:
      - Complete binary partition tree rooted at 0 (no gaps, no cycles, no duplicate/missing leaves).
      - Exact sum of leaf measure sum(2^-depth) == 1.
      - Consistency of leaf branch lists between tree_nodes and leaves array.
      - Soundness of ALL rank-1 3-customer SR cuts (distinct customers in 1..34, mu <= 0).
      - Sign validity of v_row_int <= 0 and exact schema of pi_int, ng_nbr.
      - Consistency of cert['incumbent_routes'] with raw MPS primal witness.
    """
    require(cert.get("instance") == "neos-3695882-vesdre", f"Unexpected instance: {cert.get('instance')}")
    scale = cert.get("scale")
    require(is_strict_int(scale) and scale > 0, f"Invalid scale: {scale}")
    inc_dur10 = cert.get("incumbent_dur10")
    require(is_strict_int(inc_dur10) and inc_dur10 == 5185, f"Unexpected incumbent_dur10: {inc_dur10}")
    require(cert.get("open_nodes_count") == 0, f"Non-zero open_nodes_count: {cert.get('open_nodes_count')}")

    # Verify incumbent_routes match the exact routes in .sol.gz and have exact duration 5185
    inc_routes = cert.get("incumbent_routes")
    require(isinstance(inc_routes, list) and len(inc_routes) == 5, "incumbent_routes must be 5 routes")
    sol_routes = []
    bin_of_arc = vrptw["bin_of_arc"]
    for k in range(5):
        # Follow active arcs for vehicle k
        cur = 0
        route = []
        visited = set()
        while True:
            outs = [v for v in range(1, 36) if v != cur and sol_vals.get(bin_of_arc[(k, cur, v)], Fraction(0)) == 1]
            require(len(outs) == 1, f"Sol vehicle {k} at {cur} has out-degree {len(outs)}")
            nxt = outs[0]
            if nxt == 35:
                break
            require(nxt not in visited, f"Sol vehicle {k} revisits {nxt}")
            visited.add(nxt)
            route.append(nxt)
            cur = nxt
        sol_routes.append(route)
    require(sorted(inc_routes) == sorted(sol_routes), "Certificate incumbent_routes do not match .sol.gz routes!")

    # Tree completeness verification
    tree_nodes = cert.get("tree_nodes")
    require(isinstance(tree_nodes, dict) and "0" in tree_nodes, "Missing tree_nodes or root '0'")

    visited_ids: Set[int] = set()
    leaf_paths: Dict[int, List[Tuple[int, int, int]]] = {}
    branch_count = 0
    leaf_measure = Fraction(0)

    def dfs(nid: int, path: List[Tuple[int, int, int]], used_arcs: Set[Tuple[int, int]]) -> None:
        nonlocal branch_count, leaf_measure
        require(nid not in visited_ids, f"Cycle or shared child detected at node {nid}")
        visited_ids.add(nid)
        key = str(nid)
        require(key in tree_nodes, f"Missing tree_nodes entry for node {nid}")
        node = tree_nodes[key]
        require(is_strict_int(node.get("node_id")) and node["node_id"] == nid, f"node_id mismatch at {nid}")
        ntype = node.get("type")
        if ntype == "branch":
            branch_count += 1
            arc = node.get("arc")
            require(isinstance(arc, list) and len(arc) == 2 and all(is_strict_int(x) for x in arc), f"Bad branch arc at {nid}")
            u, v = arc[0], arc[1]
            require(1 <= u <= 34 and 1 <= v <= 34 and u != v, f"Illegal branch arc ({u},{v}) at node {nid}")
            require((u, v) not in used_arcs, f"Duplicate branch arc ({u},{v}) on path to {nid}")
            c0 = node.get("child0")
            c1 = node.get("child1")
            require(is_strict_int(c0) and is_strict_int(c1) and c0 != c1, f"Bad children ({c0},{c1}) at node {nid}")
            next_arcs = used_arcs | {(u, v)}
            dfs(c0, path + [(u, v, 0)], next_arcs)
            dfs(c1, path + [(u, v, 1)], next_arcs)
        elif ntype == "leaf":
            raw_br = node.get("branches")
            require(isinstance(raw_br, list), f"Leaf {nid} missing branches list")
            parsed_br = []
            for br in raw_br:
                require(isinstance(br, list) and len(br) == 3 and all(is_strict_int(x) for x in br), f"Malformed branch {br} at leaf {nid}")
                require(br[2] in (0, 1), f"Invalid branch polarity {br[2]} at leaf {nid}")
                parsed_br.append((br[0], br[1], br[2]))
            require(parsed_br == path, f"Tree leaf {nid} branches {parsed_br} != root-to-leaf path {path}")
            leaf_paths[nid] = path
            leaf_measure += Fraction(1, 1 << len(path))
        else:
            raise RuntimeError(f"REFEREE9A_REJECT: Unknown node type '{ntype}' at node {nid}")

    dfs(0, [], set())
    require(len(visited_ids) == len(tree_nodes), f"Unreachable orphan nodes in tree_nodes: {len(tree_nodes) - len(visited_ids)}")
    require(leaf_measure == Fraction(1, 1), f"Tree partition measure {leaf_measure} != 1")
    require(len(leaf_paths) == branch_count + 1, "Binary tree leaf/branch count invariant failed")

    # Verify leaves array matches tree leaves 1-to-1 and check all dual signs & SR cuts
    leaves = cert.get("leaves")
    require(isinstance(leaves, list), "Missing leaves array")
    require(cert.get("pruned_leaves_count") == len(leaves), "pruned_leaves_count != len(leaves)")

    seen_leaf_ids: Set[int] = set()
    total_sr_cuts = 0
    max_depth = 0
    duplicate_sr_in_leaf = 0
    for lf in leaves:
        nid = lf.get("node_id")
        require(is_strict_int(nid) and nid in leaf_paths, f"Leaf {nid} not in verified tree leaves")
        require(nid not in seen_leaf_ids, f"Duplicate leaf {nid} in leaves array")
        seen_leaf_ids.add(nid)

        raw_br = lf.get("branches")
        require(isinstance(raw_br, list), f"Leaf {nid} missing branches")
        parsed_br = []
        for br in raw_br:
            require(isinstance(br, list) and len(br) == 3 and all(is_strict_int(x) for x in br), f"Malformed branch in leaf {nid}")
            require(br[2] in (0, 1), f"Illegal branch polarity in leaf {nid}")
            parsed_br.append((br[0], br[1], br[2]))
        require(parsed_br == leaf_paths[nid], f"Leaf {nid} branches mismatch vs tree path")
        depth = lf.get("depth")
        require(is_strict_int(depth) and depth == len(parsed_br), f"Leaf {nid} depth mismatch")
        if depth > max_depth:
            max_depth = depth

        c = lf.get("cert")
        require(isinstance(c, dict), f"Leaf {nid} missing cert dict")
        pi_int = c.get("pi_int")
        require(isinstance(pi_int, list) and len(pi_int) == 34 and all(is_strict_int(x) for x in pi_int), f"Leaf {nid} invalid pi_int")
        v_row_int = c.get("v_row_int")
        require(is_strict_int(v_row_int) and v_row_int <= 0, f"Leaf {nid} illegal v_row_int={v_row_int} (must be <= 0)")
        exact_lb = c.get("exact_lb_scaled")
        min_rc = c.get("min_rc_scaled")
        require(is_strict_int(exact_lb) and is_strict_int(min_rc), f"Leaf {nid} non-integer lb/min_rc")

        ng_nbr = c.get("ng_nbr")
        require(isinstance(ng_nbr, list) and len(ng_nbr) == 34, f"Leaf {nid} invalid ng_nbr")
        for idx, mask in enumerate(ng_nbr):
            require(is_strict_int(mask) and 0 <= mask < (1 << 34), f"Leaf {nid} ng_nbr[{idx}] out of 34-bit range")

        sr_cuts = c.get("sr_cuts")
        require(isinstance(sr_cuts, list), f"Leaf {nid} missing sr_cuts list")
        seen_sr_sets: Set[Tuple[int, int, int]] = set()
        for cut_idx, cut in enumerate(sr_cuts):
            require(
                isinstance(cut, list) and len(cut) == 4 and all(is_strict_int(x) for x in cut),
                f"Leaf {nid} SR cut {cut_idx} malformed (must be 3-customer [i,j,k,mu]): {cut}",
            )
            i, j, k, mu = cut
            require(1 <= i <= 34 and 1 <= j <= 34 and 1 <= k <= 34, f"Leaf {nid} SR cut {cut_idx} customer out of 1..34: {(i,j,k)}")
            require(len({i, j, k}) == 3, f"Leaf {nid} SR cut {cut_idx} non-distinct customers: {(i,j,k)}")
            require(mu <= 0, f"Leaf {nid} SR cut {cut_idx} illegal positive dual mu={mu} (must be <= 0 for <= 1 cut)")
            key3 = tuple(sorted((i, j, k)))
            if key3 in seen_sr_sets:
                duplicate_sr_in_leaf += 1
            seen_sr_sets.add(key3)
            total_sr_cuts += 1

    require(seen_leaf_ids == set(leaf_paths.keys()), f"Missing leaves from leaves array: {set(leaf_paths.keys()) - seen_leaf_ids}")

    return {
        "total_tree_nodes": len(visited_ids),
        "internal_branches": branch_count,
        "leaves_count": len(leaf_paths),
        "max_depth": max_depth,
        "partition_measure": f"{leaf_measure.numerator}/{leaf_measure.denominator}",
        "total_sr_cuts": total_sr_cuts,
        "duplicate_sr_subsets_within_same_leaf": duplicate_sr_in_leaf,
        "incumbent_routes_match_sol_gz": True,
    }


def main() -> None:
    repo_root = Path(__file__).resolve().parents[3]
    mps_gz = repo_root / "outputs" / "wave13_20261213" / "miplib_open_closer" / "instances" / "neos-3695882-vesdre.mps.gz"
    closer_dir = repo_root / "outputs" / "wave17_20261214" / "miplib_closer_b"
    cert_gz = closer_dir / "certificates" / "neos-3695882-vesdre_opt518_5_bcp_cert.json.gz"
    sol_gz = closer_dir / "certificates" / "neos-3695882-vesdre_exact_518_5.sol.gz"

    mps = parse_raw_mps_exact(mps_gz)
    print(f"[1/4] Raw MPS parsed in {mps['parse_seconds']:.2f}s")
    print(f"      compressed_sha256   = {mps['compressed_sha256']}")
    print(f"      decompressed_sha256 = {mps['decompressed_sha256']}")

    model = verify_01_lattice_and_extract_vrptw(mps)
    print(f"[2/4] Exact 0.1-Lattice + TU + VRPTW Equivalence VERIFIED in {model['audit_seconds']:.2f}s")
    print(f"      TU breakdown: {model['tu_proof']}")

    primal = verify_primal_sol_exact(mps, sol_gz, Fraction(1037, 2))
    print(f"[3/4] Exact Zero-Violation Primal VERIFIED in {primal['verify_seconds']:.2f}s")
    print(f"      sol_sha256={primal['compressed_sha256']}, obj={primal['exact_obj_fraction']}, viols=0/0/0")

    cert_raw_bytes = cert_gz.read_bytes()
    cert_dec_bytes = gzip.decompress(cert_raw_bytes)
    cert = json.loads(cert_dec_bytes.decode("utf-8"))
    tree_res = verify_tree_and_sr_cuts(cert, model["vrptw"], primal["sol_vals"])
    print(f"[4/4] B&B Tree Partition & SR Cuts VERIFIED:")
    print(f"      cert_sha256={sha256_bytes(cert_raw_bytes)}, decomp_sha256={sha256_bytes(cert_dec_bytes)}")
    print(f"      {tree_res}")
    print("CORE_AUDIT_PASS")


if __name__ == "__main__":
    main()
