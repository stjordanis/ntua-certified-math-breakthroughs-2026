#!/usr/bin/env python3
"""Standalone ZERO-TRUST exact verifier for graph40-20-1rand (OPT = -15).
ZERO assert statements! Identical execution under python3 and python3 -O.
Independently parses ALL 99,067 rows & 31,243 cols of raw graph40-20-1rand.mps.gz in exact fractions.Fraction,
proves exact MPS-to-cut-packing reduction soundness, verifies exact 0-violation primal witness (-15),
reconstructs the K=16 CNF independently from raw MPS, and runs lrat-check-strict!
"""
import argparse
import gzip
import hashlib
import json
import os
import subprocess
import tempfile
import time
from collections import defaultdict, deque
from fractions import Fraction
from pathlib import Path

BASE_DIR = Path(__file__).resolve().parent.parent
DEFAULT_MPS = BASE_DIR / "instances" / "graph40-20-1rand.mps.gz"
DEFAULT_CERT = BASE_DIR / "certificates" / "graph40-20-1rand_opt_neg15_cert.json"
LRAT_CHECK = Path(os.environ.get("LRAT_CHECK_STRICT", "lrat-check-strict"))


def fail(msg: str):
    raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def parse_raw_mps_exact(mps_path: Path):
    raw_gz = mps_path.read_bytes()
    raw_decomp = gzip.decompress(raw_gz)
    gz_sha = sha256_bytes(raw_gz)
    decomp_sha = sha256_bytes(raw_decomp)

    frac_cache = {}
    def to_frac(tok: str) -> Fraction:
        v = frac_cache.get(tok)
        if v is None:
            v = Fraction(tok)
            frac_cache[tok] = v
        return v

    sec = None
    in_int = False
    rs, ro, co, seen, ints = {}, [], [], set(), set()
    rt = defaultdict(list)
    obj_row = None
    obj = {}
    rhs = {}
    lb = {}
    ub = {}

    for line in raw_decomp.decode("utf-8").splitlines():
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
            if len(p) < 2:
                fail(f"Malformed ROWS line: {line}")
            rs[p[1]] = p[0]
            ro.append(p[1])
            if p[0] == "N":
                if obj_row is None:
                    obj_row = p[1]
                else:
                    fail("Multiple objective rows found")
        elif sec == "COLUMNS":
            if len(p) >= 2 and p[1] == "'MARKER'":
                if "'INTORG'" in line:
                    in_int = True
                elif "'INTEND'" in line:
                    in_int = False
                continue
            c = p[0]
            if c not in seen:
                seen.add(c)
                co.append(c)
            if in_int:
                ints.add(c)
            i = 1
            while i + 1 < len(p):
                r, v = p[i], to_frac(p[i + 1])
                if r == obj_row:
                    obj[c] = obj.get(c, Fraction(0)) + v
                else:
                    rt[r].append((c, v))
                i += 2
        elif sec == "RHS":
            i = 1
            while i + 1 < len(p):
                rhs[p[i]] = to_frac(p[i + 1])
                i += 2
        elif sec == "BOUNDS":
            bt, c = p[0], p[2]
            v = to_frac(p[3]) if len(p) >= 4 else None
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
            elif bt == "LI":
                ints.add(c)
                lb[c] = v
            elif bt == "UI":
                ints.add(c)
                ub[c] = v
            else:
                fail(f"Unsupported bound type: {bt}")
        elif sec == "RANGES":
            fail("Unexpected RANGES section")

    # Apply standard MPS default bounds: 0 <= x <= +inf (or [0,1] if BV / int without explicit UP -> check!)
    for c in co:
        if c not in lb:
            lb[c] = Fraction(0)
        if c not in ub:
            ub[c] = Fraction(1) if c in ints else None

    return {
        "gz_size": len(raw_gz), "gz_sha256": gz_sha,
        "decomp_size": len(raw_decomp), "decomp_sha256": decomp_sha,
        "rs": rs, "ro": ro, "co": co, "ints": ints,
        "rt": rt, "obj_row": obj_row, "obj": obj,
        "rhs": rhs, "lb": lb, "ub": ub,
    }


def verify_mps_cut_packing_soundness(mps: dict):
    """Independently prove from all 99,067 raw MPS rows & 31,243 cols that raw MPS == edge-disjoint cut packing on G=(V,E)."""
    co = mps["co"]
    ints = mps["ints"]
    lb, ub = mps["lb"], mps["ub"]
    rs, ro, rt, rhs = mps["rs"], mps["ro"], mps["rt"], mps["rhs"]
    obj_row, obj = mps["obj_row"], mps["obj"]

    # 1. Every column is strictly binary [0, 1] integer
    for c in co:
        if c not in ints:
            fail(f"Non-integer variable {c}")
        if lb[c] != Fraction(0) or ub[c] != Fraction(1):
            fail(f"Non-binary bounds on {c}: [{lb[c]}, {ub[c]}]")

    # 2. Identify objective variables: must be exactly x#k with coeff -1, all others 0
    x_vars = {}
    for c in co:
        w = obj.get(c, Fraction(0))
        if w != Fraction(0):
            if w != Fraction(-1):
                fail(f"Unexpected objective coeff {w} on {c}")
            if not c.startswith("x#"):
                fail(f"Unexpected objective var name {c}")
            k = int(c.split("#")[1])
            x_vars[k] = c
    K_max = len(x_vars)
    if sorted(x_vars.keys()) != list(range(K_max)):
        fail(f"Objective cut indices not contiguous 0..{K_max-1}")

    # 3. Inspect all non-objective rows and classify every single row exhaustively!
    b_empty = {}      # k -> u#k#0
    b_used = {}       # k -> set of y#k#a#b
    m_once = {}       # (a, b) -> (set of k, slack_var)
    cut_rows = defaultdict(list)  # (k, a, b) -> list of (sense, rhs, dict(var->coeff))

    non_obj_rows = [r for r in ro if r != obj_row]
    for r in non_obj_rows:
        s = rs[r]
        rh = rhs.get(r, Fraction(0))
        terms = rt[r]
        tmap = {}
        for c, v in terms:
            tmap[c] = tmap.get(c, Fraction(0)) + v

        if r.startswith("b_empty_"):
            if s != "E" or rh != Fraction(0) or len(tmap) != 1:
                fail(f"Malformed b_empty row {r}")
            c, v = next(iter(tmap.items()))
            if v != Fraction(1) or not c.startswith("u#"):
                fail(f"Malformed b_empty term in {r}: {c}={v}")
            _, ks, vs = c.split("#")
            if int(vs) != 0:
                fail(f"b_empty does not fix vertex 0 in {r}")
            b_empty[int(ks)] = c

        elif r.startswith("b_used_"):
            if s != "L" or rh != Fraction(0):
                fail(f"Malformed b_used row {r}: sense={s}, rhs={rh}")
            pos = [c for c, v in tmap.items() if v == Fraction(1)]
            neg = [c for c, v in tmap.items() if v == Fraction(-1)]
            if len(pos) != 1 or len(pos) + len(neg) != len(tmap):
                fail(f"Malformed b_used coeffs in {r}")
            xc = pos[0]
            if not xc.startswith("x#"):
                fail(f"b_used pos var not x#k: {xc}")
            k = int(xc.split("#")[1])
            ys = set()
            for yc in neg:
                if not yc.startswith(f"y#{k}#"):
                    fail(f"b_used neg var mismatch in {r}: {yc}")
                ys.add(yc)
            b_used[k] = ys

        elif r.startswith("m_once_"):
            if s != "E" or rh != Fraction(1):
                fail(f"Malformed m_once row {r}: sense={s}, rhs={rh}")
            if not all(v == Fraction(1) for v in tmap.values()):
                fail(f"Non-unit coeff in m_once row {r}")
            slacks = [c for c in tmap if c.startswith("slack#")]
            ys = [c for c in tmap if c.startswith("y#")]
            if len(slacks) != 1 or len(ys) + 1 != len(tmap):
                fail(f"Malformed m_once vars in {r}")
            _, sa, sb = slacks[0].split("#")
            slot = (int(sa), int(sb))
            ks_seen = set()
            for yc in ys:
                _, ks, ya, yb = yc.split("#")
                if (int(ya), int(yb)) != slot:
                    fail(f"m_once edge mismatch in {r}: {yc} vs {slot}")
                ks_seen.add(int(ks))
            if ks_seen != set(range(K_max)):
                fail(f"m_once row {r} does not cover all k=0..{K_max-1}")
            if slot in m_once:
                fail(f"Duplicate m_once slot {slot}")
            m_once[slot] = slacks[0]

        elif r.startswith(("b_cuta_", "b_cutb_", "b_cutc_", "b_cutd_")):
            if len(tmap) != 3:
                fail(f"b_cut row {r} does not have 3 terms")
            ys = [c for c in tmap if c.startswith("y#")]
            us = [c for c in tmap if c.startswith("u#")]
            if len(ys) != 1 or len(us) != 2:
                fail(f"b_cut row {r} var types wrong")
            _, ks, ya, yb = ys[0].split("#")
            k, a, b = int(ks), int(ya), int(yb)
            expected_us = {f"u#{k}#{a}", f"u#{k}#{b}"}
            if set(us) != expected_us:
                fail(f"b_cut row {r} u-vars {us} != {expected_us}")
            cut_rows[(k, a, b)].append((s, rh, tmap))

        else:
            fail(f"Unrecognized row class: {r}")

    # 4. Verify completeness across all k in 0..K_max-1 and all edge slots
    if set(b_empty.keys()) != set(range(K_max)):
        fail("b_empty missing some cut k")
    if set(b_used.keys()) != set(range(K_max)):
        fail("b_used missing some cut k")
    edge_slots = sorted(m_once.keys())
    if len(edge_slots) != K_max:
        fail(f"Expected {K_max} edge slots, got {len(edge_slots)}")

    # Verify b_used[k] references exact y#k#a#b for all edge slots, and all 4 XOR inequalities hold!
    expected_y_for_k = lambda k: {f"y#{k}#{a}#{b}" for (a, b) in edge_slots}
    for k in range(K_max):
        if b_used[k] != expected_y_for_k(k):
            fail(f"b_used[{k}] does not match all edge slots")
        for (a, b) in edge_slots:
            rows4 = cut_rows.get((k, a, b), [])
            if len(rows4) != 4:
                fail(f"Missing XOR rows for ({k},{a},{b}): got {len(rows4)}")
            # Exhaustively check over all 8 binary triples (ua, ub, y) in {0,1}^3 that the 4 rows hold IFF y == (ua ^ ub)!
            yc = f"y#{k}#{a}#{b}"
            ua_c = f"u#{k}#{a}"
            ub_c = f"u#{k}#{b}"
            for ua_v in (0, 1):
                for ub_v in (0, 1):
                    for y_v in (0, 1):
                        ok = True
                        for s, rh, tmap in rows4:
                            lhs = tmap[yc] * y_v + tmap[ua_c] * ua_v + tmap[ub_c] * ub_v
                            if s == "G" and lhs < rh:
                                ok = False
                            elif s == "L" and lhs > rh:
                                ok = False
                            elif s == "E" and lhs != rh:
                                ok = False
                        want = (y_v == (ua_v ^ ub_v))
                        if ok != want:
                            fail(f"XOR equivalence failed for ({k},{a},{b}) at ({ua_v},{ub_v},{y_v}): ok={ok} want={want}")

    # 5. Extract unique undirected graph G=(V, E) and verify connectivity
    verts = set()
    undir_edges = set()
    for (a, b) in edge_slots:
        if a == b:
            fail(f"Self-loop ({a},{b}) found")
        verts.add(a)
        verts.add(b)
        undir_edges.add((min(a, b), max(a, b)))
    V = len(verts)
    if sorted(verts) != list(range(V)):
        fail(f"Vertex indices not 0..{V-1}")
    edges = sorted(undir_edges)
    adj = defaultdict(set)
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    # BFS connectivity check from vertex 0
    seen_v = {0}
    dq = deque([0])
    while dq:
        u = dq.popleft()
        for w in adj[u]:
            if w not in seen_v:
                seen_v.add(w)
                dq.append(w)
    if len(seen_v) != V:
        fail(f"Graph G is not connected: reached {len(seen_v)}/{V}")

    return V, edges, edge_slots, len(non_obj_rows)


def verify_primal_exact(mps: dict, sol_gz_path: Path, expected_obj: Fraction):
    sol = {c: Fraction(0) for c in mps["co"]}
    co_set = set(mps["co"])
    with gzip.open(sol_gz_path, "rt", encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if not s or s.startswith("=obj=") or s.startswith("#"):
                continue
            parts = s.split()
            if len(parts) < 2:
                fail(f"Malformed sol line: {s}")
            cname, val_s = parts[0], parts[1]
            if cname not in co_set:
                fail(f"Unknown variable in .sol.gz: {cname}")
            sol[cname] = Fraction(val_s)

    # Check bounds and exact integrality
    for c in mps["co"]:
        v = sol[c]
        if c in mps["ints"] and v.denominator != 1:
            fail(f"Integrality violation on {c}: {v}")
        if mps["lb"][c] is not None and v < mps["lb"][c]:
            fail(f"Lower bound violation on {c}: {v} < {mps['lb'][c]}")
        if mps["ub"][c] is not None and v > mps["ub"][c]:
            fail(f"Upper bound violation on {c}: {v} > {mps['ub'][c]}")

    # Check ALL raw MPS rows with exact zero tolerance
    obj_row = mps["obj_row"]
    rows_checked = 0
    for r in mps["ro"]:
        if r == obj_row:
            continue
        rows_checked += 1
        lhs = sum(coeff * sol[c] for c, coeff in mps["rt"][r])
        rh = mps["rhs"].get(r, Fraction(0))
        s = mps["rs"][r]
        if s == "E" and lhs != rh:
            fail(f"Row {r} equality violation: {lhs} != {rh}")
        elif s == "L" and lhs > rh:
            fail(f"Row {r} <= violation: {lhs} > {rh}")
        elif s == "G" and lhs < rh:
            fail(f"Row {r} >= violation: {lhs} < {rh}")

    exact_obj = sum(coeff * sol[c] for c, coeff in mps["obj"].items())
    if exact_obj != expected_obj:
        fail(f"Exact primal objective {exact_obj} != expected {expected_obj}")
    return exact_obj, rows_checked


def reconstruct_k16_cnf(V: int, edges: list, K: int, order: list) -> bytes:
    if not isinstance(order, list) or len(order) != V or order[0] != 0 or sorted(order) != list(range(V)):
        fail(f"Invalid vertex_order: must be permutation of 0..{V-1} with order[0]==0")
    E = len(edges)
    nxt_var = 1
    u_var = [[0] * V for _ in range(K)]
    for k in range(K):
        for v in range(V):
            u_var[k][v] = nxt_var
            nxt_var += 1
    y_var = [[0] * E for _ in range(K)]
    for k in range(K):
        for e in range(E):
            y_var[k][e] = nxt_var
            nxt_var += 1

    clauses = []
    for k in range(K):
        clauses.append([-u_var[k][0]])
    for k in range(K):
        clauses.append([u_var[k][v] for v in range(1, V)])
    for k in range(K):
        for ei, (a, b) in enumerate(edges):
            yk, ua, ub = y_var[k][ei], u_var[k][a], u_var[k][b]
            clauses.append([-yk, ua, ub])
            clauses.append([-yk, -ua, -ub])
            clauses.append([yk, -ua, ub])
            clauses.append([yk, ua, -ub])
    for ei in range(E):
        for k1 in range(K):
            y1 = y_var[k1][ei]
            for k2 in range(k1 + 1, K):
                clauses.append([-y1, -y_var[k2][ei]])
    seq = order[1:]
    for k in range(K - 1):
        prev_p = None
        for t, v in enumerate(seq):
            a, b = u_var[k][v], u_var[k + 1][v]
            if prev_p is None:
                clauses.append([a, -b])
                cur_p = nxt_var
                nxt_var += 1
                clauses.append([-a, -b, cur_p])
                clauses.append([a, b, cur_p])
            else:
                clauses.append([-prev_p, a, -b])
                if t == len(seq) - 1:
                    clauses.append([-prev_p, -a, -b])
                    clauses.append([-prev_p, a, b])
                else:
                    cur_p = nxt_var
                    nxt_var += 1
                    clauses.append([-prev_p, -a, -b, cur_p])
                    clauses.append([-prev_p, a, b, cur_p])
            prev_p = cur_p

    out = [f"p cnf {nxt_var - 1} {len(clauses)}\n"]
    for cl in clauses:
        out.append(" ".join(map(str, cl)) + " 0\n")
    return "".join(out).encode("utf-8")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mps", type=Path, default=DEFAULT_MPS)
    ap.add_argument("--cert", type=Path, default=DEFAULT_CERT)
    ap.add_argument("--cert-dir", type=Path, default=None)
    args = ap.parse_args()

    t0 = time.time()
    cert = json.loads(args.cert.read_text(encoding="utf-8"))
    cert_dir = args.cert_dir if args.cert_dir is not None else args.cert.parent

    # 1. Exact raw MPS parse & SHA-256 check
    mps = parse_raw_mps_exact(args.mps)
    if mps["gz_sha256"] != cert.get("raw_mps_gz_sha256"):
        fail(f"Raw MPS .gz SHA-256 mismatch: {mps['gz_sha256']} != {cert.get('raw_mps_gz_sha256')}")
    if mps["decomp_sha256"] != cert.get("raw_mps_decomp_sha256"):
        fail(f"Raw MPS decompressed SHA-256 mismatch")

    # 2. Exact raw MPS -> edge-disjoint cut packing soundness check
    V, edges, edge_slots, nrows = verify_mps_cut_packing_soundness(mps)
    t_sound = time.time() - t0
    if V != cert.get("graph_vertices") or len(edges) != cert.get("graph_unique_edges"):
        fail(f"Graph dimensions mismatch: ({V},{len(edges)}) vs cert")

    # 3. Exact primal witness verification
    t1 = time.time()
    opt_int = cert.get("opt_exact_integer")
    refuted_k = cert.get("refuted_target_cuts")
    if not isinstance(opt_int, int) or not isinstance(refuted_k, int):
        fail("opt_exact_integer and refuted_target_cuts must be integers")
    if refuted_k != -opt_int + 1:
        fail(f"Gap not closed: opt={opt_int}, refuted_k={refuted_k} (need {-opt_int + 1})")

    sol_path = cert_dir / cert["primal_sol_gz"]
    sol_sha = sha256_bytes(sol_path.read_bytes())
    if sol_sha != cert.get("primal_sol_gz_sha256"):
        fail(f"Primal .sol.gz SHA-256 mismatch")
    exact_obj, rows_checked = verify_primal_exact(mps, sol_path, Fraction(opt_int, 1))
    t_primal = time.time() - t1

    # 4. Independent CNF reconstruction from raw MPS + LRAT strict proof verification
    t2 = time.time()
    recon_cnf = reconstruct_k16_cnf(V, edges, refuted_k, cert.get("vertex_order"))
    cnf_path = cert_dir / cert["dual_cnf_gz"]
    lrat_path = cert_dir / cert["dual_lrat_gz"]
    if sha256_bytes(cnf_path.read_bytes()) != cert.get("dual_cnf_gz_sha256"):
        fail("CNF .gz SHA-256 mismatch")
    if sha256_bytes(lrat_path.read_bytes()) != cert.get("dual_lrat_gz_sha256"):
        fail("LRAT .gz SHA-256 mismatch")

    archived_cnf = gzip.decompress(cnf_path.read_bytes())
    if archived_cnf != recon_cnf:
        fail("Archived CNF does NOT match independently reconstructed raw-MPS CNF!")
    if sha256_bytes(recon_cnf) != cert.get("dual_cnf_raw_sha256"):
        fail("Reconstructed CNF raw SHA-256 mismatch")

    lrat_bytes = gzip.decompress(lrat_path.read_bytes())
    if sha256_bytes(lrat_bytes) != cert.get("dual_lrat_raw_sha256"):
        fail("LRAT raw SHA-256 mismatch")

    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        cf = tdp / "check.cnf"
        lf = tdp / "check.lrat"
        cf.write_bytes(recon_cnf)
        lf.write_bytes(lrat_bytes)
        proc = subprocess.run([str(LRAT_CHECK), str(cf), str(lf)], capture_output=True, text=True)
        if proc.returncode != 0 or "c VERIFIED" not in proc.stdout:
            fail(f"lrat-check-strict REJECTED CaDiCaL proof: rc={proc.returncode} out={proc.stdout.strip()} err={proc.stderr.strip()}")
        # Also verify canonical JordanSolver CertSAT LRAT proof if present in cert
        js_verified = False
        if "jordansolver_lrat_gz" in cert:
            jlp = cert_dir / cert["jordansolver_lrat_gz"]
            if sha256_bytes(jlp.read_bytes()) != cert.get("jordansolver_lrat_gz_sha256"):
                fail("JordanSolver LRAT .gz SHA-256 mismatch")
            jl_raw = gzip.decompress(jlp.read_bytes())
            if sha256_bytes(jl_raw) != cert.get("jordansolver_lrat_raw_sha256"):
                fail("JordanSolver LRAT raw SHA-256 mismatch")
            jlf = tdp / "check_js.lrat"
            jlf.write_bytes(jl_raw)
            proc_j = subprocess.run([str(LRAT_CHECK), str(cf), str(jlf)], capture_output=True, text=True)
            if proc_j.returncode != 0 or "c VERIFIED" not in proc_j.stdout:
                fail(f"lrat-check-strict REJECTED JordanSolver proof: rc={proc_j.returncode} out={proc_j.stdout.strip()} err={proc_j.stderr.strip()}")
            js_verified = True
    t_lrat = time.time() - t2

    print(
        f"PASSED_ZERO_TRUST_EXACT_GLOBAL_OPTIMALITY "
        f"(instance=graph40-20-1rand, OPT_EXACT={exact_obj}, "
        f"rows_checked={rows_checked}, row_viols=0, lrat_cadical=VERIFIED, lrat_jordansolver={js_verified}, "
        f"soundness={t_sound:.2f}s, primal={t_primal:.2f}s, dual_lrat={t_lrat:.2f}s, total={time.time()-t0:.2f}s)"
    )


if __name__ == "__main__":
    main()
