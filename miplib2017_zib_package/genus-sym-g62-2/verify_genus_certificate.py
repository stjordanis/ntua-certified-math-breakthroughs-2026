#!/usr/bin/env python3
"""ZERO-TRUST STANDALONE EXACT-INTEGER CERTIFICATE VERIFIER FOR MIPLIB 2017 GENUS INSTANCES.

Reads ONLY:
  1. The unmodified raw MIPLIB 2017 .mps.gz file (independently parsed in exact Fraction arithmetic);
  2. The certificate bundle JSON (split vertex, subtrees, branch partitions, integer leaf multipliers).

Zero trust in HiGHS, zero floating-point arithmetic, zero assert statements (safe under python -O).
Proves from first principles directly from the raw MPS rows that NO feasible solution has objective <= -F_target
(hence by Euler parity row, every feasible solution satisfies obj >= -(F_target - 2)).
"""
from collections import defaultdict
from fractions import Fraction
import gzip
import hashlib
import itertools
import json
from pathlib import Path
import re
import sys
import time


def die(msg: str) -> None:
    raise SystemExit(f"VERIFICATION_FAILED: {msg}")


def require(cond: bool, msg: str) -> None:
    if not cond:
        die(msg)


def parse_and_verify_raw_mps(mps_path: Path):
    """Independently parse raw .mps.gz in exact Fraction arithmetic and prove the MPS -> Rotation System theorem."""
    mps_bytes = mps_path.read_bytes()
    mps_sha = hashlib.sha256(mps_bytes).hexdigest()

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

    with gzip.open(mps_path, "rt", encoding="utf-8") as f:
        for raw in f:
            line = raw.rstrip("\r\n")
            if not line.strip() or line[0] == "*":
                continue
            if not line[0].isspace():
                sec = line.split()[0]
                if sec == "ENDATA":
                    break
                require(sec in {"NAME", "ROWS", "COLUMNS", "RHS", "BOUNDS"}, f"Unsupported section {sec}")
                continue
            t = line.split()
            if sec == "ROWS":
                require(t[0] in ("N", "E", "L", "G") and t[1] not in rs, f"Bad ROW {t}")
                rs[t[1]] = t[0]
            elif sec == "COLUMNS":
                if len(t) >= 3 and t[1] == "'MARKER'":
                    m = t[2].strip("'")
                    require(m in ("INTORG", "INTEND"), f"Unknown marker {m}")
                    in_int = (m == "INTORG")
                    continue
                c = t[0]
                if c not in seen:
                    seen.add(c)
                    cols.append(c)
                if in_int:
                    ints.add(c)
                for i in range(1, len(t), 2):
                    r, v = t[i], Fraction(t[i + 1])
                    if rs.get(r) == "N":
                        obj[c] = obj.get(c, Fraction(0)) + v
                    else:
                        rt[r][c] = rt[r].get(c, Fraction(0)) + v
            elif sec == "RHS":
                for i in range(1, len(t), 2):
                    rhs[t[i]] = Fraction(t[i + 1])
            elif sec == "BOUNDS":
                bt, c = t[0], t[2]
                if bt == "BV":
                    ints.add(c); lb[c] = Fraction(0); ub[c] = Fraction(1)
                elif bt == "UP":
                    ub[c] = Fraction(t[3])
                elif bt == "LO":
                    lb[c] = Fraction(t[3])
                elif bt == "FX":
                    lb[c] = ub[c] = Fraction(t[3])
                elif bt == "UI":
                    ints.add(c); ub[c] = Fraction(t[3])
                elif bt == "LI":
                    ints.add(c); lb[c] = Fraction(t[3])
                else:
                    die(f"Unsupported bound {t}")

    # Default MPS bounds
    eff_lb, eff_ub = {}, {}
    for c in cols:
        eff_lb[c] = lb.get(c, Fraction(0))
        eff_ub[c] = ub.get(c, Fraction(1) if c in ints else None)

    # Extract graph darts from c0_u_v
    c_pat = re.compile(r"^c(\d+)_(\d+)_(\d+)$")
    darts_by_f = defaultdict(set)
    for c in cols:
        m = c_pat.match(c)
        if m:
            require(c in ints and eff_lb[c] == 0 and eff_ub[c] == 1, f"Non-binary c col {c}")
            f_id, u, v = int(m.group(1)), int(m.group(2)), int(m.group(3))
            darts_by_f[f_id].add((u, v))
    Fmax = len(darts_by_f)
    require(Fmax > 0 and sorted(darts_by_f.keys()) == list(range(Fmax)), "Face slot ids not 0..Fmax-1")
    darts = sorted(darts_by_f[0])
    for f_id in range(Fmax):
        require(sorted(darts_by_f[f_id]) == darts, f"Face {f_id} dart set mismatch")

    verts = sorted({u for u, v in darts} | {v for u, v in darts})
    adj = {v: sorted({w for u, w in darts if u == v}) for v in verts}
    for u, v in darts:
        require(u != v and (v, u) in darts_by_f[0], f"Graph not simple undirected at {(u, v)}")
    for v in verts:
        require(len(adj[v]) >= 3, f"Vertex {v} has degree < 3")

    # Verify objective is -sum_{f=0}^{Fmax-1} x_f (any extra nonzero obj col must be fixed to 0!)
    x_face_cols = {f"x{f}" for f in range(Fmax)}
    for c in x_face_cols:
        require(c in ints and eff_lb[c] == 0 and eff_ub[c] == 1, f"x col {c} not binary")
        require(obj.get(c, Fraction(0)) == Fraction(-1), f"Obj coeff of {c} != -1")
    for c, v in obj.items():
        if v != 0 and c not in x_face_cols:
            require(eff_lb[c] == 0 and eff_ub[c] == 0, f"Unfixed extra obj col {c}: coeff={v}, bnds=({eff_lb[c]},{eff_ub[c]})")

    # Verify p variables
    deg3_p = {}
    deg4_p = defaultdict(set)
    for c in cols:
        if c.startswith("p"):
            require(c in ints and eff_lb[c] == 0 and eff_ub[c] == 1, f"Non-binary p col {c}")
            toks = [int(x) for x in c[1:].split("_")]
            if len(toks) == 4:
                v, a, b, d3 = toks
                require(len(adj[v]) == 3 and {a, b, d3} == set(adj[v]), f"Bad deg3 p {c}")
                deg3_p[v] = (c, a, b, d3)
            elif len(toks) == 3:
                v, u, w = toks
                require(len(adj[v]) >= 4 and u in adj[v] and w in adj[v] and u != w, f"Bad deg4 p {c}")
                deg4_p[v].add((u, w))
            else:
                die(f"Unexpected p col {c}")
    for v in verts:
        d = len(adj[v])
        if d == 3:
            require(v in deg3_p, f"Missing deg3 p for vertex {v}")
        else:
            require(len(deg4_p[v]) == d * (d - 1), f"Incomplete deg>=4 p vars for vertex {v}")

    # Verify exact row semantics
    dart_eq_ok = set()
    face_act_ok = set()
    linked_deg4_up = defaultdict(set)
    linked_deg4_dn = defaultdict(set)
    linked_deg3_p1 = defaultdict(set)
    linked_deg3_p0 = defaultdict(set)
    out_deg_p = set()
    in_deg_p = set()
    subtour_cuts = defaultdict(set)
    parity_row_ok = False

    for r, terms in rt.items():
        s = rs[r]
        rh = rhs.get(r, Fraction(0))
        keys = list(terms.keys())
        # 1) Dart partition: sum_{f=0}^{Fmax-1} c_{f,u,v} == 1
        if s == "E" and rh == 1 and len(terms) == Fmax and all(v == 1 and c_pat.match(k) for k, v in terms.items()):
            uvs = {(int(c_pat.match(k).group(2)), int(c_pat.match(k).group(3))) for k in keys}
            fs = {int(c_pat.match(k).group(1)) for k in keys}
            if len(uvs) == 1 and fs == set(range(Fmax)):
                dart_eq_ok.add(next(iter(uvs)))
                continue
        # 2) Face activation: x_f - alpha * sum_{u,v} c_{f,u,v} <= 0 with 0 < alpha <= 1/3 (so x_f=1 => sum c >= 3)
        if s == "L" and rh == 0 and len(terms) == len(darts) + 1:
            xs = [k for k in keys if k in x_face_cols]
            if len(xs) == 1 and terms[xs[0]] == 1:
                f_id = int(xs[0][1:])
                cs = [k for k in keys if k != xs[0]]
                if all(k.startswith(f"c{f_id}_") and Fraction(-1, 3) <= terms[k] < 0 for k in cs):
                    face_act_ok.add(f_id)
                    continue
        # 3) Parity row: sum_{f=0}^{Fmax-1} x_f - 2 * x_par == 0 with x_par integer!
        if s == "E" and rh == 0 and len(terms) == Fmax + 1:
            if all(terms.get(f"x{f}") == 1 for f in range(Fmax)):
                rem = [k for k in keys if k not in x_face_cols]
                if len(rem) == 1 and terms[rem[0]] == -2 and rem[0] in ints:
                    parity_row_ok = True
                    continue
        # 4) 3-term c-c-p corner linking
        if len(terms) == 3:
            ps = [k for k in keys if k.startswith("p")]
            cs = [k for k in keys if c_pat.match(k)]
            if len(ps) == 1 and len(cs) == 2:
                pk = ps[0]
                ptoks = [int(x) for x in pk[1:].split("_")]
                m1, m2 = c_pat.match(cs[0]), c_pat.match(cs[1])
                f1, u1, v1 = int(m1.group(1)), int(m1.group(2)), int(m1.group(3))
                f2, u2, v2 = int(m2.group(1)), int(m2.group(2)), int(m2.group(3))
                if f1 != f2:
                    continue
                if s == "G":
                    a1, a2, ap, b = -terms[cs[0]], -terms[cs[1]], -terms[pk], -rh
                elif s == "L":
                    a1, a2, ap, b = terms[cs[0]], terms[cs[1]], terms[pk], rh
                else:
                    continue
                if {a1, a2} != {1, -1}:
                    continue
                pos_c = (u1, v1) if a1 == 1 else (u2, v2)
                neg_c = (u2, v2) if a1 == 1 else (u1, v1)
                if len(ptoks) == 3 and ap == 1 and b == 1:
                    vp, up, wp = ptoks
                    if pos_c == (up, vp) and neg_c == (vp, wp):
                        linked_deg4_up[(vp, up, wp)].add(f1)
                    elif pos_c == (vp, wp) and neg_c == (up, vp):
                        linked_deg4_dn[(vp, up, wp)].add(f1)
                    elif pos_c == (vp, up) and neg_c == (wp, vp):
                        linked_deg4_up[(vp, wp, up)].add(f1)
                    elif pos_c == (wp, vp) and neg_c == (vp, up):
                        linked_deg4_dn[(vp, wp, up)].add(f1)
                elif len(ptoks) == 4:
                    vp = ptoks[0]
                    if ap == 1 and b == 1:
                        linked_deg3_p1[(vp, pos_c, neg_c)].add(f1)
                    elif ap == -1 and b == 0:
                        linked_deg3_p0[(vp, pos_c, neg_c)].add(f1)
                continue
        # 5) Pure p rows: out-deg == 1, in-deg == 1, subtour elimination >= 1
        if all(k.startswith("p") for k in keys) and all(v == 1 for v in terms.values()):
            toks_list = [[int(x) for x in k[1:].split("_")] for k in keys]
            if all(len(tk) == 3 for tk in toks_list) and len({tk[0] for tk in toks_list}) == 1:
                vv = toks_list[0][0]
                if s == "E" and rh == 1:
                    us = {tk[1] for tk in toks_list}
                    ws = {tk[2] for tk in toks_list}
                    if len(us) == 1 and ws == set(adj[vv]) - us:
                        out_deg_p.add((vv, next(iter(us))))
                    elif len(ws) == 1 and us == set(adj[vv]) - ws:
                        in_deg_p.add((vv, next(iter(ws))))
                elif s == "G" and rh == 1:
                    S = frozenset(tk[1] for tk in toks_list)
                    T = frozenset(tk[2] for tk in toks_list)
                    if S.isdisjoint(T) and (S | T) == set(adj[vv]) and len(toks_list) == len(S) * len(T):
                        subtour_cuts[vv].add(S)

    require(len(dart_eq_ok) == len(darts), f"Dart partition incomplete: {len(dart_eq_ok)}/{len(darts)}")
    require(len(face_act_ok) == Fmax, f"Face activation incomplete: {len(face_act_ok)}/{Fmax}")
    require(parity_row_ok, "Euler parity row (sum x_f = 2*int) not verified")

    # Verify EVERY deg>=4 vertex enforces a single cyclic permutation AND links BOTH directions of every corner across ALL Fmax slots!
    for v in verts:
        d = len(adj[v])
        if d >= 4:
            for u in adj[v]:
                require((v, u) in out_deg_p and (v, u) in in_deg_p, f"Missing in/out deg row at v={v}, u={u}")
                for w in adj[v]:
                    if u == w:
                        continue
                    require(len(linked_deg4_up[(v, u, w)]) == Fmax and len(linked_deg4_dn[(v, u, w)]) == Fmax,
                            f"Incomplete deg>=4 corner linking at {(v, u, w)}")
            mid_cuts = sum(1 for S in subtour_cuts[v] if 2 <= len(S) <= d - 2)
            require(mid_cuts == (1 << d) - 2 - 2 * d, f"Incomplete subtour cuts at v={v}: {mid_cuts}")
        else:
            # Verify deg-3 vertex links both cyclic orientations (a->b->c->a for one value of p, a->c->b->a for the other)!
            _, a, b, c3 = deg3_p[v]
            # Check orientation 1: (a,v)==(v,b), (b,v)==(v,c3), (c3,v)==(v,a) (or reversed)
            ori_fwd = [((a, v), (v, b)), ((b, v), (v, c3)), ((c3, v), (v, a))]
            ori_rev = [((b, v), (v, a)), ((c3, v), (v, b)), ((a, v), (v, c3))]
            def check_ori(tbl, pairs):
                return all(len(tbl[(v, d1, d2)]) == Fmax and len(tbl[(v, d2, d1)]) == Fmax for d1, d2 in pairs)
            ok_10 = check_ori(linked_deg3_p1, ori_fwd) and check_ori(linked_deg3_p0, ori_rev)
            ok_01 = check_ori(linked_deg3_p0, ori_fwd) and check_ori(linked_deg3_p1, ori_rev)
            # Also check if MPS uses reversed dart-arrival direction (v,u)->(w,v), i.e., swapping (u,v)<->(v,u)
            ori_fwd_r = [((v, a), (b, v)), ((v, b), (c3, v)), ((v, c3), (a, v))]
            ori_rev_r = [((v, b), (a, v)), ((v, c3), (b, v)), ((v, a), (c3, v))]
            ok_10_r = check_ori(linked_deg3_p1, ori_fwd_r) and check_ori(linked_deg3_p0, ori_rev_r)
            ok_01_r = check_ori(linked_deg3_p0, ori_fwd_r) and check_ori(linked_deg3_p1, ori_rev_r)
            require(ok_10 or ok_01 or ok_10_r or ok_01_r, f"Incomplete deg-3 rotation linking at v={v}")

    return mps_sha, verts, adj, len(darts), Fmax


def enumerate_walks_independent(verts, adj, max_len):
    """Independent exhaustive DFS enumeration of all rotation-valid closed face walks of length 3..max_len."""
    adj_set = {v: set(adj[v]) for v in verts}
    walks = []

    def valid_walk(seq):
        L = len(seq)
        trans = defaultdict(dict)
        used_out = defaultdict(set)
        for i in range(L):
            u, v, w = seq[(i - 1) % L], seq[i], seq[(i + 1) % L]
            if u == w or u in trans[v] or w in used_out[v]:
                return False
            trans[v][u] = w
            used_out[v].add(w)
        for v, mp in trans.items():
            deg = len(adj[v])
            if len(mp) < 2:
                continue
            vis = set()
            for st in mp:
                if st in vis:
                    continue
                cur = st
                cnt = 0
                while cur in mp and cur not in vis:
                    vis.add(cur)
                    cur = mp[cur]
                    cnt += 1
                    if cur == st:
                        if cnt < deg:
                            return False
                        break
        return True

    for v0 in verts:
        for v1 in adj[v0]:
            sd = (v0, v1)
            used = {sd}
            seq = [v0, v1]

            def dfs():
                cur, prev = seq[-1], seq[-2]
                L = len(seq)
                if L >= 3 and v0 in adj_set[cur] and v0 != prev and cur != v1:
                    cd = (cur, v0)
                    if cd > sd and cd not in used and valid_walk(seq):
                        walks.append(tuple(seq))
                if L == max_len:
                    return
                for nxt in adj[cur]:
                    if nxt == prev:
                        continue
                    d = (cur, nxt)
                    if d <= sd or d in used:
                        continue
                    used.add(d)
                    seq.append(nxt)
                    dfs()
                    seq.pop()
                    used.remove(d)

            dfs()
    return walks


def verify_certificate_bundle(mps_path: Path, cert_bundle_path: Path):
    t0 = time.time()
    mps_sha, verts, adj, D, Fmax = parse_and_verify_raw_mps(mps_path)
    print(f"[1/4] RAW MPS SOUNDNESS VERIFIED: {mps_path.name} (sha256={mps_sha[:16]}...)")
    print(f"      |V|={len(verts)}, |D|={D}, Fmax={Fmax}, Euler parity=EVEN, 100% rotation bijection proved!")

    cert_bytes = cert_bundle_path.read_bytes()
    cert_sha = hashlib.sha256(cert_bytes).hexdigest()
    if cert_bytes[:2] == b"\x1f\x8b":
        cert_bytes = gzip.decompress(cert_bytes)
    bundle = json.loads(cert_bytes.decode("utf-8"))

    L = bundle["L"]
    f_target = bundle["f_target"]
    sym_v0 = bundle["sym_v0"]
    split_v = bundle["split_v"]
    subtrees = bundle["subtrees"]

    require(isinstance(L, int) and L >= 3, f"Bad L={L}")
    require(isinstance(f_target, int) and f_target % 2 == 0, f"f_target must be even integer, got {f_target}")
    needed_bonus = (L + 1) * f_target - D
    require(bundle["needed_bonus"] == needed_bonus, f"needed_bonus mismatch: {bundle['needed_bonus']} vs {needed_bonus}")
    require(sym_v0 in adj and len(adj[sym_v0]) == 3, f"Invalid orientation-reversal break vertex sym_v0={sym_v0}")

    # Independently enumerate ALL valid short face walks W_L
    walks = enumerate_walks_independent(verts, adj, L)
    walk_wts = [(L + 1) - len(w) for w in walks]

    corner_list = []
    corner_id = {}
    walk_corners = []
    for w in walks:
        lw = len(w)
        cs = []
        for i in range(lw):
            cor = (w[i], w[(i - 1) % lw], w[(i + 1) % lw])
            if cor not in corner_id:
                corner_id[cor] = len(corner_list)
                corner_list.append(cor)
            cs.append(corner_id[cor])
        walk_corners.append(tuple(cs))
    n_corners = len(corner_list)
    print(f"[2/4] INDEPENDENT WALK CATALOGUE W_{L}: {len(walks)} walks, {n_corners} corners, needed_bonus={needed_bonus}")

    # Build vertex cyclic permutations & perm_corners
    rot_perms = {}
    perm_corners = {}
    for v in verts:
        nbrs = adj[v]
        d = len(nbrs)
        perms = []
        for k, tail in enumerate(itertools.permutations(nbrs[1:])):
            cyc = (nbrs[0],) + tail
            perms.append(cyc)
            pc = []
            for i in range(d):
                cid = corner_id.get((v, cyc[i], cyc[(i + 1) % d]))
                if cid is not None:
                    pc.append(cid)
            perm_corners[(v, k)] = tuple(pc)
        rot_perms[v] = perms

    # Verify subtrees form 100% exhaustive partition of split_v!
    require(split_v in adj and split_v != sym_v0, f"Bad split_v={split_v}")
    n_split = len(rot_perms[split_v])
    require(len(subtrees) == n_split, f"Expected {n_split} subtrees for split_v={split_v}, got {len(subtrees)}")
    seen_ks = set()
    total_nodes = 0
    total_leaves = 0
    worst_margin = None

    for st in subtrees:
        require(st["L"] == L and st["f_target"] == f_target and st["needed_bonus"] == needed_bonus, "Subtree metadata mismatch")
        require(st["sym_v0"] == sym_v0, "Subtree sym_v0 mismatch")
        fixes = st["fixes"]
        require(len(fixes) == 1 and fixes[0][0] == split_v, f"Unexpected subtree fixes {fixes}")
        k_fix = fixes[0][1]
        require(isinstance(k_fix, int) and 0 <= k_fix < n_split and k_fix not in seen_ks, f"Duplicate/bad k_fix={k_fix}")
        seen_ks.add(k_fix)

        nodes = st["nodes"]
        require(isinstance(nodes, list) and len(nodes) > 0, f"Empty nodes in subtree k={k_fix}")

        # Initial allowed domains for this subtree
        allowed = {v: set(range(len(rot_perms[v]))) for v in verts}
        allowed[sym_v0] = {0}       # Global orientation reversal symmetry break (exact bijection!)
        allowed[split_v] = {k_fix}  # Partition branch on split_v

        visited = set()

        def check_node(idx: int):
            nonlocal total_nodes, total_leaves, worst_margin
            require(isinstance(idx, int) and 0 <= idx < len(nodes) and idx not in visited, f"Bad/cyclic node idx {idx}")
            visited.add(idx)
            total_nodes += 1
            nd = nodes[idx]
            nt = nd.get("t")
            if nt == "L":
                total_leaves += 1
                q = nd.get("q")
                nz_beta = nd.get("b")
                require(isinstance(q, int) and q > 0, f"Bad scale q={q}")
                require(isinstance(nz_beta, list), "Bad beta list")
                beta = [0] * n_corners
                seen_cids = set()
                for pair in nz_beta:
                    require(isinstance(pair, list) and len(pair) == 2, "Bad beta pair")
                    cid, bval = pair
                    require(isinstance(cid, int) and 0 <= cid < n_corners and cid not in seen_cids, f"Bad/dup cid={cid}")
                    require(isinstance(bval, int) and bval >= 0, f"Negative/non-int beta={bval}")
                    seen_cids.add(cid)
                    beta[cid] = bval

                # EXACT PURE-INTEGER UPPER BOUND RECOMPUTATION!
                surplus = 0
                for wi in range(len(walks)):
                    s = q * walk_wts[wi]
                    for cid in walk_corners[wi]:
                        s -= beta[cid]
                    if s > 0:
                        surplus += s

                v_sum = 0
                for v in verts:
                    best_vk = 0
                    for k in allowed[v]:
                        val = 0
                        for cid in perm_corners[(v, k)]:
                            val += beta[cid]
                        if val > best_vk:
                            best_vk = val
                    v_sum += best_vk

                ub_exact = surplus + v_sum
                target_scaled = q * needed_bonus
                require(ub_exact < target_scaled,
                        f"LEAF DUAL CHECK FAILED at subtree k={k_fix} node={idx}: ub_exact={ub_exact} >= {target_scaled}!")
                margin = (target_scaled - ub_exact) / q
                if worst_margin is None or margin < worst_margin:
                    worst_margin = margin
            elif nt == "B":
                v = nd["v"]
                in_r = nd["in"]
                out_r = nd["out"]
                c1 = nd["c1"]
                c0 = nd["c0"]
                require(v in allowed, f"Bad branch vertex {v}")
                require(isinstance(in_r, list) and isinstance(out_r, list) and len(in_r) > 0 and len(out_r) > 0, "Empty branch child")
                s_in = set(in_r)
                s_out = set(out_r)
                require(len(s_in) == len(in_r) and len(s_out) == len(out_r), "Duplicate perm in branch")
                require(s_in.isdisjoint(s_out), "Overlapping branch children")
                require((s_in | s_out) == allowed[v], f"Branch does not partition allowed[{v}]: got {len(s_in|s_out)} vs {len(allowed[v])}")
                saved = allowed[v]
                allowed[v] = s_in
                check_node(c1)
                allowed[v] = s_out
                check_node(c0)
                allowed[v] = saved
            else:
                die(f"Unknown node type {nt}")

        check_node(0)

    require(len(seen_ks) == n_split, "Not all subtrees verified")
    dt = time.time() - t0
    print(f"[3/4] ALL {n_split}/{n_split} SUBTREES EXHAUSTIVELY VERIFIED IN PURE EXACT INTEGER ARITHMETIC!")
    print(f"      Total B&B nodes={total_nodes}, exact-integer leaves={total_leaves}, worst strict margin={worst_margin:.6f} below {needed_bonus}")
    print(f"[4/4] VERDICT: CERTIFIED_DUAL_PROVED  F(pi) <= {f_target - 2}  (MPS obj >= -{f_target - 2})!")
    print(f"      mps_sha256  = {mps_sha}")
    print(f"      cert_sha256 = {cert_sha}")
    print(f"      verify_time = {dt:.2f}s")


if __name__ == "__main__":
    if len(sys.argv) != 3:
        die("usage: verify_genus_certificate.py raw_model.mps.gz cert_bundle.json")
    verify_certificate_bundle(Path(sys.argv[1]), Path(sys.argv[2]))
