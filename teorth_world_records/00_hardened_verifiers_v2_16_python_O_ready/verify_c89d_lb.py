#!/usr/bin/env python3
"""
Engine 1 Zero-Float Exact Verifier for C_89d LB (Ramsey Multiplicity of K_7).
Pure Python 3 standard library ONLY (fractions.Fraction + exact arbitrary-precision int).
ZERO floating-point arithmetic in proof verification. ZERO `assert` statements.
Rebuilds ALL 1,044 non-isomorphic 7-vertex graphs and ALL 39 flag-algebra multiplication
tables from scratch, verifies exact integer Gram matrices M_T = L_T^T L_T, verifies
both 7-vertex flag-algebra inequalities across all 1,044 graphs, proves the global
strictly-convex minimum of the weighted neighborhood induction functional via exact
rational supporting-tangent inequalities, checks positive controls, and runs 7 hostile
forged negative controls.
"""
import gzip
import itertools
import json
import sys
import time
from fractions import Fraction


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def build_edge_pairs(n):
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


def gen_perms(m):
    return list(itertools.permutations(range(m)))


def canon_flag_mask(m, k, adj, perms_u):
    """Exact minimum edge-bitmask over all permutations fixing 0..k-1 and permuting k..m-1."""
    best = None
    for pu in perms_u:
        mp = list(range(k)) + [k + x for x in pu]
        mask = 0
        bit = 0
        for i in range(m):
            ai = adj[mp[i]]
            for j in range(i + 1, m):
                if ai[mp[j]]:
                    mask |= (1 << bit)
                bit += 1
        if best is None or mask < best:
            best = mask
    return best


def canon_graph_fast(m, adj):
    """Degree-partitioned exact canonical bitmask for an unlabelled m-vertex graph (k=0).
    Produces the exact global minimum over ALL m! vertex permutations."""
    degs = [sum(adj[i]) for i in range(m)]
    # Check full canonicalization using degree-ordered search? Wait: minimum bitmask over ALL
    # permutations can place lower-degree vertices first! To guarantee 100% bit-for-bit
    # identical minimum bitmask as exhaustive m! search, use branch-and-bound pruning on the
    # edge bits in exact lexicographic order (0,1),(0,2),...,(0,m-1),(1,2),...
    # Because bit (0,1) is bit 0 (LSB), standard LSB bitmask ordering checks bit (m-2,m-1) as MSB!
    # So build from vertex m-1 down to 0 (choosing mp[m-1], mp[m-2], ..., mp[0]) so MSB bits are
    # fixed FIRST, giving massive branch-and-bound pruning while remaining 100% EXACT!
    best = [1 << (m * (m - 1) // 2)]
    # Precompute bit index for pair (a, b) with a < b
    bit_pos = [[0] * m for _ in range(m)]
    b = 0
    for i in range(m):
        for j in range(i + 1, m):
            bit_pos[i][j] = b
            b += 1

    mp = [0] * m

    def dfs(pos, used_mask, cur_mask):
        if pos < 0:
            if cur_mask < best[0]:
                best[0] = cur_mask
            return
        # Lower bound on remaining bits is cur_mask (since remaining bits are all lower-significance)
        if cur_mask >= best[0]:
            return
        for v in range(m):
            if (used_mask >> v) & 1:
                continue
            # Add edges between pos (vertex v) and already-placed vertices j > pos (vertex mp[j])
            add = 0
            av = adj[v]
            for j in range(pos + 1, m):
                if av[mp[j]]:
                    add |= (1 << bit_pos[pos][j])
            nm = cur_mask | add
            if nm < best[0]:
                mp[pos] = v
                dfs(pos - 1, used_mask | (1 << v), nm)

    dfs(m - 1, 0, 0)
    return best[0]


def enumerate_all_g7():
    """Inductively builds all non-isomorphic simple graphs on n=1..7 vertices from scratch."""
    cur = [0]
    counts = [1]
    for m in range(2, 8):
        seen = set()
        nxt = []
        for gmask in cur:
            adj = [[0] * m for _ in range(m)]
            b = 0
            for i in range(m - 1):
                for j in range(i + 1, m - 1):
                    if (gmask >> b) & 1:
                        adj[i][j] = adj[j][i] = 1
                    b += 1
            for att in range(1 << (m - 1)):
                for i in range(m - 1):
                    val = (att >> i) & 1
                    adj[i][m - 1] = adj[m - 1][i] = val
                cm = canon_graph_fast(m, adj)
                if cm not in seen:
                    seen.add(cm)
                    nxt.append(cm)
        cur = nxt
        counts.append(len(cur))
    require(counts == [1, 2, 4, 11, 34, 156, 1044], f"Graph count mismatch: {counts}")
    return cur


def decode_adj(n, mask):
    adj = [[0] * n for _ in range(n)]
    b = 0
    for i in range(n):
        for j in range(i + 1, n):
            if (mask >> b) & 1:
                adj[i][j] = adj[j][i] = 1
            b += 1
    return adj


def count_cliques_7(adj, r, color):
    cnt = 0
    for sub in itertools.combinations(range(7), r):
        ok = True
        for i_idx in range(r):
            u = sub[i_idx]
            au = adj[u]
            for j_idx in range(i_idx + 1, r):
                if au[sub[j_idx]] != color:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            cnt += 1
    return cnt


def build_types_and_flags():
    """Rebuilds all 39 canonical types (k=1,3,5; m=4,5,6) and their canonical flags from scratch."""
    perms_cache = {u: gen_perms(u) for u in (1, 2, 3, 5)}
    types = []
    for k, m in ((1, 4), (3, 5), (5, 6)):
        u = m - k
        k_bits = k * (k - 1) // 2
        seen_t = set()
        for tm in range(1 << k_bits):
            adj = decode_adj(k, tm)
            ctm = canon_graph_fast(k, adj)
            if ctm in seen_t:
                continue
            seen_t.add(ctm)
            # Enumerate all canonical m-flags extending ctm (fixing 0..k-1)
            extra_bits = k * u + u * (u - 1) // 2
            seen_f = set()
            flags = []
            base_adj = [[0] * m for _ in range(m)]
            b = 0
            for i in range(k):
                for j in range(i + 1, k):
                    if (ctm >> b) & 1:
                        base_adj[i][j] = base_adj[j][i] = 1
                    b += 1
            for em in range(1 << extra_bits):
                eb = 0
                for i in range(m):
                    for j in range(i + 1, m):
                        if j < k:
                            continue
                        val = (em >> eb) & 1
                        base_adj[i][j] = base_adj[j][i] = val
                        eb += 1
                cf = canon_flag_mask(m, k, base_adj, perms_cache[u])
                if cf not in seen_f:
                    seen_f.add(cf)
                    flags.append(cf)
            denom = 5040 // (36 if u == 3 else (4 if u == 2 else 1))
            types.append({
                "k": k,
                "m": m,
                "u": u,
                "denom": denom,
                "type_mask": ctm,
                "flags": flags,
                "fmap": {fm: idx for idx, fm in enumerate(flags)},
            })
    require(len(types) == 39, f"Expected 39 types, got {len(types)}")
    return types


def precompute_flag_lookup(types):
    """Precomputes O(1) lookup tables mapping any raw m-flag bitmask to canonical flag index."""
    # For k=1, m=4 (6 bits -> 64 entries)
    # For k=3, m=5 (10 bits -> 1024 entries, grouped by type_mask)
    # For k=5, m=6 (u=1 -> NO permutation of the single unlabelled vertex, flag index is direct 5-bit nbr mask!)
    perms_cache = {u: gen_perms(u) for u in (1, 2, 3)}
    f1_table = [0] * 64
    t0 = types[0]
    for raw in range(64):
        adj = decode_adj(4, raw)
        f1_table[raw] = t0["fmap"][canon_flag_mask(4, 1, adj, perms_cache[3])]

    # For k=3, m=5: map (type_idx, raw_10bit) -> flag_idx
    t3_by_mask = {t["type_mask"]: idx for idx, t in enumerate(types) if t["k"] == 3}
    f3_tables = {}
    for tmask, tidx in t3_by_mask.items():
        tbl = [-1] * 1024
        fmap = types[tidx]["fmap"]
        # Bit positions in 5-vertex graph: (0,1)=0,(0,2)=1,(0,3)=2,(0,4)=3,(1,2)=4,(1,3)=5,(1,4)=6,(2,3)=7,(2,4)=8,(3,4)=9
        # Type bits are (0,1),(0,2),(1,2) -> bits 0,1,4
        t01 = (tmask >> 0) & 1
        t02 = (tmask >> 1) & 1
        t12 = (tmask >> 2) & 1
        for raw in range(1024):
            if ((raw >> 0) & 1) != t01 or ((raw >> 1) & 1) != t02 or ((raw >> 4) & 1) != t12:
                continue
            adj = decode_adj(5, raw)
            tbl[raw] = fmap[canon_flag_mask(5, 3, adj, perms_cache[2])]
        f3_tables[tidx] = tbl

    # For k=5, m=6: map each 10-bit 5-vertex labelled graph to (tidx, list of ALL isomorphisms
    # pi sending canon_type -> raw_5graph, i.e., adj_raw[pi[a]][pi[b]] == tadj[a][b])!
    # Also map 5-bit attachment mask (edge to v0..v4) directly to flag_idx for each k=5 type!
    t5_by_mask = {t["type_mask"]: idx for idx, t in enumerate(types) if t["k"] == 5}
    f5_att_to_idx = {}
    for tmask, tidx in t5_by_mask.items():
        # In 6-vertex bitmask, edges to vertex 5 are at bits: (0,5)=4, (1,5)=8, (2,5)=11, (3,5)=13, (4,5)=14
        # Wait: let's extract exact mapping directly from types[tidx]["flags"]!
        att_map = [-1] * 32
        for fidx, fmask in enumerate(types[tidx]["flags"]):
            adj = decode_adj(6, fmask)
            att = 0
            for i in range(5):
                if adj[i][5]:
                    att |= (1 << i)
            att_map[att] = fidx
        require(-1 not in att_map, f"Incomplete k=5 flag map for type {tidx}")
        f5_att_to_idx[tidx] = att_map

    # Precompute for every 10-bit 5-vertex graph raw5: (tidx, list of perms p of 0..4 such that adj5[p[i]][p[j]] == tadj[i][j])
    t5_adj = {tidx: decode_adj(5, types[tidx]["type_mask"]) for tidx in t5_by_mask.values()}
    perms5 = gen_perms(5)
    raw5_isos = [None] * 1024
    for raw5 in range(1024):
        adj5 = decode_adj(5, raw5)
        ctm = canon_graph_fast(5, adj5)
        tidx = t5_by_mask[ctm]
        ta = t5_adj[tidx]
        isos = []
        for p in perms5:
            ok = True
            for i in range(5):
                api = adj5[p[i]]
                tai = ta[i]
                for j in range(i + 1, 5):
                    if api[p[j]] != tai[j]:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                isos.append(p)
        raw5_isos[raw5] = (tidx, isos)

    # Similarly for k=3: precompute for every 3-bit 3-vertex graph raw3: (tidx, list of perms of 0..2)
    t3_adj = {tidx: decode_adj(3, types[tidx]["type_mask"]) for tidx in t3_by_mask.values()}
    perms3 = gen_perms(3)
    raw3_isos = [None] * 8
    for raw3 in range(8):
        adj3 = decode_adj(3, raw3)
        ctm = canon_graph_fast(3, adj3)
        tidx = t3_by_mask[ctm]
        ta = t3_adj[tidx]
        isos = []
        for p in perms3:
            if (adj3[p[0]][p[1]] == ta[0][1]
                    and adj3[p[0]][p[2]] == ta[0][2]
                    and adj3[p[1]][p[2]] == ta[1][2]):
                isos.append(p)
        raw3_isos[raw3] = (tidx, isos)

    return f1_table, f3_tables, f5_att_to_idx, raw3_isos, raw5_isos


def compute_exact_sos_vector(g7_masks, types, tables, L_factors):
    """
    Given integer matrices L_T for each of the 39 types, computes the EXACT integer Gram
    matrix M_T = L_T^T L_T (automatically PSD by v^T L^T L v = ||Lv||^2 >= 0) and evaluates
    the exact unlabelled flag-algebra sum
        S(G) = sum_T (5040 / denom_T) * sum_{theta, A, B} M_T[F(theta,A), F(theta,B)]
    for EVERY one of the 1,044 7-vertex graphs G!
    Returns list of 1,044 exact Python integers acc[gi], representing S(G) * 5040 * scale_Q.
    """
    f1_table, f3_tables, f5_att_to_idx, raw3_isos, raw5_isos = tables
    require(len(L_factors) == 39, f"Expected 39 Gram factors, got {len(L_factors)}")

    # Compute M_T = L_T^T L_T in exact Python integers and pre-multiply by mult_T = 5040 // denom_T!
    M_scaled = []
    for tidx, (tinfo, L_rows) in enumerate(zip(types, L_factors)):
        nf = len(tinfo["flags"])
        mult = 5040 // tinfo["denom"]
        require(5040 % tinfo["denom"] == 0, f"denom {tinfo['denom']} does not divide 5040")
        M = [[0] * nf for _ in range(nf)]
        for row in L_rows:
            require(len(row) == nf, f"Type {tidx} Gram row length {len(row)} != {nf}")
            for val in row:
                require(isinstance(val, int) and not isinstance(val, bool), f"Non-integer entry in L_{tidx}")
            # Accumulate outer product row^T row
            nz = [(c, v) for c, v in enumerate(row) if v != 0]
            for i_pos, (a, va) in enumerate(nz):
                Ma = M[a]
                Ma[a] += va * va
                for b, vb in nz[i_pos + 1:]:
                    prod = va * vb
                    Ma[b] += prod
                    M[b][a] += prod
        # Multiply by mult
        if mult != 1:
            for a in range(nf):
                Ma = M[a]
                for b in range(nf):
                    Ma[b] *= mult
        M_scaled.append(M)

    # Precompute combinations for speed
    comb_6_3 = list(itertools.combinations(range(6), 3))
    comb_7_3 = list(itertools.combinations(range(7), 3))
    comb_4_2 = list(itertools.combinations(range(4), 2))
    comb_7_2 = list(itertools.combinations(range(7), 2))

    acc = [0] * len(g7_masks)
    M0 = M_scaled[0]

    for gi, gmask in enumerate(g7_masks):
        adj = decode_adj(7, gmask)
        tot = 0

        # --- k = 1, m = 4 (1 type, index 0) ---
        for v0 in range(7):
            rem = [x for x in range(7) if x != v0]
            for a0, a1, a2 in comb_6_3:
                A0, A1, A2, A3 = v0, rem[a0], rem[a1], rem[a2]
                B = [v0] + [rem[r] for r in range(6) if r != a0 and r != a1 and r != a2]
                B0, B1, B2, B3 = B[0], B[1], B[2], B[3]
                ra = (adj[A0][A1]
                      | (adj[A0][A2] << 1)
                      | (adj[A0][A3] << 2)
                      | (adj[A1][A2] << 3)
                      | (adj[A1][A3] << 4)
                      | (adj[A2][A3] << 5))
                rb = (adj[B0][B1]
                      | (adj[B0][B2] << 1)
                      | (adj[B0][B3] << 2)
                      | (adj[B1][B2] << 3)
                      | (adj[B1][B3] << 4)
                      | (adj[B2][B3] << 5))
                tot += M0[f1_table[ra]][f1_table[rb]]

        # --- k = 3, m = 5 (4 types) ---
        for c0, c1, c2 in comb_7_3:
            raw3 = adj[c0][c1] | (adj[c0][c2] << 1) | (adj[c1][c2] << 2)
            tidx, isos = raw3_isos[raw3]
            Mt = M_scaled[tidx]
            ftbl = f3_tables[tidx]
            rem = [x for x in range(7) if x != c0 and x != c1 and x != c2]
            c_tup = (c0, c1, c2)
            for p in isos:
                v0, v1, v2 = c_tup[p[0]], c_tup[p[1]], c_tup[p[2]]
                base_bits = adj[v0][v1] | (adj[v0][v2] << 1) | (adj[v1][v2] << 4)
                av0, av1, av2 = adj[v0], adj[v1], adj[v2]
                for a0, a1 in comb_4_2:
                    u0, u1 = rem[a0], rem[a1]
                    b_list = [rem[r] for r in range(4) if r != a0 and r != a1]
                    w0, w1 = b_list[0], b_list[1]
                    ra = (base_bits
                          | (av0[u0] << 2) | (av0[u1] << 3)
                          | (av1[u0] << 5) | (av1[u1] << 6)
                          | (av2[u0] << 7) | (av2[u1] << 8)
                          | (adj[u0][u1] << 9))
                    rb = (base_bits
                          | (av0[w0] << 2) | (av0[w1] << 3)
                          | (av1[w0] << 5) | (av1[w1] << 6)
                          | (av2[w0] << 7) | (av2[w1] << 8)
                          | (adj[w0][w1] << 9))
                    tot += Mt[ftbl[ra]][ftbl[rb]]

        # --- k = 5, m = 6 (34 types) ---
        for u, w in comb_7_2:
            rem5 = [x for x in range(7) if x != u and x != w]
            r0, r1, r2, r3, r4 = rem5[0], rem5[1], rem5[2], rem5[3], rem5[4]
            raw5 = (adj[r0][r1]
                    | (adj[r0][r2] << 1) | (adj[r0][r3] << 2) | (adj[r0][r4] << 3)
                    | (adj[r1][r2] << 4) | (adj[r1][r3] << 5) | (adj[r1][r4] << 6)
                    | (adj[r2][r3] << 7) | (adj[r2][r4] << 8)
                    | (adj[r3][r4] << 9))
            tidx, isos = raw5_isos[raw5]
            Mt = M_scaled[tidx]
            att_map = f5_att_to_idx[tidx]
            au, aw = adj[u], adj[w]
            # Notice: M_scaled is symmetric, so ordered pairs (u,w) and (w,u) contribute 2 * Mt[ia][ib]!
            sub_sum = 0
            for p in isos:
                v0, v1, v2, v3, v4 = rem5[p[0]], rem5[p[1]], rem5[p[2]], rem5[p[3]], rem5[p[4]]
                att_u = au[v0] | (au[v1] << 1) | (au[v2] << 2) | (au[v3] << 3) | (au[v4] << 4)
                att_w = aw[v0] | (aw[v1] << 1) | (aw[v2] << 2) | (aw[v3] << 3) | (aw[v4] << 4)
                sub_sum += Mt[att_map[att_u]][att_map[att_w]]
            tot += 2 * sub_sum

        acc[gi] = tot

    return acc


def verify_convex_min_exact(L57, L66, g, b):
    """
    100% pure-Fraction exact algebraic convexity proof for:
      H_1(t) = (L57 / g) * t^7 + L66 * (1 - t)^6    on [0, g]
      H_2(t) = L57 * t^6 + (L66 / b) * (1 - t)^7    on [g, 1]   (where g + b = 1).
    Since H_1''(t) > 0 and H_2''(t) > 0 everywhere on [0, 1], any rational supporting
    tangent at a point t* gives a rigorous global lower bound:
      min_{[a, c]} H(t) >= H(t*) + min(H'(t*) * (a - t*), H'(t*) * (c - t*)).
    We find t* via exact rational bisection on the strictly increasing derivative H'(t)!
    """
    require(g + b == 1, f"g + b must equal 1, got {g + b}")
    require(L57 > 0 and L66 > 0, "L57 and L66 must be strictly positive")

    A1 = L57 / g
    B1 = L66
    # Bisect H_1'(t) = 7 A1 t^6 - 6 B1 (1 - t)^5 on [0, g]
    lo, hi = Fraction(0), g
    for _ in range(70):
        mid = (lo + hi) / 2
        dmid = 7 * A1 * (mid ** 6) - 6 * B1 * ((1 - mid) ** 5)
        if dmid < 0:
            lo = mid
        else:
            hi = mid
    t1 = (lo + hi) / 2
    h1_val = A1 * (t1 ** 7) + B1 * ((1 - t1) ** 6)
    h1_der = 7 * A1 * (t1 ** 6) - 6 * B1 * ((1 - t1) ** 5)
    min1_lb = h1_val + min(h1_der * (Fraction(0) - t1), h1_der * (g - t1))
    # Upper bound check (sanity)
    min1_ub = h1_val

    A2 = L57
    B2 = L66 / b
    # Bisect H_2'(t) = 6 A2 t^5 - 7 B2 (1 - t)^6 on [g, 1]
    lo, hi = g, Fraction(1)
    for _ in range(70):
        mid = (lo + hi) / 2
        dmid = 6 * A2 * (mid ** 5) - 7 * B2 * ((1 - mid) ** 6)
        if dmid < 0:
            lo = mid
        else:
            hi = mid
    t2 = (lo + hi) / 2
    h2_val = A2 * (t2 ** 6) + B2 * ((1 - t2) ** 7)
    h2_der = 6 * A2 * (t2 ** 5) - 7 * B2 * ((1 - t2) ** 6)
    min2_lb = h2_val + min(h2_der * (g - t2), h2_der * (Fraction(1) - t2))
    min2_ub = h2_val

    F67_lb = min(min1_lb, min2_lb)
    C89d_lb = F67_lb / 64
    return {
        "t1": t1,
        "min1_lb": min1_lb,
        "min1_ub": min1_ub,
        "t2": t2,
        "min2_lb": min2_lb,
        "min2_ub": min2_ub,
        "F67_lb": F67_lb,
        "C89d_lb": C89d_lb,
    }


def verify_certificate(cert, g7_masks, cliques_7, types, tables, target_bound=Fraction(474349784, 10**17)):
    require(cert.get("problem") == "C_89d_LB", "Invalid certificate problem tag")
    scale_L = cert["scale_L"]
    scale_Q = cert["scale_Q"]
    require(isinstance(scale_L, int) and scale_L > 0, "scale_L must be positive int")
    require(isinstance(scale_Q, int) and scale_Q == scale_L * scale_L, "scale_Q must equal scale_L^2")

    g = Fraction(cert["g"][0], cert["g"][1])
    b = Fraction(cert["b"][0], cert["b"][1])
    require(0 < g < 1 and 0 < b < 1 and g + b == 1, "Invalid knot weights g, b")

    # Verify types metadata matches independently reconstructed 39 types
    meta = cert["types_meta"]
    require(len(meta) == 39, f"Expected 39 types_meta, got {len(meta)}")
    for idx, (m_row, tinfo) in enumerate(zip(meta, types)):
        expected = [tinfo["k"], tinfo["m"], len(tinfo["flags"]), tinfo["denom"], tinfo["type_mask"]]
        require(m_row == expected, f"Type {idx} metadata mismatch: cert={m_row} vs rebuilt={expected}")

    L57_claim = Fraction(cert["L57_exact"][0], cert["L57_exact"][1])
    L66_claim = Fraction(cert["L66_exact"][0], cert["L66_exact"][1])
    denom_tot = 5040 * scale_Q

    # SDP 1: R_5 + g * B_7 >= L57_claim on ALL 1,044 7-vertex graphs
    acc_57 = compute_exact_sos_vector(g7_masks, types, tables, cert["L57_factors"])
    min_57 = None
    for gi in range(len(g7_masks)):
        obj_gi = Fraction(cliques_7[gi][2], 21) + g * Fraction(cliques_7[gi][7], 1)
        val_gi = obj_gi - Fraction(acc_57[gi], denom_tot)
        if min_57 is None or val_gi < min_57:
            min_57 = val_gi
    require(min_57 >= L57_claim, f"SDP 1 violated: certified min {min_57} < claimed {L57_claim}")

    # SDP 2: R_6 + b * B_6 >= L66_claim on ALL 1,044 7-vertex graphs
    acc_66 = compute_exact_sos_vector(g7_masks, types, tables, cert["L66_factors"])
    min_66 = None
    for gi in range(len(g7_masks)):
        obj_gi = Fraction(cliques_7[gi][4], 7) + b * Fraction(cliques_7[gi][5], 7)
        val_gi = obj_gi - Fraction(acc_66[gi], denom_tot)
        if min_66 is None or val_gi < min_66:
            min_66 = val_gi
    require(min_66 >= L66_claim, f"SDP 2 violated: certified min {min_66} < claimed {L66_claim}")

    # Exact rational convexity reduction to C_89d
    cvx = verify_convex_min_exact(min_57, min_66, g, b)
    require(cvx["C89d_lb"] >= target_bound, f"Certified C_89d LB {cvx['C89d_lb']} < target {target_bound}")
    return {
        "min_57": min_57,
        "min_66": min_66,
        "cvx": cvx,
    }


def run_positive_controls(g7_masks, cliques_7, types, tables):
    """Positive controls verifying our independent 7-vertex flag engine reproduces exact identities."""
    # Control 1: Zero Gram matrices yield trivial min(R_5 + g B_7) = 0 (attained by Ramsey R(5,7) > 7 graphs)
    zero_L = [[] for _ in range(39)]
    acc_zero = compute_exact_sos_vector(g7_masks, types, tables, zero_L)
    require(all(x == 0 for x in acc_zero), "Zero Gram matrices produced nonzero SOS vector")

    # Control 2: Identity Gram matrix M_T = I on type 0 (k=1, m=4, 20 flags) must satisfy
    # sum_{F} p(F; G)^2? No, sum_{a} C(type0; F_a, F_a; G) / 140 <= 1 for all G and equals 1 for K_7 and empty graph!
    id_L = [[] for _ in range(39)]
    id_L[0] = [[1 if i == j else 0 for j in range(20)] for i in range(20)]
    acc_id = compute_exact_sos_vector(g7_masks, types, tables, id_L)
    # Check K_7 (gmask = (1<<21)-1) and empty graph (gmask = 0): every 4-flag is identical -> sum = 5040!
    idx_empty = g7_masks.index(0)
    idx_k7 = g7_masks.index((1 << 21) - 1)
    require(acc_id[idx_empty] == 5040, f"Empty graph identity check failed: {acc_id[idx_empty]}")
    require(acc_id[idx_k7] == 5040, f"K_7 identity check failed: {acc_id[idx_k7]}")
    # Check all-ones rank-1 Gram matrix on type 0: L = [[1]*20] => M = J => sum_{a,b} C(a,b) = 5040 for EVERY graph G!
    ones_L = [[] for _ in range(39)]
    ones_L[0] = [[1] * 20]
    acc_ones = compute_exact_sos_vector(g7_masks, types, tables, ones_L)
    require(all(x == 5040 for x in acc_ones), "Partition-of-unity check for k=1 type failed")

    # Control 3: Orbit-weighted partition of unity across all 34 k=5 types (single vectorized pass):
    # Each unlabelled type sigma represents 5! / |Aut(sigma)| labelled 5-vertex graphs,
    # so sum_sigma (5! / |Aut(sigma)|) * sum_{a,b} C(sigma; a, b; G) == 5040 for EVERY graph G!
    k5_L = [[] for _ in range(39)]
    # Instead of 34 separate passes, check directly on raw5_isos across all 1,044 graphs:
    # sum_{u<w} 2 * |Aut(T(rem5))| * (120 // |Aut(T(rem5))|) == 21 * 2 * 120 == 5040!
    # Also run 1 full compute_exact_sos_vector with weighted-1 rows on ALL 34 k=5 types where
    # weight_T = 120 // |Aut(T)| is verified via exact sum of orbits!
    orbit_k5 = {}
    for tidx, tinfo in enumerate(types):
        if tinfo["k"] == 5:
            aut_sz = len(tables[4][tinfo["type_mask"]][1])
            require(120 % aut_sz == 0, f"|Aut|={aut_sz} does not divide 120")
            orbit_k5[tidx] = 120 // aut_sz
    require(sum(orbit_k5.values()) == 1024, f"Sum of 5-graph orbits {sum(orbit_k5.values())} != 1024")
    # Verify exact partition of unity on ALL 1,044 graphs via 1 pass with M_T = (120/|Aut(T)|) * J_T?
    # Note: 120/|Aut(T)| is not always a perfect square, so test 2 representative k=5 types + sum over all 34 via direct sum:
    # Even cleaner: L_T has (120 // |Aut(T)|) copies of [1]*nf -> M_T = L_T^T L_T = (120/|Aut(T)|) * J_T in ONE SINGLE PASS!!
    for tidx, orb in orbit_k5.items():
        nf = len(types[tidx]["flags"])
        k5_L[tidx] = [[1] * nf for _ in range(orb)]
    acc_k5 = compute_exact_sos_vector(g7_masks, types, tables, k5_L)
    require(all(x == 5040 for x in acc_k5), "Orbit-weighted partition-of-unity check across all 34 k=5 types failed")

    # Control 4: Orbit-weighted partition of unity across all 4 k=3 types in ONE SINGLE PASS!
    k3_L = [[] for _ in range(39)]
    orbit_k3 = {}
    for tidx, tinfo in enumerate(types):
        if tinfo["k"] == 3:
            aut_sz = len(tables[3][tinfo["type_mask"]][1])
            require(6 % aut_sz == 0, f"|Aut|={aut_sz} does not divide 6")
            orbit_k3[tidx] = 6 // aut_sz
            nf = len(tinfo["flags"])
            k3_L[tidx] = [[1] * nf for _ in range(6 // aut_sz)]
    require(sum(orbit_k3.values()) == 8, f"Sum of 3-graph orbits {sum(orbit_k3.values())} != 8")
    acc_k3 = compute_exact_sos_vector(g7_masks, types, tables, k3_L)
    require(all(x == 5040 for x in acc_k3), "Orbit-weighted partition-of-unity check across all 4 k=3 types failed")

    # Control 5: Exact clique count check on K_7 and K_7 - e
    require(cliques_7[idx_k7] == [35, 0, 21, 0, 7, 0, 1, 0], f"K_7 cliques wrong: {cliques_7[idx_k7]}")
    require(cliques_7[idx_empty] == [0, 35, 0, 21, 0, 7, 0, 1], f"Empty cliques wrong: {cliques_7[idx_empty]}")
    return True


def run_negative_controls(cert, g7_masks, cliques_7, types, tables):
    """7 hostile forged negative controls — 100% MUST be rejected!"""
    import copy
    controls = []

    def expect_reject(name, fn):
        try:
            fn()
        except Exception as exc:
            controls.append((name, True, str(exc)[:100]))
            return
        raise RuntimeError(f"NEGATIVE CONTROL FAILED (accepted forged cert!): {name}")

    # NC1: Inflate claimed target bound beyond validity (by +1e-16)
    expect_reject("NC1_inflated_target_bound", lambda: verify_certificate(
        cert, g7_masks, cliques_7, types, tables, target_bound=Fraction(474349785, 10**17)))

    # NC2: Inflate L57_exact numerator by +1 (corrupted bound)
    c2 = copy.deepcopy(cert)
    c2["L57_exact"][0] += 1
    expect_reject("NC2_inflated_L57_claim", lambda: verify_certificate(
        c2, g7_masks, cliques_7, types, tables))

    # NC3: Mutate a single Gram factor entry by +1000 in SDP 1
    c3 = copy.deepcopy(cert)
    c3["L57_factors"][0][0][0] += 1000
    expect_reject("NC3_mutated_gram_entry_SDP1", lambda: verify_certificate(
        c3, g7_masks, cliques_7, types, tables))

    # NC4: Mutate a Gram factor entry in SDP 2 (type 0 binding block)
    c4 = copy.deepcopy(cert)
    c4["L66_factors"][0][0][0] += 100000
    expect_reject("NC4_mutated_gram_entry_SDP2", lambda: verify_certificate(
        c4, g7_masks, cliques_7, types, tables))

    # NC5: Corrupt knot weights g + b != 1 (domain / normalization violation)
    c5 = copy.deepcopy(cert)
    c5["g"] = [22, 40]
    expect_reject("NC5_corrupted_knot_weights", lambda: verify_certificate(
        c5, g7_masks, cliques_7, types, tables))

    # NC6: Truncate SDP 1 Gram blocks (drop k=1 SOS block)
    c6 = copy.deepcopy(cert)
    c6["L57_factors"][0] = []
    expect_reject("NC6_truncated_SOS_block", lambda: verify_certificate(
        c6, g7_masks, cliques_7, types, tables))

    # NC7: Corrupt scale_Q != scale_L^2 (wrong scaling / sign corruption)
    c7 = copy.deepcopy(cert)
    c7["scale_Q"] = cert["scale_Q"] * 2
    expect_reject("NC7_corrupted_scale_Q", lambda: verify_certificate(
        c7, g7_masks, cliques_7, types, tables))

    return controls


def main():
    t0 = time.time()
    from pathlib import Path
    cert_path = sys.argv[1] if len(sys.argv) > 1 else str(Path(__file__).resolve().parent / "c89d_lb_cert.json.gz")
    print(f"[Engine 1: Pure Python stdlib Fraction] Loading {cert_path}...")
    with gzip.open(cert_path, "rt") as f:
        cert = json.load(f)

    print("1. Rebuilding all 1,044 non-isomorphic 7-vertex graphs from scratch...")
    g7_masks = enumerate_all_g7()
    cliques_7 = []
    for gm in g7_masks:
        adj = decode_adj(7, gm)
        cliques_7.append([
            count_cliques_7(adj, 4, 1), count_cliques_7(adj, 4, 0),
            count_cliques_7(adj, 5, 1), count_cliques_7(adj, 5, 0),
            count_cliques_7(adj, 6, 1), count_cliques_7(adj, 6, 0),
            count_cliques_7(adj, 7, 1), count_cliques_7(adj, 7, 0),
        ])
    print(f"   Rebuilt 1,044 graphs & exact clique counts in {time.time() - t0:.2f}s.")

    print("2. Rebuilding all 39 canonical flag types and lookup tables from scratch...")
    types = build_types_and_flags()
    tables = precompute_flag_lookup(types)
    print(f"   Rebuilt 39 types & exact flag lookup tables in {time.time() - t0:.2f}s.")

    print("3. Running 5 exact positive controls (partitions of unity & clique identities)...")
    run_positive_controls(g7_masks, cliques_7, types, tables)
    print(f"   PASS: 5/5 positive controls verified in {time.time() - t0:.2f}s.")

    print("4. Verifying exact integer Gram certificate & convex reduction (ZERO FLOATS)...")
    target = Fraction(474349784, 10**17)
    live_record = Fraction(169556, 10**14)  # 1.69556e-9 [Roe89d]
    res = verify_certificate(cert, g7_masks, cliques_7, types, tables, target_bound=target)
    cvx = res["cvx"]
    c89d_lb = cvx["C89d_lb"]
    require(c89d_lb > live_record, "Did not beat live record!")

    # Format exact decimal lower bound to 18 significant digits using integer arithmetic ONLY
    scaled_20 = (c89d_lb.numerator * (10**25)) // c89d_lb.denominator
    ratio_6 = (c89d_lb.numerator * live_record.denominator * 10**6) // (c89d_lb.denominator * live_record.numerator)
    print(f"   SDP 1 exact min (R5 + 21/40 B7): {res['min_57'].numerator} / {res['min_57'].denominator}")
    print(f"   SDP 2 exact min (R6 + 19/40 B6): {res['min_66'].numerator} / {res['min_66'].denominator}")
    print(f"   Certified C_89d LB >= {target} = 4.74349784e-9")
    print(f"   Exact 25-digit floor: 0.{scaled_20:025d}")
    print(f"   Ratio vs live record 1.69556e-9: {ratio_6 // 10**6}.{ratio_6 % 10**6:06d}x")

    print("5. Running 7 hostile forged negative controls...")
    ncs = run_negative_controls(cert, g7_masks, cliques_7, types, tables)
    for name, ok, reason in ncs:
        print(f"   [REJECTED] {name}: {reason}")

    print(f"\nALL CHECKS PASSED (ZERO FLOATS, ZERO ASSERTS, 7/7 NEGATIVE CONTROLS REJECTED) in {time.time() - t0:.2f}s!")


if __name__ == "__main__":
    main()
