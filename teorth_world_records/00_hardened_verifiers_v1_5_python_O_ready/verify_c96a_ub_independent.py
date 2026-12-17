#!/usr/bin/env python3
"""
Engine 1 Independent Zero-Float Pure-Stdlib Verifier for C_96a Upper Bound (WR #51):
  Caccetta-Haggkvist Directed Triangle Threshold C_96a < 33839/100000 = 0.338390.

Zero-trust verification properties:
  - Pure Python stdlib ONLY; ZERO float literals, ZERO float() calls, ZERO ast.Assert,
    ZERO eval/exec/compile/pickle/shell=True, ZERO hardcoded paths.
  - Strict JSON parser forbidding ANY JSON float anywhere in certificate or basis files.
  - Exhaustive schema validation of EVERY key in c96a_ub_cert.json (including all 35 L_f6_sos
    and 7 L_f6_wsos block keys, CKLS beta <= 1077/1250 bound, exact D == D_L^2).
  - Re-enumerates all 6,583 triangle-free oriented 6-vertex graphs F_6 and all rooted bases
    from scratch and verifies exact 1-to-1 bijections.
  - Verifies all 43 PSD matrices via exact integer Cholesky L_int[i][i] >= 1, Q_int = L_int*L_int^T,
    exact rational LDL^T entrywise identity, and Sylvester's leading principal minors > 0.
  - Verifies all 242 CKLS feedback-arc-set cones (4*p*w >= mu^2) and nonnegativity of all linear
    multipliers in exact arbitrary-precision integers.
  - Runs 3 exact rational adversarial out-regular graphon stress tests (iter-C4 c=1/3, G8^wt c=1/4,
    iter-G5 c=1/4): 1,429 exact out-regularity equations == 0, F(c_g, r_g) >= 0, F(c*, r_g) < 0.
  - Certifies F(c*, H_h) < 0 and F'(c*, H_h) <= 0 for ALL 6,583 graphs H_h in F_6 (exact affine
    monotonicity F'' == 0 -> holds for all c >= c* = 33839/100000).
  - Runs 10 built-in forged negative controls (all rejected); bit-identical under python & python -O.
"""
from copy import deepcopy
from fractions import Fraction
import hashlib
import itertools
import json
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


def require_int(v, label):
    require(type(v) is int, f"{label}: expected exact int, got {type(v).__name__}")
    return v


def check_exact_keys(obj, expected, label):
    require(isinstance(obj, dict), f"{label}: expected dict")
    got = set(obj.keys())
    exp = set(expected)
    extra = sorted(got - exp)
    missing = sorted(exp - got)
    require(not extra, f"{label}: unexpected extra keys {extra}")
    require(not missing, f"{label}: missing required keys {missing}")


def format_dec_signed(f, digits):
    neg = f < 0
    fa = -f if neg else f
    sc = 10 ** digits
    v = (fa.numerator * sc) // fa.denominator
    ip = v // sc
    fp = v % sc
    sgn = "-" if neg else "+"
    return f"{sgn}{ip}.{fp:0{digits}d}"


def edges_to_adj(n, edges):
    adj = [0] * n
    for e in edges:
        require(isinstance(e, list) and len(e) == 2, "bad edge")
        u, v = require_int(e[0], "edge.u"), require_int(e[1], "edge.v")
        require(0 <= u < n and 0 <= v < n and u != v, "edge out of range")
        require(((adj[v] >> u) & 1) == 0, "2-cycle found")
        adj[u] |= (1 << v)
    for i in range(n):
        oi = adj[i]
        for j in range(n):
            if (oi >> j) & 1:
                oj = adj[j]
                for k in range(n):
                    if ((oj >> k) & 1) and ((adj[k] >> i) & 1):
                        raise CertError("directed C3 found")
    return tuple(adj)


def canon_flag(n, k, adj):
    m = n - k
    if m <= 4:
        best = None
        for perm in itertools.permutations(range(k, n)):
            p = tuple(range(k)) + perm
            code = 0
            for a in range(n):
                pa = p[a]
                opa = adj[pa]
                for b in range(a + 1, n):
                    pb = p[b]
                    val = 1 if ((opa >> pb) & 1) else (2 if ((adj[pb] >> pa) & 1) else 0)
                    code = code * 3 + val
            if best is None or code < best:
                best = code
        return best
    keys = []
    for i in range(k, n):
        od = adj[i].bit_count()
        ind = sum(1 for j in range(n) if (adj[j] >> i) & 1)
        rrel = 0
        for r in range(k):
            v = 1 if ((adj[r] >> i) & 1) else (2 if ((adj[i] >> r) & 1) else 0)
            rrel = rrel * 3 + v
        keys.append(((rrel, od, ind), i))
    keys.sort()
    groups = [[x[1] for x in grp] for _, grp in itertools.groupby(keys, key=lambda x: x[0])]
    best = None
    roots = tuple(range(k))
    for combo in itertools.product(*(itertools.permutations(g) for g in groups)):
        p = roots + tuple(v for part in combo for v in part)
        code = 0
        for a in range(n):
            pa = p[a]
            opa = adj[pa]
            for b in range(a + 1, n):
                pb = p[b]
                val = 1 if ((opa >> pb) & 1) else (2 if ((adj[pb] >> pa) & 1) else 0)
                code = code * 3 + val
        if best is None or code < best:
            best = code
    return best


def enumerate_flags_inductive(n, k, sigma_adj):
    cur = [tuple(sigma_adj)]
    for cur_n in range(k, n):
        nxt_map = {}
        for g in cur:
            adj = list(g) + [0]

            def bt(v):
                if v == cur_n:
                    c = canon_flag(cur_n + 1, k, adj)
                    if c not in nxt_map:
                        nxt_map[c] = tuple(adj)
                    return
                bt(v + 1)
                if not any(((adj[cur_n] >> w) & 1) and ((adj[w] >> v) & 1) for w in range(cur_n)):
                    adj[v] |= (1 << cur_n)
                    bt(v + 1)
                    adj[v] ^= (1 << cur_n)
                ov = adj[v]
                if not any(((ov >> w) & 1) and ((adj[w] >> cur_n) & 1) for w in range(cur_n)):
                    adj[cur_n] |= (1 << v)
                    bt(v + 1)
                    adj[cur_n] ^= (1 << v)

            bt(0)
        cur = list(nxt_map.values())
    return {canon_flag(n, k, a) for a in cur}


def verify_basis_bijection(n, k, sigma_adj, reps, label):
    expected = enumerate_flags_inductive(n, k, sigma_adj)
    got = {}
    for idx, adj in enumerate(reps):
        for i in range(k):
            for j in range(k):
                require(((adj[i] >> j) & 1) == ((sigma_adj[i] >> j) & 1), f"{label} root mismatch")
        c = canon_flag(n, k, adj)
        require(c not in got, f"{label} duplicate flag")
        got[c] = idx
    require(set(got.keys()) == expected, f"{label} bijection mismatch: {len(got)} vs {len(expected)}")
    return got


def induce(adj, verts):
    m = len(verts)
    res = [0] * m
    for i in range(m):
        vi = adj[verts[i]]
        mask = 0
        for j in range(m):
            if (vi >> verts[j]) & 1:
                mask |= (1 << j)
        res[i] = mask
    return tuple(res)


def verify_cholesky_ldlt_sylvester(L_rows, D_L, expected_dim, name):
    require(isinstance(L_rows, list) and len(L_rows) == expected_dim, f"{name}: bad dim {len(L_rows) if isinstance(L_rows, list) else -1} != {expected_dim}")
    m = expected_dim
    D = D_L * D_L
    for i in range(m):
        row = L_rows[i]
        require(isinstance(row, list) and len(row) == i + 1, f"{name}: row {i} wrong length")
        for j in range(i + 1):
            require_int(row[j], f"{name}[{i}][{j}]")
        require(row[i] >= 1, f"{name}: non-positive Cholesky diagonal at {i}: {row[i]}")

    Q_int = [[0] * m for _ in range(m)]
    for i in range(m):
        Li = L_rows[i]
        for j in range(i, m):
            Lj = L_rows[j]
            s = 0
            for k in range(i + 1):
                s += Li[k] * Lj[k]
            Q_int[i][j] = Q_int[j][i] = s

    D_diag = [Fraction(L_rows[k][k] * L_rows[k][k], D) for k in range(m)]
    minor = Fraction(1)
    for k in range(m):
        require(D_diag[k] > 0, f"{name}: non-positive pivot {k}")
        minor *= D_diag[k]
        require(minor > 0, f"{name}: non-positive leading minor {k}")

    L_unit = [[Fraction(L_rows[i][k], L_rows[k][k]) for k in range(i + 1)] for i in range(m)]
    for i in range(m):
        for j in range(i, m):
            val = Fraction(0)
            for k in range(i + 1):
                val += L_unit[i][k] * D_diag[k] * L_unit[j][k]
            require(val == Fraction(Q_int[i][j], D), f"{name}: LDL^T mismatch at ({i},{j})")
    return Q_int, min(D_diag)


def weighted_blowup_f6(base_n, base_adj, weights_frac, F6_map, nH6):
    vec = [Fraction(0)] * nH6
    require(sum(weights_frac) == 1, "graphon weights must sum to 1")
    fact6 = 720
    for mset in itertools.combinations_with_replacement(range(base_n), 6):
        counts = {}
        for x in mset:
            counts[x] = counts.get(x, 0) + 1
        mult = fact6
        prob = Fraction(1)
        for x, cnt in counts.items():
            for t in range(2, cnt + 1):
                mult //= t
            prob *= weights_frac[x] ** cnt
        adj = [0] * 6
        for i in range(6):
            bi = mset[i]
            obi = base_adj[bi]
            for j in range(6):
                bj = mset[j]
                if bi != bj and ((obi >> bj) & 1):
                    adj[i] |= (1 << j)
        hid = F6_map[canon_flag(6, 0, tuple(adj))]
        vec[hid] += prob * mult
    require(sum(vec) == 1, "weighted blowup density sum != 1")
    return vec


def iterated_blowup_f6_exact(base_n, base_adj, F6_map, nH6):
    dist = {1: {(0,): Fraction(1)}}
    for k in range(2, 6):
        acc = {}
        denom_tot = Fraction(base_n ** k - base_n)
        for assign in itertools.product(range(base_n), repeat=k):
            if len(set(assign)) == 1:
                continue
            parts = {}
            for v, b in enumerate(assign):
                parts.setdefault(b, []).append(v)
            items = list(parts.items())
            dlists = [list(dist[len(vs)].items()) for _, vs in items]
            for combo in itertools.product(*dlists):
                prob = Fraction(1)
                adj = [0] * k
                for (_, vs), (sub, p) in zip(items, combo):
                    prob *= p
                    for ii, u in enumerate(vs):
                        for jj, v in enumerate(vs):
                            if (sub[ii] >> jj) & 1:
                                adj[u] |= (1 << v)
                for i in range(k):
                    bi = assign[i]
                    obi = base_adj[bi]
                    for j in range(k):
                        bj = assign[j]
                        if bi != bj and ((obi >> bj) & 1):
                            adj[i] |= (1 << j)
                ta = tuple(adj)
                acc[ta] = acc.get(ta, Fraction(0)) + prob / denom_tot
        dist[k] = acc

    vec = [Fraction(0)] * nH6
    denom6 = Fraction(base_n ** 6 - base_n)
    fact6 = 720
    for mset in itertools.combinations_with_replacement(range(base_n), 6):
        if len(set(mset)) == 1:
            continue
        parts = {}
        for v, b in enumerate(mset):
            parts.setdefault(b, []).append(v)
        mult = fact6
        for vs in parts.values():
            for t in range(2, len(vs) + 1):
                mult //= t
        items = list(parts.items())
        dlists = [list(dist[len(vs)].items()) for _, vs in items]
        for combo in itertools.product(*dlists):
            prob = Fraction(mult, 1) / denom6
            adj = [0] * 6
            for (_, vs), (sub, p) in zip(items, combo):
                prob *= p
                for ii, u in enumerate(vs):
                    for jj, v in enumerate(vs):
                        if (sub[ii] >> jj) & 1:
                            adj[u] |= (1 << v)
            for i in range(6):
                bi = mset[i]
                obi = base_adj[bi]
                for j in range(6):
                    bj = mset[j]
                    if bi != bj and ((obi >> bj) & 1):
                        adj[i] |= (1 << j)
            hid = F6_map[canon_flag(6, 0, tuple(adj))]
            vec[hid] += prob
    require(sum(vec) == 1, "iterated blowup density sum != 1")
    return vec


WSOS_SPECS = [
    ("t3_2_fsig",       2, 0, -1, -1),
    ("t3_2_fbeta_0to2", 2, 2,  0,  2),
    ("t3_3_fbeta_0to2", 3, 2,  0,  2),
    ("t3_3_fbeta_2to1", 3, 2,  2,  1),
    ("t3_4_fbeta_2to0", 4, 2,  2,  0),
    ("t3_5_fsig",       5, 0, -1, -1),
    ("t3_5_fbeta_0to2", 5, 2,  0,  2),
]

EXPECTED_CERT_KEYS = [
    "format", "c", "beta", "D_L", "D", "monotone_affine_all_c_ge_cstar",
    "L_f6_sos", "L_f5_lam", "L_f6_wsos", "out_reg_b",
    "lin_f6_nz", "lin_f5_nz", "ckls_g2", "ckls_g3",
]


def build_flag_context(basis):
    """Build exact F_5/F_6 bases, F_5 tensors, and adversarial graphon density vectors."""
    F6_reps = [edges_to_adj(6, e) for e in basis["F6"]]
    F5_reps = [edges_to_adj(5, e) for e in basis["F5"]]
    F4_reps = [edges_to_adj(4, e) for e in basis["F4"]]
    F3_reps = [edges_to_adj(3, e) for e in basis["F3"]]
    F6_map = verify_basis_bijection(6, 0, (), F6_reps, "F6")
    F5_map = verify_basis_bijection(5, 0, (), F5_reps, "F5")
    verify_basis_bijection(4, 0, (), F4_reps, "F4")
    F3_map = verify_basis_bijection(3, 0, (), F3_reps, "F3")
    nH6, nH5 = len(F6_reps), len(F5_reps)
    require(nH6 == 6583 and nH5 == 317 and len(F4_reps) == 32 and len(F3_reps) == 6, "basis size mismatch")

    lam = (0,)
    beta = (0, 1)
    ne = (0, 0)
    F2_lam = [edges_to_adj(2, e) for e in basis["F2_lam"]]
    F3_lam = [edges_to_adj(3, e) for e in basis["F3_lam"]]
    F4_lam = [edges_to_adj(4, e) for e in basis["F4_lam"]]
    F5_lam = [edges_to_adj(5, e) for e in basis["F5_lam"]]
    map2_lam = verify_basis_bijection(2, 1, lam, F2_lam, "F2_lam")
    map3_lam = verify_basis_bijection(3, 1, lam, F3_lam, "F3_lam")
    map4_lam = verify_basis_bijection(4, 1, lam, F4_lam, "F4_lam")
    map5_lam = verify_basis_bijection(5, 1, lam, F5_lam, "F5_lam")

    F3_beta = [edges_to_adj(3, e) for e in basis["F3_beta"]]
    F4_beta = [edges_to_adj(4, e) for e in basis["F4_beta"]]
    F5_beta = [edges_to_adj(5, e) for e in basis["F5_beta"]]
    F4_ne = [edges_to_adj(4, e) for e in basis["F4_ne"]]
    map3_beta = verify_basis_bijection(3, 2, beta, F3_beta, "F3_beta")
    map4_beta = verify_basis_bijection(4, 2, beta, F4_beta, "F4_beta")
    map5_beta = verify_basis_bijection(5, 2, beta, F5_beta, "F5_beta")
    map4_ne = verify_basis_bijection(4, 2, ne, F4_ne, "F4_ne")

    t3_bases = []
    for t, item in enumerate(basis["t3"]):
        sig = edges_to_adj(3, item["sigma"])
        F4_t = [edges_to_adj(4, e) for e in item["F4"]]
        m4 = verify_basis_bijection(4, 3, sig, F4_t, f"t3_{t}_F4")
        F5_t = [edges_to_adj(5, e) for e in item["F5"]] if "F5" in item else None
        m5 = verify_basis_bijection(5, 3, sig, F5_t, f"t3_{t}_F5") if F5_t is not None else None
        t3_bases.append((sig, F4_t, m4, F5_t, m5))

    t4_bases = []
    for t, item in enumerate(basis["t4"]):
        sig = edges_to_adj(4, item["sigma"])
        F5_t = [edges_to_adj(5, e) for e in item["F5"]]
        m5 = verify_basis_bijection(5, 4, sig, F5_t, f"t4_{t}_F5")
        t4_bases.append((sig, F5_t, m5))

    idx_alpha = map2_lam[canon_flag(2, 1, (2, 0))]
    idx_abar = map2_lam[canon_flag(2, 1, (0, 1))]
    idx_gamma = map2_lam[canon_flag(2, 1, (0, 0))]
    beta_S2_set = {i for i, f in enumerate(F3_beta) if f[2] == 0 and not (((f[0] >> 2) & 1) and ((f[1] >> 2) & 1))}
    beta_F0_idx = [i for i, f in enumerate(F3_beta) if f[2] == 0 and ((f[0] >> 2) & 1) and ((f[1] >> 2) & 1)][0]
    idx_chibar_beta = [
        i for i, f in enumerate(F4_beta)
        if ((f[0] >> 2) & 1) and ((f[1] >> 2) & 1) and ((f[0] >> 3) & 1) and ((f[1] >> 3) & 1)
        and not (((f[2] >> 3) & 1) or ((f[3] >> 2) & 1))
    ][0]
    t4_sink_idx = [
        t for t in range(32)
        if any(sum(1 for r in range(4) if r != r0 and ((F4_reps[t][r] >> r0) & 1)) == 3 for r0 in range(4))
    ]

    q4_f5_bases = []
    for t in range(6):
        sig = [0, 1, 1, 1]
        for i in range(3):
            for j in range(3):
                if (F3_reps[t][i] >> j) & 1:
                    sig[i + 1] |= (1 << (j + 1))
        sig = tuple(sig)
        flags_q = []
        seen_q = set()
        for mask_out in range(16):
            for mask_in in range(16):
                if mask_out & mask_in:
                    continue
                adj = list(sig) + [mask_in]
                for r in range(4):
                    if (mask_out >> r) & 1:
                        adj[r] |= (1 << 4)
                ok = True
                for i in range(5):
                    for j in range(5):
                        if (adj[i] >> j) & 1:
                            for k in range(5):
                                if ((adj[j] >> k) & 1) and ((adj[k] >> i) & 1):
                                    ok = False
                if ok:
                    ta = tuple(adj)
                    c = canon_flag(5, 4, ta)
                    if c not in seen_q:
                        seen_q.add(c)
                        flags_q.append(ta)
        q4_f5_bases.append((sig, flags_q, {canon_flag(5, 4, a): i for i, a in enumerate(flags_q)}))

    all_perms5 = list(itertools.permutations(range(5)))
    P5_lam33 = [[[0] * nH5 for _ in range(len(F3_lam))] for _ in range(len(F3_lam))]
    P5_lam42 = [[[0] * nH5 for _ in range(len(F2_lam))] for _ in range(len(F4_lam))]
    S5_lam4 = [[0] * nH5 for _ in range(len(F4_lam))]
    P5_beta43 = [[[0] * nH5 for _ in range(len(F3_beta))] for _ in range(len(F4_beta))]
    S5_beta4 = [[0] * nH5 for _ in range(len(F4_beta))]
    P5_t3_44 = [[[[0] * nH5 for _ in range(len(F4_t))] for _ in range(len(F4_t))] for _, F4_t, _, _, _ in t3_bases]
    S5_t3_4 = [[[0] * nH5 for _ in range(len(F4_t))] for _, F4_t, _, _, _ in t3_bases]
    S5_q4_5 = [[[0] * nH5 for _ in range(len(Fq))] for _, Fq, _ in q4_f5_bases]

    t3_sig_map = {sig: idx for idx, (sig, _, _, _, _) in enumerate(t3_bases)}
    q4_sig_map = {sig: idx for idx, (sig, _, _) in enumerate(q4_f5_bases)}
    c_l2, c_l3, c_l4, c_b3, c_b4 = {}, {}, {}, {}, {}
    c_t4 = [{} for _ in range(6)]
    c_q5 = [{} for _ in range(6)]

    def lu(cache, fmap, n, k, adj):
        v = cache.get(adj)
        if v is None:
            v = fmap[canon_flag(n, k, adj)]
            cache[adj] = v
        return v

    for h, H in enumerate(F5_reps):
        for p in all_perms5:
            p0, p1, p2, p3, p4 = p
            i4 = lu(c_l4, map4_lam, 4, 1, induce(H, (p0, p1, p2, p3)))
            i2 = lu(c_l2, map2_lam, 2, 1, induce(H, (p0, p4)))
            P5_lam42[i4][i2][h] += 1
            S5_lam4[i4][h] += 1
            i3a = lu(c_l3, map3_lam, 3, 1, induce(H, (p0, p1, p2)))
            i3b = lu(c_l3, map3_lam, 3, 1, induce(H, (p0, p3, p4)))
            P5_lam33[i3a][i3b][h] += 1
            if induce(H, (p0, p1)) == beta:
                b4 = lu(c_b4, map4_beta, 4, 2, induce(H, (p0, p1, p2, p3)))
                b3 = lu(c_b3, map3_beta, 3, 2, induce(H, (p0, p1, p4)))
                P5_beta43[b4][b3][h] += 1
                S5_beta4[b4][h] += 1
            t = t3_sig_map.get(induce(H, (p0, p1, p2)))
            if t is not None:
                _, _, m4, _, _ = t3_bases[t]
                j4a = lu(c_t4[t], m4, 4, 3, induce(H, (p0, p1, p2, p3)))
                j4b = lu(c_t4[t], m4, 4, 3, induce(H, (p0, p1, p2, p4)))
                P5_t3_44[t][j4a][j4b][h] += 1
                S5_t3_4[t][j4a][h] += 1
            q = q4_sig_map.get(induce(H, (p0, p1, p2, p3)))
            if q is not None:
                _, _, mq = q4_f5_bases[q]
                S5_q4_5[q][lu(c_q5[q], mq, 5, 4, induce(H, p))][h] += 1

    f5_lin_by_desc = {}
    for q in range(6):
        _, Fq, _ = q4_f5_bases[q]
        S5 = S5_q4_5[q]
        sig_v = [sum(S5[i][h] for i in range(len(Fq))) for h in range(nH5)]
        v0 = [0] * nH5
        vc = [-x for x in sig_v]
        for i, fadj in enumerate(Fq):
            if fadj[4] != 0:
                continue
            if all((fadj[r] >> 4) & 1 for r in range(4)):
                for h in range(nH5):
                    vc[h] += S5[i][h]
            else:
                for h in range(nH5):
                    v0[h] += S5[i][h]
        f5_lin_by_desc[f"ind4_q{q}"] = (v0, vc)
    for t in (2, 5):
        _, F4_t, _, _, _ = t3_bases[t]
        S4 = S5_t3_4[t]
        P44 = P5_t3_44[t]
        sig_v = [sum(S4[i][h] for i in range(len(F4_t))) for h in range(nH5)]
        S2_idx = [i for i, f in enumerate(F4_t) if f[3] == 0 and not all((f[r] >> 3) & 1 for r in range(3))]
        F0_idx = [i for i, f in enumerate(F4_t) if f[3] == 0 and all((f[r] >> 3) & 1 for r in range(3))][0]
        v0 = [sum(S4[i][h] for i in S2_idx) for h in range(nH5)]
        vc = [-sig_v[h] + S4[F0_idx][h] for h in range(nH5)]
        f5_lin_by_desc[f"ind3_t{t}"] = (v0, vc)
        for g in range(len(F4_t)):
            gv0 = [sum(P44[g][i][h] for i in S2_idx) for h in range(nH5)]
            gvc = [-sum(P44[g][i][h] for i in range(len(F4_t))) + P44[g][F0_idx][h] for h in range(nH5)]
            f5_lin_by_desc[f"ind3_t{t}_g{g}"] = (gv0, gvc)
    for g in range(len(F4_lam)):
        v0 = list(P5_lam42[g][idx_gamma])
        vc = [-(P5_lam42[g][idx_abar][h] + v0[h]) for h in range(nH5)]
        f5_lin_by_desc[f"ind1_g{g}"] = (v0, vc)
    for g in range(len(F4_beta)):
        v0 = [sum(P5_beta43[g][i][h] for i in beta_S2_set) for h in range(nH5)]
        vc = [-sum(P5_beta43[g][i][h] for i in range(len(F3_beta))) + P5_beta43[g][beta_F0_idx][h] for h in range(nH5)]
        f5_lin_by_desc[f"ind2_beta_g{g}"] = (v0, vc)
    for t in range(6):
        _, F4_t, _, _, _ = t3_bases[t]
        nf = len(F4_t)
        P44 = P5_t3_44[t]
        out_r = [sum((1 << r) for r in range(3) if (f[r] >> 3) & 1) for f in F4_t]
        in_r = [f[3] for f in F4_t]
        unique_in = sorted(set(x for x in in_r if x != 0))
        seen_T = set()
        for mask_bits in range(1, 1 << len(unique_in)):
            B_masks = [unique_in[b] for b in range(len(unique_in)) if (mask_bits >> b) & 1]
            T = tuple(i for i in range(nf) if all((out_r[i] & bm) != 0 for bm in B_masks))
            if not T or T in seen_T:
                continue
            seen_T.add(T)
            T_set = set(T)
            R = tuple(j for j in range(nf) if j not in T_set and any((out_r[i] & in_r[j]) == 0 for i in T))
            if len(T) + len(R) == nf:
                continue
            notT = [j for j in range(nf) if j not in T_set]
            for h_idx in T:
                v0 = [sum(P44[h_idx][j][h] for j in R) for h in range(nH5)]
                vc = [-sum(P44[h_idx][j][h] for j in notT) for h in range(nH5)]
                f5_lin_by_desc[f"cond3_t{t}_T{len(T)}_h{h_idx}_m{mask_bits}"] = (v0, vc)

    G2_vt5, G2_vs5 = [], []
    for t in (2, 5):
        _, F4_t, _, _, _ = t3_bases[t]
        S2_idx = [i for i, f in enumerate(F4_t) if f[3] == 0 and not all((f[r] >> 3) & 1 for r in range(3))]
        for g in range(len(F4_t)):
            G2_vt5.append(S5_t3_4[t][g])
            G2_vs5.append([sum(P5_t3_44[t][g][i][h] for i in S2_idx) for h in range(nH5)])
    for g in range(len(F4_lam)):
        G2_vt5.append(S5_lam4[g])
        G2_vs5.append(P5_lam42[g][idx_gamma])
    for g in range(len(F4_beta)):
        G2_vt5.append(S5_beta4[g])
        G2_vs5.append([sum(P5_beta43[g][i][h] for i in beta_S2_set) for h in range(nH5)])
    require(len(G2_vt5) == 236, "G2 size != 236")

    M_5to6_edges = [[] for _ in range(nH6)]
    c_f5 = {}
    for h6, H in enumerate(F6_reps):
        cnts = {}
        for drop in range(6):
            verts = tuple(v for v in range(6) if v != drop)
            h5 = lu(c_f5, F5_map, 5, 0, induce(H, verts))
            cnts[h5] = cnts.get(h5, 0) + 1
        M_5to6_edges[h6] = list(cnts.items())

    # 3 exact rational adversarial out-regular graphons
    C4_adj = (1 << 1, 1 << 2, 1 << 3, 1 << 0)
    r_c4_6 = iterated_blowup_f6_exact(4, C4_adj, F6_map, nH6)

    G8_adj = [0] * 8
    for i in range(4):
        nxt = (i + 1) % 4
        G8_adj[2 * i] |= (1 << (2 * nxt)) | (1 << (2 * nxt + 1))
        G8_adj[2 * i + 1] |= (1 << (2 * nxt)) | (1 << (2 * nxt + 1))
    G8_adj[0] ^= (1 << 3)
    G8_adj[0] |= (1 << 1)
    G8_adj = tuple(G8_adj)
    edges_to_adj(8, [[u, v] for u in range(8) for v in range(8) if (G8_adj[u] >> v) & 1])
    w_g8 = [Fraction(1, 12), Fraction(1, 6), Fraction(1, 12), Fraction(1, 6),
            Fraction(1, 8), Fraction(1, 8), Fraction(1, 8), Fraction(1, 8)]
    for u in range(8):
        require(sum(w_g8[v] for v in range(8) if (G8_adj[u] >> v) & 1) == Fraction(1, 4), "G8^wt outdeg != 1/4")
    r_g8wt_6 = weighted_blowup_f6(8, G8_adj, w_g8, F6_map, nH6)

    G5_adj = (1 << 1, 1 << 2, 1 << 3, 1 << 0, 1 << 1)
    edges_to_adj(5, [[u, v] for u in range(5) for v in range(5) if (G5_adj[u] >> v) & 1])
    r_g5it_6 = iterated_blowup_f6_exact(5, G5_adj, F6_map, nH6)

    expected_sos_dims = {"e33": len(F3_reps), "beta44": len(F4_beta), "ne44": len(F4_ne)}
    for t in range(32):
        expected_sos_dims[f"t4_{t}"] = len(t4_bases[t][1])
    expected_wsos_dims = {wname: len(t3_bases[wt][1]) for wname, wt, _, _, _ in WSOS_SPECS}

    return {
        "F6_reps": F6_reps, "F5_reps": F5_reps, "F4_reps": F4_reps, "F3_reps": F3_reps,
        "F6_map": F6_map, "F5_map": F5_map, "F3_map": F3_map, "nH6": nH6, "nH5": nH5,
        "F3_lam": F3_lam, "F4_lam": F4_lam, "F5_lam": F5_lam,
        "map2_lam": map2_lam, "map3_lam": map3_lam, "map4_lam": map4_lam, "map5_lam": map5_lam,
        "F3_beta": F3_beta, "F4_beta": F4_beta, "F5_beta": F5_beta, "F4_ne": F4_ne,
        "map3_beta": map3_beta, "map4_beta": map4_beta, "map5_beta": map5_beta, "map4_ne": map4_ne,
        "t3_bases": t3_bases, "t4_bases": t4_bases, "t3_sig_map": t3_sig_map,
        "idx_alpha": idx_alpha, "idx_abar": idx_abar, "idx_gamma": idx_gamma,
        "beta_S2_set": beta_S2_set, "beta_F0_idx": beta_F0_idx, "idx_chibar_beta": idx_chibar_beta,
        "t4_sink_idx": t4_sink_idx, "P5_lam33": P5_lam33, "f5_lin_by_desc": f5_lin_by_desc,
        "G2_vt5": G2_vt5, "G2_vs5": G2_vs5, "M_5to6_edges": M_5to6_edges,
        "r_c4_6": r_c4_6, "r_g8wt_6": r_g8wt_6, "r_g5it_6": r_g5it_6,
        "expected_sos_dims": expected_sos_dims, "expected_wsos_dims": expected_wsos_dims,
    }


def validate_cert_algebra(cert, ctx):
    """Validate schema, PSD blocks (exact LDL^T + Sylvester), AM-GM cones, and linear multipliers."""
    check_exact_keys(cert, EXPECTED_CERT_KEYS, "root")
    require(isinstance(cert["format"], str) and len(cert["format"]) > 0, "bad format")
    require(cert["monotone_affine_all_c_ge_cstar"] is True, "monotone_affine_all_c_ge_cstar must be true")
    require(isinstance(cert["c"], list) and len(cert["c"]) == 2, "bad c")
    require(isinstance(cert["beta"], list) and len(cert["beta"]) == 2, "bad beta")
    c_num, c_den = require_int(cert["c"][0], "c[0]"), require_int(cert["c"][1], "c[1]")
    b_num, b_den = require_int(cert["beta"][0], "beta[0]"), require_int(cert["beta"][1], "beta[1]")
    require(c_den > 0 and b_den > 0, "nonpositive denominator in c/beta")
    c_frac = Fraction(c_num, c_den)
    b_frac = Fraction(b_num, b_den)
    require(c_frac > Fraction(1, 3) and c_frac < Fraction(1, 2), f"c out of range: {c_frac}")
    # CKLS (2015) published bound: beta(G) <= (1077/1250)*gamma(G).
    # Any beta_cert >= 1077/1250 (e.g. CSS beta_cert = 1) is a sound weaker premise;
    # any beta_cert < 1077/1250 is an UNPROVED stronger premise and strictly forbidden.
    require(Fraction(1077, 1250) <= b_frac <= Fraction(1, 1), f"unsound beta below CKLS bound 1077/1250 or above 1: {b_frac}")

    D_L = require_int(cert["D_L"], "D_L")
    D = require_int(cert["D"], "D")
    require(D_L >= 1 and D == D_L * D_L, f"D != D_L^2: {D} vs {D_L}^2")

    exp_sos = ctx["expected_sos_dims"]
    exp_wsos = ctx["expected_wsos_dims"]
    check_exact_keys(cert["L_f6_sos"], list(exp_sos.keys()), "L_f6_sos")
    check_exact_keys(cert["L_f6_wsos"], list(exp_wsos.keys()), "L_f6_wsos")

    Q_f6_sos = {}
    min_piv = None
    for name, dim in exp_sos.items():
        Qi, mp = verify_cholesky_ldlt_sylvester(cert["L_f6_sos"][name], D_L, dim, f"SOS:{name}")
        Q_f6_sos[name] = Qi
        min_piv = mp if min_piv is None else min(min_piv, mp)
    Q_f5_lam, mp = verify_cholesky_ldlt_sylvester(cert["L_f5_lam"], D_L, len(ctx["F3_lam"]), "SOS:f5_lam")
    min_piv = min(min_piv, mp)
    Q_wsos = {}
    for name, dim in exp_wsos.items():
        Qi, mp = verify_cholesky_ldlt_sylvester(cert["L_f6_wsos"][name], D_L, dim, f"WSOS:{name}")
        Q_wsos[name] = Qi
        min_piv = min(min_piv, mp)

    b_int = cert["out_reg_b"]
    require(isinstance(b_int, list) and len(b_int) == len(ctx["F5_lam"]), "out_reg_b wrong length")
    for k, v in enumerate(b_int):
        require_int(v, f"out_reg_b[{k}]")

    y6 = [0] * 4549
    seen_y6 = set()
    require(isinstance(cert["lin_f6_nz"], list), "lin_f6_nz must be list")
    for entry in cert["lin_f6_nz"]:
        require(isinstance(entry, list) and len(entry) == 2, "bad lin_f6_nz entry")
        idx = require_int(entry[0], "y6.idx")
        val = require_int(entry[1], "y6.val")
        require(0 <= idx < 4549 and idx not in seen_y6 and val >= 0, f"bad lin_f6_nz entry {entry}")
        seen_y6.add(idx)
        y6[idx] = val

    y5_list = []
    seen_y5 = set()
    require(isinstance(cert["lin_f5_nz"], list), "lin_f5_nz must be list")
    for entry in cert["lin_f5_nz"]:
        require(isinstance(entry, list) and len(entry) == 3, "bad lin_f5_nz entry")
        require_int(entry[0], "y5.idx")
        desc = entry[1]
        val = require_int(entry[2], "y5.val")
        require(isinstance(desc, str) and desc in ctx["f5_lin_by_desc"] and desc not in seen_y5 and val >= 0, f"bad lin_f5_nz {entry}")
        seen_y5.add(desc)
        y5_list.append((desc, val))

    g2_active = []
    seen_g2 = set()
    require(isinstance(cert["ckls_g2"], list), "ckls_g2 must be list")
    for entry in cert["ckls_g2"]:
        require(isinstance(entry, list) and len(entry) == 4, "bad ckls_g2 entry")
        idx, pi, wi, mui = (require_int(entry[k], f"g2[{k}]") for k in range(4))
        require(0 <= idx < 236 and idx not in seen_g2 and pi >= 0 and wi >= 0 and mui >= 0, f"bad g2 entry {entry}")
        require(4 * pi * wi >= mui * mui, f"AM-GM violated on ckls_g2[{idx}]: 4*{pi}*{wi} < {mui}^2")
        seen_g2.add(idx)
        g2_active.append((idx, pi, wi, mui))

    g3_active = []
    seen_g3 = set()
    require(isinstance(cert["ckls_g3"], list), "ckls_g3 must be list")
    for entry in cert["ckls_g3"]:
        require(isinstance(entry, list) and len(entry) == 4, "bad ckls_g3 entry")
        idx, pi, wi, mui = (require_int(entry[k], f"g3[{k}]") for k in range(4))
        require(0 <= idx < 6 and idx not in seen_g3 and pi >= 0 and wi >= 0 and mui >= 0, f"bad g3 entry {entry}")
        require(4 * pi * wi >= mui * mui, f"AM-GM violated on ckls_g3[{idx}]: 4*{pi}*{wi} < {mui}^2")
        seen_g3.add(idx)
        g3_active.append((idx, pi, wi, mui))

    return {
        "c_frac": c_frac, "b_frac": b_frac, "D_L": D_L, "D": D,
        "Q_f6_sos": Q_f6_sos, "Q_f5_lam": Q_f5_lam, "Q_wsos": Q_wsos,
        "min_piv": min_piv, "b_int": b_int, "y6": y6, "y5_list": y5_list,
        "g2_active": g2_active, "g3_active": g3_active,
    }


def evaluate_all_f6_exact(parsed, ctx):
    """Stream exact arbitrary-precision integer accumulation across all 6,583 F_6 graphs + 3 graphons."""
    nH6, nH5 = ctx["nH6"], ctx["nH5"]
    F6_reps, F4_reps = ctx["F6_reps"], ctx["F4_reps"]
    F3_map = ctx["F3_map"]
    map4_lam, map5_lam = ctx["map4_lam"], ctx["map5_lam"]
    map3_beta, map4_beta, map5_beta, map4_ne = ctx["map3_beta"], ctx["map4_beta"], ctx["map5_beta"], ctx["map4_ne"]
    t3_bases, t4_bases, t3_sig_map = ctx["t3_bases"], ctx["t4_bases"], ctx["t3_sig_map"]
    idx_alpha, idx_abar, idx_gamma = ctx["idx_alpha"], ctx["idx_abar"], ctx["idx_gamma"]
    beta_S2_set, beta_F0_idx, idx_chibar_beta = ctx["beta_S2_set"], ctx["beta_F0_idx"], ctx["idx_chibar_beta"]
    t4_sink_idx = ctx["t4_sink_idx"]

    b_frac = parsed["b_frac"]
    b_num, b_den = b_frac.numerator, b_frac.denominator
    Q_f5_lam = parsed["Q_f5_lam"]
    P5_lam33 = ctx["P5_lam33"]
    A5 = [0] * nH5
    B5 = [0] * nH5
    for h5 in range(nH5):
        s = 0
        for i in range(14):
            for j in range(14):
                v = P5_lam33[i][j][h5]
                if v:
                    s += Q_f5_lam[i][j] * v
        A5[h5] += s * b_den
    for desc, yi in parsed["y5_list"]:
        v0, vc = ctx["f5_lin_by_desc"][desc]
        for h5 in range(nH5):
            if v0[h5]:
                A5[h5] += yi * v0[h5] * b_den
            if vc[h5]:
                B5[h5] += yi * vc[h5] * b_den
    for idx, pi, wi, mui in parsed["g2_active"]:
        vt = ctx["G2_vt5"][idx]
        vs = ctx["G2_vs5"][idx]
        for h5 in range(nH5):
            if vs[h5] or vt[h5]:
                A5[h5] += mui * vs[h5] * b_den + pi * b_num * vt[h5]
                B5[h5] -= mui * vt[h5] * b_den

    A_int = [0] * nH6
    B_int = [0] * nH6
    for h6 in range(nH6):
        sa = 0
        sb = 0
        for h5, mraw in ctx["M_5to6_edges"][h6]:
            sa += A5[h5] * mraw
            sb += B5[h5] * mraw
        A_int[h6] = sa
        B_int[h6] = sb

    g2_w_map = {idx: wi for idx, _, wi, _ in parsed["g2_active"]}
    g3_map = {t4_sink_idx[idx]: (pi, wi, mui) for idx, pi, wi, mui in parsed["g3_active"]}

    t3_S2_F0 = {}
    t3_chi5 = {}
    for t in (2, 5):
        _, F4_t, _, F5_t, _ = t3_bases[t]
        S2 = {i for i, f in enumerate(F4_t) if f[3] == 0 and not all((f[r] >> 3) & 1 for r in range(3))}
        F0 = [i for i, f in enumerate(F4_t) if f[3] == 0 and all((f[r] >> 3) & 1 for r in range(3))][0]
        chi = [
            i for i, f in enumerate(F5_t)
            if all(((f[r] >> 3) & 1) and ((f[r] >> 4) & 1) for r in range(3))
            and not (((f[3] >> 4) & 1) or ((f[4] >> 3) & 1))
        ][0]
        t3_S2_F0[t] = (S2, F0)
        t3_chi5[t] = chi

    t4_sink_off = {}
    t4_sink_S2_F0 = {}
    cur_off = 1429 + 1621 + len(t3_bases[2][3]) + len(t3_bases[5][3])
    for t in t4_sink_idx:
        _, F5_t, _ = t4_bases[t]
        t4_sink_off[t] = cur_off
        S2 = {i for i, f in enumerate(F5_t) if f[4] == 0 and not all((f[r] >> 4) & 1 for r in range(4))}
        F0l = [i for i, f in enumerate(F5_t) if f[4] == 0 and all((f[r] >> 4) & 1 for r in range(4))]
        t4_sink_S2_F0[t] = (S2, F0l[0] if F0l else -1)
        cur_off += len(F5_t)
    p5_off = cur_off
    require(p5_off + 32 == 4549, "y6 layout mismatch")

    sig4_to_t4 = {t4_bases[t][0]: t for t in range(32)}
    sig5_to_p5 = {}
    for t in range(32):
        s5 = [0, 1, 1, 1, 1]
        for i in range(4):
            for j in range(4):
                if (F4_reps[t][i] >> j) & 1:
                    s5[i + 1] |= (1 << (j + 1))
        sig5_to_p5[tuple(s5)] = t

    wsos_by_t = {}
    for idx_w, (_, wt, wkind, wa, wb) in enumerate(WSOS_SPECS):
        wsos_by_t.setdefault(wt, []).append((idx_w, wkind, wa, wb))

    e33_splits = [(c1, tuple(v for v in range(6) if v not in c1)) for c1 in itertools.combinations(range(6), 3)]
    lam52_choices = [(r, ex, tuple(v for v in range(6) if v != r and v != ex)) for r in range(6) for ex in range(6) if ex != r]
    lam43_choices = [
        (r, v1, tuple(v for v in range(6) if v != r and v not in v1))
        for r in range(6) for v1 in itertools.combinations([x for x in range(6) if x != r], 3)
    ]
    ord2_44_choices = []
    ord2_53_choices = []
    for r0 in range(6):
        for r1 in range(6):
            if r0 == r1:
                continue
            rem = [v for v in range(6) if v != r0 and v != r1]
            for v1 in itertools.combinations(rem, 2):
                ord2_44_choices.append((r0, r1, v1, tuple(v for v in rem if v not in v1)))
            for ex in rem:
                ord2_53_choices.append((r0, r1, ex, tuple(v for v in rem if v != ex)))
    ord3_choices = [(p3, tuple(v for v in range(6) if v not in p3)) for p3 in itertools.permutations(range(6), 3)]
    ord4_choices = [(p4, tuple(v for v in range(6) if v not in p4)) for p4 in itertools.permutations(range(6), 4)]

    c_f3, c_l4_6, c_l5_6, c_b3, c_b4_6, c_b5_6, c_n4_6 = {}, {}, {}, {}, {}, {}, {}
    c_t3_f5 = {2: {}, 5: {}}
    c_t3_f4 = [{} for _ in range(6)]
    c_t4_f5 = [{} for _ in range(32)]

    def lu(cache, fmap, n, k, adj):
        v = cache.get(adj)
        if v is None:
            v = fmap[canon_flag(n, k, adj)]
            cache[adj] = v
        return v

    reg_err_c4 = [Fraction(0)] * len(ctx["F5_lam"])
    reg_err_wt = [Fraction(0)] * len(ctx["F5_lam"])
    reg_err_it = [Fraction(0)] * len(ctx["F5_lam"])
    r_c4_6, r_g8wt_6, r_g5it_6 = ctx["r_c4_6"], ctx["r_g8wt_6"], ctx["r_g5it_6"]

    Q_sos = parsed["Q_f6_sos"]
    Q_wsos = parsed["Q_wsos"]
    b_int = parsed["b_int"]
    y6 = parsed["y6"]
    Qe33 = Q_sos["e33"]
    Qb44 = Q_sos["beta44"]
    Qn44 = Q_sos["ne44"]

    for h6, H in enumerate(F6_reps):
        sa_h = 0
        sb_h = 0

        # 1) e33 (scale 36)
        for v1, v2 in e33_splits:
            i1 = lu(c_f3, F3_map, 3, 0, induce(H, v1))
            i2 = lu(c_f3, F3_map, 3, 0, induce(H, v2))
            sa_h += Qe33[i1][i2] * 36

        # 2) lam52 + S_lam5 (scale 24)
        l52_cnt = {}
        sl5_cnt = {}
        for r, ex, rest4 in lam52_choices:
            g = lu(c_l5_6, map5_lam, 5, 1, induce(H, (r,) + rest4))
            k2 = idx_alpha if ((H[r] >> ex) & 1) else (idx_abar if ((H[ex] >> r) & 1) else idx_gamma)
            l52_cnt[(g, k2)] = l52_cnt.get((g, k2), 0) + 24
            sl5_cnt[g] = sl5_cnt.get(g, 0) + 24
        rc4, rwt, rit = r_c4_6[h6], r_g8wt_6[h6], r_g5it_6[h6]
        if rc4 or rwt or rit:
            for (g, k2), v720 in l52_cnt.items():
                if k2 == idx_alpha:
                    if rc4:
                        reg_err_c4[g] += v720 * rc4
                    if rwt:
                        reg_err_wt[g] += v720 * rwt
                    if rit:
                        reg_err_it[g] += v720 * rit
            for g, v720 in sl5_cnt.items():
                if rc4:
                    reg_err_c4[g] -= Fraction(1, 3) * v720 * rc4
                if rwt:
                    reg_err_wt[g] -= Fraction(1, 4) * v720 * rwt
                if rit:
                    reg_err_it[g] -= Fraction(1, 4) * v720 * rit
        for (g, k2), v720 in l52_cnt.items():
            if k2 == idx_alpha and b_int[g]:
                sa_h += b_int[g] * v720
            yi = y6[g]
            if yi:
                if k2 == idx_gamma:
                    sa_h += yi * v720
                    sb_h -= yi * v720
                elif k2 == idx_abar:
                    sb_h -= yi * v720
        for g, v720 in sl5_cnt.items():
            if b_int[g]:
                sb_h -= b_int[g] * v720

        # 3) lam43 chi (scale 12)
        for r, v1, v2 in lam43_choices:
            a, b = v2
            if ((H[r] >> a) & 1) and ((H[r] >> b) & 1) and not (((H[a] >> b) & 1) or ((H[b] >> a) & 1)):
                g = lu(c_l4_6, map4_lam, 4, 1, induce(H, (r,) + v1))
                wi = g2_w_map.get(42 + g, 0)
                if wi:
                    sa_h += wi * 12

        # 4) beta44 & ne44 (scale 4)
        for r0, r1, v1, v2 in ord2_44_choices:
            if (H[r1] >> r0) & 1:
                i1 = lu(c_b4_6, map4_beta, 4, 2, induce(H, (r0, r1) + v1))
                i2 = lu(c_b4_6, map4_beta, 4, 2, induce(H, (r0, r1) + v2))
                sa_h += Qb44[i1][i2] * 4
                if i1 == idx_chibar_beta:
                    wi = g2_w_map.get(147 + i2, 0)
                    if wi:
                        sa_h += wi * 4
            elif not ((H[r0] >> r1) & 1):
                i1 = lu(c_n4_6, map4_ne, 4, 2, induce(H, (r0, r1) + v1))
                i2 = lu(c_n4_6, map4_ne, 4, 2, induce(H, (r0, r1) + v2))
                sa_h += Qn44[i1][i2] * 4

        # 5) beta53 (scale 6)
        for r0, r1, ex, v1 in ord2_53_choices:
            if (H[r1] >> r0) & 1:
                g = lu(c_b5_6, map5_beta, 5, 2, induce(H, (r0, r1) + v1))
                yi = y6[1429 + g]
                if yi:
                    k3 = lu(c_b3, map3_beta, 3, 2, induce(H, (r0, r1, ex)))
                    if k3 in beta_S2_set:
                        sa_h += yi * 6
                    if k3 != beta_F0_idx:
                        sb_h -= yi * 6

        # 6) Order-3: t3_2, t3_5 (scale 2) + 7 Volec WSOS (scale 1)
        for p3, rem in ord3_choices:
            t = t3_sig_map.get(induce(H, p3))
            if t is None:
                continue
            r0, r1, r2 = p3
            a, b, c_v = rem
            if t in (2, 5):
                _, _, m4, _, m5 = t3_bases[t]
                t_off = 1429 + 1621 if t == 2 else (1429 + 1621 + len(t3_bases[2][3]))
                g2_off = 0 if t == 2 else len(t3_bases[2][1])
                S2, F0 = t3_S2_F0[t]
                chi = t3_chi5[t]
                for ex, pair in ((a, (b, c_v)), (b, (a, c_v)), (c_v, (a, b))):
                    g = lu(c_t3_f5[t], m5, 5, 3, induce(H, (r0, r1, r2) + pair))
                    k4 = lu(c_t3_f4[t], m4, 4, 3, induce(H, (r0, r1, r2, ex)))
                    yi = y6[t_off + g]
                    if yi:
                        if k4 in S2:
                            sa_h += yi * 2
                        if k4 != F0:
                            sb_h -= yi * 2
                    if g == chi:
                        wi = g2_w_map.get(g2_off + k4, 0)
                        if wi:
                            sa_h += wi * 2
            if t in wsos_by_t:
                _, _, m4, _, _ = t3_bases[t]
                specs_t = wsos_by_t[t]
                ia = lu(c_t3_f4[t], m4, 4, 3, induce(H, (r0, r1, r2, a)))
                ib = lu(c_t3_f4[t], m4, 4, 3, induce(H, (r0, r1, r2, b)))
                ic = lu(c_t3_f4[t], m4, 4, 3, induce(H, (r0, r1, r2, c_v)))
                for i1, i2, w in ((ia, ib, c_v), (ib, ia, c_v), (ia, ic, b), (ic, ia, b), (ib, ic, a), (ic, ib, a)):
                    for idx_w, wkind, wa, wb in specs_t:
                        Qw = Q_wsos[WSOS_SPECS[idx_w][0]]
                        qval = Qw[i1][i2]
                        if not qval:
                            continue
                        if wkind == 0:
                            any_in = ((H[w] >> r0) & 1) or ((H[w] >> r1) & 1) or ((H[w] >> r2) & 1)
                            if not any_in:
                                if not (((H[r0] >> w) & 1) and ((H[r1] >> w) & 1) and ((H[r2] >> w) & 1)):
                                    sa_h += qval
                                    sb_h -= qval
                            else:
                                sb_h -= qval
                        else:
                            u = p3[wa]
                            v = p3[wb]
                            any_in = ((H[w] >> u) & 1) or ((H[w] >> v) & 1)
                            if not any_in:
                                if not (((H[u] >> w) & 1) and ((H[v] >> w) & 1)):
                                    sa_h += qval
                                    sb_h -= qval
                            else:
                                sb_h -= qval

        # 7) All 32 Order-4 SOS + sink t4 ind/CKLS + 32 order-5 indeg-4 ind
        indegs = [sum(1 for u in range(6) if (H[u] >> v) & 1) for v in range(6)]
        t4_g3 = {}
        for p4, (a, b) in ord4_choices:
            r0, r1, r2, r3 = p4
            t = sig4_to_t4.get(induce(H, p4))
            if t is not None:
                _, _, m5 = t4_bases[t]
                f1 = induce(H, (r0, r1, r2, r3, a))
                f2 = induce(H, (r0, r1, r2, r3, b))
                i1 = lu(c_t4_f5[t], m5, 5, 4, f1)
                i2 = lu(c_t4_f5[t], m5, 5, 4, f2)
                Qt = Q_sos[f"t4_{t}"]
                sa_h += 2 * Qt[i1][i2]
                if t in t4_sink_off:
                    s_off = t4_sink_off[t]
                    S2, F0 = t4_sink_S2_F0[t]
                    y1 = y6[s_off + i1]
                    if y1:
                        if i2 in S2:
                            sa_h += y1
                        if i2 != F0:
                            sb_h -= y1
                    y2 = y6[s_off + i2]
                    if y2:
                        if i1 in S2:
                            sa_h += y2
                        if i1 != F0:
                            sb_h -= y2
                    st = t4_g3.get(t)
                    if st is None:
                        st = [0, 0, 0]
                        t4_g3[t] = st
                    st[0] += 2
                    if f1[4] == 0 and not all((f1[r] >> 4) & 1 for r in range(4)):
                        st[1] += 1
                    if f2[4] == 0 and not all((f2[r] >> 4) & 1 for r in range(4)):
                        st[1] += 1
                    if all(((f1[r] >> 4) & 1) and ((f2[r] >> 4) & 1) for r in range(4)):
                        if not (((H[a] >> b) & 1) or ((H[b] >> a) & 1)):
                            st[2] += 2
            if indegs[r0] >= 4:
                for r4, w in ((a, b), (b, a)):
                    q = sig5_to_p5.get(induce(H, (r0, r1, r2, r3, r4)))
                    if q is not None:
                        yq = y6[p5_off + q]
                        if yq:
                            sb_h -= yq
                            if not any((H[w] >> u) & 1 for u in (r0, r1, r2, r3, r4)):
                                if all((H[u] >> w) & 1 for u in (r0, r1, r2, r3, r4)):
                                    sb_h += yq
                                else:
                                    sa_h += yq

        A_int[h6] += sa_h * b_den
        B_int[h6] += sb_h * b_den
        for t, (vt, vs, vc) in t4_g3.items():
            g3t = g3_map.get(t)
            if g3t is not None:
                pi, wi, mui = g3t
                A_int[h6] += mui * vs * b_den + pi * b_num * vt + wi * vc * b_den
                B_int[h6] -= mui * vt * b_den

    require(all(x == 0 for x in reg_err_c4), "iter-C4 out-regularity nonzero")
    require(all(x == 0 for x in reg_err_wt), "G8^wt out-regularity nonzero")
    require(all(x == 0 for x in reg_err_it), "iter-G5 out-regularity nonzero")
    return A_int, B_int


def check_final_inequalities(A_int, B_int, parsed, ctx):
    nH6 = ctx["nH6"]
    c_frac = parsed["c_frac"]
    b_frac = parsed["b_frac"]
    D = parsed["D"]
    c_num, c_den = c_frac.numerator, c_frac.denominator
    b_den = b_frac.denominator
    denom_F = 720 * D * b_den * c_den
    denom_dF = 720 * D * b_den

    F_num = [A_int[h] * c_den + B_int[h] * c_num for h in range(nH6)]
    bad_F = sum(1 for x in F_num if x >= 0)
    bad_B = sum(1 for x in B_int if x > 0)
    require(bad_F == 0, f"F(c*, H) >= 0 on {bad_F} graphs")
    require(bad_B == 0, f"F'(c*, H) > 0 on {bad_B} graphs")

    # Exact rational root max_h A_int[h] / (-B_int[h])
    worst_root = None
    worst_root_h = -1
    for h in range(nH6):
        require(B_int[h] < 0, f"B_int[{h}] == 0")
        rt = Fraction(A_int[h], -B_int[h])
        if worst_root is None or rt > worst_root:
            worst_root = rt
            worst_root_h = h
    require(worst_root < c_frac, f"exact_root {worst_root} >= c* {c_frac}")

    # Adversarial graphons: F(c_g, r_g) >= 0 and F(c*, r_g) < 0!
    adv = {}
    for gname, cg, rg in (
        ("iter_C4_c1_3", Fraction(1, 3), ctx["r_c4_6"]),
        ("G8_wt_c1_4", Fraction(1, 4), ctx["r_g8wt_6"]),
        ("iter_G5_c1_4", Fraction(1, 4), ctx["r_g5it_6"]),
    ):
        val_cg = sum((A_int[h] + cg * B_int[h]) * rg[h] for h in range(nH6)) / denom_dF
        val_cs = sum(F_num[h] * rg[h] for h in range(nH6)) / denom_F
        require(val_cg >= 0, f"adversarial graphon soundness fail on {gname}: {val_cg} < 0")
        require(val_cs < 0, f"adversarial graphon refutation fail on {gname}: {val_cs} >= 0")
        adv[gname] = {
            "F_at_cg": format_dec_signed(val_cg, 6),
            "F_at_cstar": format_dec_signed(val_cs, 6),
            "status": "PASS",
        }

    max_F = max(F_num)
    max_dF = max(B_int)
    return {
        "c_star": f"{c_num}/{c_den}",
        "beta": f"{b_frac.numerator}/{b_frac.denominator}",
        "exact_root": f"{worst_root.numerator}/{worst_root.denominator}",
        "exact_root_dec12": format_dec_signed(worst_root, 12)[1:],
        "exact_root_row": worst_root_h,
        "graphs_checked": nH6,
        "psd_blocks_checked": len(parsed["Q_f6_sos"]) + 1 + len(parsed["Q_wsos"]),
        "ckls_cones_checked": len(parsed["g2_active"]) + len(parsed["g3_active"]),
        "max_F_dec8": format_dec_signed(Fraction(max_F, denom_F), 8),
        "max_dF_dec8": format_dec_signed(Fraction(max_dF, denom_dF), 8),
        "violations_F": bad_F,
        "violations_dF": bad_B,
        "adversarial_graphons": adv,
        "status": "CERTIFIED_PASS",
    }


def run_negative_controls(cert, A_int, B_int, parsed, ctx):
    results = {}

    def expect_fail(name, fn):
        try:
            fn()
        except CertError as exc:
            results[name] = f"REJECTED: {exc}"
            return
        raise CertError(f"Negative control {name} was UNEXPECTEDLY ACCEPTED!")

    # NC1: JSON float injected
    expect_fail("NC1_json_float_injected", lambda: json.loads('{"c": 0.33839}', parse_float=forbid_json_float))

    # NC2: Unexpected extra root key
    def nc2():
        c = dict(cert)
        c["rogue_field"] = 1
        validate_cert_algebra(c, ctx)
    expect_fail("NC2_schema_extra_key", nc2)

    # NC3: Non-positive Cholesky diagonal L_int[0][0] = 0
    def nc3():
        c = dict(cert)
        c["L_f5_lam"] = deepcopy(cert["L_f5_lam"])
        c["L_f5_lam"][0][0] = 0
        validate_cert_algebra(c, ctx)
    expect_fail("NC3_nonpositive_cholesky_diag", nc3)

    # NC4: AM-GM cone violation 4*p*w < mu^2
    def nc4():
        c = dict(cert)
        c["ckls_g2"] = deepcopy(cert["ckls_g2"])
        idx, pi, wi, mui = c["ckls_g2"][0]
        c["ckls_g2"][0] = [idx, pi, wi, mui + 1000000000000]
        validate_cert_algebra(c, ctx)
    expect_fail("NC4_amgm_cone_violated", nc4)

    # NC5: Negative lin_f6_nz multiplier
    def nc5():
        c = dict(cert)
        c["lin_f6_nz"] = [[cert["lin_f6_nz"][0][0], -1]] + cert["lin_f6_nz"][1:]
        validate_cert_algebra(c, ctx)
    expect_fail("NC5_negative_y6_multiplier", nc5)

    # NC6: Negative lin_f5_nz multiplier
    def nc6():
        c = dict(cert)
        c["lin_f5_nz"] = [[0, "ind4_q0", -1]]
        validate_cert_algebra(c, ctx)
    expect_fail("NC6_negative_y5_multiplier", nc6)

    # NC7: Over-tight c* strictly below exact root (33838/100000 < 0.338389976883)
    def nc7():
        p2 = dict(parsed)
        p2["c_frac"] = Fraction(33838, 100000)
        check_final_inequalities(A_int, B_int, p2, ctx)
    expect_fail("NC7_overtight_c_below_exact_root", nc7)

    # NC8: D != D_L^2 mismatch
    def nc8():
        c = dict(cert)
        c["D"] = cert["D"] + 1
        validate_cert_algebra(c, ctx)
    expect_fail("NC8_bad_D_not_square_of_DL", nc8)

    # NC9: unsound beta below published CKLS bound 1077/1250 (unproved stronger premise!)
    def nc9():
        c = dict(cert)
        c["beta"] = [1076, 1250]
        validate_cert_algebra(c, ctx)
    expect_fail("NC9_unsound_beta_below_ckls", nc9)

    # NC10: Missing PSD block key in L_f6_sos
    def nc10():
        c = dict(cert)
        sos = dict(cert["L_f6_sos"])
        del sos["e33"]
        c["L_f6_sos"] = sos
        validate_cert_algebra(c, ctx)
    expect_fail("NC10_missing_psd_block_key", nc10)

    return {"count": len(results), "controls": results}


def main():
    t0 = time.monotonic_ns()
    here = Path(__file__).resolve().parent
    cert_path = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else (here / "c96a_ub_cert.json")
    basis_path = Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else (here / "f6_basis_graphs.json")

    cert_raw = cert_path.read_bytes()
    basis_raw = basis_path.read_bytes()
    cert_sha = hashlib.sha256(cert_raw).hexdigest()
    basis_sha = hashlib.sha256(basis_raw).hexdigest()

    cert = json.loads(cert_raw.decode("utf-8"), parse_float=forbid_json_float)
    basis = json.loads(basis_raw.decode("utf-8"), parse_float=forbid_json_float)

    ctx = build_flag_context(basis)
    parsed = validate_cert_algebra(cert, ctx)
    A_int, B_int = evaluate_all_f6_exact(parsed, ctx)
    ver = check_final_inequalities(A_int, B_int, parsed, ctx)
    ncs = run_negative_controls(cert, A_int, B_int, parsed, ctx)
    elapsed_ms = (time.monotonic_ns() - t0) // 1000000

    out = {
        "engine": "Engine1_PurePython_ZeroFloat",
        "constant": "C_96a",
        "cert_file": cert_path.name,
        "cert_sha256": cert_sha,
        "basis_file": basis_path.name,
        "basis_sha256": basis_sha,
        "optimize_flag": int(sys.flags.optimize),
        "elapsed_ms": elapsed_ms,
        "verification": ver,
        "negative_controls": ncs,
    }
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
