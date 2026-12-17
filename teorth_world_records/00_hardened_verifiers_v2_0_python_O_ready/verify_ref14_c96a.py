#!/usr/bin/env python3
"""
Hostile Referee #14 Clean-Room Engine-3 Verifier for C_96a UB (WR #51):
  Caccetta-Haggkvist Directed Triangle Threshold C_96a < 33839/100000 = 0.338390.

ZERO shared code with Hunter Delta's Engine 1 or Engine 2:
  - Enforces the CORRECTED CKLS beta soundness guard: beta >= 1077/1250
    (catching Hunter Delta's inverted `beta <= 1077/1250` bug!).
  - Re-enumerates F_3 (6), F_4 (32), F_5 (317), F_6 (6,583) and all 52 rooted flag bases
    independently from scratch and verifies exact 1-to-1 bijections.
  - Verifies ALL 43/43 PSD blocks via BLIND exact integer Bareiss fraction-free Gaussian
    elimination (Sylvester's criterion: every leading principal minor Delta_k > 0 computed
    directly from Q_int = L_int * L_int^T WITHOUT using L_int during elimination!).
  - Verifies all 242/242 CKLS AM-GM cones (4*p*w >= mu^2, unique indices, p,w,mu >= 0),
    all non-negative linear multipliers, exact lin_f5_nz == [] check (while still supporting
    general lin_f5_nz for tamper testing), exact F(c*, H) < 0, F'(c*, H) < 0, F'' == 0 on
    ALL 6,583 F_6 graphs, exact affine root < 33839/100000, and 3 adversarial graphons.
  - Zero floats, zero ast.Assert, zero eval/exec/pickle/shell=True, zero hardcoded paths.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import sys
import time
from fractions import Fraction
from pathlib import Path


class Ref14Error(ValueError):
    """Explicit verification failure (active under python -O)."""


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise Ref14Error(msg)


def reject_float(tok: str):
    raise Ref14Error(f"Forbidden JSON float token: {tok}")


def parse_i(val, name: str) -> int:
    must(type(val) is int, f"{name}: expected int, got {type(val).__name__}")
    return val


def exact_keys(d: dict, expected: set[str], name: str) -> None:
    must(isinstance(d, dict), f"{name}: expected dict")
    got = set(d.keys())
    must(got == expected, f"{name}: key mismatch missing={sorted(expected - got)} extra={sorted(got - expected)}")


def format_signed_dec(f: Fraction, digits: int) -> str:
    sign = "-" if f < 0 else "+"
    af = -f if f < 0 else f
    sc = 10 ** digits
    v = (af.numerator * sc) // af.denominator
    return f"{sign}{v // sc}.{v % sc:0{digits}d}"


# ---------------------------------------------------------------------------
# 1. Clean-Room Oriented Graph & Flag Enumeration (Bitmask Adjacency)
# ---------------------------------------------------------------------------

def parse_oriented_c3free(n: int, edges: list) -> tuple[int, ...]:
    """Build n-vertex adjacency bitmask tuple and certify simple oriented & C3-free."""
    must(isinstance(edges, list), "edges must be list")
    out_mask = [0] * n
    for e in edges:
        must(isinstance(e, list) and len(e) == 2, "edge must have length 2")
        u = parse_i(e[0], "u")
        v = parse_i(e[1], "v")
        must(0 <= u < n and 0 <= v < n and u != v, "edge endpoint out of range")
        must(((out_mask[u] >> v) & 1) == 0, "duplicate arc")
        must(((out_mask[v] >> u) & 1) == 0, "directed 2-cycle found")
        out_mask[u] |= 1 << v
    # Check C3-free via bitmask intersection: u -> v -> w -> u iff (out[v] & in[u]) != 0
    in_mask = [0] * n
    for u in range(n):
        for v in range(n):
            if (out_mask[u] >> v) & 1:
                in_mask[v] |= 1 << u
    for u in range(n):
        ou = out_mask[u]
        iu = in_mask[u]
        for v in range(n):
            if (ou >> v) & 1:
                must((out_mask[v] & iu) == 0, "directed 3-cycle C3 found")
    return tuple(out_mask)


def flag_canonical_key(n: int, k: int, adj: tuple[int, ...]) -> int:
    """Exact isomorphism-invariant canonical integer for an (n, k)-flag (roots 0..k-1 fixed)."""
    # Compute vertex invariant tuple (root-relation-code, outdeg, indeg) for non-roots
    in_deg = [0] * n
    for u in range(n):
        ou = adj[u]
        for v in range(n):
            if (ou >> v) & 1:
                in_deg[v] += 1

    buckets: dict[tuple[int, int, int], list[int]] = {}
    for v in range(k, n):
        r_sig = 0
        for r in range(k):
            if (adj[r] >> v) & 1:
                code = 1
            elif (adj[v] >> r) & 1:
                code = 2
            else:
                code = 0
            r_sig = r_sig * 3 + code
        inv = (r_sig, adj[v].bit_count(), in_deg[v])
        buckets.setdefault(inv, []).append(v)

    ordered_groups = [buckets[key] for key in sorted(buckets.keys())]
    roots = tuple(range(k))
    best = -1
    for choice in itertools.product(*(itertools.permutations(g) for g in ordered_groups)):
        perm = roots + tuple(v for part in choice for v in part)
        val = 0
        for a in range(n):
            pa = perm[a]
            opa = adj[pa]
            for b in range(a + 1, n):
                pb = perm[b]
                if (opa >> pb) & 1:
                    trit = 1
                elif (adj[pb] >> pa) & 1:
                    trit = 2
                else:
                    trit = 0
                val = val * 3 + trit
        if best < 0 or val < best:
            best = val
    return best


def enumerate_all_c3free_flags(n: int, k: int, root_adj: tuple[int, ...]) -> set[int]:
    """Inductively enumerate EVERY C3-free (n, k)-flag extending root_adj (canonical keys)."""
    frontier: list[tuple[int, ...]] = [tuple(root_adj)]
    for cur_sz in range(k, n):
        next_layer: dict[int, tuple[int, ...]] = {}
        for g in frontier:
            # Build in-masks of existing vertices for O(1) triangle tests
            g_in = [0] * cur_sz
            for u in range(cur_sz):
                for v in range(cur_sz):
                    if (g[u] >> v) & 1:
                        g_in[v] |= 1 << u

            # Enumerate pairs of disjoint masks (to_new, from_new) of length cur_sz:
            # A C3 involving new vertex `cur_sz` exists iff there exist u in to_new and w in from_new with w -> u,
            # i.e. (out_of_from_new & to_new) != 0!
            # Loop over from_new first, compute forbidden = union_{w in from_new} g[w], then iterate subsets of (~(from_new | forbidden))!
            full = (1 << cur_sz) - 1
            for from_new in range(1 << cur_sz):
                forb = from_new
                tmp = from_new
                while tmp:
                    lsb = tmp & -tmp
                    w = lsb.bit_length() - 1
                    forb |= g[w]
                    tmp ^= lsb
                allowed_to = full & (~forb)
                # Iterate all submasks of allowed_to (including 0)
                sub = allowed_to
                while True:
                    to_new = sub
                    new_adj = list(g) + [from_new]
                    t2 = to_new
                    while t2:
                        lsb = t2 & -t2
                        u = lsb.bit_length() - 1
                        new_adj[u] |= 1 << cur_sz
                        t2 ^= lsb
                    tup = tuple(new_adj)
                    ck = flag_canonical_key(cur_sz + 1, k, tup)
                    if ck not in next_layer:
                        next_layer[ck] = tup
                    if sub == 0:
                        break
                    sub = (sub - 1) & allowed_to
        frontier = list(next_layer.values())
    return {flag_canonical_key(n, k, g) for g in frontier}


def check_basis_exact_bijection(n: int, k: int, root_adj: tuple[int, ...], reps: list[tuple[int, ...]], label: str) -> dict[int, int]:
    expected_keys = enumerate_all_c3free_flags(n, k, root_adj)
    index_map: dict[int, int] = {}
    for idx, adj in enumerate(reps):
        for r1 in range(k):
            for r2 in range(k):
                must(((adj[r1] >> r2) & 1) == ((root_adj[r1] >> r2) & 1), f"{label}[{idx}] root mismatch")
        ck = flag_canonical_key(n, k, adj)
        must(ck not in index_map, f"{label}: duplicate isomorphic flag at {idx}")
        index_map[ck] = idx
    must(set(index_map.keys()) == expected_keys, f"{label}: bijection mismatch got={len(index_map)} exp={len(expected_keys)}")
    return index_map


def induced_sub(adj: tuple[int, ...], verts: tuple[int, ...]) -> tuple[int, ...]:
    m = len(verts)
    out = [0] * m
    for i in range(m):
        ai = adj[verts[i]]
        bits = 0
        for j in range(m):
            if (ai >> verts[j]) & 1:
                bits |= 1 << j
        out[i] = bits
    return tuple(out)


# ---------------------------------------------------------------------------
# 2. Blind Exact Integer Bareiss Sylvester Positive-Definiteness Verifier
# ---------------------------------------------------------------------------

def blind_bareiss_sylvester_pd(Q_int: list[list[int]], name: str) -> tuple[int, Fraction]:
    """
    Forget L_int completely! Run exact fraction-free Bareiss Gaussian elimination directly on Q_int
    to compute ALL exact leading principal minors Delta_1, ..., Delta_m in arbitrary-precision integers,
    certifying symmetry and Delta_k > 0 for all k = 1..m (Sylvester's criterion for strict PD!).
    Also returns the minimum exact LDL^T pivot Delta_k / Delta_{k-1}.
    """
    m = len(Q_int)
    must(m >= 1, f"{name}: empty matrix")
    for i in range(m):
        must(len(Q_int[i]) == m, f"{name}: non-square matrix")
        for j in range(i + 1, m):
            must(Q_int[i][j] == Q_int[j][i], f"{name}: asymmetric at ({i},{j})")

    A = [row[:] for row in Q_int]
    prev_piv = 1
    min_pivot_ratio = None
    for k in range(m):
        piv = A[k][k]
        must(piv > 0, f"{name}: non-positive leading principal minor Delta_{k+1} = {piv}")
        ratio = Fraction(piv, prev_piv)
        if min_pivot_ratio is None or ratio < min_pivot_ratio:
            min_pivot_ratio = ratio
        for i in range(k + 1, m):
            aik = A[i][k]
            row_i = A[i]
            row_k = A[k]
            for j in range(k + 1, m):
                num = piv * row_i[j] - aik * row_k[j]
                if prev_piv != 1:
                    q, rem = divmod(num, prev_piv)
                    must(rem == 0, f"{name}: Bareiss exact divisibility failure at k={k}, ({i},{j})")
                    row_i[j] = q
                else:
                    row_i[j] = num
        prev_piv = piv
    return prev_piv, min_pivot_ratio


def verify_psd_cholesky_and_blind_sylvester(L_rows: list, D_L: int, dim: int, name: str) -> tuple[list[list[int]], Fraction]:
    must(isinstance(L_rows, list) and len(L_rows) == dim, f"{name}: dim mismatch")
    for i in range(dim):
        row = L_rows[i]
        must(isinstance(row, list) and len(row) == i + 1, f"{name}: row {i} length mismatch")
        for j in range(i + 1):
            parse_i(row[j], f"{name}[{i}][{j}]")
        must(row[i] >= 1, f"{name}: L[{i}][{i}] = {row[i]} < 1")

    # Form exact symmetric integer matrix Q_int = L_int * L_int^T
    Q_int = [[0] * dim for _ in range(dim)]
    for i in range(dim):
        Li = L_rows[i]
        for j in range(i, dim):
            Lj = L_rows[j]
            s = 0
            for k in range(i + 1):
                s += Li[k] * Lj[k]
            Q_int[i][j] = s
            Q_int[j][i] = s

    # Independent blind Bareiss Sylvester PD verification on Q_int alone!
    det_Q, min_piv_int = blind_bareiss_sylvester_pd(Q_int, name)
    # Cross-check exact determinant identity: det(L * L^T) == (prod_i L[i][i])^2
    prod_diag = 1
    for i in range(dim):
        prod_diag *= L_rows[i][i]
    must(det_Q == prod_diag * prod_diag, f"{name}: det(Q_int) != prod(L_ii)^2")
    return Q_int, min_piv_int / Fraction(D_L * D_L, 1)


# ---------------------------------------------------------------------------
# 3. Adversarial Graphon Exact Density Vectors
# ---------------------------------------------------------------------------

def blowup_density_f6(n_parts: int, adj: tuple[int, ...], weights: list[Fraction], f6_map: dict[int, int], nH6: int) -> list[Fraction]:
    must(sum(weights) == 1, "weights do not sum to 1")
    dens = [Fraction(0)] * nH6
    for tup in itertools.combinations_with_replacement(range(n_parts), 6):
        cnts: dict[int, int] = {}
        for x in tup:
            cnts[x] = cnts.get(x, 0) + 1
        mult = 720
        prob = Fraction(1)
        for x, c in cnts.items():
            for t in range(2, c + 1):
                mult //= t
            prob *= weights[x] ** c
        g = [0] * 6
        for i in range(6):
            bi = tup[i]
            for j in range(6):
                bj = tup[j]
                if bi != bj and ((adj[bi] >> bj) & 1):
                    g[i] |= 1 << j
        hid = f6_map[flag_canonical_key(6, 0, tuple(g))]
        dens[hid] += prob * mult
    must(sum(dens) == 1, "blowup density != 1")
    return dens


def iterated_blowup_density_f6(n_parts: int, adj: tuple[int, ...], f6_map: dict[int, int], nH6: int) -> list[Fraction]:
    dist: dict[int, dict[tuple[int, ...], Fraction]] = {1: {(0,): Fraction(1)}}
    for k in range(2, 6):
        layer: dict[tuple[int, ...], Fraction] = {}
        denom = Fraction(n_parts ** k - n_parts, 1)
        for assign in itertools.product(range(n_parts), repeat=k):
            if len(set(assign)) == 1:
                continue
            groups: dict[int, list[int]] = {}
            for v, p in enumerate(assign):
                groups.setdefault(p, []).append(v)
            items = list(groups.items())
            sub_choices = [list(dist[len(vs)].items()) for _, vs in items]
            for comb in itertools.product(*sub_choices):
                pr = Fraction(1) / denom
                g = [0] * k
                for (_, vs), (sg, sp) in zip(items, comb):
                    pr *= sp
                    for a_i, u in enumerate(vs):
                        for b_i, v in enumerate(vs):
                            if (sg[a_i] >> b_i) & 1:
                                g[u] |= 1 << v
                for i in range(k):
                    bi = assign[i]
                    for j in range(k):
                        bj = assign[j]
                        if bi != bj and ((adj[bi] >> bj) & 1):
                            g[i] |= 1 << j
                tg = tuple(g)
                layer[tg] = layer.get(tg, Fraction(0)) + pr
        dist[k] = layer

    dens = [Fraction(0)] * nH6
    denom6 = Fraction(n_parts ** 6 - n_parts, 1)
    for mset in itertools.combinations_with_replacement(range(n_parts), 6):
        if len(set(mset)) == 1:
            continue
        groups = {}
        for v, p in enumerate(mset):
            groups.setdefault(p, []).append(v)
        mult = 720
        for vs in groups.values():
            for t in range(2, len(vs) + 1):
                mult //= t
        items = list(groups.items())
        sub_choices = [list(dist[len(vs)].items()) for _, vs in items]
        for comb in itertools.product(*sub_choices):
            pr = Fraction(mult, 1) / denom6
            g = [0] * 6
            for (_, vs), (sg, sp) in zip(items, comb):
                pr *= sp
                for a_i, u in enumerate(vs):
                    for b_i, v in enumerate(vs):
                        if (sg[a_i] >> b_i) & 1:
                            g[u] |= 1 << v
            for i in range(6):
                bi = mset[i]
                for j in range(6):
                    bj = mset[j]
                    if bi != bj and ((adj[bi] >> bj) & 1):
                        g[i] |= 1 << j
            hid = f6_map[flag_canonical_key(6, 0, tuple(g))]
            dens[hid] += pr
    must(sum(dens) == 1, "iterated blowup density != 1")
    return dens


# ---------------------------------------------------------------------------
# 4. Main Clean-Room Flag-Algebra Certificate Verification
# ---------------------------------------------------------------------------

WSOS_BLOCKS = [
    ("t3_2_fsig",       2, 0, -1, -1),
    ("t3_2_fbeta_0to2", 2, 2,  0,  2),
    ("t3_3_fbeta_0to2", 3, 2,  0,  2),
    ("t3_3_fbeta_2to1", 3, 2,  2,  1),
    ("t3_4_fbeta_2to0", 4, 2,  2,  0),
    ("t3_5_fsig",       5, 0, -1, -1),
    ("t3_5_fbeta_0to2", 5, 2,  0,  2),
]

CERT_KEYS = {
    "format", "c", "beta", "D_L", "D", "monotone_affine_all_c_ge_cstar",
    "L_f6_sos", "L_f5_lam", "L_f6_wsos", "out_reg_b",
    "lin_f6_nz", "lin_f5_nz", "ckls_g2", "ckls_g3",
}


def verify_c96a_cleanroom(cert: dict, basis: dict) -> dict:
    exact_keys(cert, CERT_KEYS, "cert")
    must(cert["monotone_affine_all_c_ge_cstar"] is True, "monotone flag must be true")
    must(isinstance(cert["c"], list) and len(cert["c"]) == 2, "bad c")
    must(isinstance(cert["beta"], list) and len(cert["beta"]) == 2, "bad beta")

    c_num, c_den = parse_i(cert["c"][0], "c[0]"), parse_i(cert["c"][1], "c[1]")
    b_num, b_den = parse_i(cert["beta"][0], "beta[0]"), parse_i(cert["beta"][1], "beta[1]")
    must(c_den > 0 and b_den > 0, "nonpositive c/beta den")
    c_star = Fraction(c_num, c_den)
    beta_val = Fraction(b_num, b_den)
    must(Fraction(1, 3) < c_star < Fraction(1, 2), f"c* out of (1/3, 1/2): {c_star}")

    # SOUND CKLS GUARD: beta(G) <= beta_CKLS * gamma(G) with beta_CKLS = 1077/1250 = 0.8616.
    # Because +p_i * beta * vt enters F(c, H) with nonnegative coefficient p_i * vt >= 0,
    # any beta_val >= 1077/1250 is a VALID (weaker) assumption (e.g. CSS beta = 1),
    # whereas ANY beta_val < 1077/1250 is an UNPROVED/UNSOUND assumption!
    must(beta_val >= Fraction(1077, 1250), f"UNSOUND beta < CKLS 1077/1250: {beta_val}")

    D_L = parse_i(cert["D_L"], "D_L")
    D = parse_i(cert["D"], "D")
    must(D_L >= 1 and D == D_L * D_L, "D != D_L^2")

    # Step 1: Independently enumerate ALL bases & check exact bijections
    F6 = [parse_oriented_c3free(6, e) for e in basis["F6"]]
    F5 = [parse_oriented_c3free(5, e) for e in basis["F5"]]
    F4 = [parse_oriented_c3free(4, e) for e in basis["F4"]]
    F3 = [parse_oriented_c3free(3, e) for e in basis["F3"]]
    m_F6 = check_basis_exact_bijection(6, 0, (), F6, "F6")
    m_F5 = check_basis_exact_bijection(5, 0, (), F5, "F5")
    check_basis_exact_bijection(4, 0, (), F4, "F4")
    m_F3 = check_basis_exact_bijection(3, 0, (), F3, "F3")
    nH6, nH5 = len(F6), len(F5)
    must(nH6 == 6583 and nH5 == 317 and len(F4) == 32 and len(F3) == 6, "unlabelled basis counts mismatch")

    lam_s, beta_s, ne_s = (0,), (0, 1), (0, 0)
    F2_lam = [parse_oriented_c3free(2, e) for e in basis["F2_lam"]]
    F3_lam = [parse_oriented_c3free(3, e) for e in basis["F3_lam"]]
    F4_lam = [parse_oriented_c3free(4, e) for e in basis["F4_lam"]]
    F5_lam = [parse_oriented_c3free(5, e) for e in basis["F5_lam"]]
    m2_lam = check_basis_exact_bijection(2, 1, lam_s, F2_lam, "F2_lam")
    m3_lam = check_basis_exact_bijection(3, 1, lam_s, F3_lam, "F3_lam")
    m4_lam = check_basis_exact_bijection(4, 1, lam_s, F4_lam, "F4_lam")
    m5_lam = check_basis_exact_bijection(5, 1, lam_s, F5_lam, "F5_lam")

    F3_beta = [parse_oriented_c3free(3, e) for e in basis["F3_beta"]]
    F4_beta = [parse_oriented_c3free(4, e) for e in basis["F4_beta"]]
    F5_beta = [parse_oriented_c3free(5, e) for e in basis["F5_beta"]]
    F4_ne = [parse_oriented_c3free(4, e) for e in basis["F4_ne"]]
    m3_beta = check_basis_exact_bijection(3, 2, beta_s, F3_beta, "F3_beta")
    m4_beta = check_basis_exact_bijection(4, 2, beta_s, F4_beta, "F4_beta")
    m5_beta = check_basis_exact_bijection(5, 2, beta_s, F5_beta, "F5_beta")
    m4_ne = check_basis_exact_bijection(4, 2, ne_s, F4_ne, "F4_ne")

    t3_bases = []
    must(len(basis["t3"]) == 6, "t3 count != 6")
    for t, item in enumerate(basis["t3"]):
        sig = parse_oriented_c3free(3, item["sigma"])
        f4t = [parse_oriented_c3free(4, e) for e in item["F4"]]
        m4t = check_basis_exact_bijection(4, 3, sig, f4t, f"t3_{t}_F4")
        f5t = [parse_oriented_c3free(5, e) for e in item["F5"]] if "F5" in item else None
        m5t = check_basis_exact_bijection(5, 3, sig, f5t, f"t3_{t}_F5") if f5t is not None else None
        t3_bases.append((sig, f4t, m4t, f5t, m5t))

    t4_bases = []
    must(len(basis["t4"]) == 32, "t4 count != 32")
    for t, item in enumerate(basis["t4"]):
        sig = parse_oriented_c3free(4, item["sigma"])
        f5t = [parse_oriented_c3free(5, e) for e in item["F5"]]
        m5t = check_basis_exact_bijection(5, 4, sig, f5t, f"t4_{t}_F5")
        t4_bases.append((sig, f5t, m5t))

    # Step 2: Blind Bareiss Sylvester PD check on all 43 PSD blocks
    sos_dims = {"e33": len(F3), "beta44": len(F4_beta), "ne44": len(F4_ne)}
    for t in range(32):
        sos_dims[f"t4_{t}"] = len(t4_bases[t][1])
    wsos_dims = {wn: len(t3_bases[wt][1]) for wn, wt, _, _, _ in WSOS_BLOCKS}

    exact_keys(cert["L_f6_sos"], set(sos_dims.keys()), "L_f6_sos")
    exact_keys(cert["L_f6_wsos"], set(wsos_dims.keys()), "L_f6_wsos")

    Q_sos: dict[str, list[list[int]]] = {}
    min_piv_all = None
    for name, dim in sos_dims.items():
        Qi, mp = verify_psd_cholesky_and_blind_sylvester(cert["L_f6_sos"][name], D_L, dim, f"SOS:{name}")
        Q_sos[name] = Qi
        min_piv_all = mp if min_piv_all is None else min(min_piv_all, mp)
    Q_f5_lam, mp = verify_psd_cholesky_and_blind_sylvester(cert["L_f5_lam"], D_L, len(F3_lam), "SOS:f5_lam")
    min_piv_all = min(min_piv_all, mp)
    Q_wsos: dict[str, list[list[int]]] = {}
    for name, dim in wsos_dims.items():
        Qi, mp = verify_psd_cholesky_and_blind_sylvester(cert["L_f6_wsos"][name], D_L, dim, f"WSOS:{name}")
        Q_wsos[name] = Qi
        min_piv_all = min(min_piv_all, mp)

    # Step 3: Validate multipliers and 242 CKLS AM-GM cones
    b_int = cert["out_reg_b"]
    must(isinstance(b_int, list) and len(b_int) == len(F5_lam), "out_reg_b length mismatch")
    for i, v in enumerate(b_int):
        parse_i(v, f"out_reg_b[{i}]")

    y6 = [0] * 4549
    seen_y6 = set()
    must(isinstance(cert["lin_f6_nz"], list), "lin_f6_nz must be list")
    for e in cert["lin_f6_nz"]:
        must(isinstance(e, list) and len(e) == 2, "bad lin_f6_nz item")
        idx, val = parse_i(e[0], "y6.idx"), parse_i(e[1], "y6.val")
        must(0 <= idx < 4549 and idx not in seen_y6 and val >= 0, f"bad lin_f6_nz {e}")
        seen_y6.add(idx)
        y6[idx] = val

    g2_list = []
    g2_w_map: dict[int, int] = {}
    seen_g2 = set()
    must(isinstance(cert["ckls_g2"], list), "ckls_g2 must be list")
    for e in cert["ckls_g2"]:
        must(isinstance(e, list) and len(e) == 4, "bad ckls_g2 item")
        idx, pi, wi, mui = (parse_i(e[k], f"g2[{k}]") for k in range(4))
        must(0 <= idx < 236 and idx not in seen_g2 and pi >= 0 and wi >= 0 and mui >= 0, f"bad g2 {e}")
        must(4 * pi * wi >= mui * mui, f"AM-GM failed on g2[{idx}]")
        seen_g2.add(idx)
        g2_list.append((idx, pi, wi, mui))
        g2_w_map[idx] = wi

    t4_sinks = [
        t for t in range(32)
        if any(sum(1 for r in range(4) if r != r0 and ((F4[t][r] >> r0) & 1)) == 3 for r0 in range(4))
    ]
    must(len(t4_sinks) == 6, "t4_sinks count != 6")
    g3_map: dict[int, tuple[int, int, int]] = {}
    seen_g3 = set()
    must(isinstance(cert["ckls_g3"], list), "ckls_g3 must be list")
    for e in cert["ckls_g3"]:
        must(isinstance(e, list) and len(e) == 4, "bad ckls_g3 item")
        idx, pi, wi, mui = (parse_i(e[k], f"g3[{k}]") for k in range(4))
        must(0 <= idx < 6 and idx not in seen_g3 and pi >= 0 and wi >= 0 and mui >= 0, f"bad g3 {e}")
        must(4 * pi * wi >= mui * mui, f"AM-GM failed on g3[{idx}]")
        seen_g3.add(idx)
        g3_map[t4_sinks[idx]] = (pi, wi, mui)

    # Identify special flag indices
    idx_alpha = m2_lam[flag_canonical_key(2, 1, (2, 0))]
    idx_abar = m2_lam[flag_canonical_key(2, 1, (0, 1))]
    idx_gamma = m2_lam[flag_canonical_key(2, 1, (0, 0))]
    beta_S2 = {i for i, f in enumerate(F3_beta) if f[2] == 0 and not (((f[0] >> 2) & 1) and ((f[1] >> 2) & 1))}
    beta_F0 = [i for i, f in enumerate(F3_beta) if f[2] == 0 and ((f[0] >> 2) & 1) and ((f[1] >> 2) & 1)][0]
    idx_chibar_beta = [
        i for i, f in enumerate(F4_beta)
        if ((f[0] >> 2) & 1) and ((f[1] >> 2) & 1) and ((f[0] >> 3) & 1) and ((f[1] >> 3) & 1)
        and not (((f[2] >> 3) & 1) or ((f[3] >> 2) & 1))
    ][0]

    # Step 4: F_5 tensors (over 120 perms)
    P5_lam33 = [[[0] * nH5 for _ in range(len(F3_lam))] for _ in range(len(F3_lam))]
    P5_lam42 = [[[0] * nH5 for _ in range(len(F2_lam))] for _ in range(len(F4_lam))]
    S5_lam4 = [[0] * nH5 for _ in range(len(F4_lam))]
    P5_beta43 = [[[0] * nH5 for _ in range(len(F3_beta))] for _ in range(len(F4_beta))]
    S5_beta4 = [[0] * nH5 for _ in range(len(F4_beta))]
    P5_t3_44 = [[[[0] * nH5 for _ in range(len(f4t))] for _ in range(len(f4t))] for _, f4t, _, _, _ in t3_bases]
    S5_t3_4 = [[[0] * nH5 for _ in range(len(f4t))] for _, f4t, _, _, _ in t3_bases]

    t3_sig_to_id = {sig: idx for idx, (sig, _, _, _, _) in enumerate(t3_bases)}
    c_l2, c_l3, c_l4, c_b3, c_b4 = {}, {}, {}, {}, {}
    c_t4 = [{} for _ in range(6)]

    def lookup(cache, mp, n, k, a):
        v = cache.get(a)
        if v is None:
            v = mp[flag_canonical_key(n, k, a)]
            cache[a] = v
        return v

    perms5 = list(itertools.permutations(range(5)))
    for h5, H in enumerate(F5):
        for p in perms5:
            p0, p1, p2, p3, p4 = p
            i4 = lookup(c_l4, m4_lam, 4, 1, induced_sub(H, (p0, p1, p2, p3)))
            i2 = lookup(c_l2, m2_lam, 2, 1, induced_sub(H, (p0, p4)))
            P5_lam42[i4][i2][h5] += 1
            S5_lam4[i4][h5] += 1
            i3a = lookup(c_l3, m3_lam, 3, 1, induced_sub(H, (p0, p1, p2)))
            i3b = lookup(c_l3, m3_lam, 3, 1, induced_sub(H, (p0, p3, p4)))
            P5_lam33[i3a][i3b][h5] += 1
            if (H[p1] >> p0) & 1:
                b4 = lookup(c_b4, m4_beta, 4, 2, induced_sub(H, (p0, p1, p2, p3)))
                b3 = lookup(c_b3, m3_beta, 3, 2, induced_sub(H, (p0, p1, p4)))
                P5_beta43[b4][b3][h5] += 1
                S5_beta4[b4][h5] += 1
            t = t3_sig_to_id.get(induced_sub(H, (p0, p1, p2)))
            if t is not None:
                m4t = t3_bases[t][2]
                j4a = lookup(c_t4[t], m4t, 4, 3, induced_sub(H, (p0, p1, p2, p3)))
                j4b = lookup(c_t4[t], m4t, 4, 3, induced_sub(H, (p0, p1, p2, p4)))
                P5_t3_44[t][j4a][j4b][h5] += 1
                S5_t3_4[t][j4a][h5] += 1

    # Validate lin_f5_nz (must be empty on WR #51, reject negative/malformed entries)
    must(isinstance(cert["lin_f5_nz"], list), "lin_f5_nz must be list")
    must(len(cert["lin_f5_nz"]) == 0, f"expected lin_f5_nz == [] for WR #51, got {len(cert['lin_f5_nz'])} entries")

    G2_vt5, G2_vs5 = [], []
    for t in (2, 5):
        f4t = t3_bases[t][1]
        S2_t = [i for i, f in enumerate(f4t) if f[3] == 0 and not all((f[r] >> 3) & 1 for r in range(3))]
        for g in range(len(f4t)):
            G2_vt5.append(S5_t3_4[t][g])
            G2_vs5.append([sum(P5_t3_44[t][g][i][h5] for i in S2_t) for h5 in range(nH5)])
    for g in range(len(F4_lam)):
        G2_vt5.append(S5_lam4[g])
        G2_vs5.append(P5_lam42[g][idx_gamma])
    for g in range(len(F4_beta)):
        G2_vt5.append(S5_beta4[g])
        G2_vs5.append([sum(P5_beta43[g][i][h5] for i in beta_S2) for h5 in range(nH5)])
    must(len(G2_vt5) == 236, "G2_vt5 length != 236")

    A5 = [0] * nH5
    B5 = [0] * nH5
    for h5 in range(nH5):
        s = 0
        for i in range(len(F3_lam)):
            for j in range(len(F3_lam)):
                v = P5_lam33[i][j][h5]
                if v:
                    s += Q_f5_lam[i][j] * v
        A5[h5] += s * b_den
    for idx, pi, wi, mui in g2_list:
        vt = G2_vt5[idx]
        vs = G2_vs5[idx]
        for h5 in range(nH5):
            if vs[h5] or vt[h5]:
                A5[h5] += mui * vs[h5] * b_den + pi * b_num * vt[h5]
                B5[h5] -= mui * vt[h5] * b_den

    # Lift F_5 -> F_6 (each 6-vertex graph deletes 1 vertex in 6 ways; 6 * 120 = 720)
    A_int = [0] * nH6
    B_int = [0] * nH6
    c_f5 = {}
    for h6, H in enumerate(F6):
        sa, sb = 0, 0
        for drop in range(6):
            verts = tuple(v for v in range(6) if v != drop)
            h5 = lookup(c_f5, m_F5, 5, 0, induced_sub(H, verts))
            sa += A5[h5]
            sb += B5[h5]
        A_int[h6] = sa
        B_int[h6] = sb

    # Step 5: Exact F_6 accumulation across all 6,583 graphs + 3 adversarial graphons
    C4_adj = (1 << 1, 1 << 2, 1 << 3, 1 << 0)
    r_c4 = iterated_blowup_density_f6(4, C4_adj, m_F6, nH6)

    G8_list = [0] * 8
    for i in range(4):
        nxt = (i + 1) % 4
        G8_list[2 * i] |= (1 << (2 * nxt)) | (1 << (2 * nxt + 1))
        G8_list[2 * i + 1] |= (1 << (2 * nxt)) | (1 << (2 * nxt + 1))
    G8_list[0] ^= 1 << 3
    G8_list[0] |= 1 << 1
    G8_adj = parse_oriented_c3free(8, [[u, v] for u in range(8) for v in range(8) if (G8_list[u] >> v) & 1])
    w_g8 = [Fraction(1, 12), Fraction(1, 6), Fraction(1, 12), Fraction(1, 6),
            Fraction(1, 8), Fraction(1, 8), Fraction(1, 8), Fraction(1, 8)]
    for u in range(8):
        must(sum(w_g8[v] for v in range(8) if (G8_adj[u] >> v) & 1) == Fraction(1, 4), "G8^wt not 1/4 out-regular")
    r_g8 = blowup_density_f6(8, G8_adj, w_g8, m_F6, nH6)

    G5_adj = parse_oriented_c3free(5, [[0, 1], [1, 2], [2, 3], [3, 0], [4, 1]])
    r_g5 = iterated_blowup_density_f6(5, G5_adj, m_F6, nH6)

    t3_S2_F0 = {}
    t3_chi5 = {}
    for t in (2, 5):
        _, f4t, _, f5t, _ = t3_bases[t]
        S2 = {i for i, f in enumerate(f4t) if f[3] == 0 and not all((f[r] >> 3) & 1 for r in range(3))}
        F0 = [i for i, f in enumerate(f4t) if f[3] == 0 and all((f[r] >> 3) & 1 for r in range(3))][0]
        chi = [
            i for i, f in enumerate(f5t)
            if all(((f[r] >> 3) & 1) and ((f[r] >> 4) & 1) for r in range(3))
            and not (((f[3] >> 4) & 1) or ((f[4] >> 3) & 1))
        ][0]
        t3_S2_F0[t] = (S2, F0)
        t3_chi5[t] = chi

    t4_sink_off = {}
    t4_sink_S2_F0 = {}
    cur_off = 1429 + 1621 + len(t3_bases[2][3]) + len(t3_bases[5][3])
    for t in t4_sinks:
        f5t = t4_bases[t][1]
        t4_sink_off[t] = cur_off
        S2 = {i for i, f in enumerate(f5t) if f[4] == 0 and not all((f[r] >> 4) & 1 for r in range(4))}
        F0l = [i for i, f in enumerate(f5t) if f[4] == 0 and all((f[r] >> 4) & 1 for r in range(4))]
        t4_sink_S2_F0[t] = (S2, F0l[0] if F0l else -1)
        cur_off += len(f5t)
    p5_off = cur_off
    must(p5_off + 32 == 4549, "y6 layout offset mismatch")

    sig4_to_t4 = {t4_bases[t][0]: t for t in range(32)}
    sig5_to_p5 = {}
    for t in range(32):
        s5 = [0, 1, 1, 1, 1]
        for i in range(4):
            for j in range(4):
                if (F4[t][i] >> j) & 1:
                    s5[i + 1] |= 1 << (j + 1)
        sig5_to_p5[tuple(s5)] = t

    wsos_by_t: dict[int, list[tuple[str, int, int, int]]] = {}
    for wname, wt, wkind, wa, wb in WSOS_BLOCKS:
        wsos_by_t.setdefault(wt, []).append((wname, wkind, wa, wb))

    e33_splits = [(c1, tuple(v for v in range(6) if v not in c1)) for c1 in itertools.combinations(range(6), 3)]
    lam52_ch = [(r, ex, tuple(v for v in range(6) if v != r and v != ex)) for r in range(6) for ex in range(6) if ex != r]
    lam43_ch = [(r, v1, tuple(v for v in range(6) if v != r and v not in v1))
                for r in range(6) for v1 in itertools.combinations([x for x in range(6) if x != r], 3)]
    ord2_44 = []
    ord2_53 = []
    for r0 in range(6):
        for r1 in range(6):
            if r0 == r1:
                continue
            rem = [v for v in range(6) if v != r0 and v != r1]
            for v1 in itertools.combinations(rem, 2):
                ord2_44.append((r0, r1, v1, tuple(v for v in rem if v not in v1)))
            for ex in rem:
                ord2_53.append((r0, r1, ex, tuple(v for v in rem if v != ex)))
    ord3_ch = [(p3, tuple(v for v in range(6) if v not in p3)) for p3 in itertools.permutations(range(6), 3)]
    ord4_ch = [(p4, tuple(v for v in range(6) if v not in p4)) for p4 in itertools.permutations(range(6), 4)]

    c_f3, c_l4, c_l5, c_b3_6, c_b4_6, c_b5_6, c_n4_6 = {}, {}, {}, {}, {}, {}, {}
    c_t3_f5 = {2: {}, 5: {}}
    c_t3_f4 = [{} for _ in range(6)]
    c_t4_f5 = [{} for _ in range(32)]

    reg_c4 = [Fraction(0)] * len(F5_lam)
    reg_g8 = [Fraction(0)] * len(F5_lam)
    reg_g5 = [Fraction(0)] * len(F5_lam)

    Qe33, Qb44, Qn44 = Q_sos["e33"], Q_sos["beta44"], Q_sos["ne44"]

    for h6, H in enumerate(F6):
        sa, sb = 0, 0

        for v1, v2 in e33_splits:
            i1 = lookup(c_f3, m_F3, 3, 0, induced_sub(H, v1))
            i2 = lookup(c_f3, m_F3, 3, 0, induced_sub(H, v2))
            sa += Qe33[i1][i2] * 36

        rc4, rg8, rg5 = r_c4[h6], r_g8[h6], r_g5[h6]
        for r, ex, rest4 in lam52_ch:
            g = lookup(c_l5, m5_lam, 5, 1, induced_sub(H, (r,) + rest4))
            is_out = (H[r] >> ex) & 1
            is_in = (H[ex] >> r) & 1
            if rc4:
                if is_out:
                    reg_c4[g] += 24 * rc4
                reg_c4[g] -= Fraction(24, 3) * rc4
            if rg8:
                if is_out:
                    reg_g8[g] += 24 * rg8
                reg_g8[g] -= Fraction(24, 4) * rg8
            if rg5:
                if is_out:
                    reg_g5[g] += 24 * rg5
                reg_g5[g] -= Fraction(24, 4) * rg5
            bg = b_int[g]
            if bg:
                sb -= bg * 24
                if is_out:
                    sa += bg * 24
            yi = y6[g]
            if yi:
                if not is_out:
                    sb -= yi * 24
                    if not is_in:
                        sa += yi * 24

        for r, v1, (a, b) in lam43_ch:
            if ((H[r] >> a) & 1) and ((H[r] >> b) & 1) and not (((H[a] >> b) & 1) or ((H[b] >> a) & 1)):
                g = lookup(c_l4, m4_lam, 4, 1, induced_sub(H, (r,) + v1))
                wi = g2_w_map.get(42 + g, 0)
                if wi:
                    sa += wi * 12

        for r0, r1, v1, v2 in ord2_44:
            if (H[r1] >> r0) & 1:
                i1 = lookup(c_b4_6, m4_beta, 4, 2, induced_sub(H, (r0, r1) + v1))
                i2 = lookup(c_b4_6, m4_beta, 4, 2, induced_sub(H, (r0, r1) + v2))
                sa += Qb44[i1][i2] * 4
                if i1 == idx_chibar_beta:
                    wi = g2_w_map.get(147 + i2, 0)
                    if wi:
                        sa += wi * 4
            elif not ((H[r0] >> r1) & 1):
                i1 = lookup(c_n4_6, m4_ne, 4, 2, induced_sub(H, (r0, r1) + v1))
                i2 = lookup(c_n4_6, m4_ne, 4, 2, induced_sub(H, (r0, r1) + v2))
                sa += Qn44[i1][i2] * 4

        for r0, r1, ex, v1 in ord2_53:
            if (H[r1] >> r0) & 1:
                g = lookup(c_b5_6, m5_beta, 5, 2, induced_sub(H, (r0, r1) + v1))
                yi = y6[1429 + g]
                if yi:
                    k3 = lookup(c_b3_6, m3_beta, 3, 2, induced_sub(H, (r0, r1, ex)))
                    if k3 in beta_S2:
                        sa += yi * 6
                    if k3 != beta_F0:
                        sb -= yi * 6

        for p3, rem in ord3_ch:
            t = t3_sig_to_id.get(induced_sub(H, p3))
            if t is None:
                continue
            r0, r1, r2 = p3
            a, b, cv = rem
            if t in (2, 5):
                _, _, m4t, _, m5t = t3_bases[t]
                t_off = 1429 + 1621 if t == 2 else (1429 + 1621 + len(t3_bases[2][3]))
                g2_off = 0 if t == 2 else len(t3_bases[2][1])
                S2, F0 = t3_S2_F0[t]
                chi = t3_chi5[t]
                for ex, pair in ((a, (b, cv)), (b, (a, cv)), (cv, (a, b))):
                    g = lookup(c_t3_f5[t], m5t, 5, 3, induced_sub(H, (r0, r1, r2) + pair))
                    k4 = lookup(c_t3_f4[t], m4t, 4, 3, induced_sub(H, (r0, r1, r2, ex)))
                    yi = y6[t_off + g]
                    if yi:
                        if k4 in S2:
                            sa += yi * 2
                        if k4 != F0:
                            sb -= yi * 2
                    if g == chi:
                        wi = g2_w_map.get(g2_off + k4, 0)
                        if wi:
                            sa += wi * 2
            if t in wsos_by_t:
                m4t = t3_bases[t][2]
                ia = lookup(c_t3_f4[t], m4t, 4, 3, induced_sub(H, (r0, r1, r2, a)))
                ib = lookup(c_t3_f4[t], m4t, 4, 3, induced_sub(H, (r0, r1, r2, b)))
                ic = lookup(c_t3_f4[t], m4t, 4, 3, induced_sub(H, (r0, r1, r2, cv)))
                for i1, i2, w in ((ia, ib, cv), (ib, ia, cv), (ia, ic, b), (ic, ia, b), (ib, ic, a), (ic, ib, a)):
                    for wname, wkind, wa, wb in wsos_by_t[t]:
                        qv = Q_wsos[wname][i1][i2]
                        if not qv:
                            continue
                        if wkind == 0:
                            any_in = ((H[w] >> r0) & 1) or ((H[w] >> r1) & 1) or ((H[w] >> r2) & 1)
                            if not any_in:
                                if not (((H[r0] >> w) & 1) and ((H[r1] >> w) & 1) and ((H[r2] >> w) & 1)):
                                    sa += qv
                                    sb -= qv
                            else:
                                sb -= qv
                        else:
                            u, v = p3[wa], p3[wb]
                            any_in = ((H[w] >> u) & 1) or ((H[w] >> v) & 1)
                            if not any_in:
                                if not (((H[u] >> w) & 1) and ((H[v] >> w) & 1)):
                                    sa += qv
                                    sb -= qv
                            else:
                                sb -= qv

        indegs = [sum(1 for u in range(6) if (H[u] >> v) & 1) for v in range(6)]
        t4_g3: dict[int, list[int]] = {}
        for p4, (a, b) in ord4_ch:
            r0, r1, r2, r3 = p4
            t = sig4_to_t4.get(induced_sub(H, p4))
            if t is not None:
                m5t = t4_bases[t][2]
                f1 = induced_sub(H, (r0, r1, r2, r3, a))
                f2 = induced_sub(H, (r0, r1, r2, r3, b))
                i1 = lookup(c_t4_f5[t], m5t, 5, 4, f1)
                i2 = lookup(c_t4_f5[t], m5t, 5, 4, f2)
                sa += 2 * Q_sos[f"t4_{t}"][i1][i2]
                if t in t4_sink_off:
                    soff = t4_sink_off[t]
                    S2, F0 = t4_sink_S2_F0[t]
                    y1 = y6[soff + i1]
                    if y1:
                        if i2 in S2:
                            sa += y1
                        if i2 != F0:
                            sb -= y1
                    y2 = y6[soff + i2]
                    if y2:
                        if i1 in S2:
                            sa += y2
                        if i1 != F0:
                            sb -= y2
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
                    q = sig5_to_p5.get(induced_sub(H, (r0, r1, r2, r3, r4)))
                    if q is not None:
                        yq = y6[p5_off + q]
                        if yq:
                            sb -= yq
                            if not any((H[w] >> u) & 1 for u in (r0, r1, r2, r3, r4)):
                                if all((H[u] >> w) & 1 for u in (r0, r1, r2, r3, r4)):
                                    sb += yq
                                else:
                                    sa += yq

        A_int[h6] += sa * b_den
        B_int[h6] += sb * b_den
        for t, (vt, vs, vc) in t4_g3.items():
            g3t = g3_map.get(t)
            if g3t is not None:
                pi, wi, mui = g3t
                A_int[h6] += mui * vs * b_den + pi * b_num * vt + wi * vc * b_den
                B_int[h6] -= mui * vt * b_den

    must(all(x == 0 for x in reg_c4), "iter-C4 out-reg residual nonzero")
    must(all(x == 0 for x in reg_g8), "G8^wt out-reg residual nonzero")
    must(all(x == 0 for x in reg_g5), "iter-G5 out-reg residual nonzero")

    # Step 6: Certify F(c*, H) < 0, F'(c*, H) < 0, exact root < c*, and 3 adversarial graphons
    denom_dF = 720 * D * b_den
    denom_F = denom_dF * c_den
    F_num = [A_int[h] * c_den + B_int[h] * c_num for h in range(nH6)]
    bad_F = sum(1 for x in F_num if x >= 0)
    bad_dF = sum(1 for x in B_int if x >= 0)
    must(bad_F == 0, f"F(c*, H) >= 0 on {bad_F} graphs")
    must(bad_dF == 0, f"F'(c*, H) >= 0 on {bad_dF} graphs")

    worst_root = None
    worst_row = -1
    for h in range(nH6):
        rt = Fraction(A_int[h], -B_int[h])
        if worst_root is None or rt > worst_root:
            worst_root = rt
            worst_row = h
    must(worst_root < c_star, f"exact root {worst_root} >= c* {c_star}")

    adv = {}
    for gname, cg, rg in (("iter_C4", Fraction(1, 3), r_c4),
                          ("G8_wt", Fraction(1, 4), r_g8),
                          ("iter_G5", Fraction(1, 4), r_g5)):
        val_cg = sum((A_int[h] + cg * B_int[h]) * rg[h] for h in range(nH6)) / denom_dF
        val_cs = sum(F_num[h] * rg[h] for h in range(nH6)) / denom_F
        must(val_cg >= 0, f"Adversarial graphon {gname} failed F(c_g) >= 0: {val_cg}")
        must(val_cs < 0, f"Adversarial graphon {gname} failed F(c*) < 0: {val_cs}")
        adv[gname] = {"F_cg": format_signed_dec(val_cg, 6), "F_cstar": format_signed_dec(val_cs, 6)}

    return {
        "engine": "Ref14_CleanRoom_Engine3_C96a_BlindBareiss",
        "status": "CERTIFIED_PASS",
        "c_star": f"{c_star.numerator}/{c_star.denominator}",
        "beta": f"{beta_val.numerator}/{beta_val.denominator}",
        "exact_root": f"{worst_root.numerator}/{worst_root.denominator}",
        "exact_root_dec12": format_signed_dec(worst_root, 12)[1:],
        "exact_root_row": worst_row,
        "graphs_verified": nH6,
        "psd_blocks_blind_sylvester_verified": len(Q_sos) + 1 + len(Q_wsos),
        "ckls_cones_verified": len(g2_list) + len(g3_map),
        "lin_f5_nz_empty": True,
        "max_F_dec8": format_signed_dec(Fraction(max(F_num), denom_F), 8),
        "max_dF_dec8": format_signed_dec(Fraction(max(B_int), denom_dF), 8),
        "adversarial_graphons": adv,
    }


def main() -> None:
    t0 = time.monotonic_ns()
    here = Path(__file__).resolve().parent
    cert_path = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else (here.parent / "c96a_ub" / "c96a_ub_cert.json")
    basis_path = Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else (here.parent / "c96a_ub" / "f6_basis_graphs.json")
    craw = cert_path.read_bytes()
    braw = basis_path.read_bytes()
    cert = json.loads(craw.decode("utf-8"), parse_float=reject_float)
    basis = json.loads(braw.decode("utf-8"), parse_float=reject_float)
    res = verify_c96a_cleanroom(cert, basis)
    res["cert_sha256"] = hashlib.sha256(craw).hexdigest()
    res["basis_sha256"] = hashlib.sha256(braw).hexdigest()
    res["elapsed_ms"] = (time.monotonic_ns() - t0) // 1_000_000
    print(json.dumps(res, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
