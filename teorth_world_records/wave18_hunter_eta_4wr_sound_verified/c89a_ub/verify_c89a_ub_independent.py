"""
Engine 1 Independent Zero-Float Verifier for WR #65: C_89a UB (Ramsey Multiplicity of K_4).
100% pure Python stdlib, ZERO float literals, ZERO float(), ZERO ast.Assert, ZERO external deps.

Mathematical theorem verified (100% UNCONDITIONAL — Tier 2 exact finite step-graphon witness):
  Given n coarse vertices with positive integer weights W[0..n-1] (sum W_sum), finite abelian
  group G = Z_{d_1} x ... x Z_{d_r} of order q = prod d_k, positive integer denominator D,
  symmetric coarse template Cc[n][n] in {0, 1, 2} with Cc[a][a] = 0, and exact integer profiles
  F[(a, b)][0..q-1] in [0, D] for every unordered fractional pair a < b with Cc[a][b] = 2:
    The symmetric (n*q) x (n*q) rational step graphon R on blocks (a, g) of weight W[a] has
      R[(a, ga), (b, gb)] = 0                        if Cc[a][b] == 0,
                            1                        if Cc[a][b] == 1,
                            F[(a, b)][gb - ga] / D   if Cc[a][b] == 2 and a < b,
                            F[(b, a)][ga - gb] / D   if Cc[a][b] == 2 and a > b.
    Its exact monochromatic K_4 density is the rational number
      c4(R) = (N_red + N_blue) / ((q * W_sum)^4 * D^6),
    where N_red  = sum_{i,j,k,l} w_i w_j w_k w_l R_ij R_ik R_il R_jk R_jl R_kl * D^6,
          N_blue = sum_{i,j,k,l} w_i w_j w_k w_l B_ij B_ik B_il B_jk B_jl B_kl * D^6,  B = 1 - R.
    By definition of Ramsey multiplicity of K_4, C_89a <= c4(R) UNCONDITIONALLY.

Exact zero-float verification stages:
  Stage 0: Built-in exact-integer equivalence self-test comparing the exact G-Cayley scalar +
           cyclic-correction evaluator against naive O((n*q)^4) 4-nested brute-force summation
           on a deterministic synthetic n=8, q=6 (Z_3 x Z_2) unequal-weight graphon covering all
           11 distinct-vertex topologies (including paws) and all 4 repeated-vertex blue families.
  Stage 1: Strict zero-float, zero-duplicate-key JSON parsing & exact Int64/rational validation.
  Stage 2: Exact symmetry, diagonal-zero, 1-to-1 fractional-edge coverage, and [0, D] range checks.
  Stage 3: Pure arbitrary-precision integer computation of N_red and N_blue (with exact q^2
           divisibility checks), verifying:
             Fraction(N_red + N_blue, (q * W_sum)^4 * D^6) == claimed_c4_exact
             < claimed_upper_bound < 301388301229195 / 10^16 (strictly beating [Du2026-89a]).
  Stage 4: 13 built-in adversarial negative controls (all must raise CertRejectError).
"""
import copy
import json
import sys
import time
from fractions import Fraction
from pathlib import Path


class CertRejectError(Exception):
    """Explicit rejection exception (never uses assert)."""


def _reject_float(s):
    raise CertRejectError(f"JSON float literal rejected: {s!r}")


def _reject_constant(s):
    raise CertRejectError(f"JSON non-finite constant rejected: {s!r}")


def _no_dup_pairs(pairs):
    obj = {}
    for k, v in pairs:
        if k in obj:
            raise CertRejectError(f"Duplicate JSON key rejected: {k!r}")
        obj[k] = v
    return obj


def load_strict_json(raw_text: str):
    try:
        return json.loads(
            raw_text,
            parse_float=_reject_float,
            parse_constant=_reject_constant,
            object_pairs_hook=_no_dup_pairs,
        )
    except CertRejectError:
        raise
    except Exception as exc:
        raise CertRejectError(f"Invalid JSON syntax: {exc}") from exc


INT64_MIN = -(1 << 63)
INT64_MAX = (1 << 63) - 1
# Strictly below both [Du2026-89a]'s reported 0.0301388301229196 and exact 0.030138830122919503...
LIVE_SOTA_C89A_UB = Fraction(301388301229195, 10000000000000000)


def parse_exact_int(val, name: str, lo: int = INT64_MIN, hi: int = INT64_MAX) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise CertRejectError(f"Field {name} must be exact int, got {type(val).__name__}")
    if val < lo or val > hi:
        raise CertRejectError(f"Field {name}={val} out of exact range [{lo}, {hi}]")
    return val


def parse_exact_rat(val, name: str) -> Fraction:
    if not isinstance(val, str) or not val:
        raise CertRejectError(f"Field {name} must be rational string")
    if any(ch in val for ch in (".", "e", "E", " ", "\t", "\n", "\r")):
        raise CertRejectError(f"Field {name} contains forbidden float/whitespace syntax: {val!r}")
    parts = val.split("/")
    if len(parts) == 1:
        try:
            n = int(parts[0], 10)
        except Exception as exc:
            raise CertRejectError(f"Invalid integer rational {name}: {val!r}") from exc
        return Fraction(n, 1)
    if len(parts) == 2:
        try:
            n = int(parts[0], 10)
            d = int(parts[1], 10)
        except Exception as exc:
            raise CertRejectError(f"Invalid fraction {name}: {val!r}") from exc
        if d <= 0:
            raise CertRejectError(f"Non-positive denominator in {name}: {val!r}")
        return Fraction(n, d)
    raise CertRejectError(f"Malformed rational string in {name}: {val!r}")


def make_group_tables(dims):
    q = 1
    for d in dims:
        q *= d
    coords = []
    for idx in range(q):
        c = []
        tmp = idx
        for d in reversed(dims):
            c.append(tmp % d)
            tmp //= d
        coords.append(tuple(reversed(c)))
    coord_to_idx = {c: i for i, c in enumerate(coords)}
    nd = len(dims)
    add = [[0] * q for _ in range(q)]
    sub = [[0] * q for _ in range(q)]
    neg = [0] * q
    for i in range(q):
        neg[i] = coord_to_idx[tuple((-coords[i][k]) % dims[k] for k in range(nd))]
        for j in range(q):
            add[i][j] = coord_to_idx[tuple((coords[i][k] + coords[j][k]) % dims[k] for k in range(nd))]
            sub[i][j] = coord_to_idx[tuple((coords[j][k] - coords[i][k]) % dims[k] for k in range(nd))]
    return q, add, sub, neg


def conv_exact(u, v, add):
    q = len(u)
    out = [0] * q
    for a in range(q):
        ua = u[a]
        if ua:
            row = add[a]
            for b in range(q):
                vb = v[b]
                if vb:
                    out[row[b]] += ua * vb
    return out


def exact_c4_numerator(n: int, Cc, W, F_map: dict, D: int, dims) -> int:
    """Pure exact arbitrary-precision integer computation of N_red + N_blue for G-Cayley step graphon."""
    q, add, sub, neg = make_group_tables(dims)
    q2 = q * q
    q3 = q2 * q
    q4 = q2 * q2
    D2 = D * D
    D3 = D2 * D

    f_adj = [[] for _ in range(n)]
    for (u, v) in F_map:
        f_adj[u].append(v)
        f_adj[v].append(u)
    for i in range(n):
        f_adj[i].sort()
    f_set = [set(f_adj[i]) for i in range(n)]

    # Precompute frac triangles (u < v < w) once
    tris = []
    for u in range(n):
        for v in f_adj[u]:
            if v <= u:
                continue
            for w in f_adj[v]:
                if w <= v:
                    continue
                if w in f_set[u]:
                    tris.append((u, v, w))

    def eval_color(is_blue: bool) -> int:
        c0 = 1 if is_blue else 0
        c1 = 0 if is_blue else 1
        qD = q * D
        prof = {}
        sig = [[0] * n for _ in range(n)]
        for a in range(n):
            row_c = Cc[a]
            row_s = sig[a]
            for b in range(n):
                t = row_c[b]
                if t == c1:
                    row_s[b] = qD
                elif t == c0:
                    row_s[b] = 0
                else:
                    if a < b:
                        f = F_map[(a, b)]
                        p = [D - v for v in f] if is_blue else list(f)
                    else:
                        f = F_map[(b, a)]
                        p = [D - f[neg[g]] for g in range(q)] if is_blue else [f[neg[g]] for g in range(q)]
                    prof[(a, b)] = p
                    row_s[b] = sum(p)

        # 1. Exact scalar 4-tuple sum S_sc (scaled by q^2 vs actual)
        S_sc = 0
        if is_blue:
            qD2 = qD * qD
            qD3 = qD2 * qD
            qD6 = qD3 * qD3
            for a in range(n):
                Wa = W[a]
                Wa2 = Wa * Wa
                Wa3 = Wa2 * Wa
                S_sc += (Wa2 * Wa2) * qD6
                sa = sig[a]
                for b in range(n):
                    if b == a:
                        continue
                    sab = sa[b]
                    if sab:
                        S_sc += 4 * Wa3 * W[b] * qD3 * (sab * sab * sab)
            for a in range(n):
                Wa2 = W[a] * W[a]
                sa = sig[a]
                for b in range(a + 1, n):
                    sab = sa[b]
                    if sab:
                        sab2 = sab * sab
                        S_sc += 6 * Wa2 * (W[b] * W[b]) * qD2 * (sab2 * sab2)
            for a in range(n):
                Wa2 = W[a] * W[a]
                sa = sig[a]
                nbr = [b for b in range(n) if b != a and sa[b] != 0]
                nn = len(nbr)
                for i1 in range(nn):
                    b = nbr[i1]
                    wb_sab2 = W[b] * (sa[b] * sa[b])
                    sb = sig[b]
                    s_c = 0
                    for i2 in range(i1 + 1, nn):
                        c = nbr[i2]
                        sbc = sb[c]
                        if sbc:
                            s_c += W[c] * (sa[c] * sa[c]) * sbc
                    S_sc += 12 * Wa2 * qD * wb_sab2 * s_c

        adj_mask = [0] * n
        for a in range(n):
            m = 0
            sa = sig[a]
            for b in range(a + 1, n):
                if sa[b] != 0:
                    m |= (1 << b)
            adj_mask[a] = m

        S_dist = 0
        for a in range(n):
            Wa = W[a]
            sa = sig[a]
            ma = adj_mask[a]
            mb_iter = ma
            while mb_iter:
                lsb = mb_iter & -mb_iter
                b = lsb.bit_length() - 1
                mb_iter ^= lsb
                m_ab = ma & adj_mask[b]
                if not m_ab:
                    continue
                Wab_sab = Wa * W[b] * sa[b]
                sb = sig[b]
                mc_iter = m_ab
                while mc_iter:
                    lsbc = mc_iter & -mc_iter
                    c = lsbc.bit_length() - 1
                    mc_iter ^= lsbc
                    m_abc = m_ab & adj_mask[c]
                    if not m_abc:
                        continue
                    fac = Wab_sab * W[c] * sa[c] * sb[c]
                    sc = sig[c]
                    s_d = 0
                    md_iter = m_abc
                    while md_iter:
                        lsbd = md_iter & -md_iter
                        d = lsbd.bit_length() - 1
                        md_iter ^= lsbd
                        s_d += W[d] * sa[d] * sb[d] * sc[d]
                    S_dist += fac * s_d
        S_sc += 24 * S_dist

        # 2. Exact cyclic corrections * q^2
        corr_q2 = 0
        if is_blue:
            # (a, a, b, b) for frac edges (a < b)
            for (a, b) in F_map:
                p = prof[(a, b)]
                p_rev = [p[neg[g]] for g in range(q)]
                C = conv_exact(p, p_rev, add)
                sumC2 = sum(x * x for x in C)
                s2 = sig[a][b] * sig[a][b]
                corr_q2 += 6 * (W[a] * W[a]) * (W[b] * W[b]) * D2 * (q3 * sumC2 - q2 * (s2 * s2))

            # Blue wedges (a; b < c) with Cc[a][b]==2, Cc[a][c]==2, Cc[b][c] != 1
            for a in range(n):
                nbrs = f_adj[a]
                nn = len(nbrs)
                Wa2 = W[a] * W[a]
                for i1 in range(nn):
                    b = nbrs[i1]
                    pba = prof[(b, a)]
                    sab2 = sig[a][b] * sig[a][b]
                    for i2 in range(i1 + 1, nn):
                        c = nbrs[i2]
                        tbc = Cc[b][c]
                        if tbc == 1:
                            continue
                        P = conv_exact(pba, prof[(a, c)], add)
                        sac2 = sig[a][c] * sig[a][c]
                        if tbc == 0:
                            sumP2 = sum(x * x for x in P)
                            ex_q2 = q3 * D2 * sumP2
                            sc_q2 = q2 * D2 * sab2 * sac2
                        else:
                            pbc = prof[(b, c)]
                            sumBP2 = sum(pbc[y] * P[y] * P[y] for y in range(q))
                            ex_q2 = q3 * D * sumBP2
                            sc_q2 = q * D * sab2 * sac2 * sig[b][c]
                        corr_q2 += 12 * Wa2 * W[b] * W[c] * (ex_q2 - sc_q2)

        # Triangle sums T(u, v, w)
        tri_T = {}
        for (u, v, w) in tris:
            Puv = conv_exact(prof[(u, v)], prof[(v, w)], add)
            puw = prof[(u, w)]
            tri_T[(u, v, w)] = sum(puw[x] * Puv[x] for x in range(q))

        # Collect all distinct cyclic 4-sets (triangles, paws, C4, diamonds, K4)
        seen_4 = set()
        for (u, v, w) in tris:
            for z in range(n):
                if z == u or z == v or z == w:
                    continue
                if Cc[u][z] == c0 or Cc[v][z] == c0 or Cc[w][z] == c0:
                    continue
                seen_4.add(tuple(sorted((u, v, w, z))))
        for u in range(n):
            for w in range(u + 1, n):
                if Cc[u][w] == c0:
                    continue
                common = sorted(f_set[u] & f_set[w])
                nc = len(common)
                for i1 in range(nc):
                    v = common[i1]
                    for i2 in range(i1 + 1, nc):
                        z = common[i2]
                        if Cc[v][z] == c0:
                            continue
                        seen_4.add(tuple(sorted((u, v, w, z))))

        for quad in seen_4:
            a, b, c, d = quad
            verts = (a, b, c, d)
            f_edges = [
                (verts[i], verts[j])
                for i in range(4)
                for j in range(i + 1, 4)
                if Cc[verts[i]][verts[j]] == 2
            ]
            ne = len(f_edges)
            w_prod = 24 * W[a] * W[b] * W[c] * W[d]
            sc_q2 = sig[a][b] * sig[a][c] * sig[a][d] * sig[b][c] * sig[b][d] * sig[c][d]
            if ne == 3:
                deg = {x: 0 for x in verts}
                for (u, v) in f_edges:
                    deg[u] += 1
                    deg[v] += 1
                tverts = tuple(sorted(x for x in verts if deg[x] == 2))
                ex_q2 = q4 * D3 * tri_T[tverts]
            elif ne == 4:
                deg = {x: 0 for x in verts}
                for (u, v) in f_edges:
                    deg[u] += 1
                    deg[v] += 1
                if max(deg.values()) == 3:
                    tverts = tuple(sorted(x for x in verts if deg[x] >= 2))
                    leaf_v = [x for x in verts if deg[x] == 1][0]
                    att_v = [x for x in tverts if deg[x] == 3][0]
                    ex_q2 = q3 * D2 * tri_T[tverts] * sig[att_v][leaf_v]
                else:
                    v0 = verts[0]
                    nbr0 = [v for (x, y) in f_edges for v in ((y,) if x == v0 else ((x,) if y == v0 else ()))]
                    v1, v3 = nbr0[0], nbr0[1]
                    v2 = [x for x in verts if x not in (v0, v1, v3)][0]
                    P1 = conv_exact(prof[(v0, v1)], prof[(v1, v2)], add)
                    P2 = conv_exact(prof[(v0, v3)], prof[(v3, v2)], add)
                    ex_q2 = q3 * D2 * sum(P1[y] * P2[y] for y in range(q))
            elif ne == 5:
                miss = [
                    (verts[i], verts[j])
                    for i in range(4)
                    for j in range(i + 1, 4)
                    if Cc[verts[i]][verts[j]] != 2
                ][0]
                u, z = miss
                v, w = [x for x in verts if x not in (u, z)]
                P1 = conv_exact(prof[(v, u)], prof[(u, w)], add)
                P2 = conv_exact(prof[(v, z)], prof[(z, w)], add)
                pvw = prof[(v, w)]
                ex_q2 = q3 * D * sum(pvw[y] * P1[y] * P2[y] for y in range(q))
            elif ne == 6:
                pab, pac, pad = prof[(a, b)], prof[(a, c)], prof[(a, d)]
                pbc, pbd, pcd = prof[(b, c)], prof[(b, d)], prof[(c, d)]
                s_k4 = 0
                for gb in range(q):
                    vab = pab[gb]
                    if vab == 0:
                        continue
                    row_b = sub[gb]
                    for gc in range(q):
                        v2 = vab * pac[gc] * pbc[row_b[gc]]
                        if v2 == 0:
                            continue
                        row_c = sub[gc]
                        s_d = 0
                        for gd in range(q):
                            s_d += pad[gd] * pbd[row_b[gd]] * pcd[row_c[gd]]
                        s_k4 += v2 * s_d
                ex_q2 = q3 * s_k4
            else:
                raise CertRejectError(f"Internal topology error: unexpected ne={ne}")
            corr_q2 += w_prod * (ex_q2 - sc_q2)

        tot_q2 = S_sc + corr_q2
        if tot_q2 % q2 != 0:
            raise CertRejectError(f"Exact q^2 divisibility failed (rem={tot_q2 % q2})")
        return tot_q2 // q2

    return eval_color(False) + eval_color(True)


def run_bruteforce_equivalence_selftest() -> None:
    """Stage 0: Deterministic O((n*q)^4) exact-integer equivalence proof on n=8, q=6 (all 11 topologies + paws)."""
    n_t = 8
    dims_t = [3, 2]
    q_t, _, sub_t, neg_t = make_group_tables(dims_t)
    D_t = 7
    W_t = [1, 3, 2, 4, 1, 2, 3, 2]
    # Deterministic Cc covering 0, 1, 2, triangles, paws, C4, diamonds, K4
    Cc_t = [
        [0, 2, 2, 2, 2, 1, 0, 2],
        [2, 0, 2, 2, 0, 2, 1, 0],
        [2, 2, 0, 2, 2, 0, 2, 1],
        [2, 2, 2, 0, 1, 2, 2, 2],
        [2, 0, 2, 1, 0, 2, 0, 2],
        [1, 2, 0, 2, 2, 0, 2, 1],
        [0, 1, 2, 2, 0, 2, 0, 2],
        [2, 0, 1, 2, 2, 1, 2, 0],
    ]
    F_t = {}
    state = 1234567
    for i in range(n_t):
        for j in range(i + 1, n_t):
            if Cc_t[i][j] == 2:
                vec = []
                for _ in range(q_t):
                    state = (state * 1103515245 + 12345) & 0x7FFFFFFF
                    vec.append(state % (D_t + 1))
                F_t[(i, j)] = vec

    m_t = n_t * q_t
    R_mat = [[0] * m_t for _ in range(m_t)]
    B_mat = [[0] * m_t for _ in range(m_t)]
    w_full = [W_t[i // q_t] for i in range(m_t)]
    for a in range(n_t):
        for b in range(n_t):
            t = Cc_t[a][b]
            for ga in range(q_t):
                for gb in range(q_t):
                    if t == 0:
                        val = 0
                    elif t == 1:
                        val = D_t
                    elif a < b:
                        val = F_t[(a, b)][sub_t[ga][gb]]
                    else:
                        val = F_t[(b, a)][neg_t[sub_t[ga][gb]]]
                    R_mat[a * q_t + ga][b * q_t + gb] = val
                    B_mat[a * q_t + ga][b * q_t + gb] = D_t - val
    for i in range(m_t):
        for j in range(m_t):
            if R_mat[i][j] != R_mat[j][i]:
                raise CertRejectError("Self-test symmetry violation")

    def bf_color(M):
        tot = 0
        for i in range(m_t):
            wi = w_full[i]
            Mi = M[i]
            v = [w_full[j] * Mi[j] for j in range(m_t)]
            for j in range(m_t):
                vj = v[j]
                if vj == 0:
                    continue
                Mj = M[j]
                for k in range(m_t):
                    vk = v[k]
                    mjk = Mj[k]
                    if vk == 0 or mjk == 0:
                        continue
                    Mk = M[k]
                    c = vj * vk * mjk
                    s = 0
                    for l in range(m_t):
                        s += v[l] * Mj[l] * Mk[l]
                    tot += wi * c * s
        return tot

    N_bf = bf_color(R_mat) + bf_color(B_mat)
    N_fast = exact_c4_numerator(n_t, Cc_t, W_t, F_t, D_t, dims_t)
    if N_bf != N_fast:
        raise CertRejectError(f"Brute-force equivalence self-test FAILED: {N_bf} != {N_fast}")


def fmt_rat_dp(f: Fraction, dp: int = 16) -> str:
    scale = 10 ** dp
    scaled = (f.numerator * scale) // f.denominator
    whole = scaled // scale
    rem = scaled % scale
    return f"{whole}.{rem:0{dp}d}"


def verify_cert(cert: dict) -> dict:
    if not isinstance(cert, dict):
        raise CertRejectError("Root JSON must be an object")
    if cert.get("schema_version") != "hunter_eta_c89a_ub_v1":
        raise CertRejectError(f"Invalid schema_version: {cert.get('schema_version')!r}")
    if cert.get("constant_id") != "C_89a" or cert.get("side") != "upper_bound":
        raise CertRejectError("Invalid constant_id or side")

    claimed_ub = parse_exact_rat(cert.get("claimed_upper_bound"), "claimed_upper_bound")
    claimed_c4 = parse_exact_rat(cert.get("claimed_c4_exact"), "claimed_c4_exact")
    if not (Fraction(0) < claimed_c4 < claimed_ub < LIVE_SOTA_C89A_UB):
        raise CertRejectError("Must satisfy 0 < claimed_c4_exact < claimed_upper_bound < LIVE_SOTA_C89A_UB")

    n = parse_exact_int(cert.get("n_coarse"), "n_coarse", 4, 2048)
    D = parse_exact_int(cert.get("edge_probability_denominator"), "edge_probability_denominator", 1, 1 << 40)

    dims_raw = cert.get("group_dims")
    if not isinstance(dims_raw, list) or len(dims_raw) == 0 or len(dims_raw) > 8:
        raise CertRejectError("group_dims must be non-empty list of length 1..8")
    dims = [parse_exact_int(d, f"group_dims[{i}]", 2, 1024) for i, d in enumerate(dims_raw)]
    q = 1
    for d in dims:
        q *= d
    if q > 1024:
        raise CertRejectError(f"Group order q={q} exceeds limit")

    W_raw = cert.get("coarse_weights")
    if not isinstance(W_raw, list) or len(W_raw) != n:
        raise CertRejectError(f"coarse_weights must have length {n}")
    W = [parse_exact_int(w, f"coarse_weights[{i}]", 1, 1 << 40) for i, w in enumerate(W_raw)]
    W_sum = sum(W)

    Cc_raw = cert.get("coarse_matrix")
    if not isinstance(Cc_raw, list) or len(Cc_raw) != n:
        raise CertRejectError(f"coarse_matrix must be {n}x{n}")
    Cc = []
    for a in range(n):
        row = Cc_raw[a]
        if not isinstance(row, list) or len(row) != n:
            raise CertRejectError(f"coarse_matrix[{a}] must have length {n}")
        Cc.append([parse_exact_int(v, f"coarse_matrix[{a}][{b}]", 0, 2) for b, v in enumerate(row)])

    expected_frac_edges = set()
    for a in range(n):
        if Cc[a][a] != 0:
            raise CertRejectError(f"Diagonal coarse_matrix[{a}][{a}] must be 0")
        for b in range(a + 1, n):
            if Cc[a][b] != Cc[b][a]:
                raise CertRejectError(f"coarse_matrix asymmetric at ({a}, {b})")
            if Cc[a][b] == 2:
                expected_frac_edges.add((a, b))

    fe_raw = cert.get("frac_edges")
    if not isinstance(fe_raw, list) or len(fe_raw) != len(expected_frac_edges):
        raise CertRejectError(f"frac_edges length mismatch: got {len(fe_raw) if isinstance(fe_raw, list) else -1}, expected {len(expected_frac_edges)}")

    F_map = {}
    for idx, entry in enumerate(fe_raw):
        if not isinstance(entry, list) or len(entry) != 2 + q:
            raise CertRejectError(f"frac_edges[{idx}] must have length {2 + q}")
        u = parse_exact_int(entry[0], f"frac_edges[{idx}].u", 0, n - 1)
        v = parse_exact_int(entry[1], f"frac_edges[{idx}].v", u + 1, n - 1)
        if (u, v) not in expected_frac_edges:
            raise CertRejectError(f"frac_edges[{idx}]=({u},{v}) not a Cc==2 pair")
        if (u, v) in F_map:
            raise CertRejectError(f"Duplicate frac edge ({u},{v})")
        F_map[(u, v)] = [parse_exact_int(entry[2 + g], f"frac_edges[{idx}][{g}]", 0, D) for g in range(q)]
    if len(F_map) != len(expected_frac_edges):
        raise CertRejectError("Missing fractional edge in frac_edges")

    N_tot = exact_c4_numerator(n, Cc, W, F_map, D, dims)
    denom = ((q * W_sum) ** 4) * (D ** 6)
    c4_exact = Fraction(N_tot, denom)
    if c4_exact != claimed_c4:
        raise CertRejectError(f"Computed exact c4 does not match claimed_c4_exact")
    if not (c4_exact < claimed_ub < LIVE_SOTA_C89A_UB):
        raise CertRejectError("Computed exact c4 fails strict bound hierarchy")

    return {
        "status": "CERTIFIED_PASS",
        "total_blocks": n * q,
        "n_coarse": n,
        "group_order": q,
        "n_frac_edges": len(F_map),
        "D": D,
        "claimed_upper_bound": f"{claimed_ub.numerator}/{claimed_ub.denominator}",
        "exact_c4_16dp": fmt_rat_dp(c4_exact, 16),
        "live_sota_beaten": f"{LIVE_SOTA_C89A_UB.numerator}/{LIVE_SOTA_C89A_UB.denominator}",
    }


def run_negative_controls(valid_cert: dict) -> int:
    tests = []
    tests.append(("NC01_dup_key_root", lambda: verify_cert(load_strict_json('{"a": 1, "a": 2}'))))
    tests.append(("NC02_dup_key_nested", lambda: verify_cert(load_strict_json('{"live_record_beaten": {"a": 1, "a": 2}}'))))
    tests.append(("NC03_float_json", lambda: verify_cert(load_strict_json('{"x": 0.0301388}'))))
    tests.append(("NC04_sci_float_json", lambda: verify_cert(load_strict_json('{"x": 1E-5}'))))
    tests.append(("NC05_nan_json", lambda: verify_cert(load_strict_json('{"x": NaN}'))))

    def nc06():
        c = copy.deepcopy(valid_cert)
        c["edge_probability_denominator"] = 1 << 63
        verify_cert(c)
    tests.append(("NC06_int64_overflow", nc06))

    def nc07():
        c = copy.deepcopy(valid_cert)
        c["coarse_matrix"][0][1] = (c["coarse_matrix"][0][1] + 1) % 3
        verify_cert(c)
    tests.append(("NC07_asymmetric_Cc", nc07))

    def nc08():
        c = copy.deepcopy(valid_cert)
        c["coarse_matrix"][0][0] = 1
        verify_cert(c)
    tests.append(("NC08_nonzero_diag_Cc", nc08))

    def nc09():
        c = copy.deepcopy(valid_cert)
        c["frac_edges"][0][2] = c["edge_probability_denominator"] + 1
        verify_cert(c)
    tests.append(("NC09_prob_gt_D", nc09))

    def nc10():
        c = copy.deepcopy(valid_cert)
        c["coarse_weights"][0] = 0
        verify_cert(c)
    tests.append(("NC10_zero_weight", nc10))

    def nc11():
        c = copy.deepcopy(valid_cert)
        c["frac_edges"].pop()
        verify_cert(c)
    tests.append(("NC11_missing_frac_edge", nc11))

    def nc12():
        c = copy.deepcopy(valid_cert)
        ex = parse_exact_rat(c["claimed_c4_exact"], "ex")
        # Claim an upper bound strictly smaller than exact c4 by 10^-16 (passes pre-check against SOTA, fails exact c4!)
        forged_ub = ex - Fraction(1, 10 ** 16)
        c["claimed_upper_bound"] = f"{forged_ub.numerator}/{forged_ub.denominator}"
        c["claimed_c4_exact"] = f"{(forged_ub - Fraction(1, 10 ** 17)).numerator}/{(forged_ub - Fraction(1, 10 ** 17)).denominator}"
        verify_cert(c)
    tests.append(("NC12_forged_bound_below_exact", nc12))

    def nc13():
        c = copy.deepcopy(valid_cert)
        # Flip ONE single entry of the 7680x7680 graphon by 1/D while keeping claimed_c4_exact unchanged!
        v0 = c["frac_edges"][0][2]
        c["frac_edges"][0][2] = v0 - 1 if v0 > 0 else v0 + 1
        verify_cert(c)
    tests.append(("NC13_single_entry_1ulp_tamper", nc13))

    passed = 0
    for name, fn in tests:
        rejected = False
        try:
            fn()
        except CertRejectError:
            rejected = True
        if not rejected:
            raise CertRejectError(f"Negative control {name} FAILED to reject!")
        passed += 1
    return passed


def main():
    t0_ns = time.perf_counter_ns()
    run_bruteforce_equivalence_selftest()
    t_st_ms = (time.perf_counter_ns() - t0_ns) // 1000000

    t1_ns = time.perf_counter_ns()
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else (Path(__file__).resolve().parent / "c89a_ub_cert.json")
    run_ncs = "--no-nc" not in sys.argv
    raw = cert_path.read_text(encoding="utf-8")
    cert = load_strict_json(raw)
    res = verify_cert(cert)
    res["bruteforce_selftest"] = "EXACT_0_DIFF_PASS"
    res["selftest_ms"] = t_st_ms
    res["cert_verify_ms"] = (time.perf_counter_ns() - t1_ns) // 1000000
    if run_ncs:
        t2_ns = time.perf_counter_ns()
        n_nc = run_negative_controls(cert)
        res["negative_controls_rejected"] = f"{n_nc}/{n_nc}"
        res["nc_ms"] = (time.perf_counter_ns() - t2_ns) // 1000000
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    try:
        main()
    except CertRejectError as exc:
        print(f"REJECTED: {exc}", file=sys.stderr)
        sys.exit(1)
