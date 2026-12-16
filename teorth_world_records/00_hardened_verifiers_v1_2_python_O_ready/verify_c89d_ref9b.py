#!/usr/bin/env python3
"""
Hostile Zero-Shared-Code Clean-Room Soundness Referee #9B Verifier for C_89d LB
(Ramsey Multiplicity Constant of K_7).

Strict governance:
- Zero shared code with Breaker I.
- Zero `assert` statements (all checks raise RuntimeError).
- Zero IEEE-754 float arithmetic in any proof decision (exact int / Fraction only).
- Cross-platform Path(__file__).resolve() path handling.
- Rebuilds all 1,044 7-vertex graphs, 39 flag types, exact flag bases, and exact
  flag multiplication tables from scratch, with Burnside orbit-sum completeness
  proofs.
- Certifies PSDness of all 78 SDP matrices Q = L^T L BOTH as explicit integer
  Gram matrices AND via independent exact Fraction pivoted LDL^T decomposition.
- Certifies the neighborhood convexity recursion and exact piecewise rational
  tangent lower bounds on [0, 21/40] and [21/40, 1].
- Runs 8 hostile forged negative controls and requires 8/8 rejections.
"""

from __future__ import annotations

import copy
import gzip
import itertools
import json
import time
from fractions import Fraction
from pathlib import Path


def edge_pairs(n: int) -> list[tuple[int, int]]:
    return [(i, j) for i in range(n) for j in range(i + 1, n)]


def canonical_unlabelled_deg(n: int, adj_bits: list[int]) -> tuple[int, int]:
    """
    Exact canonical bitmask (minimum over all degree-sorted vertex relabellings)
    and exact automorphism group size |Aut(G)|.
    """
    degs = [adj_bits[v].bit_count() for v in range(n)]
    buckets: dict[int, list[int]] = {}
    for v, d in enumerate(degs):
        buckets.setdefault(d, []).append(v)
    ordered_groups = [buckets[d] for d in sorted(buckets)]
    group_perms = [list(itertools.permutations(g)) for g in ordered_groups]

    best_mask: int | None = None
    best_count = 0
    pairs = edge_pairs(n)
    for combo in itertools.product(*group_perms):
        order: list[int] = []
        for part in combo:
            order.extend(part)
        mask = 0
        bit = 0
        for i, j in pairs:
            if (adj_bits[order[i]] >> order[j]) & 1:
                mask |= 1 << bit
            bit += 1
        if best_mask is None or mask < best_mask:
            best_mask = mask
            best_count = 1
        elif mask == best_mask:
            best_count += 1
    if best_mask is None:
        raise RuntimeError("Empty permutation set in canonical_unlabelled_deg")
    return best_mask, best_count


def mask_to_adj_bits(n: int, mask: int) -> list[int]:
    adj = [0] * n
    bit = 0
    for i in range(n):
        for j in range(i + 1, n):
            if (mask >> bit) & 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            bit += 1
    return adj


def enumerate_all_g7() -> list[tuple[int, list[int], int]]:
    """
    Independently enumerate all non-isomorphic graphs on 7 vertices by
    inductive vertex attachment, and prove completeness via Burnside orbit sum:
      sum_{G} 7! / |Aut(G)| == 2^21.
    Returns list of (canon_mask, adj_bits, aut_size).
    """
    cur: dict[int, list[int]] = {0: [0]}
    for m in range(2, 8):
        nxt: dict[int, list[int]] = {}
        for prev_adj in cur.values():
            for att in range(1 << (m - 1)):
                adj = prev_adj[:] + [0]
                for i in range(m - 1):
                    if (att >> i) & 1:
                        adj[i] |= 1 << (m - 1)
                        adj[m - 1] |= 1 << i
                cm, _ = canonical_unlabelled_deg(m, adj)
                if cm not in nxt:
                    nxt[cm] = mask_to_adj_bits(m, cm)
        cur = nxt

    out: list[tuple[int, list[int], int]] = []
    orbit_sum = 0
    fact7 = 5040
    for cm in sorted(cur):
        adj = cur[cm]
        cm2, aut = canonical_unlabelled_deg(7, adj)
        if cm2 != cm:
            raise RuntimeError("Canonical mask mismatch during G7 verification")
        if fact7 % aut != 0:
            raise RuntimeError(f"Automorphism size {aut} does not divide 7!")
        orbit_sum += fact7 // aut
        out.append((cm, adj, aut))

    if len(out) != 1044:
        raise RuntimeError(f"Expected 1044 non-isomorphic 7-vertex graphs, got {len(out)}")
    if orbit_sum != (1 << 21):
        raise RuntimeError(f"Burnside orbit sum failed: {orbit_sum} != {1 << 21}")
    return out


def canonical_flag_mask(m: int, k: int, adj_bits: list[int]) -> tuple[int, int]:
    """
    Minimum edge bitmask fixing labelled vertices 0..k-1 and permuting k..m-1.
    Also returns |Aut_sigma(F)|.
    """
    u = m - k
    pairs = edge_pairs(m)
    best: int | None = None
    best_cnt = 0
    for perm in itertools.permutations(range(k, m)):
        mapping = list(range(k)) + list(perm)
        mask = 0
        bit = 0
        for i, j in pairs:
            if (adj_bits[mapping[i]] >> mapping[j]) & 1:
                mask |= 1 << bit
            bit += 1
        if best is None or mask < best:
            best = mask
            best_cnt = 1
        elif mask == best:
            best_cnt += 1
    if best is None:
        raise RuntimeError("Empty flag permutation set")
    return best, best_cnt


def build_types_and_flags() -> list[dict]:
    """
    Independently construct all 39 canonical flag types for N=7:
      (k, m) in [(1, 4), (3, 5), (5, 6)]
    following the certificate's canonical minimum-mask specification, and prove
    completeness of both types and flags via exact orbit sums.
    """
    spec = [(1, 4, 140), (3, 5, 1260), (5, 6, 5040)]
    types_list: list[dict] = []

    for k, m, expected_denom in spec:
        u = m - k
        fact_u = 1
        for x in range(2, u + 1):
            fact_u *= x
        denom = 5040 // (fact_u * fact_u)
        if denom != expected_denom:
            raise RuntimeError(f"Denominator mismatch for (k={k}, m={m}): {denom} != {expected_denom}")

        k_bits = k * (k - 1) // 2
        seen_t: set[int] = set()
        type_masks_ordered: list[int] = []
        fact_k = 1
        for x in range(2, k + 1):
            fact_k *= x
        type_orbit_sum = 0

        for tm in range(1 << k_bits):
            adj_k = mask_to_adj_bits(k, tm)
            ctm, aut_k = canonical_flag_mask(k, 0, adj_k)
            if ctm not in seen_t:
                seen_t.add(ctm)
                type_masks_ordered.append(ctm)
                if fact_k % aut_k != 0:
                    raise RuntimeError(f"Type aut {aut_k} does not divide {k}!")
                type_orbit_sum += fact_k // aut_k

        if type_orbit_sum != (1 << k_bits):
            raise RuntimeError(f"Type orbit sum failed for k={k}: {type_orbit_sum} != {1 << k_bits}")

        for ctm in type_masks_ordered:
            # Enumerate all flags extending ctm
            extra_pairs = [(i, j) for i in range(m) for j in range(i + 1, m) if j >= k]
            extra_bits = len(extra_pairs)
            base_adj = mask_to_adj_bits(k, ctm) + [0] * u
            seen_f: dict[int, int] = {}
            flags_ordered: list[int] = []
            flag_orbit_sum = 0
            for em in range(1 << extra_bits):
                adj = base_adj[:]
                for eb, (i, j) in enumerate(extra_pairs):
                    if (em >> eb) & 1:
                        adj[i] |= 1 << j
                        adj[j] |= 1 << i
                cf, aut_f = canonical_flag_mask(m, k, adj)
                if cf not in seen_f:
                    seen_f[cf] = len(flags_ordered)
                    flags_ordered.append(cf)
                    if fact_u % aut_f != 0:
                        raise RuntimeError(f"Flag aut {aut_f} does not divide {u}!")
                    flag_orbit_sum += fact_u // aut_f

            if flag_orbit_sum != (1 << extra_bits):
                raise RuntimeError(
                    f"Flag orbit sum failed for (k={k}, ctm={ctm}): {flag_orbit_sum} != {1 << extra_bits}"
                )

            # Build direct lookup: full m-graph mask (with 0..k-1 equal to ctm) -> flag index
            full_map: dict[int, int] = {}
            all_m_pairs = edge_pairs(m)
            for em in range(1 << extra_bits):
                adj = base_adj[:]
                for eb, (i, j) in enumerate(extra_pairs):
                    if (em >> eb) & 1:
                        adj[i] |= 1 << j
                        adj[j] |= 1 << i
                raw_mask = 0
                bit = 0
                for i, j in all_m_pairs:
                    if (adj[i] >> j) & 1:
                        raw_mask |= 1 << bit
                    bit += 1
                cf, _ = canonical_flag_mask(m, k, adj)
                full_map[raw_mask] = seen_f[cf]

            types_list.append(
                {
                    "k": k,
                    "m": m,
                    "nf": len(flags_ordered),
                    "denom": denom,
                    "type_mask": ctm,
                    "flags": flags_ordered,
                    "full_map": full_map,
                }
            )

    if len(types_list) != 39:
        raise RuntimeError(f"Expected 39 flag types, got {len(types_list)}")
    return types_list


def count_cliques(adj_bits: list[int], r: int, color: int) -> int:
    """Count red (color=1) or blue (color=0) K_r subgraphs in a 7-vertex graph."""
    cnt = 0
    for comb in itertools.combinations(range(7), r):
        ok = True
        for idx_a in range(r):
            va = comb[idx_a]
            row = adj_bits[va]
            for idx_b in range(idx_a + 1, r):
                vb = comb[idx_b]
                if ((row >> vb) & 1) != color:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            cnt += 1
    return cnt


def exact_pivoted_ldlt_psd(Q: list[list[int]]) -> tuple[bool, int]:
    """
    Independent exact Fraction pivoted LDL^T decomposition to certify Q >= 0.
    Returns (is_psd, rank).
    Works for both positive definite and rank-deficient positive semidefinite
    symmetric integer matrices.
    """
    n = len(Q)
    if n == 0:
        return True, 0
    # Verify exact symmetry
    for i in range(n):
        if len(Q[i]) != n:
            raise RuntimeError("Non-square matrix in LDL^T check")
        for j in range(i + 1, n):
            if Q[i][j] != Q[j][i]:
                return False, -1

    # Convert to Fraction working matrix A (Schur complement updated in place)
    A: list[list[Fraction]] = [[Fraction(Q[i][j]) for j in range(n)] for i in range(n)]
    rank = 0
    for step in range(n):
        # Check for negative diagonal immediately
        piv = -1
        best_diag = Fraction(0)
        for i in range(step, n):
            d = A[i][i]
            if d < 0:
                return False, -1
            if d > best_diag:
                best_diag = d
                piv = i
        if piv == -1:
            # All remaining diagonals are 0; for PSD, all remaining off-diagonals MUST be 0!
            for i in range(step, n):
                for j in range(i + 1, n):
                    if A[i][j] != 0:
                        return False, -1
            break
        # Swap row/col step <-> piv
        if piv != step:
            A[step], A[piv] = A[piv], A[step]
            for r in range(step, n):
                A[r][step], A[r][piv] = A[r][piv], A[r][step]
        d = A[step][step]
        if d <= 0:
            return False, -1
        inv_d = Fraction(1) / d
        # Rank-1 Schur complement update on trailing submatrix
        col = [A[i][step] for i in range(step + 1, n)]
        for idx_i, i in enumerate(range(step + 1, n)):
            ci = col[idx_i]
            if ci == 0:
                continue
            factor = ci * inv_d
            row_i = A[i]
            for idx_j in range(idx_i, len(col)):
                cj = col[idx_j]
                if cj == 0:
                    continue
                j = step + 1 + idx_j
                val = row_i[j] - factor * cj
                row_i[j] = val
                A[j][i] = val
        rank += 1
    return True, rank


def compute_exact_flag_products(
    g7: list[tuple[int, list[int], int]],
    types_list: list[dict],
) -> list[list[dict[tuple[int, int], int]]]:
    """
    Compute exact flag product counts C(type_t; a, b; G) for every type t (0..38)
    and every graph gi (0..1043), storing symmetric pairs (min(a,b), max(a,b))
    with ordered multiplicity (so off-diagonal pairs count both (a,b) and (b,a)).

    Also verifies the EXACT partition-of-unity identity on EVERY graph for every k:
      sum_{t with size k} (k! / |Aut(sigma_t)|) * (sum_{a,b} C(t;a,b;G)) / denom_t == 1.
    """
    n_g7 = len(g7)
    n_types = len(types_list)

    # Index types by (k, type_mask)
    type_lookup: dict[tuple[int, int], int] = {}
    type_aut_mult: list[int] = []
    for t_idx, t in enumerate(types_list):
        type_lookup[(t["k"], t["type_mask"])] = t_idx
        k = t["k"]
        _, aut_k = canonical_flag_mask(k, 0, mask_to_adj_bits(k, t["type_mask"]))
        fact_k = 1
        for x in range(2, k + 1):
            fact_k *= x
        type_aut_mult.append(fact_k // aut_k)

    # Result structure: prod[t_idx][gi] = dict[(a, b)] -> ordered count (with a <= b)
    prods: list[list[dict[tuple[int, int], int]]] = [
        [{} for _ in range(n_g7)] for _ in range(n_types)
    ]

    # Precompute bit-index tables for subgraphs of sizes 4, 5, 6 and type sizes 1, 3, 5
    pairs_by_sz = {sz: edge_pairs(sz) for sz in (1, 3, 4, 5, 6)}

    # Precompute ordered k-tuples and 2-way splits of remaining 7-k vertices
    # For k=1, u=3: 7 * C(6,3) = 140
    # For k=3, u=2: 7*6*5 * C(4,2) = 1260
    # For k=5, u=1: 7*6*5*4*3 * C(2,1) = 5040
    k1_configs = []
    for v0 in range(7):
        rem = [v for v in range(7) if v != v0]
        for u1 in itertools.combinations(rem, 3):
            u1_set = set(u1)
            u2 = tuple(v for v in rem if v not in u1_set)
            k1_configs.append(((v0,) + u1, (v0,) + u2))
    if len(k1_configs) != 140:
        raise RuntimeError("k=1 config count mismatch")

    k3_configs = []
    for v_tup in itertools.permutations(range(7), 3):
        v_set = set(v_tup)
        rem = [v for v in range(7) if v not in v_set]
        splits = []
        for u1 in itertools.combinations(rem, 2):
            u1_set = set(u1)
            u2 = tuple(v for v in rem if v not in u1_set)
            splits.append((v_tup + u1, v_tup + u2))
        k3_configs.append((v_tup, splits))
    if len(k3_configs) * 6 != 1260:
        raise RuntimeError("k=3 config count mismatch")

    k5_configs = []
    for v_tup in itertools.permutations(range(7), 5):
        v_set = set(v_tup)
        r0, r1 = [v for v in range(7) if v not in v_set]
        k5_configs.append((v_tup, v_tup + (r0,), v_tup + (r1,)))
    if len(k5_configs) * 2 != 5040:
        raise RuntimeError("k=5 config count mismatch")

    t1_idx = type_lookup[(1, 0)]
    t1_fmap = types_list[t1_idx]["full_map"]

    k3_tmap = {t["type_mask"]: idx for idx, t in enumerate(types_list) if t["k"] == 3}
    k5_tmap = {t["type_mask"]: idx for idx, t in enumerate(types_list) if t["k"] == 5}
    fmaps = [t["full_map"] for t in types_list]

    for gi, (_, adj, _) in enumerate(g7):
        # k = 1 (type 0, m = 4)
        d1 = prods[t1_idx][gi]
        for tup1, tup2 in k1_configs:
            # m=4 mask for tup1
            a0, a1, a2, a3 = tup1
            m1 = (
                ((adj[a0] >> a1) & 1)
                | (((adj[a0] >> a2) & 1) << 1)
                | (((adj[a0] >> a3) & 1) << 2)
                | (((adj[a1] >> a2) & 1) << 3)
                | (((adj[a1] >> a3) & 1) << 4)
                | (((adj[a2] >> a3) & 1) << 5)
            )
            b0, b1, b2, b3 = tup2
            m2 = (
                ((adj[b0] >> b1) & 1)
                | (((adj[b0] >> b2) & 1) << 1)
                | (((adj[b0] >> b3) & 1) << 2)
                | (((adj[b1] >> b2) & 1) << 3)
                | (((adj[b1] >> b3) & 1) << 4)
                | (((adj[b2] >> b3) & 1) << 5)
            )
            fa = t1_fmap[m1]
            fb = t1_fmap[m2]
            key = (fa, fb) if fa <= fb else (fb, fa)
            d1[key] = d1.get(key, 0) + 1

        # k = 3 (types 1..4, m = 5)
        for (v0, v1, v2), splits in k3_configs:
            tm = (
                ((adj[v0] >> v1) & 1)
                | (((adj[v0] >> v2) & 1) << 1)
                | (((adj[v1] >> v2) & 1) << 2)
            )
            t_idx = k3_tmap.get(tm)
            if t_idx is None:
                continue
            fmap = fmaps[t_idx]
            dt = prods[t_idx][gi]
            for tup1, tup2 in splits:
                x0, x1, x2, x3, x4 = tup1
                m1 = (
                    ((adj[x0] >> x1) & 1)
                    | (((adj[x0] >> x2) & 1) << 1)
                    | (((adj[x0] >> x3) & 1) << 2)
                    | (((adj[x0] >> x4) & 1) << 3)
                    | (((adj[x1] >> x2) & 1) << 4)
                    | (((adj[x1] >> x3) & 1) << 5)
                    | (((adj[x1] >> x4) & 1) << 6)
                    | (((adj[x2] >> x3) & 1) << 7)
                    | (((adj[x2] >> x4) & 1) << 8)
                    | (((adj[x3] >> x4) & 1) << 9)
                )
                y0, y1, y2, y3, y4 = tup2
                m2 = (
                    ((adj[y0] >> y1) & 1)
                    | (((adj[y0] >> y2) & 1) << 1)
                    | (((adj[y0] >> y3) & 1) << 2)
                    | (((adj[y0] >> y4) & 1) << 3)
                    | (((adj[y1] >> y2) & 1) << 4)
                    | (((adj[y1] >> y3) & 1) << 5)
                    | (((adj[y1] >> y4) & 1) << 6)
                    | (((adj[y2] >> y3) & 1) << 7)
                    | (((adj[y2] >> y4) & 1) << 8)
                    | (((adj[y3] >> y4) & 1) << 9)
                )
                fa = fmap[m1]
                fb = fmap[m2]
                key = (fa, fb) if fa <= fb else (fb, fa)
                dt[key] = dt.get(key, 0) + 1

        # k = 5 (types 5..38, m = 6)
        for (v0, v1, v2, v3, v4), tup1, tup2 in k5_configs:
            tm = (
                ((adj[v0] >> v1) & 1)
                | (((adj[v0] >> v2) & 1) << 1)
                | (((adj[v0] >> v3) & 1) << 2)
                | (((adj[v0] >> v4) & 1) << 3)
                | (((adj[v1] >> v2) & 1) << 4)
                | (((adj[v1] >> v3) & 1) << 5)
                | (((adj[v1] >> v4) & 1) << 6)
                | (((adj[v2] >> v3) & 1) << 7)
                | (((adj[v2] >> v4) & 1) << 8)
                | (((adj[v3] >> v4) & 1) << 9)
            )
            t_idx = k5_tmap.get(tm)
            if t_idx is None:
                continue
            fmap = fmaps[t_idx]
            dt = prods[t_idx][gi]
            # For k=5, swapping r0 <-> r1 gives (fa, fb) AND (fb, fa) -> multiplicity +2!
            r0 = tup1[5]
            r1 = tup2[5]
            # Build m=6 masks from the 10-bit base plus 5 attachment bits!
            # Bits for m=6:
            # (0,1)=0,(0,2)=1,(0,3)=2,(0,4)=3,(0,5)=4,
            # (1,2)=5,(1,3)=6,(1,4)=7,(1,5)=8,
            # (2,3)=9,(2,4)=10,(2,5)=11,
            # (3,4)=12,(3,5)=13,
            # (4,5)=14
            base6 = (
                (tm & 0xF)
                | (((tm >> 4) & 0x7) << 5)
                | (((tm >> 7) & 0x3) << 9)
                | (((tm >> 9) & 0x1) << 12)
            )
            m1 = (
                base6
                | (((adj[v0] >> r0) & 1) << 4)
                | (((adj[v1] >> r0) & 1) << 8)
                | (((adj[v2] >> r0) & 1) << 11)
                | (((adj[v3] >> r0) & 1) << 13)
                | (((adj[v4] >> r0) & 1) << 14)
            )
            m2 = (
                base6
                | (((adj[v0] >> r1) & 1) << 4)
                | (((adj[v1] >> r1) & 1) << 8)
                | (((adj[v2] >> r1) & 1) << 11)
                | (((adj[v3] >> r1) & 1) << 13)
                | (((adj[v4] >> r1) & 1) << 14)
            )
            fa = fmap[m1]
            fb = fmap[m2]
            key = (fa, fb) if fa <= fb else (fb, fa)
            dt[key] = dt.get(key, 0) + 2

        # Exact partition-of-unity check on graph gi for k=1, k=3, k=5
        for k_val in (1, 3, 5):
            tot = Fraction(0)
            for t_idx, t in enumerate(types_list):
                if t["k"] != k_val:
                    continue
                cnt_sum = sum(prods[t_idx][gi].values())
                tot += Fraction(type_aut_mult[t_idx] * cnt_sum, t["denom"])
            if tot != Fraction(1):
                raise RuntimeError(f"Partition of unity failed on G[{gi}] for k={k_val}: {tot}")

    return prods


def verify_cert_dict(
    cert: dict,
    g7: list[tuple[int, list[int], int]],
    cliques: list[dict[str, int]],
    types_list: list[dict],
    prods: list[list[dict[tuple[int, int], int]]],
    claimed_lb: Fraction,
    run_ldlt: bool = True,
) -> dict:
    """
    Strictly verify a C_89d LB certificate dict from first principles.
    Raises RuntimeError on ANY violation.
    """
    if not isinstance(cert, dict):
        raise RuntimeError("Certificate must be a JSON object")
    if cert.get("problem") != "C_89d_LB":
        raise RuntimeError(f"Unexpected problem tag: {cert.get('problem')}")

    scale_L = cert.get("scale_L")
    scale_Q = cert.get("scale_Q")
    if not (isinstance(scale_L, int) and not isinstance(scale_L, bool) and scale_L > 0):
        raise RuntimeError("scale_L must be a positive int")
    if not (isinstance(scale_Q, int) and not isinstance(scale_Q, bool) and scale_Q == scale_L * scale_L):
        raise RuntimeError(f"scale_Q must equal scale_L^2: {scale_Q} != {scale_L * scale_L}")

    g_pair = cert.get("g")
    b_pair = cert.get("b")
    if not (isinstance(g_pair, list) and len(g_pair) == 2 and all(isinstance(x, int) and not isinstance(x, bool) for x in g_pair)):
        raise RuntimeError("Invalid g rational")
    if not (isinstance(b_pair, list) and len(b_pair) == 2 and all(isinstance(x, int) and not isinstance(x, bool) for x in b_pair)):
        raise RuntimeError("Invalid b rational")
    if g_pair[1] <= 0 or b_pair[1] <= 0:
        raise RuntimeError("Non-positive denominator in g or b")
    gamma = Fraction(g_pair[0], g_pair[1])
    beta = Fraction(b_pair[0], b_pair[1])
    if not (Fraction(0) < gamma < Fraction(1) and Fraction(0) < beta < Fraction(1)):
        raise RuntimeError("gamma and beta must be in (0, 1)")
    if gamma + beta != Fraction(1):
        raise RuntimeError(f"Expected gamma + beta == 1 for single-knot proof, got {gamma} + {beta}")

    # Verify types_meta matches our independently generated types identically
    tmeta = cert.get("types_meta")
    if not isinstance(tmeta, list) or len(tmeta) != len(types_list):
        raise RuntimeError("types_meta length mismatch")
    for idx, (meta, t) in enumerate(zip(tmeta, types_list)):
        expected = [t["k"], t["m"], t["nf"], t["denom"], t["type_mask"]]
        if meta != expected:
            raise RuntimeError(f"types_meta[{idx}] mismatch: {meta} != {expected}")

    def eval_sdp(factors_key: str, obj_vec: list[Fraction]) -> tuple[Fraction, int, int]:
        factors = cert.get(factors_key)
        if not isinstance(factors, list) or len(factors) != len(types_list):
            raise RuntimeError(f"{factors_key} length mismatch")

        n_g7 = len(g7)
        # Accumulate exact integer sum over 5040 * scale_Q
        acc = [0] * n_g7
        total_rank = 0
        for t_idx, (L_mat, t) in enumerate(zip(factors, types_list)):
            nf = t["nf"]
            denom = t["denom"]
            if 5040 % denom != 0:
                raise RuntimeError(f"denom {denom} does not divide 5040")
            mult = 5040 // denom
            if not isinstance(L_mat, list):
                raise RuntimeError(f"{factors_key}[{t_idx}] is not a matrix")
            # Validate every entry is a genuine exact integer
            for r_idx, row in enumerate(L_mat):
                if not isinstance(row, list) or len(row) != nf:
                    raise RuntimeError(f"{factors_key}[{t_idx}] row {r_idx} width mismatch")
                for val in row:
                    if not isinstance(val, int) or isinstance(val, bool):
                        raise RuntimeError(f"Non-integer entry in {factors_key}[{t_idx}]")
            # Compute Q = L^T L exactly in Python big ints
            Q = [[0] * nf for _ in range(nf)]
            for row in L_mat:
                for a in range(nf):
                    ra = row[a]
                    if ra == 0:
                        continue
                    Qa = Q[a]
                    for b in range(a, nf):
                        rb = row[b]
                        if rb != 0:
                            Qa[b] += ra * rb
            for a in range(nf):
                for b in range(a + 1, nf):
                    Q[b][a] = Q[a][b]

            # Independent exact Fraction pivoted LDL^T PSD check
            if run_ldlt:
                is_psd, rnk = exact_pivoted_ldlt_psd(Q)
                if not is_psd:
                    raise RuntimeError(f"Exact Fraction LDL^T rejected PSDness of {factors_key}[{t_idx}]")
                total_rank += rnk

            # Evaluate <Q, C(t; .; G)> on all 1,044 graphs
            prod_t = prods[t_idx]
            for gi in range(n_g7):
                s = 0
                for (a, b), cnt in prod_t[gi].items():
                    s += Q[a][b] * cnt
                if s != 0:
                    acc[gi] += s * mult

        denom_tot = 5040 * scale_Q
        min_val: Fraction | None = None
        min_gi = -1
        for gi in range(n_g7):
            v = obj_vec[gi] - Fraction(acc[gi], denom_tot)
            if min_val is None or v < min_val:
                min_val = v
                min_gi = gi
        if min_val is None:
            raise RuntimeError("No graphs evaluated")
        return min_val, min_gi, total_rank

    # Objective 1: R_5 + gamma * B_7
    obj_57 = [Fraction(c["r5"], 21) + gamma * Fraction(c["b7"], 1) for c in cliques]
    L57_computed, gi57, rank57 = eval_sdp("L57_factors", obj_57)

    # Objective 2: R_6 + beta * B_6
    obj_66 = [Fraction(c["r6"], 7) + beta * Fraction(c["b6"], 7) for c in cliques]
    L66_computed, gi66, rank66 = eval_sdp("L66_factors", obj_66)

    # Check claimed L57_exact and L66_exact in certificate
    l57_claim_pair = cert.get("L57_exact")
    l66_claim_pair = cert.get("L66_exact")
    if not (isinstance(l57_claim_pair, list) and len(l57_claim_pair) == 2 and l57_claim_pair[1] > 0):
        raise RuntimeError("Malformed L57_exact")
    if not (isinstance(l66_claim_pair, list) and len(l66_claim_pair) == 2 and l66_claim_pair[1] > 0):
        raise RuntimeError("Malformed L66_exact")
    L57_claimed = Fraction(l57_claim_pair[0], l57_claim_pair[1])
    L66_claimed = Fraction(l66_claim_pair[0], l66_claim_pair[1])

    if L57_computed < L57_claimed:
        raise RuntimeError(f"SDP 1 bound FAILED: computed {L57_computed} < claimed {L57_claimed}")
    if L66_computed < L66_claimed:
        raise RuntimeError(f"SDP 2 bound FAILED: computed {L66_computed} < claimed {L66_claimed}")
    if L57_computed <= 0 or L66_computed <= 0:
        raise RuntimeError("Non-positive SDP bound")

    # Exact piecewise strictly-convex minimization of:
    #   H(t) = t^6 * min(1, t/gamma) * L57 + (1-t)^6 * min(1, (1-t)/beta) * L66
    # Since gamma + beta == 1, the single knot is t_knot = gamma:
    #   Piece 1 on [0, gamma]:  H1(t) = (1/gamma)*L57 * t^7 + L66 * (1-t)^6   (H1'' > 0)
    #   Piece 2 on [gamma, 1]:  H2(t) = L57 * t^6 + (1/beta)*L66 * (1-t)^7    (H2'' > 0)
    def H1(t: Fraction) -> Fraction:
        return (L57_computed / gamma) * (t ** 7) + L66_computed * ((1 - t) ** 6)

    def dH1(t: Fraction) -> Fraction:
        return (7 * L57_computed / gamma) * (t ** 6) - 6 * L66_computed * ((1 - t) ** 5)

    def H2(t: Fraction) -> Fraction:
        return L57_computed * (t ** 6) + (L66_computed / beta) * ((1 - t) ** 7)

    def dH2(t: Fraction) -> Fraction:
        return 6 * L57_computed * (t ** 5) - (7 * L66_computed / beta) * ((1 - t) ** 6)

    def certify_strict_convex_min_lb(
        f, df, lo: Fraction, hi: Fraction, bisections: int = 120
    ) -> tuple[Fraction, Fraction, Fraction]:
        """
        Since f'' > 0 on (lo, hi), df is strictly increasing.
        Find an exact rational certified lower bound on min_{t in [lo, hi]} f(t)
        via exact tangent intersection at a bracketing interval [a, b].
        """
        d_lo = df(lo)
        d_hi = df(hi)
        if d_lo >= 0:
            return f(lo), lo, lo
        if d_hi <= 0:
            return f(hi), hi, hi
        a, b = lo, hi
        for _ in range(bisections):
            mid = (a + b) / 2
            if df(mid) <= 0:
                a = mid
            else:
                b = mid
        da = df(a)
        db = df(b)
        if not (da <= 0 <= db):
            raise RuntimeError("Bracket sign invariant violated")
        # Tangent at a: L_a(t) = f(a) + da*(t - a) <= f(t) for ALL t
        # Tangent at b: L_b(t) = f(b) + db*(t - b) <= f(t) for ALL t
        # Since da <= 0 <= db, min_t max(L_a(t), L_b(t)) is attained at intersection t_int
        if db == da:
            return f(a), a, b
        t_int = (f(a) - da * a - (f(b) - db * b)) / (db - da)
        lb = f(a) + da * (t_int - a)
        lb_check = f(b) + db * (t_int - b)
        if lb != lb_check:
            raise RuntimeError("Tangent intersection algebra mismatch")
        # Also verify f(a) >= lb and f(b) >= lb
        if lb > f(a) or lb > f(b):
            raise RuntimeError("Tangent LB exceeds endpoint values")
        return lb, a, b

    lb1, a1, b1 = certify_strict_convex_min_lb(H1, dH1, Fraction(0), gamma)
    lb2, a2, b2 = certify_strict_convex_min_lb(H2, dH2, gamma, Fraction(1))

    # Also compute exact upper bound on min H(t) to enclose the true 25-digit floor
    ub1 = min(H1(a1), H1(b1))
    ub2 = min(H2(a2), H2(b2))

    F67_lb = min(lb1, lb2)
    F67_ub = min(ub1, ub2)
    C89d_lb = F67_lb / 64
    C89d_ub = F67_ub / 64

    if C89d_lb < claimed_lb:
        raise RuntimeError(f"Certified C_89d LB {C89d_lb} < claimed {claimed_lb}")

    # Compute exact 25-digit decimal floor from both LB and UB
    scale25 = 10 ** 25
    floor25_lb = (C89d_lb.numerator * scale25) // C89d_lb.denominator
    floor25_ub = (C89d_ub.numerator * scale25) // C89d_ub.denominator
    if floor25_lb != floor25_ub:
        raise RuntimeError("25-digit decimal floor enclosure not tight enough")

    return {
        "L57_computed": f"{L57_computed.numerator}/{L57_computed.denominator}",
        "L57_claimed": f"{L57_claimed.numerator}/{L57_claimed.denominator}",
        "L57_min_gi": gi57,
        "L57_total_rank": rank57,
        "L66_computed": f"{L66_computed.numerator}/{L66_computed.denominator}",
        "L66_claimed": f"{L66_claimed.numerator}/{L66_claimed.denominator}",
        "L66_min_gi": gi66,
        "L66_total_rank": rank66,
        "piece1_active": lb1 <= lb2,
        "piece1_lb_div64_floor25": f"0.{(lb1.numerator * scale25) // (lb1.denominator * 64):025d}",
        "piece2_lb_div64_floor25": f"0.{(lb2.numerator * scale25) // (lb2.denominator * 64):025d}",
        "C89d_floor25": f"0.{floor25_lb:025d}",
        "beats_claimed_lb": C89d_lb >= claimed_lb,
    }


def run_negative_controls(
    cert: dict,
    g7: list[tuple[int, list[int], int]],
    cliques: list[dict[str, int]],
    types_list: list[dict],
    prods: list[list[dict[tuple[int, int], int]]],
    claimed_lb: Fraction,
) -> list[dict]:
    results = []

    def expect_reject(name: str, mut_cert: dict, target: Fraction, run_ldlt: bool = False):
        rejected = False
        err = ""
        try:
            verify_cert_dict(mut_cert, g7, cliques, types_list, prods, target, run_ldlt=run_ldlt)
        except Exception as exc:
            rejected = True
            err = str(exc)
        if not rejected:
            raise RuntimeError(f"Negative control {name} was UNEXPECTEDLY ACCEPTED!")
        results.append({"name": name, "rejected": True, "reason": err[:160]})

    # NC1: Inflate claimed C_89d bound slightly above certified value (4.74349785e-9)
    expect_reject("NC1_inflated_C89d_claim", cert, Fraction(474349785, 10**17))

    # NC2: Inflate L57_exact by +1 in numerator
    c2 = copy.deepcopy(cert)
    c2["L57_exact"][0] += 1
    expect_reject("NC2_inflated_L57_claim", c2, claimed_lb)

    # NC3: Inflate L66_exact by +1 in numerator
    c3 = copy.deepcopy(cert)
    c3["L66_exact"][0] += 1
    expect_reject("NC3_inflated_L66_claim", c3, claimed_lb)

    # NC4: Mutate a single integer entry in L57_factors[0] by +500
    c4 = copy.deepcopy(cert)
    c4["L57_factors"][0][0][0] += 500
    expect_reject("NC4_mutated_L57_gram_factor", c4, claimed_lb)

    # NC5: Mutate a single integer entry in L66_factors[0] (single-vertex type active on K_7)
    c5 = copy.deepcopy(cert)
    c5["L66_factors"][0][0][-1] += 50000
    expect_reject("NC5_mutated_L66_gram_factor", c5, claimed_lb)

    # NC6: Corrupt scale_Q != scale_L^2 (breaks Gram normalization)
    c6 = copy.deepcopy(cert)
    c6["scale_Q"] = c6["scale_Q"] // 2
    expect_reject("NC6_corrupted_scale_Q", c6, claimed_lb)

    # NC7: Corrupt asymmetry weights g + b != 1 (g = 22/40, b = 19/40)
    c7 = copy.deepcopy(cert)
    c7["g"] = [22, 40]
    expect_reject("NC7_corrupted_gamma_beta_sum", c7, claimed_lb)

    # NC8: Inject a non-PSD matrix directly into exact_pivoted_ldlt_psd
    bad_Q = [[1, 2], [2, 1]]  # det = -3 < 0
    is_psd, _ = exact_pivoted_ldlt_psd(bad_Q)
    if is_psd:
        raise RuntimeError("NC8_non_psd_matrix was UNEXPECTEDLY ACCEPTED by LDL^T!")
    bad_Q2 = [[0, 1], [1, 0]]  # zero diag with nonzero off-diag
    is_psd2, _ = exact_pivoted_ldlt_psd(bad_Q2)
    if is_psd2:
        raise RuntimeError("NC8b_zero_diag_indefinite was UNEXPECTEDLY ACCEPTED by LDL^T!")
    results.append({
        "name": "NC8_indefinite_matrices_rejected_by_LDLT",
        "rejected": True,
        "reason": "exact_pivoted_ldlt_psd rejected both [[1,2],[2,1]] and [[0,1],[1,0]]",
    })

    return results


def main() -> None:
    t0 = time.perf_counter()
    here = Path(__file__).resolve().parent
    cert_path = here.parent / "teorth_breaker_i" / "c89d_lb_cert.json.gz"
    if not cert_path.is_file():
        raise RuntimeError(f"Certificate not found: {cert_path}")

    print("[C_89d Ref9B] Step 1: Enumerating all 1,044 non-isomorphic 7-vertex graphs...")
    g7 = enumerate_all_g7()
    cliques = [
        {
            "r4": count_cliques(adj, 4, 1),
            "b4": count_cliques(adj, 4, 0),
            "r5": count_cliques(adj, 5, 1),
            "b5": count_cliques(adj, 5, 0),
            "r6": count_cliques(adj, 6, 1),
            "b6": count_cliques(adj, 6, 0),
            "r7": count_cliques(adj, 7, 1),
            "b7": count_cliques(adj, 7, 0),
        }
        for _, adj, _ in g7
    ]
    # Positive control: exact sum of cliques over K_7 and E_7
    r7_cnt = sum(1 for c in cliques if c["r7"] == 1)
    b7_cnt = sum(1 for c in cliques if c["b7"] == 1)
    if r7_cnt != 1 or b7_cnt != 1:
        raise RuntimeError(f"Clique PC failed: r7_cnt={r7_cnt}, b7_cnt={b7_cnt}")

    print("[C_89d Ref9B] Step 2: Building all 39 canonical flag types & exact bases...")
    types_list = build_types_and_flags()

    print("[C_89d Ref9B] Step 3: Computing exact flag product tables + partition-of-unity checks...")
    prods = compute_exact_flag_products(g7, types_list)
    t_prep = time.perf_counter() - t0
    print(f"[C_89d Ref9B] Tables built & partition-of-unity verified in {t_prep:.2f}s.")

    with gzip.open(cert_path, "rt", encoding="utf-8") as f:
        cert = json.load(f)

    claimed_lb = Fraction(59293723, 12500000000000000)
    print("[C_89d Ref9B] Step 4: Certifying all 78 SDP blocks via exact Fraction LDL^T & evaluating all 1,044 graphs...")
    res = verify_cert_dict(cert, g7, cliques, types_list, prods, claimed_lb, run_ldlt=True)
    print("[C_89d Ref9B] Main verification PASSED:")
    print(json.dumps(res, indent=2))

    print("[C_89d Ref9B] Step 5: Running 8 hostile negative controls...")
    nc_res = run_negative_controls(cert, g7, cliques, types_list, prods, claimed_lb)
    elapsed = time.perf_counter() - t0
    summary = {
        "constant": "C_89d",
        "direction": "LB",
        "verdict": "SOUND_VERIFIED",
        "claimed_lb": "59293723/12500000000000000",
        "verification": res,
        "negative_controls_total": len(nc_res),
        "negative_controls_rejected": sum(1 for x in nc_res if x["rejected"]),
        "negative_controls": nc_res,
        "elapsed_s": round(elapsed, 2),
    }
    out_json = here / "c89d_ref9b_result.json"
    out_json.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"[C_89d Ref9B] ALL CHECKS + {len(nc_res)}/{len(nc_res)} NEGATIVE CONTROLS PASSED in {elapsed:.2f}s!")


if __name__ == "__main__":
    main()
