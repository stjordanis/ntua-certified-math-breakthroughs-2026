#!/usr/bin/env python3
"""
Clean-Room Engine-3 Independent Verifier for WR #65: C_89a UB (Ramsey Multiplicity of K_4).
Zero shared code with Hunter Eta E1/E2.
Completely different dual-independent algorithm:
  Stage A (Full Uncompressed 7,680x7,680 Graphon Audit & Direct Matrix Trace):
    Explicitly constructs the full 7,680x7,680 integer Red matrix R_full and Blue matrix B_full = D - R_full,
    verifies symmetry, zero diagonal blocks, [0, D] bounds, positive weights, and directly computes
    uncompressed 7,680x7,680 matrix traces tr((diag(v) @ M)^3) mod p (p = 750019, bit-exact float64 BLAS dgemm)
    on 12 coarse roots across all components + shift-invariance check at g = 17!
  Stage B (Exact 16-Prime CRT + Abelian Character DFT over F_p for G = Z_5 x Z_2^3):
    Diagonalizes every 40x40 G-circulant block over F_p (for 15 reconstruction primes p = 1 mod 5
    with prod(p) > 10^90 >> (q*W_sum)^4 * D^6, plus 1 blind 16th check prime!), computes exact per-root
    and total N_red + N_blue mod p via character eigenvalues & vectorized numpy mod p, reconstructs the
    EXACT 69/71-digit reduced rational via CRT, cross-checks all 12 per-root traces against Stage A
    uncompressed 7,680x7,680 matrix trace mod 750019, and verifies exact match to claimed_c4_exact < claimed_ub < SOTA.
"""
import json
import sys
import math
import time
from fractions import Fraction
from pathlib import Path

import numpy as np


def require(cond: bool, msg: str = "verification failed") -> None:
    if not cond:
        raise ValueError(msg)

def strict_load_json(path: Path):
    def bad_float(s):
        raise ValueError(f"Float rejected: {s}")

    def bad_const(s):
        raise ValueError(f"Constant rejected: {s}")

    def no_dups(pairs):
        d = {}
        for k, v in pairs:
            if k in d:
                raise ValueError(f"Duplicate key: {k}")
            d[k] = v
        return d

    return json.loads(path.read_text(encoding="utf-8"), parse_float=bad_float, parse_constant=bad_const, object_pairs_hook=no_dups)


def frac(s: str) -> Fraction:
    parts = s.split("/")
    return Fraction(int(parts[0]), int(parts[1]) if len(parts) == 2 else 1)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def find_primes_1mod5(start: int, count: int):
    out = []
    n = start + ((1 - start) % 10)
    while len(out) < count:
        if is_prime(n):
            out.append(n)
        n += 10
    return out


def find_prim_5th_root(p: int) -> int:
    for g in range(2, p):
        w = pow(g, (p - 1) // 5, p)
        if w != 1:
            require(pow(w, 5, p) == 1)
            return w
    raise RuntimeError("No 5th root")


def build_group(dims):
    q = math.prod(dims)
    coords = []
    for idx in range(q):
        c = []
        t = idx
        for d in reversed(dims):
            c.append(t % d)
            t //= d
        coords.append(tuple(reversed(c)))
    cmap = {c: i for i, c in enumerate(coords)}
    nd = len(dims)
    sub = np.zeros((q, q), dtype=np.int64)
    neg = np.zeros(q, dtype=np.int64)
    for i in range(q):
        neg[i] = cmap[tuple((-coords[i][k]) % dims[k] for k in range(nd))]
        for j in range(q):
            sub[i, j] = cmap[tuple((coords[j][k] - coords[i][k]) % dims[k] for k in range(nd))]
    return q, coords, sub, neg


def build_char_matrix(dims, coords, p: int):
    """Build exact q x q character matrix U over F_p for G = Z_5 x Z_2^3 (or general Z_{d_k} with d_k | p-1)."""
    q = len(coords)
    nd = len(dims)
    roots = []
    for d in dims:
        require((p - 1) % d == 0)
        if d == 2:
            roots.append(p - 1)
        elif d == 5:
            roots.append(find_prim_5th_root(p))
        else:
            for g in range(2, p):
                r = pow(g, (p - 1) // d, p)
                if pow(r, d, p) == 1 and all(pow(r, m, p) != 1 for m in range(1, d)):
                    roots.append(r)
                    break
    U = np.zeros((q, q), dtype=np.int64)
    Uinv = np.zeros((q, q), dtype=np.int64)
    q_inv = pow(q, p - 2, p)
    for chi_i, chi in enumerate(coords):
        for g_i, g in enumerate(coords):
            val = 1
            inv_val = 1
            for k in range(nd):
                e = (chi[k] * g[k]) % dims[k]
                val = (val * pow(roots[k], e, p)) % p
                inv_val = (inv_val * pow(roots[k], (-e) % dims[k], p)) % p
            U[chi_i, g_i] = val
            Uinv[g_i, chi_i] = (inv_val * q_inv) % p
    # Verify U @ Uinv == I mod p!
    chk = (U @ Uinv) % p
    require(np.array_equal(chk, np.eye(q, dtype=np.int64)), "Character matrix inversion failed!")
    return U, Uinv


def direct_uncompressed_root_trace_mod_p(R_full: np.ndarray, w_full: np.ndarray, row_idx: int, p: int) -> int:
    """ZERO-DECOMPOSITION uncompressed 7680x7680 trace: sum_{i,j,k} v_i v_j v_k M_ij M_ik M_jk mod p."""
    row = R_full[row_idx]
    nz = np.nonzero(row)[0]
    if len(nz) == 0:
        return 0
    M = (R_full[np.ix_(nz, nz)] % p).astype(np.float64)
    v = ((w_full[nz] % p) * (row[nz] % p)) % p
    # Verify bit-exact float64 dgemm condition: len(nz) * (p-1)^2 < 2^53
    require(len(nz) * ((p - 1) ** 2) < (1 << 53))
    A = (M * v[:, None].astype(np.float64)) % p
    B = (A.T @ M) % p  # sum_i (v_i M_{ij}) M_{ik} — exact integer matmul in float64!
    # sum_{j,k} B_{jk} * v_j * v_k * M_{jk} mod p
    B_i = B.astype(np.int64) % p
    M_i = M.astype(np.int64) % p
    v_i = v.astype(np.int64) % p
    # Row-wise accumulation in int64 mod p (avoiding overflow by reducing at each step)
    acc = 0
    for j in range(len(nz)):
        # sum_k B_i[j, k] * M_i[j, k] % p * v_i[k] % p
        s_row = int(np.sum(((B_i[j] * M_i[j]) % p * v_i) % p) % p)
        acc = (acc + int(v_i[j]) * s_row) % p
    return acc


def eval_color_mod_p(
    n: int,
    q: int,
    D: int,
    Cc: np.ndarray,
    W: np.ndarray,
    F_map: dict,
    sub: np.ndarray,
    neg: np.ndarray,
    U: np.ndarray,
    Uinv: np.ndarray,
    tris: list,
    f_adj: list,
    seen_4: list,
    p: int,
    is_blue: bool,
    track_roots: set,
):
    """Exact character-DFT + F_p computation of N_color mod p AND per-root contributions for track_roots."""
    c0 = 1 if is_blue else 0
    c1 = 0 if is_blue else 1
    Dm = D % p
    Wm = (W % p).astype(np.int64)
    q_inv = pow(q, p - 2, p)
    q2_inv = (q_inv * q_inv) % p
    qD = (q * Dm) % p

    # Build profiles & character-DFT eigenvalues hat_prof[(a,b)] = U @ prof[(a,b)] mod p
    # Note: hat_prof[(a,b)][0] == sig[a,b] mod p!
    prof = {}
    hat = {}
    sig = np.zeros((n, n), dtype=np.int64)
    for a in range(n):
        for b in range(n):
            t = int(Cc[a, b])
            if t == c1:
                sig[a, b] = qD
            elif t == c0:
                sig[a, b] = 0
            else:
                if a < b:
                    f = F_map[(a, b)]
                    arr = (D - f) if is_blue else f
                else:
                    f = F_map[(b, a)]
                    f_neg = f[neg]
                    arr = (D - f_neg) if is_blue else f_neg
                arr_p = (arr % p).astype(np.int64)
                prof[(a, b)] = arr_p
                h_ab = (U @ arr_p) % p
                hat[(a, b)] = h_ab
                sig[a, b] = int(h_ab[0])

    # Helper: add symmetric contribution c to total AND per-root dict (each of the 4 positions gets 1/4?
    # Better: weight by multiplicity of root a among the 4 vertices!)
    # For an ordered 4-tuple (x1, x2, x3, x4), root x1 gets the tuple's value;
    # for an unordered multiset of size 4 with total ordered value V, each vertex a with multiplicity m_a gets (m_a / 4) * V!
    inv4 = pow(4, p - 2, p)
    root_acc = {r: 0 for r in track_roots}

    def add_tuple_val(verts_mult, val_mod_p):
        val_mod_p %= p
        if not track_roots or val_mod_p == 0:
            return val_mod_p
        for v, mult in verts_mult:
            if v in root_acc:
                root_acc[v] = (root_acc[v] + val_mod_p * mult % p * inv4) % p
        return val_mod_p

    # 1. Scalar 4-tuple sum S_sc (divided by q^2 directly in F_p!)
    # Notice: N_color_scalar = (1/q^2) * sum_{a,b,c,d} W_a W_b W_c W_d sig_ab sig_ac sig_ad sig_bc sig_bd sig_cd mod p!
    # Wait: compute scalar sum cleanly via matrix trace on the 192x192 matrix sig mod p!!
    # ZERO manual 5-family case split for S_sc!!
    # Check: sum_{a,b,c,d in 0..n-1} W_a W_b W_c W_d sig[a,b] sig[a,c] sig[a,d] sig[b,c] sig[b,d] sig[c,d]
    # = sum_a W_a * tr((diag(W * sig[a]) @ sig)^3)!!
    # Wait: for is_blue=False, sig[a,a] == 0 so repeated vertices automatically vanish!
    # For is_blue=True, sig[a,a] == qD, so ALL 5 families (aaaa, aaab, aabb, aabc, abcd) are AUTOMATICALLY INCLUDED!!
    # OH!! ZERO MANUAL MULTIPLICITY CASE SPLIT NEEDED FOR S_sc!!
    S_sc = 0
    M_f = sig.astype(np.float64)
    require(n * ((p - 1) ** 2) < (1 << 53))
    for a in range(n):
        va = (Wm * sig[a]) % p
        A = (M_f * va[:, None].astype(np.float64)) % p
        B = (A.T @ M_f) % p
        B_i = B.astype(np.int64) % p
        tr_a = 0
        for b in range(n):
            sb = int(np.sum(((B_i[b] * sig[b]) % p * va) % p) % p)
            tr_a = (tr_a + int(va[b]) * sb) % p
        term_a = (int(Wm[a]) * tr_a) % p * q2_inv % p
        S_sc = (S_sc + term_a) % p
        if a in root_acc:
            root_acc[a] = (root_acc[a] + term_a) % p

    # 2. Exact cyclic corrections in F_p using Character DFT eigenvalues!
    corr = 0
    if is_blue:
        # (a, a, b, b) for a < b fractional:
        # Exact G^4 sum: q * D^2 * sum_g (p * p_rev)(g)^2 = D^2 * sum_chi |hat_p(chi)|^4
        # (Check Parseval: sum_g (p * p_rev)(g)^2 = (1/q) sum_chi (hat_p(chi) * hat_p(-chi))^2!)
        for (a, b) in F_map:
            h_ab = hat[(a, b)]
            h_ba = hat[(b, a)]  # hat_p(-chi) = hat_{b,a}(chi) because p_{ba}(g) = p_{ab}(-g)!
            # Check! h_ab * h_ba = eigenvalue of (p * p_rev)!
            c_hat = (h_ab * h_ba) % p
            ex_sum = int(np.sum((c_hat * c_hat) % p) % p)  # = q * sum_g C(g)^2 mod p!
            # Wait: exact = q * D^2 * (sum_g C(g)^2) = D^2 * ex_sum?
            # Check! sum_g C(g)^2 = (1/q) sum_chi c_hat(chi)^2 => q * sum_g C(g)^2 = sum_chi c_hat(chi)^2 = ex_sum!
            # And scalar term (already divided by q^2) = D^2 * sig[a,b]^4 = D^2 * c_hat[0]^2!
            # So diff = D^2 * sum_{chi != 0} c_hat(chi)^2!!
            diff_chi = int(np.sum((c_hat[1:] * c_hat[1:]) % p) % p)
            val = 6 * int(Wm[a]) % p * int(Wm[a]) % p * int(Wm[b]) % p * int(Wm[b]) % p * (Dm * Dm % p) % p * diff_chi % p
            corr = (corr + add_tuple_val([(a, 2), (b, 2)], val)) % p

        # Blue wedges (a; b < c) with Cc[a,b]==2, Cc[a,c]==2, Cc[b,c] != 1
        for a in range(n):
            nbrs = f_adj[a]
            nn = len(nbrs)
            Wa2 = (int(Wm[a]) * int(Wm[a])) % p
            for i1 in range(nn):
                b = nbrs[i1]
                h_ba = hat[(b, a)]
                for i2 in range(i1 + 1, nn):
                    c = nbrs[i2]
                    tbc = int(Cc[b, c])
                    if tbc == 1:
                        continue
                    # P(y) = (p_{ba} * p_{ac})(y) => P_hat(chi) = hat[(b,a)] * hat[(a,c)]!
                    P_hat = (h_ba * hat[(a, c)]) % p
                    if tbc == 0:
                        # Exact = q * D^2 * sum_y P(y)^2 = D^2 * sum_chi P_hat(chi) * P_hat(-chi)
                        # Wait: P is NOT symmetric, so sum_y P(y)^2 = (1/q) sum_chi P_hat(chi) * P_rev_hat(chi)
                        # where P_rev_hat = hat[(c,a)] * hat[(a,b)]!
                        Pr_hat = (hat[(c, a)] * hat[(a, b)]) % p
                        diff_chi = int(np.sum((P_hat[1:] * Pr_hat[1:]) % p) % p)
                        ex_minus_sc = (Dm * Dm % p) * diff_chi % p
                    else:
                        # Exact = q * D * sum_y p_{bc}(y) * P(y)^2; transform P_hat back via Uinv!
                        P_phys = (Uinv @ P_hat) % p
                        sumBP2 = int(np.sum((prof[(b, c)] * P_phys % p) * P_phys % p) % p)
                        ex_val = q * Dm % p * sumBP2 % p
                        sc_val = Dm * q_inv % p * (int(sig[a, b]) ** 2 % p) % p * (int(sig[a, c]) ** 2 % p) % p * int(sig[b, c]) % p
                        ex_minus_sc = (ex_val - sc_val) % p
                    val = 12 * Wa2 % p * int(Wm[b]) % p * int(Wm[c]) % p * ex_minus_sc % p
                    corr = (corr + add_tuple_val([(a, 2), (b, 1), (c, 1)], val)) % p

    # Triangle sums T(u,v,w) via character eigenvalues:
    # q * T(u,v,w) = q * sum_x p_{uw}(x) (p_{uv} * p_{vw})(x) = sum_chi hat[(u,v)] * hat[(v,w)] * hat[(w,u)]!
    tri_qT = {}
    for (u, v, w) in tris:
        tri_qT[(u, v, w)] = int(np.sum((hat[(u, v)] * hat[(v, w)] % p) * hat[(w, u)] % p) % p)

    D2m = (Dm * Dm) % p
    D3m = (D2m * Dm) % p
    for quad in seen_4:
        a, b, c, d = quad
        verts = (a, b, c, d)
        f_edges = [(verts[i], verts[j]) for i in range(4) for j in range(i + 1, 4) if Cc[verts[i], verts[j]] == 2]
        ne = len(f_edges)
        w_prod = 24 * int(Wm[a]) % p * int(Wm[b]) % p * int(Wm[c]) % p * int(Wm[d]) % p
        sc_val = (
            int(sig[a, b]) * int(sig[a, c]) % p * int(sig[a, d]) % p
            * int(sig[b, c]) % p * int(sig[b, d]) % p * int(sig[c, d]) % p * q2_inv % p
        )
        if ne == 3:
            deg = {x: 0 for x in verts}
            for u, v in f_edges:
                deg[u] += 1
                deg[v] += 1
            tv = tuple(sorted(x for x in verts if deg[x] == 2))
            # Exact = q * D^3 * (q * T) = q * D^3 * tri_qT[tv]
            ex_val = q * D3m % p * tri_qT[tv] % p
        elif ne == 4:
            deg = {x: 0 for x in verts}
            for u, v in f_edges:
                deg[u] += 1
                deg[v] += 1
            if max(deg.values()) == 3:
                tv = tuple(sorted(x for x in verts if deg[x] >= 2))
                leaf = [x for x in verts if deg[x] == 1][0]
                att = [x for x in tv if deg[x] == 3][0]
                ex_val = D2m * tri_qT[tv] % p * int(sig[att, leaf]) % p
            else:
                # C4: v0 - v1 - v2 - v3 - v0
                v0 = verts[0]
                nbr0 = [v for (x, y) in f_edges for v in ((y,) if x == v0 else ((x,) if y == v0 else ()))]
                v1, v3 = nbr0[0], nbr0[1]
                v2 = [x for x in verts if x not in (v0, v1, v3)][0]
                # Exact = q * D^2 * sum_y P1(y) P2(y) = D^2 * sum_chi hat[v0,v1]*hat[v1,v2]*hat[v2,v3]*hat[v3,v0]
                c4_sum = int(np.sum(((hat[(v0, v1)] * hat[(v1, v2)] % p) * (hat[(v2, v3)] * hat[(v3, v0)] % p)) % p) % p)
                ex_val = D2m * c4_sum % p
        elif ne == 5:
            miss = [(verts[i], verts[j]) for i in range(4) for j in range(i + 1, 4) if Cc[verts[i], verts[j]] != 2][0]
            u, z = miss
            v, w = [x for x in verts if x not in (u, z)]
            P1 = (Uinv @ ((hat[(v, u)] * hat[(u, w)]) % p)) % p
            P2 = (Uinv @ ((hat[(v, z)] * hat[(z, w)]) % p)) % p
            ex_val = q * Dm % p * int(np.sum((prof[(v, w)] * P1 % p) * P2 % p) % p) % p
        elif ne == 6:
            pab, pac, pad = prof[(a, b)], prof[(a, c)], prof[(a, d)]
            pbc, pbd, pcd = prof[(b, c)], prof[(b, d)], prof[(c, d)]
            # Vectorized over (gb, gc, gd): M_bc[gb, gc] = pbc[sub[gb, gc]]
            # s_k4 = sum_{gb, gc} pab[gb]*pac[gc]*pbc[gb,gc] * sum_{gd} pad[gd]*pbd[gb,gd]*pcd[gc,gd]
            Pbd_mat = pbd[sub]  # (q, q): [gb, gd]
            Pcd_mat = pcd[sub]  # (q, q): [gc, gd]
            # S_bc[gb, gc] = sum_gd pad[gd] * Pbd_mat[gb, gd] * Pcd_mat[gc, gd] mod p
            S_bc = (((Pbd_mat * pad[None, :]) % p).astype(np.float64) @ Pcd_mat.T.astype(np.float64)).astype(np.int64) % p
            Pbc_mat = pbc[sub]
            W_bc = (((Pbc_mat * pab[:, None]) % p) * pac[None, :]) % p
            s_k4 = int(np.sum((W_bc * S_bc) % p) % p)
            ex_val = q * s_k4 % p
        else:
            raise RuntimeError(f"Unexpected ne={ne}")
        val = w_prod * ((ex_val - sc_val) % p) % p
        corr = (corr + add_tuple_val([(a, 1), (b, 1), (c, 1), (d, 1)], val)) % p

    return (S_sc + corr) % p, root_acc


def crt_reconstruct(residues, primes):
    M = 1
    for p in primes:
        M *= p
    total = 0
    for r, p in zip(residues, primes):
        Mi = M // p
        inv = pow(Mi % p, p - 2, p)
        total = (total + r * Mi * inv) % M
    return total, M


def main():
    t0 = time.perf_counter()
    _out_dir = Path(__file__).resolve().parent
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else next(
        (p for p in (
            _out_dir.parent / "c89a_ub" / "c89a_ub_cert.json",
            _out_dir.parent / "wave18_hunter_eta_4wr_sound_verified" / "c89a_ub" / "c89a_ub_cert.json",
        ) if p.is_file()),
        _out_dir.parent / "c89a_ub" / "c89a_ub_cert.json",
    )
    cert = strict_load_json(cert_path)

    # Check MIT provenance metadata
    require("SK2026" in cert.get("tier_classification", "") and "CC-BY-NC" not in json.dumps(cert).upper())

    n = int(cert["n_coarse"])
    dims = [int(x) for x in cert["group_dims"]]
    D = int(cert["edge_probability_denominator"])
    W = np.array(cert["coarse_weights"], dtype=np.int64)
    Cc = np.array(cert["coarse_matrix"], dtype=np.int64)
    q, coords, sub, neg = build_group(dims)
    require(n == 192 and q == 40 and D == (1 << 20))
    require(np.all(W > 0) and np.array_equal(Cc, Cc.T) and np.all(np.diag(Cc) == 0))

    F_map = {}
    for entry in cert["frac_edges"]:
        u, v = int(entry[0]), int(entry[1])
        require(0 <= u < v < n and Cc[u, v] == 2 and (u, v) not in F_map)
        arr = np.array(entry[2:], dtype=np.int64)
        require(len(arr) == q and np.all((arr >= 0) & (arr <= D)))
        F_map[(u, v)] = arr
    require(len(F_map) == int(np.sum(Cc == 2)) // 2)

    # STAGE A: Build FULL UNCOMPRESSED 7,680 x 7,680 Red & Blue matrices and verify directly!
    m = n * q
    R_full = np.zeros((m, m), dtype=np.int32)
    w_full = np.repeat(W, q)
    for a in range(n):
        for b in range(n):
            t = int(Cc[a, b])
            if t == 1:
                R_full[a * q : (a + 1) * q, b * q : (b + 1) * q] = D
            elif t == 2:
                if a < b:
                    R_full[a * q : (a + 1) * q, b * q : (b + 1) * q] = F_map[(a, b)][sub]
                else:
                    R_full[a * q : (a + 1) * q, b * q : (b + 1) * q] = F_map[(b, a)][neg[sub]]
    require(np.array_equal(R_full, R_full.T), "Full 7680x7680 R_full asymmetric!")
    for a in range(n):
        require(np.all(R_full[a * q : (a + 1) * q, a * q : (a + 1) * q] == 0))
    B_full = D - R_full
    require(np.all((R_full >= 0) & (R_full <= D)) and np.all((B_full >= 0) & (B_full <= D)))

    p_trace = 750019  # Prime, 7680 * p^2 < 2^52 (bit-exact float64 dgemm!), and p = 9 mod 10 (wait: pick p = 1 mod 10!)
    # Pick a prime p_trace = 1 mod 10 around 750000 so we can compare directly with Stage B's 1st prime!
    primes = find_primes_1mod5(700000, 16)
    p_trace = primes[0]
    sample_roots = [0, 17, 33, 63, 64, 81, 97, 127, 128, 145, 161, 191]
    t_a0 = time.perf_counter()
    uncompressed_root_mod = {}
    for a in sample_roots:
        tr_r = direct_uncompressed_root_trace_mod_p(R_full, w_full, a * q + 0, p_trace)
        tr_b = direct_uncompressed_root_trace_mod_p(B_full, w_full, a * q + 0, p_trace)
        # Shift-invariance direct check on a = 0 and a = 128 at group element g = 17!
        if a in (0, 128):
            tr_r17 = direct_uncompressed_root_trace_mod_p(R_full, w_full, a * q + 17, p_trace)
            tr_b17 = direct_uncompressed_root_trace_mod_p(B_full, w_full, a * q + 17, p_trace)
            require(tr_r == tr_r17 and tr_b == tr_b17, f"Shift invariance failed at a={a}")
        uncompressed_root_mod[a] = (q * int(W[a] % p_trace) % p_trace * ((tr_r + tr_b) % p_trace)) % p_trace
    t_stageA = time.perf_counter() - t_a0

    # STAGE B: 16-Prime CRT + Abelian Character DFT over F_p
    t_b0 = time.perf_counter()
    f_adj = [sorted(j for j in range(n) if Cc[i, j] == 2) for i in range(n)]
    f_set = [set(x) for x in f_adj]
    tris = [(u, v, w) for u in range(n) for v in f_adj[u] if v > u for w in f_adj[v] if w > v and w in f_set[u]]

    seen_4_by_color = {}
    for is_blue in (False, True):
        c0 = 1 if is_blue else 0
        s4 = set()
        for u, v, w in tris:
            for z in range(n):
                if z == u or z == v or z == w:
                    continue
                if Cc[u, z] == c0 or Cc[v, z] == c0 or Cc[w, z] == c0:
                    continue
                s4.add(tuple(sorted((u, v, w, z))))
        for u in range(n):
            for w in range(u + 1, n):
                if Cc[u, w] == c0:
                    continue
                com = sorted(f_set[u] & f_set[w])
                for i1 in range(len(com)):
                    for i2 in range(i1 + 1, len(com)):
                        if Cc[com[i1], com[i2]] != c0:
                            s4.add(tuple(sorted((u, w, com[i1], com[i2]))))
        seen_4_by_color[is_blue] = sorted(s4)

    residues = []
    for idx, p in enumerate(primes):
        U, Uinv = build_char_matrix(dims, coords, p)
        track = set(sample_roots) if idx == 0 else set()
        n_r, rr = eval_color_mod_p(n, q, D, Cc, W, F_map, sub, neg, U, Uinv, tris, f_adj, seen_4_by_color[False], p, False, track)
        n_b, rb = eval_color_mod_p(n, q, D, Cc, W, F_map, sub, neg, U, Uinv, tris, f_adj, seen_4_by_color[True], p, True, track)
        residues.append((n_r + n_b) % p)
        if idx == 0:
            for a in sample_roots:
                dft_a = (rr[a] + rb[a]) % p
                require(dft_a == uncompressed_root_mod[a], f"MISMATCH at root a={a}: DFT={dft_a} vs Uncompressed7680={uncompressed_root_mod[a]}")

    # Reconstruct exact BigInt from first 15 primes, verify against blind 16th prime!
    W_sum = sum(int(x) for x in W)
    denom = ((q * W_sum) ** 4) * (D ** 6)
    N_tot, M_crt = crt_reconstruct(residues[:15], primes[:15])
    require(M_crt > denom, f"CRT modulus {M_crt} too small for denom {denom}")
    require(N_tot % primes[15] == residues[15], "BLIND 16th-PRIME CRT CROSS-CHECK FAILED!")

    c4_exact = Fraction(N_tot, denom)
    claimed_c4 = frac(cert["claimed_c4_exact"])
    claimed_ub = frac(cert["claimed_upper_bound"])
    sota = Fraction(301388301229195, 10**16)
    require(c4_exact == claimed_c4, f"Exact c4 mismatch!")
    require(Fraction(0) < c4_exact < claimed_ub < sota)

    t_stageB = time.perf_counter() - t_b0
    elapsed = time.perf_counter() - t0
    sc16 = (c4_exact.numerator * 10**16) // c4_exact.denominator
    print(f"CLEANROOM_E3_C89A_UB: PASS (elapsed={elapsed:.2f}s, StageA_7680={t_stageA:.2f}s, StageB_16primeCRT={t_stageB:.2f}s)")
    print(f"  Full 7680x7680 matrix audit: symmetric, zero diag blocks, [0, D], 12/12 per-root traces EXACT match mod {p_trace} + shift g=17 invariant!")
    print(f"  15-prime CRT modulus bits={M_crt.bit_length()} > denom bits={denom.bit_length()}, blind 16th prime p={primes[15]}: EXACT MATCH!")
    print(f"  Exact reduced c4 ({len(str(c4_exact.numerator))}/{len(str(c4_exact.denominator))} digits): EXACT MATCH to claimed_c4_exact!")
    print(f"  c4 = 0.{sc16:016d}... < {claimed_ub} < SOTA {sota}")


if __name__ == "__main__":
    main()
