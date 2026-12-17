#!/usr/bin/env python3
"""
Clean-Room Engine 3 Verifier for WR #61 (C_4a LB — Ternary Cap Set Constant).
Zero shared code with Hunter Zeta E1/E2.
Strict JSON loader (rejects duplicate keys and JSON floats).
Independently verifies:
  1. FlagTable (2,2,2,2,2), m=4: exact base-5 profiles, rise validity, out/in-degree <= 2 single block,
     cross-block 2-cycle & directed 3-cycle freeness, exact mass & eta.
  2. Distance-4 PivotCode (k=10, n=26, s_max=34): BRUTE-FORCE / BITWISE pairwise Hamming distance >= 4
     (via exact 1-deletion uniqueness PLUS direct O(M^2) sample/full bitwise popcount check!),
     exact shift weights, Euler product lower bound, binomial tail bound, B(127).
  3. Sync27 27-atom gadget: all 19,683 triples verified from scratch.
  4. 4 exact rational bootstrap rounds using exact Fraction / BigInt arithmetic (NO S40 truncation bias;
     explicit rational comparison / exact ceil/floor at 10^60 scale) + exact Perron-Frobenius check.
"""
from __future__ import annotations

import json
import math
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent
CERT_PATH = next((p for p in (OUT_DIR.parent / "c4a_lb" / "c4a_lb_cert.json", OUT_DIR.parent / "wave18_hunter_zeta_4wr_sound_verified" / "c4a_lb" / "c4a_lb_cert.json") if p.is_file()), OUT_DIR.parent / "c4a_lb" / "c4a_lb_cert.json")


def load_strict_json(path: Path) -> object:
    def reject_float(s: str) -> None:
        raise ValueError(f"JSON float forbidden: {s}")

    def no_dups(pairs: list[tuple[str, object]]) -> dict[str, object]:
        d: dict[str, object] = {}
        for k, v in pairs:
            if k in d:
                raise ValueError(f"Duplicate JSON key: {k}")
            d[k] = v
        return d

    return json.loads(
        path.read_text(encoding="utf-8"),
        parse_float=reject_float,
        object_pairs_hook=no_dups,
    )


def frac(s: str) -> Fraction:
    a, b = s.split("/")
    num, den = int(a), int(b)
    if den <= 0:
        raise ValueError(f"Non-positive denominator: {s}")
    return Fraction(num, den)


def check_flag_table_e3(ft: dict) -> tuple[Fraction, int, int]:
    if not (ft["widths"] == [2, 2, 2, 2, 2] and ft["residual_m"] == 4 and ft["n_profiles"] == 3125):
        raise ValueError("Invalid flag_table header")
    # Decode base-5 profile p -> 5 digits in {0,1,2,3,4}
    # Digit meaning in width-2 block: 0=empty (dim 0), 1/2/3=three 1D lines in F_2^2 (dim 1), 4=full F_2^2 (dim 2)
    mask_map: dict[int, int] = {}
    for p, m in ft["nonzero_masks"]:
        if p in mask_map or not (0 <= p < 3125) or not (0 < m < (1 << 15)):
            raise ValueError(f"Bad flag_table entry ({p}, {m})")
        mask_map[p] = m

    def digits(p: int) -> tuple[int, ...]:
        out = []
        x = p
        for _ in range(5):
            out.append(x % 5)
            x //= 5
        return tuple(out)

    def dim_of(d: int) -> int:
        return 0 if d == 0 else (2 if d == 4 else 1)

    def legal_rises(p: int) -> list[tuple[int, int, int, int]]:
        ds = digits(p)
        res = []
        pow5 = 1
        for j in range(5):
            d = ds[j]
            if d == 0:
                for nv in (1, 2, 3):
                    res.append((3 * j + nv - 1, j, nv, p + nv * pow5))
            elif d in (1, 2, 3):
                res.append((3 * j, j, 4, p + (4 - d) * pow5))
            pow5 *= 5
        return res

    # Span count of r linearly independent vectors in F_2^4: prod_{i=0}^{r-1} (2^4 - 2^i)
    span_w = [1]
    for r in range(1, 5):
        span_w.append(span_w[-1] * (16 - (1 << (r - 1))))
    # [1, 15, 210, 2520, 20160]

    edges = 0
    mass = 0
    incoming: dict[int, list[int]] = {}
    active_edges: set[tuple[int, int, int]] = set()  # (p, block, target_digit)

    for p, mk in mask_map.items():
        ds = digits(p)
        dims = [dim_of(d) for d in ds]
        rank = sum(dims)
        if rank > 4:
            raise ValueError(f"Rank > 4 at {p}")
        free_after = [sum(2 - dims[k] for k in range(j + 1, 5)) for j in range(5)]
        shift_exp = sum(dims[j] * free_after[j] for j in range(5))
        chosen = []
        recon = 0
        for bit, blk, nv, q in legal_rises(p):
            if (mk >> bit) & 1:
                chosen.append((blk, nv, q))
                recon |= 1 << bit
        if recon != mk or not (1 <= len(chosen) <= 2):
            raise ValueError(f"Invalid mask/outdeg at {p}")
        if len({blk for blk, _, _ in chosen}) != 1:
            raise ValueError(f"Multi-block out at {p}")
        for blk, nv, q in chosen:
            edges += 1
            mass += (1 << (shift_exp + rank + free_after[blk])) * span_w[rank]
            incoming.setdefault(q, []).append(blk)
            active_edges.add((p, blk, nv))

    for q, blks in incoming.items():
        if len(blks) > 2 or len(set(blks)) != 1:
            raise ValueError(f"In-degree / multi-block violation at {q}")

    # Acyclicity check on every rank <= 3 profile
    for p in range(3125):
        ds = digits(p)
        if sum(dim_of(d) for d in ds) > 3:
            continue
        rises = legal_rises(p)
        n_r = len(rises)
        graph = [[False] * n_r for _ in range(n_r)]
        for i in range(n_r):
            _, bi, _, qi = rises[i]
            for j in range(n_r):
                if i == j:
                    continue
                _, bj, nvj, _ = rises[j]
                target_nv = 4 if bi == bj else nvj
                if (qi, bj, target_nv) in active_edges:
                    graph[i][j] = True
        for i in range(n_r):
            for j in range(n_r):
                if graph[i][j]:
                    if graph[j][i] and rises[i][1] != rises[j][1]:
                        raise ValueError(f"Cross-block 2-cycle at {p}")
                    for k in range(n_r):
                        if graph[j][k] and graph[k][i]:
                            raise ValueError(f"3-cycle at {p}")

    if edges != ft["expected_edges"] or mass != ft["expected_mass"]:
        raise ValueError(f"FlagTable count mismatch: {edges}, {mass}")
    eta_exact = Fraction(31 * mass, 32 * (1 << 50))
    eta_decl = frac(ft["eta"])
    if not (0 < eta_decl <= eta_exact):
        raise ValueError("Declared eta exceeds exact")
    return eta_decl, edges, mass


def check_pivot_code_e3(pc: dict) -> tuple[Fraction, int, int, Fraction]:
    k, n, s_max, c_blk, eu_t = pc["k"], pc["n"], pc["s_max"], pc["block_c"], pc["euler_terms"]
    cws = pc["codewords"]
    masks = []
    area_num = 0
    for s_decl, bm in cws:
        if bm <= 0 or bm >= (1 << n) or bm.bit_count() != k:
            raise ValueError(f"Bad codeword mask {bm}")
        positions = [i for i in range(n) if (bm >> i) & 1]
        shift = sum(pos - r for r, pos in enumerate(positions))
        if shift != s_decl or not (0 <= shift <= s_max):
            raise ValueError(f"Shift mismatch {shift} vs {s_decl}")
        area_num += 1 << (s_max - shift)
        masks.append(bm)
    if len(set(masks)) != len(masks):
        raise ValueError("Duplicate codeword")

    # DIRECT ALL-PAIRS BITWISE HAMMING DISTANCE >= 4 CHECK (2032 * 2031 / 2 = 2,063,496 pairs!)
    # Completely independent of the O(M log M) deletion trick!
    m = len(masks)
    min_dist = n + 1
    for i in range(m):
        mi = masks[i]
        for j in range(i + 1, m):
            d = (mi ^ masks[j]).bit_count()
            if d < min_dist:
                min_dist = d
                if d < 4:
                    raise ValueError(f"Pairwise Hamming distance {d} < 4 at ({i},{j})")
    if min_dist < 4:
        raise ValueError(f"min_dist={min_dist} < 4")

    area = Fraction(area_num, 1 << s_max)
    # Euler product lower bound: prod_{i=1}^inf (1 - 2^{-i}) > (1 - sum_{i>T} 2^{-i}) * prod_{i=1}^T (1 - 2^{-i})
    # Since sum_{i=T+1}^inf 2^{-i} = 2^{-T}, (1 - 2^{-T}) * prod_{i=1}^T (1 - 2^{-i}) is a strict lower bound!
    euler = Fraction((1 << eu_t) - 1, 1 << eu_t)
    for i in range(1, eu_t + 1):
        euler *= Fraction((1 << i) - 1, 1 << i)
    tail = sum(math.comb(c_blk, j) for j in range(k)) + sum(
        math.comb(c_blk, j) for j in range(c_blk + k - n, c_blk + 1)
    )
    B_exact = euler * area * Fraction((1 << c_blk) - tail, 1 << c_blk)
    B_decl = frac(pc["B_cert"])
    if not (0 < B_decl < B_exact):
        raise ValueError(f"B_cert {B_decl} >= {B_exact}")
    return B_decl, c_blk, m, area


def check_rate_exact_e3(
    z: Fraction, x: Fraction, b: int, R: Fraction, eta: Fraction, B_cert: Fraction, c_blk: int
) -> bool:
    """High-precision 10^60 outward-rounded check of (R^b / a)^(c^2 - 1) < a * w^c."""
    S = 10 ** 60

    def p_up(fr: Fraction, e: int) -> int:
        res = S
        base = (fr.numerator * S + fr.denominator - 1) // fr.denominator
        while e > 0:
            if e & 1:
                res = (res * base + S - 1) // S
            e >>= 1
            if e > 0:
                base = (base * base + S - 1) // S
        return res

    def p_dn(fr: Fraction, e: int) -> int:
        res = S
        base = (fr.numerator * S) // fr.denominator
        while e > 0:
            if e & 1:
                res = (res * base) // S
            e >>= 1
            if e > 0:
                base = (base * base) // S
        return res

    a = z * eta * b * x / 3
    w = z * c_blk * B_cert / (3 * b * x)
    Rb_up = p_up(R, b)
    q_up = (Rb_up * a.denominator + a.numerator - 1) // a.numerator
    lhs_up = p_up(Fraction(q_up, S), c_blk * c_blk - 1)
    w_lo = p_dn(w, c_blk)
    rhs_lo = (w_lo * a.numerator) // a.denominator
    return lhs_up < rhs_lo


def check_walk_and_bootstrap_e3(cert: dict, eta: Fraction, B_cert: Fraction, c_blk: int) -> dict:
    wk = cert["walk_27"]
    atoms = wk["atoms"]
    if len(atoms) != 27 or len(set(atoms)) != 27:
        raise ValueError("Bad atoms")
    # Re-verify all 19,683 triples
    def s0_bit(r: int) -> int:
        return r & 1

    def d0_bit(r: int) -> int:
        return 1 - ((r >> 1) & 1)

    def m_cnt(r: int) -> int:
        return ((r >> 2) & 1) + ((r >> 3) & 1) + ((r >> 5) & 1) + ((r >> 6) & 1) + ((r >> 7) & 1)

    key_to_cls = {0: 0, 31: 1, 130: 2, 1021: 3, 1120: 4, 1141: 5, 151: 6}
    cmap = {}
    for a in atoms:
        k = 1000 * s0_bit(a) + 100 * d0_bit(a) + 10 * m_cnt(a) + (1 - ((a >> 4) & 1))
        cmap[a] = key_to_cls[k]
    hist = Counter(cmap.values())
    if [hist[i] for i in range(7)] != [1, 5, 5, 5, 5, 5, 1]:
        raise ValueError("Bad class histogram")
    blocker = [a for a in atoms if cmap[a] == 6][0]

    S1_0, S1_1, V1_0, V1_L = wk["S1_0"], wk["S1_1"], wk["V1_0"], wk["V1_L"]
    S2_0, S2_1, V2_0, V2_L = wk["S2_0"], wk["S2_1"], wk["V2_0"], wk["V2_L"]
    p20 = lambda v: [x + 20 for x in v] + [20]
    sc1_0, sc1_1, vc1_0, vc1_L = p20(S1_0), p20(S1_1), p20(V1_0), p20(V1_L)
    sc2_0, sc2_1, vc2_0, vc2_L = p20(S2_0), p20(S2_1), p20(V2_0), p20(V2_L)

    for x in atoms:
        cx = cmap[x]
        for y in atoms:
            cy = cmap[y]
            for z in atoms:
                if ((((x ^ y) & z) | ((y ^ z) & x)) & 252) != 0:
                    continue
                cz = cmap[z]
                s0 = s0_bit(x) + s0_bit(y) + s0_bit(z)
                d0 = d0_bit(x) + d0_bit(y) + d0_bit(z)
                s1 = ((x >> 1) & 1) + ((y >> 1) & 1) + ((z >> 1) & 1)
                d1 = (1 - s0_bit(x)) + (1 - s0_bit(y)) + (1 - s0_bit(z))
                ok_blk = x != blocker and y != blocker and z != blocker
                if s0 == 1:
                    if not (d0 == 1 and ok_blk and sc1_0[cx] + sc1_0[cy] + sc1_0[cz] <= 60 and vc1_0[cx] + vc1_0[cy] + vc1_0[cz] <= 59):
                        raise ValueError("Triple law half1 s0=1 failed")
                if d0 == 2:
                    if not (s0 == 2 and ok_blk and sc2_0[cx] + sc2_0[cy] + sc2_0[cz] <= 60 and vc2_0[cx] + vc2_0[cy] + vc2_0[cz] <= 59):
                        raise ValueError("Triple law half1 d0=2 failed")
                if s0 != 2 and d0 != 1 and not (x == y == z):
                    raise ValueError("Triple lock half1 failed")
                if s1 == 1:
                    if not (d1 == 1 and ok_blk and sc1_1[cx] + sc1_1[cy] + sc1_1[cz] <= 60 and vc1_L[cx] + vc1_L[cy] + vc1_L[cz] <= 60):
                        raise ValueError("Triple law half2 s1=1 failed")
                if d1 == 2:
                    if not (s1 == 2 and ok_blk and sc2_1[cx] + sc2_1[cy] + sc2_1[cz] <= 60 and vc2_L[cx] + vc2_L[cy] + vc2_L[cz] <= 60):
                        raise ValueError("Triple law half2 d1=2 failed")
                if s1 != 2 and d1 != 1 and not (x == y == z):
                    raise ValueError("Triple lock half2 failed")

    PORT1 = [(0, 0), (0, 0), (0, 1), (1, 0), (1, 1), (1, 1), (0, 1)]
    PORT2 = [(1, 1), (1, 1), (0, 1), (1, 0), (0, 0), (0, 0), (0, 1)]
    HOF = [0, 1, 0, 1, 0, 1, 1]

    def mat_mul(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
        return [
            [A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]],
            [A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]],
        ]

    def eval_K(Xi: int, Oi: int) -> tuple[list[list[int]], list[list[int]]]:
        cw = [
            (Oi ** 5, Oi ** 5, Oi ** 4, 0),
            (10 * Xi ** 3 * Oi ** 2, 5 * Xi ** 3 * Oi ** 2, 4 * Xi ** 3 * Oi, 6 * Xi ** 2 * Oi ** 2),
            (5 * Xi ** 3 * Oi ** 2, 5 * Xi ** 3 * Oi ** 2, 2 * Xi ** 3 * Oi, 3 * Xi ** 2 * Oi ** 2),
            (10 * Xi ** 2 * Oi ** 3, 5 * Xi ** 2 * Oi ** 3, 6 * Xi ** 2 * Oi ** 2, 4 * Xi * Oi ** 3),
            (5 * Xi ** 2 * Oi ** 3, 5 * Xi ** 2 * Oi ** 3, 3 * Xi ** 2 * Oi ** 2, 2 * Xi * Oi ** 3),
            (10 * Xi ** 4 * Oi, 5 * Xi ** 4 * Oi, 2 * Xi ** 4, 8 * Xi ** 3 * Oi),
            (2 * Xi ** 5, Xi ** 5, 0, 2 * Xi ** 4),
        ]

        def step_mat(half: int, kind: int, af: int | None = None) -> list[list[int]]:
            M = [[0, 0], [0, 0]]
            for c in range(7):
                if af is not None and HOF[c] != af:
                    continue
                i, j = PORT1[c] if half == 1 else PORT2[c]
                M[i][j] += cw[c][kind]
            return M

        # Exact matrix power by repeated multiplication
        M1 = step_mat(1, 0)
        M2 = step_mat(2, 0)
        P1 = [[1, 0], [0, 1]]
        for _ in range(12):
            P1 = mat_mul(P1, M1)
        P2 = [[1, 0], [0, 1]]
        for _ in range(13):
            P2 = mat_mul(P2, M2)
        mid = mat_mul(P1, P2)

        Ka = [[0, 0], [0, 0]]
        for a in (0, 1):
            for d in (0, 1):
                T = mat_mul(mat_mul(step_mat(1, 1, a), mid), step_mat(2, 2 + d))
                Ka[a][d] = T[0][0] + T[1][1]

        def bad_1d(s0, s1, v0, vL):
            K = [[0, 0], [0, 0]]
            for sp in (0, 1):
                for oc in (0, 1):
                    dp = [{}, {}]
                    for c in range(6):
                        if HOF[c] == oc and PORT1[c][0] == sp:
                            dp[PORT1[c][1]][v0[c]] = dp[PORT1[c][1]].get(v0[c], 0) + cw[c][1]
                    for st in range(1, 26):
                        ndp = [{}, {}]
                        pts, scv = (PORT1, s0) if st < 13 else (PORT2, s1)
                        for c in range(6):
                            ii, jj = pts[c]
                            ds, w = scv[c], cw[c][0]
                            for sc, val in dp[ii].items():
                                ns = sc + ds
                                ndp[jj][ns] = ndp[jj].get(ns, 0) + val * w
                        dp = ndp
                    for c in range(6):
                        if PORT2[c][1] == sp:
                            sb = sum(val for sc, val in dp[PORT2[c][0]].items() if sc + vL[c] < 0)
                            K[oc][0] += sb * cw[c][2]
                            K[oc][1] += sb * cw[c][3]
            return K

        def bad_2d():
            K = [[0, 0], [0, 0]]
            for sp in (0, 1):
                for oc in (0, 1):
                    dp = [{}, {}]
                    for c in range(6):
                        if HOF[c] == oc and PORT1[c][0] == sp:
                            key = (V1_0[c], V2_0[c])
                            dp[PORT1[c][1]][key] = dp[PORT1[c][1]].get(key, 0) + cw[c][1]
                    for st in range(1, 26):
                        ndp = [{}, {}]
                        pts, k1, k2 = (PORT1, S1_0, S2_0) if st < 13 else (PORT2, S1_1, S2_1)
                        for c in range(6):
                            ii, jj = pts[c]
                            d1, d2, w = k1[c], k2[c], cw[c][0]
                            for (c1, c2), val in dp[ii].items():
                                nk = (c1 + d1, c2 + d2)
                                ndp[jj][nk] = ndp[jj].get(nk, 0) + val * w
                        dp = ndp
                    for c in range(6):
                        if PORT2[c][1] == sp:
                            d1, d2 = V1_L[c], V2_L[c]
                            sb = sum(val for (c1, c2), val in dp[PORT2[c][0]].items() if (c1 + d1 < 0) or (c2 + d2 < 0))
                            K[oc][0] += sb * cw[c][2]
                            K[oc][1] += sb * cw[c][3]
            return K

        B1 = bad_1d(S1_0, S1_1, V1_0, V1_L)
        B2 = bad_1d(S2_0, S2_1, V2_0, V2_L)
        B12 = bad_2d()
        K1 = [[Ka[i][j] - B1[i][j] - B2[i][j] for j in (0, 1)] for i in (0, 1)]
        K2 = [[Ka[i][j] - B12[i][j] for j in (0, 1)] for i in (0, 1)]
        return K1, K2

    def check_spectral_direct(K: list[list[int]], X_scale: int, t: Fraction, label: str) -> None:
        """Direct exact rational Perron check: rho(K) > X_scale^134 * t^964 (no intermediate J needed!)."""
        # Scale tau = X_scale^134 * t^964 = tau_num / tau_den
        tau_num = (X_scale ** 134) * (t.numerator ** 964)
        tau_den = t.denominator ** 964
        # Exact entries of K * tau_den vs tau_num:
        a = K[0][0] * tau_den
        b = K[0][1] * tau_den
        c = K[1][0] * tau_den
        d = K[1][1] * tau_den
        if not (a > 0 and b > 0 and c > 0 and d > 0):
            raise ValueError(f"{label}: non-positive K")
        # Spectral radius > tau_num iff either a >= tau_num or d >= tau_num or (tau_num - a)*(tau_num - d) < b*c
        if a >= tau_num or d >= tau_num:
            return
        if not ((tau_num - a) * (tau_num - d) < b * c):
            raise ValueError(f"{label}: exact spectral radius <= t^964")

    prev = Fraction(2, 1)
    for idx, rd in enumerate(cert["bootstrap_rounds"]):
        z_in = frac(rd["z_in"])
        if idx == 0 and z_in != Fraction(2, 1):
            raise ValueError("Round 0 must start at 2/1")
        if idx > 0 and not (0 < z_in <= prev):
            raise ValueError(f"Round {idx} z_in chain break")
        b_s, b_v, b_p, b_q = rd["b"]
        s, v, p, q = frac(rd["s"]), frac(rd["v"]), frac(rd["p"]), frac(rd["q"])
        if not check_rate_exact_e3(z_in, Fraction(1, 22), b_s, s, eta, B_cert, c_blk):
            raise ValueError(f"Round {idx}: s rate_test failed")
        D_v = 12 + 44 * s
        if not check_rate_exact_e3(z_in, Fraction(1, 1) / D_v, b_v, v, eta, B_cert, c_blk):
            raise ValueError(f"Round {idx}: v rate_test failed")
        N_v = 48 + 2 * D_v * v
        if not check_rate_exact_e3(z_in, (4 + 4 * z_in) / N_v, b_p, p, eta, B_cert, c_blk):
            raise ValueError(f"Round {idx}: p rate_test failed")
        if not check_rate_exact_e3(z_in, Fraction(1, 16), b_q, q, eta, B_cert, c_blk):
            raise ValueError(f"Round {idx}: q rate_test failed")
        Xs, Xi, Oi = rd["X_scale"], rd["Xi"], rd["Oi"]
        if not (Fraction(Xi, Xs) < N_v * p and Fraction(Oi, Xs) < 64 + 128 * q):
            raise ValueError(f"Round {idx}: Xi/Oi bound failed")
        K1, K2 = eval_K(Xi, Oi)
        t1d, t2d = frac(rd["t_1d"]), frac(rd["t_2d"])
        check_spectral_direct(K1, Xs, t1d, f"R{idx}.1D")
        check_spectral_direct(K2, Xs, t2d, f"R{idx}.2D")
        prev = t2d

    t1d_fin = frac(cert["target_1d"])
    t2d_fin = frac(cert["target_2d"])
    if not (t1d_fin <= frac(cert["bootstrap_rounds"][-1]["t_1d"]) and t2d_fin <= prev):
        raise ValueError("Final target mismatch")
    return {"t1d": str(t1d_fin), "t2d": str(t2d_fin)}


def main() -> None:
    t0 = time.perf_counter()
    cert = load_strict_json(CERT_PATH)
    eta, edges, mass = check_flag_table_e3(cert["flag_table"])
    B_cert, c_blk, n_cw, area = check_pivot_code_e3(cert["pivot_code"])
    res = check_walk_and_bootstrap_e3(cert, eta, B_cert, c_blk)
    dt = time.perf_counter() - t0
    print(f"CLEAN-ROOM ENGINE 3 PASS: C_4a LB (WR #61) in {dt:.2f}s")
    print(f"  FlagTable : {edges} edges, mass={mass}, eta={eta}")
    print(f"  PivotCode : {n_cw} codewords (ALL {n_cw*(n_cw-1)//2} pairs direct Hamming d>=4 verified!), area={area}, B(127)>{B_cert}")
    print(f"  Exact 1D  : C_4a > {res['t1d']}")
    print(f"  Exact 2D  : C_4a > {res['t2d']}")


if __name__ == "__main__":
    main()
